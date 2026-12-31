import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4` into 3 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 0), (142, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 0), (142, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 1), (156, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 1), (156, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have hb0 : c 117 = 1 := hmem (117, 1) (by decide)
  have hb1 : c 118 = 1 := hmem (118, 1) (by decide)
  have hb2 : c 119 = 1 := hmem (119, 1) (by decide)
  have hb3 : c 115 = 1 := hmem (115, 1) (by decide)
  have hb4 : c 124 = 1 := hmem (124, 1) (by decide)
  have hb5 : c 114 = 1 := hmem (114, 1) (by decide)
  have hb6 : c 125 = 1 := hmem (125, 1) (by decide)
  have hb7 : c 127 = 0 := hmem (127, 0) (by decide)
  have hb8 : c 129 = 1 := hmem (129, 1) (by decide)
  have hb9 : c 135 = 1 := hmem (135, 1) (by decide)
  have hb10 : c 126 = 1 := hmem (126, 1) (by decide)
  have hb11 : c 132 = 1 := hmem (132, 1) (by decide)
  have hb12 : c 111 = 1 := hmem (111, 1) (by decide)
  have hb13 : c 108 = 1 := hmem (108, 1) (by decide)
  rcases two (c 102) with hw102_0 | hw102_0
  ·
    rcases two (c 141) with hw141_1 | hw141_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 144) with hw144_2 | hw144_2
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw144_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 153) with hw153_3 | hw153_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw144_2, hw153_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 156) with hw156_4 | hw156_4
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 1), (156, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw144_2, hw153_3, hw156_4]⟩ hp hq hsym hr hb
          ·
            exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 0), (141, 1), (144, 1), (153, 1), (156, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw144_2, hw153_3, hw156_4]⟩ hp hq hsym hr hb
  ·
    rcases two (c 141) with hw141_1 | hw141_1
    ·
      rcases two (c 99) with hw99_2 | hw99_2
      ·
        rcases two (c 142) with hw142_3 | hw142_3
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 0), (142, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw99_2, hw142_3]⟩ hp hq hsym hr hb
        ·
          exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 0), (142, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw99_2, hw142_3]⟩ hp hq hsym hr hb
      ·
        exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 0), (99, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1, hw99_2]⟩ hp hq hsym hr hb
    ·
      exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 0), (129, 1), (135, 1), (126, 1), (132, 1), (111, 1), (108, 1), (102, 1), (141, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw102_0, hw141_1]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x100040080020000000000000000000000000, 0x493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x800040080020000000000000000000000000, 0x10493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x100000040080020000000000000000000000000, 0x90493c764800000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 100
(br 109
(br 96 (k 5 10 0x294ad15a22c8f234ad52a1248ac47f9226182f4ea588e28f52c54142c321d5b29) (br 111 (br 132 (k 0 0 0x0) (k 6 15 0x246a92c4bd2b43b948c52c417e7e3f8f69b408ae3990f270a92b58a9494f1d09192394aa48f62923588ad8ab0c146b1314a79fa9a3da2aff)) (br 75 (k 5 15 0x24c8929c27e4591e878dec51fca74d862a463a8d813502488eac5618c51c49352aa509) (k 8 15 0x8ba666714a7f9864d8b70f08114a269428f2356229529455264489b30d4ea31665f9094785294293225467309b2f4a74cc13f919fe87a6d8ac342552449fc1669328586093454fe87b0d3652933194a184852986b124c479671551a1423e2a4488924d4a49d1743c5687f1ec6f62942c31231ed8a53c74ff4243a926a554a2c30c6f45c91a6e8b91e8b2b695c3c47ccc999871b628e2116c5508999fc8b538b129d4691))))
(br 144
(br 127
(br 149 (k 4 6 0x37d1b49d3f186a9d1c53a9e8da4f1f) (k 7 15 0x5ea133728f3f2c65991f1acb3519a661d6f55e9e23c6b2ccc1a08a123d3d2ccc5928bb2c4b33061233eb35bc9f2dea31fc8b61d4e6f869b158b14f479fceca08aea2cdf29c9cb0e2ab793f2ba6fcdea2284a737cc52e4c39ec8c574c350573a6982918c529e7f1b))
(br 132 (k 7 14 0x247374ed5f46cc6955354a54953a3f925294d549ccc929aa99a9c24aa550ac4155a7ae7235051b99d944ea4a2a299a3cb32e54acf22e8dcf41828730e66162850c132af44e965535a5329425ca7aa5356771f) (br 97 (k 5 10 0x47d1722b23459529d04ea2ca92ccb2a5123408a918c814e9bec5166b928e91a76319031b) (br 92 (k 6 14 0xdf27e6fc9c93d345ea7eaeac6a6c6c2f4856fc8cb7955998a5354c54b5254f48fa7a4123e76c089d49555b69234fca323ed3a7a4f17) (br 82 (br 167 (k 5 10 0xd34fc9ec5ce2a8f334ac6ac7c22c45b14b328646a19716fd932ca8ad1e6692a2f27) (br 172 (k 5 6 0x24b1b1738dccc99ad71f12eb9c5cbf966a1a3f27) (k 7 15 0x48d434cca1a6f2545ca18bb33e8227b41287258da6650533919514f5338ba564cc9ec5e3f3b11e6a8e68de545752550c33e8e5fcce4e4ce2e8f933496378b17399a8295ad691a2e33d1548d3d5055d45e4f810b393a560a74ea6f3b8fdb4a088dc7d2399891cce4f63))) (k 7 13 0x3551b22e455378123ea191750d1f0c591a4e8ba8622d278fced3759125114a74e8da5edb48a9aa428bd17b25214d5939a41173b37d17939a64ed17999474ce568d9cc5e90a46d172c58a1828f17a2851f315168ba742cd3f62a048aa768fcde4e91))))))
(br 149
(br 67 (k 5 10 0x41a7c8b17669acc29cad285162ed3e5eafc609764f8c12ed172cd638313e22a6d5748158dd497) (br 186 (k 5 8 0x1335446aca5152e2296ba2e4da48c89305024a62e5983694ac513552b1) (k 7 15 0x1aa7f93a4791256a942254a269cc4795a59b0c8f91e9b24434d66b913319d0c4e9be609152955224eff294b9368ee8b8a737d7a4f8ff2951d1be54a3d9d50c529731fc88a510691bfcb92468b94ac3dd82c912509aa56a2c5da7cbdd6afc5289f5c9862aabb7f88ba76a513f43d1b458c19294e6fbfc8a94a60a2e40966c31664eae56383)))
(br 94
(br 95 (k 5 8 0x12245b3d15224a7092a45722c889a0955425251d51550a745ca12df) (br 53 (k 6 13 0x46d1f27f852377b5c4a0d748fd2438c5c7f8ff4cd1d45ce6164290e4211a4ad504411c54a48972a3) (br 200 (k 6 13 0x25c8a90a62cfd71182a0d754909a6294f1723a4a5157f8852b61222ebb43cff47d152754a48972a322e84a3a5c843bfc4ea94912e5464f182294913fd092e5465d) (k 8 15 0xff26ca52e44e8873fc6926cca424ff3aa4a5289fabaff2962a5c904515811a5fe1834549565848c18e8ad529722512250d237f9252b61248e3a5ceb48a91a49c6d448b323ca72e4ad40885454621a489134492e52229cdf204ad388c11775112329135152a23889a94a2a7f182a70398626523582409229d2e5460a9b293a654944ea9515224c52085691e812447124ec113a8a8b32459e2cd7653a8c9f59122389820ca81144c1182a51349124e4894a7114ea12e5465d))))
(br 139
(br 95
(k 6 10 0x172df2ed2755c2a467af6bb37f161cc879bccc2a4c399d6cab93999d4c6f9764894e548aeaed3f43)
(br 88
(br 157 (k 6 10 0x10a629aaaca04356ea537226d1729b93a6a89d314d5408b218a8fa7b5922e14235022853a64cc35c8df4793d274bb6adc42c8c3295373558aa9) (br 153 (k 5 7 0xc52b439ae42b4a143c2447a3e879bec308b479be4f93d8794327) (br 105 (k 4 7 0x284915990291ae48fa7b09) (br 169 (k 3 3 0x13f286bb25327) (k 6 15 0x529aa5ca133f5bcbb53d5730eab97687d0cb7aeeaba872723f7b1bea1dccab8df43e8693dacb7aae93884b7d572ed0f09d48a22abc9e875b)))))
(br 158 (br 53 (k 5 9 0x5441be22526a240d14a6a46add3c5c9033b42452966c3) (k 7 15 0xa295a44a952728b091264eae44e94ec3166296ba5150949c88ae4da4ee92212753550287075234d540a92228c636911304c359952251362757228d86848cc143452a54a9397261a124128a84a4e619a6554892ed1f33e7630e464f17230aaea950913ab930f2e0886471288d14d54a5532f9414448a43d511873354e925d)) (br 186 (k 5 12 0xdac54a49191d294c34246adcd379985991654912a514a4ec74ad26d096789b30e52a3) (br 53 (k 5 8 0x48d3e37aecdf34c529220dc355764eced7239986a3) (br 81 (br 200 (k 5 10 0xc2d457644a14752b45459e8faf23a8b95d912a5494d5) (br 207 (k 4 6 0x13a5dc7c30e66a723e99b3d29) (k 7 15 0x9fc7c5cb7d0f2776f544bb4a41ceee4391f9dccc52b0c529aa929042baa5c28a5ca856a74aede551a297d2e49dd85455beaa33d51928a8d152594d64438e64da9e56e3a4cca99d98614b852a54515355496b3c915b49e4614ec349e661131f29ccf9deec4e91a33d1f5e489274bb528c33a8cf929abad))) (k 5 7 0x2a2bb29c4cd169f9bf1f28a92ca422c8ed452d5d9be4a5a6c5)))))))
(br 89 (br 164 (k 6 10 0x304ff34c244a593a3a5c93b50dfe294b93563ea3094a8e76a1853abaa1a8e3e28e678308b25cd32a55130cc19daa73d) (br 174 (k 6 10 0x2e5472325c919fec12869b88653a1e8fb4d5b23a4763f331235ca12618adcfd1f27aaba3f437f8b11268750ca1d664f53) (k 8 15 0xbb10a4695aa313f7fa1261cf49192e69ab69991f4e6a7ad2a6ac8d6ac5594093f9e914a9893a1c7330d0227fad1cca530d62592a628c91304bb588938c57fd4eea1b48fa478324e189ff754387fa4661d4e7a186b12ce6411f9f976a55181cd0ac324e61a3e879fec516562a90d3164c11862caa562ac8bb34d0f8f10930e7eab89ec251d30e3e0a79fa8cc155cd316f84a4abb7f858ced75565434f61f8513d9d97294a3a4fd43564bab32874f64e62c9da3f5356d437f8b187dec2e439a1e62aa47f91e5ca447faed623fd094ed1529d3324e7fa3e9eaed0e244731aa87a46a50ada99ab090d69f97653bfc21d0a52ae54771))) (br 159 (br 69 (k 6 13 0x34c4eac47fa133d16256a8cbf040b0ca7104ff26c9133ca5519550ea6192252b1471588851d4712b57ea9) (k 8 15 0x2c53d2fc5890e5197f710b9519336f9a75d1469e97f4909ba526ac7c619fead10aa151884ab57e47c3f93e4292653b1562a904294aa9518d626c315364f94a4e9262951aa95886f9098da5239aa57e590d6305622e546123218a26099ea32c5525f98c37cc1589274267a354b91146f37d465f8529fea32c4bf549b4548df2fca9304a325e460fea3bfda65155f2a6764dd292e66650d3b9393b879dc274c1588d69e8b95184d9265399ea331448c351b4cf62ac55281)) (k 5 8 0x73236c354d33053a2ac3569aa19e8f10f67a6661d0d4aa32369994abf))))))))
(br 106
(br 92
(br 132 (k 6 11 0x149484909669305124ea298845d3f8fa8d0540a24668cd4fa1e45d2143da6b124e91895266ada0a818b9172555268447e7698a6f5159498a4733908812a521a4aec2c64222552cf) (br 139 (k 6 13 0x34c1b4955249ea0521a894d4ae5a47d0f69aec91ca49593e879239da4e29f5143c4fa473b49d7666ac482a1e276835150f4ad1d69927485055db1413e4dd449dcb5763c9214152ecf) (k 7 15 0x2871f56d372ae9fc8c51d29214b124d39699772b43c37833e1e91a3ea912354946b39f8a928d7a20aa910ebb2c4bf3365649d1f4ed239085dc9cacacb1fa485b9bc9e9466999b3f19e58af45897e66cac8fd2491c848b332568788eccc67c8c8f9a72b3fd0f37dac19a9eaa48f92658a8e666990f146a9a5293a47335992313949c9f9da0a91cce42266bb25c90aa4cd95899cfca3a4e7fc8499caed661)))
(br 132 (br 88 (k 8 15 0x16327e7fa2f0f2ec34d3e4ed2345d7645e1e2c64dd23bfa735301d9cc5ca6cfd138527e8ba42336665d891c8571a8854cfd17484bb6786da2e6d1a68119a53a8298aa51355133b1afeaaa7eb89238b9336ddb42a506485175da1e1025e95225ce4751535543cbb448d436c3688a2ace475448ff45e1e2a4c72f5764109f369769190f2ed9e23c8f91f172aa9ca2ec7266db23f3f449345b8ea554d3999338793e0e6c7a887fa1eb307aa52252314a91c5d7695) (k 7 12 0x10f48c4d0c2bcacb1f1d4254bd12a5498471175529055497a8127f318fa244cce2a09028292a4cc9f908bf4141a4c23890540c7d129d17aa49b62cd52a7052a544aa0a818b85299b536384d93e53b35595e828d4482a0541a49755651741498a472154aec14aa3414875997a2828d8b340a62a328298a370548552cf)) (br 84 (br 127 (k 6 15 0x51ca347d152ec416b2a2a628e93d5299a2c4c5121524b262966bb37d0413f4ad1b4194649a473123cb3588a0a1f3123ca3ced1b48e2a4c4b35da2c3991695a3648d2b5da1ea7) (k 8 15 0x5dc5d2b22f1f14f1b12b1398fa3687cce7627695c3d1fa78db0db9dc8c9dcac62c6d163788123e28d033b2776d2ae9fa1f4f21e95dcc6293a978ba9418b3b50e7e4cd43c298e4565622d3333e4626f331bc43e7e5da4295a2e3624295a47338f95731c95a429bc6d1f4dcc436ea6918e6518a3b58bb8b9474553d13b2aec6cc92bba9474ac864eccc67d3c5353b33d8a4790f59a2c8793e959771752c9c47d4a295462473fac8c526db682c7418487c5437ac6821218fa569390c87a3e919e41c5631b9985ba248a9fc9327e4c47123e4eb11631b458974849f92f234ac8b13f1b27f0f538b9a0ab129e2ecd)) (br 68 (k 7 14 0x6db1c9d34ccd23a528bf66d2425d1b31c539fc67129418cea6a2d9a6988ab34ff3c93abd14e4e8de811766685d9a45da6c639cc2c9024aa946da9e36b3466de5164c454d2743d3f4ac535eb3682176a525627c8f5eb36660da5e9b6cd28d4e26c1e5412c9024a90aa50de48d7a2c94acd8bac4408ff294954c56311) (br 64 (k 6 14 0x52a9ca3037c5cb762926c72746397631c9d09d56531c29411bccf45c6a31cbb5049db69644298ea118ec51175da554a1a65dc5c6f29d36294639766f0b28b29dfeb1) (br 60 (k 6 10 0x59454614b236ac4505176392e22ea52853b27045964c52854b3b22e37a6c4988f91f6d09b23cb2354f42c934295152c9155ea8562cd0b147cc53783889a9eac516ff) (k 8 15 0x2428b36cc730aa085d98f3922f69b69b4611368b89b45d466988b4cca745d9a19a478d48bd54c2750aca428b1854a4d88aa2dfe9d09fd047322c6929dfe22ebb1169d4d8bb03d5da2c45d76b7b4d4a950a74a86f45d8e0d24aa4ea526d163f8ea42b1422c8552a3a0bd589668b7f859a2a870589a5165f8ea8ba6d46474b72cca34b849a2c7f36c1168da1e975385d8aaf41751620c7f918bd06ab69762a5284f97c3fc8d151744ad16a53090ab166921123455fe87a366f0cd2147f9cd27294875881cc6fa0a9487628fe8b0de4195642842a94cd58c5d8e22ca70b34594eff26d3aa103fafcdb14ebd6692e6393a4844fa2ebb036a2d175da6c1846f45c555d92136d0aa52e22c8da49d3343db623d332aca75e90f8bb342422c8da4a98682115a7bfccd45847a94cd8bb1c0da615288b7fa756271)))))))
(br 102
(br 92
(br 94 (k 5 10 0x4a90a8490937d1282a52a2c7c5188babb6d1368a28cab45eaa133b8c8d292264a2aa0ab1) (k 7 15 0x428894a984a924aa113e36850b15522858e095308da256935118b712a492a847134c742ee2e6f8892ee3a27cc72547f2248b9bea994a3418a4aa3f3f4ae6618293515850d22eb162e1334fb15bf1113311250c850945d3e2248bb15295493163c14314da4ccbe2428bb1445123b8a532508a62d15054f8c51425697c31646514c45091a6d11762a4a94a258eb1))
(br 88
(br 139
(k 7 12 0x4cc9982c98ac1152a5a2aa69ba3c95a1e5d98248d2b43cc147ca42eea6b790f9e8c14fe66949cc24c49a7ca2cacada88adb174f57c9f43d762469da7cbb43cad9e9394ae3e27f253154594b1c50d5b36d334ee7e24582ab)
(br 99
(br 132 (k 3 6 0x17114256a944549505) (br 111 (k 6 13 0x2248f4fa7256c8c2b6474313f91cec9c95b3713e50d5b272431f2bb0f0ad27ca923c8723511918e72b) (br 146 (k 6 11 0x17e7f1b53c1ff719fd0c43a433b4dc51d3b52a0a949128acacba847c56365bd4150e7f272e29da522857b23236a1a570f) (k 8 15 0x9497ab89b690a7f232473b24337276a1c3c90aae9f99b0ec9395a766d96d28e9ed5cbd3fc2986621906399272b36eba2e6a99272b46d3bca84c53ba7a7e3f9fe47c8c478fe9f9ff2b0bd919239dc7c90c6f0e24c90c6cdbbca2c284da909525c4432a5213895d2955a2ba9895b231764f95b1b276aea36a1c3cde224a52b45246d3718a44c8c56c9d0f1b8294c2c52b48a46d4f4dcb1aaa56a732349d2b29891a7e959fe675641ad3e5da4d1741))))
(br 109 (br 145 (k 5 8 0x2528d95c46e8eb78fe515375bdbe9982fb7e9e8f) (br 147 (k 6 10 0x1715068e9e9553162a1864f9453b2f43eff0a16f9869da865c53b4cd532bca44fd157fc6c4ccc2929294cd156fa12ab) (k 7 15 0x13f25255ccc494df425564ed1f5b177bf8b8ca547afade3793b0e77f16e4fe2d439f9338793b5366e316231b28e9b93e9f93329aa2ca53b4461f2b0a724c892729d88e53a57475bcaccf67e2265214e44cfc5567e8b11247c3eb643d29315824ecadcfd5346d378a90f28c87946511d54aff))) (br 94 (k 8 15 0x1554147fa472b24a1d491608db530e73f1530948d14f2b5760a23ca74287f91f553aa244488aa44692a4752462c91a37a251e20caf91a5487647a25fe1129b2a694a8cae558d4469254885dc14851d5255753f449046088f3a8aa0e69192a0a23e8d91e4f94f05554479d5124d266aa94d3aa725d839174ff48e5648ee24e53320c98c14aa8df1ac54bb9092b505274dd1b48cff9f9c494a461514c5414a46b9d494bee162a362a6a8315aaa8a6541d53490b2aaed55292a9154c60aa1) (k 8 15 0x2ea448b262a675d1422cdc450d11438ea58d43949459d97528489164c51dbfc929714455a1b542ab24629cdf0ff44a466089124cad0ea2c1cc8f4598eba0f2c56147122857c5286a60b157133971535296c4a223c733ff0a8b2c82fc6c8fbfc8f86755a7cda3fc8f1fe1fd5647a7cef2b0df368a646d0faba4624688a831b4dc5151539ca42258aa1bfc62a126faae7e3fd2915647b143691a411c462936e227d6d07437d8a51554106c57f9573f09123d8a4694a8290448d8a3a8c5aa93452a0a89ae86d48d574cc8da669b95693a467fcfea6a90305318f9771b2b89199c3b247594792b4cc9fa631b3986153d52a468adc48ad64b49828ac15fe3144190a4488b50a3c20d0e2565929e763051582bfc42922ab4f898c6cab23695bfcee11b150ffc2869b6a7aa52244d12244b155321)))))
(br 96
(br 144
(k 6 11 0x45d514553d18aa8a2aa4d652b22b7d21341176a8912225418a94a92af418a8a967725e8bd2a26d508e2159dca8228b3a50b155215253af5130514d095765362a9e882ccd2545d128d)
(br 94
(k 7 13 0x535412a23a8ff43d2336ca0d252b8a9fc8aca447cfe6b12b45c97828ea4a88ea1f251d49594841a7e2a043150ca3aa2f2954a2495a2e46d174fc7f22d0fbf90f45f2a24645cfd0fb486b3b88b9d50f51a9c919fe49452a2c8fa6709a98ff12751e6684a4b53c289ba3a94c7cff43ef61d51554529a48a795937266734a62ebb)
(br 109
(k 6 12 0x4ac7f49d0f12522d17528ea27cad2ae2211f1b3fd1782b14890a6b1509528fe3a91a44cf462824d52a49d55a48942126754a88b9d43944ca44a8b24a4ea46a0b15)
(br 139
(k 6 11 0x4794f3311d4452b99ade2ada71f10f5291e559339bb1446a245bc8ecce6e0e71fa2aec10e6f6348f13e54c7cea28491224ba50d5347d1b29)
(br 149
(k 7 12 0x2225288d188ad2948d22d7494a8288d24aea92630a2314c38896499ab6a88a8a7d8a5d911144b229d1d117118f9b4294ab29eee2371ab08b277133948c5889332aca5a0929455864450530d4ea911d28647ca48d44446e342e474514446191b298f851444b295)
(br 169
(k 4 8 0xa5212253233fec62955a4a4aba3aab3f)
(br 174 (k 5 11 0x2527f88fa7d558dae6b58ffb1ab647e66446873f) (br 159 (br 74 (k 4 6 0x22246c6c46bfc5294e4499473) (br 69 (k 4 7 0x29d4a469942a4cb291ccff) (br 59 (k 4 6 0x99c451d0629d48954ca48d) (br 54 (k 3 4 0x13ea54748d) (br 44 (k 3 4 0xff4fc451d) (k 6 15 0x2248d26630956618518ea222251a52aa45287423552310c3475522a6225293c126751c4a5235524514a8ea238523a28b0a8891a63)))))) (k 4 6 0xa0aaa7547444a3462a2aa5)))))))))
(br 132
(k 7 15 0x4c4a6ac7215f4a88bb28a671d0954f4d2c491f4ce3a112a54f53328a844f55152d0406544a963e5d1d44484fa668ba947731d7656c1450531485124149a29e48dfebba88ea2a6aec144b88d8e6aea3a82a254a4aa8482c8482cc63ebd0a18f850c7d7a7905ea244d1d63e53a7aa9)
(br 84
(br 98 (br 144 (k 4 5 0x26e8b46c8aa3691d053f) (br 82 (k 6 12 0x11d21e8e9162248f22ca3a669f3088920c434113f46c349e6825108b1a4731268a9b91e1bdfe4ed4d8da443387323d1630e371118e9fa2331) (br 130 (k 4 7 0x8ad049ce458124e8bdc51118f31) (br 142 (k 5 8 0x113631cc185873a8932acd2431319fa46448c49da568ba3e672522266e3991e8b) (k 7 15 0x4f8f6df4de468a92316a9aa10c491a7a8aa9a5092a511232183793f152889f1bd4d2f8f6911be3d8da45d1b9186d2569a27e87862368874d46ca217c6d15a7b0f6c309f4ceea45e7a8d9448b111564f92b28b4743e225d1be37a9a8ba7a46d2b54c1ccab18cfe62108618de6710c8b46c53bfc7348821a4c6722d1b0ce48c9732a367fa7c8baae2275))))) (k 8 15 0x8289517469445052963e6120a4ae3498aaa2f505266aea9e6fa2ec6c463e7505e945051175292a485176460b598fa245294d175889d4a5223598f9133d0654991f4c4593ab2a0f61451d23662a2a4d2a8290511a9544ca4415864a50599905a0863a8456c1450a524aa34a5498254ad53e5252a0a2b683312c298a0b1f3a8acccc98943290aaaf51e989434144c543085e994ad94a7a4c459654ea2f432c753daa87b1b4894a875504a094290af62a0ff9593e56a431b45e0aa7))
(br 68 (br 94 (k 6 15 0x15b19516a094e8ba4a82aed33045c39be937856541d4151d5295d475053291d48505aac7c3caa6b491a82ca4554d22931b49d0fa09255f652a692b8294b15) (k 7 15 0x293291650521c5d056a2c6f0e895d35052ca948d1059b91e949be1766523d3f170a524d1718d760de99a947b2fc9f18ca2296826287f46c84469b44868212362a94bf14abb8ea524a51ac714a4694edb)) (br 80 (br 94 (k 6 12 0x54495515054a448cc76f916379ff1522e21d690da4b236564dcff4a63a4f92987a9c3fd0f46cde92a2e46d4e08663c547f93499a4a390e2a6e841c9ff8d5e5174a516bb) (k 8 15 0x2b4ab06d4a88ba926118ebe8395263b5152a4282c7c8fcf44aca434847a2c458de9f4849bc5c242c34b916db1364391e24d1639b1d4a29482c953318f1730d56c518a559be61a822345d9492b31e0b150c7558c7569fc2c93e8795622c55c5cdb889112e845a2e6db163a1a51122c9594a0a4689545c9f5f88ba951d2344bb6d86a71160fe8b494a746846cffa6a6e8b5292946cff4f92311a52d3c8288b52d0525638469944992346b1c22d4a2951a3d9cc46ca62e3fd1b1fe63a37051238ad0642bb)) (k 5 10 0x143539769505c54a53b14ca479569f0ea2b58a5dc5c4a8a730c512b58adb))))))))
(br 98
(br 88
(br 96 (k 7 15 0x5ed332676346c7f22c06da2a2d272a5025392643cae1ac791dc95a1c35a4d8e1d51ea51564ac8f46c7511e83529cc46d0f27a760299e429338fe1e5160da8b41a051b93a2a2771b11692c9ce69114a438c71fd0f23cde27e9bd1d0f4ad219294eff) (br 99 (k 7 14 0x8710e6f4955f27254c5c496724962a54cec4990624649a2c4590e499e4a952c9c5754a0795298419664a9a090f379bf3124e4961e7313991a4e8789f4e50f3792b43c9f8b8918c69f6fae458cd22f90e5094a123d2ac690a7cb321d2b378732a527bc8a5066a88be879beba28a5556487a8e5093eb9256a3a1e4fa964a48c732a4b324dbeff) (br 105 (k 7 12 0x4fd214ad0f46c8d91f48ea653d45959372ad1b90a2e9b2368ba1c5f5375bd5d5144f4094f29d0f39a36a510fa79be2462e0ee43a44a55995649ae448926a38fe27cab37d7a2de35ab73f59827e4ab32f6a61bd2537e42ff) (br 84 (k 8 15 0x1169d94f1b45c46d2bb1a8649c3c3388f45a2f27126df21e20d0f4ae362569b20cb329c8524d021fc2f99d0f2548555b0c8da4e254a724d86ac9cc539663783699c77135064ed4327733117272570f39845a053329cc34ec3d1463612136d2b4588696a1e8dcc48b9bf2747a4427661a468b89f33e4e9ba8a8b4083787a598ce41a2d1e0919da7295a0b330be8f99e47c9ce628a4fade811168f879454ec9dcccc38da9453890a4cb36f8e6166df0fe33b0e4e4ae1e48ca3a1e95b0c91a9e36ff) (br 69 (k 5 8 0x93d651724c24d0247b0c7311740a5639a1c618e69b) (br 63 (k 5 9 0xa727c87aba93927a1a6691b6c4f8c348db630f072b137939ff21) (k 7 15 0x4ad2130c872e4a19865389f48d214982d9dc3ba24755987fa4f2318c28a6267b0cb326661966671861dd664dd8d1e2568ba3c2899e9f26c3b90ab35c8b306b4cd1f5996c31b3c6f40a442cdfe9b97212633bfc4dae5226d14e4992136d2b0a23799d227302052653b6c732467f9028f11e40cac7fc841dcdb4ad1e43af493a76b7a6f174881ac631cd6643936912857279)))))))
(br 96
(br 92
(k 6 15 0x129494610a99985ddfd550952a6666397669c762e92d64639ac791175354a45e233d11b9982564e8dcae4a4958e27b272aa9597669cce2f0524a8b8408f237c951782a9b21)
(br 127
(k 6 11 0x52b6c1cd022ea3b5941427c7f21cb3639a65da1e6f0a0a1ea518e87c75296d88dcad5382ab229643252429fa1ea7)
(br 72
(k 6 14 0x8fc9ca6a944745da4e20a3aa58b8f210e358f28159d64086a54447524c9f285164dd2923e2e37b6c1854552d2292746f2a92ced176248dd344dcb28d8df4152a6321)
(br 142
(k 5 10 0x24f33439a71748c9993f1fe4e91a1edb13b575274cd378b9b647d69266a0c9e57051b673)
(br 57 (k 5 8 0x11b242bb4ac294c20ea95976a52cd162565da964b27) (br 152 (k 5 7 0x8891e94ccc8b2564adb65067e53941566ba53642a5) (br 162 (k 6 11 0x4ac10eb18d69f2b4bb51eb224e87a2cb0ab333495176d9490e453ac6a39775918e87e2463c467aa5) (br 82 (br 167 (k 5 7 0x2ed2b51d1f4cd0f08f498d1a3e8b4192331ca727) (br 172 (k 5 8 0x14eb1b3658e4e9f0a9a2cc793d1c31d1793ab490a2ebb) (br 177 (k 3 5 0x48d1699c9ca7) (k 7 15 0x95c84db12b2ee2e53d35895f45697695d045d95aa3a6695c14485052c97f43ec263a3e444832722e18f479395a5da1e5f22a9386f5da568724e18e99c9d1fa39175da1f8b12b82aca88e0449e8e95a1f77)))) (k 4 8 0x605115352926645aaabf95a5dd6441)))))))))
(br 92
(br 144 (k 7 13 0x1853a508da3c8ff18699acb235edc418692a96ca3917614b716191f49dbe17693a962e45ca51cd34c7a4e2457f58c8227c92a2ebb20c1b4895d9054b5929a534722f45ea7d55ac9744ecff33cde25abb4e62e9298649d1b3fd2345cb1923595ea0446e66928d38b98705) (br 130 (k 6 11 0x494c345c46cd3998d38b87992a042752e45cc3a694aa11332ed5931d4f34e2e8d91b61c44939766998f31) (br 158 (k 6 11 0x1a7171772320d474c46fa926385d93f5953e2f1122e4b9a62a8f25494288d94a8a62619bf4d12530d0298a2329) (br 172 (br 60 (k 4 5 0x37c612929f9315ed1c59a2e91) (br 53 (k 5 11 0x64c91439771754cd30d32ed558bccc4fe869dbfc8b9a65dc8d1b) (k 7 15 0x4295122e93ccd238e952810514a895409531117654845c955dac64f9849d43a940dedf49c73215229890243af410b1aaa9514c51148e3a5d89425622a6a3a2a4d2528914c4111457a33030c5ca931d5d48e3a45ca9488408de6fc5d764109bc5c63bfc94c9e862aa5dc5d2799a364f28eaa93e2a31748e3a5d))) (k 4 7 0xde5d8a8cac99d25be63c449298729)))))
(br 84
(br 72 (br 144 (k 6 11 0xc3acced173fc46cffacb72bd23652d342129a479ff710591bd4b4109e1993351db64b491d957a48ccf4fe8281) (br 109 (br 82 (k 4 8 0x10f53c408e6a9a365f3fc45a7c8f) (br 94 (k 4 6 0x814dc7346cff25aa9a368f) (k 7 15 0x23687b0c9f4cc30e66a3810c979393637a0c4d90a35117539488d91741b291718c5d72aa2ca5656b62281091d65ad40c742a73f46c54e7e37dd6520ce45d168dca6b24a9171752f8f691a8b2988888cfd3148c958e9a4349271bc9e2146aa984bc9d1b3fc9588929a6844c9c4b2563a75))) (k 5 11 0xe6c34741b41bcc23699e8dd6489399fea519e75))) (br 127 (k 7 15 0x2c639a8659aac9196647a94bb2469f039a4cb3638db879766f09eb6cce9189fa472b12b6355cfe22b475fcad4ae3687b0c30cfe3997687a9c5164e98a9ea3a6e8786da932727cbd1a4c343c94a3b3fa1a76918db95a42df) (br 97 (k 7 15 0x129445550408c2831645eab4f3592b2a688da8a794c54a888bb3d12743c91ccd474f58b4092745d0f2b8e650c9753d0f4cd2b2571710656a572394927a990f1164190b3f12a7f29e36db12993956ab9be2ae2e8dc1420d2b4e54a20d7a46e0b21) (k 8 15 0xa0b6d592053d12b110416831baca8a36c5dcf5051372cdb682a0445d4763a568fa372152822cc752a6e6fb6c2ed4746d4a50a5505348a546d2b43ce73b266ae93636d218d9534ad2191824d2b4db6e1f312b2a28a0a05113089f2f483458936f93b1d4bb43ca0812b884220c4348cb340a228b0f221859a048f4586da04ab29ccc4f5119ca565da1f17528df13e8b08608647cccb33090510247c85114590f8ba94be2ec6117a67a2c95b7c31d1782a7a6da94d221ea536ccf19e52a2c5297a94de48da875d53c308a288ccce7271654cc91a1e9b1cdb649c50c5e0b1d))))
(k 7 14 0xb32dcbb29425566a48c38bd64565668b9ac22e9599d664db6c4a63e0ba2e378a54452921d8e46cff45c93a3e8ba36c70c33ff028ea74df828439251bd4ac730c9d863a964e61c5e7a2630520b652634d50419c6d1851b5d8f231d1b4c4c34588daecc34b8b2a7ea6a833b3fda6a51160cf715056f50d175ea46420a1a9511476826145c8b1bc37bfc3aa0a11693b0cff5ea2253b7db6a1)))))
(br 92
(br 96
(br 82 (k 6 12 0x59463d448b98e90cf44f49da46999a71f2862e4f6424c656bb1655490f23e2e90b3c35861d6589447522a63a9d) (br 78 (k 6 11 0x15928cbf0288ba951262eaa62e6392545cc32a65690c14415218b9868d28ab292a8282e88a82a558711) (br 86 (k 5 7 0x13330d17287250814a97e92c749598e5562e61c4461a4a0a95d9a71f8b98f05) (br 54 (k 3 5 0x2eccf8ba4a8d) (br 50 (k 5 7 0x9513345cc346c7c94a2282b3c84a9a22f055351abb) (k 7 15 0x17594a668ea4cbb33d3d1762899e19e511cc1422e8fa7d122cd264257667a0419594a228fccd2ab2a8a25733828cf4a55d2285db2a955949ed149997667c162e256878ff2910250aeccf928cf61a340730551526a88935448fa8ea8902614a9059e86563f1d595054484ad2b331fc5fa7ab2c5e5210f54a55054859e5d))))))
(br 103 (k 6 13 0x94c1450d239392e8f89127e368788da3e8ea1ec39991fa781b9cc9743e2e84a743c93a9f8caaaa95594a4abb452bb25ac96549642df) (br 88 (k 7 15 0x2cd22df23cc722e87a8c565669d159485be61a2e2fd2122e90d666648d3b5c521a8d540da859193924e69cac1488b55599136524e4298321591267295664610a5fa685f98947544c1acaa8b22acc8d315344fd4d4c54646a14da2736d5655559d146f9292cc8927e8ba5723c1917aca432518e34c8531d124e89127c43b4c4fa7566950b351d464e98f05) (k 7 12 0x95495050df4a8ca82905486ca4856551555a8a524845fa4284a14ac97ed2a5454a950544c7c828acd5565117606b345495222b282ec4d8b7ce2595094964230bb137d09496a212287a66c337d05a39251c505286529d))))
(br 88
(br 91
(k 0 0 0x0)
(br 94
(br 132
(k 6 12 0x12345c10a892870aa2a4a4ed1746e0b5113948525a8d944a8ea306306b2ad21e95a2889b29454c60b1f13e5d91292b1a87ae2415255152a5c51b4fd5b331254155acf)
(br 127
(br 83
(k 4 6 0x50d2316691a42a32464489aa911651a1ec1)
(br 111 (k 5 9 0x1312cd6556ca3cacbb257290b32b6a7cfd219dc544ff16908db23) (br 97 (k 4 7 0x2cc56a569fa1ec118221a2a91a8c8a89aa9) (br 146 (k 7 13 0x51c5dca420c5736cb220913150b34495a50a2c48d655662a4ae52a886c13a699768357d2220923224d251d29a28a456d23546aabc88717c9f599423709ba288f28482349226f12b48eaa4aef22ed665154253) (br 174 (k 5 10 0x20c5736c60955625955b55959505448792255a8b) (br 188 (k 4 5 0xdba7d142ed2745a5495a8705) (br 69 (br 195 (k 3 6 0x91cacc722b2136d3f) (k 6 15 0xadcc4b347ed6224911a8892089a1a52a5691436e2aa3a3e454dba79522928ad094545712aca5282ec49da9e959b69fe8cb1a1eb5ae2ada7e6da3695851cc55395)) (k 3 7 0x56e7e9591e8315cdb))))))))
(br 97 (br 84 (k 5 9 0x4e9074526285136539464692259414410590968a4d) (br 96 (k 6 10 0x11f45c58ea69f9b6255255964282c9c4a8951d4b23cd7443d1b4894e2453a3a82c8aa87d643b1d4514a95b15) (br 81 (k 5 8 0x816d848a3c3b46ca323035a9a7e4e92148d4256c548ba0a3895acf) (br 72 (k 6 15 0x45c45d9e59a43272768fa36c18338832349d0f46c8fcce7e95a43154e413a952aca2df095678cf2adbe21934ad) (k 5 9 0x9509542aac17ccf2568be0d914168a48ccf22e8de0d91486da24e8da0d554851743eb29d))))) (k 7 15 0x4ed2943c4ae1e8f1beab06f22e829dc6c2b68a1468fc2c8c9194f95a1e8d90fa08a9255058b9179294e43c91d3d5d25691d04a798a6c9da369188b28c9d4da1c8b89623d219188b4091737c0e6afa54812b5169f95f4cdbe21ec6ccd298bd6445b6c274ab2052b214882e902919b68b2526dc5d3727))))
(br 82
(br 86
(k 5 9 0x27a1e93a04ff1032b22aaeb1c9d8eadb26e2063ebc98f17)
(br 56 (k 6 12 0x15143c1bd9b29d174f8db31e8e267274565645d760d4812561e5922a152956156ddc93f45d2b4173a4aecba908f4a95275) (br 32 (k 3 6 0x4592b2b36c47c5cc7) (br 26 (k 5 8 0x36d1722f2748490a568b98f5d2428baeca911e40979153b9a08c745e0a204592a62295) (br 20 (k 6 13 0x24488a9a1d20aa0c9440a622bb455d5154948da1f4d6257ddc8c78295122d0f8882468ab0d365a95) (br 14 (k 6 13 0xda228ba408e440864a94441ad1f23d1661a2e5389120511229114852ba082a22cc329d17cea4a59) (br 8 (k 5 11 0xb195da397695a2c3711495a42639bcc3256a70aca0b27a389e8a9175da1f25) (br 74 (k 7 15 0x48cff256878511d6f282b828f11f8b276678ea82cc51f11e516f298a869291743e9a5374245c67a668ba1f41ca91528e7fa5741c490fbe89f4ccbb47d0f45eb24acc745e0bb921e8fa9a8b9ff2d1059588323d5311) (k 6 11 0x7322e61a74ff31c33c771766b0ea8f4592131cde48447cad864854f6d09da868dc852336d3fa39794154195a1f25)))))))))
(br 97 (br 86 (k 3 5 0x24f1736c93cad15) (k 6 15 0x912cd2b45c812a439a364e8db45d1e4091536cb345d2246cff45f1a36d17bf831c84a9a3927454a91228b9592b45e1e9512a711522c8821533f1532b36d174a9d42362691e40a0c479d50f4a9228d)) (br 132 (k 5 11 0x7323ead905566664f9175d8aa879fe24e879773348a545050e48863a1e0aad) (br 127 (k 6 11 0x1215d92136e2a54895274e6454be8b048a550545d7416b32489454c48b11e37a452a1853b4105510494a452a4fc8ac853a2455b2512aa7) (br 57 (k 5 9 0x2428fa54456563391a1b5063a9214e88ba5525454752352327) (k 7 15 0x8a9769523422e45d54bb4ad25a294545525ac88b1d48d988951d49584aa2c29908758ba751b2ac4a8ea44a3d224ac4695691208a3a0b25256389849649423d2229c5c612a89322c45a748d1028a92545d3a468ea44a44bf27))))))))
(br 96
(br 82
(br 78 (br 56 (k 5 9 0x13d47c36902549419098f0917aa717a9092e54b0c049522c87261) (br 32 (k 5 9 0xb3170496ca96965172114682a42bd0bf2caa4c7) (br 26 (k 5 12 0x30cb29fa2e63a8d750bc98684d956d6d525504b3212fd3d) (br 20 (k 3 6 0x22e8ec15752fd3d) (k 7 15 0x1634fd1d31d170452c986458779f98e8ba8d752da1864251729cca590d68f816caba845cb248994565892c8170a13350e4e7fd1d2b92c8445d6351cc74ac538a321328c745d1d4ae4b052dabf1520c8ea28cf411ea3414a1c84bf2c92131d0f3589e865a68ea4897687c24518d6889025f9163e1d))))) (br 103 (k 6 9 0xa1cfc53a131b20a49e42a491f8baec8b9175dab4a492790a7e54d438f89ec853f91d1c45ce6479494fe7655a471d1525ea2f0f) (k 8 15 0x4ad1d48c23e3b171570f0ea4aef243f1631c752f542988752b50f31cae23d31284c22b46d97a7543cd7152ca5e8832564fa8e4ae22ac8755463a87a548e97e9e9178290590a848b90f5498e712b5271f236879fe415152364fafe564ad334f50f8b9151cd055e89f4f642a701caa2aea2aa4d648ac157a0a7cee3e91a67651fe98d444967693a6691c553d9088ac843fef28ac144a952bf9589dab2a7a66959054f5595068a939944ccd35be3e7321e34d9b4ad1d8f9512ca062ebb)))
(br 97 (br 86 (k 6 10 0x1baa51724e5992729d7a126a3255520593f94ebd8ad6422c3f9168d4a90e45d477525246a233d11b959668bc1443c6f948754162adb) (k 8 15 0x8fa8e9e99e9512b22e6da8cb34a8e232a044a9032904e9fe5d14e814a9466dc744ea2e29c9d9593b26694cad5d36e3b0504ad5d4fcffbac754d10fbaa2f294a9295954d9e83fd2b2b45e0a455b6750ca032a3a399ff1f3f92667aa4b34a893275428d08fa54a34144bc84a94e81ed2a43a5682a429d8a85652148a8e8ea74d62b282c750f538b5c7d0f3fd1736cea1068ea1e9504a8d638a46b28e91787a8d9121ea72a4274a74a8cf214159ebd)) (br 127 (k 7 12 0x13b48e42506a6a4a564eca99224aa432ba3895a1c95c1491952bfadaec3798e5d4c757546576b22372b5f92b4ed438292519445a4a751fcbd6dca46989da46bb34cc70be399a691d7459b06a994691dad165652117a9098eaec151d8492346d2128d4f1f091c84db5e8bda79452464a538ea14ebaced2336e52a09415754f29e0b15) (br 132 (k 7 13 0x951b45f063a1d3a276c609543c5d5d09d4399f211665f5dc1413f175760a6d9d44ccbf4ee2e5990ea488fa1d2336c439b7334ac744aa8a1d63a2ec5d92e93c5d1b31e0aad236204a1254368fe89275231d63e292bb17763476662b51d6791f1598f99ebb2b299a4e679b71d39af44089536cea569251d423e9daca552136d7a91) (br 142 (k 7 15 0x1174cd0f48c17693a1e2e15694c5d23ae9524a65647d8f7514f49e2e14e5dc5c45c7d0e4fcc791d644e91e559272ed0ebf11f8b98f051174ad0f94a8edb08bc14bf439b65f0cf8ba8e06f2fd0f172a53f999b636d27958c749c316878ba7f3334c222b5a1d2a5ea0b2b10ea3cee3e73) (br 147 (k 8 15 0x17a8b4948ba4a45d644157d50511aa91f5d91f95d142ed2b4589530cc445475254256b26d9023aaf5162aacf2ec87ca62e2b240af64a9111f444bd958b35d836d7a8b17695c5d254890448a522464a2ec194815da5229a462e2565dd14aaac65dd644acc4c24b2521b7294f4cf8b8aacccc292954455b65f8bd5048190849a2d1713a599843f99e4cc7f3a94d0e5f0b320b159597610295488aca0a54a2cdb45d7a73) (k 5 8 0x1232672910246d654d1b71122b4111e399028b242a7)))))))
(br 132 (br 103 (k 5 12 0xc2d653a275796d4725664a912b46522446cad52a4abf0a932a4b2123705) (br 93 (br 84 (k 1 1 0x121) (k 7 15 0x39a2e391342950e9d1515e49daca54bcab52104ea552240a8223b3b50d394cc2b73b49d338f96622f3b49ed22869993b17d0a054123e7fcc60a47d7950c4ed438facc82cc5234ce42892464e92217c7b3fc39acca54c60a2550549642a1)) (br 83 (k 3 4 0x484a337c828eaa9) (k 6 15 0x242a12a4439025f9332a53182869d8c9190a2469ab290922519ac16faca95251663da545292abf24a89488952250220552508892860a143652452590a744e9b675)))) (br 72 (k 6 12 0x134750ad8a88b45cdf4489a454a5678eabf0a0a24bb8a99e52c84164939fe8923e2a528eadb04d90e45c55866f87f5487323c7fa46459be8ba75465d88aaec4a8aa9d909b6a1) (br 68 (k 6 14 0x20b3110598a9411eaca94db459bf27474829318a91552bfc2b68a924312a49721cdf2760a3fd31017ca71ea72bb2da2545d16638f2a5909b6a1) (k 8 15 0x829875922a82b02691876118682a2a411b63aa0a8148440d148a99e5d921269551e4db3acc4414ad459b628d0536d2161c9caca0a6dc7430e2a48c6d5393a5d9054091590bfc0e232b0c4522d3a36cea8aa944ed3746c8a94f3f54dfe117152ec9d45d36454a76186193653a8ca931c47646368558aa747f5f846e2aff13a9b16b3fd3ac302a8e42545576a58287fa63154cc455fe9888b938394554abb29cc33022aada419769d908c3295b6a1)))))))))))
  · exact (br 100
(br 84
(br 86 (k 6 14 0x8216a8a34a05271f4ff2c25ac242b9c47fa13110889fca761b0470a361ed862f6127fafc5e8cf454974d8c12cdfe1353f94ec114f233fc7fc5586a3) (br 98 (k 6 12 0x9b276a513a40a36c33fc4fd4db094230cff88ad2aca5261cc30f4ff1fe7f9097430cff14539b0a52104693fd0230d271f4b8a94ff909e448d3652859ca51b619feb1) (br 158 (br 56 (k 3 7 0x46d4a93986849fe7d) (k 7 15 0x45475214d51622090230d273866a1e4bf27695a367fac48bc2c8baec29966cf528ff3849b223552947fafc3090214ac4ea484792c56a1feb12850a7d21213693b3335136b5214fa4d0c33851a429aa14ae1444a130450867409c25d182508c12e9664f1c2410a570882309827918252a7e59c84fa65)) (k 5 11 0x24e45a368491e913fc3790ac317642a6c8493f30515a48999867b306c2bf1aa8aadaaaa1321))))
(br 94
(br 95 (k 5 10 0x284a529c5095a29572a325245e12a4882909222c951485121b489455429d) (br 144 (k 7 12 0x30ea5454679369fb4228641a6c8ab85271a6a9ade93a36ff44c947f889a4d544556d938654956d53d4a29515494a77f8a584a8412f25194a537d1227f2545d094e8fe37d9eb914a1fd729392529dfec5) (br 81 (k 6 12 0xb0aa234b3c510f2b3294529fe84aa294b04455234a53648a4e525fe27f4549612a11224d9c44a63a938814944ba6e124549b7f91b3fd4aad15a3289b4e8ad26cfeb9) (br 165 (br 60 (k 4 7 0x49ccb251c4b93146092ead) (k 7 15 0x1123894256a945529e56c24912e45ca125f15a5cbfc628bb37cb53188953cad4ae6646c9737cb5298c1112bb59a1cb4a2a4b469c74ffa4843c94c594892a84ad2e612411662cc651c4892b4b99d891654b9a79fe166891c4a1314b916631a66ad4393c2e4c59492596a2a2e6125d)) (br 172 (k 7 15 0x52a247131432ae44b982ad0652951238961544911c58a5c95a870a53fc8744aaa629725685c272879295a5c929544516289421d12aa8e221d8a5c95a3308929c9d2ed29b08ad608b92b5c28490440927474ff44949aa8e2628df5c8df5693c2948545512aa8e237d72629748d9a63fd12aa8e25689d37d726b) (k 4 8 0x22d3a9746c7f2d447666df266a48e24e58abb))))))
(br 89
(k 8 15 0x5c55b61d3f3fc49ab29e8b656c9c31424f4b59eb68914d0e276b949d0990821d1285ae4d697129354d614d5b3cc3c2969292972a98be142b9384aea9452972849fe6b9e9273fc32a56b92972515b61caa33a5a8905e20a8b592221b55d2068a84cf50e2e4d53fd294256249d091fe70a4e84e744b5095c98a928ff50dc642bb29e31444ae4f20d6b1b853b12e4691e50ae5093fc7f9767a35481245292e4ff5888ba9e1eab2b1ae492c245cb8461e769babe2d6c6a9bfe42d30356933b28b251c432ab54a3545329488aa294902ad494a18e8ad2861242429e76a1a1749485fe112515213fc8f52c94712852227c52922428859eaec53d2517882b114a3690a10e52a22b5116b6895ca8ca296a328aaa2ae12451d3fd12244651d44d164c311d3fd12298ca7d92890ca5373fd42384c310e51a04653fd5ac1)
(br 79
(br 96 (br 86 (k 4 6 0x17ee1474928cb090a732a94ff) (k 6 15 0x8f11a3f8a521c7f509154a5223c906409944d17e4190e10665929649e9b4849c4892427fa12aca528ba6a385124267a9d)) (br 81 (k 6 10 0x1fe8911d424ff92afc5289a8490f3d2c4710cf0ca6d25e1224d4a7fab4448da2253a2bb17445095286ac5d25a4834a94d5909171bc911fe6ab9) (br 105 (k 5 11 0x3154a489fe708d584c84b72b47fac444a923fd5a79) (k 8 15 0x4cc9324a3e8d7cfe129594f1b12b588b21ff231ed155691262a2ca58ba959630f0e156972589fc2e57e48d0e5895361d4348c0deee43a773326649dbe2e286a9a6693a46bf22a19a468726694ac65650d631fc424feb8d34b8b66a509d44972cf2671590aec5f96243c7f5c98a53c284d52e567455239a98749e56bf21ca69338a8b967c845cac576911255c98a1756e1f52b5285d0a66b08919a42a1a1d7697))))
(br 139
(br 54
(k 6 11 0xc50bf2c54238870a755a62d142468aaca76909c284d4c8f10e9da3b3709ec2549474e1569122b5726a98a81)
(br 49
(k 5 8 0x51b3c5193a70a249199ebb112d3106918872b4bf708d38e869ab53d33e120be5fcfd868b)
(br 44
(k 6 11 0x304c5146ac97e888c3908ad84a748ea13370c329e96959a72914244af699a3c19f295c828e7f29618c18e867ae4c330642284ad70860ab456a861281)
(br 39 (br 64 (k 5 8 0x19ead2844b8a32b51267ae450972428c156b841834b49a66698ad305471d12e51a6648dbec3) (br 71 (k 3 6 0x619474b61d7b18733) (k 6 15 0x8929ec338460c75090d34fd5b4cd2ba4911ae88a1155d24a6b451765f95a51949385094853b531866f9a6572a6c9b06a7acead9761471d30e9637e5669ca443a7737))) (br 34 (k 5 11 0xbf4e9f4ad1c48931484987294dc51a668f0be28d9e1e4a34b8b9474e14498281) (br 29 (k 6 10 0x4d447cec275765097ee12671d24218ae238c249993b4ce7ec30b531462ae45194f3f4b8b953c6fb0ce1426462e499c74e14486529ca3678a72ec9d2c4a34958281) (br 24 (k 5 10 0x6f8b63397ccf1728ea24c11862748d304a5508e21829d4dd5a4852930d1d629128b) (br 19 (k 6 12 0x54d3330e926b14e5d85d95ae12e49b30e7a814d46798229ca53850930d17210205be99a2d86b1186bf) (k 7 15 0x4a48f1460bf4b4ad86698e130e6630ea654d339b94b4ae521874b34d332b8a34cd1f492465148f99cd434d3361cc14ea6e94c84628864794e0d65c96a4896295b7c9f94ed32f84e92250a1c62c84a31e52e07ab909d43a662e49b51c745c95ae1448df25cbb10919d5a44922a3678589f4a322451ab58281)))))))))
(br 144 (br 54 (k 5 12 0x18684903550ff5290a294454fd55214fa284a3329033d1fe439c289102859fec519eb9) (br 49 (k 5 12 0xb57f922939c29fa24699ec7f885449431533cc523649ce116aff4499e81) (k 8 15 0x9ea9ced630a30b38451bfd091ec708e185a133f1c25ca12cf112268cac11a73853f8da4e2d485296127f861cece10fb0945469a4e8dbfd359289b14641a2a29e9246e4aff3843fd6a5da92a54493545460a7e8a9948aa342ecc129dfe61a9485508a699e4398694a6f1146d8a8b14a182a54553523485204d5508429aaa1386aa3e82249b459873b384274ca50c244ea6f154d50b0d349c5dc6d168abfe4a294ff62895a5c7b33d7259))) (br 95 (k 4 6 0xf66f982a113a890894e9bead) (k 6 15 0x1296084fd23a590a93a2a9d292b525cdf569112051b4a58a8708770a8a9da4e7f91138529144709f52d2ecf488a52b1))))))))
(br 96
(br 144
(br 149
(k 7 13 0x4c4a1115536629e94e294b55347d455623fd8a791c2668a14f531bca24a590599ac28d98e4c4c57faa42cabca9712294a234902255315e953166a9bfc8d9fe55b3455b0e22112b4d955570d243490253e2270a0a5954b31452c16660d240c1491444a55a87f61ae462a0a3fd3b5a98729)
(br 93
(br 95 (k 5 8 0x4947d29c378f643a7c298de538fa6d45c998a71f4920e942a911ba990646e668b) (br 158 (k 5 9 0x2a494b34aa94a92b8492a2eb90a152aaa4452a92c252718b3129315) (br 167 (k 5 9 0xcf21c411121798a8119470a744d62e88a12b9326b7a76a5bfc62a6b29) (k 8 15 0x5c97a98c143febe8ba76a3947acc951510294b147088bd0cd352c8ba23339b89f22e3658c92b4c930c59dacdfe13a52c25331bcb345c5e1948234d331c31b1256994649966ff29a538518a1468d93a7fc9488b12a13123490270a234924a8b8fa84ae482b1512424278ff4fb4637c9437c5c5e24a62a24821154494b4928444c94c529e5c4aa4a8a8cd235758298a25b65415294d48ba674d11b85212cf454ca4a50531482a6a949943a25252967091bd3321317179635bcd32beb1906a4c6c98a2e92a934b1692a54a94b1533298952cc98a4aacae2bd12a59973054a48361))))
(br 79 (br 95 (k 4 7 0xb1a8d3349c298de6722ec713a8b) (br 68 (br 163 (k 4 6 0x378a72511b6693a62a2ca7) (k 7 15 0x1594c56d1a641666b5a974f0c2cce0a88a8727236ff1272e4cd9988dad6cd384ff45866a5454a74bd848bd53d8c69a968d91b7f86697a4ec246693a62a2c8da9ec7c509d2f61258cff25cde53a4a8bedc6294e8a91b53511267173feaba9155848d346d3b5ad1692a2f9b2124c54f82a6a889fe11653b34a952d15222c5b1e342549d2f61253a2f7f)) (k 7 13 0xaaa869dc253345c4b9a66f1495c5559287f5085290214d24a94a58a33d72650de8b91722c82a6b25284c529ccb610de848e12e527424cb3d0ff62a4a29459195492668ba54a4c9494952c5b08652527fb1525d490945cc549533cb8c54a4ff31e9e14aa149484a52953167a53))) (br 72 (k 7 13 0x94b14314654097b17a2e2948131465459661fcb15ed845854952a528897a410ffc3b4ac896d58e9622c9734f3661d4bc6a5a50c5352d33aaa8f4f166949c2384b14a97a24c7b2ac96a86bda3a24588f67094a5189d5ad6354c8328d3345a2ebf) (br 170 (k 5 10 0x14b50c12734e0b0945cc3a18a996645c15179990930e3683) (k 7 15 0x49c4556aa7a4ac75ec33527384ffa58a39da2d3f0de9f91b459862869fa4e2998f4f0a63ea7e59ccc46d4a70a2cc8a5ab28ca4c60b0922a4567a178a6a7b0ec65654f30c31ede42d524253130eba31493669878ad8f1a14a82c2517bf8e12e4c3172136629ea2a62d8ee283))))))
(br 132
(br 139 (k 8 15 0x26ea7a869dc142965a5ad655d14b2ecc734d0b96ad25ac749696b2915a275992acc71d5b55963a5c5895649dc144ec747da2a235513b4ce3a5fd3f94849ad71daaa84a2a5220434e5b054a6c2176a547511c8aaab91a663a669f89da5565226b212a5cdc555a59612e48953cba11db0a54b923aac93aad53c8951955669335fd2469a86a993364499a172d5a53f2d71a5bd3f14eb7aeefe2d2bbc1482d94b5d34a5a6654b8469ad6a5c46ab3d) (br 94 (k 7 13 0x29a651054f0ba7f9029d5e4a6a3a75087996ca5aa245763a6848959692a116153ea65253f142829c2898ea1e53c4e92a59d2d5da0a87996e32516a829294154249595415133128685ab22635331e468e8c2d4d3f51652112bca5a9528cb15245218670a54b12947a584d0af32d2e29dd2589276c6d652932929295420b14a50e495453498652d4e0aad) (br 99 (k 7 12 0x4f56348c2a6c6b7cecb1c6c4c6c63e95a2e4ad5b63a4451daad74afa6e9dab64de36a1deca794349d295353b4c6bb7110f554da43c82445234ecb1419554963b3f2b256ae27f90f554ff708a5a690b34d43889672fcd34ee3b49053a7ac29e8872e4499623fa547d5fd06b885c9c2950a632a953e2cf115650507a82a5ab12955b53) (k 8 15 0xb299555534669d43aa551d06560e7a1487a96a62a50655694a127494e8569d43a95aaa9c2652955228b1153559474e12c85597232a7cda15a652941d465568712253a194b952a7d024f5310eaad294a10cd5694252a7d1619b1123a811227512653a94b13844f4ad24dc25894aa94a96b3f07f9d45d96a518288315c3997305408b94c53d888ad2773d495c2252ad12956cc49dcf525588a2c453b5654d38441ca4acc767e2625c8c356c154d44492b84a5ab33f12d0f5554155ab1b8885a1c699769f30c56a7ab10a7439867096f58cfece1d494a04b10d3418db0547458ab28eab6ba27a5595269c455914b59d598ea7a812b24ea7a1d5ad5351d4ab8692b3))))
(br 112
(br 146 (k 7 13 0x2549f244591f50f1279aa7e8ba246450544cc44f5059a8d38b98e1f53d598b398ae4414b9aaa8e28f535550f638b12ed0f5566a34cc752e2f59176b8a8e8e91b5153fd291d2891da5a1e1f4590b3714750f1472212a66ab5a92feaa4f463afe5b49059aed472969bc750f468f329) (br 92 (k 6 12 0x4ad492cc1d89e9f88121c8f24ca5958930cc834f88924cbb599bc4cd525992a7d0aa89556a3a979994b2c288c14bf5da7e274528fa93638951e5a7171679a876a991d9f8a9276568b966c3) (br 86 (k 7 13 0x21d3d2fccd11a2fc7596899cd453a672b26f1782a24969619a9356a67a888bd2ccaaa5a89a4af22912b45e0a4451d14935968e49a8acc4535476aa2fcb196a0a41531bc91b2932d4496445d3e368b15e9a4329354ad17828a29951b18649a74ff4a88b3fc5746d7ea919545d1a1e97559535289654f4ca52595615454d65b29) (br 152 (k 7 15 0x529e481565494a4294a725c8f548da40966639f43e9345552d3e964999665393e1ff4f29cc312b5851d398af335489f206b20ff206569a98f0505fb905d54e45552ab592c95516551a48b127c5fa9e5295075335052551625cb12a4fa5592b5253f5388ecfd2b5266689) (br 158 (k 7 15 0x82a5a9d1d499902a4a344d454a6abcad3553a8aa1e54a2b23caa5358a9f42246d3aa8e5d90482a2a3a9521d5151b4fa4d1522a481468ea45c9729d9a23688a532b152bb51c2c25d335529aaf2b8ab3553e994226b2a4a5271256a393e5394f22c9d2c4a714f114488946ed22c4a713e7951eb2155bcb93615a441d65522a69245e5295) (k 6 10 0x54cff4149fa6b7911653c449aa0aa2a235923b6926a4cd1747535b088988aa4a8aaa4d5522a63a236524cc2fcca1ead33526aaac7529133aab0a9acb51349))))))
(br 136
(br 139 (k 6 11 0x2e2bfd25692a4c514956afe5daaa1773d2fe8a95ae42ed7252d35aaa574f082ab71a34d23bfa56cd15a99a56c3) (br 99 (k 5 9 0x24e871a41a50e448bf1d1cc56a94569557fa1e224a1967498e8a88be5099d0f2b5722e54ab5) (br 89 (k 6 13 0x732048f1024f91e29f4b50e53272744394eab24f372524ce4e9ed144989362865224fa22493cad3d24f0f5aae425cad4e96253b0ca29129bc745d9a6ff) (br 79 (k 6 12 0x19e55d245095aa92243aa0a106b923c7541529a79fe6f26695a4e8e92b439fe6114a438872949d5696b629128b07f4a475414ab6690e4c53f4ad4a8e9fea7) (br 84 (k 7 14 0x19e5f9273f29c1073d2b67e1db0c2e61e56a3b33145998c38da468b143a7a677b26630d338d8a7859556451d91d9ca3a7a94a16a1a66475559fd742b59a5c9fe61d4c4cd4b30ea62e45cb35278da3a53cc37f8b930e532b2524acbf988bf508ca4495a52572335319eaab35) (br 64 (k 5 10 0x5553d0953353d1a6923c912334c3948b530c7d295732b) (br 54 (k 4 6 0x1491e4890f2b49125c89d1e4892e65695) (k 7 15 0x4f5531869ec6c9ed0c64572a4a3b3311ba491e5251d4e9fe1c8a123c653fcad3c8cd30cff31652448ff0c393aa2a5a6649e364e9ff4918a3e9052356a61ae47f972891727f99a2c587294a8569e430ccd8dd2489236619948f1128ea7482976a9a3693a8661bfc275863eae4b32b))))))))
(br 164
(br 148
(br 155
(k 3 5 0xb37fa175d23b17)
(br 150 (k 4 9 0x2b696a1972b0a7ac353c8e98717) (br 135 (k 4 6 0x4745669eb9334a5a3695b0ca598725) (br 205 (k 5 10 0x334bf60cbdd9d3d1250b2a4e9edfa4aa18e85cd3d4330dff4b29717) (br 215 (k 4 6 0x49c30e36a1d64bf1532e4c34963783) (br 210 (k 5 8 0x14532eb0a9f592fc49636b7e0d3d2e26185fad52518a92a863a2d5258d94f30dff4b) (br 90 (k 4 9 0x127125181c78bfd0ed5715963a4762f4b) (br 80 (k 5 10 0x8db34bf59d3d49c928ca3ab42288c73497a18b1d45cba53dff4b) (k 6 15 0x22ea7d14755d4acae3254d44ed4f58543aca565f92551706516ce514755d56531525a587fd2c5224b4b1e925314a2515615452724a8b9a17fd2ccbb9)))))))))
(k 6 11 0x454629155e5475ed6453ece206ea5f94f225854acbf348bfb8915accd41a54f3a8bd4498b4d12b5c95d53c5fad5256d59963869d2dfe42e6f1d))
(br 168
(k 7 13 0x2bac33348e9867fc94668934acad619354adfed4a84baaba3366a45cb331c66a8a7fa051d1a64ab918e95a2ecc9174ad2ab8b149f97a63a56aedb43fe4a62e149491b34d3f54c949535ad239294e9f1558da1e69a468b9a9291632ed1587cd48ecfd664a4999228e9237fa25a908ac3d639aa7f4f23655ab57a31234de56926ab90c35c9ff1d29eaeca6564a45556a92bfc3c8d25aa945aae58f31)
(br 172
(k 7 13 0x145315524fa3b3f494a7a7a53cc32d49f5c91b43e4b350b55c92527dfe8eb1ca5ace9299a52d0b4fe3a61c5c5c50f4764abd1fe9491d18b292d4b39f817261ace1e9fcec9294eb4a0a5ac2c4951adcb22b4925aa96b1b23a13f6f5a61f239a85aa9f534d44fec29483a950bca9abb2514f2d6a63367eaea2446d153fea69fabaad5e94b22d2507d694155a55a4fa3a92d74878b956ad58f31)
(br 148
(br 139 (k 5 9 0x2a491a6a8d24a812de9fddca5a7e62a4acd30c52d4392850f1e61b66235034b4b6c31d) (br 146 (k 5 10 0x82d76e28eaf50f14b50e3a9ba1ea3a473f2f6b8a8e5a5318da7e87cd415a812357246dfec7) (br 97 (k 6 10 0x87a7ea993d4093d45cd457e36b1a7e8790f4085acc43893a43ab4a145cac4d52b87acc22d0f5696f2a454a0aad28662bd) (br 90 (k 6 9 0x123354fc286ad7f97287b1c5c98a21eb9a7a763151b7fcac2fd8eb095d34d6d4fe571d13148a3abd) (k 7 15 0x12a62ae44166a5eb34573fc95a1e9fc743a9623fd52a99756153d9a895aa50243d1d3fd662baff18b1d638952cc7927a511952dd896d18a9a92b3117266cf7464d48123a7fb1f2a29f354ac2e69e7facc7f972c7bc9f48eaba28595b084aec2a2c770a0f3855d53512aa141662474cd62a7a0ffaecc53dbca2c2a4954d4bd6692b53dfe0d3b4afe82cae3aa7)))))
(br 92
(k 6 13 0x528d32b31c9597e2d512087a5caccd62c7429a27cb320445a9979a2ccc408d2b530e562d58f0524a4947d2d51230c59ad67b35)
(br 84 (k 6 14 0x46ca6bfc8133495a7ea514abd10246d15618a753cc37f83eda4591c54b35038a8a40956a529cc33fe56598c39a98f0512b2cd35b0a6e7f98f1d) (br 68 (k 5 9 0xff3344d53f43872669ff1d116234b1534fa4fd4e99e2419ab19a89134b2ac4a0b79) (br 60 (br 166 (k 5 8 0x2c4a1134bf5b53d03995a8e87891b8a545992a7d) (br 130 (k 5 8 0x40956a29ff2b2cc3fca55aa4ac70b529e5685a7735) (br 94 (k 4 8 0x135a792b792e28a9049aab496b532b22b89) (br 82 (k 4 5 0x2049f0d264515dcb1335) (k 5 15 0x27c12a569d515b399abaa7a2e8d21a56240cd427d62dc8d240e541f4952866b89))))) (k 4 7 0x27c95c151d16a9ab1282a3ac71429595abd)))))))))))))
(br 112
(br 86
(br 139 (k 8 15 0x48cb32269654a729d13b875eccd0b320d3a66a5c2a5394e867a46499669d4b99a9bccc4e52667859a4ccf22502126b333c8326c87224974e88b15b45907232249733cb39489b9b89b25d72df1521ed2920ab31a4a92f4ca9b833ced4f276a79bca726c52966368d244a1c33b35021168929c9733ca92c44bacd3a14a49a1d052a572bb0aab345d94e44967052550225494b344096705328b32b89f2c53a24c9b2c49d2ed72d3) (br 149 (k 6 13 0x9d69d532a691bfc2474b45a7e878cd2fd766985897ebb34cdf4f17615e46a1926255a6a72a6af93129622414b34f66a8ea7f3308b2fd5282a364c4b14161e48d9ac30b15e92a48e3a87966df) (br 154 (k 7 13 0x44d25855553d4453109e4894e7fb34bf17292a7aa4a2217229145594f6d20f465be8ac99b0f4453d3feaa22c9749cdf1168da62a982a5446ca73fcab6692e5a4a74e8cd2fd529f089164a2a6ea9829fe8eacc37d6237d2a5497ebd) (br 159 (k 6 11 0x1fc24e1253a669d22c66a5c5592a4e962d31be9e96243acc474b142dbebd06d33cca8d972555452aa3506546f4a289159a4251d4dd3114f32a132946c1fd866fae52aa9) (br 94 (k 5 9 0xdfa9d2c2ed0f5934c37d2e4590a48a546f976b12a445a36bf) (k 7 15 0x1456793c8b54d7712e448eb2d4ed372f3311124b99e98a54237056791bb4cf43691267afc4492ecd12e415236f8811b57620a9e90e81248b294884ab2a9a5288d2c4a99eb4cf437d3a0be814dc9d3fd764bc14949fe87a4840d14a4a7a42e8a9d4dcff2524e9fe955490b12a43a0a58c24409fe5912a409fea94e6e234c2ad3a43a5ca993a4baec4baa4458de4bb7eceb3))))))
(br 146
(br 102
(br 74 (k 4 9 0x54d3f48535524a12135526b0f1131d) (br 62 (k 4 6 0x1565b962c71632127317) (br 80 (k 6 11 0xcaa4ea9af454ca52eca75ed24559395ecd442d7a4997661a048b24651d55a9a86c713757e72aaa3b17) (br 44 (k 5 13 0x90a12610e4835da2aa529c4a4ff204c74f91e489162ed4a31d215b94e4156289) (br 38 (k 3 4 0x29d7a4856289) (k 6 15 0x17a811e440a9491098a2a7fa7c8f5e9220d29f5f96e5550f5894e2b682d1d0f52a24555395e8bda4a6a555094e64227e2e16e5894a89638d4645055da1e8ea7241))))))
(br 111 (k 6 11 0x5d92e61c5c5da72aaa3ab30892849b5d95659b1c87a3a9516d4558e4f4895990943d2ab122e2ce3a87ae44a97251d0f10f1d4483cd2c84a5521328ab294a74757ebd) (br 105 (k 7 11 0x13916679104829363c9648921251d5543d12b11663693e58a44878891a5094a5628ea545c535589494d67a4259753d3d4aa842aa87a247f2c2a7c2d2a2aa87a2495588894e46590af4a9a929fa428b887a96892c57a22566b9) (br 75 (k 6 10 0x12146c9088d59ae4a10832252946d0e90942bd0fa1129e9f572468b92cd2a5592354d155285dc8c4320c7329690d0d7ac7) (br 72 (k 4 10 0x8ba6a9097e9ca1248512a52f4a1) (k 8 15 0xa9a062e5c642a512d4f8184ca8720c932e420a848f73ac3ab6895288727c9329d1ab313d2e2adc148d59a84485669aa2eb1030912875291a20d3621d3e9096250af442c8720a3caccfa156ada7f43176a3a2b5348c18493224a15dacd4a164791764fa1e55a243ea851a2952a1365293e8914a599424faec21ea5214c2931fd7248c8da76a19665553991bfcb8a424adb4449429cc556222b715545b94a5d9632314bada7e91d0d7ac709eacc9cc85763c8c75885da1e90a95124a83491290962bb5e85da3a41acd428b))))))
(br 92
(br 97 (k 6 11 0xf28d9fd2a0febf2cc834694249aa4a7a7a49a5c4b9be5ea2e8d93f46e56a3a724154b8e93f14b3da4636cac95af61e9d) (br 111 (k 6 10 0x5da8a8d1762b99ea5274958b2950b12fe7220c8726d760fc552065717059958bd48517418c7484a95dc2c204ab4384ed554527f7513b674a97f1d1354a962a5a564acb15e9530f) (br 139 (k 7 15 0x9d286a5a168e9125bd6627d4a52eb64ac8391b1c4faaa2fe3b3f04aa3aa5a742753e9ccf4894bccc99a46a5867296c716243a7c82aa5214e81acde4990e4bacc9f2042a90a1b14a4e8a461a889ee541bec49e8a442984b39f65abb0b395a3a0a15293a4bacd76d3) (br 55 (k 6 11 0x16654a42bb4fc7908d285662cd3e46cb727cb321e3f85f8da4ccf12b8297e19e428daed533329e242b35da5c2ecb15997ad3) (br 62 (br 181 (k 5 9 0x8920b3d13e878fe4a90a27d532b2fc2249363a1e428c72552e5c46956d762cc9f20d534f) (k 7 15 0x13e4a8f242952698ff2b1769c8c724c8534ca92ee574f0d32a47aad8d22043caa4d399a249fa56908b2369a640879175522e23d1a454d6e9e2cc6d1e47f2149734c810b318e0a3caa482b1ca7c870e650bb1e53e4a98ebf1524ad210ca9f2a434cf69e266a934cb331d124a97f79)) (k 3 7 0xa797e9ea570548d1d))))))
(br 152
(br 74
(k 7 14 0x1cccf8d956a912b4750f1e51b54ccc87a9c87d3ca98a99490f30d1e8d9fe8b14e619563548f2ad1b54a5c4a6564dac29e8b1a795952666d31623a844a52b13349b284b329516c72464cd06aa883225552a4ea2930b2d244c56564ae1e116a92f63adf)
(br 56 (k 7 14 0x4cd6229d769f14ebd0a7285763caccc3266598bd26cb329d762150550a2c29c8b2857a2054adf25c4e4539e4895e91b20516cd0694a562668414a28a912368ea46ac4cd16250af4b3458a51d485224cd22ab12f5bec7) (br 62 (k 7 13 0xab129959374a56690aec59a42df14a2ec8aa969e2a6919668aa95bec722a6988b25cc752a3450b545d9666f87324c9f20c3ca734f4a487a0a8ab7d8eb11629aa9246a422c4bf2dcab37d8e40b34246c754c44a1667a3cff4a69e20c8eacd236f923539292058623aab204b0cde664ce36a9) (br 44 (k 6 11 0xc70d53fe569fce46917e1d60a66aa4428ea9a9ab292523ad243c92e2daa54589322d232cc972ec90b4d4e1cc59952d52051b998c2a95be89) (br 38 (k 6 9 0xc2a6ab141454b34d51526993e4098e8d0df29d334762a9a9aabd0bd2cdbe2723caf59a26a89125395d85e966df6386ab3552a1) (br 32 (k 7 11 0x2a32b525214d4014691fd16415be53e142a5be53a663503d5d475455056f8bd5252153a676d0bb529aa2a6a513352cb46d3555266cf4a78a66f94e618b317aa9b6861aa46a5c53f4d4a99e84570a2f6da9eb7d8ea1) (br 26 (k 5 12 0xbd4fd2b4845290230abaaaa3aa3a8aa257adf0a944a924097a90ccc5d8c640a424f92169a9cc3) (br 20 (k 6 12 0x37cc329c95a9290a6a14a8b14adf29f0a89052aa4451b4819592b54d3e9aa4263cf454962225395e854aa230a25ab55) (k 8 15 0xbcbf0cd2c454a9263c16566570a2a4c75f9376d11a6a840a6a791254b3d0bf4f4cd54a72a4b2b551be37c8b1a69e2cd1d15d4e29c95a9290ccc1d57adf0ff298ff1e8d34faa8bd2342357a54963550c222956a5ce88b29c90a7f3337e7a3fc95a9290966295025e88a45ccc2054a6697adf17a3369290a9eda8926625aa5459be2c4cdaa89099a82cad3db68444581e57a52a2c8a998a51b4bd335be0f2bd266a53572a1aabd308caa2c528ea3699a42952df2933330d421d)))))))))
(br 158
(br 74
(k 7 15 0x85a6a88aa44d6c244da49fc24529434cd69598c73d8b4cd5218aa4667888a4245aa469426aa2c645a36a934c79b8a0c67a46524c73a854b7d4f33d1c1e58123751bc8d5b88df336222264219a7960461237514847234893a664eac69fa3761485522bf6146d21b48b3535774fc69a4a532b19a3f8a54b93a27f0945d8e9f)
(br 80
(k 8 15 0x5a495a7f394249ca5222f394a6464ad17b4a04b4a5245d2b4fe725a53927e8ba730936e145d96e5598658c8354cd36386397ea55a53f8b8b79ff87213452ad6749037cd3a291e206c26ac5ca7902c74fe7213e459e469bc89f88da96d2491a6937128e4ad4346ed2248c39e47f2ac55da512256791a622544315a4b49269294cd419c9f3289aaecbaa289d1762a111a29747d3a8c35f8a4a134d4560a22d1b30c5d10459a2b054689748c88c55356689cccd1729daaa9)
(br 56
(k 5 9 0x9c9e529424693eac42ecab248ab848f214cab44a94539564094acd)
(br 50
(k 7 14 0xfd4746cc35f8c30ea252fd1582841a561ea13054e4820d23faec558e6670a63f9d4ba30ca733cf27d03ac54a7548a70b7a68ea8aaa512cd0a71fcab54b542ae12484922fd211045d2ad5229cf21275da7c93accdf1524250241482e14cfa49492a5599ae743fcd546d765f85763e1cab44a9431cb344a72b88f255a8a1128ac152313e4494aa28d23a9e44197641175529d)
(br 38
(k 6 14 0xea7d11246b542fc4f174fa0f34d5545f8f28d07d959765d0fa278f2751b41e69a468ba9d8a8aa9f43e9b4759aa8a174791fcab6aaa422a6aaa512cd)
(br 32
(k 7 11 0x3ca946923459a12b13342e8f254d1751d2b4260a235911e5058a8834ae6aa922e2c4cd2950620c7a1aa4eaccb1338a7a382360aa927455334409522a49d8b98e909613fd1b31f0ea518ed55d8638f2a52c4ea89)
(br 26
(k 7 15 0x1090a5234cd2c53613647aa48d3545498ea53357e2914a1d45f4a5524ede431d0214872485524e9aa66d241020e96e1e893055551530e75548a96a9355246aaa59a2a4298f29f33a2a83d309528131c699be6698e3ce1cab528ab1fd3a89)
(br 20 (br 68 (k 6 11 0x22a2fc5d1e4533a99aa9152d50d546d09415524166a90ac454a745498e07b5d96e812a47a152bb2dcc72981eaa42999e9fd9956a5) (br 88 (k 3 7 0xac94aa91a5094a521) (br 102 (k 1 1 0xa9) (br 106 (k 0 0 0x0) (br 52 (k 0 0 0x0) (k 5 15 0x9b23c8b117914b57e27a422eaa45114e529e45d96e55952810bf4845d1e5528d1529d)))))) (br 14 (k 6 11 0x9aae2295536110554854c1591054515299b4914a6693a6aa0aaaa5a109b4a0aa51523aac46d3347a558d289) (k 8 15 0xf52d416924092414d025597f091e45fa5a1365fd2579828a73caa4a48f24085d1e459c8b8a94abf17e7554a34d507954b3420a3a8b5354a4d5bc8791a53514aa9b0ac4548794da7436a6a8284ac673e893052664188d36c55520a6a918754a34693a845ca73aaa5aa10954a6a34a927506d58954d5668a91fc8494e6faac694e9171a666a7cb337c95a2e4ad5241469da4cfa485511479c29919ae742a6c27fa36638ff46cc729869bfcafa92c746c7b872ad4a89))))))))))
(br 80
(br 164 (k 7 13 0x2ad8e6f844d554528aaa9d4d50fa84a1e9ca94d74b18556e3abaa52424ca27699a534b42e9e4a4a5958a765c32a747fb3a544b8daa694a4aca51ca5246c8ea52651355d954d515b84adaa544b3422284995351d4d5448bb3d8c70dabb52afca8a8a515434cd5584887a9e5fccccccae2244509e093b52d0f46d47515434d52bbf8b32254d2951b05) (br 182 (k 5 10 0x2d282cacb4e548292c41657115c48aa733f10994a2b532224cd3f8493f2c67355) (br 188 (k 7 13 0x445695c4a927f094e422e568b9174258e599294775a14e37b54752949ca3a65273555e90922a82a12a29e43dca52a44425a4f39b88b2ca5154753911b95a7e8b91bb4a4ea9afc8ab355224695a8ea9a376728e8ddd48dc166b61) (br 194 (k 6 14 0x2a569255512a69fc2441ce4117b3cd555514aac458d22ec69131db488d1a18ba6a574748349e724171226aa9a7f4f37c9fc5e5245dab5a51149c94aab534fe1361) (br 200 (k 5 10 0x28a4a8fa8eda45922aa2a6aa929e6fa2f29252a2a3b092d2e0b3231311548952a61355) (br 212 (k 6 11 0x1123dafcb3ac48a912cd60d4b41424fb19ca22c4a528499459d394166a26abf33552b89f42f5995c535446d227e6aa6acd415524fcb19ca1355) (br 218 (k 5 10 0x17f09163391be254bf2c62eb8aa65d5339f8a9a3699a73679aa0b61) (k 7 15 0x4e52951454c54b49aa51e733541452cbf235279c91294a0ac495341612650cd665394166ab88baa2abf26acd549f445e2a45c1edd4b12fccd9aa3a454d55d51d13b356255253d179495345d1d84a5423ab8c54894d511b48bf312cd665055489fb34bf52c95a2e9fa6ab19c9534fe1355272949959aa128291d4d5294a89cc252932969162c6c2441ce6abc1))))))))
(br 164
(br 62
(k 6 15 0x63984639666f8bb1ada667242599be63956730b3829be63a428b0ba2081fe6e8d9febb2dcab829331cd7ea92441855294a54829212ad4a4a90e9d14a469224a48d4ab540ea94a6aa924512cd)
(br 56
(k 5 11 0x2fc754d45d8e66f9a648a95050c71b4752449752a544aa0a9d18e2553ad50bb25d1253956cd)
(br 50
(br 68 (k 7 15 0x2fc5d9225498e43854c146f98e872ff3a2a4c72ff0e414c721cbfad956a518e19c8b4251b54a545585d255529d10e94a3a2957e4a8952c6a3dd5554fe429aaf46387f25c2546c84a369554b5429dfe8d88794e5daab3b1771784a0a4dd278e91737e52cd) (k 6 14 0x5393a2dcfe498931fca21d4930674ea531107c4b234f61870f244756790919c28a74daa92122c8a23d89d34af448952a514a498dacd))
(br 44 (k 6 13 0x1056aaa4912f48299a4148d1470a4143ab6a9446d8d1ccff23c1ea2f29548a5639a64d5095e8c76a8895559a95) (br 32 (k 6 13 0x4d41870aa51546d234cd2f44b43ad51d4335aa9aa0a3a8d46aa0b6d19a529522a5091e8a9294d5694a243d1d1d51a11d4492b51d1d20d3aa92960a95) (br 26 (k 6 12 0x2744895234a529b152a7a525309d54a532b0a53557d17b550f48d4a85d9bebd27456d76a5438c292aa59086127c9537c5b54a3692aa912d54b560a21294a3a9a8f59124284d548d4159a89) (br 20 (k 7 14 0x18ea52a4bd3342fccd528aa468a51546d234cd829ab8514d4452b4845f99b1d0d335b49aa47509c88a9294d5288bec84d55151d4a51a11b3a9122253aa9204d51a60a9509d244274753560a2752aa914e5db348ea42bd449053365755) (br 14 (k 6 9 0xa91d43d1aa90a6abd33421eb65587ab6afa82a94554aa984a226a52a24a94a47a0f6fa112a92960a95) (br 74 (k 6 13 0x1168daa420cd529cb72f536b08b395a744ad612fd523914a5e99a59c459aa3a2a6aa4cd1737d21474612885499b210ce2ac751a236a93560a890cd276d2224cd2feaa2256153cbf4ce0b090a329) (k 6 15 0x66aa4828324e85a46872228a255a9535154d5025829aa1e91a3a8aa6697b550bf335aa08b2d4454a1d4a53360b6d))))))))))
(k 6 12 0xccc75054d4cfa8e82c85110bd2ad122253a2256369099af3154d505445135922ea69274feb2a3ad245e3a43c9fa5d1d51e6a45e0a4fc8a93a44da5598888b90aa42c62ea9a42474b14867f09))))))))
(br 98
(br 136
(br 92 (br 139 (k 5 8 0x99a7a9caa35930c50858a6eaa32955b0d14a598e4e67f4f) (k 7 15 0x16b3f1225d83d9129192e55ad44bb0c7d0a533b363eb7e569512e2569c99c4aa429120b0f5a833ad47d10c9d5d9a620521294b16facc879762d44edf46a956a14a8952864210f33ccc4acceb530c9d46e0a4fd1b4cc4c56aab37d9aa929eb58a7c14fa9f1624ac98a46bb4e433c74399130f0f56ac7)) (br 84 (k 8 15 0x1226194a95156638e6204a52ad170fb341eaaa5aac495c8490895ccd4b37c949573f31cb1a5663dd517668bb37cc78290c8797626cff4742fa2a4b962cd5a85f3350f3e8b50c6299067d2cc639fe59daf0e4fc6331c832cd2154d2b6f8a9a569f8caa2a951d998cd8b99ca291e15b3337e6e2ccc394a2e30e425ad172c656ae333a993f14f66c5e462e282a2e8114a8f1868b99b2995a2c43d867f8a19087d4a887b0d2782a7449a86418ad59d2b4849595ba3618596c74954d212ec61cae671b) (k 7 14 0x4a56a4a52ab312a2c94b94ace9ccad1722e4a8a25ab34669feaa96b2109f31d2a5356d6686f99a9513f669a69f16a414876fb1c61a9f1748445d9a9092b5852a8288ba54750eb050e4c259a484aa42b522ca730cdf45e5245c9f097408959a4da5154acd14a6ac8672a10b54aa4222d05485428ba244a96a6391733cb394848cc45abfd12555172d6b214ac7186aac5cb50a12d59a61c8672b1)))
(br 144
(br 92 (k 7 14 0x2f4b5133294aba68e430cbd7fa2f710ca45d7b5917a2f7422f4bbac974559175e8a5aca0445d8e429226f94d66ac44a8fe45d7a45cdf2e8b333d632929e998bb8bb544ccb5959764f8a79127d494a3ad4c3b48a4a8f691952bd085b5552dd2b596844faac7f2c2b6dc4b1a683e8df4f257332d4c3988832d59f05) (br 88 (k 7 12 0x1648323637e0a334ffc497a1fe8d94b69b2922892aa5a95546c8b8289593f05c48a55b482b1331336d2a909bad5694b68eb1861d1d173feaa46cd3334c74183feaa89144154b53f5916a6fa7ea696667ca49daaa9b8c737cd38593b30e2f39) (br 72 (k 5 9 0x514e5712e21e92a9691b3fd7aa94a449d52d524e9d94a5ea523f99a81) (br 68 (k 6 11 0x952ad4a9384aa959a7faa482852c1552caa72c485dc16b24aa042ad4a50a4e439febd1be5ea2f29) (br 64 (k 5 9 0x594d5414b2da52913b5c4ab52a4e2cdfe1168dc152966986a9) (k 7 15 0x10530e5592ab8ab23fc419764fa6c4f98e7fd3c5da4e7f98e8dcae0a106a53fcc35e8ff49daaa9095528a230ccd15912b4982ad21e8a296a95526a964194a15288726d7b3919b291694b495c14bd355521c8a55c4d5564b29ca52712e294852a524997a6aa0d522a4b20fa22d4aa90a554af4d54a656295293567279))))))
(br 148
(br 88 (k 6 14 0x1235aad2bed754f37d5259cfc448b94fdbe22cdf69af4246bd88c4f668df5c8b57fb1c53d526f8df6393e19a7fad48b16a3e9174f37d123fd672b1226f92b6698717) (br 80 (k 5 9 0x2d4c30bb40c5cbd1025b97a6fb1c9f1761235d4594e57586415be4762e0f28292a8ba4d6aa9) (br 72 (k 4 6 0x12ab327cbd3546a828a049f1a59aa9) (br 84 (k 7 12 0x5cc15173341447f9d4ad564f229e811131d668b54a92782cc45754f988a237c7d6c482d74828b95d53d2b712fa2f5865a9593342ead33d408475264099eb5102c3288cd4f4bd6fa2f61079618c34594e5a91d6fa2e71) (k 6 15 0x1a47935420b5b09d455988b986b6cac416e33d1044756a894a96e30d362d5252f51730c835593e811af5a986112b52146f9a67959834902b5494df6397a4953f311564e98e5e93e71)))))
(br 88 (br 152 (br 159 (k 5 12 0x1022e94ab596e8aa373b35485a37590b585a2b532162a5398a90bac9ab47) (br 149 (k 6 15 0x14a44df4bd414f2e48df4ce5a4594f5acdf31d33c4aa431cb534e0a54d4531cffb8da448a66619be66ae485a768ace51b) (k 6 11 0x1225caf414e9b30cff5eaa43fcb95eb4ccd2d42d512178829e9234ee9e4155a3ff0a3fd272e6e215b591e4a92e6a6c7))) (k 3 5 0x69c5c9f0938bb1ccd)) (br 152 (br 158 (k 4 7 0x9598f055744ae0a63d353f0fad5) (k 7 15 0x1335753f031eeabd534d54752a1be5aa56ce152639a65ec75233fe962b2bd18ea9acf4d3c8b531e0a66d3c2d4df6393e2a4c35ea6c30d834a831d834aaf69a5452d10e3a6a82ab614a98e7fc74bd266d5a585ea554b204f2296d349cc71023796654d49115991f55269ccc29b0f49956b5152c3828b54cd055359b2b)) (k 5 12 0x28b65534d509fa04452f4698e9aa85a1c0e2a89e4bd8b9aa8ed64aca9b3d2c2cd))))))
(br 106
(br 132
(br 92
(br 95 (k 3 7 0xbd4749127d172ecb5) (br 77 (k 4 7 0x40a2467cfc40c845899f171395899ebd1769f) (br 68 (k 6 15 0x5549f2ac20ab354da9586b63f9564892a4fd2427d9a5892254aa6bd18f15ca54a8bb52d4fad957172b652ec33f) (k 7 15 0x59a4c61242bb2428ba7eb133c5e8812f6c24a9172f458cfeda12b51a49045d99e4feda22ebb2a4cf24c7f19f3f0574cd654a551a6c843f99ebdb08476c2397369217667c5cb0cfcbd484aee7496a3aaea73912cac6d5549dd91748549d482556652a46bb24291a4ccf1ff2e65))))
(br 152 (k 7 15 0x96aaa950aaa5a75615a14a5054a84a9d5a14a536a9204968ba4d94f2ecc74ab52b12fc9096a639667d25a5353b1555497b05446922f4c7164752da96f149f244b0edc176b5c2a5ab0dfd55a99534ed299f8cad5401535295f6ba89) (br 62 (k 4 8 0x484b10ea23ab55550516b112451349) (br 164 (br 68 (br 136 (k 4 6 0x4aa0aa92671710eb327ec7) (br 72 (k 4 6 0x2bac8aa2bd12b17146a9) (k 6 15 0x49d334b5769caaad0a165549f3fda1ac8c2d863a194b5b2a0a816442054656d1d4fc3e144962d4621e5052093f388b3a0a81e08bd6793358ea751))) (k 4 8 0x9d09488b2e246c2389667554481)) (k 5 7 0x2dcbf2c488c5c88aa240962c729b2107344962b3)))))
(br 92
(br 90 (k 6 10 0x33c5199a828f24f52b25b4f9493f4b4799c92b42c98a44cf2ee42a929e9da3b1719e5da1e585310e8268c3394848204e1eaed0f9e90f10eadaee560a35da3a95a1f5b2ad12b3) (br 139 (k 5 8 0x999762f5a73923aa7a7694d444499e94d246999b1127e9d99b21) (br 62 (k 5 9 0x12b1944499e224fe1546746d215da7c2a8ce225a62254551acc41559525219e9629497e95) (br 55 (br 174 (k 4 9 0x14b565534cc9593e54c45494e52124729) (br 181 (k 4 5 0x28d0f0d2adaec9aa929ca4333) (br 188 (k 5 13 0x8ea47314452108925c9359a569097a4f99a4850b5499e2cd212a5774f) (k 8 15 0xa4a6682cf4aca7290ac49c8d2894a448c90cce7a4ad39485624e5125245747653cd2429c91d949514a662484579e9314e521998a44ce56a99054ce42949842c67e95a422ed2ba491d48d355453948666485394a45da67314f4522629ecad29484c3bf14624da627ca95da1e4c5494e52199ec495a429884ad62a8cc52927ebacf494db451a16359766797d22d269fa313f59a425e8599364faee579526a2eca995a922cca7aa49f8884996267d3e4387)))) (k 3 5 0x4f4bf4ad3920b21)))))
(br 88 (k 7 12 0x89242a113f55642b68ff484a99e913390bd4f59a4a92293ca466a66228a353881244fa638bd5a8d329d6b4cd2d0895ead6b227e90ad5332aa5096a7d9c8a72d4b394853cb5330958ae895aaba30a66670895a8b5aea671b2555331) (br 84 (k 7 11 0x1273fd432119a3362252cf490d648893a334ff50d248927a66aaa33643390ce29d422c9054492a294cd9f8b54ce365e45aa0b154f453a848a9649590cc453936136a7ae866a85311c51d19a915aa2f29) (k 6 15 0x2551720446aaa4096b3128a4ed4f49cff1665a98e8bc46924752744813a69c76927fa4eb327c5a8c2c7554939fe45677219c8456433909a308ea5917a4a9a4309228998a52a1)))))
(br 92
(br 94
(br 132 (k 7 15 0x13910451a0aad2fc4f8a2ce42a6baa4c7491b084fd469b4175226d23cb883474915f84b8be3698430d444aa0491569fcb2a4a496528294d4b5254e4a25f54d0e52914662272569536140898ca48ea9a51206a2215221a7634a48124642890894f9238e9299c851a88824753943d42489714a49190a7487a722546d4d92d26d0f49482415121b4894155a2757eb124648552485becf) (br 152 (k 7 13 0x59b4c8933cc6aa25fac2959052951234c8a5899f3323a66858b4d362246b42ccfa7858a16d3162438fea35697e2b4569629b162bf224cf37c9444aaa9699e0d658afc4292a58cac91a245fa46548a24765aaaab6161632b53c95a24cf87b7c6f94635962c3) (br 144 (k 6 10 0x20a569d1fc8b9be890de619beb31694493aa513929f558ba56162df85cfc6193b49e167f95553e2f4d13e275338ba168d9becf) (br 164 (k 6 13 0x20a8930b7aa68e2489536128a9aa4b510a3619be5464b710355353a3fa8450d2b4cd7eb384ec5cffa599b39) (k 7 15 0x26b3909ac5e53912042c6f21953529672a10fe45d6d4e5a15890369012f794e94729618bcca5be99ad371094a6b39588b3a0a32a9e5fca6e32529a9a8b1145894d481c889d24a5fac5435522e85abe999353363a2968da7f2530cdf45e53611554dd458b9feb6955c8891c5d3fb0ae22f2c3574df2c3175b458c9653592da2854ac8af29a8ff296a14b64a645674d6aa4d4dcad22fd432564492db65351)))))
(br 88 (k 6 12 0x8910a6d088ab436a24fa37a666fcd45156541529445333e9bf2b1294258f170db2124a2569ec8662ad917918df1bd1281) (br 68 (k 6 9 0x1494d5210410c642152b5988e28d07f2356a928b545d254252a15443a1e56ad46f9aa04526a24889a96a8117662204699c8ff5859184c7461c4f1a4632674d9093154a2f05) (br 93 (k 6 10 0x5aa668d25c4ba7c9a8de28c9320cd34ba044b8a1946974f90c4f97c8ea224a66a23ab595a2f232224c51a6d) (br 73 (k 7 13 0x4d43e93f2b29e95b1c4a90254aa69a8b5958a343a2e4d517254a91ac8c41865134ad1c4835487d0dc6f4f87d0ca3ead50297043e7e188ce8d87f39ad46f2cabaaaa82a43095489595a9712e56b4c638b82aa129719d3e5f) (br 48 (k 3 5 0x7f4a54d1a505) (k 7 15 0x889b42b53e9713e63a425fcc52313d4a53337d091bc6f8de812dd52234b76384ba34872052a256569f437ccd094f9fc14622228ba3487f1055f9490945e3a829340ce379025ba12a9254319065bb1cfe57)))))))
(br 94
(br 132
(br 146 (k 7 14 0x26ea8942989222be892cd63530a182aca48ab34919e59a872115b48d43ae9654a67e42e93390bea264252673a914516f94cc6baa48c5af6ada3641ca67f0f0a2aa294d746393b3f52542d883fca2c4a52a1c88184515a4a349d425fd7549b08a4a85b126761408b548c742744d97f2d0f4b5489052455a254b13c8951310a5a956ac5022c8cb71) (br 152 (k 8 15 0x524ea94dd45ae54a55150509b4a56a52a0b85090aed6aa294a54d2182a736120a3adb4bf0a14b4aa18e51a852d25aa93a85dac4bf146792a42c6a72d4294a0675bd2d58953535260aad3225da5a5aa524a50553cbf5084d97e5158a54162b397e694fefa055e84811a6fb856754a3a84797655d4d3f2669ce556a4a94d48eea1e495285752d6522d6ab3fc1934a6c6c695fbfe15615d95a4fd4c2bf616a5764fc860a89) (br 86 (k 7 15 0xa297f61414294215052943d4e4c26921ec28904497594d865a910bf94ac210f1d4e4a1a8b293a94a5160aa125a829129c942b120a58ae2a88a12a6c248de41163ca9512255791e48954522224755d499946bc8d230c154349) (br 88 (k 0 0 0x0) (br 74 (k 6 13 0x4b8ea3d9044b4c23f8ea5326cbf20a2cf45484514c6af385aea2e61527a4c74a2a4293c143dca6c25fa843423d17754f0ab6a675148490a7d0f829a52d5215d69a20a4896b615463a89) (k 8 15 0x1052fd1d2c214559329845d50e66a3aac819435675773b0cb2d4cd1d2770f82a045a80a2286ab68ea9116558ca6dd4ca33c4fda60a0815673a3f8d2a68cabb5ac84ba94a66a42828a6a7e9b103a953cbf3290514b4fefe9cdf4cfa4ea98c247696c19465fa0ba1099c14a391c29391279ca9a8e8c2a513e94b1a8ec154528a5aa0a4d0a1b1b0528d4548576516c63a86128d2949d3348e3a24652df51d24f655167265b091d1394cecb495d4baace75514a4c16daa1))))))
(br 88
(br 144 (k 7 14 0x41575565352b26a56954a73550c329d529c8ff21c91448d42a96a30cdf54b72ccaf21c8f3b520a416c36d16a228aa1e4b7a260a4d20a4c76a4c505bc898a7eb5b691522b3916a82a2579aaa848a8912628abfd1250a52951365f8f22455519e9fd1ca5a8699ce5122252b25) (br 156 (k 5 10 0x41abf2510b1bd233fd59536ba3fd455365642e7f31) (k 8 15 0x5b4952cc29dfe61ab4599127f93f43d9b25056a8cd32d5360a22fad55d29d252b5fe618ff12a9b2fc4ab336118e34ab6b22fc29dfe61922ad0be5fa84f22d24f94ecd1163794e48d6aff0a76681e84a36a2d255d862ef2baa4751176c5da56a9b236558b57fa4512176ad0a7669fe4d922891fe6f9863fcce187851d90fac97c61ace520a348d6a53a6c41bfcc31361b64641a664cd272ace62ad227fa255331)))
(br 144 (br 80 (br 148 (k 3 4 0x29eb6d3569) (br 97 (k 2 3 0x419229d) (br 152 (br 68 (br 166 (k 0 0 0x0) (k 5 15 0x95a73b1665a95bcbf34df5d16b47fe545112582e2492aab35)) (k 4 8 0x456e29a97f6922aa6d253916a4d62aa9)) (k 6 10 0x5b5054951529a26b4f4ee2acd13f4e4ca1a4794aaf229b495a6da51d7192a949a859ad4df85a0b270b553512494a75296652d254ee2aff)))) (k 5 9 0x1aa6aacaab155b441485b68913347fa636d1a898a2a5ab36aa890898aaaa9a934939fe65)) (k 6 10 0x5aa6a82832b3545c8ae214e5dad4754d6c2a120a3c8355b58519b3551505508cd41513310cf285864d922ad))))
(br 132
(k 8 13 0xab10255a52b116aaaa3a52856a63114744c512a5a48ada9aa423aa54a5529512a52895498812ac40a3a82a4c41662bb11d27d265da954221f254f5492634d564409253fd424ed67a8a7e28551a4c7450a6292ca5124948294aad14b3d4fd62c711d4152950b22292a547529a88bb8885dcf55558c5c4c5524a9425594e2553d4c6c6294b54c525588348e29ea4ab492aa513d528894ad34b120a4acc57629a9f97d98ac6ab21)
(br 136 (br 88 (k 6 8 0x2a4c726a9084fcad3d2f8da7d18e28b394a67a5a529b0a84204ff4f8814a4ab8b8ac8f294a2d8ead) (br 72 (k 6 12 0x29c6d1fc795f4b504fc54a525e923691513439145294a8456c2936155222a4a94b49b6a841c4a15494966445de53912b299583a9e4592a44aca66b3122e0fe813fd52ad) (br 64 (k 5 11 0x11748c1fd6a3889b311f425c6d15498ad505255262b4ab3f9235d8bb15d4aa1) (k 8 15 0x12325cfe8d2461e96a75097296c2e08e211a3a9b4970eaafa2ea5a4a540de511b5268a8fe5389330ca73889a254b20ea2e8e27f42ca73ecc415e529b9058d9fe63ab413e5283b2b03a63a48b21764795656a7e6a30c559769f3689f18c6d165394a6422ee2e1269191abb294ad37c348ba52ad51763821164970e48e84910a7a6914a1c9e44bca52a1beab2d44148b45d86559614c45d0843d4756a56a4c6fa9e5ac2c4993e5aa9d52a1)))) (br 88 (k 7 13 0x22aa9d65051562251563cd431eb245a9b5d26b3f266639164d5b92257db4cac9ea6aaaa4a828a15f505125afb162b92541da5122953d4fd31bc844cc6b32110f46c8b4159d0549a89dcd5124d21e45a36ce935269c662a91154fe4a9e93f456633924628f235367a0a2c729e9f2a66231d31928c712598a7d1722f235695f24a496eac745c9f484b296a82aa41fd1692a0d1329) (br 144 (br 148 (k 2 3 0x14d4fd49) (k 7 15 0x2f88ad254a691458922a5294ea9115214a550a63390bf31d4a6249554a2422b494c54a910825f91254a73350a544a6a29bb962455a95436512a5254b591125d9569aab248a0445555534d2c481fd769f2d5124084cd136330e8b46d5305)) (k 6 10 0x50a9a9fd2414f352348150cf49e85125c89568b54d5422252b610fa2d51a228892b4ea2d4ad15b1bba8ad2868a11a894aa3a53e0b31))))))))))))
  · exact (br 149
(br 96
(br 92
(br 97 (k 1 1 0x129) (br 90 (k 5 9 0x10f48d1b4755d21e8dccc999fc43c8f24d4f4bb0293c2c499112e8b323c9343c9140921558d2c5) (k 6 15 0x13d3144151d94aa2a39631ccd349e162946f185774f0955c481295992ed4582956709059488d4a4e10bb4a91a66c144f60a5ce53450c2a50874f91ec58590b2ee2ca9690c145298b1193a3733)))
(br 148 (k 7 14 0x3f8e62c561afaef3328299d3ca7a5cafb26d331c2d45accd413f8db4f4cd4b9a663cfcae8d1a456a59d5f6197755d5f998c5516831b2963e8b129edb4994134ca70375494e3eccd9a2828a9fc2a4924091e4aa4cc486f3329d8652533505c30f12616a62c467e82943445732cd056397650543162c38da162cd732d41b682a4d75c9d042a52653b0e1eff0506eaff334e114ec387a2323) (br 164 (k 6 11 0x1535148db1551236a2a433351c2a6825a9fea291231d453fdb6126c73fcbb5fa430b2166397a8e9358d834cd68b15) (br 84 (k 7 14 0x11b11d8aa6aa2a0a31d1b4a95ae11164188b4791b23ca0b1d2a209152ecb212a2ea423cb151503f3853b47916b12ecfa13e0e86e9dd047d2365051dccccce2a510b4cea6a2842c9387a4e4bd044bccd5639888ccd155e636cd23640956c323aa3852d6d8a61d4f29c6dc3cbb49e16ff) (br 180 (k 7 14 0xfb0b28a8dcf551176a12b485a4643a3688a0a52d058eb1442d1b8e90b545fe4d5557099a891421f58a3fcaab84cd448a43fce1379514f516314ad3847fa24cd539863928e1a58a314669c2898590b43d4546e7a4d4b130ce1a89241f48933616476a25927a90a0a88a8e1bc7d29cb5858ff49d234851b4158a79) (br 188 (br 52 (k 5 7 0x1b4bd2168a94e7d17aad3146391e8d8c5485057f8c5489c289) (br 44 (k 5 8 0x45423e1691d4c47d148ac6c85aa28ab1c85976ff) (k 7 15 0xb585cf551184184b58595a751fe8da9c5e99a294b5484fa2688dcd55ab1237150ba3a962c4aba236a54aa42c518e8d911174bd488c5415fe415154cdc266a2470a22b8aba42d152ee6a1894548d155e8bd386421909f484bd13562628731f45ea2a91334e1448a41be1646cff53a2a19a5eab44d5886d255216293322c7fa9ccd448e426a2a3a94e5898a244cd2235d44a4249))) (k 5 10 0x1332ed5b4f51b4545d9418da471d22ae111e2f63655a4485aa2ff)))))))
(br 112
(br 93
(br 92 (k 5 11 0xd348458a434f15259ccc4855b5c50f52a8aaa8aa4295adf) (br 86 (k 4 10 0x2671b48cdf43d1d414b32a4bd) (br 56 (k 5 10 0x27ca72048d2845e94a891643361690a228ace490d242c57b29) (br 80 (k 4 7 0x4f92652afc85a2a8dac44594ecd2c705) (br 44 (k 5 8 0x90a253920a90aa46a91a3551b152894a4fab13345899abd) (br 38 (k 4 7 0x1f48d26d392a4bd11253892cd) (k 7 15 0x1f43ea726d0fa9b1d43eaa49493320d124147d54a141f5526aa343fd1b54a9210290c2d475454956c8dccc909668344a942c51294a72cd24243966bd0894e54a5889b29d7a4cca74b51b548d4205129c9052fd522cc459be3eaa562668cd4857a41)))))))
(br 99 (k 6 12 0x1f54153cdf2b6a8824d06afca4df87a42a3a0ab11be93a37150a547549415550ce2a8b39f8a5254f269d74fa3fd0f504de2a296a7e732ce9389b39d8c4328b4348dbf0b) (br 111 (k 6 12 0x1723c952669235f8cd2f455a94a790c2c55475516173d17e528ea53927a2ccca2a6a88a3b292b636a662947525454d1454d5616918955553390ac423e1649d569ca1ea2a5315) (br 105 (k 5 10 0x8aa72b11025eb350509f55902569721419f9cd664cd7b0b48c99a831b) (br 69 (k 5 10 0x112a4c6ca748c13344c6d2343e5253899c6d2313394c3d6208abc8b70f12699c6e2aa9) (k 7 15 0x1027f19c47929524894a9024a57b0f48c99c9c8a912a4c6c1573f13f57d476cd771ce667f85aae9185054f3ec2d15093c3a222ae2a53cbfb18e73330e4e524b142d151154d545668b93fe0aa587d589e4b3a964560a3129633652589338aa16674b61e1132918699ac499c5636a9))))))
(br 92
(br 94
(br 97 (k 0 0 0x0) (br 111 (k 6 15 0x17f552a90a1627f4a94753e6a52885295294484fa1cb162c2c4aa5258966a5bfc3361727216a3c8c5298b210ff85a8e99a531d) (k 5 10 0x15cb151c1fcbf0c2cd34e16228a923d8a588df33)))
(br 106 (k 6 10 0x4a42c4bf484955dd3ccd2a4afad6a68a9948952cc968865daa6164a63619e4f330bb8282248166a4d0542cbb54a42b5) (br 98 (br 130 (br 97 (k 2 3 0x10f1fc97) (br 90 (k 6 15 0x21e3999a5144812ca30f484f23e85a50a4c4aa42549740de5121d2a508879e55269094c3cff49a047b21e3f9feab) (k 5 11 0x42c87aaf2951c0de968f294a970f49d52669a733))) (br 142 (k 6 13 0x12d46c2965a31e369523654974918bbabaa4ad54f30eb646cdf94a8e99d2c2e95151d3340b42b8c845a9becd) (br 136 (k 6 12 0xa115631d292d4ab1885aa5a5118cab2488319d1b4b4a5548b748a542d6ce176fa50a1c5088a2045d5a8facd19ab1) (k 6 15 0x13337d4f17d4aace2e85d2067a5b88966c3c24cc32ce1eff09f2dcc33361f230cd31e1643dfe9390f30e46b10958793e5490b4a52748d634d0b3a7a58c2c61c8e9aa51025ac842d4c39494b1b)))) (k 7 14 0x1294f494d3c58c792a4d38290a51d11474814accc94a0aa3a664ce164504f95269cce0a8e9844754d8582b5263eaa48d256521749a4a5339e881414c22348ea05122050512a4092e87a345d5dad4448a2a7d2144562df))))
(br 136
(br 102
(k 7 12 0x9534c9f31d391644f8955ab4abe98a5693522cc71aa95165432916a5692a528ea499427903fa86522c8f2b4a72812a68d8c51fd39998c59e8c54f68e254ad3165216a999870f46e2a0c58797e93ad4a99f4a9a46df17594a73338591b37c9f0dd4ea922a31e72bc88b31cad48d15948df20a1d2940eb15522ac7d45482ce5291563e89a2caa53e2526a98a9ca7da6b1)
(br 90
(k 6 12 0x4544d6d2d886230a253952529094a247d285b658902910a55888929c9b3fdb68289a50aa4409164a8ff30c4fd2d6da6c26cc328a550554829b293fd1bbab6c410a240a552207d549028945562c5)
(br 88 (k 6 12 0x225394a43493652956a914a44af29c8fa94a44d310b7f94ac725223694a2a91a6c859126f966ff29a82a9552282aaa5aa6aa5395e5294886fbfc8b152a5639a6c5) (br 86 (k 3 6 0xc75492edb21c91) (br 84 (br 95 (k 0 0 0x0) (br 60 (k 0 0 0x0) (br 130 (k 4 6 0x24e53a6661b149ea52ff) (br 109 (k 5 10 0x3fc3fc53b552931cab9f97f23cce4cd3d96a36c5) (k 7 15 0x12914a4dcf499ac69faaa948ab5a54d0dfba85c6fa6c7f9bca7b1c6f91e3f8de63eec7f926534515a54a55e7c3793663e0d2ac507f94a61956c54ad9c6255562a5214a6195694b152b4b13352a52619564cd293fdaa087916b3d058ac8a947d0ba94b0e7a4f))))) (k 5 7 0x954e5295d9b6911be5d9a61be94ace9536d22c5))))))
(br 88
(br 102 (br 141 (k 5 9 0x999762a67b411025489a97d422c9355698a1aa9ad6d9d44a2b29) (k 7 15 0x15624d8e408c73551231c409aa63c9d3f9c855a7cbd31e521264fb1c53956df4cd530b17d36d56479025e98e355120456dafb5d1646dcd48131cbd9494d4ecd34fe7223d154cc52b14591f4890fa4498a58eb68ab262da678727694cfd530f0d585a8e1a70b51e0aa694d44c846384f98e5e9a7294e49ea166aa52a987a4323)) (br 106 (k 7 15 0x16a492368aa448da2b512baa7a82575415d85dc2d23415155a88726da76908926e167fa4690a0a2261f790bb34cc785a76918c590a0a8ace43494742cbe46d1548d0b4d8c52ec5dc2d2146d1516485a55221451b4cd534d54748d214550b2174d2173b52aa4858c28fab521e91d052329) (br 98 (br 141 (k 5 6 0x27f5b49c87cf4549a663ca4a0aa22d4c329e52ff) (k 7 15 0x488ab99a7b41089549166f9a61448955d222a4b7254b361ca45058e6f8814e5a62a53f13edf34d2216cdf17d87a7eb54dc2c54dbe282309bec71fc9113d9f8cec3a5aa908a4a95244ad61eff023d5242d049153d3337ca9ad61727136534549a74512261ca49db1e1e12d87aa4df52dff23272a6c848798e49dfe31e161870f42d6a69c141529194ad6244df294d331e164164f15)) (k 6 13 0x1351be538b32174387a4e4a64690a0a8dbfca097536d6a69a6c3fd1294a4690a2a226362ac5d967294aa448a92a6fb0c8aa361ccab489237f986a9))))
(br 144 (k 6 10 0x549231d5c454a04294c516a53a86162853b4762a8daf454d52639ff0513927ea985a468db3442d159ca92629334f4a114f153155218a8da2aa94e522d5) (br 106 (k 4 8 0x48c9b4550b4753d4145b53d6751229d2acd) (br 94 (k 5 10 0x48c7fa4687a2a3fe36db1fe5d1e487a3a7fc144159d5b512cd) (br 90 (k 6 13 0x27e8dbfc36c952eb05499569b0b325e1e8da46c31b6912660eb632353327a46cfe1e8290f8aa3a45887a7e5f9441d8da46cd) (br 98 (k 6 15 0xa29e942811e48b0a31b0ea5d1668dbfc9f8f28d8f66948c9f92a669fe255230b4544fd1b6da9666c7429cc33348b879ff05) (k 5 12 0x43c539be99a6b7551505187154748b26aa2a2a53c6d23)))))))))))
(br 112
(br 144 (k 6 13 0x4cd4b0d32a2b8af4a7a38a7a4eb9526aa2e4c75d8d3666730b4dc29727554bbacaf29cc549daa21a74754d4f28e9cc9e16ff216c6ae31b) (br 89 (k 5 11 0x5447925c44b4cc1a993349e9263c2c4e6769fa1693c551d) (br 99 (br 138 (k 4 6 0x4fcaed64a15e48dca539) (br 148 (k 4 9 0xa5a7ea79a659e4685c3d472171d) (br 133 (k 6 15 0x51469ce58d5542474746d5b50e1e3a9475db1aaaa3b672f2aca7371112c6a3aaaa735d2a23a9124a9425d57a2fd8349) (k 4 5 0x29650d770f47456d794dd771b)))) (k 7 14 0x1293fc94c2c2fe17492471d1625dc6c6fa161a660c2cff4ee928e91d8dd9c30693712e2aac54149b399b474e55585a375317157d3b4f8931275156ccf8e9292ce69ab7475061e7fa4f3f0cf2ef1ab89572a267d2cd35ac9497667c8d438792782a3b35))))
(br 96 (br 135 (k 7 12 0xc52c54b45449e9e25c62b354b456cedb25261a662538f1fea0de50b5e90b6390b55d434cd4b59d2452c2daa259d3e5267a8e33e360b9b797666a4f4f1734785947a1cd44a4a547666a194fa59355e4bd6694b4ce2b3f) (br 145 (k 5 10 0x46cb331c5399e53e17713fc8d97a59aecac9735551c4b6e24d57633eab091b6639731d) (k 8 15 0x54c176b34de2a90a133b50c6d85f99a6dca55b33e6a1265399f2918f5b2b315b888b2f53705cf3735a8c857619ea8cd5414eeaa1570ff676d98e5eca4bb33c564bf50d0e2dd463b1b0bb948b98eccca7a86484bda3a6e24294a925e9b7712a65ea926dd1e6636e3a23a9ba8ebd13f2115a99a6e8eacda650d372925cd1d1d6395f2ceb7b0a56ec25fdc58d2bf1d4de370b21629f0b31533456e24cd15aa8a52e4a9ae65cabea4ab22e69eadc2cacc568f27))) (br 98 (k 7 12 0x7fc151b27e93a669c8db2873f175544cf94d761e1129ca52c7122b336e165558d8d87fa5353828892169bce642b111b4a469c750523a82dc58e42d1ba989b23694a3a82a9ec7a4863c2d232930f4756617a69a870f46d279f89694a5ec2cff46e42b9) (br 92 (k 7 15 0x24f0b51d51087cd6522c48a46a3a82b1d4904f96f298da6a58a4f3f15151cbb9a88a4d5498e9299fa549a86734e0b2108d3350587a3a2b5092fd2d2a66869290975242d34b6fa8e985b511b43d0937d219ad448da3a87ca49caaa87a0a14e6a94a3a8985854646afa535d4fd350d355529546a69ac2c69c8412a772249b8792256a730918f0525287c6d6243d9ebd) (br 132 (k 7 12 0x6da6b0b20a91d453321699dc46350f5090f2888a2ecba82ca44a676a1a968d93591a4e4152323653d278599f350a15f6ba6d859ae74b55d4f9aa7f29878a89027fd4d672c4414bf36d4953e177d9c85aa529510556ac4cf166e2bd) (k 8 15 0x5e4f2a899a69ae30b454b8a0aff46c2f68f3508985a8e43d1b9490f455512aa87c6d8e458aac6cb498f0f9f89fa6b0f22d5142caca5244c6db61a70b46e422ed5543c459a6bea0a5fce43fe723933466967290a65f9e494a4e9989126c93cd5414a6163fe0a8d873245271a69b3361e891a65d8d32ecd21e50e4551b205221570f4151b6189fce52922cd324536ad2b208959678a2598cf2ce523fc9b1569144a557ab1)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 0 := hmem (153, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x300040080004000000000000000000000000, 0x493c764820000000000000000000000000) ∧
    ClosedState 116 238 (0x100040080004000000000000000000000000, 0x20493c764820000000000000000000000000) ∧
    ClosedState 116 238 (0x40080000000000000000000000000000, 0x10493c764820000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 97
(br 149
(br 178 (k 5 15 0x88a5ea5052972a91dd032f4dbb18a2c5aee938b9a2d341dc8f6d9a697) (k 8 13 0x93d6d7716e1dd273dd3469cc5150b92c69a4bc87649815dd634c4a5888a4c45814860a34c9d19a7b2b699a5d15d3974415298a8c458d4ebf9724c52758c53ddf464fd314576299895636f24a5059288f262456c6a2a9cb1a4ea2d24b9497a622a5b90a3da9c52a2a3dc7c3d91c8aa62bf12e83d39cc5fa5e49e7e8a9291064ac45855dc4595290a4aa524e7fcfc54a424aa5c97c559a136a9106a2a4e8b40d92505a77b))
(br 143 (k 6 9 0xc933c64a1e5d22248a64ad15a87897e3c9d525a66caf458592192a9c88a934ce73f1bd594cf162cda38cd5dac62a4814fd9321) (br 173 (br 129 (k 5 15 0x6729cd90fc4f17cc9334af4fccf1b266a7e679dd5f23caa99e56992bf) (k 5 8 0x12710d4319e9b58424f5d679b2bd067d544ed1cbb5ed4c192a3aa57e53893b2462324bb3f)) (br 161 (k 6 12 0x4a53320a588a64d8ff3ba9251d0f679b2bd053ca53364a1e4acfc529650c6be7f8ad9f95f3651e1fea95fb6c29a91d1cc92eeb2b1a6321) (br 197 (k 5 11 0x1911479fad3490c9334cf2f4954c67ea4a0616357cfea3aa5b77f) (br 77 (k 5 8 0x40d3f4852f3fd0f2f4418cd22c674868e27ea494ea948592bf) (br 71 (k 3 5 0x36cbd53d9c6d97e83) (k 7 15 0xab3fc568db648ec5497a6d94c4a87f0af27592569767b05343d524aa065e9b6971b65ea944beed4e1ffa30976da7e3260610281b2642a72fd9c6c85694cbbb39dc2f52e52868e7e90aa48b2f415ca754b6d7e83))))))))
(br 83
(br 109
(k 6 11 0x9792f2317698962a528240c972ed3752ceca3aaa26e83b184fdbf464bf2e25f6f61d3f25efe58d3b25ee65bd5f4fe8658e56cd1222565b548a94ac913f89dc0d734ac9f5d92eff)
(br 129
(br 103 (k 3 5 0xa2d0d314ecbf) (br 100 (k 4 7 0x444612a4ad2dc91a9a7fc84bf) (k 7 15 0x14d594a2c44bd2fc9dc141dd2298a42528ba3485da645d2a2b09a4242614c922549d45e5333da68ab15e95d35621a49f93e5f9dc609433d2e65253492a43594ee0a0b1aca637925691e1e22cd25c5d95e53511a29299889f4de76d3)))
(br 105 (k 6 11 0x27f3b1dccd4c433676099acb3642c09414866210acda2931aea7c3353ec0a8b490959899a909732b) (br 93 (k 6 11 0xc10a118491529724c899204a9266b96a8b93fd93211b2bd16ea28528f6609cc8325dfe5049f6f6632b) (br 73 (k 5 8 0x336568b2543245b4ad0f549b227e90aa4954ad5e9b) (br 69 (k 5 7 0xbf9592a90b3420d21989219d9314845f296c62773f1a564e7666c86469b) (br 77 (k 6 11 0x7b25c64931958c95e8c9908cd4fdcc95a929f99a2f6b24ae62909219dd0ca4931454a59593129643630a9254bd2fd379f85caaaa927763294ff4c4af3364323) (k 5 15 0x19a5ca0c7d21c81398b6428fe6c93a9f13a4ba54bd))))))))
(br 153
(k 7 12 0x23e9bcfcadd4cb1a7698c845068a506632b0a6bd2763b97e4ed3190a565eaec5659a335764ad5e4dd23486629da2c90898cad7693262a2aee2f63eada6e4c656d308f247454fe6e9597e2fcb19773798a76db)
(br 146
(k 8 15 0x63a0690d0d3712b2fe5240e46a0864d1c9b95b95d054a50d2b0ba5eca5734505d9496236d4a26edb0bfa3a8241c84912b448a42bb16355acb349ea7e36d374fd2ba0aa624d5b54c5ed0c5eaec66aa6a1b6e8f27206579264f956639b69fa46142bd2c2a0942c7325214d8db4851e2064d976c7484bd3242ee2a608c119c85a1b6d7e304b9b46596a636d6726e8651606c72b6a8860aacdb2ee52cd32656ff0bb63a066da4245467c84b2a7ac69928ac0c566feafb1a93b6e6f3b)
(br 160
(br 69
(k 6 14 0x485531379f98eb189dcde4258e92a9a6c90ac77315398d6c5da8a2249f98a4f2b256931214fd0620e5647839926cd10639926af5faac60c86359765168e4997edb)
(br 48
(br 173 (k 5 10 0x994d8995d9a75d5ec4195d4a9a72b0ff419a73f5246388354d435599e51576a9) (br 149 (k 4 8 0x27f47195a6a6ea2aef6517f7fd44d3) (k 7 15 0x1b7234c57b525211761b6a4a425fe7e8334cbb66922988bb2ad4b37098cddb6485568f26e50a0a4de9220d49a9833e6e97cecff90867dfcc99fa6c919274c4ff6daa626d5331c832ecdb29aa9cf4ff4be9220d239fa42bf)))
(br 41 (k 6 11 0x90d353148c908ff4c5b614a9955afc50db669a3c48d3215320d32c752521a1a6c5758e6da9290dcc59523aea922fe7e5ed6c54547d1951bfacaa4965516b72b) (br 34 (k 7 11 0x50d5b2468aab76313f9bab695ddc2fe7e5e93750db62d6a1dfd7356ea64a55b95cc49f8e6918c72f4dba1ae636cbd5253f9b841d1d6595c9c98a4652686b99475957f526562babdb1d3f1772badbfc2f73723db65e98e17666cde422fa41dfd55a9a7f3b) (br 27 (k 6 11 0x5252112f6d8dba497a9fa433713226f3b908c99fa6c63a7ea4d6c2be8a1ddfe56e6251d6593cac2658ea4a7e9097a3fdb6bf) (br 20 (k 7 13 0x418d6c72f6db0db5ed065f4844dd245746b5ed8e5e89f325476d92333e423267f371376db0e559368f0d94da6e47a929f97b5b0635798e0fab2a0d494dc98a3db64c55b5d9a72b24e66a6219f273fd31a192129a98b6ec617683a98bb36ce636e46bf) (br 13 (k 6 11 0xff2bb3148c4bdb6a497a90a7f3726e55a3c9bd6c2655618c935b8836395e5d9a72b2a6a1a4627d265e84896f274c4a1bfdb6bf) (br 6 (br 95 (k 5 8 0x7fb6cbb0cf939fe98d0c2ed07531b7231365d9b673) (k 6 15 0x41b1cbdb6d2129a4dd24a4a43bf09f2bcab29290a6c91bf97649d92346dbb1945a38db4853fdfcdc90a92c3a3c9ba9226e7e5ed6c1767d41893a249fa99273fd774c68636caf2acbb399a72b)) (k 7 15 0x2d6a4e0da30bd98d8c94b47531b67348c2635d6d97a17e4a9a7a320ca3b6cbda9a424854d24e9db3e934337f7304c4814c9429b50eba516f6a493134e7e5ed6c51d657fa4e20d3fbf8bfca6623fd31da96354c54a4cb1a8ab2aecd3ad89fbfd27a4cac5da8e36d2b52521b185fb6cbd2c6a1b47494fd2b9395e1b75d4ad3fa28a19a6b1d245453d9198267c86764555b4fe6337)))))))))
(br 69
(k 7 14 0x15b24e98cdc528b72c536951b695aa52114549ea6c191f54c97a6f2bb18af256bb4193f56e4628b2b485262769397b1f4ac66afd5619a82afe0658c932fdb76b26e9e9494f5652929fd6d732931f20b2b4de4e4ad1fbb83299f374f52926eb9c9c66c7eb2305612c2b9ab72330258b6329a286da4667d348fd6495a4619e8fdfd2b4fca6635d)
(br 181
(k 7 14 0x56458d344da568fb25052a69f8ee5b99e5489b3349f324d1926bf8eea4b6cb734e5656c2ed064c6c63fd05819264fe477f5f9111b73b4149fc8d479b8ab1566794c4a97a4f8e627d9abb24e3e36ca92f45d9a72b17a58afc9b47d5a99)
(br 174
(br 48
(br 100 (k 4 8 0x33c5ca4ebb1592c4a590a564f9b6d3) (k 7 15 0x17ebb2b5632a22465cb3643471a66dcbca2a868fbfd3207a26d0669a64ba1fe2ee62990954dd32a96049134827a995ca4f472626dcbcff28e7fc7d035914348ca197e9bd1c4dd8cadacac436d5949c334db95ac65461eff48c3fea3472864ae63214c8db26cd358d349ba5e58ca3a932b50d3d4fdfe3fd21ac848963911b695a6f815864f05))
(br 41
(br 76 (k 6 14 0x6399a8948d650b1204c12858193a4248e63430955248359d3e91acabf056bfc87295273358e9f97a19a9b2ecd34f8909925ebfd2fc8acb1f0db182bb7f86daaea9ca54d98a8a938d339acb2b) (br 92 (k 3 4 0x15669acb2b) (br 100 (k 0 0 0x0) (br 96 (k 3 4 0x19eb1204a5) (k 5 15 0xda8aca54d41523418c72a52aadacac8ac48122491)))))
(br 34 (k 7 12 0x2ec9b176d3324265829194a544a93052123eb1ac959c09594f52956d2bbbb346456240ac26093d90863d44acb228111e8fb04aca7a94972b127b214cbfc6486daa455b1d62408cf31f0236cbb60929326c32724643cd336cff48e9a1b72b1a71f18266afe5217e9ba7c69a44a1b229bab6b331) (br 27 (k 6 13 0x4a46999a9098e6dac42c69a94b0493b242fd3e5652a3b8ab17c49afd1f26266a8a939213ca6c418674d97e4baed8e679924ac48afdb60bbacae4cd247313fda699) (br 20 (k 7 14 0x2ed371b6699772b1568f0b16d956bf176a19a71f09531ca936d6240b0290a624a582254a91065d8bf23e062ee46c7324cf256db17266a6250d1f7fb4d33bf162a894d98860b032748531a186695f5949d319b85d936ff4c527958c720cbb34e3e16260bfcaf18226d63275fe8c334cf25c98a42c74d890c7d434ada64c4c1325764ac93afdb787) (br 13 (k 6 13 0xb162469163590db95a3f2916305242c90c75f94324c6b23cb74dc54afdb6678ff49ca52e55618e5ec7d432cb2b2fd763fda699) (k 8 15 0x1234bd472b5635926251d0f4bd634d3468fa562a6b6a497329302b0a4223d6305302b08d34acdb2a56290b2494a3e82890bfccd2b3319e841bfed22544d92b5db1cc9091335367fb4d72246a3ab6bf18298d0c91abea6cdd2b2871f9392367819e9b21d639b8bb34e3e484915fd648fa57773025898290bfc589825d9374adb72714d9794d91963ac92b47d2394cc7469920a49d45b0b02295823fd43336424a66247c50d3e28512b2e04b125f912b32129aac8d34fb2291cc5321214c56163a6c64aec4fe3ea1a56d3256a1b6c1b87)))))))
(br 144 (k 2 3 0xcd41565) (br 84 (k 6 11 0x9733c5157731d4a2fd9a7fb047fa6e66937911ff810bbbfac687a569bcc426247b6d7e499315d99e91) (br 74 (br 102 (k 4 7 0x4c5c16451156450ca4c1) (br 105 (k 0 0 0x0) (k 5 15 0x2621766113d4549c5b348fa438672ed4ac71e4b10b74da1452976c1))) (k 3 3 0x4dc3058f5b))))))))))))
  · exact (br 145
(br 109
(br 146 (k 6 10 0x13f53c32559a2a94398b108ba2a76a16f9b25db0c5894aac8a5564b1b8b342865f8bc874dd424dd924ed831d) (br 83 (k 7 14 0x95cfd17062548da5ed3c50e7e4f897a793f6fa045167e6f97e5711d4891d4394a34c974d99b6f4bc2d9162ed6e3d8bba1a5e474cd6fcdc3f9164b91126452986c9699524444cb3487475be8f2fe888a90a9888f25084b489a47527647a645b91eb16688b25cd34d895a873f23d4f2fd872913345c9726440932bb5288522ca925d36d5) (br 155 (k 8 15 0x23da722c45add7f50c4ca66458bb2de066989caff5d485be5294d3ecc447a868714b3b16ed3afea18419bc8b37c459be9f8beb727c1ace6bf4886fd8cbb325395994343c9c575826991693927a7a7e23c8b2de664ad3f1cdbf1d08f17d2f53c7d0dd176983745a7e938ada2d47548a7a3b6f06d5b133471f48b45d8e9b10315a4a94254b7c4a95a5096254b1c5ba8697aed0667c81dbcdf05ec734d1e1a6992b697a2c6f18e58a7e93d0469c5d36cd) (br 173 (k 7 15 0x18637cd32dc0db1e9e8f069d1efebda2ea7a5e10c7f25ede1168f1ecb74bec6163bf8f67f53c8b4be4e1fc8f63a6c4d8c73564e8e847b7ca91be5761afc53d2f69a4e50d2f5d8488fa79544d36facc4bca7a5e8bb1ec651d2f69894a8ac3335bf2b) (k 8 14 0x50b7cd358d43069d3f06a3a6c7759cbb0e645a066f8ae5daa66aafc5b8d337d3e63a862451d27c7f4d88b364df474c727cbb50d7e1be47b1aaaa4452a7c609531d2ed664a45fd672fe7f472e6a9ac751454a3f1c6fa2ba395a544d97e4fe5637d7b2ee860c36f8df5daceb30c75b8f697a6c6189b294c3a7afc6f8ad27ccd4749b6393f37ef61aac15dd0f2218637d2993afc2a4cd39a8e10d4740d160fd4740d2f4b8fe9b59c6f977431479fcaefe23a9db1c8b1765fa777b1316199a8e916df15331d7e59879306872740f4683)))))
(br 93
(br 102 (k 7 14 0x538c45c9158507b398af2b9fe26d7295252889642553292a828ea22631b49ba8a948ca8b24a27caf2fe52264a55651d7f8ca5cc0c257571ed439489b328995cc5c29a8e98431104ae92b414c5322fd4a505178881892a99132855080c4434ca0c9b5cb1c8a8b931e9a52899a08eb21) (br 95 (k 6 13 0x1ccff4744589d939fe8e854bfc8b49d1d4c8ff484f6c9089959924c89981a2e26517184c990b5498a2e90b7c0b24a8626148498a8a8ed44a8a1490a748b4c9b24751129552c7) (br 144 (k 7 14 0x2647b1fe61a4e07d9ba6d2b29c835b82ccdc431fea73d88342b249bade7fb7c4a94a98a4e7f89b49c599164aa95324c52726c4aa95522b2af3fca549d92d508b274834c942c718e1ec9926c856483d90ac96b4c1408d331c9d3054a1664fa64df4cd17255aab9) (br 151 (k 7 12 0x1691dd2726e56cb94dd2559a3e2cd1f278bd4a8d525553532a65c9864de3a2aed52aeadd4e62544a0ded637fcac929252e6ce172ada6e9e9b88b53cdf8f8ee132552f49d0ff49d326f8f65ca1c8b41859c7459bfc9ec7) (br 158 (k 6 10 0x14553d4315e50d366189bd45339d97fa794193c5c21f4e9b9314ed7b49c4fa19be5bb1c598ee538d5b583fbf96f03) (br 172 (k 6 14 0x171325430df43af4889826f88537d9317045a6cb3051a88c298a8245a55328884ea1d52c70ee5994f0322e818ff6393ca18df3262e5ea066b) (k 8 15 0xd58f9fe9baaf2b18657a4f17635030b31dcdf2a93a45b1c116c734d325ba6c326565e89bced4f8b8a991d4ec9da1a64aba14418ee7b6385ea14a0a52c123e994749597a99a068bb54b70992aa4a3e93a45b1d2a2651d354c72aeb5a86568f660a1c4a117439ec1fdfcb7198598be53d5c350fd430be3b9ecc1182214c16c9514cdaa8e89d22d8e952088712aaf58c43c74c33fc9f6711595a2e81936c69312e4c33fd1d4ec69cad0345ece6b)))))))
(br 129
(br 149
(br 144 (k 5 8 0x2f6a8a9b3b4e53126e5ca766199a98d1c4de766698715) (k 7 15 0x5ca6252acc8b26c529614a5aa889574fd4f5454d4dca6aca94d14a79fea8cc562355111a660ac4d61d4535375892cad3cdd4639a66a9313fd4f58d9c53d774fd5767e8a9ba724a4df31e62bf15130ae2b493114f9b98f4d5889114e929be61952b11626f986304916554e75182ca8955ca665218f4d52898d1cd92cf518e9294c622cd))
(br 95 (k 7 13 0x13d5150692d3c61dfc334c12bc8f37d062bd8659d6c418dfada6f8b0dfaddec60ccf24efe2451d4aa6e2bc6195e6699e8f0ad61a3a9d356b62a74f59c8ea74d5b5a2c54d6329931ab8cd5b8a7d791ed18a7495179b8d51aa638fc6a94c8f13ab7ad857dfdbb69c8f2df160f257dfd6362d374e53d23ef69b) (br 155 (k 6 15 0x1171bea7a7aabd6c20cd326eb7bb6ac459378b5ed3b136abaf69d89b136c5a2efe9f14563563576b6bd8df9dd1c2fea3d74596694a889525eab445e7658b249ea62b3a4339) (br 89 (br 173 (k 5 8 0x33d225155a649279cac456aaa9ccf4295065553348a3a95) (br 167 (k 6 13 0x2c656cf545023c8358a44adb8992aaa3b3b1aaa2ac68b06b496d637cb6515b5158ddb0f3b2991e45e2cc59269b) (k 6 15 0x13d1456fa2e9399e7fa7f6b22c3fca6a7aacaaa8f18eb712a7b19ecba664b9d8d633ed63552945d9cb78d649a6c4d96b2decf8b))) (br 167 (k 7 12 0x4fd454f49f2b29ea675b0c64f53fb59ec14c7b419a73b2c24f68a8b26651c912b51dad867d6cc72586f883639a75b2d8c73d8d51163359e5798e832b6d330e768f28e9e87ed38b14953d47931496ae28eadb4c325727f93aa728ec313e47b1e762bc7756d8324dbb69cc331cada3f169b) (k 8 15 0x34c2b1aa8f2769ebfc92dbc3351e4b9b27fadc7fb1caf0b7419a63fcb74d8c93d8d64ed16bd8ffb58b189e47dbc64abc57b3c5dd9a5c95eb7b7c4f4953d8b6359364c6cebbbfeb656d6f23a9d4a4ffd184f5ff5b0d63d99e4f9ff3b19e4f9be8bcb894a8e9ea735b07f4fcb62c4cd418c623c5337cd63988f2ce0dd6da73b0a55dcafada2c2bcb0d9cff2987e5b8530fcb71b736bda6efe5ac359875b22c3feb6bda6ee6a7))))))
(br 105
(br 149 (k 7 13 0x7524529172d52ba6fd044e5159d91f9885c9aaa751d1fa7d9c4ed4a37d9f62d775c98630ec62b7679896547cdfa2ac4a98c937d722e58618f7d355378e86390e4b17d5c94e912b6632f1862a34f5c96551d159da632130a3e92628a94a9d254fa428b9294a972cd) (br 173 (k 5 7 0x1154e5b722a9c83d9172f172b1aeaf48eaa62c55ac7) (br 157 (k 6 12 0x157d2a66a897f55edec99be50d679c99b1716753966a19479b91551d439cc844f866a2a94a6dbb4ce9e5bf165bca759c6fe2d6659cb13363f3f) (br 181 (k 6 12 0x4dcbd9faa64de423349cac7378b94fb3a6c2ba66a73514f565307875bd37432728e9634dd1d4a864a728ecdcbe2de3dbfd1d9293329ec929f5558d3947572b30b922e2e1173f5993926e9b22e42a7) (br 77 (br 205 (k 5 10 0xb1364914742453261a2e66a728eae42c57a63a2e5151d59c9453d638ba5ea7) (k 7 15 0x17cb923cb79ff376bc8ee8c8bdfca1aba90a5ea719eb32b266aee7fd9c5e94e335631ee2f1f29e59a3e5744b51db72148fa8e42e1ccd17b6fa188727ec3d0ccdd38c7487262df4313fa7a3f93298cd2a6bd59c9b965a1c5ca1c86fe4851f8b)) (k 4 8 0x63a3c90aceb31ff1f06f8a64798f1f2cf168b))))))
(br 77 (k 7 12 0xa933c45b64cd16c2e55b5497a3b86ccfcb617f3f48726459fc22c5b2ddb266d8c3fa9e5fab72709faa4d9458ad23c364de3ed8c2fa4a5cdec379cc67a2d5e12b6f24f5b47d2e26e929732b10e4a9259797e178971d2b58eb3) (br 73 (br 89 (k 7 15 0x619ff3f45ca788e9b97e99af61d52945cf6af0ff484af3d93c27a2e6424aa6f6b57a3e5b14ea7a5cc704f673274c51d9b9175392a8b048992af21c2d9164bb0ca52e62e49c8b31ea75b1313fd1d6389ca2b2f2fd215792f2b) (k 4 7 0x254773591717484579162a51714c7722d2f2b)) (br 69 (k 8 15 0x1be831dd533f26717067c5d3a39afc2fdbe8fa3c47849652b0b3455c8398a9f754bdbe20c39afd5e19a4a90697b7ec6205454967f2b484485bea99826c8c91029798e872f448b3d5e4c4209024895a3d91e97abc9d15ac7528d937c5747ccf1be57d6c9fe8c4195a6497c9491e4ea544c963256185fa5f3f31c9790e47d7f2b8e867a679168c9c992b1a3b3711d58f22e3933d191d9bd3c5154f4f62e5ba5e638b7a9d6e4eb3) (br 89 (br 149 (k 6 15 0x13f1fea2ac62645c828a86b94886b6195298ac6ea474c3163a8ab6ff1727fcc65e5f9514ecc34c51590b7c9097e4852f538872fd6b37d2fadabc58d7b16eb656f0617852d6c4cae4df45e3ec7) (k 7 14 0x22a5690a6aabc9d30460c9c2bd92971739f97e2b69e9b9394de428bb7c24a5c94e8babdb214eaf2a5922bd17938a78c38fcfc9ca6f2124f176f9ec8fb1c6f95e266649ac5b25e2eb385b61d7b49ea622eb3d8d554e4aea3ed58952dc758f5b272b1a9e2c69cabd2725c9c93e9bb7cc79082b5be6098eb14844b95e63d9c58dcc2c5be63c7e7e1636316799abc37d395796c972c652a72d5b1e2f3b)) (k 6 12 0x29cbf23e5f94353d1f59c5b5eaa690dac5386fd0d1f53e2e59d7a29e433b25e17edf49c5f91eaf172aa992978bacea9d6c4fd528b8ee6c99a364cd4b9291414add45c9ff2f12a92b345cc85bf2b)))))))))
(br 143
(br 105
(br 149
(br 102 (k 5 8 0x11125e19c7d479be8b4845391ebf88f41a7c6557d4ca3a2ad4a95) (br 142 (k 4 6 0x60d75330c19498e56daa5ef4f2f) (br 162 (k 3 4 0x951e44ed1e255bf67) (k 7 15 0x24d112ba998830bc9307d49a8ec716cbb0de5e9174150264acca71928fa7ae44c902a3992498bea8f4f2fb5d37d1198a6cae94768ca70992f65e82ae69e99a2ea52525c9655346a905a1df5472cec9a784a9292e5637d2452151cc96f9752c497ce5058bcec888c3ab74f5dd3f4cd314b8952f48b4bd4a4be2ac3))))
(br 153 (br 102 (k 4 8 0x15697a766f9171723d21) (k 6 15 0x1927b2ecab149adaee9f9855dd152735b4fd4a27cd22a6ada7ea53e864ae5233b13f2a69fa967697d3c48aa688d144867669ea688cc44151e6fa8697a225dd3f8bb0c4162e254df9fa5f1d)) (br 169 (k 7 15 0x2ed5b2b66f09791e994d8978c95c906a4a6cde2cc6f1589dd0d2f2592fad897a872127c4aaf5774f17697957a315d4fe629d9054fd9a8b0b790a5ddfdbb64ca8cbcc9a8b439d864a6c59936bb2ad72254b917d9b1711ebf89daf72687a7e2ed434be2ec3) (br 173 (k 4 6 0xbd4fc6f86fcfd7a1bf3fa7cecc7) (br 177 (k 6 10 0xf6d59865ec8b9bf7730f7697a6c9f84a94acd2e62e53986ab2428b92159aec4fd2124339214bb3362e14a9fc5d865244d97659c5dbf3b) (br 157 (k 7 12 0x1aa414d5116c96fc846a93aa196647a7c9fa3abd0d562d912e4ff9097b4f09fae4ab90b0c9f972c72b29ea5e9094f8299a618b3484a1325bf49058976c3474b8ac2b3a949ca42a299a6fd08b8acea5d985365e82d44cd2a2a78ba66ce545be8bb24371556b24845cac59317) (k 6 15 0x28a8ed3ca7aee3bc5cff09f9f97a6388e99b7b8b8cd908ffe589656445d734f514ff3d9864875631d174852fcda6c19b778b9fe61aac59a42bb)))))))
(br 97
(br 149 (k 6 10 0x2a48b49c9743cbb17a9493f2233382a7249d3f5fa5ed9131586222b6955fece172972cd155888f275295f8c5ae5154a65e90b7c52a4229521a494e8b8a7a22a54a8a94849528a2acd) (br 153 (k 6 11 0x22264a5e82d2454a86b58561ccf6458a955cfc2a53a4bd056c87b12cbb6faf4b29569c866a3ca9cbd163f9be5dc5c5c8c92eccda9ac321) (br 169 (k 4 6 0x2ac730ad9fcecbb27666c3c66976b2a2f63) (br 173 (k 5 10 0xc53937c69d4f4e67e5e93f8bcec4fd176fa87631399f93fa197aaec9cbb) (br 177 (k 5 10 0x3367e7f43cdf2ec948df43ca91cd399f97a8ba433b) (br 181 (k 5 9 0x585533f22cb317d9fb0ec0aea5dd9c669766fc8429fab1ce7ec39be8797743) (k 6 15 0xdf64c94a8ab0aa67e5e93929f3f8ba422ccbd2c33f4864e87cecc98a78e6b0b273f454bd45d219da1f8b24eab22ebb17627239a9f3f9d86fcee2f73)))))))
(br 93
(br 153 (k 6 12 0x11707b19d0e4aa0b3b2233127a909534aca58290588c9c9790532676a2949255052b2a2c5d2bad8d537e62b92a225e82ab24a97f5b304ca94b858b967416571d2a6828b98ba42cd) (br 161 (k 6 9 0x4a6c6cd49c6fac696a4e82c7545153aca7a21e424852737e0a31d9a5acdf53c63aa641414cd4865f3b) (br 169 (k 5 10 0x14525e5bd3d2720a9794fcf8ff3f92d93b276b45d0f21e2f4c9d8d455ee2f3b) (br 149 (br 185 (k 3 4 0x28b5d5acdf) (k 7 15 0x17b45d6b43cb597e53a76558f64bd752cecfa5e952fc9dc84b5b35054183fe5e5f8c790a0a66a0c860e69559ccd48505298672dcdf5a47f9ec4096e88cc5153189922d1721cd532497a2222e6256b34bf6ed214152763163dda2e538a6172ad94f632bb7b9787fd8cadc9ed62fd216f96b25e6337f8616b45daa64e7db725d871169da2ec743c5eb7f26b3)) (k 6 11 0x10516fb5c8490a9f2f37c14eb322c9fb59bf630649bf2159e4cc9a426fb1c13652b54c931cdf59890d8c954199b170a8972df58e4373)))))
(br 77 (k 6 13 0x1634858e9929ccfc5c29ec2ae66fb1cd54ca2e4f888afd214147fcbe9222e6fa56b62424c54524562df10e4f922649aa9945d72b3) (br 157 (k 6 15 0x8b25c41c9d7350d1718eb18bad3e1e93ad68b8485672d87a0da1e11e53ac4bd48496b949d1d6f82d7552a5aa355056c8588f64ca45be87ae4c9192a493d90c9c549163652243d3aa525f1d999feb3) (br 161 (k 5 11 0x14a93aac97a3a939ec18e999bf4f43d724bd058e921939fe19a9931d0f29d3345d572b) (br 149 (br 89 (br 127 (k 3 4 0x2925cb1ca7) (br 147 (k 4 7 0x5c863a550f112c521172aea6705) (k 6 15 0xdf54e9e41517998265052c6234f4a67e22ec74388bb1c97962df326c62a4d958cc9bb8951e4b187ae46391687a948b97e52d146fab637d495f898cfd338286fd8e5f1d))) (k 5 10 0x24e9925cb1a7ebd97ec743c21e7e87841aa64ab354993a2ca71518eccd17)) (k 5 9 0x1272951d45c45d2f5ca3a9389fc752f399ec4fe3a988c94764e8b11d4397222c9d5299eab))))))))
(br 129
(br 155
(br 102
(br 136 (k 6 10 0x5645653dc2a6251c95d6a649eab6a394d5254795d3ca3a7e95ccc27b2957ec6a3a56df149516c717) (k 8 15 0xc14c55b4ca7655d1c609129fbfd1728e5d152b09a42ed32958acd45315868e53e765fd8d8bd348b8db2ad3b56e8e22a60aa298d1d17a695ab113b2aea28a8c2aee98d44b0c555bb19512a33145561524bbd755b22b4da3949564226b2b0b04acd6c8bd35154c5765694953657052f657498b7d2545d3e36d7b4ed2229d275653b2bb31293b75d93d262bb93f4f577adaf75d2ba9ea2aa4b7d17b193d2c6acd7533a395d37c53a4a6fbfc92cee5729))
(br 92
(br 100 (k 1 1 0x121) (br 93 (k 5 9 0x5fcc1059b1d328894a6aa5463a630518e829ab21) (k 6 15 0x9894a6ca7e5495e9b5ec932acada2e5384aa0dbea7d8c2c52136505b1a44a794e56d316fa674716544529ba93b516ce4ccd58293351d0590cacb2aa688a2f39)))
(br 127 (k 7 15 0x242c90a92edb64e84f976952f5216999230441a7aa9b4eba990bb23c5da54a948460d7532610db4c95e6f1b22edb6a704daec6f176bf338c1a76bddfcad32563aba7e53d3cbda7622a988f457364aed6e8e59505568db4859234c4554edb4eec627763598b148656df0bb34c9137efe5fd9295b1b25) (br 87 (k 6 15 0x53490d1c95c151716288a7aa3d155908f458a3adeada6cadb4c5f23cb36f94e928c954d3d8bcec56ca6e2c4f95b3b6f98f311169da4b27) (br 82 (k 7 12 0x594685516da7a58d1d591398bd34b1a72a7a8e99c442434fa3a0a53a66aecc499ab2588c74ccd982c9cb791e2ef7f4f88fd7b3e2d2c9aee8adfcc94ae4a13ed336cc72b4b3095bf9b6bb32482cae9f3b) (br 147 (k 5 9 0x5d922992ba8b444a6abeacaa74f4cd3b2d29f98325) (br 152 (k 7 15 0x6da434728f5914fa3d3451d4d6f9825d8df63c145d922cda8e15150efac4aeec2d8cb1ab7476f8a9d8cbbaea672916f58d3e2c69fa395a2ed47a7cec828ea15db1ca54d41522c69639d899b6ca7cecaba3911534ab9c9cc51d5da694d9d8bb2bb6351e52565755360a7d) (k 5 14 0x4862b95564911b44568ead886b72a4ad0d6b31a6639b65d9674f22a3da9cada2b25192bfa9b17))))))))
(br 95
(br 139 (k 6 13 0xa929e53abc9f84e9835760c4f2f54a5788f48c9c294af608af508359165d9369d15c8f48c744597610b57664a75598ecd13a479166d956c3) (br 153 (k 6 14 0x294af30eb6958c3459769d2566da3c5298657a56ab23ad554c364cf4eaa64ada32c5566ac1493a6218635d6cab36e3a4f8db649764465729) (br 147 (k 7 15 0x529837f5246399325143515317f91e47505638996ad6c2a647d746adaeb6a7a4b6f11d3369e618c992b64ad8cd45956cf0c3495ff3d16e2fe992dd571b9572b73d5277e2b6a6d753fd189fdfcb723f2a574b723f0e574a61acdb2ec9fe8cde2f495a1891575534598729) (k 8 15 0xa13051133ecf1d56494a7a90b3429ef2ae9beb5cc45455b55662a1a722b66192a53ca68a9294950d39afcac58d6b57e92a28c79893127b5d18e6d9932518257a9e86ff18b5ed5b29ef292aba6f854692a6c74c34e45598eb5cc54595d5c7faba5164b531361fe8368c4d2552529db65d8a7192515feb5abe88d6ca1a8b6523a5c62351456574f28a8ea5624473095cc5be6ca6c0e6b724a53a7d363584dd8eb645b34af0e6c3948b5b0c5654f61d6d2b0892ce3a9b294af4e895b349b295252bc33b0d56295ab3f))))
(br 149
(br 144
(k 7 13 0xb4d3c37dab49293055545a6773929253d3429ac9304cd7f993664df6396553453af4a6b26c214a5cd3c991fedf6ad1c415653568f7914f55e76354b2d3cc1a3a623fd634ecc368c7faaea7a6d4463882b1347536c22bd49295ab1520a66a6333)
(br 130
(k 7 12 0x2acb0abaa4ca4a1ab6bca8eff18244b1eb1ae4a4927222c3336c2525154fd33c5860c74c34ee5253cc37fb6456d654a49fab929635159f9314ee8e2e58ba7b4c27cff098a9295529fe6f1f69e26450d2539ae93b4e64ac707d2e69e4ca66d5)
(br 102
(br 136 (k 6 14 0x56c15663d368e5c94d54575a4a6694ab629a9f1754f989eca4aa298a9a6d1724ce52c11517f98ea5) (k 7 15 0xc730489a3951225fe132a7d1d5b0dab091e60a9d634d03ba9d336088b4ccc320c2a4da60a9d252e56217437d42589233f1634d16f15224d208a2eabaa69441deee16962c11ec4aa2444e54bd91369182b94cca4514a8bfcc7a6a94099a6a849114248cfc4ccc4f62dc98942994497726c8f2ad3131d4a5455b1656124b294cd831d))
(br 179 (br 60 (k 6 12 0x1aa7f98f5b10248ac65991ea79fe69a9c26cb343dbe51da663ae49dc9461a7627694ae48ec957f3994d294d5de961306f6354c144a9e95) (br 53 (k 5 8 0x2e4618df30efe95069982b1bfa9c4453bd3af64493b5dcff18f3158d6c515625153b94a3b25) (br 46 (k 6 13 0x7d2665299acab91474cd295ca5494a3a6aa222d294d14ff4ed3158d6c5ca22b18df3056b58676619fe20c4714c7723c2f15c619fd8329d2b7f2ca94a3b25) (br 39 (k 4 7 0x129474949473fd62b2ae47fa3b5b16325) (br 32 (k 6 15 0x30c1be99987a72386d30462de87737c8b4cd1223ce6a7a544aa9e4d0b358911699b264a9c998df2bcc758ae49d94594a3b25) (k 7 14 0x3fc9491e6a9fe63d6c4d9fe599a664a9c30cb36f95e63ae44ed4594c9460a2a2bc362be4ed11d3d6c53a67bd22a60dfd2523899ae4d3af77f494e634cc123adf22d33495124969e950895ed39ad8ff53864b7caf31d724ee4a51d334a42257ba3b7ec19777f29c61933bd93344d6c8ec952a2509520ca72eefe1726a9feb1ad9294764a33)))))) (k 7 13 0x15f15b98a22a8a2b4d16b6acec26db2639ab29157a292d515311be61593514542bdbe9298664ca67656ca74a69a544ab2869fca455a869fd7dfe4cd655355188853d114d8b37f986494a745b7cc116655b1f062235b6ada165d8d5e5154cc3fdbe5598263e0f3eb1)))))
(br 89
(br 173
(br 130
(k 6 12 0x16f3fc57525238ba58d129ccfcac9399dd3cb799e2256b4e67eafd0c5864a6199e7f9255754f639ab2724e9ec5c5c91e2c59e6f9ab33)
(br 88 (k 5 10 0x4cd3158dbe58da69113b7f8d35c94a34ca924d370f0ff6f98263ab454b24585453567663a9b39) (br 158 (k 5 9 0x129253711fea6d442969a30e533117252936619fe176b9224d92792b11172c1) (br 156 (k 0 0 0x0) (br 74 (br 186 (k 4 6 0x1724dc3d8d55445d8ebb) (br 135 (k 0 0 0x0) (br 170 (k 3 5 0x4cece8960d7b) (k 5 15 0xbd912a7ace22e5ed647a2a49618eb0a0c5492f5acfb231d19c7524453d274ee3a3ae0c579febb)))) (k 4 5 0x4c4993049108ea792371))))))
(br 185
(br 93 (k 3 4 0x1051aa64ccd0f) (k 7 15 0x4fd27307332c26aa8a23b3f2429fd3d5749d3324e8eab31735857ccfa19ad5749d3325dac9fa1e8be6c4fec2475aaa29fe7b0958e8c7528d92b5867faac7f8c34964ea798523b5f59d4f1ae6687dec5599bb789fa2f8b66f069b))
(br 167
(br 93 (k 4 8 0x88a7a6ca668aa544f171325399d9ff21) (br 77 (k 5 11 0x9ea2a4aced7b0b94f49f9da2e9393bbde0cc18be2ba924312a4e84acef0f6f24e8baf693) (br 69 (k 4 7 0x16b41cfd2743d33133546c2529ab3b) (br 61 (k 6 11 0x1054f5211728ec5cb2a7b27099c75554e60a6493990a7a3fd1d4acec908acd44d9456769e91d41515999334f64f7b) (br 53 (br 189 (k 4 8 0x1274f5151aa7faae63b26a19593fdbf3b) (br 197 (k 4 9 0x1933f45d2714920cadb8aaa879058e9933b) (k 7 15 0x6799c531feacb7cb794e67939474c99f8cf15e2e93dac5167e93b7687e4ca28cf31c6f27a9729e765acc38ba4e87e0cc3adec98cf72c8ecc54d5dc9eebd97b59652d73d5e777431bf33161355453fd1749ed65ad1743c7e2e49529ca60be53a4a7fced0f6f829dacdf43f263fcc0991bcdae860ff9db7d0fc1a67ab))) (k 6 10 0x2e5c531c294c358a0b7d1724edac2e522aa98f591be63bfcc908325457b791d3259e5f559326664b))))))
(br 197 (k 6 12 0x19e23adf35adf3b58c67adecbd5cbb2aa4ec6b4163a649773343c5be7694a66b1abf170becb925524ee21eb9294ff55af619f252dedf45e7624d6f4d827a7caf43d7743) (br 203 (k 6 11 0x2ec30d5e5ad9eb79ff3b43c5be76b1c5c7f95f24f17474ffb58b4daf5645f3649c73294ff55853abc5f49d0f5d89e9b2a8dac87c5e7743) (br 161 (k 7 13 0x9f55d6f63cff28a989598e89fa7a5f938a77fdac2f8ffb5895e3899dad6fb391e4b03bdbc5fb587b53a665b27abd9fe90e6c33cd35c8c7529feab27a6ca5233ea22bcdf43cff5396b172a494e1d896df1928ec96df3b12624b3bb7a6c3255eb7963afa1ebb) (br 159 (k 5 10 0x4f4951618292a193295bd3358cec565beab939326d66b1294ce768b1fe87aacc18d630e769b) (k 6 15 0x15a177212b2a2ac505b29b2494df8a949516522ecad5567b3b2628e83d5d4d957d59294b7326765ad161933b5651dbd9565dccd0f))))))))
(br 83
(br 167
(br 127 (k 5 10 0x4952d09f4d8e63d8d9419773b2a296d1c4b5256db564daf69dd0c4d9770f) (k 7 15 0x579a73b1ecdb2d29f87b988c367a2a608acced7b36d1e30c7b26d7b2768f39d8464a222ec9b476de27705256fa9d04fdac6324cd6399171b4636998645ef628e4094a64a0cc39d82f71ab090a83324c33d8971b4a52b77b4d976b9098dad394ce225eacaa6a8e29ab4b6ccf3363b45))
(br 161
(k 8 13 0x6b1ec2b59a52972ab36c559762acbb608cd3dd8c5dad64862e2acdbbb8db2ef665f17214a81584914463a23a92cfc7b2959a0d62adb69f0c53998a6c3d84f8ea41b34b92942e53f77558528f79b5ed36732ca9cad6bd8cf284c93d9a61ed365dabc57929c393e30e831ecab6793d4156513f8759ede4864a33cc94858768eae11ea525cc11a6cf584af8b8cd4f61e3252516c4ba6c4bb6dbf3b0c92b5474b8c93d887a5ca54fe4a27f258e8df968df364af98982ff)
(br 185
(k 5 14 0x4e430f294956b4754dc896b3993e586733f48487b0656eee398cf43d8657ccc9ca7ab1a7f17)
(br 191
(br 163 (k 5 14 0x16b2c33927cad854a5b3956d3f27d7b5bed627edf56f2a5ec6db7f465ada361b0f3b) (br 159 (k 6 9 0xc1b4e9cb6c61e6c92b4661b0e9ccec9edac3265282a6217c324be8aa6c9d916af2395543c3d1d4c92ea735b) (k 7 15 0x56c23aca60a4a989a5274c94842eacabda7387655a308f4bb0e5799ec328a909b2c1a2a9edac988918a8db4b99edfb38648faacc94c31655ec9f94e1da3ab8b78d6cf4f49699f5b8bcec2c4cd4f5654e6770f)))
(br 203
(k 6 12 0x1674f4cd1655ada74e6b63fd0fd196bca84ea42cf43d8619f671215659e9e93f575de4b3b21ec79be57986bb8af30c578bf3bb3ccc4eeb717)
(br 209
(k 7 14 0xdf55cb70ab9be9b22f36c9939b591d3248ee44b19928ee9c94ad67f8c539adcfc3267e9499ebba1e7f88aa7e9cdada72deceab9571fe9cd6f0e2741ecb94c9920fd624fa6c7fb6dbf3b2b7172eead8d39933f27d0f37e763995f33)
(br 215
(k 7 12 0xdb27eaba2e998bb5c8a4aab3b03b61e775743d3345e4bbb27e36cab5bd852ed179da8e6b336ddb5661d9530e7687a8e8ba6c2e5be4799eb79fe644c947464975399f96b4e53b878af1926dced779989b34eb2ced778b8a2ce68f5b)
(br 221
(br 153 (k 3 6 0x39b34c3605452b71d) (br 139 (k 3 5 0x13b10f596775b15f3f) (br 157 (k 5 7 0x929cd6b32ab5a7ba759492b0f390ba4a51dc88ffb2a735b) (k 6 15 0x4a52d4e44a52d4974e39ad623a2bb63325595151dd3ca4a2ad7254b42457961d1d94a5b9114594a5a31ada733f))))
(br 227 (k 6 11 0x2ec9fa2e998b79da0c37c7b9d82c5bf3b14d939fa2e9b13f4ed174cd068e9920c93d9bf3f5dd3345f4e9caf75b) (br 173 (br 156 (k 2 2 0x51561) (br 189 (k 1 1 0x147) (br 178 (k 3 5 0x1573fd0f45d47) (br 46 (k 5 11 0x1071d0bd4ed068bd8c41d1c4192a9ec3c49562c90f47513f8ea2e99993a7) (k 6 15 0x6fad79161d7719212264ca505193594ed1d1ff6b23cfc9da4a8ed5c61e768ec3c23c5c274c937e7657986bbccd47))))) (br 163 (k 3 3 0x13b2ec99ad749) (k 7 15 0xdf1312e5367b24bab22c6b2ad6b24a4fc90a9b9530d6e645492e4b2a529ea6cd594d9b6f94960d3db5cec26f366d99561c839dd8cb5ac619e9fc94c32fb875ae775743c5be771716f43cdf35845976af4ed0733))))))))))))
(br 77
(br 161
(br 111 (k 6 9 0x4a45c99aacd6c2c6b227c899495b25561828b98ecc44c4a148491549634d1691dcd94f526b7959adcfc5890264b662c4ad6d8c697) (br 146 (k 5 11 0x935bcaf1b24894258976579923fdb75b0b6bca4369156335b73f) (br 139 (k 5 8 0xdfd3449a537725cdfcfc5ca7fab29abb192638bf9fdb6112db1de7f5b) (br 167 (k 5 7 0x31c6f2ec6ddfc4c9766ca545da7eb90932ee7a36cff5fe8e0f74726aca7d) (k 5 15 0xf57a26a424a921ae840a94f21e4aeb6d21638b942b0e1ed9a4883d94a21b6c98b1d5227d7699)))))
(br 179
(br 139 (k 3 5 0x2ecaf9daa75b) (k 7 15 0xb73fcc92628e9454155dc8df430e5311187590cd9b6c191dbe8e98692dc5390b8862b2ab5553252d4e5be284c92c57192ced531b659464dbcb2a7b839d9774f1be61aba9c8515bf3911f4f9dd1c6fa7eabaa62ee9f0f))
(br 185
(k 5 10 0x1255951d2a6475292627fd4eb73f27294a7f470a92ecc72bc9d18763326b7272b69ea7317)
(br 191
(br 173 (br 139 (k 4 9 0x4f44bca48f54b6c9d37c5295a5eb1c66a0abb) (br 135 (k 4 7 0x1251fe8ed3d3f0b64e992113295954d325bf3b) (br 147 (k 5 7 0xc922c5d98e991b664c945d95f4f12ea7a7e4799a3fd4ac3) (k 6 15 0x125105aea4a8e8c31926aab288a0adf57722474c92e8df4755d495129ccfcac8db2be3a36d59326774f26292bfc9c98753e7747)))) (k 7 14 0x4454d9fa2e8ae0c4f5159faca87adf531155dd61c19b2b28b2e0e7a2eeb2e0f7e31caf2b94d455314fc639be579b64315edf3b14d4b5514e469da45a55190ade9cc54b0afb779daa74708aad33b45e425a5154a99abb1fe51e9ac9a2b7b))
(br 197
(k 6 13 0x1572bc4795e45c9c9dc3d171be8b832722df64d571be892f8dfe38ef3f0c99dac62bc9f9fa4e878bb21ec324ec7ab8bb24d6fdd8d331ca6c995b24d2745d1e11db7ab73b43dbf4f)
(br 209
(k 7 14 0x27661d1d575bc7fade57c9cae95e6fa4b3f45c6faae27248aaedf494ff43e766442656e57a25399f92593a2e5f27e878ff5bcdb5b93f5bdbe771a72b7174fc579873b3d95b2ed6336c7e298619766dced274ff2643d3f0cd5d9873bab82e68e2193951eb62e7073b4fdbf4f)
(br 215 (k 7 13 0x51ca99399daf65dd24b79264a977911479d976b91624793f4caae4595723d8654ca9cfe9e30d4fa388f54d574fc8b53e1e28e7f9926dd3e761729eae2dbb5aa4cec9c8c91de533f6f86da3d5737e2f5b) (br 221 (br 71 (k 5 8 0x4ed9345436e8ea994f29ec39d8c79391d8bd6c9da4e8b90f246b6b9) (br 167 (br 111 (k 4 9 0xc9476de5268eadced6343d7b) (k 6 15 0x56cb7a8ebb9714e4c951eb634c9f31f066d93f45ec613d8bd6cd951d693fd77456f67b2ec6d94c57a769fa1f931a643cc7adaf66197757)) (k 5 11 0x2ba3395e6fcfd274ed170c3d1cc76fa4a7f894a5a9cb7d5d4967e93a2e37e1e5f))) (br 227 (k 6 14 0x51c932768be0ca3a4adb2ec225399fade87a7643cafa78ff2bf4e36cee43d1e15f2753d8f5dd3f338a7cec8ba764954256b6c61d4f9de7dbe49d6f5b) (br 167 (k 7 12 0x4fd3164d5313d9292b83173471924ed4743da651d173fd0f6389d3255e4ed0f6fd6c4fd7241a4a34eb8adebb9ad9fadeac28f3b43f264ed27ab8a3cedbf7b1113fd1751cf656d174951e4fc9f285252c5bedb19a90b26bb) (k 7 15 0xab9fedf4946faba928df47499495129ccfc57a4b771beabc3cabc9d1727a16159539a3b4eabadedf496762bcc393a2e8f0df9faee494ff43d7755e7693a2e5bd8f49d174791cb7a8e4ee1e2de7e8b8b7c3d3f45dbe77)))))))))))
(br 161 (br 59 (k 5 11 0x276cf31c6d896932ac87aec4f9bc5d93e678d269923174ccdf0ad698a56d9568f) (br 53 (k 7 14 0x1ed3b18edb10a8ba6657aac242c75acd32ecab5c89dab65dd5c7b194d36684f964b11bd4a36c9d34d220611f47b4b8fe3791ed331c4e9b2ab7f860902489724e9927d13a649bd5e0bd4f9276b36dbe83) (br 47 (k 6 11 0x4ec7b53c9318e52b6c92a66b0aac276ad8aec73d8ab9fe5e90d6122ec7558c72d863a550515652b35761a6cd2f455bfc91295b683) (br 41 (k 6 11 0xb93fd5e67ab67b62c53cff698b64f95f3b0c74a99abb0a54f98e4894f5db6c4ecc73d8ff4edb68f) (br 29 (k 6 12 0x2d260ab725184adc5d33264df0ab37d5e4ecdb4b9776719e55976579bf7f0cf34cf615f1737e766d857ccd568f) (br 23 (k 6 11 0x1ecdb24a99aac559761ec5b0dedb2ec6399e5d9869e4a56933d3f92891162a51761babe2e2ac5b2ee6625dbe83) (k 7 15 0x33cbb24222d75875e46115e879ff2513f174ccdf1251847fa651755ab65d9be2d8ff1bc9fc951737db77f18e1f4ab579be36d2e2bd77671a32e5a74cd2545d5e45d8e31caf9d89731d4715db6334db5dd3c20c2198e39b3d5b3fcd32bcf61727b4951712cdf9d84fbfc4b6d91710b252649395e52ccd568f060c94fa3093227e2e999be37cc715d3333cb798eaf2ee9e36cbbbf8579ec2bb6cb0aad1e23))))))) (k 7 11 0x24cc737caf30cd315b8b861d6e8e4455b999ec668b93358e578cf27ca3ab67b698a3aab5961ceca492a928a6abd061625e952cf37caf34eb644467ac58d217168b1aaacadead8c3498ae56d7f5268e8ba66db))))))))
(br 127
(br 105
(br 161 (k 7 14 0x126b7a6d7b2ac37d72b4a222a2cdaf694e0cab12e6fd6e7e5550f2a33b33687d6ea6b3166618b32bcc31dc8f4dcd625850c94851293992242a6442b0d369d8c355af413659cbef6b493b5054fb7ac626c832ccdf1676f58ebaa28991f5250dcdf9b892a920ba44a0eb65f13e55d9cc8ade254d692d3ca4ab6b34de7edb1b64967647442aba99283251f5362b48347566c7) (br 157 (br 155 (k 4 6 0xa3ac7211665ee14a7d2553) (k 7 15 0x5c88731cbd36ede59e8e5d84fd4559682c3a9e928a16fb6cc7ada6c6f86fd9ede495492e4ae505761bec9aaeb5dbc37ecebbc58a0e45492e72e1beab8f76f242a4aa6bba78b1d9cb78649862a5792e6f8ee2bcfd8531c92a5f4954eb6b3)) (br 177 (k 4 5 0x2cc4dcab3b85dd6d66db) (br 155 (k 3 4 0x11d4fc64c4caf68f53) (br 71 (k 4 9 0x4d97a50956db2549f48410f97d6db6b3) (k 6 15 0x18f2f15eb7b269f99337d9f5bd1515d17cfe8a90a4b90e6fcfc5e4979f8ef476d95363d6c1325290a56956db13f53ea6bdadc3c4badecf86fa0d9b9f95b13292ace5ed5ba7cbd57a9897d4e1eb3))))))
(br 109 (br 161 (k 7 12 0x10d3649986a9334c102faa4a79f84fcfc89669827f18253cbda9e7e9725eae89e96e7e4b4599865b939515152729f2d4ff265455d49c93cfef629cc307d549125892748acec6df0bac9cb616e7e2aa95a9f755755130456a573fc983da7e834aec626ef6c7) (br 149 (k 7 14 0xadd04418e64fa64c3d3cc32d697acc0fa9c58d51a08b3a785dd453261a4b0f0cea898296a5c2ec9b29b26c1ae64bd2d1129899c7b419514b4e64a54956c448f683b1b1c4452ead9121cee64c58613e3b94f4d1064f91e89b18588fa972ec91444a94b566df28a9b8a09be9daa7494dca9c96ca10cbb64c9dd8eb64b4c1a3c9cb99665cd9358cc32cf5e64d63a78b356ece9b841966df09330e9eb4a5d4f3f) (br 157 (k 5 9 0x8353cdf2c693a1e2995b494a96facc8f0df15282aed6641a9c419660a95dacdbe20cb354e4f37) (br 177 (k 6 15 0x2ec5d8ef5b26eb3a7e8781e532449623d8ee24c7b20d22df3049bb261be5ebbadacc9392f2bb2730eb663afc37d2fad8fe8f0434dcb36f976a7) (k 7 15 0x2a661deca72b6c714e5447959b7cad9934bd5359c3c64cb3a9e4b9063fb0d53091555be60a1eb3adcfc5ed7f24b93067549be3ba7e23b0d5313f6f976b30ce61afeb7272a73702b5ec5ee7f2fad8df54cbb598a9c3d1e53a6f730b364e4e30d732cc2b9fa6e879274dd3f43ea76b))))) (br 97 (k 6 15 0x2b73f1be7729cbf54c2929b56dbeb320a6faf41ed2a5e93fb393f2f60a5f8992629f8865e92e56d672f60c9888659d9c12f5b2e49559ac4a0acb216f89097ea92cd921065f94ea94859b2b) (k 8 15 0xa3a7c4caa42548356d3228e9520d5ba088350e4ac729c53b64b28b92a55e939511524c9075b132a0d2494aa24cae44985327f2f2deb7256387326cbdac6b917a912a414a8a2526b122575c89107d48ae6b612f5b9285c8fba161c35add4eb117b163ab1ccd616c4d8f77b58eb653a542c4a9b2af3216f853abd92b32ceb190626437e42d51250d54f90b24bd59813383a7a4a8312d21d054c5514853254acd8e25537494879bea73063d8cd8782252a90e0dbe224735964e8312a4c94d1aa66b04a5538cd298a9254bd29eb29ed855a44c92144527a09be892caa541d8c4aa0a90843d7293a646f4950618f2f27d7e930f6bc95153d415e5aa4bd6bad92f87a4e94849453a8a52992a58e2a295485beb3958bda1f4f4dcabacc17b5d49565a8a8a968954bccd8784de8351596c6594b793caea6bb))))
(br 135
(br 109
(br 149
(br 146 (k 3 6 0xc754d4533466ca52f) (br 164 (k 5 11 0xb1d6c4e6b65db2ea8a2aa5252c322294a668ab3499a2b272caa9a5345) (br 173 (k 5 9 0x8f51539166a9889596c6a7a8a9b27648c9c6353fa7899255129cb344fe9e448589371726506a5) (br 191 (br 38 (k 4 11 0x5153b5054f98a7f29544c145565) (br 29 (k 3 5 0x94a2acd30c9b) (k 6 15 0xa29294559ab2a4e454995281fce69761a0c4391c334a549cc34194c66a4e7719a25d868f3569b0c310f0634c775d936171294559a20d4a938836188e31c872aca61fc574793629))) (k 5 8 0x98d458319a8b987294546694b3327661a4e1879749d0659533a788ac9ca53b87f24d37a3)))))
(br 89 (k 7 14 0x20cc12556e47d3c16f6f17c432ecdfa796f06c432ee933b58c61d2a222954a51da7877334941dda61bd7629452b4c4da5d1e4ccce1231d2944a5232727eaecc65e5b9174c4107295152327355bf5b163978c34c53961d2f99aa767) (br 179 (k 4 7 0x13312f23cdf25ed354eb69b) (br 77 (br 173 (k 7 15 0x478a92b90a489b2106a9458861325286c5717a436392f3f8ad6fd8c5310a4bd935498e2a4ad6fae61194549e2a1bea92c48148a4c9394f6685856f9cd0677531315688f51481284c9529621129949556d3) (k 4 8 0x51c96ad269ae698dbc9313da6a7f63)) (k 4 8 0x4cc69b34b99a649ac699c744bb0c4cee331)))))
(br 149 (br 151 (k 6 12 0x2828b9beb5894d248329cb916e955d8b75ad562d259d4d154a5873b12a5498ecd2528a8498fec1aacc3d186ad4529456fe34f295381fd8329d7b7d62cd5113295c86396b5c9aa894e6b731) (br 102 (k 5 8 0x2bc99a2a0a6932de524c54d49e22ab2228bb4c54a2ec3) (br 179 (k 5 9 0x49666ada2ab297d176c930e53452fa4cd5b8889fa0cc430d4e9997645e4b4f) (br 186 (br 67 (k 4 8 0xadb1cc9172a2a76d326cab30cbb) (br 60 (k 3 4 0x2e49b276a2b4cc3) (k 7 15 0x2229da8294d842948b599866f31c19f3e9b0c7244d35c95e4d9562cd86b11154cd4a4a572618b94d8c12bc932acc3588ab2ecc32e7762e4bb30f062528231e22949aa2cc9b2acc3588cc5393631d761be9522d862665da544aaf6b2d6ca75990456d4552a4e6195128b295c93c578935c9361cd1537d5d6988aa55865d282516521bc9b5dcab30d27888c134cab30d626b))) (k 3 5 0x94a66b92acc3))))) (k 8 14 0x5795b6719c8f1294d91f4f23a989312f5864bc935991d4c4af15259b0d5623a9b22e3591ec32cf16186c199b1d1674f49ef625f1712f4daf4c3b591d4c4c3334c75dd0c9f9658ea8a29eafa999b5b22e45da6b194e4789e92f4f4cd5dc5c18ebb9799b49a1845d4e47b4d5627eb1286cbab72f14b3d3249790e2952abb598cb9735399eb322e4be9266a7aa3d0d873b286ad88b97aa756d5614f1753d532f5762c59f4f431aa7674752f12a3c96249d1d9796e8b27a8e84330e5e5888f2f7434beceab27a4765e98aec57c379925b94ac6d6e5ec1917588c92de7aa7ced6733)))
(br 149
(br 147
(br 109 (br 153 (k 5 8 0xee92a6e9f53cdf12aad8df9ba4ab3125398bb36556bf) (br 138 (k 4 6 0x18637e774d324d518705) (br 163 (k 5 9 0x13f4531c5daacbf8ce933066ae8c559ab4317f530e65daa6c3) (k 7 15 0xab68c6fcdc8ec94a294554c60b0eb1dfd0658c8baba17ea5a0d24df1d8c1269612eeafb1d53928a7e0cc1a4d6354cdf9bd946392e07b37d8e5b97e31d569ba0c4197ebbc193f18f4f37ec62c6672ecdf59aa62ed6354d875b)))) (br 97 (k 6 10 0x172b3455621668f2757edf1475954d2e592a0c850513a22b6154e0ad90a94948b25556062a4a2d212551ecd) (br 89 (k 7 11 0xd51ab5b5e4c7454929065c8df4feb6cfa668aac4446924c579365154a9112cb419ba4a354c95e54d56d11456eabf13f2feb68a848af299c9499ae45fd6c9292560a76c986f31d6e47cddb213299ae49ba555b455ab05282bca6721) (k 7 15 0xab12115ecd5d94d63133358af4fd57432ca27d4f37caf10e66b19ec639b228321415763d9cc2ae6612a92aece6bf15e6c933a1a3c3392a444b745d8e45db218ebf4850533576831396695e4f8ee29860b35063986fa0c8a87ba39cc64ccd768b0a922c95669b20a65ba0d8e0563da86bf14c5f9dd7693037eb78309c975cd5315f3b418af2fd2648505126bf3984bd1d65a19251f451d9a9945d569b))))
(br 153 (k 6 14 0xbbab71d0add9cb15d505caaa688abc2bd5f15e9f1fcdf0df43aecd32c6ce82ae436e3acd28a52966bbb0caf97e30d66448cd6085c99a44b7eb763) (k 8 15 0x9792610cfec327cb323a5c99a6192f25f5756e765355b12f59f2666b4661a8757a7aec0c9a772f59ae51154eaeaf32ead864aa48514f39598b361894b04414bf36ccd60e4c5170a4bc82abcbfc9accb2b2ec6967a8d34a795e2bb4f594aaa235797d6d77631265f8a6358814450611197a0ab90c197a0b1d4ed4561d6620b1d3353b4455613688a4c5309b8ea0db6c723a6184fa9f67414db2ba2933b9ccbeca27666a3b2f2bc66a7c4bcaf9d93e8ea5c8953c14f3b4765e4bd755793eb314a4bd7266b06a225c8919ac115e8eace52d30b293f1d51436d76c1ced66369831666dc74cd4492e0f62eb2abdb024bb0c4d8f636d673b336b6df)))
(br 147
(br 109
(br 95 (br 57 (k 5 7 0x16f532a73729e4c6676b0bb24e9e0773799d8c9be2d7f) (k 7 15 0xa6a62648df1fc8b54d3354a451128450b64bb122c107f2848b224bb2c2c14387f2ed4a152674daac2849927c254755dacd0e4d8b0aed4ad50b12ed261524a9564fa4a509268713ea526cbba18528fa4dd0c331434396283b194369c3f4bea6c7)) (br 89 (k 7 15 0xbb494c9ccc1be9121cc3949560be4f99c5b354a7a5ebb37cab4a86fca56f54cd5d184ccdf6f2669f266df4fe9292d0c2a48557cbe25e248c5394882fa9e97b652e194572ac9e474916096b53d431bd2f5d9395140ca5f10a834897729355bf5b0ce5ba8617d4ca8299a762fabe67548732458224a6093bb5d7d6f53c4c93ea78f66f5d8526c658cbbbaa7e91139ada6dbf37) (br 155 (k 7 12 0x3796b4fa4a8337c2ef06d39be9fabb5b08356d9b5bd4c4184faeede9f848a7dbf430e65d9261d93e558df2ae87331be2ae66ada76177434ed06a99accfade6f95d5bcacad73fad893a992527ca0dbc6f37e869b) (br 153 (k 0 0 0x0) (br 167 (k 6 13 0x2deb4e8cb2adf915252512e45c9f30c4d8a94f9425e96260b1c9fb7c96982b4aed0692d0c087a70912f8ee58a4cc328f45355be0fd2f30c6f4b851dbea9a5e8324d8f5b) (br 191 (k 7 13 0xa3b7d25326ba917832ba2a62e4598e4a485554c73553b6fd8c22b915ed6525e52c32825e9226c98e27ea92c5be4b8a097a58ca46caacce5049164ca62ec6f9764bca49f0f2b19832f4b19f982c72c69f90a6c9766098e2f4fe4faad062958743) (k 7 15 0x15663cbc5d90e338fe619bc2dac663a7c27e6244b7d3f18e4f976978c76f97c17b419165f24b939fb5e0ab2f99c8b31ec6244d91b2d79fcc7498446525f204c7284b70ad51e52a29aa58a4dbe1172937d45618c354c63a4ceeb78d531cdf15658d933fa4aa093f489b2495414b98e4c4a150440a44b16f93e5f13e6f9de869b)))))))
(br 153 (br 97 (k 6 15 0x2bc0ee76459568f1219d95632555475635ed5d54eb7af1219db56258d6b58bc6f9dc97b3ec796b6fe5c178df358ee2ad1f4302f4abbba5f5ba4aa6294cf8ba42bf292909774f) (br 85 (k 4 5 0x152bf23a295616c99eb3) (br 89 (br 157 (k 6 15 0x145c0ab258982b0d6caaac6c1aee94acaa0ac260d24a4b1660ac258e149e9654e6b65897b715ec9cd4d21) (k 7 11 0x4de8288a5f494845052f908c8e15938baa76b05f9ac7b5153d8b9172c664ca4ba9832fa48c9a9d6caaa3a57939475aa52488a3b3720d2525d928b22aa997a506428b953525176c917485be17f5b48592bb)) (k 3 3 0x484bd17f17)))) (k 7 14 0x121218e645d074313d6fa4263aa68b91754eb6b3286a4aa7370a92bd9e3b95345c7722e8fad8af32521cbafe1dcdf33cbf14a4b8952a59f17129254abbf97b5ae9e3589b1ecee5fcfc4d97e828af678cf2edbebd0ccac749b293b948d933caaaf62eb7d39ada7ab3153a3c8686c3)))
(br 109 (br 97 (k 6 14 0x4f4a794e37d66811665fccc14518b24ad5651d1ed4f9f93f1dca753d2e37d6699ca4266b31edbe8f) (k 7 15 0x2c65da733325e4798e9f8a1a6e59b4cc72b73f4d9233b04d98f3f2ee774f2e6a7a7ea8826d0629926c725c19ec649aecb3ad8a717e5d966558d24d94a35282a8acaad9846f92ca79a66f9de862b63baccbf27f3729dab1a47d296671d2b631cdf2ee862eca64fcc72ed262ac654a5a6252a723e66cd)) (br 105 (br 153 (k 5 8 0x2e4af474156b929f0a37eef6723a13eab2ed4e1ecbb41d0c66a722ef63a285dd663b37) (br 169 (k 6 12 0xbba7ebcacb6b19d2f0a2b3d3f53536bb8cf65dab2ed93a7841d449c97e7627e9b3bd0c53c675cd439d8ac9acab29ebb5c8b7dad8b4ecbb57acc9d95e66a7337) (br 177 (k 5 9 0xc12e6cbacd6717f1672f37d4fa893729b2f4e6ca17655accc1949296367f43) (k 7 15 0x3054db2d5c9cb4e97dbc5c94d4fd061188bb984f6aeb7ddd4d2de4299b3f4dd3c2eb935dea267aca9e9514853db9b2e53f16324cfb0eb9d94d94f6ceb3176569928ecdc2433b604d3a9f2f4945ae5eb0c74cd565454dea22bb2551482ce537159bdcbeca2ed8b31ca8cecc3335595167a28a8e99a9b2acabaee5343)))) (br 153 (k 7 12 0x22cdf2728eabc45ab24ba1c57a948eab22bc2b56c673dae44797e6f8df2c27bad8b3358adacd16c30d53255937c472efcf1773055e152afade5cac992238afcbdcd673b14e30ca533d66ab26e15e5cd1445b271d4ed662cca74b9454eccd6091d5153729c57a5eaf9beb32fc5fd86b6bb) (k 7 15 0xa192e52a6c55d63a1a9c5387f2be6e4bcafa194d56e9e830adcbeae2bd3dcf95b4dede4dc9bb24de4f95ba7837d3d8e2e4956facca199a9c86789b9f8b77b29eb9aca9ececa1af6ab13fbd8b6b2a76a7d6c9d956abd4d2e1373f4595b2ad3b578af22d53b197b16ca2d6d6315b40ab264cedbe0bd538ee9726d76c3)))))))))))
  · exact (br 98
(br 149
(br 143
(br 100
(k 8 15 0x7fcf51d11746d865b4bf10ea11a7518e85faed1b7f8b15c93b3fd1dce88ea9e7fd2c7fac48da7ebfb093b1812858745276b9166ff9eca429f1742d720da2e54a4b966a7c5d1561967186aa9668acbe7693ce47f8ff49d620ffb8a1d612daa9a592729d1d3fd7e15259b0cff4765e29cb32e459bfe7b11165516c222d42a8a220939eaec2773d54916c317645acd0e27a8bb0cb342f06454a28e240aa33d60cf223a7faed0b116c32cd7e2a6bb296488f245acc9ca7a88b4d1b97d24274b961a4e698a51766fae6164f57f524d58aa36266bb14ac342c25f6353d274cd2d5dacdff21)
(br 144
(br 111 (k 5 7 0x584d52a62ee8614eb9294cd69c2c698ca8594b5a4cda79756653f61e4f11) (br 106 (k 6 10 0xb9624b14a53914a7fa4e25abb34d72991111f692166d349cb72ed734f0d398a965dac68da762edfea713149e0a2a419d72bb46dff33) (br 99 (br 167 (k 4 7 0x5aae60a8887b293637faccd3) (k 7 15 0xc120b6367d9325b3f46c5cb12b8a524f89955512b2a735d156a1a163fd31599a787216558b95d9a64515d7f85da659a2bad1a65395264e530ff4c4a5334a1ae5326113611295528894a4b166a2c3fca94cb2ab2ae26087fa65715c9023365288962b5)) (k 7 14 0xb3ae60a85d3c2e60aa6a373110530f422869eae5614a68e8acec609521734d589692c75a2c43d1974229a994e4b92572a264a9288ea408a11446552850d2599144b51536914ba49533fed25aa64b94e622262bf8e253a644c91349133574835591b3fd8653a16a916e559996094e54ae60a0995096b4d5a4b6ac6a7cfc69976890952a54e3e932a7b0652cd))))
(br 108
(br 156 (k 3 4 0x17461a4ebf222cd) (br 136 (k 6 14 0x5b4c68a5a9f31baa3aa8a9a19b3154752ce91d50d29c2ac3691fe29ca95f8b93fd2730d2b5505a6daa925453edb71172d3e64b89138522f61a6a522ceff4fe7b05) (br 148 (k 7 14 0x1c4c10d5488e2409820c4811c4c1b49e44aa5e9e99a150710c4c1b48f413f31675854f6d2a494427ad331cdf46cf21e4a3a523652cbf3353d5150f46f4a650c3255326545d4750226cea6aa845763a5c99a7f8d3a798705) (k 8 15 0x25ea5c75050b78eaa67f92a284d59e88bc74c33fe0a3fd7e97dc454d719da9e5fa4e6690f1ff059ea8a1ff052fccd8ee048a92f8eb04a697e296a49e45d59cbf33466d563a13266a84511a5693567b510bd19a9dc1693610914c8ea614671325d2fc752a542289851f4512a74a3fc7fc6eaa296952fe5a14b265a15157596a552f17297d5419d2d4aa5e5fdc57a1fe8d91bca942951768595659afc5d6a86a9ff2f18ebf18e5cb363b31))))
(br 136
(br 105 (k 5 11 0x58a446fa929b025ac6a7c3a66295be4a62ecd0b54cd6663ae44bc8f45b0d1d) (br 111 (k 7 14 0xa796e58ae49797f1d49ca522e2974962458da4a9a98b12a6c256d7f3353d5256d4c6521834f506598ee9521d2f2c572c30b54aa7a5f84acc4b9588549229d09554a2eb923d296194e9b14e554512d45ca85694a8a9a53312931d978734a4d55f9559eaec58ce6a9a462fd064f5770b) (br 106 (k 6 12 0x2ed953fd1d11d3fd6620ab393852ace1e5d98f4f1847d01bd670527ca75498250a3624f055dccd17) (br 102 (br 133 (k 4 4 0x27a99176a713998a7ab5) (k 7 15 0x5ad2910a4197e5f5054c8fa09f82afaded24b94e6661b47f22c955385c9456a4ce2eab48c9885593ea1264559fec1a494f45e526151d585310974cb1b494a494b06d231d292467212e91ad47d2648329d72bb16e4e43a1b90a4a4992452a17487e8c971443754a2ec3)) (k 6 14 0xb9236879fe1454a2653993a3a24eb35cdac5a89797e9b3fd1da49845d90655e8c1394fd6ab35c8967fe1c2636b4da3a49d4ac3a2c246bf4c8a625e82ae54927e99598b32949b308a545d3d17)))))
(br 156
(k 6 12 0x13b27b0b4bd151aa5899a9dabe29aa7d2d8318eb116aaacbc50acf3d3362e28b3d33616b919a3354b4bcb1cf57329)
(br 164 (br 96 (k 5 11 0x42c69204a517ea5a5ed5296d323acd296c38de475162893254e9e2175d508cd8b8d32dd6b29) (k 7 15 0x31c9137d3b30cff112cd19bc119a7f8d487a364b4f4a3d4c20b812a479408cd605222faa2d6f42b895b336a2508a7ac7615c5b15467e34ccdbb961a6947187292fab8abea99ff4b60c699fea2a372f0c34cda6166b563c148d9a636b3662b9)) (br 168 (k 7 15 0x624ae97ae486fa549f14ac72f46397b8959ccd8e8bb37daa3557d3346399b1dccae44bd673363a58da458cc3516368b9fe29e7fd2c6aa54b13357514d56d6946e5eba99b6d24648d4d4fc7b1b5425aea4699be474df6397a6acc5732925a509896655d8e9622e589a68a1574b545e52c1) (br 96 (k 7 13 0xcd1fe48b55054747f94a53d8e66aa45aa5a665aa4094a34cc7254a982866e663ab921e9fad62ce668da16558894cda61674f63e24829056999b691665d8ca2acb334d4e378a711250b52ce891d7495b0a7acd458b6a7a98c145c94465352792853234d6a0ff63accbb0b358572d3a7a2f29) (br 92 (br 152 (k 7 14 0x4143ea544bd4e21eb327ca72ad1b99aa443c83204914789dc149dc74ce2cd055165e8d8c34cd7ad313646c4caec69c8c9fae82a60a7fa3a1c47b4c8c2b329697aec9ba789325282a6442d26919a63d9a447a049f5ab1c6993d52e46b596321d3d9d8bb12b4b21c69cbe3a4f4b185b7c37ca74ce3a475322669a58a0acd) (k 7 15 0x47456cb2a687b811c4912c482a5f711bea686fc74cd604adad34f48cffa593b878b530cdf9f8cd30e3629f4b8bd84b89620f244a04a1414cd2c4408e219246c2296a1a8ab35dd4d1b571c0ea42a502b8961605425a4a1415633d)) (br 176 (k 6 13 0x2aaccb12a9415690815a8e2a7a2e475be0a281669aa25d3b12ecd3fc69c8c619feb358866ac48ba0c714488296ab14883ca5c890cd476ba5aaa54329) (k 7 15 0xdf1f44a95d5c46996a95cca6459a365598e6199a6f861d6da320ca74fc8b46f52a914a6995331dbe668d331cff82da42aca753c56b0c48c815aa9ec7166df35662255122c8e2334d54886a8d54dcc46fb0c2ead49348329e62cea7ad8b3463bfd6212398d75c16153d302b51864c59a7fac54329)))))))))))
(br 144
(br 138 (k 3 4 0xb15e485ce4c9) (k 8 15 0x4fd7b2ec638b92ed66619b7271b69f96669ccc1be57afeafcec31d625999224d055cc9c61cd3a9d3c4ed4982d84b3a7a54e82aaa9ea4bfed231ccd2c45970ece89dd84b93fee2c9bb9694b4a7c1482e85712c414ac72464e57976bd9a666d05830b1711497fd96d214f526d3652cb3d9d853cff2f6d3651fe4ea6ec99783fd99b2da4a5285338285cb24c3334a4aaa9bbfcb2ceeee2c453d4bb2a670560c0c5953d193415a4a09933f20aa0b05ff1b))
(br 108
(br 168 (k 6 12 0x2822e62e81d3c5062e81d149fab6608b4a8b2f25fad25e30ebea7e0d672fc9fab652b36062f4c72e64615e44a9f5b3062f1d) (br 156 (k 6 15 0x27ebb97a5299a815754953e0a6493b2f653611295550540a9381105488ca94ac0c154b2168bb350341) (br 160 (k 7 15 0x5a49518643ed296a7f4f0fadab0220b0b2927d1ec4154b52ed581b491725a9eaca33617694b9054f4a9c5c5f9b70b5985d956a529691609835ccc32acb39fc9c8593d16e66c2e4e9fcecada5236c52a9f672fccd8593f3063745155e0912225795e969cc94b4a6931d) (br 176 (k 5 8 0x5956951e9f0522a4a90f2850545cc9a78919930342e7729) (k 7 15 0x56cb34f49dd24704952f653695545b68a8e894c752751515a4820549576b64a8db29457023024cc74c9416f22364cc74c9081337423692accca6d232762a10b325ca58292947579294c950a5a9108117e3ca663a0451f5023692aa4a8ab924455abe52c1)))))
(br 96
(br 164 (k 6 12 0xc0bfd3b2bc912cacd1724895e504a166ca436cd3334990db34d6a5099bc119ab994c74595b65799abba2ea79a69da3a4b616a5) (br 168 (k 5 8 0x8e922579fe66e648bde4a78ea46d0f7f8812555d8ea8b29) (k 7 15 0x10b5953d0db9395e66971a2de4a794fadaca9e92756d834f565b88cd5e53d2252b691432bc7340e3a50d230e6b340dfe16e0cf5b4cacd1b42d7213eab1b41729f55976810ff4767e9da7aa1942a5c0d172559a46d1721e99a7eff4ec224a1256c258a96cd6d8b48ee87162a5ac24ab34254894c8d236ae5a729)))
(br 92
(br 156
(k 5 11 0x37c8bd9c94a4f3d52c8bb3420c932ec7b4fc409329d962b33354f638b15c581335a705)
(br 148
(br 145 (k 5 11 0x9db4c6c60630dfe5121e1757da2986a79fe93169408f2488b3324c3589f54345d0b) (br 89 (k 5 10 0x4bd3d52ca8aecb109fa0499b893b476c2a890b58b1cdf2a248992d3) (br 159 (k 4 6 0x1a70f151819131d0cda8b6258ac31b) (br 187 (k 4 6 0xb112eb4b344bb1c6d1225895689) (br 68 (k 2 3 0x18154569) (br 54 (k 3 7 0x1f6ae99a1e9746d17) (br 173 (k 6 15 0x11d3250250962a8ae24a8675eda481a2e546925eef42a3454753b2e863a10ce49a2e3529e1ee066386745d7a431a64a8d363a2e51) (k 3 5 0x8127c95574bd))))))))
(k 4 6 0x11d4cd5154c8bcbca8a76b8acb3d)))
(br 100 (br 156 (k 5 11 0x2fcb1166528af5eb32586ba40a9345115294b38ba8252e4681b0c2c53d85a2f27117589b73b) (br 160 (k 6 9 0x52cbd2fd4949c579862cd437fa4f0f23a4494bada7a476a293c5ca2a1e4f64f0b24e61a8a2fdff1b) (br 168 (k 5 9 0x23681bfd4535a97a971d0168eb712f549a2828c3dfe56d5f5a63b29) (k 7 15 0x3fd1d2f48a8ff52a3b49115a294a0bf57aee3e91743d149b4ec87bfcb4a8653712923fd292932f59ee2910bf7f8b4d2d3751e3a9d87d2965fc749dae3452946dddd3f28a8eec48ee644fd7e912769eda693610db2cdfe5c481a290b45676b1)))) (k 6 10 0xd337c69d3c6994145dbea7aeec32fa91a8682a173b0974fcbaa7ea8acd236390f42d3f6fbfc5093fa0a0a48d3f5a4d6c546d22502415694fc22c8d15b895b5a53f2ca22c8ebacd)))))))
(br 152
(br 143
(br 144
(br 141 (k 5 9 0x244752969a5ed8ca697abb0bacaa5e7f92f3fc75a697b55159626d6caaba3ea66d5) (br 153 (k 5 7 0x3549d976559862e5a7050b92a5764ecab2eda6ff) (k 8 15 0x3345594727e965dc1453e96ff29e53abb630b8a84cd69841aa669aec53cdf69d1d63828c128e49576d37fcec829fec30bd548919c9723fd6f31cb9172bd4c989684c397231d8255a6454944609747517255ac45897255af69a17258d342d56260e54639be699142254d6b562510ff58974d68c12c4ba8125aa5ac860ae3532ac58982ac9523cb1c50d8463976b9828912ed49564a794e6faa4b90abaace5ab0b)))
(br 99
(br 141 (k 6 10 0x4fcbb136419575358cc898287a7e9317269e535d10649aba8b03fca753889822ed72589a6b509f2b4bbaca5325) (br 145 (k 7 13 0x10e8b18360a22475115291d5c9877facc26e92c2db25ca229b15d6c92d3357288aec4752a9e96297b4c4ddb258a23850a52c432ae4a2a5aff59926365252e5114d8b9445762553d2c52f69dc430563858bb7f9a753) (k 8 15 0x8eae44133505284a92ba1729b5ac60d74a59be878f2aeae2b198373398a51b25a96b88a6c444b94d98c732c696aecbf96eaba99112e4c1494589835d1365fcfc4f97753498bb2b5391829cd75870b14394ac39368b1825c9629cc9461c733fe224ec733fd825cad5670b0b160d6715b4bae858d74b3d2e9e575995c64a2554b4bd05a493b9f94b5753fb988e9635d53ec652d2f2e44f414b1ad8aea94b513eff2e6164948b2d497d3ea6d3)))
(br 94
(br 88 (k 5 12 0x24699986cf2ac565473fccec98ff2988b2ae5eb38ad43e369fb4c30d1669a16df) (br 92 (k 5 11 0x8e9ff3348d1b42c2cd3f59d594aa964751b979334fe0ad318655a16a90d38ea16df) (br 80 (k 0 0 0x0) (br 108 (k 7 15 0x23a87a16b32aa8b2d228a7c7f92f8da1653d3337daa4be9a94d4ca990eba8772254f5d52a97e8c46d7ebae6454e4655a361ab4b474bf85e3c4889cccd230f2a8d2c9b90753439b9645691e52d4a91b5faeb851534389eba9754aa5e5fdc43cafaca8ff476aa2ab0bbf86ab490b34d3346c9b30cffa9d9c494df2fe16618c3495298d8b4a54619e5a699d242acdf859a699a373f) (k 2 3 0x10537cd5)))))
(br 89 (br 164 (k 6 9 0x3550f37d051aa5c9826cccc41676c323a9494a3053f49daa67c2c6aa5e4140be9e4da54795c87960a22d3) (br 174 (k 5 9 0xac9a73b1296c96260c2cacccc6a97134cbb63469d56165c8d349dff53) (br 179 (k 5 7 0xd533c88a5ebfb4c589b288972df15b4ee66a5a161ed9337da73f) (br 184 (k 5 12 0x8eccc43962accec5ad5222db2c996a69c2c1ff3342cd348c9f588ff37d72888d36091142db353) (br 194 (k 4 7 0xd3444a7ad65ac2cb5ccc244ad27d62609b353) (br 199 (k 4 8 0x10f364b516b85aa6cf37c3666697aecc31ff23) (k 7 15 0x2b4bb43c565a6444d999860ad25c9b288d55631b288a52bba991d1be3fd7753d694f4f437d76355115a4d925a9eae6aab1d4f46950df4fd72588a9b558254f5a8126615b33a99762d73f85a46a9111476664eda653d6b85905445293fc4ccdf82a227fb4d23176bfc2ea799))))))) (k 7 15 0x1295651119a608cd25d066cc2c934cc16d45bf9298d8f642d6354d33889b2d3105b18c199845c451d3fc51d5994ac25caa73b618569125fc44a521f4d4a4bb252d935456a1e574a9a6cc394cfe362ac6fa9eb58a733cbf2ae7f6364c559765aa9ec99cc7254e4f956935cc5f976679575385a46a9)))))
(br 108
(br 142 (k 7 12 0xc8ad2aac0c52b6c5ca6e63a373f17a6d89db1cb92ac5ccfd298192953e5e52c63b3459b6e1e2f4490bfd3a765eb1cb991d742865f8a2ab31cb95642b45dbe9425cca6061a74b4e61618d26d7f0336cc72f63749) (br 160 (k 6 14 0x52529639555e9556dc2d2f48c5e9b6aaa6f1b197a1a9f0f21e085966a553d8f0f4a6869da6e97863c3e4767236a3a5e87a773f) (k 7 15 0x14a66d39ae8bedfd475569227287265b70b4bc5daaa9cc0c575332312aa4aab1b272a39744c939456ba690a9955b397e6dc2c87c8c36d4985a1f47d0ba29788f4e53753cbf10f979b65f8f41ed54879e49ca1e9fcb4d243d1b4c8918f30315391c6eb2bd2169798640e4617e5397a9f8d9232d31b644a15d9031e75206ddccad26cf228acc91a7ea4d6c9fa934f87a8f29)))
(br 92 (br 167 (k 6 15 0x23a90b4cdf2ed0f49d2320ac6aaa8e866ab31d4e50f2eeb6162cf334bb99862599aa8f250c76a303066a3a4cdc4316b599255451b6060a55992ad337e9234d7a1a7052f6430b) (br 176 (k 6 13 0x2bb0320b212f494a0a87a3a42d2343d3f49d51bfacc4148ef0482eb55381b325eae246d1dae91b9f8bd53d6c4a6062f6168da3b37) (br 203 (k 7 12 0x2ac20d56579770327c91a3685976c74844752981aba4752346d0b2ad7a90a24ad95b1b5a66f8acacf1d4a505639034f848ef243b4c43a0ac75ea429b18d4e4bb81aba90cdc12261906772ec4dcee2f819034d8da4f97aa7) (br 68 (k 6 10 0x18cc706b63af4476b694a16b311dadadea3a53432069fa43372fab4a0a4151d9b8ab478bd252c74d8c7ad887b4cdf31d677323a31cbd4d91e1b55d59a43cd) (k 8 15 0x40c43da66f98eb311d5a93b9ca475b2724fa4663a0c9f93e9097aa721610f699bf032068dcfc4c94a82b1c63af6b61279ca465ad6c8edbc8eca490d1e86575034fd215166e26e699bf0327691a16b30454bd594c94a82b1c46da64158ebd486e62f44765285aa2b32a6aea7e90cdc2046d18e069f8a54158e246d331d7b5be6a6c8193e5e8fa10f699be6390b4ddcca8dfd6654c94c0d3f4866e2f252a3afe2ec6fc0d3f1beb312369af6b64a50b51d459b834d4e479366fab69bc0c43da64b9825d9beb309b50e1e5db1c6998ebd20a5297ab8c86e610b546e6b320a94a3b371711b6069f923638df5ed6f9a77))))) (br 96 (k 8 15 0x19e69a9f0323655b6cc71b62c4af36e9e4a90f13244a5303525674f91d2bca563a3c85a4620e061623aa0aff0ffa488a4aa0b1d151b4ab2a49324fa95b60fa56962558ab52c0d9e14b0366afc63b82a991d4a6ba9f9554ecaad64334c7bfca6073714915f292642652252b4c82962cd81a9c43dfe9188e9f58e13f7fa46db3990b21e91b6d0e505059395e4884750e48a6448ac5a6b31695e5323c8aaa8e5d85a991472ed323ca06b25282d6b347555621e4811d4a5416e321) (k 8 14 0x204792bb391334ee06939872acc785c1442da691885a468da1e2cc9bb8b4c34e1e34e16df5e859c2d2f49d0f1a7232feaaa1f1b6384dc2d2f25b2748c54efeaac6c5753659c3db61a663c1459a66a5a870f49c94c6e7e43c91264638af244b54f83c96aa72ce1f291024f8adaae99ca52f87c158d0ada2aad27ed2575532fc87d6d43948a798e6691463af533710229e74abe96a969696957d4b42ead53f59246ac90b9da0a4ecb5566bb398195116b590859e52dacd1c46eb3551872ae1681ce449d034c84598e31d5e69c2d039cdc642b1)))))
(br 155
(br 146 (br 144 (k 7 11 0x2b3173fc698b364a8f3b50c3249db054b8aa868bb6c36e0aa39928accc7fa4e9d8c954d174eeee25f655656f2fe5dced3db489d97699d6499d55828ac0c8bae62b240d93691a6cf9d8c12e4cf4fd9b1b) (br 156 (k 7 15 0x4152d23a4fe4ebd1592057a2f5228eaa2b9172991b68197aa11726d0a8ae6b2a7a3b291055cac46d94527f1d2e5275eb246993da293d416c242d056856227e91284b1c8aa35d28a36e3a938aca3a66a0b61605515ca5399) (br 160 (k 6 13 0x1470c734caf85aa697a4e9f893cfe36514cd2bd1d8bb6493a36a9a7e474816b62e45d1d42d1b49d7ac90ff46d276d8c749ea6334af6351d8b9554767ec1) (br 148 (k 6 14 0xc5af6a5c0d0b53c8acec85b6c5ebfc5790b415175c90336d1760aec2c55d2f6fe579fe60ab440cb334cdb4fdfe57a9e4555d36e76c90d34beba999fe266c16d94b36d438ba7f1d2466d9ff47) (k 6 15 0x59466c1452852906956085db06ba182adc1479408c14c8a88f57a2f5174895a5459258459cdb82b06aa54cdba388ba448bb063b59))))) (br 141 (k 6 13 0x66c8427ecdc1ae62de63b36c616941c84d92f4c759d739da4f6b055ae6564c969cecacb36435d0cd4fe22a6a8b33) (k 8 15 0x4752f30a32566b4a2a60c8426cad4f4c1a4ad2b0aa2d90b354eba6fca44464e365118e9fe20a66d2459d3d415724e4c18e99b17272bd1926f9055c860add4366c8576474ff22e9097abb55ccc88a8e484c7099a9abb2a34bacc5d721bf11149456c65ed43bfaaa485434ccb99ca53176686499a2b2c98bc84d94a67628450d84c127288a932f254cd8e8a9a67212cc4ce426ca227d1152cd3b4ce42b57fb4c63a52888d92e4cd4ee2e3fea65149c9a71d3367f230d38ba922fcbb34c699e4b1649822ba5495d34e931d4b5614e434e3a96ac29c99b176c85863a64a735d23a6999b17948a5a7e7f95393dae230b)))
(br 143
(br 144
(br 141 (br 127 (k 6 13 0x2a4c928eb1aaa6a97a2d55d63933888c3548a94bd934d2a62a586264772f4c32d525698aad7469ad52563da4928b4b0f3d4b525a3abe0bebb3255399ddc51da627d564cd2529d76c1) (k 8 15 0x26d4714acd98224a99a956d50b4c50aec286a72dd36205a60fe97a9576c91365d8cf64a1c4fccf4da4424ad3a38c75acd55d8d32d49f2ed922bab5a6c6a5554b6d260aef2530eb5a6692d84aadceb22b263aed55b6961136c3ad73b4cec6b927e9ea524f6ee9d8992847d29cb99073319eb5b18264b960c1499a929e96b114a494a234d13244a95761a6a1ced7714e5ad8e8e5349fd65815dc9ed8eaacd1593368e336aab184127e52a7aa91b4bf58c9fac6816483b88e5397e4da459ec3)) (br 133 (k 8 14 0xc737c41942588bb60992a50a55092553d821bc8b29cb5549cc29ca5649827d18e5d9be8730e37cbb4da4427d8e305760f75923da60f6c920cbb6f869c5d875aec611ed312a29da6df1bebba7ae44196628e9cdac60d75256385dd3d872935d6a8cf2d49d2ed921479fd4d835cdbf2714d445592a6a632ade9c8d3a865ba64a9558df58cbb34d7250c631cc9311258a2cbb638a1d8c912ec50cd3c3956ce94dc8ac33994b34324cd5d93d53cb5292c9a8f2516b294b5a63564e1835d166b54958eff) (br 105 (k 8 15 0x2ac64976b3aa2929045deb55f0832fa4ab3c1482aaa5aacea8c442ad29a587b23c52cab9fd0d2fb193f58ea65853d99b0c828bb52ca3a97055c8b92eea699a2b4f0b6cbd3f4f6a6c5aee52e9e4a5394fd2fb18b6a7b29173051172d53f11a18ab54d6199b34509926199a272a4a945ad644bc9fb27735c9aa4e82053641b2661966d3ae70ec98b829576489614968eb9125a3ac60b3b0c95c547ae85dda4aca931551e4a12ec951cbba795d61ca398f4f497264bd3d22a60ad4ae936c3a64aa9774f25ec3a58534f73d51d7f64d2d18553f1e63cbc4f98e5d9664bebb3bb18d5af6b1cbcc9ac6aebb6a7ced3d1874ba983b9ec3f2cc8314c9da9655a3ca6b0b2f5de66ff) (k 7 12 0x2d7632a24eacc6a942b4b045c8a1639aa6fc142c6ff649be4e87d37daa63c542cd53a5c5ca59154167654c5dc45059384f5724b45fa7592bb7f85dc9c2e576ff4984faa6b0972c1668c9335173305ca66cd286c75daac668f62534b5bccd2ad2e3264e6f9761929cd2c66a2cab0ee6f99abb9995920c6fa7ec92ec2853d526a655c552941676c3))))
(br 136
(br 139 (k 7 11 0x4f57658ae4a286d27ab92e96282b4c2ed72296b9699573327ea5936ad97622d4b2ac6faee6625cbba18a5956b12972f415a6c31390c1559725faee662ee460be52536810993069236aac9cca45dae5a6cd0c72ee474f) (br 99 (k 6 13 0x3fc934fd270b99fa4e9cc2d4319b230476930bb595649cb94f5873fd665db2a69a46b51725dd3c58d5348c8ea4cbb85966df) (k 8 15 0x14b4e92f458c958c8b5d957333049b0891d50f9996a5da4e0931dd5acf2c693b25864dc6c2fdbeb5c2ca2843d7261a4ed9354c999a865acb552e16267453fda61055c88b325862fe4e7fcccc1296b5a1f0b1224d9fe8eb4e9228aa79173348ca4b4c52666c3474ffb3acc29cbf16a49a7c66a3a8b858cd474b919e4592e9b9196b55a6622d4b26c2752e3f8e7432b6458bf55ccc56ad6a28d9acc6d86266cd26d1d698264b54b8e70b5142ad733334c4d956ad959a5873a1b0c4aa963557f1d16b2d6166fc9d673f)))
(br 156
(br 100 (k 7 14 0xd32a49da8661a9a870b385a66bf4f52f0a6b7c972e458d06a1aee76172b0a7a5faeccf998a1d2c8b26c5150e5faee464cd234a45ca5c438a8916b1cee5e5faed6610245d2c6a87a455865288926d4b5cac44d986afa66a5a9f3d1665da662789d4a5172f698b14f4bf85c5c4f4bf858a5b26a1c5d8652d3d11d4dd0cb327da73f0b093a94aed0e3c97e2e5712fe16bd) (br 108 (k 6 15 0x859564a5235858630cb960c618f52d2862e42cc34ce92ae88ec8c194a18ba9333b38d59ea1c524d35567629b175266691cbc1dca1655698e8599430b4ce4ebf15d4fc715458e2ed0b8ba92cd) (k 7 15 0x859868ecfd5d45c9181e646a6c5c585533f13fa7891c5cbd29f3fb0dc4b282f6e250b4e3a6ad26960bd246811c492b2230d44913cc5ca8ae230c6ac2ec2aacfc48d69c8d76b214b8bb4d6b58c5662f234cc9fae2a4c2e7a5244ee9a2e2a4a7ad367a67179788ec5cc72a59ab918eb390b52d23156c38b8276a5b4d234da1655c5c9f22ecd31d72b1)))
(br 108
(br 164 (br 105 (k 6 9 0x173292b31513f4a543a5c7459a2f2f4f44d922949726188aaf5fe952a238922204511c45ea457229f71605518e9fe2f58705) (k 8 15 0x2d633a1cdf4bc95414456d66f96f632d2415724199b9324aa7d4c8ed0c2e4cd8b9275e882cecb949d664eccd458b949cff3355733142a89fe97a2e584a7936b34fc4dac2bd27aa7c5e76454454ca9e9364f69f3ba58b32c25d0a93bac25f9ce86c317a25b6325e5591753b59432ee4a584a8972bd4fe66454a52c2a8af53f61c6c63a2e1bd6b3fc4965abeaab592527fdd50e0c159cfd4329f291bf2d28725a58bb2b2b350c5ad66a1d2c9e1831d494ba22f2d253254a96926c31d67273fd7e2feb4c74a7ae60b0b)) (br 148 (k 7 11 0x10b48cd310b5ca8a27f0b37e4e43d8642e3ab310b46e7ea9082508fa34e9e335163351d929bec71519faa62e6ba2e4c349cffb095d61561546e217293cfd5338af4859566984b91669a457f11669b24bb618aca965fc2cd38e99b17) (br 176 (k 5 10 0x192a6cf53f515251154f6a6514c94b67e1872d4f5254154f27b3b0bd96a7a92ae62f59) (k 8 15 0x5ec752d49553102479731715d1b4959f8ab22d8e2e4ad58d1d8bb0431cc94fca29865c99b179e9453fcc713d619731796905928ac97eb313f82a5e5faf469b1d672666998692c5e3b512168d91d455251933d8b859982a6cf4aac56a7810f2aa97e4aa0a96a7a4152d4f4c21e5052885ec74ff38955535454b56d4f4524fd2f5552d514a1a7691cf572173173fd051179990569a7691c76a3712a64552d4f6e222c952ec5163ab36091b28a92a373f54ea369))))
(br 96 (k 6 12 0x5bcfc8da8e54aad2334cbb246156b93fda6b308e93f5d61d253fcb985a4616a87ae48b69b1c23a5da5e9eae5a634cbb66a4717) (br 148 (br 88 (k 6 10 0x2ac91a1655aa4d321e859a67facc21eb930cff699bebd19a419262adfe91972599a6c709b69a466395608b52e46df2c64da9655b4d8613f632b59b17) (br 100 (k 6 9 0x13b61a4624e165daa42ee7685a4609e7954da634e7eb31232cd0e54e5e5faf45d8b3a7ac32fe46296979865c9e45c975a62fe1717) (br 80 (k 5 9 0x23a4f923170ab26da66faf44ca2e6fb1c19b5d85a46559868d96aa9) (k 8 15 0x853351d21e8e9e44392a828c73cdc44fe3bc91665ea3ab8da4699be42d1b34d8e8be043171d5c5472ed0f698bd618bb51d0f918c38dd448e8409a725584df6397a42cbb8b90419cbb2931d5993e21d2f1e62e1869d29cab27cc75e9c437d666a866867254cd69976813562e13659a2e4cb4cdf5ea4461a3a7f8cd2168db1d1721eb48a23c8ba3aa3a9e8ab30d9b61408c33fc46cc345f024f97681c882e51d409ff0b1be9db0c859367fc8ee228696b0c7f99ac8b0b2317e66c2c5ec6d22a9)))) (k 7 12 0x5645448b59cf4a9cbd4322e4f5259da4e17abb7fccc8ba7e27f1d4553d27a8ea5e3caa6764752da190f59b0c2c250cf5155492f5ec6c12250c74ff5f8a92f4b33cc2c5990213da8ac2b31b49122a8122cf223a8a9e49b5e93ed3)))))))
(br 108
(br 95
(br 142 (br 94 (k 4 5 0x11b48c8da52916048da4741) (k 6 15 0x4a53928494a6751142a88e24886194ea15a4711dd27245419f9693d9272066dd4541599291768d90e9960d2523)) (k 6 12 0x10b45d0546c2bcad51c91586b2648915e8bb2cd4f166a9b6d43a0c9c91923455499c992236a7c8e8ec314108a44a55322260acd))
(br 89
(br 96 (k 5 9 0x85abd292524888736da91dc8940c742463a578e09554aabb595cc141e4878e92299) (br 168 (k 6 12 0x36c5c9868e8c36dc5c8bcbd33064ab6aaad291d2c449752f8ec0c4fd4f45d2f4ce3a57c14207292acc78e986475554b5730f) (br 160 (k 6 15 0x54d3f59d1d02bd02bb324ab4e676a293961a3b1716726d499d88bb4d998e8954155f0b4bc918db2b4ab8e94f61c3c6da8727) (br 176 (k 6 15 0x5243cd64216afa1f5b59d4f4090b43e924e6b30521e81b244169e5c9059dca42068182aca416924165231105a4ab26493b2b6527117a4b5551e6b249d9261) (k 6 13 0x19d7257a3a93c14ac94420b034bc954e959a991515b59a289527545c084ee46f25657241461a3a4d8ef912b6524144a60b9129e5687aada1e7291)))))
(br 83 (k 7 14 0xbd23adb11d2ecaf6185caec8b24e4625cad3351d12e9dd2c5b22c55aedb62acb969c5c9f8c6a3b17b3a924fd415e91d6d88ec5d3fadc6c28647c5e9e45e3a46d7b0f19282a72948419e4c919a711925ca46a2244a55a515c0856e931d4ed4f4f54213648ced4f5145660a5eae4cdb083ba9e56c758303) (br 77 (br 161 (k 5 13 0x1038eaa682a8e9791d91a1f511844157a81b02910c98190b6d98ea121642cbda9977a49b741) (br 179 (k 5 7 0x20661a049cb02d8a84aca8b5121f4111d91a769787d5bd832ee0640e174f) (br 185 (k 5 11 0x13b34cbd2557b48d5d4fcdb28a93ab303302415814a542a0aa34f) (br 191 (k 6 11 0x10b4549fa448aa46b4ac294a8485d058120751097a48da57482d25594a464a44a1b088128491c090b4bd23a090f4bea35b) (k 8 15 0x54c49e369d9873f24e91a16db21f031869190f566065f17a55a76699866da068f186a597636d1d91a7697882d44a16056181a4e36c9348d0385d3cb7a7e8785f1262fb62db509224ed2fc093fa086d98669a07054a49fa44b0a52a121f8121691a7f41a7eeca9a7e49db64fe064755949cee34cc336d0347887b6d3b4bd2742cb0c0e9fa30c785a5e87a3649d5146d0f4be0691e5c8da165455981a4621e8ac8d3b4bd2742ca8ac2acc0e9f8b))))) (k 7 13 0x23a66a76db30cc74bc61926a9a171749cadac260a2b0321e8586d9a6891b6ad4f6b636d0bbb8d336d821b723304a98af568ee48d3fa7a7a1729493b4f22494abb3d2ce8ca8a82334ada492b8d13265d4f2b63a5eb1c48a150743)))))
(br 96
(br 144 (k 6 12 0x2ab0351cd336c35a83296b22bd27a08af5dd274ed4f82d0c20ab966ac25067a20a40ae56fa79fea7058bfeb23e9225799a31d1b20699bfd32334a550475a48f2bf07f956aa5d8bb3e92257972b3) (br 164 (k 7 15 0x20702ff1157fd64912bc6db34a096a50afa1e48b291227faca579432fe525122e819b6409a4949d48d94b8590b36d3f4ecff46ed29399ea383eb6cd316aa0a042d11450502510bf6d9a6692645f967c12e45a8a2a0b3e531d11e42cbb5f94ea5) (k 8 13 0x992c463863a65b69fe644c8ea58a242651d1fe4895e8ee65665396456459a2732589b4332db5a68621e93a3adb5994e810b32fdb6b3a7e8b88ab6cc746d171b71d23a5dea547ac89fbfd5949ef3ad0e22c94236cd22ccbf4f41dc91475669e94e590b2a14c8ff51527bcdc48b88eb6d473466396283a19170a12659b032bcc73fc4394340dfedb5f82447d0c4569625c9b4a12559a4ecb969c0ca295e8e92a3a96240c5d4e4745d9728eb4c45d0e399334fd0b50dfe9db6d6729)))
(br 100
(br 144 (br 141 (k 4 7 0x4fc5a4cfacd0cc33fcbf) (k 7 15 0x2a65ccf56f33c6f9764e8b350c5d9a74f5c8b923d4a2e4a789b2fd677133d5e17157accbf93c2c6794333cbfa98a1ae693a9f0b4cc53e5f510c6ae34f9da7299a4e0cfc5d3e5eb9d957229d432fccf4ec0c42cbb4cd2f2ccbfa993b819862a6b32fe4f15186176b3999b6266b329e161694555f9da5a2ce674f8188aced474fece40d332bd7eff)) (br 160 (k 7 14 0x8d89d23d1b27e9217e1a94a9d27c85a464fa3ee229ea1b0c67c2c686468a912bb40c5c3fd4f0b25096b99115492053614b174750b3fd1b5388da4f9952571a184e9bf491157edb0e6529272870f36d0b14b17b8885aec5db6d3f27a97a7eaf4085fa447f91ea51ff5947692b322e87a1657a3636d1bac847c5d1b42e7652c8db6d592fe3a2ce4ebd) (br 156 (br 88 (k 5 11 0x85a4669c5c4a462287535852922c0c1888adb05393644abcb5819869f8b56da045ca8ab3) (k 7 15 0x4a49eae41863ab28ad2945997e615e83a36d3d0c2bd22852972bdcc845b8abb610e2412fa5997a4393f9e9b645ca497b4b21c59b6c8bacf3db0a0422abe94b71706064562eae97a45d0e0f227af48732349a5818dc56152459af57e912066d8dbb890336d0214f4b36cbf5ea84a394b36cbf8e86dc5d1529f034ceb351)) (br 168 (k 7 13 0x14387a36ff29697a66a3d3c7f973651a636e0640d17586962fcdb8dc74a2a92a5a5e5cca5d6c2e50248a6d612b54e29d1e224ad5856628a6dc6cc33fcb9a971da19452366dbfcaec757e52d4348ca1a97174569f29) (br 172 (k 7 13 0x38c545f9b70b27aa2c5c81a2e85d245eb32a9843b3daf26777456922b6a197f0328b170bf4bc8abe94b492f6e291206b8a2e53d2951d3b216a3a77274ccff097224b33c9b65f99f0328ecca8b1d103adacf1ba4d8417f03b89b6598b35c6bab1) (k 8 15 0x3093a2ae84692e5b15a485a365cd94b4c7423a5caf55db4a921045f8b45565733291b6295455a67a5151753e5e5f887a2ea52e5424f4bf30c9b28a2092f2a8793ebfc85cec97a7ab90828ab925145a2a8bdb4972a194dc4a482768abd664a795359a862791b45cff5f90e474ff2f51797d272222ea789b53e932f292bfb8a44e09032cc85a2a5ab6d17b894f2f2d4d14b4a2b71aeac42966dc0d1b9da3a45e9e5f93d59d3f2cc5991e710a524cb559936512fc29d3f2cdb64fe964fd659e8ff5f984b2a3b99166a7ab69f90e2ccbd5fa4436cbf56d8d5f63a9eda69361))))))
(br 92 (br 144 (k 6 10 0x33cff4fc42d625290b5ea0ab320693a66556164cd4742cffbb903417262725dcecff49d2fb4a7f4f22e33cb52ccbd1e569296b229e4da8ecf34e0b43) (br 164 (k 6 10 0x23a5853342ecb4b1a69dc153d334205473c89fa8a9b53c5ed852229e59c1487ad702a895b53c56f2eb9d0ca1cfd4329) (k 8 15 0x4897a9b5cd3d29666a0a9ece4a710587a8e415654a672b121e2cd76a3903333179ce04c09474ec9dd3eba122a1a2a7a2ce96ac4595425acf499a4ea7c1448e2e63b36737120a9e99a4f48ea0a812064a97a4123a5194827c932f54ea7a8729508a7c3c91a173958881ce55dc0da48190b34d0327cbd45c8193e5ea2f394d9032f517b988bca503b385c652a7c0d171bebd5390552d3d2c482a767fa3b2959d842f5225882f5237151cf22c51db4831c4cacce3711b447505b0af441574475052f55e2a8ce96a0445d4326d7a4ca4429eb0c153d8196750e2f8122e85ac6735922e87a8e8e8a1a9ea1166a7a876923a8dad65351))) (br 88 (br 156 (k 6 12 0x45d4f15d57d1482a173b0b2dc62e63b3421661a069b29cb3408df334af478cd559273358e17e59c2edf21) (k 7 15 0x189177456825a977456aa4551b33e8eb895524d643fd1ba0acaaa943556b2b8da45a68282b1219a9fac8a15e6e23aa8e5e522991154fe8eb49e429cbf50e066990382a164a8df1ff0542d6634d0b8b86da366998eff171a1b345c686af4f8df46c1a71542d05b8bfc4550545dbec3171416864794eaeb355a2f4db31d2f0c78aaee9fbfd05a386fbfd1733469d3ca7a9c37cc77face1f29)) (k 5 9 0xa797f0529f6523741141a1aca5fa247fa373f0bfa73412f6162f6e281da41a74f2fe8315))))))))))
(br 141
(br 99
(br 81 (k 7 13 0x19a2945cb05154c5fe334b92864e15c3320c7b4d860a62ff26f0e26260bfd27b5a644559a3e8c94da2c90889ae9362b4b932576224a54c59a549494f5294c5719389b49ca99fc2484a6219298a94b92f4cd7f8bd3653725) (k 8 15 0x2c7314fc70b04a38a93653e64a6caaac6a395aab0b5575259895d8a89552aec70982294b9ac6e12e4cd1425ca6d3e49d6326d9219a295925ca645cad656132e11164c8fea1274b524ab124a66ae445a4a84b245aa12d55d95d1626aaec7555a4c7f9921190e4ac5aaba84a4b8707b3269a9293d4954a9f94d3624aff0ea5894cb18478724d5613c4da4e431b4939ec0dec64da4f4d26b5b14a3d94d77430989729b4c8ad8d555a253f1ed3130612192a3a869b928771fc6726d1618266aad2609ead8d5848ab458ab5a64a8910e939ec6a9c33124aaec557683))
(br 94
(br 97 (k 5 11 0xa927e2452b556628a839916709ed2a92b6492942cd1556ca424c89198a4a5cb3cad) (br 85 (k 5 9 0x1cd43538cd5453199a4a4fe12d9109495b2e114ed5) (br 81 (k 5 9 0x1d426d273d92152a2ac917250a2ad524a84a4e4ce628ab64929334a95acf) (br 153 (k 0 0 0x0) (k 6 15 0x66a0c8716a364a9334455b2489c25885a7f9524e9928b41925574b514c7fa184596b6b5744fe8f09494e69b)))))
(br 84
(br 100 (k 5 7 0x10629aec9b30c518a722d86a11095190e45586ad) (k 8 15 0xa52e5934248b07fccc99425762a6bb22d9e20e164d8248ea569b422c734a4752452a2549b125727b26250c54cf2c586e108b44899539494f4ea33ca726f3d14685a24a12e68e2e4a12253e30f3628d5a56499113815b531426aa95b3426ce6419467f87d17641a54ad4ad3227ea3538cd2e5313fc56d15709fe98aec3987355cac22b497fa2298a8d3f9982e495a4a44489d4a4d1c82a6b552ab3f07bb38ea5b8389ed15458b5a673139cad86d9))
(br 79 (br 149 (k 5 8 0x1cc6ca2c3fc37c387357ccf3304f49d769320c5393f3fe6622ca739906ab) (br 159 (k 6 13 0x45c9d4310922f46b9955306a9d1cc9938d1c9f8ea306c993274cd47b32a6b99094968641aac2aa64c9d4613264a66a3d98dc5199a709cc0e74320d56871161cc8322d9a2656a9b) (k 7 15 0xcd67ae4a12c4c91069ba4eaea2c4d8e19384dd4ca3989ff25073afa8e564ffa1926a70bb679aa60946b50e1444e61cf165bc672ed0e22ad9354e17fccc5d8b912a891444a5477f8a1254e643b0e1febb1bb0444942a514a70a6b316685c94a9ed342e53d5d956c128451a6b316a9631435d91649946731768726d9e58d093845d90651bfc8726d9321))) (br 144 (br 59 (k 5 10 0x284a55d9562c6950dd46295fecd30c5db84558a75d9c2d5) (br 54 (k 5 13 0x4a9292253f4c4a550a12cd2e4b11765cb84424e62e6f64248e70b54509861d692c9) (k 6 15 0x5089aa852560a7e67a62cd2c4306c69299e9f889494c17fa1261b24559365896ae1028d34a6e5589142691d450a957d4d5294459a28c6099e732129f99f9119f7b6a8b5305c295))) (k 7 13 0x4cc542259a4556ae12c4948992d5c2c1066bfc4b55844aace6264a7285362648a922a127586d9136508cd4998656b24335825c94258986146a713693a8e66c942aca37fa8a66ccc50ce641b0db24a4a74cdaa16ac32b456aadc213253aec2e62230652cd2ace1132a194e0e6ab99b6449cf658a2a52d271425396273455b24e99a52b0e561ab7155470d1c6ca223664e304d998cae7e95))))))
(br 133
(br 111
(br 94 (k 7 11 0xcd21c7099a4398c4fcc7709226690f2311e4ea0c56a9a272b947509246624a5394c51d42491918b906b5c8c23a84b2ba44f64c52115c8f1d49d52a8c4892a568b74494a54d3f0ba9a98ca68d631a8e4e14b434d50eab) (br 69 (k 6 9 0x89126a126292942d906d2248f2adc2ad0929b52315649a25c2b11123d863a4ae142646c91524aa2e908872b58e24f314fd7721d56cd) (br 84 (k 6 12 0x9c94244a6c914749693ab9156318f625a908f284d9c52862339247541829ec72b91b845190629556cd15ac9) (k 7 15 0x66a4c1ba8c9a9628b8cd22642484ad848a348c8945db24852b48dc2951762629b1ecab318174c9448a69b0e16bd834ad36a514abba18a1274385762ef5e3aa3aa52d4b133452a4ac914a5a9ed2617252c9c528dc5c92c3694a3da6d4615b256c643a4c7b28e46c7))))
(br 99
(br 146
(br 147 (k 5 7 0xa4a4393262632b6af93db5a96b32429adcc9092d988ad3258353) (br 127 (k 5 8 0x15b54d47147436aca3e7ca1a8e9ca6a90e4c5994787) (k 6 15 0x49977936cca5c8c5dd4c49d0c60972a19ecbd12170a3a8299227a9cb8ae1424b9364d5a12c9328e12e4d9324461725199423cc94b28d435e8a323a96aeb4b3d87b28d432cf0e9b)))
(br 139
(k 6 12 0x4ac8ea12b354d43089a4942568930dc872ed73630b32ed2bb5b06bdaa6b19479f04b0dc87499578b2e6358c65993d2cca61f8bd5191e2e4f69b)
(br 132
(k 7 14 0x56a7a4d2869ea54a1b1693cdc2b6c260d05254adaa8954de7a4a66228c935ccfc56aaa9e9737b2625cdc435546112e1304b9498b7a4f1d2b4bb599b362d633fd2da1d24b1963246ff26d463fd67670a350d3e4c4d5384b95d99321)
(br 90
(k 6 13 0x2625308f0cd3629c8c631726b12350c95709aa7b026c9f3d91eb9284957099a93246139621a912384f68b05ca3b270dcff21d26c10294e3315247fa4ea1255c23fd82b3)
(br 174
(k 6 12 0x3049f4aa6f314f460a63490c14399a52ab424cab43b16939370ed3652a8426c4b49ccd29542253231749f4a94c1b290e452a26b46a4a6e611055a44da48c1364cd4a8c11ee6e7d)
(br 62 (k 7 15 0x285212c4ad334c1324518e1364c9304cd2987559ccd1b9213044da4e28dfe75273a92c660a84a5a7f67336d61d4a159d214af7e28c7096264982752e4b1982a1337625e59359c7fa3a75284cdd18a1484cd1b26099a9556c3067a4d4dcb9caa6449ac6518669c55b166952e53387) (br 195 (k 5 9 0x893fe7a4f52a2cc3da4ca398ab65683da4c9fa8d7299) (br 76 (br 202 (k 6 11 0x44488a54284e23052a9bcf426e969fa4e1aa5ea6c872972224d23296b69bcc4ad0f63188f49946b9) (br 209 (k 5 7 0x4447fa4f4910e7f99b3d1fe43a84ad07e47946b9) (br 216 (k 6 12 0x1211fe8e94b4919b3d09f4a8b250912c2a7b312b4a8a7e96982b923a146499669556d37988b1334c14de7aa495a19a93415736b) (br 223 (k 4 6 0x21cc992b48ed76310f7b0b3a4a5727) (k 7 15 0x3646a8bb27d2a1764fa5549c28d924ccb311c266d5498cf4608a350c6e33516890ff21cc1298a323d16a12b4b92425c47f25a3ba8e9571cb1a4e9f8776d56c9fcde624c48922260a55379e89b21d592c651c74bda96ffa495a24c4da8d736b2221fe9549e92668953367a28a7fa4f492933d5085ed2537988c92955a1476b0dd73cd))))) (k 5 8 0xd932424d424a9664fb844a9124f95acd146599929b)))))))))
(br 93
(br 139 (k 5 10 0x54c9326d4f13630443095c3b3e862988350cf619a6499eb912ad554ed622d8b54f27631477b) (br 149 (k 5 7 0xff2be8753c274d5b58ce27c95a1d8c354b3b5b7727) (k 7 15 0x28caea9ed932435491a594fd1b26a1937bd97b9493a7f8a7b86159477b938c9287293549d146ffa9acc6c9725396a2e5922e4ff22d9a6acd4a187f97294b05c24a4b9648b929c5597294a547722d9a17b5753249d7b84a9e53a55ab21)))
(br 147
(br 69 (k 6 10 0x8e90ec115a4e8ff4258254b245259e4188eacd6320c935ad823fd6ae10b75593f5cc9354d359b9319487614689305fecd) (br 63 (k 4 7 0x384d94ac334e1526125aaa41eca551956bd) (k 7 15 0x9d305aa648bda1c92932913850904c5ba4ab98ac4aa6e92eadb2b30c19289db596e66a0c6c9525e8b36aa96669069b58c2948f2b56654935132a911eb36c84cb657a5a892cdd5324b454a45ea74ab67890972559fe9f27e559fe5caa535172bd669214748e99252accbd6aa8c318f6418d935495519265b)))
(br 81 (br 159 (k 7 12 0x1294747d4249d2ac4a97a84a2eb91394765262c2326e6e1b44ca257255b3451d1d66b046099a5253d2c73194aa64e66e2f53a55b3c29ca3c846cc5d2a13253ae4a15e842a6ca559b544dc9d355423349d2955a21253af52145d7226c5ec9) (br 183 (k 4 6 0x29e7f9ab494842a53227cd93e96b63) (br 189 (k 4 6 0x1693fc4f6125c823669ff63) (k 8 15 0x64d3c48d9a67993632ce45d2154d674db46cb8d527a98b3cc93fc648d557d9e37b1edc32692909367f8c92d450aa6bd1426aa7222db264cd464c86c6670c936425b36c61931722d367f2c626d173f8d924b212cccfab24a2a56725464a2e9229e5aa4abda98a2e94cd575399a896a6b638b94945c9b59e7c67e92a9a423f9217fa2e4c46a9926793c9aaa68be7c669fec79312a50a4a2c652b34c14c4cf12ad59096653c9f272a768cb917a45d6e6a60c364c95c8b9286c2aad8e2f87)))) (br 69 (br 177 (k 4 7 0x91a3c304ab3fd9a6cadd6b) (k 6 15 0x324c118794a8a4e93643acc6324c94aa7231b25a9826499a364e1324c13368a318c1cdd06498baa9f23b0945a985b936b318c9348d5314c59a467b9486cc249121c9b64cb74e9573f)) (k 5 7 0x1ec8724619867418c9b34d9298f69b0b52752a93)))))))
(br 145
(br 97
(br 81 (k 4 6 0x5caa6bd32464a5335163ad93717) (k 7 15 0x5ba5f2b45c0f6d92dcb532572948954e84eadc7b45cfc95a2e2e49d4a67f630954953f459cc548ad5edbc4d5174fd161c27b3fccc5b54d4f62e4d51754eb62c71714292ada4a9733f54e962e553b58d9274256969fc444a5735558fcf85cd73394a6c71712a56c5656df))
(br 93 (br 139 (k 6 12 0x14b4cd724e9ab9f2c615b1c7f136bba9ec98b09b2b9554adb18b933666a31b2279aa384d5639ec15b77bd8ff431635c9514b48b12c2cea296916730a12657256d8dc213254ae4a12b612df) (br 154 (k 4 10 0x15b4bd9328c92dec36d8c92a0d3327298c7515) (br 149 (k 5 12 0x357264f1fcc769c63ec6a7cbc97b4e672728edad430aace5454a5fe386237b14f88a2adf) (br 169 (k 5 8 0x1bf25acac254b841176d13d1563c449799251892b8561116a8cc58eff) (br 184 (k 4 8 0x84d7515324b516397b3ec9b76a5ad6e1) (k 6 15 0x66cff5cdb31bac72f67d9328cbca9fbb52d6b1296ac84a9b6b5d6de5bf2645898d3529252ffb1929a5d7492a8a2856184a2a889c37b)))))) (br 77 (k 6 12 0xe12d4c91124993a4c51d425b224c8ea6b254f592c70a12e55364d7b5bd7a091254a184a2abd2ce7e9a8c91fc83173638b8494f67f97ad91d5152128aa758ea3) (k 8 15 0xff4aca790e1429ea62928e6e12958f4b1922629e9ed2b2d6bd91e8b63d8c1ff7b52cf76f14b5ec733da564ad6b474b745cfc6c9aaa599e212d9324e13fd173305692b631cd15445c28e8bd1cc56a4ae1356121ed2b52b7c475b288863d8e1259e624269e22eb91b24994f09bd8c74cdfe45cc705394ec614e9e2956622f4fa189f54cc7c592c63aa6ffa5863a2e57517a592eb61fe4c4a184aa6bd14f1cd7b3f23a7fcd4b59533fe969f29f1735850a4a56c25311f445c8f2598e53d771bb34ae98e549669abfd16a3))))
(br 149
(br 97
(k 7 15 0x384c9274296954f47d296a16c96a4e8a12b49d6484796f1566a2c45ad66682e4b570a548b5ba873f0559ed435496a4e99a6497a384cd45c9c8a96629d52488b5e7cb5a864f1fc54a5a4ec9db24cd3f669cc4a6626494a4e9b2365314fca51acb12746cace222227b2cca58b95b1b29520c6ca4349274c92b62adf)
(br 89
(br 100 (k 5 7 0x1293fc5684d50b1c268a1a5e45a26921c4c713542bb) (k 7 15 0x2c4a129250aaa990dc4c914611431711e50a2cb5099284ad4a5124a57658b7c2249d37d424a5621b429512588a53eaec7926250926b570b54154737f833a969fa5263a249e95ab1038c9dfeb595650d8e93252bb7085db844cc9c5dbfdaac11bebd0c713e3712a2312c8bb66735ddc214b4fe63114d84a95b114164e284ad293454a63ad9))
(br 77 (k 6 10 0xc73fa6441a8620d434a952df29d17082a2f63b583622edf49d4ba986acbcdf3192f49849cc649ed6a9d357718e5492aa9a9686bb) (br 73 (k 6 9 0x45b34d52748b99a70b1c5c93a6384a83ed50b570b1cc93d8c3a4e38a7c95169aea8eb9b1e8618e3fb34d53265ebb) (br 69 (k 7 14 0x2c61ff63a9cbc64b7c4e982989934bcdfa9977b9dac6c9be6498e7b0f631aa610631aa6d93386c9927ba293b332d629e6a7f96e2d6be96f631cc63c9cff4188e8c120dff63d18d92c6cd31863c9c52d6398aee939cc6698ee631c66a932752ea63340677fd7d7b336d65bb6666ab) (br 65 (k 6 12 0x8b9cc3e8e7271c24c91d6ca7294a428891154a2edf1328bb1c438e6a78672747fb657b49c3eb34df4a8b94a4ab156968ced937c9d325522ac448f68aa6456b7d172758ebb) (br 61 (br 99 (k 3 4 0xbb1c26c95673) (k 6 15 0x36414e731d5521993e14e8b9cc254854fa8a4c9573328a93d0db2bb0b58464accc4cc234fe4c4ab276310c5a92a6309e4a8c74345c775db5418d562544513c631b5172ece6df152c9)) (k 7 14 0x3388e278de53dac7f37c63aa65390c19ed66f96e31c6fc9e861b26699cc729dfe2e446ab22e4f92c2a699aed3e5e98e6b24e12dbe7f85492adf29e4a9532f0894f9524ad0d766305498e871fc3387e9fb586accc93d0cc70d893dad9350d2f37c7fa98df3186c96f3316e97a9c26294af63a889113652adf23abbc5d5673))))))))
(br 93
(br 139 (k 7 12 0x149514138f61dd9e60aeeb9172ad15a6c98266aa61dc631b4a927d726a8bbb24df3553a4251d337163725e4bf263f8632ce861f8ab1fcf61ef3e384a96fa1c49a5e299461eccf28c8a87b50f16b1f3c9e5acb91eca3cf8cd354fe2e52d275be73) (br 144 (k 6 13 0x5cc152f4445c844bfc93444989f4b929582e1097accb5b2651a7ca97f8c11fe6e5cb2449d824a8ff4be123fcab1cc7f9563f4bd16cd03ebfe6216254d82ff4bd354452a4c49559b54df) (br 154 (k 6 11 0x324cd29288b047f946ddad74d24acf4544e9feb319a8b25a5c93a60992a91597fa4e668cd4762295) (br 164 (k 6 15 0xff37c8ab64c928a6a9b2888d52765e0fa3aa64ad24c929423eb249d0fad57facc2cdfe354cd829b47707fa22c17096a6c8ff2759266a2c6c9aa66a541936b28d6688a0a9f) (k 4 7 0x1aae1304d913b114bc2999251a5eff)))))
(br 153 (br 85 (k 7 14 0x6f916e1274d5039a24ad24dc2c123a44531474e684b64213276c888b6493458856aa1cff1092859a5897226a913fd111fe88e447fd551d1d48ba3a470ea98a3a5d24a5cce5b24852f4d49adc5394451d2b5c2c3) (br 81 (k 6 10 0xc12d63da4435af6731925ea94ff0aaa72d9324f635847b64c9274ff4586c9927b1ac8bb582a5b264ede96c3) (k 7 15 0x13a6fa2e5ed6c731fe8baa69097b4b0735e9ac1926cadd2fa28b54785eb64c97f8cf4ea2c358f632430d4f56d7ba2aa69b93ad90c17f96ae14584fac41163da54bd70a6284a3ad914b6c96ac304ab649d4596a364f6424b55eb3c358c1214b53db54e64bc35d6c7b0a9b852182a5e8894b7b52dbeb3))) (k 6 12 0x1c2a9274d919a142a933cbd07b48a8e956c992a313f1527b6c9927f0ad28552425214a94d5e8ac8ea9a8ba9ca3ad92d455af5662f4b13254adf))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, true), (141, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, true), (141, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x800000040080020000000000000000000000000, 0x10090493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x40080020000000000000000000000000, 0x90090493c764800000000000000000000000000) ∧
    ClosedState 116 238 (0x100040080000000000000000000000000000, 0x493c764824000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 149
(br 141 (k 7 14 0x44458e229fd249fa8f210c1a0979504b0cce2227f331834790c742669fc85498eae49f8afa8e8eccca0a3b2545f3e455334776629aada7f41455252b717475364fd5f5a511bb95b45533b1b8499a4a304e1a0935a4d14a49638893d17ebb64e8327) (br 139 (br 111 (k 4 5 0x3854547454d76ada6cbdab73b) (k 7 15 0x2eec1a4c5f8cd2fd7f57ca79369f49aed732b631f0631766366c719c9b4f9934797e2ff1e2531d4580de936387f4f67c9f59ae6a9d2c385452831d15627917772a61b8b645a1d7e4788722c1f19c4b4fccc12621d92e14a4559c311cf98e20cc9b357513e63b674ba78bad3ebed3)) (br 133 (br 105 (k 5 10 0x10f3d27e4fac49fb34b91337091f7713f4547457e82bfcec384bd27d9aba91f4f) (br 99 (k 5 7 0x4e44fe4ebd8e14ecdf4123a54cb393a76b517baf97f25) (k 7 15 0x1331febba9e53db79993c4784aacc930de5fdcc21d3f335de7cb9839b851d9999c53d76af91f572761cc87999fc1824ea5b6170852569b9aa6d7a66a6b26c1326c9a0859ad54f4ce22494b56652d9cc9c29cb5918e61cd2647470a22a4ddd4f99a4f3f))) (br 127 (k 7 15 0x14fa5a7e6fca46fa8f4117358ea29684a94ab522d530cf4fa59695355b2cdbe2d56b5049ea2cdf9fc445058a9ec9cb1947c9894a8f1d54e963f8b36f9294f44756aa0ad67f37e7e4f64f211299fa4f252ba45aa6306bb29aaddccb3bd921b193d93c1523) (k 7 15 0x1764154d54cfe55c44c28a4ddd853046d4aa5b60b4d88ccc38667252e6828c92c2e14445570ad0c86671d096a9ac54ce22928a6a6aaac460a18b119cd6c17ebbccd4f37e9215505a6aaa29a6da774964a4a5955307daa98b054ee421bf614852570c545362b3d2fe6f8a966a72a28df494571b4b19be8370853ec653e7e535becd1bee18893f2c2aa973213854156c6fd1e3b23)))))
(br 144 (k 6 13 0x2a2a0d64a5a868db846dd3c46d9e33d699ecec4ed8267d1c67a8e9cc146da771542433e8f330167932eda199acb556353982a2b270e12f455d3d50592b4cecdb8aa12ff) (br 132 (k 7 14 0x94afa8ec8d1b49c5d8810ff46d778d609c242eaa33ce18e9294f50b49d93351354f4cf305294cd3e8b0ad95739556a63fd275551d6096a5c893d6cc124e91cd5929facc9fa969a90b166bb5ec8dd9d534ff362a70b2a652a1694bfc99c8c91d9d3f9c8752757933d834fd294ce3abd23623a58a72bd13e9caaaa9b844d4bf8eaa6c1858e12ab0b46ea24e67a24659aed3947652c7) (br 112 (br 139 (k 6 12 0x1a14d6a2b95e460ca4a59518da7e6f8df948a316691a865faecd322adfd4b245caf22bf516496f5153fa0ab3552ca2cb4b5050b94c7467869a2b4b48d0b29a7e34d3f34a8b39) (k 6 15 0x17a9f8b3ca4bb5e5554fd3963a3b234d50513e27cb14557a4551d63a7f1b04ac8d3b8abfc64a529c83faec7527d295551d4e58e56459ce4c751ea70b)) (k 7 12 0xff28f591e442ccf3163b6913b57db64762e49d1d51d7a9ab24b4992b127631c60e34c91b71d8585da8ecd3249abfccda66a9ae646634c90bbadd646458130659ae669b0696a1a171d8bca44559a628aca9ea2c5d273fd1d22f0b5c92349c5e9b70b0d3aca8a8ec5c5ec559339)))))
  · exact (br 158
(br 149
(br 112
(br 141 (k 7 14 0xc328e5d94da48c14554d99a7c7f15761d47d998651d1759f3e53515ca92951e8ab1a4ebf2eea2ac693a82618b1da577456f245d4130d4230ece504c3a1dfc5a5673e91ea195b5dd4d50e8292bfc61a86a4a673f) (br 127 (k 6 10 0x15d1632cd165da9c55547a6966ada7edf2829294e30ea55355b48dbe534b393891b7cb329e7f0b096b1e4b05) (k 8 15 0x106a494d9998e9f14d549114a87350d1163b7c63afc535156fad653a837f2fe5fa677733e3054d5a6c627333494aea22c7bb853e84df326775f2c256d77a9a8b4725234d4e5b4b9516666fcfca9a8a2ce9231c5b22d06456662528b2ee22d0e4daeca9aaa41a86c75f841b1d1e5155b17694ab6b30b3a291294da4326a663a8a9dc55be13355ea61a664ce6c22ecd35ee5261ddc27244d4d61bbab795afc5cb1a8618333504df0bf23d824d6d22fd7fadc5d25b0899a87176a95b5ac8bd953b51d3fa283052d8bd85414960a3564213354d84d55144d6c379163b0da4c98ac9cbfa2e52d7e19f43c5c8ba2ac34ed636f864c546d1aa36c467f23)))
(br 96 (k 7 15 0x5fcc08d1ca4ab29361a5a2b0f48ca5ac2588eab2887ca523485114555321e5faaf1bb1b3429254c6d614859aa524266ae40d32ee82a52e6168b82eec341335292e61f3b23642ca194a61c5d0533e5fa8f1ba08a1a958e5c8b990c9c204b12f2b2aba82ae487a7ec394aa345) (br 136 (br 127 (k 7 13 0x52d25291669fb0237cc3528d246d3f22542a913f54a52b105ac6cbba690f2eeee2a4dbad89f22d5d11652ad4df9f8bb4fd66c90a9966df5acc362ae443d1b2eeb62747322cc7598b55ad5d31ca92e67ed506d5393f6294a15ba0b14bba4af29c8c508b3da86524a4f24fca540875314a556d622d46d37d72cd) (k 7 15 0x4fcdf19255891a52c55cc3c43e9aad96a8ac6c43d3f57ec621f63a4af254e72247639487d1634994ea13c9234fd024e4a9a7262aa5295892356c91d8d7223763525794e4b1ca429d42791523ca7258e5285976810c554a7294ac4b1ae6ee152bca725cd8f02cd)) (br 100 (br 127 (k 6 15 0x58dbe5acfcbb2cc27e52aa453b193f29d86a18a9599770f2724fcb385c9c879be9fc9429cb55d9be2c44596654ca5514e61f230df61e4659a7f2114d54e42a88a516a89a085aa26531b) (k 7 15 0x4a4b946d2348515141544d530e1e5c8c394a4a1732954646908a9d062e8acec5c525624c38ba1e8591754d6517187cee92166b921e8db0e5254d3ba8d145753345ec26aa8a5161e8a9478d82c3174ea94b31ab4d42c4ba9b1ba08c4c5d4d9ca4327)) (k 8 14 0x123246599be4151b54942ff5142a4b387a2e8db0c1f61645d1ba091742d0242ca1a2f232c28bb149a93587a368ba256216b4d4d48d2168122e42e469fa9ab150b34112b166b542c51b45e5248d0f5342c64f050c342d028da2e828a141563296291716a8bca5aa20a186812851794b14cd18a6ade692a8ae449ccd247412d54a46a523fd2709cb1caba6a52cd588a54a5723fd274edaa27eff354abd8e3613958b349db562b21)))))
(br 112 (br 139 (br 156 (k 4 7 0x2da6868aa7d2d0b48c34d5fa2a5343) (br 100 (k 5 12 0x14e8d28c234c2a88f2608c1328ea8928a8d88244a943290246ae4a12365c902ad) (br 184 (k 4 6 0x53b127919eb912d414a15c8d2bb) (k 6 15 0x1290ada24c12b56711260acca1a48a134863a26f256c969a7493429ad45215c8a150652ac98b2cd79252acd0f52bb)))) (k 6 11 0xa4a87274851522b3f4cca1acea38cf252a3cfd154f947454bb638cf4fe431b11599a86938a4973471435154a59a2abb4e58e304bb5c4c92cd3933d1590c2c6392a176c73263631e1723)) (br 100 (k 7 15 0x1091413fe3699a4e21ec391a762b6ff49e165062a204a10c44584b6c858c12055184cd49489aae61642dfe4d6125062ab31865c5722e542b0a4e2e2aca6b612e29aa841b67d2b4a1529869ab06922e54f526a211bb890261cec61aa74f236b7c9e825b4b916260b234594c5c54d612e5278ba661355b6d2b949d618593f5850b54e1222b3b54d274fdfe4ec9fbfe3721) (br 96 (k 7 15 0x5652711743e929a962cd21eb8a8ec328e87a9e43e0a34ada18e8da282dc3d791b70b66882d3d595150e42e7641426a6dd3e968dc3d4761ca49aa524a45c9424a902459b7352ccc714f9acfc9a99eacd261e24e59cd5495dc242c54a9aa82216b9b89274568f21) (k 6 14 0x40a2e638895867f29081829422728194b144fd9a3fcb930c3fd0bb4b7a1a8db289350b48d20512cd94ac551504336e2a0a6a5cc84103352c5764d61e9cab2605915849fac65309)))))
(br 161
(br 146
(br 100
(br 109 (k 5 12 0xdf91a56474ff8d94f26e2f2923a9d9ff5b236c551cc99fe3fd468dc2c8dccc4858a99a1327) (br 89 (k 6 11 0x10f266859e45154a709fe508bb225723fd5aa315b49cbb8b9fe84a1c7fa161f42f2b612b10bb4ce1693a5721) (br 94 (k 6 12 0x9494e62a167913b504e18da4e7f933848bb29c6fabe9fd6e2e87236529fe504c1328513054227572a30a31fcc250a82708cf2252249dbebf1828d9c29f8e15462e9390b4cd3f49e1321) (k 8 15 0x5cb3d4f384c146d334ad094fd27292a0949a8869a7f499494985951aea6a1bebb272c533cada8ab89832914658c2d022b2a7d46424754f5149a982b8ca57942c760f25f9632918243cef0b228cf2c46794ee11630b2b258a972929e53ea3212c9292525d98a67a0487a4e5d97f5b42cc71704dc6cbf48e52998609c32951d1d4cc589465fc2c4dc3e6a276b1474872fe562fc8e949a2a9f510cf5a523a2ae260ca5278b8df4cc5a4c133d7326e771b425272a293c5e429f))))
(br 112
(br 103 (k 6 11 0xa38d90e5d9be91cd50b2525da1642d464a4a3c78b14a4b96fc5c8da6693a2f21082d452d5d946b3) (k 8 15 0x6fc5cafacc45d0f3fd7243eb29ca12828515bea7c5ca7cad1b1be60c3d775122e5da9c82a3656539415625391b4aca790d1c2fcdf46d769ca8e29ec14fe569d9394fd1b51e4651dfe2b650583170875e49f37cb34994f3f4ed2b8e8793fe13290b94a66aa4ab6bb9299f90f9593f9096693ccc8b98e59c8dc5d2b2faa9a362b52b4a8c75592b4e68b855295317651a1f1717ea7c8487cac1d4bfa3a3a87a56c7609492ae6fa531754cacb1eb62b22eecec717ea7d4c94cae4629ebb28c7fa56c74cd670b))
(br 96
(br 144 (k 5 12 0x21699aaa2e68f5930caca1667ced4f4ad1728e6696a61a2f270bb85a4f09) (br 132 (k 6 10 0x2cd0f236b798e5196f5d94953e1f0b4fc13e5ec6e6a6d90f36e0a1473536e1693ccc2b491b885fcd54f48cb35da3b29) (br 164 (k 6 11 0x1275dd3b3fd174750b236a28a5e2c51a7f7730e3a9d9774ee569991b4fd6f28dfe5dd3b3fd6f4ce1729) (br 148 (br 127 (k 4 7 0x73c0b1d3515f336372b4fc82a8f6f) (k 6 15 0x11b2ec8d976cd19a6da378d30d474cc669868dcad3b167564cd28cbf8b8a36d8cd52e7e9d8a8d2d5f5065699c7461a3a6da57052b28d9869dc8c66a3a4d4db2fe365198e36caccd66631edf0b)) (k 5 8 0x21e828d2ff30c67c9c7fa4e66913690adc75558bace9aaa759)))))
(br 132 (k 7 15 0x17681135414db8594e94976a1089ad94a9f9b6b14843fe0a3292746ca990534c2c9c9a73323b295088e9059cc2ca21430b4a4f25a45a61699a52a113585a665a6538140ae20df2752a2b5465fc2cb8ca496aed229089fc3c49d1291a7e4152d56ce43ca5a8292b7158af4638b8a066a4fcc758a0a908b896282a6aa9a430b23b332e28eca57ab9) (br 144 (k 5 10 0x85a8e999875930b4f066da5858599f3b14f85caca8c5ca394266a2f27) (br 92 (k 7 15 0x2dba1085ac57a62b52e0ce5990a2ac6724a5c148de42371794e045095f5f68a9aa0a314cd9cdc48590b46cc568652c0885ca5436912258d647fa3aa5ab219b173fd0b476535113f94922315424a6a349) (k 4 6 0x166ff4151720ac311734d1b919394ae7ecd)))))))
(br 98
(k 8 15 0x858a53fe0a8ed048ed44b91332ecc737e16828a0a665c96ac10b93356a99a2636149a59b71d137451826fb34c38b917334c34ecff91ca44b69643e0a5896d5e5692db292c751505496694f21f63618b9604c92a4cd1559fa9edb2a264a92afa674b8e96b2825a9871b0b1549664aaa30f296668c12cd6ac77f899b6c952c4a0a66cd14199c154793c4448ece4a59a6d8a7c5d0fa596542d2982ce4a38b0a8eb9354c92a63a6cc9f8b96f9774f18f6327e6fb34c3ac73b8593f30d638d90528e8f1fc586669f5fcdf4fe4f21)
(br 92
(br 148 (k 8 15 0xdf4cc85a474f45c6fa668ba9fc71235893345cdf449174cfa76722f7315fa7986416666f899d9e2f6d11db2b2a6a9679aa0a4d505569232d4d551521416dbc115fa790b52e66619be53d0b24d4b2c62e4cd1730cdf2ea6a99260ad6dbb51be8b9fe8d917b993fa5a4682ea491905b0869c5cb530d2a22e93558df3fa8b9110b2d55fa7a36516666190b6f8bf2c54b8be144cd4f37e1630e3634d1b29ec18b8835d647791be28b4b3362f49) (br 133 (k 6 9 0x4b50517e48d9a4b56382ce549304b3b244b96353e6625e7e639714754d48d3f6fc8433666639555256b11) (br 163 (k 4 9 0x111524bbc6c1053e96abf37e4e91aecb1) (br 88 (k 5 7 0x117484c337d75222a89119ca429fccc8299291a2365) (br 178 (k 3 6 0x45e22a893fa4a7333) (br 153 (k 6 15 0x16d4ec454913a8dc85390bcd352d4d49d8891b90a724d54437e4e8795c90a72611c249e2246e429ca24a2a1e939fc6fa4e87a425de36bb) (k 2 3 0x11146d0f)))))))
(br 86
(br 148 (br 164 (k 3 5 0x619fec12cc85a233f) (br 188 (k 4 8 0x2fcb12554b22ecd1beff30d1d) (br 194 (k 4 6 0x8ea8ac92d4c11a64aa36e1) (k 7 15 0x60aee9fa47652d460dd5454142cd3f48eca4a90b46d17ba9179aa0b6128a5aaea8288bdd4bacd505b0f344fd4152d235a6ca5a66a82a8bc11624896a3fcc348d1760a225159259535515c3b522230d17608c35e91d4d5456494570e7491a2e8ea22649c391)))) (k 6 13 0xbb4cd495a5512d2a8ac4a3a16dc8c1417323c952b49625a94966c4485a665a97b3911b99a8e25e16c9))
(br 164 (br 74 (k 5 8 0x1512a4894a4a88ff94b0490b5499aa21fec194af443cdf4fe6694a16e1) (br 62 (k 4 6 0x1273fc93a8b3328a8da0a7fca46da42baa0b0b) (k 8 15 0x42d474a53330c909c28898232587305664a482c2d3350db4a39218594549e675513b3fe1694927999471b690a0b0b4cca096b29508749984ba1f0b4cd1e0896620b0b2ec94921416162fd762ed361d508a2ccd0baa8a4a394137c61c5e5258d7751527998b19aa9dc857541616350e14ecff8591737e52998df30cb510585a66948749492799976858d452d69538de619be5adb5424128e30d275166636d21416164fcb3536525928e5dcc349d45998a2c5c6fbfe5236c70a77215d5058599451527998ff38652416165d87fc2cbb5447fa772924f333351271))) (br 80 (br 182 (k 5 8 0x253112531d51493c850524287a4f392d29f9058593999a8f55) (br 188 (k 5 9 0x61d3d77237632471d25285a8eff515270e1a3aca4fe664161755) (br 194 (k 5 9 0x46d92ccc856938551105486165da673923aca9926a9c329) (k 7 15 0x20b0b595474cc6aa6a82ca43057e515623059a4e4c9305b6a5aea90a0a4d242485929c88e902a0d948bdd4d54d50594994829214e666b2911a38c1384d5416527d082b04d5444b138652cc8e154a542ed92b29529c92141616325513853999d546498290864c8539999115a6caa891b45d1d4165391)))) (k 4 7 0x99a8ee130551444545c369)))))))
(br 164
(br 149
(br 98
(br 100 (k 6 10 0x1334544f8de6f91f1727f1b3fc7f9e439915224fe49d4513b1d4ed2e42d0f44517455be23b614a55346d6adb14d4fd3393a2a4758158e366761721) (br 96 (k 7 12 0x1b6c1a97254eccd117c1a4e85c742b699c9e967f9418e9753ff062451d3fdb649d0f24f1b3fcb966c44a2a7607743c5cff8e8ff4ed1154db621e8b9e445a2f7d24a8ea2ea9d042e4d288a859b29125474a2c491da08496830b216a8c750246c2a54eff8891d4465321) (br 92 (k 7 13 0x5aaaabec45454952d22e8d899a529588d2c46e96790792a5021feb325ee250887d3d1b3fe23051024894d4fc6d88b3458e0a66ce4474d529e7fc14722171d2f4d54150215f9fa9aa11bf55414b5888b34165321) (br 136 (br 72 (k 6 11 0x13622e8757e97271754abfd1d0957fa3b830d546e4e8e9fedb2be12a51a6a532127e329023d92e2d62a5054acd) (br 68 (k 3 5 0x4850552aa436d531d) (br 64 (k 5 8 0x6687d2545496acd9f9ec8ea5c5a5211450554a94b3) (k 8 15 0xba0c4fa368cd3a9aa0c42152aa4669366194214ca46694a8e87fc15553e96a0955285a8ede439354b550924242a9528aa8ea523e9445355f4a6422b4552750e1d47d155b63fe0a1b47529445d4aa1669641fe8ba94b29c882a94296426dc743a88b52b3552611860f63694aa9142a0874295422856bbd07f20d429f34d9a1ed15296964394f0f694bfe0a49cc723b156d9a4668c734c9f4e469528c31f46929505116296421bb355271)))) (k 7 15 0x56d4d2173f14238c54b320a669dc3fe0a668ffba92d5329a5e9aa82953c4a82504a1145052f4d5548cd504a094a5e9aa28aa4e2948a51f4f25a47fa4e8dcfcb340850a0aff1ff1b1478ea2a5ec9d123fd5349d0b2cd1548c8539)))))
(br 89
(k 7 15 0x304b9354186c15c96b110afb854f30cdf94a6693834cdf1a93b2949e3a193278a8b90a761ca61f4b06fc46662bebfa7f9f4ec9fc9cafd3e1618f0b4fd297fc8421e7fc2d33608c95e9aa6fb6c8b9297fa1f05)
(br 170
(k 7 13 0xd19a71d3fc8e9737fa4e21ee14e43fce15fa0b1117ec9ad92745d0f51eca3fcada771743ea2bb0d53fe4249e2224b21415c228a7fb6d2164c2c9394db6ac6a2a7f331632c69dd4d4522eb2aa74b64a4246cc928f1d31e2315)
(br 80
(br 215
(br 138 (k 5 12 0x1a393a3a931fe22cd2f494b05390d593c8461a4243a1ec9) (br 133 (k 5 8 0x13e9318c5297a929926ac8418ec1324d5939fedb1c305) (br 93 (k 5 8 0x4a4ff4451d1c25ca22cd17a9548470a2299a429497b05) (k 6 15 0xbf45d2528b0f46d0528e9982569a43b3488aa6db18ebf4152624282a3470c4482ae4863fc46a0a64a4cc20e1476b6c2a24972b8bf414ea43cff3fca48da1e7f9aa6f887a4327999c29d))))
(br 188
(br 100 (k 5 8 0xbd23a8a9aa305155497a4fafc93a528eaa2a3a16db) (br 112 (k 5 7 0x176639454d552bf2545d87b94b344494aa3a1705) (k 7 15 0x1152528a93e25c7b2949f5d8ff114e4d314a3fc2ee4ea530c8ab3622a291130c2eb3652c11334a51566c8469a425292760ad42352a52a421ec9730446aec611fd9ab90ff476529ca425caf42c71b2259aa2a727f8ff90972d5)))
(br 233 (k 7 14 0x20a4a73b0f37d5f3fc45d2633505325218aa8e4547f27666485055d86ac861611751f82a9ca4999ab0b6d97c4ccbb42d824cd4a37e2a126c137d3f243154cd0b20abb2f91c87a2e3a8b530d2622f8f43cdf8a87f22666416168f1825dd1d3fcc38893324cc3468e130ed2a7) (br 206 (br 112 (k 4 6 0x66a0a4a8db5b17685a0aa5) (k 7 15 0x948a50e62b1123a2667fd2c7913393a3abf36ccd8886db0cff33652c1484529112fcdb25434c8582b50cd304ff94a725a50545642bd085c9ccd3fe224549d90b546aa2a24cc35f8a9c2d296d88bc550ec9)) (br 86 (k 4 6 0x30e5266b0482b842a4df5f9b6c9) (br 146 (k 4 8 0x21ec150422a8b27d7e6db2482c84e1) (br 182 (k 6 11 0xc115c752ec9d51cb4d443356aa29aa82ca46a9931527eb4a2a6096a89182909c2334d538622456d2a7) (br 26 (k 5 9 0x182db0d5949768ab34ba9aa8ac850538464a425a9726aa0a70882ca4614559a7d) (k 7 15 0x8a9125db3466ad5394840b549b3652858c24eae44ce429c972bd0bd2a57e456426db24889154d4b594a42c120ae119a828878ab651d535514d5416521b75b22f4d3053f999654d488dd47936d05a38db48505859212a4cd3562a7d192609722e4cd2f4c15a90b4cca9ca682182bd1d4c930890a0a66aec4492e9f9833328a82c2c448753569a4b9832915266c54fa1d)))))))))
(br 71 (k 7 12 0x13a4f9155291153b046693a5a9aaa9252e11825386a98f0b21e415ff29b190ba990f19cc7499a635460b36668925214a6fafd9266a4229dc3250668fa5ab04a698289948933f85fa4282ca5474e860c84871c3052fe16b9) (br 35 (k 6 14 0x2daff30ccd60a3a389ab112525db84549029084a952bb4cc88c2ca5a7e87c5466a3b29485821829f94abf252cd41494a55c26a9f46f9b6c92169483eb0482885966f2a54fdc2908db4859325) (br 62 (br 215 (k 6 11 0x444cd1730525493a4a90a0a8793f8dccc46cb99a71d237055dd1c3054d4fc978da0a1265db34db4161e4754f5162f29179909334fcdf31d7e3fcd56d8bcb84b54a60b0b1114a50f609ab15) (br 224 (k 6 14 0x2367fa52c126a66a0a52b8494b248e9351d440a37756494a2449b2956a548444552957f654845fcd45da1699c15c26a8c166a245e59290922668c114ea54fdc32510f41652a38a999a16b9) (k 8 15 0x254cd5da6636d1185a421e50f23b4194b0417e66d6d255d9054861646e6694b8448a5290b545f9523fd1743d2194a8e85b240c7adb84a94844aa4a54a2e87a42c11175fb257614f3f0c7498e6a9a244ad34970db87a2e88a425ab065258d4553ca9a4a90a1ea2c9e661b6a2b04b5354c985de446c66a768eca521609ab1507324cd385a5237e6622ca90ae2e5265dca54713a3f9773320b0b2f8d58a88ba4c5751c4eccc37eb699aec70aea649b70b454ee3fcdf28e8ada45a99a619528d1fe618db8ec454fd3))) (k 7 14 0x52a0ae14e470ad28a96b21324122a5355c31116ac11411459248915608914762266a0a14abf14e44b350570ab48d9057f8926393a7116a294ff335456097a4a5c29510570a42474e164c943247290a8ea8969534ae14a4896a6692abb308bb3f93a1ee5224d2141616b9))))))))
(br 112
(k 8 15 0x8360d534ecd32cc56e369f91ba9a767fa1f291298ba7e2b6bb8daa7510adaecc38da4ea9d1c49e9618f5b486364fcb312e62e7f1b54e522431ba3a4c15aa31825ca54bf8ba4282a1228e954fc7722cbb3169f4863622d3f27e1ecf0a3234b39499e9fa76a7067c3d5b9a97a9096643d2193ccc2e5466997628d8224e53e66a3598b38297e14e44b04df34c51a6693acd2a3043594682acd3e295671575b2cca11464397ec163860b0a951223094a36b0a59859ab582a32fd7a1669c99385192c6aa2c11824ab3e430b)
(br 132
(k 6 14 0x10f9989536cbf8599f3510f52d6467c74565279da9687a362e36f64c90c9ca7c3c5c676ada8b1b85a7e5391b54d4b4fea252d3f46d0f678b8c2d1b26ab2a0a416b30f99af499aa2cd)
(br 100 (br 127 (k 6 11 0x47429d294fd155ea8c8ea1f592fc459464552760b6c5190e6dacc61d6f9d8afc2e4e9f8a8da4c14fe3721) (br 135 (k 5 9 0x13330c52d1b8e89f2ccbd5c94b4ce4e61a8c52d595ca4e619e442d474a63a999864ce4edb) (k 8 15 0x1673b36ca594ba2ab628b2945462d6586939276d94f4fc51972cf159a991e56e8b159dc5c93aa254e2b210285829f9a7295469652d7993a8e9dc7434d5f9d869a8cdfa7aaea3859d664e0fe60c9e422f57e49db70b0a52e5554b617331726193fa28db8ea4e136bd22c4da7ca5cd461c8461b6d1e2f4db5f85ed657522c9f24edb2fc5298721d793b49cc31b71d1b6bfd194b5d4bf484dbcb91d30c2fe3a61a8b3f5a49dc56ce2f426d7a5fc74c317f27159b0d16b71b))) (br 96 (br 144 (k 5 8 0x11545d4b5914a14b0b46e8f652168dd04a78a23491abee343fd7b55) (br 148 (br 127 (k 4 9 0x8aae659d4531e7eadc6d4f1470b2365062b3b) (k 6 15 0x13e59a4d5914666a04db8e935564cd5dd2c62c878e98b5cd724758631e8b1b54cb3a8f3b4cc2e4cd14e5c99ec3a59a62ccc336ccd998cd30e370f13e5697653d7528e1e348db53d3b2fe3b0b)) (k 6 12 0x14b3b5555930d2751c51e4e9dc6c2ed478abfca59fe8dc3c43e4e9dc2c8da2e5d9465a5278590b67a8f1d))) (k 6 10 0x33c82b142d479408d250a0a2cc8154446a444ba7e59a857b2911b2368797a8bcfe52cd05da94cdb28cd53d6a62a82828bd19b055657321))))))
(br 146
(br 112
(br 149
(k 8 15 0x42d33454a29ff5148453d041fe96ace0a69869a9469acd2385a7e3fd53a8890a94850bf60d4bb98aa61a847d8aa673922a9991b3fd53a8899d1d3552d3f2da8ed46f23fd1b9094729d0b6651da0a248595142d3322edf588bf22459ac42cd62a597f515d853e2f5142d339c90b2ccc146d3f90ae4544ff5951b4cd15438bb3057e90b24a9a666997d4cd3b51d4f43d4b8a915bb887a2b513d95f474ff9f93b3fc3250b50af22f4b729d1e42cfba120e4629cd2992a09f453a3d823fd17475830df8ba2a99d2d6729)
(br 173
(k 8 13 0x161545392776f22a511bebf246a3a669394749e1651e37532369da4e7fa3a51cff82cd499915424937fa1f3f1398aa3a57cafaed1d8d92946dfe9f929545094e450646a59bf674fe1e5153f4754b455094e64e9d93914669d9c9cd4e16c726aa9ace8e899c154b4751593a7e2cf154fd27415fe1b7a9b4c306a72731e16b32165459226ac9cc8ba99aa5d153bc48a2a76b9c08b0d153fbcae22769ad55710aac8d83a2c3eb221f6f2b31b54c64a3b4531e822ed5342cc1b26a7c3c619671d23b4131659aa73f4d65317)
(br 179
(k 8 15 0x2de5151d6345899f39949418ad2c2ed06a5aea609165162b3b0cf5e4bf5d939949a62f53f176c78a85faeccf84a3b2322a5ca3b332e2a38a3b228e914871468bb265222e2e53e5fb057717f235d9473262b1b22a13990c56762731546e7eb58aba371551ea629c9f976a998f1591bfc8aa1230c9fa2e63c8cd3bc93527ca5c5cc7c7822ca5512ee3614f9a91496cfe662f41834b518f269a3717649bf0f2a2566e264b6e64d6faa89dca5795450925aa097e54541a3aab535e91d5050f2ee60a2b4748d8e4cd4f30a4cd9e8acec305c132579a399f4190953192acced291599dcb4c9d062f0b)
(br 167
(k 7 14 0x17651c5d0913fa598d20e47295949ca7ea2a531526a20d755554b8ba4223b239fd454727294aa24868e8292991bfc94adea3891a7e50ca547d29926fc3d2723a8a90945646247354fe1f33252a0a8aaaa72272a9e0d75334bf5e92954c69ce53b1a7418b85be769ce147fc56430b)
(br 203
(k 7 14 0x14b4e53b11b8a93b46d5fbb99e9193f5317799aa69d9fe8d99e55e47350c1272cf45555a5a4e8da1691abe9dc5c99aaa52d3b4ce2a5e4b11f51552c8499a7651cff49d3b4cd239a893cccd34ecff42d3e216bda99534ed23276a0a470b2ed156386fb3c9dc54a9ca62e30b0b54485b3c9da97154ce438b)
(br 209
(br 185 (k 6 13 0x117575353252122a48d1763cc99493b8591767a3d3f266454b9425be51e1664a844ee1699a46a5acc51e469393f485358da1649d47a592799de44ed06afa3a2ae6755) (k 7 15 0x19f3f4d517082a2b2751cff48ea6bd9156393b54d239a8a5d05354ee2e19375212cd52e7f6122e554639f51246d334ecee17d364fd712771724735b088bab441276af9dc2fa6c8e2771748467cd51fa9246a9a2e9395d585094848dd467e96915425299da1785))
(br 215
(k 7 15 0x2671b5ad2342d3b24ea998e475059a93548d3b8b899dd487b367f6128ea2a7eaba2e87a4eb5a4649ea62aea8c861785266416a63fd3b54d239a92929e7e4a62ead063a829a987573fc8aa533f51e46939274fd351474fe2b214750548d179d88e993292b29d993152eccf486362f48b5ec9f2cc87cfd219995522ac2c84b313927ea6c7272939559dc5e1773)
(br 221
(br 197 (br 83 (k 4 11 0x48c43e529199e40a771742cab484ff) (br 59 (k 5 8 0x49d0f2a6454cfa0a8f0b27ea3c6c93a1e9fccc85a66aca8f23) (k 7 15 0x1792e4a1212aa8ab2dc67accca268aca5284a54b2425293241d0a4fa177295c5215c84f967295057150dcc519724a9424128e2cd9e8aa66192652e43a26661cd51731c5e2f51731c8361166b8aa69fa2ead27e9199e9b246426a64cccf48e6a24d159f8cf8b8cf57cff4fd662165dd1d15638651043fd1b1668e64aaa8926e425f))) (br 89 (k 4 10 0x4cc61577afb1eb78de67c2cff26723) (br 170 (k 3 4 0x13b48c67c2c9fa4333) (br 80 (k 4 7 0x4cd2318e8ba968297ca3a6685afc85a2ea7) (br 62 (k 5 10 0x1094a4bc9fea9a7cc942c94c5c9fa2b2125285b1c63ac23295a22c85b1d7e11663afc8e45d4fd3) (k 6 15 0x18e89134ad0c9475125696433cbb455458da4e85a8e91a667721699a46bf1567fa9c5ea428b98e474592fd2a2f4955c8d446d3348e6a4594b5e8ff46e428b98e47))))))
(br 185 (br 89 (k 5 12 0x49c2ed5f3064eabaa2a0a8b0b1465dc8c93a173319e93a674b) (br 170 (k 5 12 0x2ea66b06aca8f2349c8bd2d3b1059aa468aa7f3318e5de2e82c2c85a9699a7f21) (k 7 15 0x1bf3554d1742cc922b2122a6fa166493f456424fcc745d0b37cc913e64977213b89f31d1737d0b27f21324fa14a55a24ad1159098e7d2f92145d4f8b2a64e62e4a5479a94728ea5c553990a3ca3a6645dbe8a915d28a3d4ca0c5e1664a8451d214fd27a58a9ca4cf2ed1519e8ac5cc74863618f3f55d4791848e8e9cd4c9ca3721283178588da473513f3f4866779))) (br 194 (k 6 15 0x4a5355acff4ed2742cb7a767fa6b23246b32168ab1d7114785a4e91d4ca9a9696a6a28b4b42d5394c5c24687ac29ad2d5394ae2849233fd1b54ea33f24e0eebb8d8a3ced2d5461721) (k 7 11 0x54d3f45d3524e7f9474ccff48ea64558e2e34122b450c985acb3b8b93348d539a88ba2b7522a87a12cd22a6794f4b9fd84bc8be48d3329d1242d234ed1e27e4ceaa893b891cd48dcfd175693b49c9dc5d3326691cd44b53bba99aa5cfec3a9)))))))))))
(br 132
(br 102
(k 7 12 0x29e9f22c959a9619f9b61625dd564333060cd53fa59a64fe6643c63ab4b3ae7392ee4608a4395a8ecfd3b8d891cfd390bb439bf3b7fca459d4f24ca72ee464a67e2f4db1b65b5e5219992354cbb46dff510adcd6aa4cea21823e942aacd521a78bb5c51d5567654d3527cdb53e730b)
(br 100
(br 144 (k 5 10 0x58b04cf6864f335445ccb39daaa2bf3ba7aa22f4cf556664ed5596c2cff) (br 109 (k 5 8 0x166c12042ce52b129c9ac2ca78a64d97ea113a53a166f9025a88dd2d2742d8265) (k 7 15 0x5ca445ca0452972b128456a5250b04c59465f8a733ece28c9743e673f2f24fd424ccff0cf1d8cf28a8d2db3852902652b4a1ba82894aa33c891b3ca7246bb4cc2848f51c3d27a58c11368106b67ab6b223cad284df5faf487a4e8583791e67a52b7ccd3b55d4b49cffa9848d4ba793e6794f87ca48f162a5ae66a2c4ff49e7eb3)))
(br 92 (br 94 (k 6 11 0x87ac248969a8a429d050a54a32fd059a939a9a430b216489394f850c8cb34fe1e1b48956ac456a3a8da1ecf) (k 5 15 0xa5cd44cd0b4a52a509024490f2d566aec151d19f3f31c40c8463a42a5)) (br 90 (k 6 13 0x11d166bb43c859760d7ab4fccf49d6154d12911398591d4fe6648a1e1473554d76a14844fccf9ca1e4aae2b112a31d3f8e89749c67d2cc74b53f8789fa16b331c69568205b64aa4258cceaac1) (br 88 (k 6 12 0x7d266b299f910911f6e6d4b0a1797f791764126a9f98ead25a82a2459942142a7cd52d51450cfe1ed488908959a7e91a86722cc14b52bc92759ab6e2bd) (br 86 (k 6 14 0x3fc49ca199a169490b4a52a1d51d2056735102161949128e9ac449657908943986b3609222ed42bd0598ca50b0652a8a673f0a2c2d82c7) (br 82 (k 6 11 0x43e6667976166bb274c74092290a245390548576a1053a7d5b1675e57a908fabb18e9fc3cca5e52a2ed42c1) (k 8 15 0x645294b4bb266545d1644216045d9acb3309511ac8f2cd0210f3ce457d2ed2d48a428920a36c5d99f0532848cff6a53a10ea5a74eabb0d261c3c87a257a2f53f1d63a4143d1d48797640922659485ea5a46cc343e0b33276a98bd5668b0b0b35da3a61a1e48ca52a42d1d29c692eccf0bbb4ca4fac1105289769492127cd22473905fc9d239cc2c9f29c48d279cccc9ca96a2a7e34e670f09b829462452a90aed7aa1))))))))
(br 144
(br 141 (br 149 (k 2 3 0x9fbfd33) (br 185 (k 4 5 0x5054b2d2b8cec9dcfd33) (br 203 (k 3 5 0x60cecff33d69) (k 6 15 0x16933c4fccf5a6c24d8678fab4a746db244fd9267ae5a326f0b3b6045c6776d28eaa93f614bf64b0c4d5414ed829fb345f8acb04c95470a4ed41b48b13167eff)))) (br 139 (k 6 12 0x151192c322acd49cdb15593ab249eaeb385098327a795334c69d3ccd9c94f9aa5b0b1af55d9759d3e49cc728d1e6fa9e14659b24c53059e5c539b28a13045091e4eb262b3b) (br 133 (br 102 (k 4 6 0x11554455b4c91112c1182b9) (k 8 15 0x1629aac2a0ab371636cf3b167635714e6775f2aea0969616bf2b04ed6f1ceb29aae5824da2b4705fccd722e45cb270a2df3bb489d8a85cb7d574dd3c13aa15e8b12f5721723d96652da45e94b1518a59b3d921737117ea791227cc75cd1cb493b5ccac5094ac960c9c59eb259e82aba722731518e5cb068e4eca3b4cb4b7d57a7831f26b99738ab0b47554649712fd834115360cd5399392716c6761c7f17ac7141b4b7e56ff)) (k 6 13 0xc10a7d54bb4ad833304098a5dae58347266cf28e6097336d4b4eeb22f4cf4ed6f648a3ae3735554fa0c5418a27cb322459b159255d474e54214244b25833b27edb8a828f73616771593860d1e56ff))))
(br 156
(k 8 14 0x246ff30c45aa29f8bd8ab34619a6454894159ac5167b2ab252e3a22e638a53ca04a1828d358869a570f48c51a8e82bfc939ff1d0b14158a48d2b9499f1714f34d1d82c2d7a0cf8715585a2f5117ad322f3f66ae449cc39aa7e3fd27959273fdb61622e4ff51acd2b1469aaf428dfedb858c3aa2ccae6aeb0adb59c7fcfc59ec25ccd63a2c4a30b3589465f9b70b28a52cd34fe3b29172c8a9e8ed462e0a1529867f9b77110b9d8db7faf62ac9)
(br 148
(br 100 (k 7 15 0x2f56d14ba2a7e9aadb1722f5928aba9625fab29ac2c584812857b1b0a337d531463068b4b5662e5991795a66514a5b6c60acc6dccc6dcae1e5142fe8adb8db0c6d97a5c966958b385cec17a67d0460cfe964fccf27cbf17ebd36e369d8db998db15ba5a8a6dc5cbf95830696adc5c61936db878bf5053b85c742c67e22aadcfd1d42d6646d3b42db614187a36b11bedb2fe56ff) (br 96 (br 127 (k 6 14 0x36c9f4750f9f8db1b73559d5ba395ba2a831b53c5d9a64396682cec9dc2c53e6aa2a8227d0f9fc8c59a0a6189359cc38d9454d61e2cd2343e7f2b) (br 97 (k 6 10 0xb34acdb11552db61734f3366a53d452e6570f14b3366aa0a57054745053f1b658d161e8e853c3e571712b3e92b4789329d431b) (k 7 15 0x2f48da2b4743d4108a5ea1f3f17695a8e99a0a26a5b878db4d6174f26a48e8f59141a59a60a1b9ab6b3cfd478d869d2c21d26b99a71b958becfe662667d3361e2f4a7a574185c742095d234952f6f22f4695085e8d2a16a63b4518e21d9a4761659a5691cec2fb339aa56a298e31d2b8d93f4aca7cd61e4d53f09d46d15598b85122e95a063a2571b2570f8293f4d44d4d64798a50a7cd2b9))) (br 80 (k 7 13 0x246c33fc42c8791b349a8b2511fe2f59b1509dd753509a2e91abd66a243fccd8aa462f512c52cc27d35216bd10249a6b174b895a6ab393f0f28a99c2ca2a6b179184a98a3fc6d0f11d66c5cbd22eb11175ea74df9f89d2c566b9) (br 92 (br 98 (k 5 10 0x691e4ba9334ec8bdc5473cb0222eb55a6a281059a4c9b3cafa82ac45a97a91) (k 7 15 0x699ec9722491a0ab4a7c1e50258aa2c72a269c5c4991758cfc474d6bc88e5988933d020c2791948da889fc3c51912792561a9124aa7cad23667dc54769424659912796061f7d0b23ca3505588334b240a342cc7b25c89229e522bd)) (k 6 9 0x10b1668292a5a48d4493f4ed2b51d8aff09128d5a21edf62b0c3164621f69505055693553d1705731cfa62c8ca22d246a0b5d2b73520a478d6bd4487d154b5234ad2f62acd)))))
(k 8 15 0xdb5c5352f424e7f99b791f6161656102b5b6ff52de58a8a9e47f99a5e8cdbca2445f32d691d6b56645d7a42d156389198ea3c2d3bb391d5566a2365ed1ea75913e59a5618aaaa3b17ac860c5c8acedb60a5d6d8a67a171711b5950ea3a172b10f45d8a85b6d02117304938aa16db0c349e2e3fd275990b6da8c4f9b6bfb8895a2e878b8cee3619582a52568da1c3154a91171b9a572710b8bab25fc757a46d532ccdb4ad1742c51d0b36e36b0c74c39ab246285297a82c2c52922368a54ab15153c86697b794485f9b77114a5f90b93a3abd10e8124e61cd592a115a9a97a5c4bdb4945335696292a4d4bd5a45eb354f4ed1231e9aacf0f21fa92ce5ed1eb236cb342d17052cecc349e2e306563fd0f42d6618d174ed156ddc493cd592b1))))))
(br 98
(br 148
(br 194
(br 127 (k 6 11 0x1774f29aa3a7e16282a2526b529cdf30c9faa2a6a8ab314e5a8a5952932cc732ee9ec115216a54c3d6243a4323) (k 6 15 0x2373345cdf2c49196234cb1a7e60c3c87c8e9690860c3e0aa3d3c85a0a414a7b6e1e43d233b2965858154491284b9444950a254966b14161e53e2e8db0c6da0a27f5d20b3330e36304c936e2f1d))
(br 188
(br 142 (k 5 11 0x454505735a5b6c19415a4a166a4282aa490ae44fdb6c9) (k 7 15 0x10b4151751c4fd154cd57504b4a9a91a2b4f87a2e8db0c6484aa85715c8b942d1b58983450ea29e3faa495485123da2a53d825053952d47c08489425c9629308ba7c44b751eee30505485114551bb182eaa4b92c68acd0b33061e1624ac3e4690830e43655d56d12ab4d3547888b32974f51e0a16a9320d63504a730e36ff))
(br 206
(k 6 12 0x10f222cd45c619bea8a9e3050546e82a389688bfc7fa4690a0aa9cec505696094264c742c491b050f444879bea945d9aa284555288c3d2346d8637d0f48505444609871b7f89faa43ea66c13263b6d)
(br 212
(k 7 12 0x23a7fb245fe46a6a7e8a966b123a48ac67fa76c11128a96647517608ff649dc53565475053e94f23ab523b3330d2643d1d46cce6a8a7b034b4e4b18bae4918f65369e58d9aa394d2cdff110c0d9c1ec8940b3491c84a3a43055c8ff46d0519a61c54b3588b1485922ec498ce3eb35454ec7fb363ec7419e663eae582545473fe236d)
(br 218
(br 176 (br 142 (k 4 9 0x17d2a52114b54547206fac141460d04c9) (br 157 (k 3 6 0x66c3cff19b2348505) (k 6 15 0x870f4147b46c3261e8b8254c187aca88d2d21415734f0a7cfd7546d523c9124ccdf5c8a7c8d6260b024ceee43d214551b416c6cd29a6098691860c3d2132a539871b1bf119fa8e2d264e5682ff))) (k 6 13 0x1053348299a596044a8f240c8490d4491042f062a59ac47fc44c10b146d517fa3a3fc913358264a228907d549765396a6f91b444b1619222a4c98e9c42fa951e6ce30511668c92f64258a0ab9))
(br 224 (k 7 15 0xd2c089cc5d0b43cb1485055cd3ca7a0b772babe8f660a2a16f0f48d21445054569ecd29ea8a8e6568246cc1a6aca82bfcd2aca91a4282ceca097f5349f4cd418d9415dd69304b37f94b5062f1d2faa08c32e5624753b3fc8aa368e9fea911b3fd52a12c511305b643d1b4548aac446d1558a848ba36a8962b9305116687f2acc1909335060b6d) (br 230 (k 7 15 0x32448515445052c59aa2a768e9fe33582a11695f4bead2951e6ce60551444c1669339096282ae446d86829054451b7f8435dd058e9c48d9174850534a82ae69e24288a5c7b30460abb4f4141a4b154a4282c559a43d21147baadaa68df59c451b415fe43cd548d21183059d89096795305054563b61) (br 182 (br 92 (k 5 11 0x1050f2694ca64a0a7d21e8da3a90a0a64ad4626be82ae6beccc91b0c87b7d17) (br 136 (k 2 3 0x13351cff) (br 96 (k 4 6 0x11b28299942cd0bb3e94e5a91b4febaff) (br 100 (k 4 9 0x30e1edb2c52145d0b3fd1d) (k 6 15 0x1232f50510f48d1545d1b54db62eaea0e2c31f4ff3c844c3d1b1431566a4222b1b82aa445d2366a8a5998646dfeb1))))) (k 7 14 0xa9156b321e6fc8d1b22a87a2e17d87a22b2d2d21415734f21e5945bc3e9e82a222a4958aa4250539282aecfd570b9446fac1d3d7791a36cd1822b653e54df2175d9faa259505a793fa6891b359546d05a08935ccc3a3bfc25cb33061e595fe334db91a42484c182cec2748b46cd55955214266a4395355055c8a0c1565608db485931d)))))))))
(br 136
(br 156
(k 6 13 0x53c6196b58d735fd5f5054f1ab5b5560a2f299d4e43270b1204a9638b5414bedb57249d8153ea6cd)
(br 100
(k 6 13 0x7f9613fee34b60c36dd446e4e2a5fe8eb6c3fd525a9a6b108d9ff4dc3987af90e1e8ff3f961604ff58ee25c48aa1f3a46cffc28b93fedb21)
(br 92
(k 7 14 0x1050b0c9d4f99a961872724699d3e8e33290ccd6142f72414510c1246e252e42a12e241702cca177d105144a15866685ee6da4ccdf30d1731c7fa9e66c1499a9648df4a5a4e6698eb5bcd342d69b1d14dc09212cea5a0a58d36f2c4ae25353f1635b4cd0bb08ada674b54d0b16347b6cb443dbe9989d6194f8b8955d4cd19b85484224694aa43795ad449f91d49e8e204a8a8e95a5965157473564258a0b55)
(br 68
(k 6 12 0x2369536c55a37215a57913f51ce631d4fa59055d95b2cd4d6f853e9630b025d9bf21616d2535411bf6d54bfc6b5c1616f251d335054d6a6421fe7d24490a0ac2a955327)
(br 188 (k 4 6 0x6646d1a6aaa46b1614c1) (br 196 (k 4 7 0x8dd2ca3a7ea0c863a505fea9) (br 204 (k 5 13 0x60d351d504b49422eac1a16a3b3499b0a9529a5aac5154748e9632db0adaa9) (br 84 (br 170 (k 3 4 0x7d1866924461ad31d) (br 194 (k 3 3 0x4fca6c8569) (br 206 (k 4 7 0x2d22b6afda6c25a773412c32d) (k 7 15 0x505214b48e94f334b14848dc768e4b575ada2b6103749e82a793ea3a660c3a69ec972cc2c6c0b3569a6962a516bbd2464b94a7f9629fb0866b06b39b658d862a0dc9f13a8dd863a51d33455755b541909215865ba9)))) (k 3 5 0x161204c15c4a8a3b85)))))))))
(br 156 (k 6 11 0x1152c4dba2a77170dba2a770f49c6dc2c53cb18ba4666a4e10252a76a7c5e0a302bc8972cee2b09630533616b906fc9d3b336166166691a2b21) (br 144 (br 141 (k 5 9 0x15123a7fad4c35e5410a730d417fcfc536beb3a7f3313624da354dfe619b9664b96689f3ff0347) (k 8 15 0xa9d1d992c2b6ae4c928e8ea829fde4b0aa6ccaf264cccb4912ccaf264c5429eb1cfd475c956638a92e5aaa9847cccb537d3f5064e31ca7d4cd527e6fd867631c58ae59b0b0c2af2b9cc94f5453b5fd575e6c22776131e8e2c4c98a854c74b96aaa653d4151ccd85c8c2a4c9a585c99253d567ea0af24fd733049314ac3a38556829da8ec72833f16d554c9a096b272d2a6a7e4fe46df8585a987270b96094a59b1e0aff)) (k 6 10 0x5e4a7a7693ada42ce6a92245e5995a5616690f595477fc144090bb0ae257512cc8a599b61548a949eab1d1867fa4e918c349e2e8d91749cff43a961be8db6cadaa2a3d2e3ac9)))))
(br 92
(br 170
(k 7 11 0x26aa2d45474cc58c2c2fe171d4148d882aed1ba3a7e20b4d61430e0ac123ac0ac71b9989fb7c409aa64ad4b1a9e9f9673385c8419a90b7d172d61622eb1334bf22f0ba89170d385a1e8bd355b99ce456d7653cdf2d4c3a386fb84d52d61711)
(br 182
(br 179 (k 5 13 0x15185a3691a1e8bca50508d982bb274b194d152d2162a30b99c844ea17111338b9fe90a1f39) (k 7 15 0xcd1bcc3294bb42cb11fc9d2d4335052c6529ca221825ecce422baa8c45455a458ce482ca5212c8a2a7ea3ca52d1be61a2e63c446a96b394844619a58aea829832921f394b44a8da63c4449da199c846b79242318da409524a4c15151d4b4c93844f98e54ce521bc9f44cd263f93a8592358a3c42e424ed458293948551276964a5213fd1141562b3))
(br 194
(br 188 (br 148 (k 6 8 0x11b22ebbb843256a619beff2bea3a962b9054452199d3c2ecb18790f918d33062e306374517e90a0b1d) (br 112 (k 4 9 0x2368ea2282a42bb594589874724282a2f0b) (br 144 (k 2 2 0x42d51) (k 6 15 0xa6acac12c64ea7ccca6c2d472673f2665899b5d4b51d14f49d1158e663350585ce44469e6691b7fa8b51)))) (k 7 13 0x3fca470a74b11be8bc2c949334e93337cfe305763350545e1618723295624d54554539446b64cc8bc2c61a66b121658a3c499765897fa6a116224cbb274b15096437d1785a6642c9fcccc156c64a2270a73d3509f44cd3a4a551385391c2a15d861c8ca55893323a999f5136712647565415764e6b6998b14145714d5f5d46129e8ea8b3327282c5e16b3))
(br 200
(br 188 (br 168 (k 2 3 0x11d4e521) (br 144 (k 2 3 0x1294e55d) (br 156 (k 4 8 0x13fa79be5ac2c9d2c72922f33) (br 112 (k 3 4 0xbb42d1d12a46e6b29) (k 5 15 0x20a5ad35755964e49ebab1ccd3f4b51d25b0b27e354c92f4b1a28bd2a69a53e6b2926b69))))) (k 7 12 0x6faed3342c9520a9089cca53309f4ac2d1e2c4b3074b3af20aa5994ad11785a660e1a7c2d334a5667d0d5588fa1fc8292abb20a8bc2cb10df53d1794a164e5212fe6642d33e99f75ea106fca5764fe664fc8ea8b335aca6a7edf45e1767))
(br 212
(k 8 14 0x9ca52bb274b10b5416526490b4ce4288a727d28e85a6642d332c75e24ca52c52a8f06aca50b4989f2a5762a53a18460ca49d3e8bb48cc12952a1ab2329495588bb274b1b3a8448576b28df45e524a53921ce145d1d486661827d2a4932433345e16b312154547498d52f6524e89f31ca92cd761aab348d622d49aaba908c63697a548d430652a89c24d62254642b3da9292eaaea8a9694ac15a55121688a52e12a2aea53214a89d4a494893858c95da844993a44976164bd9488c90a22948d494aa249939415215d92141616b3328a2a3a31eba2c92a46ce19aca5694b44a94b5952942d479aa3a96c4499a5285ce4aea5a9cc84fb79)
(br 218
(br 89 (k 6 10 0x49d0f21e90a0a8ea2f2912a90a0abb1c29ca429d252a8ac490962828a613b6748505999058b96b0b) (k 7 15 0x41a66bb274b125290a8ea88a94b4bf242df2d49385870a5317185211bcdf2d5764e53a58de4949624e921445295ad1785a6624685a0a8bca545474c94b485a5299ce460c844fd234f89d2c52b11bc9f40fe44de56788a424ccdf45c708fe49de61626a828ff476f2892542a58244a469394923295628f))
(br 224 (k 8 14 0x4e97660a84b1105859628f25285acc85a6627e8b98333b38812a5424cd0b599f438521545474985aa4e522d53a31ca92cd7610ab348d62266828ae8eca52d10585ce4415668bc4466983213e8a91669aa425497b3313b1d1b57510520b3315d1d94891d752d4e6425c52145c6d889f46b791265d93a5e6524a43853e36a42384cd5498f793e81bd26a896b0b1842a49f49ca437d7a3698e9d19a90aed4227449a1d051764ec8566650973053f998da8e8a2a0b2944499ce4faad) (br 188 (br 62 (k 6 12 0xbb46cb12251794b344a9292249d9a975a2a5a52b044f966c90bb88a168e88ba373535652e12228b90f45e664152d4d4a985ce4829aa6698321) (br 71 (k 5 12 0x6a99a42a1693274b1030b05231ec9715e52a88fe8596295) (br 89 (k 5 10 0x10521e63a4d510b582aa21aa429d242bb20a90c2c6aac44a5822757aa890b70a4295) (br 86 (k 4 7 0x1514b51d304c91871124729) (k 7 15 0xd54fa4c9d2c4499215d8bb4853a94890982a945c632ec6d274c710f415214eaf54210594a7290aa5172f44eb1c466513e9a8da908cd305215497a334df2742859a609c290aa46d1764eb1cbd328d430595a6aea8eaba9684b83f9868d60a8652b48bd306c2a89292c452a85c24a50b4ce4295))))) (k 7 15 0x1bf2121c94c146aac5c70df94a66859f495085b34bf499212a5764e96221721415664cc999868bca5113852a414b11c260a5482acc588744e966652c95a1769748cc1182649c29cd6ca3a1699f4c90a0ab33eebc37e5299a1642cb121658a575e24d0b0d337d178592199ebcfa8f1be13f94a429cccd3a267214e46fca576216b348ca5222952b56242c858c14fe667d21699a3d1367)))))))))
(br 86
(br 170 (k 5 12 0xa3a17414752d455515a42748170ad28aaa4c913370a2b39152474ff649c311) (br 188 (k 6 13 0x1a4752c458c444451b618bf8e94a42dfec9252a8af43fe16998c0bfd6d33652a895188b04b2aba4a94aa8a82a2a223363a252a3d9e6a828304b3a2acb2954511474a0c16dae1) (br 89 (k 5 10 0x13361ca494acb695451112a58a0ae12d470af4459526992ec9) (br 80 (k 8 15 0x187292d4cd544b123a8ab2464ce42c59b112164e90e58a0ae10cd2953521d057084559a70ca562334b12d62221d3542cb15d4a54559219b2960f045896a415c23362221cb164866ca5995a4c954583af15d37e52549296096a187294e57a42c529a6b14559256d2329535415c39d0b136c876496a668b5888cd21cb1415c260e44385052f6529ca2211b6194a7fa3ac9414b5304cd24644a7e52a0ae1446c385) (k 7 13 0x1832932464b855144539152669c29ca22649c44751564922669526092970941888e19c964589223fd0f47592326221132944582594306ca6529505709f41867fb0652456d2335524a592a88b2a6b2910ec95a5c22d258b34e1889159c845652b1665392a44ed174765285a66c9129459024f952e111522b1d336522a4a570b04fb61)))))
(br 80
(br 182
(k 7 14 0x1332ed0b2529c9522c5925f1865a9be2f1fe88a9c2c4cd36d059486a99b2954a7288882af5399084eb6cb1485924a4c960f048aa8a9ca422cb29515154e505484965453932521ca915486a69394188e742a569908a92c4c9356224556949c859ff214467355)
(br 188
(br 170 (k 5 10 0x5c541414b48ff5ead4b11fed5152b4969a894b41672e1444a0a22c11394457eba9116d962c9) (br 74 (k 5 10 0x334b50a52ccf2e12c521304669fe1ecb370a3b2918352cb37092e5a99a90982a9) (br 62 (k 5 9 0x384c1222a0a7228f67415c236d9260cd426abf709b66096a66aa46698321) (br 50 (br 100 (k 4 6 0x2a49f2f488b6d4b17a87) (br 136 (k 1 1 0xcd) (k 5 15 0x35431c8aa8a3aaa5352f5ad5f91b51f0630cbd6695349e964d60ae14843365290aa2c1))) (br 206 (k 5 8 0x129305114847fa4e2c4c14459a45535415c2505358e854b868a4d) (k 6 15 0x26a8a94a82b84c9305214449096a6a962135b48f2cd8882f57ea599b155945e93aa3cd454a6aa3b54a596275415c235592335821853362aa0a6a152bf3363a82b868a4d))))))
(br 194
(k 7 13 0x2d2cca721ff1b30d1564c84c115145672afa3ae11aa609c31108eda5c26091d4d521305522372151535648b12d424f474fed299b346a952c98888aa1641506e12168ac86721fec10a5a6695595054ed831d0c342aea9ab24d510e1ed2a57d1d5f95f58b865361)
(br 200
(k 7 13 0x145474548e13565264a7367312b48cd4749ab848eb56529c9292c50b2959260e74272cd35642a092921d21648ccb3622505b1415c2609942430b1fe8eca592324794a5625a9112a59a4a571204a9709827d0e12d4d5484c1548bd2ccb123a9ab4a8ab84d594a544d4b14551138592b48e13048ac8511549214467355)
(br 206
(k 7 15 0x4564270b24889927098190aa4485fe8a8a3c86a6cc9c2a2da46496a42d3366923455c3391155142fc95708b31d506d217e216888fb156689ac552a59b855222a59aa5236648ada6422a4795a51554582474ff12a42a0a8ab34b12767faf4d51654d6a24e8b348da68db865224687a2a82a4ee12d48ac86724749f2f4a921694b6d4b0ca9490a6ac84529866993ab10d594a1d9361)
(br 212 (br 170 (k 6 13 0x44485a368aa2270da427e6ab349550535415c25f485d84d546e4220ae12d51b30622a922258a6a8a8bb42d334564270b2485a2a7f90f4151570a2339) (br 74 (k 4 6 0x1664b90560ca47913570982a9) (br 50 (k 5 11 0x609ab29504e1445992825e91569511355414d5c260aa45497a6d8c143a42c912770a4339) (k 6 15 0x1aa5a9624159b2150466c442fccd8a9292a66a82b8441652a2ad2a0b04c909a90290b34b394ad29ca8219b29226225491541444569b3a0b35205712a5c21b735204a948592505827d)))) (br 170 (k 6 11 0x26ae11415463a8aa6a49d6310f1d242ff889c2c90e15c63a9a93351d82a88e188e248ea368a8d530622a2915515352c31d70da443d051055497b157093f48c85d3cff30d1590a2339) (br 74 (k 6 10 0x30420b1d609626a9213059a1ecb370ca433642a0a22709a459cb370a424b96a1267b25d9a48582a9) (br 50 (k 7 12 0x82c84c13844159a609aa889c3290cd23ad52ce526086aa3b29a08cd4762234aa09aa9aca4cd70aa454a439910f42d0570a43390c15493e5e89d305b623a93d957535545a596623b6557575356422750ec9) (k 7 15 0x11d5143552194b32cd242a2ce551504b10a79ff295a59a8ec4429ad2ca4a9575994e62a47539a29299aa0ae123aa0a8ac13249485989d6dcd48114b21649524a56a21c455529aafcaeaca9aac505708908d240893291e47090290a2599243392a59a0c4a9485827d))))))))))
(k 6 10 0xa29f8f6e119a41535455c258ad2182b4b84b4ac642122c15a4b12d4e188a244754742d35217415a5c2454d5414bb4cd1b42e4222a85b84b530622a9)))))))))
  · exact (br 89
(br 92
(br 108
(br 149
(br 130 (k 7 11 0x53c5ec94c315358f1e57abea7ccc30ebe639775b22234d2731e9eb5949998bb538b19ccc761c7c57d5b939a625cc78f8b5d155f4e4a2d266717111a78c3af91157e7e4f94f27c8f2c6661873f23d5f4de5303) (br 151 (k 5 9 0xa892b4d18cc194ebd10a5e8d35292a475aa92c5c2f52aaa94a176df58cd36a8d59cc7c9da4b0f) (br 179 (k 6 14 0x91b54bd29414abb2ae2e2ee0647e4687ac4489114a976879042c6224f14a27cfa9295618f1f43c9f15d334a9740c69588a468b92d9d9654a68a6b11e489111bca54a848ac49b1e93e879e51d) (br 186 (k 5 9 0x37ca76aced6512a2ea1e52d34ae8da4a9ab290b798c451d) (br 207 (k 4 5 0x13b5346469ab8c8c529aaaaaa311) (br 214 (k 5 9 0x6144e6da93a6296b54a7adb652a22f6ca16f917053194d1525) (k 8 15 0x2a299e1493f1425385a6abbb51519da4688a94c6951c2a5ad50fa4ed2753c6f23d0a52d9491b42949aab28b702b8a9cd14b596e94a22ae93c9d955576e229f17b2abea9a9a2de52614d55549d1aaaaa54a5889175dd1f2074f4c64783276c294a5b5331f5c529b95635854b5aa24edf2949f266b6d3ecaaaa4bd7276686ca16f3b5769a596464c545576525554f88f2424f33c291f4cd4a5352d6a93b25b4f5b6ca594e0ca68aaaa4bbb)))))))
(br 129 (k 7 15 0x14e6199e28ae225557112669ba4e91b5493d7c355115167a4a9462ecab58c5ca884e54b715892a45cdf50d3759dab3b17143d6258d0fb3967af90f8baf412a91b193e27ccf5da1f2907910dab04f1e922419473f1365dd8cc1276ce28cd5276eb1d22261cd34fe72107272aee230ec620434d0a9129ea13063a2ad3e4d8cf29d7705) (br 145 (k 7 11 0x1ed6b22e9fcec9faa65e9855d565196e2910f65c6764da7c575624089dd9d2f5e84dcfdab5524e9895331eb64d93f59e77390851b562a6894a052a8890954c5192b1722e51ac51152827d4658a7b176aaecb3892aab2f21567638c1aea53d679d90949536a324aaaae699cbe7f1d) (br 105 (br 139 (k 6 15 0x9c983054f496b8852a4b2f4163a48a1e163395c482c750f1dcec8e9ac2bd0f33d0243d1f33d4a2951f25cdebb1224be3a87aad11) (k 6 10 0x2733f50c9d8d655976a713ba4c255d27e8ea233327648977530bd52676277536a8a7a9253a7f3ba694f496528ea230f)) (k 8 14 0x1053292a369174291754c651b485d0a048face59d3747e2ea794e92a948ea0a3076f55d6350e2e93dac9c963555394f64e8e84768727978be94b3b8b8ab26d1f25e9ecee1ec325e5549f1576314a82a22bba989dd544ed465760b1d23adf9f85ba7abeb55050a553d769ccbe92252afa5e17b42a132f8ea773f0b758a7a5ea2294ace97d4d49878af2524953753e0a2135b97d4d3d27b4993939272aba8a516a31d58cb1a3a9ea1f5b0dfb18bd4fa1e8ea72ab25a9e95b47d674e68a14a8728d058e95b93aec828ade5d27b5897b54bd416fa28c51d6d6747d2752cee2f33)))))
(br 96
(br 99 (k 5 11 0x1175947d24a228aa368fb29222469329d094a2e9549505486569190581a4c8f9273d) (br 97 (k 0 0 0x0) (k 8 15 0x13d2251147494a0a5da544bca3415214ca742470953d1222e90aec2ee9e8bcad03c688492b1f642bbb2840c956154948576991215dc5ea222f1d27d0f4ad2704a3e89f4bd0f1bd1228c87256a248c97c5d034acc2bb9990f102aca2291949484debb9e94920695a9293a47332469945e521766f0de451845d9f499a0691dac2a8fa994252612f4f5058bcccd327e978d72313b5daaa4fa3a7fd245453d1f5764fc8497a0a90cad4ed5)))
(br 94
(br 103 (k 6 12 0x4949507b245324792a5289143d1d16d3626ca53689523cf2d30b3a1c954852f9d8b643d033d89891a48a1c954beb625e4aa53234dabc908b14bd21414b60ba954152f4846f3d9369d) (br 100 (k 3 6 0x129071205295192ea7) (k 8 15 0x9751958f21e61e4f89f43c9b51ac44ac7943d621ac7b26d471f0a358ca42c50a248f28925687a52af081a46912068327655c3c35cac4a53b87a5681a475b588b120d1d4ac4ad630f9987b24490cad3943c2584b9593637d56b112287a3a95ab61590f558e443122244835895c9c94f37d3345d4595a3a6b8f8509629989945cdf8fa0c10a9c9c5212c4de229be4b0df415178f895b7c1941666914eb4c97835a453912d0f588b18f8a2a4a87ac652c3)))
(br 78
(k 0 0 0x0)
(br 106
(br 93
(br 129 (k 6 12 0x11b5b48ccf0432428526c7fac67691a3a82a652912e4155e1ec77679294fa6f171521f467156c2252af43d0a43d6333) (br 149 (br 144 (k 4 8 0x48d316fd454f29f6549d33) (k 7 15 0xaf54529099dcea21bf1f26c854487fa2e8124f1a94a543e9be5462e1f6ca37e3e37e524a666b12c669aca57864e9ec3deca795eff48cd309ea711a5892adf2c6a7c5ea2ab8df2a31787cbc34caf99a5305)) (br 164 (k 6 13 0x45c90ae29e9122e31f4853da8829ef66fd45394865e94ceca88e288a422768ed45214b55997d0c56c2ae4d2d8f9215c50545d2d84ac294ccc564c94a6772713d54676ff) (br 144 (k 6 15 0x14f58d594c42e6a9a9f654e7269e93d4e6633b2774d41499a9aa194355e76b1a9f172769ec9c53d3d26269c7e76ff0a333eca53d632c7c56a4c929f55a885b6b562535654ee7b23) (br 179 (k 5 12 0x4cd6b272b1aaf23276a7bfd0f28621296ab68762caf58d1d99840ae3654f4b19da4717) (br 184 (k 5 9 0x82c24ff49d6b1512c5651933d9dc5c5b4d38fb16a7a4eab9054f53b56e2f33) (k 7 15 0xd0a04a5445233064de5e82f04829a6919feab91f3fca8ac32326684c3c1eb16a7d8c3fd63554ad4c5552a8b9b44e6124ed1148e2fad266415318489ea05058baa43796b3e840d961220a9eced3348c5465e88943589b488a7a82aa62f9904ac5ca94c66645e478f15b4de12998b2ced2325e9ea0b4362c58a5e9ea0b378bae78523e53d577fa4eb58732352943e6612b091f5334a6477b)))))))
(br 73 (k 4 6 0x2567fabd0f15f032522ad5297) (br 103 (k 5 9 0x20691ce50f2071d1214c91a5392a4dabc8e9364e51d26d5edf11236a3a4ce1ea9) (br 88 (br 81 (k 6 13 0x2dc64a1e918c943d2f48e664e64224f33a98d38ba0694cec43d679d89635a4e918c98193b8bd6c9b) (k 7 15 0x36558972b12a43c9da0e3e9490f4a4c92a8539564c9144190e55a5464a050a14a4d92c4c9363d19c81a0cc9368a121c892ac9b3cb4c45ca7c7c8fb1a4b0975b28b654a5333fe561ad6f4cd3e23e94a672b45e1e06fc7c96b5a9e4ca668b90681cac9da564db2440ae290ce5a697)) (br 143 (k 7 12 0x45d49978ba8292a90b4c7925653a1e2052b56c6b2ac4ee569c9928969a5c0c63ba06764ecc94750f9988895b2770fa9ccd170df0ab33408f288d2512129286764dcfd5391a8c9ea524c5394750f12a82a5f2b449534ae46a9) (br 83 (k 6 15 0x2bd2f4fc6b27e77331ed5b4a4ab1173d8d6c19a65593f9dc3cff09f90a2e94ab7231527fa5e82a432b) (k 4 7 0xa4ccc87a9281b4d170dadf23a82a62a9)))))))
(br 82 (k 7 14 0x33cb10da2571f26d09978379b4614389914c7b2342510e49906469247d1b6420da7158aec5893d4847706d308e2875da144bd594853d5d9262be90aba85074469b5622ec9b67b1c8bb4a184211043090a369c51110a36c857610a449152113e439b562a3) (br 66 (br 73 (k 4 6 0x12b48d03242af10f58a5e9ea42bb) (k 7 15 0x489466b2668185b69ced2b08f95b1c2a2b2cbf224bc4a28a8704425ac8516a221a13912a2b288696d64255188b8fa6d2136521f335883d49c619091731c91d75219eaecaea5e9e8aed44434b5460714b92245266811b4516b695a4f5d58ca469946212ccd4d5d45c97cad215d8b11635da2c7c5da3e1c67a266546be4523c910c5621bc9936837ac471cca4289)) (k 6 13 0x1848d2c521112a8a7a9492621c1ae42408e28d5d9224f51f638a1245a6650451767a25c9134d634528c38830922814f4b1484fa1f561244b1228b12a8b133c94abcd32e9212349134cc73294725))))))))
(br 106
(br 109 (k 7 14 0x171526b6a9c9c23a955264eafd0d672473f1766fcdc33886398c9364a148d5e8ea1252ccc12ad94c54393cbc266a1aecdf2c4d94564f2b087474cf8d693a9576254d957c5c4ad7612b4c92a84aed5eff) (br 129 (k 7 14 0x608f244a74c9264a12544758242916056264cea1c9d76638bba2a1c1f4cf8e9cc37db25d92a4f5293664e9b1272251d5d87d4451d2253a51a94498951c5764ea22545294559250abc4ac49d371587e29d6d762ee7a53e2aff) (br 153 (k 6 11 0x12b48d1722e93949398bf09064c9d1d6090a49d161924993e4ac9d3147576871214a6465ea929f8c92849d454d995848c954caec50a762eaf058993275d899444c9519152747957942a5) (k 7 15 0x2aebb62c8495eab9be93c5cbd13984dec5d8554c67a49e2a67c842bd366c9173f0609b2bb24d294555e8ea624757b4fcdf8f8df2828e95ed911d5346126505a79bf1f4564e0f61fa5ebb2bd2718e93c7dff2b29e8b8484eacba3ea8ace8baec5da2ec656eaa56e723fcaf23e8aa2ea0c9c8ba4f5795d4c53ea68ba429f91f4a43897a90b0b512525f25494d265743))))
(br 96 (k 7 12 0x111176446572708b4e8fb1d2bd0928a1ff495752192a2a3692340c4a4fa2ac9c5da528fa2aff3a857424ff56b24849628a8732c62e2531d4c5095d8952a62c515959ccab93897a4e95aedfedb1b24989345a3a474ff2be561b31d2be06c7) (br 108 (br 129 (k 6 11 0x24d6b5352310b11035a752923d2245d565dc9c8897a2874153d494964e9b09b4e952648895e8bd4395a2229d1528f31cfb1d08eacec5a2c93a6d2b4e92b56c9d2f4959492b17a9b47956c3) (br 145 (k 6 14 0xa12b4bd0a9c8884a14554566e3689b9f5b5554ea9297a26cdb2ed2b4a9cc8488acdc5f20cfa9292a571259f91d425164dab68b861b7c9b2be569d1094ad62c7) (br 109 (k 5 8 0x14f4a48f2ac8e95ea7a12732ec2a73762c4b4af9baa72b39833a5a91424871cd5727) (k 7 15 0x19c9b4e91e399569ec9c9395f2f47c8e91d2ac64b0d098b85253a47d6cb59ec24d2288a3a43a12ab93ccc398ae8faec64a222ecc737e3a618931be39a225b992499769131c639766fa6c4cc2f2226b39b0c6497aaf9391d26c99a4e39b0e3f2b)))) (br 100 (k 8 14 0x73061ccd628b40cad33c928ff2568195c919fe6b8a84949329454618e28f49abc2be468ba3a848a9c8d2b28a9399e9ea6f17398adcbcadc9c9e92fa9c8d1f0851bcf664c7e8fa5e93cac264568a87e29c0dfe11233d7421475496ba7d94aec679175daa693a3e47e8681a52177234f52947d437f91ea312b8fa7a49d453fc6b8a92b588ff49d1d4244947b7fa3a93cad762ecad4ae8630e968ffa8aed2945606c7) (k 5 15 0x22c9b136848e6a3048b0d275884a8b23ca72418a148b0c994e8b144a3a5792384b7c8495edb))))))
(br 86
(br 92
(br 100 (br 94 (k 4 5 0x1448126cd314e948a2a3) (k 7 15 0x816994a9b30c48d4613a6b28cb1698b127e91a7586c7052b0c9b63cac4294a1a64293a638fab118ebf3348a2c4cf31c620554e95ebf28ccd31e92294851ecd336851a9c8933cb140c0c19e9d31d7e45d03519369f)) (br 102 (k 7 15 0x368df30d44928850c295a8ca4549c4308619489552431a2825aaa4a494aa31eb20bad463ad2a544551662474e240d2299033e061153e2ed8e16dc559047dc75ac4ab35d92863dc6aa56494df599a2ac4272456983691599526061153e6391b26d525848f88a28c5c6f062994a89542c444c5554a6064f98ea495305) (br 108 (br 94 (k 6 13 0x1c435244b125c929464652a8d2b17e97a36ab1255f92a49562518f64dc0c38955978914a822a5d62d3) (k 7 15 0x48cb8a3ad309ea34aac4492ae2b12948b0311114ab11e6072b0b8ac51d4a51122b1c4ac9b2aeba9f20658a4a4f865b88c44da221315c54a874a51114a2aa4ab12fe06295258b9032ad3e6d0c152a5349027d2e9199e456257d5891a5292b294a2c5c6f55622950ca08b455c488a149534a3a1949524d1aa9)) (k 7 15 0x556a294aca9cb4c2f8519324d9b44d97d2309b4ac8a47dbe9769ac458afc408e26f91b1070334c21b0d62c711f2c5a65f84b95e47b4dbe34d568901b5624aa0a9b31e6fa5c8f6997e11e5f9fc9113b59d1e8fb7ca96188330cbf81b3c25d9ea713b8b9564f8bf63577586060954094a82c5d0369847a56c340ca322482a758ec1))))
(br 100 (k 7 12 0x127334214692bd3a63c7427516539626088b5ed1b8abfca523a6f99a578cd304a52be362eb1d2bd3a931b253a2a124c79382bd8ed923d2929e3a2c4a7207157f94adb0f6458c71d4bd19a84aa6369989d3fe06a3057a068b45cdb0834e94ea99187fc0cdb2a62a2a4db3d94ac3) (br 108 (k 8 13 0x2f44257a88c6d33094a228d254b195a2e2c58ebb0bd8d8952228ab34ff95aac8d97655834a748f31cab8e88b2ad1d275222528edd450e3a8897b5524698a14baa5420d1d91d144697a8dc55fe454cf152a1945514c491284488e223ceb1d12b1166c0c46cea4697a4fd474cd374bd2b2532748e3a1172dca193aad4f47498a3d2231c8f24f1b5784aa82891295047ba2aeaaacc4a792a45a82c1137a0c55fedb) (br 94 (k 5 12 0x224911aca7284b10b129db64184a443588fe8f619462b956df1b681946c7106cf) (br 88 (k 4 6 0x4564e50d037f87552b6ccf) (br 102 (k 7 15 0x1fe55a2d112848a942c308b5d94661a471727c31ad18de27c5b1b28248a22ff12667a3c22c9f2185aab4c88f4487fc744f9568aca51117736c15823fcab4cd3d4a452c55430304451d91a621ed4a995d8818c2998a8f20954553252aeca344b1c2662a67867c6cff618cf30d46a9) (k 6 12 0x5da746b23cab8e94b032a49391746cb0b1aab11b498c681bfd769e8754f5122448e9fe24d5e7507d3a9465225275235058ab6c3f94ac7)))))))
(br 83
(br 92
(br 129 (br 100 (k 6 14 0x1474cccf13a9493648ccf25d634559446aaa239423e93a908cf278bb2753e4097b252464499e0fa44b3486284bd1f45a484cd50c6b4d9944e87d28576a5) (k 8 15 0x11a58a3b4512e678aa1f42d2ec1458a3b2507d828f22ec9b9e946651b41ac8a25c7b4085583e8da4ab12fc439a71d36843a7a8290d1b54a14419224fa745d89b9e90f1dd2b27d6282a944f8a1c45234c5363651d62559b08989b4cf589590cf2256250ca4a892247ac250c764a1529127c90a245d9133113f485314f9767b13e54b3e0a19e999b30520ab0c76aa1ec890b1235224a458a3634aad06444695da426d083369124f42b344094228c82ac449555918f619512cd0a34c6464494abf4189888258942cd8787b1cc9b1fc50aa4a52753e19aaca428328cbf6f9860b19da0d0f27c2bd066b1067b46d9ebd0993299a19a4e9a699928116bacd484a92060a414cf5dcbbb4d4ac1)) (br 79 (k 7 15 0xf239b3466a447f2a44ad2145d3348daa08195a2e1b642d52949d6092b2a5b246c73154a54cc6697e90a2f23649bebb1528301ed3133e368b9cc95c3d9a3f88299ecd4891b43d826f92b4cd175daac4895293) (br 94 (k 6 14 0x94a0c5fa3ad509658a624bb64df24a4eb244a4b128546549552c498ca489668a3879b26789d09d284cd3d8454ba8ca564c6d2b2363361e46c7f6a91f43dbe0972b4752eab09746d0f6c946c3) (br 84 (k 6 13 0x1299d9373f245210872046ac3d4626d26aea4248c6c66cac56d174ad21535234c5aa5f92119582354bf6faec146650a19fc149d05f43e7e8d93a8ba15b2c3) (br 139 (br 54 (k 6 10 0xa5215033b12f40cac1ad216a8854f5b25f8c166aec5799a9b04bad2811025dc8daa66840cec9b69a8c4090620576ab) (k 8 15 0x1eccf085698d395a475d082ced3369986335054be57490832ed634cda6919872112f4f5112c5050ab30d0a3d91ea5235b267820d0f48e7695b4c8ea6c3e882d6d238f8d6bb6a835ab64da565db548d64a041e49d24695b3e99b4d2e4ccab34ede276d348e7e4ae1e18252b648533c4ac6b6992b4d91f1f4188f66b5db542edaac9235024508fb54c940a661769db64c9618354a52151d259928107d40a66bb2ac6b69830502d31822846b41502bb30e564f17648d469f9864ac5328da632469ab63d91f1ad764db544157657a350263)) (k 6 11 0x14aaab4d0508fcad3948da646d23519314ac98c7cff277235db549111b4ad2f3fcbb277236aa4a4699ec9))))))
(br 109
(k 7 14 0x851b515414952367fa3446a82948ff82a8423a714c5b26fa4250531235215493250af42acff6c9beb12948e9361d515948bd426362aaa2d35157f91b3fc7f2454ac913914258a15155793346cfe3fd1628a98a64c9364ff5d85092aaf475bed5)
(br 129
(br 100 (k 6 10 0x88d14679159b9118d9152247594b344ad375d925516526c91b8abfc28a509553a7fa525255d2f4a192c743fd4f8ab0c4e81d46eceb6a4a2ed25a1912508faa5) (br 96 (k 5 13 0x12b1aca32ed05949164ad6b39857aed554ad638d9437f956cd20a4ea3ad9) (br 108 (k 6 15 0x2ad29c2aeaaa9418acc455ddc5e9636305f98a2a67d1439d3c9d09b4ad3a2f5564fd3133e531d2568da869b92b46f3e50ede16f2b53f0eff0cf8e922c3) (br 88 (k 0 0 0x0) (br 103 (k 2 3 0xcd274a9) (k 6 15 0x30a422ae62a194a3fd212c8fa1169f14a91946bb475421fe8d95699388a13c91b4a4ff284734489914a8d28d2223a5d9225f296224149526e95c553d4cd52cd))))))
(br 97 (k 6 12 0x82a2a4693a0eb1b4a4ff66aa43a92b3da548ba944acbe8bac45087fce51d20db2bd09d51854b34bd8db3c13b155494ac9) (br 85 (k 5 12 0x13309513e41a2d9a6793a16366cac9b425b25ec6c959826f9b2bb1769fc5c5ea86ff) (br 93 (br 139 (k 4 5 0x11d364cd15e3f8cdabc8c2bd82918d52bd4b33) (k 6 15 0x95b248737c64b04d91926087b44b541ab230a71b3fd2b4c8a550922133233fc31cad826f9b2951aa64a3e7f93309dabc8e569f0c98d841c6e560c72b20ca37fd241fe7545592325b2a9)) (br 149 (k 3 4 0x1632c67fd0c6c99293) (k 7 15 0x1b29b22c9faf43d9164dc84486c619f21212b6a8a9bcfe46192aaa8a848cf5ed24669926c97a9895f3f1aa355825e8bd6499f2151c6c52460d934dcfe375b24248484a629092b3f1dc364e69f8dd0c50d46930e64d95f171212f4af8da2f33))))))))
(br 80
(br 95
(br 109
(br 94 (k 2 2 0x244a9) (br 106 (k 6 12 0x304c73fc4da627f8ffc2b5a2bd312b67bb88c0c9d451163dc74ffa489f4ab64117496ca5229299c9dbe89098abcff294b24aac437d6321) (k 8 15 0x2654a3d8a5449439ea6631d1b5fd25918ffadaec2252342a7ebaa8a49a4b290ad8e29bb250a0f685a2a4a48d259491d49439a367f9f4ea0db4d15b3e8da89186488fb3f0e43e9d60a23a7551438a6e85137368f644c151a1d410872b8a352ad9036a128511e75496464dd1b31e7e11eaf3fd122bc42aed4a494850bb27e629fa46956cac40743985a7f932312a5213aa4a0b24ca12bb0af3ab652a07b57a1254d037f922bb0daa492ad9468a79cd030992cac284aed4ac1)))
(br 97
(br 102 (k 4 7 0x7fa2d17484950772c87ba49238b9055492ad9) (br 82 (k 0 0 0x0) (k 7 15 0x2469d09d214274b238a928d4592b2451d4147d10a5d27440eb626a928d54a2e17c752528d4ab64458592569545db2b10956cae410a5f4951617ca33b89590a8b1dd218a8f624626cea5f47c7b28a48c5552c9)))
(br 129
(br 108 (k 7 12 0x5d32444b548d48c95976559372719a5d9274dd3ca78cd91a2b451164d95626c7d3688b4498235646525231b64b1d24636982b908725646414c9554829926aa249512ac126f1548e82177374e51d1272b50e9eff0df94937a0a3b31) (br 93 (k 7 15 0x24688ca51b11651bfc2994693042a64692349216a7cab1125157555475496463fd1b5762ac91fe5592aa52a4939feb124682992b922a52836c1515164952959ac11fe8a9234c442a2482c559a19d1b52952589234c572c7) (br 88 (k 4 7 0x325312e49f2f4df156c7) (br 158 (k 3 4 0x2528aa7c75) (k 6 15 0x105214d50958e8b212acd4f9225c9be37daa64a4c751aa355127f112529526097a414a32362449f82a4c7f669b51d49367d0546dfe37e63151aa649be1aaff8aa7411ecd3549d95893275163355733)))))
(br 145 (br 93 (br 108 (k 5 7 0x24a8ba2c58a829511a64a828eaa4368ae64a828e8853fd62c7) (br 96 (k 3 5 0x52c5cc9484a9) (k 6 15 0x16322d2109d458ee90b249493b172368aaa49099254ae4b109927c5f4aa8a2354142a2a9288e91a855d545455256488509b3fa6517529524a51d44484a4ac95c962c7172df))) (k 5 12 0x1b24fb1d2108b8b92a4557a549be4548966899235252751b6382551ac76ca8c51a4d2b)) (k 8 14 0x48460a22649be254b952c5c5e89f174b12984fb24d5364e619abd4846cb1d4624263a7c7525526152d931d5629ab4a63210a62249f49946549625c9b2c75dc6c22ce61fd2622a3393ecd08db351d2bcff45a4a8bb6445e8649b1ca18a999b7d56494992227fa2d171168bb248aaa49899254ae4b11fe45d212647d22c1ce3e2ca559ac11153ea4a0c649bfd168b8ab325524ab64ab8ce2ae8649b1c64b7d772b)))))
(br 143 (k 8 15 0x132424998db1cdf18e934ac06094a934ca666fcad2a4ad3b28c4993a528da9b8b81fcac6346d3b45d0912a3294a4d90a58a658e45d4f4cd090a358b7c9d5eb4c24d9a5e9aa2f5621fdbe37d096caac1064ecad0f46d3b6381d0c44152995a548123a48c5c2e902a96c81553b5559458d1465414a55e9212948164b0c4a89527d17589022154a8e87b25e0a212c727d1752521668959b47b25c8127d2113ea514666d6d92334d94146999b1727d212a582bb) (br 149 (k 7 14 0xab324c334c5d51b1752a8299a699926aca457899a2e972dc6a99aaf6992617a40b4cb737d3645cbd3555618e551e44bb2586b1242a48da34c9b24a82ca57a998d360a745b9be4951712a58902df55a461be360c5492066320482aa42460a9561881a2eb122e4dcbda6d9125295622347b204a54a8a525e0a13e4aa652545d33668c72044b94ab1246cd267216489090c2d1bd82bb) (br 77 (k 6 10 0xd51023357a2f4df3691a52ac463a069097a9d0c990862318da4f90254aec355be0daa52048d37d8e4f952d9) (br 71 (k 5 8 0xab1a661b64819a69d146498c961956b108bced8640e46499a640cf74f) (br 167 (k 5 8 0x40c4e926919876b1a66ca533b24281aec99a063d92334d3340d7737) (k 7 15 0x34cc32ac519a6819bed90b1699567f18e4f9569311b6395e6f9212f5a681a748b92a6698e54a06bb0c934c2b40e3634d5624c7f3d89f2a5212465293ec734cdf32469b057646c7b1232951b6393e548ff27e06bb1b258aac5e236d9274b115f37e2e8198e2c53e54aec8e13f1b24cab1ec63a064faeca624c36606589a6ab18e494994ce06bb2f86493eb11829d23ad90ee8ba4263aecd737)))))))
(br 77
(br 92
(br 100
(br 94
(k 5 8 0x49444c7c9d23e8785fc95098d86695e48a64409222693b0945e46cf)
(br 64 (k 4 6 0xbb11f24cbb2ab548ba42499211ad7685) (br 79 (k 4 6 0xaf07191aed03354115215da06a5) (br 129 (k 5 7 0x22a24a50d7231dc22897a4831a16ba48d8e37cc7a1ca49299a6a94ab1) (br 49 (k 5 10 0x22e8faba90c8d760ffa8ac290c95098d89d61b1d2b) (br 99 (br 144 (k 4 5 0x52a46bb065a6830d354b1f236cf) (br 24 (k 4 7 0x2229d1c4990d238dc48d1763db323891285) (k 6 15 0x544993348d1c4144995da5267852932498d66798430b36e210882294cd214e237e22447322252933c41146ba45))) (k 4 4 0x2ecc31aa42b4c4ba472b)))))))
(br 106 (k 7 15 0x4742467fa3e991630937e422466b62c58e471f2ae91d0e2ebb01acce9695e9523e9f4c9522c6aad452947e2e4c55b6fcac37e3e9181bd2a29d3c4ab7e562548e9b4218ae44a3e5456f4f46b47d7695a3a818b8589b267d3c8fa7291a3b092568e99e94c5d7ad311f45e56ab15b5d91e14a91aee2e949b2364a1cfc4fac5bf0309f5d890a0d552a4579529f2ee131b) (br 108 (k 8 15 0x1234ac9f2a4bb08d194a52748a5150519448896852957a18897962bd4ad0223d3129e5da1f6720b2b2fe0626285194a527552414bd20441903489eca34ab0c28882c6caf4090559529588a2d9c52a3d55b094553c2064687c74476468dd96a325131a390548a1e2f5054758e30d0f2ac5e90ad32eeba122bda4892aab2346e7e2c52a27f1b2ed3f0908896295098c44b14ab0e563342fe228d204b1256064ad76df) (br 102 (br 88 (k 6 13 0x12b40c368ba9f2e2286912348994af41557a4f84b550929be67a468b9769f263031a655af48a1ad1451c8d9bd7b05) (br 93 (br 130 (k 0 0 0x0) (k 6 15 0x6f0a8a63234a88aa28c742838a6248a4323ac9230a8c74ad1740d2637a6412a9290a38d44914c5331d1314a90a37a2e92ca4262994a899428df11)) (k 6 9 0x1230994a63645e06252bd255a689117818998f95669a4c34d3294a233d09f2444fa1f254263610548af521255a6cf))) (k 7 15 0x10a991bc4aa0a90c25a65597e122d34e84ec742ba0c9143c6b61c7c4be4a8281fc6d21532416124e62ed327cb72ae3e5fa2420d2234932438e2244812ab5b615654a4aa40c2a1286a25c8babc2b22f6f1cd0307a39a652a829715649cd1d2992ac4938b663a1e4e49cc5d1d0b14849548c8c39a3f0f69822c94c3264579529f43e36cf)))))
(br 106
(br 100 (k 5 10 0xa522622a08d958964c28c4819b63e86371094a24a5456066da374908bc8d435da36819b721) (br 108 (k 6 11 0x4fca336c2c6066d8bb5253f2f4db23b0345d3c4587d22c894a8db19e95588b15ed041cdb681b7c31e365d9b709) (br 88 (k 5 9 0x4e5156d9158d91581abc2472b45a121332b4fa2e2bcff49e06bb206df) (k 6 15 0x11b2ecdb146545411095452a38c8c4ae467faa29e94b2112995a4690cc57625691a921b642bb2ac5da430336d2623691d0438d444de0695c85318a851c6c6393e8ba7e5ec8e3e236bb67a6511))))
(br 102
(br 129 (k 6 11 0x26299244c9152468fa4a8bd2351d41512d919248a4d3d2948d93e58e6e48e5617a46c8db216593151291f5324452a2654a46ce22644ca4a8b8fac7448956c84992a5722d22bb) (br 97 (k 4 8 0x918cf8daa52145c630cf8daf433e368b) (br 85 (k 2 3 0x9333cd9) (br 149 (br 145 (k 4 8 0x951228b097a52abd8d32889b2c7) (k 5 15 0x24c4a97a45a4ad945407f11d8e2ba368b8c69923491499928894abb)) (br 93 (k 5 9 0x254648e648a2c2cf2347c8da3f434c892c8ca547d15648956cb1c8492317) (k 6 15 0x364bd23c47c846cb1c338e627e4594956ea65fe46cf224a0b655224ad9116849471f283151224fb3c22495a0aba755e892b651547c6b63926324a99271f90c6d171253651f33e3743))))))
(br 100
(br 68 (k 6 10 0x1032ec9193e5e89f2f636364b14a6066dc9ca5176518991f58e90834a14751f5164f8995e9b6ff129819b71d) (br 62 (k 5 9 0x27cdb31c428eaa918e548d49ec8440d764958e4ea946ca3e619ec2a636cf) (br 38 (k 5 9 0x8ec8c51428ea590a2b688d144e3151ec5e93ecf) (br 32 (k 5 8 0xb12a4692646d9d4bd1526d98ea518e6d94a364a533d7a71) (br 26 (k 6 10 0x9d154b1174691d420d5263a3a6da94bd121189628d0cf468aa2e8ea5894a45509186a5548cf45d7a71) (br 20 (k 6 15 0x10a588ba4e97b23114429447b33c58a95150c72ee46619b616323454a581db431c9f4863648d7627e86619b73d2923657b25) (k 7 14 0x6ca3e852744e914511eccf2951517fc2a9a1d4a2565458a8f6678b12f6b62f692454679b2bd22a8538d542a484b1d218d9235d8c74851727e860e2a945d86295b73d0c714a3a93abb919231c4a5619b6162592f4a581db44694a33d7b25)))))))
(br 108 (k 7 15 0xd23a89ac337c890ce45867c44ea1ec6d33cd27d0f630e0a5bcea9507113606848819522dcda679cc5bbfc67a3cfa24a670ab33a126d0ce9f8a62397cdf33d2ab10ff8198612b03162a931e462dc8d4499e9d1466daba06b56c9545c0e9e4acdb09b23254256628ea2c37a3a53a0882a8a710b14147b38d5445a0c5f5242f99f6d0aa82a2a4d0f695619270b16764ea191e7124e959291b2acc336e12bd) (k 5 8 0x4aa5292952b124a30d5315020cff1547d32c71462125893a9127e36cf))))))
(br 95
(br 109
(br 94 (k 7 13 0xa93242952537ce24a9122b993150af2dcab8a98e6b152751868484499c23c8d44a8a7511e590ea1cc8595a54268572ac894a8be91578418eaaaa2a89134715488b2bd0963ac423c5f22523579310672455e5f2247b4a9273fc84a244d112955587123c4d262895496ed9) (br 108 (k 8 15 0x3ea34b70693e89f8da449f60a8a84547b398ae449f4eaa92ac0fa751b5155493ec908f3e861a4e7f9f4718a8228c79f9f4234b255a28398ae479f4ea92ac44749123645bfcc3549265b95630d093fd62851824247d4490a5b956127092ac17c713fc7949abc8f58b541fe95cc53f48d5e3d8c315636a0a3d9a42829151c716060a8897424461b8a52889d48d549094f90930cff45c93a067fc542450930cbf232623547d31d2593a12207317f9b562212913fc3fd153a86f0de5648abca0a5282a124691722d09244ff58aec7fa4a84a7d8295) (br 106 (br 88 (k 6 12 0x13345c4c926528aac9c91cc70a0b2932948fcc8a54544e64f31b89995c4629084c485b6a82bb1d449cad2aaf0a6d1e468b927ad95b99c2427c8f288c1455321829953ceaff) (k 7 15 0x11d324892ac9f37c5254a4f87b48c84cc4a890998a42a5262ab27d328883693d1d5211b4fa9913d2ca129527c84aac3087db2a7aa8a95821823da4638a648d2da1a8823ea948918291a7d92bb13231a9598e9944479214c957ca4988997f9331e54a448ff49d922bdbf15)) (br 88 (br 96 (k 7 15 0x12b45ca3aeac2aaa8acc41ad8b4dd432532357a568bd14122751551508d2ac99244ea8a8b5253e97f4dd2b20d2a63c9ca2a4a949038a929144994a929444953a88b23c512ac9946bfc514833e8e248e4a46d2745cff4ac244cc5154d2f8da067f909a694d3aa2ea5) (k 6 13 0xc73e93e47c8c4f9233f0932f91e41a4a3a83e9b44191ea938882a5454484a93e8da4d14a5915e529fe89)) (k 8 15 0x894291aa2a4abb454225235d8855d545496522462aaf15648a7a46a2a07d1c51aab08b44921559d46d165764a48d15f150492acfa84aec594c893105959231511a8489915c731d4b2bb4a96e12abb4f5291ff154fb048da0664a124c90a48917494a0a427d2c24a9331f5172cb04388ab3fd83090e2908823e82ca12ff2ad82990b24aa457623abb448711645dcc73e92a24f332cb062aa515e7f99212b918f68523448ab6a29fe750752ca863ea951507d1c49f529a3635614252a1068e9d5152949546b05761553e9d48d45512a9)))))
(br 129
(br 93
(br 108 (k 6 12 0x8ab24c12c433d23305314f90ab90ae910b17f99a489729508966992609225ca8c3fcb933a360e2ff24516a90a29848b4c526889feab) (br 106 (br 92 (k 4 5 0x20aa7a649ea52a8c5ccfb124aa0b33) (k 7 15 0x1b49560a42305218da0a7d11533e42294cd22aff6096466a8a7f94a3e984a89a4bf86a24652a64d6264aa506367111a4ac4424d0e3488d20c9f28dfe1492558228a7d9a52a228908b27c8d265fe8e9460614fa248d264936688d5794a2949927ce20a79f46cfac92a212aa1d3d5e4dd237f8a550e4eb1)) (br 96 (k 6 12 0x2c2b923691cc4949565ca3b2723a445734f0af244ab27ca52187d3792a47505b091b26eff2cb341647d46d299399a8e8895543522a45964459f5fec9) (k 7 15 0xfa4a8e227d4f989334ae2a4dd2946c9f28e466782ca554a9912a31e42388ff4a4c7a884398a24b6a4a28ece2bc6728eaaa187fe145799b5514b6d2c8a5234891a8519648ab1d612084750c349465799a5926848a8c9315e9927c8da4aa186aa53884493a52d6d3333cfac92aa5056b8daa41c68a488ada9523455fe93ac447511919059899e29499aab230ce4cb3d92b9))))
(br 85
(k 7 13 0x1152948ea4e5c94acf0c15794a5c8cf8eb542c5156f98ebd1229e93f46d5f11dbbac3432ab676792b8ab346193f33cc14c6d624526889fe1b4cf4c4c15c810c858eb1e49a22912e5313fd1222a4495c3aa4d3333d2ad9)
(br 149 (k 8 15 0xcda463189f35ca457163831627f0b93fe529d2526a9316f99b3316e3e88923d9a489722f4d54a8ff49cb918d6230447a668b4f83353111e8dbfd169f2e4b135b64a7a0a4159a52a63151be6cd23359318a8335ae6627eafa7caf13e4a9525b8ff49d628ae0c6ca622be2b33459cc99a3614a57ccdaa474ff4c6528a9294558e266af2dc92a66a8a7ca54559a12244c75313fccd254b91fe5cac5b293129589524cd15649726681fd334591aa92dcb923c9325456cb724e4647a75b2c3) (br 141 (k 7 14 0xc92c4cf1926699f5d5aca6b265299e988abd8cc9ad8c94c66f4113eb8993250934faaa2bcb93fd926b0d933e4a33d314de827319e33d223651524ccf4dd3e3fd27364cf64a8c5195e22aadbfd276486b24d9a3fd256c8afdfd9e8b11517db22b6c5a459e48ca545592c3) (br 69 (br 181 (k 5 10 0x22ed94cc335465ba4e4396257b54679aa9e93945d338e8cf325869d1b29ea4eff) (br 205 (k 5 8 0xd9324cd35493a6e9333d330df3651e192c349d3a2bdaa4dcd933527355ff5b) (br 213 (k 6 12 0x475632c69568c274d59f9fe8bac6afa4f7f267670ff1f592b1cdc3651e192c349d3a126af6a8b74c4af23d3749dff5b) (br 221 (k 5 8 0x15b8ea6257cfcb1ab737064d6d9f2729e9b88319dbf45eb733) (k 7 15 0xc360d573fc8354d2345c4b11dc8a92474934ad3c274d59f91d8ba4f7f07f4cd671f59337192669aa1f4475553149d8c5495e304d9478a32bc57ac5aa0c948c74871b2219be0ced937c992fa2a64b0d3a2f495264d5304cd1b266aa4af1933749dff5b12d4c67e23b3f2636391a4e998939fec958e6e162609b28f16e58b5416e64a463a439869d29e4c66e93bfeb7cb))))) (k 7 13 0x1ab3306f4f9221aa6f21546d9192b1146cf1336a8d94e89f5c85cb653d33efe930d92c4a533d7ac314a939fe53d2545cdf258c9556a62e4d53fed62dcb923a95498b92dca92c4c61fe5ca74930933698e5eabc67a942f6725154f3fd92b1359392e49116d2f63a9c9922e523271338ea7264d3c5e98eaf14a1929d23d222255e5c92d46054b3c954e9fe13a7faf4d6d9272b1ac41adb26fae4cd325875b))))))
(br 97
(br 100 (k 6 13 0x11b13f56e37232f9334ad1f52a2a3d8824549a2c4e2a907d41a4a0b142aa4be3d9414862a153231ece28b) (k 8 15 0x23d2991ac413248cac9591a74255631508b50c4cc6d3a8483a94a7117d52cf0ff346aa9f55205922d062688b2f85f38aa50a0df2be5723524cf4e858cac4ae367f97c7b33d494a92b27295c8e2e0eca9274a352448d3a7f97c515554945f918f624f1b67985556627107b48e4e253236faba54a2a4d122988be46d9e1223aaacf6955eb6458895a7f234e828e4628cf62faf44287b82aa4244833da55b217a3b9531b67ae4254cf4ca2e5ea1223715246287478db3d5210a5bcac2fa2ea48822691138aa4388ff5191e57956bd2225e8bd4447545d4657a55b2cd))
(br 85
(k 7 13 0x14347c6794b172a41f4fe4fd166388ead76350dbe446662664cb2aa0b545ca22df0df8f8b95da2acd24a5791131dbed9938be97466a4d1118ea58b858c935da52cd049d8d16d97fcac6085e982af2945e93e5dc248497ab96a94112a63a4c2639127d3260972bb6693122a3d913412e49f9119895f3328a93c94225315e98f096c94312766a12589726c896a967c5f4859f1b)
(br 93
(br 149 (k 8 15 0x13e4aa9418c9f4ca46ff0b24c5324692aaf47511099445fe8ea241aa4a3e8a95791247ca5445238e88354c631524f98f237f8aad6e4e49e2ac9126123a7a2e99b553e1238fa647d45d2a15e3bb55be5348fc8d5b63952b91222691a388fa2a49f5288b579298e9237f8529bd41264295323ea55170a8a95278b9dca2a628e8fa8b6ab0411a9f2157227c8b4889f2e4914a91d08525646ff2e55212258a4c82aa4d51626a8d549a555ed91311fd233046d8f891c7c7d4c58e252435851f254590e688a8e49917a1d3488da45ccc51511551eae47ec68ec8d3e3048ba4ac92248d8ae1fc44a369363a654a236990fa2c8992250a952955ecd) (br 141 (k 7 14 0xc9424b936425445295255345292b4129b05172771328b6689f1234c93ea0bfc27d3299cc44f9163bc2448dfeb109f99ae5aa2649d163a3a467fa7c84aa5932128210993a8c5051291a953228d4514691bfc92c9c5293b096491554927425624a511415090fa84b25255c8a4a434128288a24b128648e42b8a93096a909495b2c7) (br 145 (br 144 (k 6 12 0x3f5754768cbf94f5fcb9a3abb5503ba3aba68ece475e44cd15ae97f2e537a39f412a63a0dab310e64e93e5c8ee6b12753cafa39575ad7ba8a7b43) (k 7 15 0x28c2c6c9cfa4e6aa9422ec9528cd0e23ea95324e898a651106d0c6a238a22c95c8932756259d176a8a36cb1c45cc14e95e8b06aa12995293a58899425255c8b16c884ae49d2c4c737c1fa86d515ed98ba54d195753d2735927a19430ed8e9f1b23662e5c982a9)) (k 6 10 0xcf4c686334c99b8cd37c97b54c98fc8464895444cd274d51524fb25822b6939dc9f09f9ba8aadb34d5529b71fd5767ca1c9d9f17))))
(br 153 (k 6 11 0x45caf49c2f517399ec22e6b5e92a54d6c579212f5aa354761f51d4ea2c5e844b34b9424a39726a9933f19a649aa5ca63210a52e4a6848debd398d5364bd325631b86caf55f1b) (br 161 (k 5 7 0x1b267af5211176ca3e7b0d75b2424965226466c263e495b249d454c59f1b) (br 141 (k 7 15 0x425231926a973271927322a13ecd15c8f23e37a127354d9e3f8cf23d925c93f2e5b2a90718a9096c8a0b659a6a8a0c9c734259ebd1aa4263e2153a2262a3fc64c25256c894b2526c70cd4c449a7a98bfc738f873109c5c8d3154d9f21) (k 6 11 0x8b9ff1f13a7f88fb1ca913a3faf48ac84cfc5a2c6c9262bccf459211268f99e8bc5dec3651559c892758ea988fd8d278bd6c2e46c93a67af6d64584597b1533e4222cdf49e2e45eb66b)))))))))
(br 143
(br 93
(br 47
(br 99 (k 4 6 0x5750937c2950e588a590b2458e468da12cd) (br 84 (k 4 7 0x1bd5d1ab091f4c337c99a56d9) (br 79 (k 4 9 0x53d331054c9aa609b248d92378c1336672b) (k 6 15 0x1b532429624992ed53240c73b46c82ccdaa66846d32d5575331236ab7cd330c4cb0450d231cc91a1c7f2ad3299b365626684b54c333ccda989937d21a4a549d))))
(br 53
(k 7 13 0x439625291a67b54c906fced1b4cdaa6684389e3b92ed530cd907f4c92ecd95a546a99250c739592b364c99999e91a7c4a8f634d4ab499e132ac99a95918a32ac99274c628695a675134d2d274da48cdf30cd333cc9408a7b0f234ad334fc5c3fc9099ec99d90945d9a30e5642636c7)
(br 35
(k 6 12 0x6fa66d5132cd067ccd3b34cd0c8cee19e5593a77318c9354cd364db1722e9f18290aa448d434851b6499ac7)
(br 29 (k 7 13 0x1336683389e3f9a69930cdf95a5448daa5291a4ac49b4d7d4ac5c33532215264b93a51b1c90982619be63aa41f45a55bb1c5cc313a61b7e560ce6fb3c54d6d3199863c253330e362fb1754d671249f2a458cae462ac93275a677) (br 23 (br 59 (br 99 (k 3 4 0x2133b46ccd) (k 5 15 0x4bd594f4874154a4e96266c5d490f68da7ca32a4277091bcd34acdf45daa6699321)) (k 6 11 0x8db54c337d693246a99a1aa3f9a69930cdf95a544cd236a986699be2c5b264c5c45daa45d82619bea92463252d979be51a36c7)) (br 17 (k 7 15 0x28caea949998635451b04cd8b851b6498a2255946cd33cdfaea54999866f8559de2f49123246c130cd333cc98ba044167661a6635433d32cd4a8d530cc940c8445daa6f99e6191711490c247d30d82a9065514a564833d2aa2a0a9945d9ac7242b9a6691a569f) (br 11 (k 7 12 0xa19a699a47172549f2a48da46c709334d6b3e86324cd348e2e61a666fcac4f95263dcc334c337c999866fcad2a1a74d5a437c8c9190e9537c5ed339d9866fb3e2e19a9928c9d6390f37cc331c87b055283) (br 59 (k 6 14 0x12334c97caea2c9864cac99a572334ece043528b191b5452b2676274922aca366c5ca1a569f1aa87a564ad82a90a19a7091f51737daa2559a45c8164c8491a5633d234ad928d99ac7) (k 7 15 0x9ccc4c132418d4f6a99a19a7d246609336a9a63fa64c337e56951aa0ce3f89e96b552a6f8d96993b53d9e6185528cab2948d0ce30a546d609931706f1fd4d4c5236a9096098648cc36faa419455215922869928d1b4259ac7)))))))))
(br 105
(br 99 (k 7 12 0x4151d32440b048789d10a4a96e49ac50621f1b28c7b48c9625c8f28c65274a564b0c2549d2f50687893339452959220d0f19ca2b251e9908ea5447a967614a9c96c7bad8a9d6cd68dc244ec4b54d06958d717) (br 139 (k 6 13 0xbd419863192a50c4b3b8c5a0c913da5c6b06737ccd59d2f4bcac95a4c23a4e8ee7607e258f73b418d6a318b30d3358d3b8e87795840af46325522ab) (br 94 (br 85 (k 4 7 0x12110a5192a4491edf122c3) (br 81 (k 5 7 0x11b23c8daf6669ac20c4b3892290a7420c76258d6b1) (br 91 (k 4 8 0xec4b46c7b1324792a6b2946fa74d9) (k 6 15 0x9d364b10830b1364ce419ccc31d895906b12749620c37a249d8d8f64cc4be56adb7d093584ce561dac46fa746fded5b0b16fa126b2fa5c25cf68db3c6aa8a8292a529126c84ca66833249137d3a8f)))) (k 5 8 0x5899ed52aca51aab1aaa5599a48899274a515647926d50b16195699b6424c8323d3255b365695))))
(br 85 (k 6 12 0x33d3e54b344cd094f952d52f484b642a49325533669828b97a27e5492acd6f84c4e641a66df45db32b082af4a945db217d626099ec3) (k 8 15 0x2765ecfc9f9ad5356c1633f5e86b12c7b20e2edf1061fe833d909264df45e764ecbd47b1c485aa5497a6c992193091069963c6c484914e8961229d9584ea0d0f8d812dbe9d28ca53584b1ad1b5887b56c4b1ad1b6784ba944bd059590f20e768db1c5556297a0a52946bd12287906a923a95c5db205f1ae564b12a499523291a35a0c2a5068ea7499a36cf18e95c3c9112a5193a8bb65820a54fe36296562c6b65555d91b1c429623ea0592c3))))
(br 149
(br 71
(k 7 11 0x334c14ccd5364df0b12957a294792744193a950e22049d52a62b16c891a66b14a410a4aa5d62d96f84a562c74cc6320592c31612148b987051be30a4a8bb352f6c866b6526334214956c9aa66a5c8958aac19a992ac63a26524e882c0d0f4bdb2d3)
(br 59
(br 62 (k 5 10 0x1826a99abb37c51d335da7c63adc2dcb16c992c31764ba666cb4c2c59a619aaab) (br 152 (k 4 7 0x12f6c9a6c3176df28e991565d986699bf33) (k 7 15 0x4a5332ca99dd499b3469c15214bc324d5095a1b7c9d5d98e5b84ccbb6fa1f8b698d92ecbd304d3355562c5865d5054bd2119a97a43250936a86d429342ed9a90997821926a9436f93abb0de6fb1c5d97a609aaab2dcc58b7a7aee8eb4c58b0f5e6b1864ecc337d76a3a66246bb40cdf31cb71be2de9ed330cd7671862c6a2b289da396551db23066755)))
(br 47
(br 53 (br 93 (k 5 10 0x6d0c99095e5895648a044cd056a9824e8911f5336692364a7c619be3650a37cd330d629519ac7) (br 97 (k 2 2 0x36493) (br 85 (k 4 5 0xd5334c124c92a2e255bed9) (k 5 15 0x4b8feb136646819022c52a528954e90e5b98ed30d34a9025b93e93)))) (k 7 14 0x19abb19ad94cc2ed624e8b1416ca2c4bb94975414df335b2242c128a8ecfe661bebb2bc9f24cab34d123653320a97a43251b299d5423432a28ba662c4bb4a5474cc58a244298e11a1e2c414cd6c96217632d35232767fa24378b11a8468767054aed032ae8e152bb24d032ac81d0e52242c11a73f998b118e58d9eb67d1564998633576588a52f4ab60c6393eb1335b331))
(br 41
(br 53 (k 6 15 0x2545e85ec8e5299a2e972dcc712e5bb6425521304cd37cc94f89f4098ebb12a639eca3a526c98e32457d7498ab74f1b3254cd77030a53fc815d9176caac43b0c6498e5598693) (k 6 11 0xbb51d333642edbe4c8d343e662ed2330cd3a7cc5371622ecb119ad998d9c34e665952919ad94cc6998e4f9566186f31d762ec23671ad0c5d8ab20abb9492329562294b11e44b94b05335b27d))
(br 29
(br 53 (br 179 (br 97 (k 1 1 0xab) (k 5 15 0x311551b2bdaa60895668af6c9be63aec7b2dc6caac25d3f294c1a2a62bb8c72de9ed3)) (k 7 12 0x1a661927512744bd17a8aec97abe4f9264ed1c61a4698ca498983330ff4eebe87a5e43d2fe0881a46bb1ec49aacc334f5e1b26698ebb24d0334cc3988bc8b891a7cc75d881498c737cd934c91aee0612ad921cc92f5874f1a630e8e1a66193f4d3057660cbb0b1a8a0a60d9437ea2d918729a18bb24d514a461b66637f)) (k 7 12 0x3053329a9fa674f0c32ecd9a89971fd832ee525356948e8e998d340cc14cd3f48e9f430cd6c9629983fe5d8325291aed474cc6197658d4f998468767091aee8e51c9330cbb2ac55976a7d0e524fe662c458d9c58dfd4fad9f41bed353e5255986354c733576334c730d620c4c118461a66b1335b331))
(br 23
(br 152 (k 5 9 0x94903a3b4ca3aac9330c37d296a98e66986bb12733186999be2472230cdf588df66a5ed9) (k 7 15 0x10a58ca5474cc6f9326193a49861c15754bd516c86fc0cd330e5224263b4c9f2ae8e41521999ac4a4a51aa6f9835b4cd76364c96193369956324cd15f0337c972f499a7cc72dc7f99a60aac6c99263b0c4bcdf2de9e4fca53068ad335d9c1ac7d699862c5053348192fb2aa26b6c88198e31cd75b14591939ad983515d8c14fe6755))
(br 17
(k 8 15 0x1b243d77434cc6ca67551be5d9b3310de1873125d2329562266c340cbb4e8b08865898ebb34cab4485bac4619bec71beb767156699864993a22f51634c75d8df4be8e45cc394887cc4c19981fe9958917b09be63aecb71826caac878d99898e66b4c408a56397ac3b39ac60cd6a394730e521a6619ad762a6918df5d98622f45699aece534a548c9da8aa3aecb3aa297b06a3b6455a2e61ca6861b35d1a65db7cc398dfc2952358aee638b089f589be63aecb7162ab34ecf37)
(br 53 (br 97 (k 4 6 0x18e4092ad90c6c910ebd) (br 85 (k 6 10 0x5db54cd3049336435562223176cd9c669a65dacaad926334c19484092adf45db37f182699aa4c9be8b8fb37) (br 73 (k 4 5 0xd5252c706f4a91763902d3) (br 105 (br 99 (k 1 1 0x117) (br 91 (k 2 2 0x274d9) (k 6 15 0x244950bd2bc4fcb8b14a8fe975955b06f8debd2648125563474cca50975ea3a4aa744bb642952a43e06bb))) (k 6 15 0xaf15e3f92954533266d5324d937d3e4ce2e3346f932b145c853685793e46b54d93250222e57b54cd37c851beb14aaec2b6c9335768db1cb7))))) (k 8 15 0xc3176df20b331626cd9c6f9861d53c699be378589b3514a62e51d86998c3176df988b11624a99abb34d03a78c337d174cc5da4669a074f267c71868b9be98dff169b837a954d305231a64f956890c75d93a6c8c335562111be3798731b38d46c8c345d3309d594a95d986819b299d3c6a0cd5d905335b22acc3588d6cf5520a3649d176259a661956b1a38df30cab2ee521b3313053f53d37998d918e5b8c7619a655d9c58d56b67d)))))))))
(br 71 (k 8 15 0x57c5e864c9436fc0d330cf2be867b19e932466387b818d6d309ea0e2e979221ac976489ec5cc791a1e31c91324f625b0c17b4357583638c757521698c927ca949a0633c8799ec7485871b17a6c812adf98b64d52946cb049da4ecf81852b6477254c1484cf619034750f69aac55aa68b947818a9b0c6190f69912ab2369ba7697a3a192c346e4e34e1ec72a41ed8655c5c639be37d4637da703a1d6c87a66699fe64ca55a60619e6c93a578d9275463dc0c40d9e879be949626490345cb76cb0c91a42819b240d334bd9ed39d84ed6294b1c952a51718e5799f031ec33e06932669db0c54e467f8cf81b4eb74f) (br 155 (br 53 (k 6 12 0x13d33ed6adc8c5ad5b91a4f334eca39931b13f24636ab15362cd315f434ce2e2666fa466999e66c5d2a4f98ebb1568d94f26517182889fe98e35762ed294cd922634f4ccdfa39674c67303) (br 152 (k 4 8 0x15d63aa61aabb34e432349c999bf032671b) (k 8 15 0xbb5ac5d9a73b46c67aac9da3773176182bb819578b033cdf8baee667fa36818bb698bb47557670d98195263a3640c9f54d1748646698a927d4a9f95627d9e0cf99aec5dac73b162558c75dc6cacac6a2a7703206ff2363d8c745d76265174ce0723b382ecab8b9473b49c45d77331771b27e52983032363d92723c5a0c1fc9f4bd766f99e69956305034fca51ed2313ecf4183664a8b9bf03084c5d2140d773325e7fb4c579b2998de9f99f1b48c4645cc74bc5d95e6fc0cd33fcaea671b48c6a2ac639634ed058baec4fcc192a2e999bf0323893aecd32ac40cc75d956365338da468329893a06bb2acd317697a465e9fe8b93337e0669a0cbf43))) (br 93 (k 7 13 0x2948d2c491214d3274938af12e919f46d2342a8cf609b2a58ba0416242a12d98b9096099a21317a4a543b9023548d1b4772192a334d558d4f24a4cb4d99245624cd4f29f17b095b2953142c0c8b9b248582619bea910a5492e518851acb128d920f627aae992c59ac7) (br 145 (k 4 8 0xbd48517236adb1c4fdb264b0cdf276adb3c93) (br 141 (k 5 15 0x57af5a666992b10d34257a9d3649f2a46cb1c9319a425256caac5ea4264b0c5564b03) (k 7 14 0x12f43c53d9e57c0c27d612c59e2c55e2d9876b0af30cf73318e6f85337d5e1ac5b0b63dbfd875b12545d8e24aa7a2ecf4c53e4951757865d9ebf8ef2728f0f61cec4c55b639bea30a96c99e30438a426095ecf13d8ba4ad904367b7e06ab0af2527b37e0699a5e595332529999e33f364a7167b8b9fe15f031b29ec5e7643c7fcbd3b4cc4b95e6fc0eb6d3))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, false), (155, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 0 := hmem (156, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, true), (140, false), (143, false), (152, false), (155, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 153 = 1 := hmem (153, 1) (by decide)
        simp [hcell]
      · have hcell : c 156 = 1 := hmem (156, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, true), (128, false), (134, false), (125, false), (131, false), (110, false), (107, false), (101, false), (140, true), (98, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
