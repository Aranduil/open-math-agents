import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Decision-tree cube split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` into 3 balanced leaves (p = 116). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-- Leaf 1 of decision-tree split for p = 116. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 1), (148, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 2 of decision-tree split for p = 116. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 1), (152, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf 3 of decision-tree split for p = 116. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 116 ≤ p → p ≤ 116 →
    (∃ F ∈ ([
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 1), (148, 1)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 0)],
      [(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 1), (152, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
  have hb8 : c 129 = 0 := hmem (129, 0) (by decide)
  have hb9 : c 97 = 1 := hmem (97, 1) (by decide)
  have hb10 : c 106 = 1 := hmem (106, 1) (by decide)
  have hb11 : c 109 = 0 := hmem (109, 0) (by decide)
  rcases two (c 107) with hw107_0 | hw107_0
  ·
    rcases two (c 146) with hw146_1 | hw146_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw146_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 148) with hw148_2 | hw148_2
      ·
        exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 1), (148, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw146_1, hw148_2]⟩ hp hq hsym hr hb
      ·
        exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 0), (146, 1), (148, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw146_1, hw148_2]⟩ hp hq hsym hr hb
  ·
    rcases two (c 132) with hw132_1 | hw132_1
    ·
      exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1]⟩ hp hq hsym hr hb
    ·
      rcases two (c 137) with hw137_2 | hw137_2
      ·
        exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2]⟩ hp hq hsym hr hb
      ·
        rcases two (c 147) with hw147_3 | hw147_3
        ·
          exact h1 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2, hw147_3]⟩ hp hq hsym hr hb
        ·
          rcases two (c 112) with hw112_4 | hw112_4
          ·
            exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2, hw147_3, hw112_4]⟩ hp hq hsym hr hb
          ·
            rcases two (c 92) with hw92_5 | hw92_5
            ·
              exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2, hw147_3, hw112_4, hw92_5]⟩ hp hq hsym hr hb
            ·
              rcases two (c 152) with hw152_6 | hw152_6
              ·
                exact h3 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 1), (152, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2, hw147_3, hw112_4, hw92_5, hw152_6]⟩ hp hq hsym hr hb
              ·
                exact h2 c p hlo hhi ⟨[(117, 1), (118, 1), (119, 1), (115, 1), (124, 1), (114, 1), (125, 1), (127, 1), (129, 0), (97, 1), (106, 1), (109, 0), (107, 1), (132, 1), (137, 1), (147, 1), (112, 1), (92, 1), (152, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw107_0, hw132_1, hw137_2, hw147_3, hw112_4, hw92_5, hw152_6]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
    ClosedState 116 238 (0x2000100081400000000000000000000000000, 0x5c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x8000100081400000000000000000000000000, 0x200005c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x900081000000000000000000000000000, 0x5c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x4000100081000000000000000000000000000, 0x1085c760601000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 83
(br 135
(k 6 10 0x62abca1a6a5bc24b90ff13e7a20e5b9a47f9080ba0eaf20f093fd2a21270abc9584635ae6ff97aec931c24a8e1458a5d0cc52dd6713)
(br 153
(br 125 (k 5 9 0x97212989c22fe76398bd7fa8c459b69f95d9dadf572127f9b72f) (br 109 (k 5 12 0x2329aabc2f4994eecf3f0b39da7c5e9332f25f9715ebf1462e57aa69334f4dc53d471f) (br 89 (k 6 15 0xa32327b14ecea3aaeaf17c4655f8f09528d76458a3485599d8b7c5cfc8cb165ed9b62d6bb1cbc9f11752d2157b1e9793f0717645cdc4d546a5a5f1f) (k 6 13 0x59d1fbd9ec2bece9f9fe4fe9e8fced4b15e3e97a8b1c245a331717a6495e9513226b0927a8ea6a5514690a5f3f2bd7a4851929e83cbcbf4588d4645ecd52a4653e47d974dd07255198baec93))))
(br 132
(br 93 (br 165 (k 5 10 0x2cd1f65c9adfd4f05c8fa9e599ec59cbd070e18695aae8bd264e18ea9b43) (k 8 15 0x13628cb75fd079daa6a19fc2a36754dfea1b6627cbca19fe83a6e5a55197abc3da0e2fe83e5d7d909436d9075f8af2429b3fe5f6f12f579432dd074bedf932de598af53db64bd074a9478714fa18ff1fea1d9d4629295ac8a32dc2fd0db616e5f526421ed7e50c252cd152fc5fa6cff97cfc53d1fa6935bf9354dd31ba88faeaa3c98a6aeb7323eb33d84c57adb5b89926d3147c90a7f732324caa270ace5e2f5172ce0f63)) (br 87 (k 5 9 0xd62d9193d8911f5164aa8c45a2a51a7e9b2869aaa28c935545195f972db20e70a6a36e32b3) (br 159 (k 7 14 0x5b992db2cc2a8bd53565554419330d4750a254709b69aa8661066ba16a5c96685a584b53c41cec9e08d5e95b198aa8c0fa41af45e972649dd2145c955191950d661362f86a598fabd6da5c256762dcc92fd436d8a1b6d06458db4d8b92d5f67f) (k 7 15 0xdb12e6497222d6689d2c255fe5f99e1367dcbd1f3fccf4b8fb36d4b2977912a413f94f4bd43278ff47ccf36c67a5ca193f2636c5e95a6496a7099e59d2cfbc38ff4bc6d906bc895209fc9793ef6255175e4104fec392a8c8df7f63cc3a334f1f6a5cbccf082bba9e378fb52e5e6789c2557e6d94b36e5e2b4b567e4eaea3))))
(br 138 (k 7 14 0x45d2c2fcdbb1b3222cdbc38e1476eabb07daf50d45cdb0d248a2ec622f32386eaa31b658d7753c9b4ec5fbfd76041b18b6bd4851736c70acc1f5024693264943992ae2da228b519544ed364698a475229a89aced4a8ca9e28c9b24c5186e2fa76b370841936c5ae6a7a8cfb7fcfc485764996617ebb24c48a8c89b6cb32866a434b33171233c5ae7eabcec28d7b4f3fe3228c1ad46bd2cdc2af) (br 159 (k 6 11 0x2328f9638bb8429adb8ca2ea584ec657f3b3fc2eccf2be9e14faa96abd1369933e3a0fa5c9374d2f5654351d9d87b2dd2f0f6a7a6ea31469b24dff21) (br 165 (k 6 9 0x2c69dc5d110b39aaab134bc25ebb28cb3a8897aecb344d8a59d4f2d7139a91d23a8ba9e89abc36d4f45d5e552768721) (k 8 15 0x22698b6d1145c5ac8b26cdbbea5e22c847f972308e613aa4aea4caf4b345cdb9c9192764d9b7353146dd748ba56599356dce55e4bd8c4d8db3fe725bc9326cdb25d3957d44a88864595e9793b8c911c38db44517b196312e2790ca1a76254b3b5937256ba8ba9eaf0a52555e2789b3fb568b2762787fb19179314a50d2f57883bfc4aabc9ea951d45dbe42bb2c6709676452f8ca22898a34ec9b36c7f25c57aec2aa5aaf49933ca8cee3ab295186de45c94a89e4c5d9b689cae4357)))))))
(br 92
(br 109 (br 139 (k 4 6 0x1fc5f95f1915e8d50cc5) (k 7 15 0x27f0948457ccd030fa43d03869094c64a25f094cd038e9d4a7848872abee428e849aa8ea1e24ab884aed061247cfb999094ce429cd349fa06a0a7229abeee4328c23ee248129b4184881d5caf52d3f4e64a2bd4f2fe6617f034fd337dcec5ba4a3f899a447d2355e2bd0f4a95a2bd6647c42accfb2129c9dd46bd)) (br 89 (k 8 14 0x9527c5b84dd75a517a67a146d136b59399c4d92a45ccf0dcf227cda5ac0c428aea1a3e9e52a40d275093e4d89f2249b5a9cc8b839708c54f92f4856e0d6672433f4257a49a5c42903465214f8854d83ca052e534e1498972324d99d094aaec90a4e4f5199987da6c5b9376312c7dc9d3b50e7e29b57504baa3a99af65e18c8ec9c9dadd194f9194e42dd128ccce3ea307d1e52e4d87d49893208938991914c9b5189ea1a958f45e8fa50d745057a86dd43a9b52aaf) (br 93 (k 7 11 0x146408db1710245cfb93a42878db0d14a4997e4895a4ece14d8bf51c0c4f493c5d0d4aeb6908fb41cfe26d273142fa0ecf26f3b45e064853d8ca7c7da1249490d34c621290d347e425278b92149d9e2146d0da429f67695) (k 7 15 0x4e5171c25ea2f2743c0bf5e92b09494b54dc2c90a5e9b9362125aa6c935f8bf1cd0767c0c4fd2149d335ea1a4fa0640d171063f8d23a95abd27c45c7727cde56c9f464c25a9ec40942319264f92a3521a8b96a89085a149b2457a4f90d7e136bd435172549f57a8c81873117b1a172714649cccc18863f92651c0d7efb))))
(br 80
(br 149 (k 6 10 0x2bac71313fd8f392ba9cabd4b2733f27e232b35792e7dc542bdb644d670f0b71cd0d8ea9e5f91d4893b1ad364ec67ad49b31cc52ddc303) (br 201 (br 87 (k 5 13 0x18e4aa8c8301d4813e932a32fc79639169b27c5fa865ba1e89b6d07) (br 91 (k 4 8 0x44ce140eba7d13b519b74f1b7331368193eb5) (br 90 (k 2 3 0x7f9c2bf) (k 6 15 0xa322c9f24431dc293a3a7fa1648527898c722d2127d3644db649e06bf09b5fb3c4752144d3149d367f8fac9063bec93c2d035f91d44db6c50ad6399ea5)))) (br 188 (k 7 12 0x2bc8389b465439d9f4910ad9da944fd6663a2e53555576068787d2362ae118e9093eff26ab2aba87a2b1321e5267290cc45189933c6157497578cf638db4852f495414d60653c26d7f039f88cacd4f2ba81afd1f9997b314e14d62b1d) (br 58 (k 7 15 0x36d4b4851349c2ea979b70316b2124f154da671d12149d373110316b214563a98831c3390a6c959388799c43276267d16683906898b320e162ccf62429ca2ab307d5184a5f8f292b1c9f4d8a1cc51d6dabc3ed8e475024a93eff13f475254550d599133ee2e2ccad434b7316064a90b20c9b63b844f92a6d86dafd8e6790d2358a254db27d5e91) (k 8 14 0x2669389327d8e49e06bf093afcc74d8fa8b8e6c917e4b9b639b147099eb513950445a77151edc222d0f898e64547b4dacc7f9039d9c2b7166899134d8cf859b6af1158ea627f8b31229f1667b2627d8fa5ba343ea06762ccbf314c72dc8d708e1474af26c654549167913234c98b857c74914c513052c0d334563a31551989ff4d17e5796e2dd665acec4e48123616a8a32cf45c6bd9959a2e53559435178a88aacd179c8b531cc52de0687b841bad)))))
(br 95
(br 87
(br 147 (k 6 12 0x9b42c486aa9aa7e86a626392aa313b5a8c209d324a89b42d262d4c93144e44e89ab69924cf6b345c59a2ebb) (br 138 (k 5 9 0x1c5b659af53b45c5196a2f566e112145d7659b144698a3c95b19) (br 156 (k 5 10 0x117494ad274991c289a62629fc5314785ace88d6c70a9b2f17a5693b19) (k 7 15 0x5a44bea2c49c253c932ccbb0877f44e6a85d2cc72265d9b68688d44e6b6f13124d475bd3539935aea9644f2757262598b31cd1622c99244d649863d7535859764650b6dcccb5a766da165d859d74a31666da16612cea7d2c3dad697aee133f1466b52b9e8469a459946954649e28cdb24ce6296951fd35464c53094d45c85a657721))))
(br 127
(k 7 11 0x39a164dc8486a4215c6b24eaf094e426ce14d5464e6174b26aa0a5e9ca968a89f90b1c277352dce1518bd4753531e173306b435313ed464e61727099254c52b58e4d53e1364fa64c52d64224293cbc48a4e9586a56bb)
(br 112
(k 7 14 0x6386d4bd7645acc3a90aa309359a2eb5117458ee40a34912dc5996ec502aa04691d423612188aa33a7e5910a4d905461c56a16aa322c712252759af41668bc25762728ba59172f4b328e7e2ccbd998a32f449ace4ead11622c5e91b0951842a66a39f8a34c8a34d87f56886a6aa34f49ea6448ab64e95)
(br 132
(br 57
(br 201 (k 4 8 0x1f63d936a32dcbb2d41ed2a9f) (br 214 (k 5 7 0xbd3249d244649c44ccf6279225ea541ea325e89f24d6a5349145cbd4e89d2059241) (br 32 (br 90 (k 2 3 0x9b27c93) (br 100 (k 1 1 0x9d) (br 78 (k 4 10 0x16e419264da963fa4e451f6499366d8dc29) (k 5 15 0x27e770d1b5175340f6678a217a8d0d1950a638da4492a4893ebd)))) (k 5 10 0x14d4eca6a5e92a6698d458917a9d99e8bcd45e8bd4cd2b1909b81946b7))))
(br 52 (k 7 11 0x46922234bd4aa8cc9048902a35e926b706d4352a224955eacc448bb4a91a534cf49ab4599461f659af357a694d47525c19224d51d57444883252557a8ba7438a4e0954da8c9d2b47113a56c2d27c99212550d2f48299) (br 47 (k 5 10 0x81a4e898f65d926ad1f6939269d2dc2ec361fc6731d3a2eccf4196e9b) (br 42 (k 6 10 0xbd24c992dc9f08293a742de1a275f68f8a697a4ea8cfb17a3693b2733c829b14b4ccc749ca643493bed678188fa6d512dc498ef2797a3393) (br 37 (k 5 9 0x11aad24c5e9029511a49a7446a7c40912488a24e96a204910fe895e99e9b) (br 32 (k 5 10 0x42c711fcb709516aa697a4d275462f51f1b49d7d831a765e86c5aadc9d9399e9b) (k 8 15 0x49d1317663b424e96e41a3e9b0b79da4e898952d491274429024892a204c72caf4cf4deb45ba26858939384aa06a30ce4fa968b24ec71325a92abb4de4c3f96e85a262d49d244951228ad3440922bd33d377912a5a859204651bd7a368bd4e8892d4713249dd6871bc864459066d976499324f96e22c2de066709d244cf2731c3292645906408d6bb1fd362327689a4e5b8b44f96e2f49933cc1a2a488595e99fad1766391f1ad467d8939399f9312a48a9a2557a67de53637)))))))
(br 137 (k 6 11 0xc74f42458f150c78ad5c4d62b4b0b553d3626c9d1a5aba598f2112a498791cc7f31c43166674d8b748b564f53b27) (br 142 (k 7 15 0x42d3505d24d5a4f9465bc0c4c9465bc545dc9c5d90713b251174f0c9459234114c6f2d499818998a8a893ab52664e9b093569325b93a13a458de5a933032ec5bc55274d97c519329389d20e27b514fe4a28e9e298de4cc0d274d9a44fa2a939765182764a1ad165ac0d1549d3673) (k 7 15 0x9f2dc85a6ea32742de3fa2cb510d50519aba979920eb7d8ca0a9e7dd445dcfe064fc8b6662a5ad5d53cb5908d0a6a9ca328aa7afb1229ed04576429ca828aa7a990aa4eaa2d493f27551acad64e9b16e2dd259993d1161c4c54c96b214d886a6d554f64f31)))))))
(br 98
(br 87 (br 137 (k 4 6 0x24293a6c4e94a45acc3aa4d17) (br 133 (k 3 4 0x49d390794aa3321) (k 6 15 0x4a97a534643cab411d24cd72f8aa7e9c8b390893178952cc8e1e5212544729cac4aa0c22d172cd1d90a1f070b33ca7e9392a53e429b))) (k 8 14 0x1fc992b42b53641b1c14a98a6db6972269309d4d8db2752ebd022d512755750d079da62a56da7c469314ecffa6a3a11649a0f2f52c4ce628eb6d5a13b8198e939e54b13245c8490a4e954d8db06298a553ebb2068594f4ce4213652aee5e2671d29e99a9499cc5b649e26b704da2b2f36d332ba99c863a0999793e9b93a621331d133274ed4a47c4c9372f11f3cd2c4cd2797a966b27e8fa4e957091f43e26b3))
(br 89
(br 137
(br 135 (k 4 5 0x4f50d277352972714ab7) (br 143 (k 3 4 0x18f154e54b) (br 151 (k 4 6 0xc755c9ac24a4b1626b095aeb64d5f727) (br 103 (k 5 8 0x13684a2ab1abd4b115518cea1b1c2bc791d54633a8727) (k 6 15 0x115424585575ac9cabb1c465354f642b4ac642ebaa59359ca2a08faf4de4eaf09ace55ea5a2a08e9babe4f8f2964849ace515578b50bdbeabc759396f7f27284a2a1ec9b42e4e5f)))))
(br 112
(br 74 (k 6 13 0x10352d3349c8b25e81a4e975fc5f05e99a173f232a0a4eaf13313d51b792e97a7ea5a4e1d52f17e06c7266a593363c7cc58e622e76b1a4ecf) (k 7 15 0x11913a4096a5694b6f33c4591549cb3a4e83d2d5e49cbe20f4b49d9e8f9aca8a7226c978184b1cc97a589712e662764e27497578732bd272788915e9b2949920482274ad294bb2f08b408fa5694a4e90d4c85da6c4b49d3b03c4d896b1a761f2ce9d8be7e2773f2784093244a6d6312c4493227c9e5e264b52b59e2b4a52749957a8c49884a4e8a8eb0d2d55d0e26d16a36a05324487d52893a06c72dd3a79))
(br 132
(br 74 (k 6 11 0x12728c8b214a6a2ecaa5c5292629ac91e5413a90b49d414ca2ec72161618ca164dd34fa9a91950535568ad2249b86aec49502a68c21674bd21349134d59434cd632545194d682bd) (br 109 (k 5 12 0x13a44a8c9b17a278be9fa5c8f97b0f2bc57aec9f17a3aa645ba9426d5142d32c9) (k 8 15 0x14a2d1925a98ccf13f55e864764e85a6442ece43e868fa0e21b9111cf243c6f33caf13a792094347d0727d2ca4a1aaba2aa0a6a296aba9ab2d249396ea1c35030ad25d7b35358bd204af1e4c92b4930f2a1aa29926a9d2085f132732bd2727cbc24f3750f06a585bceece18f4342cb729ac8aeb198f91fc78a51a51fbf9350a522cde2ba6d19136ad678a5a82aba2a52d0355cd62dccf42a6c9aa1b6312c8aa6b27978ad16e7d1cd3e08256a6a632fe23a6e9b42d1957a8ca6a2e5353b5b90b22c9b33cbb4c89baab275450b649595d5512a2a1c349d33a81d55654d56a16c7d5e54a1444089ab54657b21)))
(br 142
(br 87 (k 5 8 0x2d5412975d24e9accc4bd794c92f5aaba99c8515) (br 82 (k 4 9 0x2d49b4f96e0da3f3b24a90b3c85a66a1a4e99) (br 57 (k 4 8 0x12742d4346497a2a939252f93e67a3e9b) (k 7 15 0x13b25e8c99f6313a9fc9c116bd2ec4ead4993785ead5252665e4f99e8fa6c85a860ad37a5e4f99fa12751f4d92c26d325a90349e8226e4a49e66550cf9ea5e9093d133214d9b65f0794ca4a232bd324991e48b274fa69))))
(br 152 (k 5 10 0x42d27276b732a31d774e54ba192b858aecf53793a6aaf1b61324adad5d26ab59089babe4e9b) (br 87 (br 172 (br 147 (k 5 15 0x10d2d56b5041464150f5e87ad6b7a5e506fe5048ed6dcc99ad75b4dd11) (k 1 1 0x143)) (k 7 12 0x9e9b65692a6493b1924287d0c5692a4e96b3513d27632a508bd0d399e86b0a68cc84951772f2d697d6cbe13d1572a52ad4cad7541bf9814cd41239214f66f270c9276329a94a2424aaae97ab65f2bab5a837f4de4f63)) (k 7 13 0x14d2b49d4f45693a9eaa25550c3e8a692916b70bb1ac9536d4b8f99e2ed3e9b3061045a9f72f5e83a99c4565e3a9e5514c8379d4b79fa764845aa827dcbcbe27a7952d210fa954f8aaa65416789d1328b917a8a1e33d439d84726f5a5bcf54b27)))))))
(br 74 (br 86 (br 100 (k 3 4 0x29a4ca2ec7) (k 6 15 0x26681a4e0c28347c81c1e125053626d16295272f5177d8a51a4af4caecdb2749f282294691bc9945c7527cf224a752f4ca2134d2f632c724ecf)) (k 5 11 0xba93ebd0be998489993aec5ea06c724ec933ca5)) (br 86 (br 109 (k 5 9 0x9f035a6e0699c7428c9b2de76a510787a673109aa331553d3699abc8aa1f13) (br 137 (k 5 12 0x135045a129b6392657a325bc545ea2f3917a5b8ee8b851a6cfb63c9d0f) (k 7 15 0xbb2dc8b3ec4d90949d357db1c9f070cac774c57649a9ea1a0e40d365ad4331ca1b3df73d035a8663c7d075d92615ebd1075da2c9f31d3681d2c2061acef2b5bc3b98f1f41d76498838631dc9ca2d2b2cb0335aed3610d55e9e989fe93aedf72f0831ec7f1dc3d8ee915e84894afb47c830f6528849a57a9b63883037af50d18cd23ca6d9e27c2713cc922cc718e45a6d5ea3))) (k 6 13 0x11524e9c8f29e83ba2a81af546bb10949d0351a262f93e28d76c733c3ca5e5191ac9146a523e9c8f29e946b5)))))))))
  · exact (br 125
(br 89
(br 151
(k 7 11 0x4394a5cc5d134150d26b0911940d099f8812546d8b892db59960d571e49fac29dab30986e4481a2e3c93a4f49ec650345e7e13b35849645bc432ee2e81a12273874261a2d655dbc434cf264d50dd08aba82a4c25175466273)
(br 171
(k 7 13 0x5649552d130876398342d3351d464be3c44d3a4f6a244e136f2124eaa24f513b793c8c97c5750d5152ba392b9d9094566a1cc9d8bafc27a792064e926bf31cbbcc85fd1d332eec64f5830b586d64b9a8d7c86a569aa76df)
(br 156 (k 6 11 0x27eb1d64509325693a70afc9faa2b18da5561a4371abe89b4ec144ad0d82a2f3d1054d517506c6277560ceb51ccdf28c9d13f0f13) (br 146 (br 78 (k 3 5 0x5753540c9ac24a5) (br 132 (k 4 6 0x60d4b2769ba6759266accd50b) (k 7 15 0x13b45d2b4cd314d495a6b475554526e9aa8e9ea8ac8886abb995153d456b2416d28ca827922e63a069a8acac33b4d5314dcccd1e1a5505db842d5b48bcc545438872a8bd4f4be17ae1348bd4f4873990d4ad414d5034d85ed65735122a8b8b91f42ecc7b9b475d2f60a15c5ea65462ecc728c49a1d7e595474d67b3f))) (br 181 (br 140 (k 3 4 0x13d27b3f1519ec5d2b) (br 62 (k 4 7 0x105455095550d21a9fa568bcc46fac64ea7f3d) (k 7 15 0x89a97354150d2ba86b42b4d54aacc44ea7f3d21a8b98b9aa2a82a8a45d139e89da82c8a1cbf28d134142eebe2bcf76a2f0bd2a977164e227b155048acc5454d90d5ec5d3484a8f29b3993d2f541708671e6264d50543531515724e886abaaacc50b4d61249089d7d8b9aa2a829512768a2c69faa38b2667b81))) (k 7 13 0x13560d091462e97f15435134145ea1a58da714c89dfc9ab7c8293a5ea1b932f84f70eb193a8497f52295052e49aa7b6320aa5cfc9d426761be8fd8c82a7509be91727e4ed144eafb055544ee930d3a93d27a5ccd6a361))))))
(br 93 (k 7 12 0x2c681a870d1f4bd2d222f639896345e2a4c51519931454aa2eec2a5d690cc8bc54f284ea4a28859269aa5ca5454f228d0322e97d0e7e4d50b84c948190b5053545d03b1881d8caa4d52f84df4524868d282a26d237d39c29053fd2fad8a4a8d2f28297c0d439f89597b0b27aabcd5174be6351) (k 8 14 0x15b454a522f2f44c97a0a42d0544d2f4a93eb90e64f443cbd2e4eaf44fd2b40c9f4d972b52668990d26689ac695cc51545ce62630d1273f1563bc5cfe1273f56e06bf0875e94a2f572509332744fa2ea497a81d6c6848224532a4cfc524ee4fd7a264c98b93f311224dc557ea3056ad4958690d5c898c3426a97a8cb1d1e1b3f5f93f28cbf2d5562ae562ac8aad4c54153edf1434cd0344d5a40cad50881ab49b27d7a528e625d151ec9f8952f53d98a2abf28442d35c591599a2ead2954656458d46818febf41481a869b1363ca2a7321640ca39a8968744c28e8e85a6b0929556c7)))
(br 89
(br 137
(br 132
(k 6 13 0x484616835d54c98a930b15ba4ab22973157559554ab5268e9ba2f0d2828c9415be9297c542b4af4ced6a494143e5f35)
(br 87
(k 7 15 0x15b4c44c91e499194a8584e663a643c93a40a6c3ea5431a0a93df8a1b53892866b487aa5f0fa274f6294992544c96a9b2f90e254870e90d26cbf464679309328c19a3c8c9aeb61ac358ce962fc4c97c4ca0b7b52c493d8a3abb0d31d494845acd5362fcad26e177d2c28c961466422756d0fb5d134a4ab68a2f5414be2a4ae0a2d4df45e1a750649f5369597e8c8875693aa12b68ca570f)
(br 78
(br 154 (k 5 8 0x1bf770955d16a55a2e6f9cc6916a6fa6c55a2ea5) (br 130 (k 4 7 0x28aadd4c7b2f4afa1f2b17b17) (br 158 (k 5 8 0x292b4ad4c6b0ade96150f324ad492aed3410e652c5d2f) (k 6 15 0x4651116a99c84958b0ad34144490df591cc93345d5bd592b2faace14955c521deb5a5695b6171b45232505715268b6d15f3e9bd6648be155ba29c35d))))
(br 177
(br 33 (k 5 7 0x519be39d2c49a063998e2dcac4152f4c87da092b56d4b28dbe9b) (k 8 15 0x7d2733d434958e251c934ad36ad89b55a5eb505adac574d95643c57959cc2dcf61322bdad5b4da8cb5a86b096b57d4355e8e978df27b3345e6a5747d2b5694f515a0a322dd575bd43a494b4d517909e4438be3e94a4d87b56d2f2aca526d6a2ad2b399411574bebe55d434be673d46549484f21f1364bd6a39941525213c8c45053545d0507a34a338b28f5b3d905505352826f07a97a06b523edf2829aeac9ad6d365ad3537d4350517a59335050545e5655))
(br 60
(br 213 (k 4 6 0x2b76b34299d851150c4d6ba56a1a50e7b99) (br 222 (k 6 14 0x2427d1b4ad43437d17c5957999333d2a62de8f99d03b59465bb264d517bf953889be978ab56e8787) (br 231 (k 5 11 0x19922eab26ca3a6a8bb266fafeaba232b3268a957508ea87d2c4af0f0b) (br 204 (k 5 8 0x515155b43ed74b0a8651eae97cf45b66a829b4a2a6aad2929aa430d) (br 81 (k 3 5 0x3596e4dd050b) (br 135 (k 1 1 0x12b) (br 129 (k 3 4 0x28697cf50d) (k 6 15 0x2a6959cddb4ced6c9afe8899cb732621af664d372f50c5fd93444ce26e5ea196ca1aa6c5ab695a96df))))))))
(k 6 11 0x2acba4c9129ccf48bc3486855df52b1365cea5932d89b56d2b42ef64f4ad1f666b5099254d61d93655a167307227a82a3))))))
(br 129
(br 151 (k 6 13 0x47b2ed7b4267a7e17c8fc5aacb4a863b9519faec4397649b0655a7e9b2d33b2d69f96bb993f5eb077f1363990ebf) (br 95 (k 5 8 0x13755c14e4a8496a475414ca6c84a66679ccb5b2629963426ae2c757ada6e87) (k 7 15 0x18b27e6791f5b21b3710f28d434fcee2be67a1f732f91e2e6cf67c8f5bd0fcbafe2124ea3a999ecbba1f8310e67db4bdad8bd5066e2748ea1a790f24e9ae575919e576da2796e0725ed6d414ad43c38ade1f5622e9ad6c92a738524aa0da6a22d55d506c615fadc74ada871743d3a2bf250a1b597655c5d594d5479fcf458ebe1512fd7c9eb78de8795f43e566796f43ccfa1a6f21)))
(br 133
(br 153 (k 5 8 0x43d5f2bc82a432b10e5d8439ed5e4796e51afc95aa684a9337) (br 132 (k 5 8 0x4dd314d45666a6398ba987d2f643250aacde96aca435712192a9361) (br 139 (k 4 8 0x98dcc27f8351a6aa592582d6c4ee0a9a94b2b) (br 146 (br 87 (k 5 10 0x1734dc86a6eadafc5fd4556d375fdec56af45ecd45fb172108f5f9912852a909475a5374e60b2b) (br 78 (k 3 5 0x3797e51a6ca5) (k 6 15 0x51d2b55d53484add2d355142d57b1ccce879764b96e51e1c1463992e43a64952d4b9868bf28d2b56a6a26c5f1a47326a87ae97a5163b51))) (br 90 (k 6 10 0xab5145fcce2ff2651e1c296f656cbf4dd465d8792752b3993756d5f6b07b13e7ea9a6ad7a571126e95ab757) (k 7 15 0xb98cf4c656adabdab2573f105285559c8af276ae242af23aa2cfc9d28a9fa62ada56b0b0351b589ba8a98daf7e4e505151b5a931dd8890a6e98dac82ce74620a87a4cc92972a992fe8885153267b58995196f87))))))
(br 149
(br 144
(k 7 14 0x4345d2f49d292b8aba5749fd977a7d17a4c8fa6928eaeacb4517b3116adc89d509935915d2f68ed0ab2b92a2b193b5309d8bc7d4ce7aa51451f543ae9455a95d17b57b33599283e97b252d57299c141f6d654543999912d5bf1d)
(br 95
(k 7 13 0x13a4a942df264254a1465be852f6b1a961586e4453551c932dad46f8cebb11e4cb1c509364a89b3d926264930a2754ed1eaf1264c84ab7c6f26536690f647862942df1bcb54d9cc49840a924161a551b5324f52a628af5697a2648f24d6ae1)
(br 130
(k 8 14 0x2ee7eccdad2524a5fd5f47f0e18f6b306a5dfc7b2dc4f99f9350e7e272992be88a3eb5b186f16b1f4ea6c2758a6785d1b47d2751d5a847a747363849a64895db84559364297628b5d4750d4f4f226d6a6350d2f4aa4649ece6c6095c68ab251564ba86b509b2549792a76bb9fae4b0a8a9c86f24c73b598361c6b27625a8e8886b4994cc18bb359276bbf87d5ad3345c2928ab514cb5a8e9916a298e24ca4e86132509474d9265f272b5e5c4e9265153250dfcf614c991d50f4ed1eaf)
(br 158
(br 74 (k 4 8 0x2e4b5a6a52c5cc926d47142b49930d) (br 46 (k 5 7 0x16e23c932aae49d1024793ae130a45ce1999334566aa48faa5) (br 39 (k 4 6 0x4ecb5aaf1d50c9aa770d14152a6b0f) (k 7 15 0x504df43c8ea1f5103ea7c6f26d024c89b3d92e49abc578df50e3a87a74708fa6494a4d5722b2a8c956b292a8d5d438e8acdad57585258a89de1dbb284b7869352949aae61e790af8bab22d4b78e89d9a8b8a4acca931d4350f1726494b1724a8e92f47332d8abaa8cd4f22521e1a4e1296a24e957585432ba5ac351743cf2331354756a5451da091523b59135ada7ec2d454919ea896bc2d04f241))))
(br 156 (k 0 0 0x0) (br 74 (k 4 6 0x24b5d274bd15992a630d2825099335) (br 60 (br 193 (k 5 10 0xa0a6f252837f23b4324a8aa3aa0c444451592a8a2229298d4957c38aaccf8e8b4c949dd461b59) (br 200 (k 4 6 0x14123b455445ae3a92a8a5168359) (br 207 (k 5 8 0x505255857f55c4953b43f3233d3bd5897a8a7f59) (br 214 (k 4 9 0x475255fd61445375a50f1358895192ac34b) (k 7 15 0x1696953743d410992accf8e9414de2287a2a50d375a61a6b1474ed1552535b88e14eca64d525348e14fcad274a555867c751fa293c5ad11496baa1a1e3310d6f8f6479371269993e8f92945436c25758737d9358efe2bb1d43545a18adb7d3345eaf4b2764ecb9276af4fc9e24b5d50d0f199114eca0e6487a229d35850c750f455254450d24b35a5f24446825fd8f5debe87819e4c7543d252fea1a5a33bb))))) (k 5 6 0x45d0f47c6fac2a1d44bfa87871414d55fbfa6eaf))))))))
(br 153
(br 155
(k 3 5 0x90aa70547511)
(br 161
(k 5 12 0x6bcab478be2adbe4fa1e4754597c5d7b2629ec8549)
(br 143
(k 5 10 0xb9274a0a8aaa9259d92582d4d490c3a72b1aa287384b0ae6b33517e8ca0b21)
(br 95
(br 197 (k 5 8 0x58c5d86e63a1cc3ac6732744bd7badabc8eab709) (br 203 (k 5 10 0x8ba235161d631765588663a1c8e9cc9d15952d2fad976af2b709) (br 209 (k 4 7 0x9ca5f3b6ad4b276bbaec5de6a63a92aeaa75b) (br 215 (k 5 10 0x4e546c99be97cedab1beab2ec2ed0e8e93a8495f5b) (br 221 (k 4 5 0xaeced7b2eca4b56a9abb5b) (k 6 15 0x4c4872ef3eafa775122fab176b7e1d6327428f3e97c24a5af69d976af1092f5c2574c72ed0e6ad5d57d6c2f5c23995fc7))))))
(br 197 (k 6 12 0x4ec55d2fa5ad643d7664d9f5bd6b4bc9f9d957971214f6c2aba224ecab9792f2bf8e470df27d0f5167a37e429797c8ba6a8e97d4f551525355550f9792fa5a0b5b) (br 203 (k 6 10 0x67c6fa1e97d2d7b2d687af6bb15eb5a1e8aa5e4bd0fc9cec2f9beb7a5eab16b37e2e8eab25bcdf82a965453554d4997a1f5b) (br 209 (k 6 11 0x1ec732e5092bc5265e6f93d4152fad8b656cf656f5628c57d6d0f5d8a52bd09bdebc30f3b24e7aaca0aa58f68f) (br 215 (k 6 12 0x5250f272c98f6585932fa1e5653528dbe97cec90abb7b6ac978f6b79bed5aaca49175755f564c3a4b35475399e93552466551bed4d0f97a0b5b) (br 71 (k 4 9 0x5295f3d25463a1ca321f4b17305149bda1f2f) (br 47 (br 221 (k 5 7 0x45cc9ad33b1bfab163aea1ebb5ec9aa9297a0a87abb5b) (k 7 15 0x45d2113a49b7caf2a35f4bc9792c97cecb5aec5ae5e4faac8c95b7b13d6f89655917484484ab3392c4bd7f3ebda1fab22e4d73eae917565116fa1e8294943e5f5b18f2b735485499e89dad73d1b51d299354bd5bd311d29a324bd5bc7)) (k 3 6 0x13aa51ccb9424af)))))))))))
(br 161 (k 5 12 0x21d632bc0af9ea3b1754d49208bd1ecb6a2d6c8ba423270682ddca4a8b69) (br 155 (k 2 3 0x1255ad57) (br 143 (k 6 11 0x67d914154b09526cce4fdac2f95a5293e7b27ea2b0e61ee62b4952fc2e1cd73298672fc87d1e9c295328ea8d5324282a965f946df) (br 185 (br 175 (k 4 5 0x17f27f6b35ebf97edf2d72f) (k 6 15 0x57486a436b174a52433519e5f88e61d3e5792e23adf43ccf27c472bce62549b25caeb7aa627504a0a122fa9fd8559ae90d4fd5db5890d64a56f9044170e5ad359faa345)) (k 6 10 0x2433d15f0d2b45753534a0a9c9491036b0d2c3b25592970628cdf4e45fdad57d195722f2f09c5b5bec64e52f37ea75b))))))))))
(br 93 (k 8 14 0x5698b0350c25e1a2c94a27ca53ea625450d6bd434c49ea966fe1caf3586b2543b9274b5690529ec3b5e9b8e6a9931a1a066b62cac48666a1a7e858ee50c6b26290ccca3286519dd7254c4aeb34318e5eccca356c7c8691f4c482a430d10d6fa5656434958590d2d5098186328c8fcec9350c9e92a49cac97c0d5a2774310595a9ea1a627324c39c2d0362a6c31d179889545d9e306a354e7e45c9f22e7321a8b92aa39d87747c732ae39d4cab8be92a4e5610963a568bd6d154c666063678da6b11c5943425f254ee1a238b33f31606bf) (br 129 (k 7 15 0x27a90a5e89a6c5c96e5a94226ca12b4b72d495528a5bb895da5774ba7eab11e5096ea309ea9556ad93a4b889a6ca31467b5684da956956d8ac7256638b95595a286262b546cf216c19260de5aa6cab28c64d25331464989b21d433f44849cfcda2dc424994da24931b6b6156b909555a44871565ea765a9cc39a8d9ebf) (br 133 (k 8 15 0x11f4ac4dafc84863a13311be3f98e84b3ca54d90d2f49519c771fcab3dc4c37c8f55cb719d362d8c71024a8ab2dcbf63a6ca609531d17a8b0e84a96533586719edf55cc75318e5eccc899422dc5bcac631dca131d367321a3199e64956578ab136af63a2e4a89f95f0d45c952f57226e52e3e29626c7227172f55a45c264ee8b98e4acc452d693dcfc2658e4c62e4fd6986a245eb3d7ea305f956894c4708ee7b25c2bd3f5f9b61a0f644afcb93252a2acb715e4eafca125d8e93) (br 81 (k 6 12 0x33c43454a50792be1a4697a4e8bd569d42fd9e3d8c7324b598a2a491693d91252ae44557a63adc19f0d2aec6c395e4ea421e49d6392aa1) (br 77 (k 7 14 0x19f4354c4f5215c98e5b97edf17e31a649ea0a9097ab526a2566d4242fccf3696f530bf33cda630bf3155e9516e77868a50a53ca647d14141532af2744353556c258e1f457a64b50ad9ac249d5e89598f4754ccf296431312a4f97b3b) (k 7 15 0x2fd2b0c695abcb726b210a5284b76297ec7296c3ac62c6b92fca11725ba44af318b93148aa4a8bafc5fd8ce6264b531d260cf171315a4cf2962eaf27462a645e8c745d7e21b35555615cc242e61a5ead6262d2b9314a129457ac647b3d314fc6395e4ea1313a18bd16e63172629ccbf9d84ea12c71125697231d7e8991e2fc4695ab93152a185172d48f5ecae66ab))))))))
  · exact (br 92
(br 130
(br 135 (k 6 14 0x10e573b35c111535525bd8ce1958b654cd19db0c255869b0b7ac8c3214b7a794d1872d4e49fc7e76db0bd4f6564ae72978b0a732b29edb3465b1308536e76619aebb) (k 8 15 0x256c342c85859c652fb1a8d4b0cebaaec4d94685976af1862bd4b23a85a2292aecb7958a330da230ca74ed2521688a4aa36dcb423a88a4b2d50d76518a0b0eb59a32d8581d53b495472d25abb6dcfc2d4a7495761265996eaf16a68a5a92a8c9ca2e92aee16494aea3a969254b57a2dd3aa319c4e9cc28d4e8ba4abb6d92b12d5492a6d946bb61c8422f3b52c484f64be76959cc958b52f4f61ed3b33abd6612db7b1e9facc2f5665babcbf8588ccec54d2c8ca4292a5b0b56c2a50b8b9a3135193b23f2b11f9591f9da5c45cf69da8d8628a9da43b93fc18aaf2fe2e96a169288d30cff90ddc5358a515528c9454652146a5b1f52c4855285a32a325e5fa767fa157733))
(br 142
(br 144 (k 7 15 0xa110267b42b530a4278a1d5c55156a0756e46b514c4a8f158a4e97a2dab88ea67ad4692f73a8517a2e8d24e9245da568586a4d850a14355293a6952d5edd40346d215cd084a1528bac89853fd4513ec546850ee210a945d968d24e8c52357b4d) (br 132 (k 6 11 0xa598520452af67a5145ecf65e5449dc64b792c0c49606a19be5db0c6897653d4b51d2f81c8c9290a205853446d1771929a92a6cb7528a6a951a2aea5a8c42aea92c0d7adb) (br 129 (k 8 14 0x519367513647d144dc94464e1194ce218f28510a0c3514f39b4d822a147926e3219c850c55227f3b1d56ea509ba28ea428ad1be8552a342e84310b3f13e676d92f4ee261022ca15452ba2cb33253cb144ed2343a265f88890ae12342c8da9b314f221c3f936a32fc5b536469c2629e49ea965f90e7eb50754972a62a8e28f3f58c3f99fb55bcce294c518859a152531486bd2265f8ad4667691a5e52d4192975494d1a885ec94a0a22a8a14b59e85bc94c5216b22235d222a9222593468a9d) (k 7 15 0xdb2ec26c872ec9f6dd0ca1dcc2fc9d6d976830ad274d1858a56da8c6dacc56837db6ad234eab2844924212b459a9ea0986755e8df14b5ee9a1fd7b2e95a52d1f5db6cbd1b6599769dcfc2b4bb6d92e89cad4a42cb34ac51966d15a86f8e6db0bb6d8db3ca5f4d0bb6da571162cb4a1))))
(br 98 (br 150 (k 6 15 0x929028891aa5a542cca988a7313139a0a225b854d34b8d05116fa964e43514d4d144694448d19d76db2835d28649a66598db3396f3f166858676190f52db6bd17a92887234469b6392e2752f69b21) (k 7 11 0xb89c24aab290a3446a06baa737d12a528a2ac9c246a429d141ac857df53f8896d70959255214e9334fcaf5ec942e9c22d28c8a2bd92a435d21e99a422b297ccc54abb390721e47d27461a36b2236e23ac868b4d)) (br 94 (br 150 (k 6 11 0x5745b953234848993e9b4fd2b12551c2c2a92a26d0b518ce878b74bacc4b92254a664eca926d46c304aa4b5d13d3928685d2ca95187f2a61edb) (br 166 (k 4 6 0x12326d2b12a92b0c4664a9c92587b6d0b) (k 7 15 0x13109d4fe7256a324e4add2a949ce1487a46958e14aa4375232b491a2468cd8d6955ca352d092325494733a08a0e14a5aca1436aea26cb742cb0c65694f53a5788c96f0352d0f2bc6667695cfe8225690a6c90adcafac9c325042c0ca3b1903baa96909174652152e129f95e2770952caf4fe4b6528258d4b485092bd3fb2884d0451ba89b5a4e14648d4a8b7564424af5b852afdf4e14664b5d))) (k 7 15 0xa28ea4ac45410956d9a2a52165791e0b7a7d74fabca3e42e62ac9c23842de06a29039997d6353d53642791414454d8c8ad4d9c2672822dc5d385428c9195069a56d44a096e50a3270cfc534da3e95b0910f37db64ce7e959334ae432d5281366d0c70a26d0b444b242d196897d1952d46642a54ec944fe5a26c9fa5690cb5455c54a9e82ce1633c75959a32d8891a2cc9f45d3f43dc2b5)))))
(br 127
(br 109
(br 95 (k 3 5 0x82a3a5698abb) (br 98 (k 6 12 0x4b53b48482943294732caa7a9c9f30e5a30c9f2b62adf0934b88ea228fd0c7f58e5a39a2b4b16354ca9a4d4e54c631bf434d853a4c7b1ad5318ca9a6d2f3f0a74844728473b189bab6df49986bb) (k 6 15 0x2ca2269b27ca3968a38aab4a59155193b22c4ed1db191da1a8cb9aa61095ce2a8ea8ef6afa874b53af420c42d0f67b1ae649946276958b3631529da32a8a8d4ebb30c47e0a6495aa122a619bed1)))
(br 133
(k 7 15 0x29a52c84254a314c4aa64b52969b5e93f03fa328b3a92a52a664caf55a2665d936bd6b92b29a4099321176bd62cb415aaa9325f98b5d2d57a5354951c2fcc5a59773151642959219f9a2314d16fc74958d79985745526cbf96af54554d469f9bedd)
(br 93
(br 145 (k 5 8 0xa996a32bd2564c642c50a910eb52f45e93e54b1642a4a131d) (br 157 (k 5 10 0x9993120c9f4ce7f1517b091338aa0a97d2413eb3af62aa2c7d2b) (br 165 (k 5 7 0x47e5a6fa4363242930c54553d90a9220b1147e5733) (br 149 (br 142 (k 4 9 0x18654537526c6c9a7e9ec84df) (br 136 (k 2 2 0x2b4c5) (k 5 15 0x50d8cc54ce429fa829cc142670590adaa52d4ad2f427f5f90936314b55f95aa0cb53d))) (k 5 11 0xa52b4bd4bd52a8d250914154ada62cfc3169a5360a254c5aca7b212f65698a42aa311)))))
(br 159 (k 0 0 0x0) (br 81 (k 6 10 0xb72ae9da964ed2f9691d4f4a196ecbcb6465652f4ed2354e66bd0c95aa0a2db4b5e96e99c8420a5296b3354d239097a48d36c3) (br 77 (k 5 11 0x48415a8b26495abd7a6488b1cd7f4b0bd4855e48516a9d5c9096adf1bec3) (k 7 15 0xaf95b14d71a290afc4ae6690adc4e5152a6b62128ea2ad1484f658c455a24153d4b4b59088fa0aa923c95344dd5eccd160c5358f73354d433992126691a2c22a89ccd3948da25ed6d2e4b4a75153956c344a1b74b516ec58897a534a6a729ba92acc153d909052d4dd4b4bd20a5ea5a8b8fcce5618a8ecac3165645c85bec3)))))))
(br 78
(br 130
(k 7 14 0xaeb84bf5149faa69091d5f97a55daf0b23a5f97b2b13343d675e93343e56a98a32cc4b94e4e566c5146bd8bc4c5394650a2626d1d44d665ba8a5fb6c314d7969461533958d6f5792d6f8465774951f59d4c8f97a97a5a89d24bba3e384a5685599dc5ca9a3f2b37666125a9acc4daf492b6cae892d76a69c9532b8790f22ca32bd2b15945a56a7cce42c3)
(br 110
(br 136 (k 4 5 0x12a688c58bb0caeaaa5ba5b13) (k 6 15 0x18b410c326ca31870342e839516e4c9a481a164d9864528a848c54cdf45ba5a7518a8d1174845934586a518614e4ab0cd12a4629323aa82bf2b60685d3448513425558184ac85172650361a16c9))
(br 142
(br 155
(k 4 7 0x2166d8db52e569fcb4579469fc8509)
(br 190
(br 144 (k 4 5 0x25a9edd452b0b8929699) (k 6 15 0xc336ca8adaaaab2a48236bab6a92316a3892ba52ec4ad9d899a0853e77552d4a5314a4cbe465ed4b57428e76aca96a7d14a5d052f928c294ac32b436b0abf9ec0c1d5b6315751d6ba296932d))
(br 197 (k 7 14 0x25b5724289a2f4b37d091514865eada268baaea5a9e2c6a5a9f23a093da1c0c26cd7116b7306a336e062d703598b385cfc8c95220685d35114958a5689b28d0b5a92f4ad3b12b4ee06969671313654b6c4da8d0b5f8a0a4abaa224cc0c81a42a337d8605729e76aca7a89a8697a57034b56f45) (br 204 (k 6 12 0x6da973d2064b95ea5cbd4137c59a46619b72d12f819866dc244f56b81a173f12f81a17251414fd2b15d9295b3b27695d5c8716f3d819494ad3f9689e986995d64224a6895b0336e1345) (br 211 (k 6 15 0x9ea9ea4aba48e82a1c0caf37c52e7aa494b97c8444e96579bf2d2865995e28cb385cfc4fd2f5052b0db9da9ea1a5697e946191aa117e872973d8193d90895e9461a1e5a276a7a5f0350d4b36e1345) (br 218 (k 6 12 0xa5cf55d5254150c315556da932d14b97a7b21286619b70914b10ea7dacdb81a8620cb385cfc4ec68a938d25e95a6db928695ddd4b8192b5265a5652f5d450d3642242a7a5f0350d4b36e1345) (br 225 (k 6 11 0xa4cbd8516ac294b3d27b4137c619b62d5466fcb50920621db73f12f81a17250a5c0cb34acdb42d7e1025491a88c0d2d4858a243034ed2b36da212fc6aea379370347d094858745) (br 162 (k 7 15 0x42d3d09dd7ca4d45195f8a0aa55d5249d9bc889649da569b153b96193b4ad2f6b5852a58a4fd2b4ed5721da3031b695a7ea4cb457d17ba92b30d3253c34e469b21092b0cad136bf34606ada86a58a8afdb709) (k 7 14 0x16b52caba96a8cf54950c45db6b5a92bda972f49430da252d7b6da932d06b97f0355c972bd4b9ea9228c89abd4b968a4c0c972bd4b97c8448d2f49606619b70916b16b5fcf52f8184dc0caf598832ce173f)))))))))
(br 98
(br 150 (k 5 9 0x2c2a79ae9b899a2d346ba26a2d0444d456d8c9aedf461a46859b695a7f11) (br 162 (k 7 15 0x1c252ccd575989cace2622c7b4659b5ed3b1599dce5871714aa69c32b14a14a46cce264ccaf61b4452a9a88a96db1664d9b73f14a46a5689a3245c8ba9ac32449b296224e55d4652b70c0cae942232a52669b21) (k 6 12 0x88a5e95ada40d5d4ae6656642878a3943599ca82c32a62c399635331594dd76060c3beaa68caf41ea32a5506729fcec90a1e2a6aea66a5cec4657a52a43394fe06a0a16d7)))
(br 146
(br 86 (k 4 6 0x15d8192a57a6c40d92ac9a309) (br 90 (k 4 7 0x2dcc326ca798630f0284af48198685b2511) (br 80 (k 0 0 0x0) (k 7 15 0x1211ae90936a6a228cb0cd13245292e3d9b65f45190a1d2b2429c44ed418193b53d096da576d14d4bd418196daea57a523e6be5c4ed0929e0661a57890d736e06599875f4d9032470917c912954f26691b5caf5b97d09cdf6770315d4be12a6c8c81b249cd06322673b53e16bd))))
(br 162 (k 3 4 0x344ad4454d) (br 86 (k 2 2 0x32511) (br 80 (k 0 0 0x0) (br 94 (k 7 15 0x4cc8195ea5aba35cb399c8d0f4652116e619b651844b851959936a51865993626e826487170ad41c5360ce89204714fd0970a329511952936616122cc9b6b9928516d424a49a290b2aa55d495be85fca34f6c2345955d539bea944d94a61a12b521295a0cb490a3226cdb28c5b9c28cacd4a504c94652a35d0a2964ba54a52769bd565b4d) (k 2 3 0xd132511))))))))))
(br 71
(br 169
(br 110 (k 6 11 0x8bcec9b90f4465e2f497d3643031ae84884aa33b12d6b2328b2dd873323245e5e143a3af4c990c4d0b) (br 130 (k 5 8 0x9ca8c95a166dd2cdf1af210acced866d92b89c3c9d862a2c37ab33b10f62a8b2b61a1733) (br 138 (br 137 (k 5 8 0x15f2aea3a972b273192332118a2bebd38606649472f26341) (br 109 (k 5 10 0x2c62dcbf458f33b18a5e94e51a324696ec318a5babf311a309) (br 149 (k 4 5 0x294e11876f8e187a66c3) (k 7 15 0xbd34429491242acb0d31385161873b38531c385b9be6797e61a2c9317e9b20ec630eea1372f464acc953184c0c5b9be5f8c5464b7619260bd6194a64c64a951ccc2949d96ec342461a137b1876b99a96b3)))) (k 7 15 0x28d36c3324619a2b721681ad468ab497a76aea62ab9319ca2ea58a92de661b661a732f4ce1e9593130c9b2fcd745d4d9089da2e97c0d0f4cc6d9c3875d459986999c30992af49d93135c458f33b819314edb68594b22e9da3292c0c6b94d575873329aacc868ac5))))
(br 183
(br 109 (k 6 12 0x2fcc3103a29864550f898a1cc54f30d0f44e5ac525a8a90f4b626bd226a5c1452d2e2c6ad92da5af4c930d4625ac5324bf30dbe52d132dcdf8a8c32fca3a8aa1b16071d25a8aa3b09) (br 133 (k 6 10 0x1055b9225797f3317f131922fd213757a8b82fe5b1d68a8c44d4b25cb0a96af96945535054b67251666b312d5e8bd37539496429b) (br 129 (br 77 (k 5 9 0x12e5e89afc9bb36c32dd5b27abda9697a2651d1c7f) (br 165 (k 5 10 0x2f4cf37c4bd216797a9298ab335c45afc50eea45aa2a3) (br 173 (k 3 4 0x4cd434dd1d) (br 189 (k 3 6 0x911cd8641aa27b) (k 7 15 0x30c9b8d730e66a7ac618a5ecbc989a397d1c5ba333353ed60963998635cbd4f25f474dd33e5899a5ea7dacc32c663dd92553d37d59472c72f4dd33cda2c5999e6b93d4cd4335d6e44d5753d33619067b))))) (k 6 13 0x6b17a4b22cd98df17a6498a5496f33b5af622f13a587ba1acc90a9222cb3116bd8ea5e88a6c5ea4256e2e1ec484d145921b58a2c5cd1adb1490966b7998bd0d12f55e8792e7b56c5ea6e86c3))))
(br 162
(br 129 (k 7 15 0x4d91ac32a4b723a4d96e5fab4950bf3444dade3ab503f936d5ad4ad3c870b56b5218ce2dab5254ad458b6ad4ad254d184c54534ad1f51d458a514797a629bc44e12571db1840952909a31d5b452a34ada89115356d2b4e1bab1412e46a95866b9364f9466899e5497e5696add) (k 8 14 0x17e67c5d214ac44dbe242c53455e4b82be2ec52dd49212d199acc33e5644e429b11748626a3054519ad9173350c374c5ac94b3b8b8314b78aabd2d1138aa5adf20b339588e9baaf19c9da56972668b15e45d5c45a8da22bc6b26c8b37ca344e42c315e9092e4d966242df4cd7e6b8a32ccdf6796f0b0baaa296b7c7f0fe3cd2c528a63993e8b6285491a5095adf5f884a5c4f19c731e43151952a2d8630cad5196edb))
(br 190
(br 155 (k 6 14 0x4cd7a3751d8b91d45e43132d6b1ab6a1890a2d1756e66c308b1b47f2a57a528bd3456a5694d628349a29cb0dba4ed312b30992c0c2a5be30d4649606db11d62d774ed3196a670b) (br 129 (k 5 9 0x1335e95246c548aad428d7a4c94e5a952dd09b8aa329ca7670b14baa1325) (k 6 15 0x10914f99aae879be88ad6314b75451622f33ad9364f51f495094b50f9db0c416928b9154b643131219298a4860a6ec2c43e7689a12db)))
(br 197 (k 7 14 0x998af95a76b322c9b2269d9a2a315e2a25bccd162c696aa299cad216f946c30a74b55152c82c85be324bd30d2151b6c425755554d5e94a262a6af4d14455a4556a5358a4c53b4264a30d134edbb0342c45d6b2428ba2c999338bd6c9b4ed8622b633853b959174862637d0f4ec8ac25136d89092b8aaf48aaaa90ad45e96b2531497a768ca42dd81859cce1761) (br 204 (k 7 14 0xb53149993392af44464b5d234296765eae244d4f4268244e1688cb4929334b525485695e9598acf436d138791335e5a90c148ba264bd194860685b742b4c92dccf266bd45c8bc862652c9dcb5214ce564b55d454b5a2eada573324295b7d8625aa5a42df22a90a8db624abd2355d17a46d544249b5e9873d376064ed314ce1737) (br 211 (k 7 14 0x5d509cfb6f0358ca7ccc89a76a8a964f52581a42998c396a12df2264ed8685abc26e06579fc1be96a1f3b26c45e675b2d6ada764dd0d861c26fa66c325b3b95917486264b5214ce16276a5b14bd6d88aaf497a7688ad4549a26189b265115ab744bd118a9ae9db14baaa284c960761) (br 218 (k 7 15 0x9ec85853455d11799a56909034264abd2bac52825054d555655ea4a889414bd115acb4424e159936a58e1959096d92f89c54928a5cacdb8a8d1615495b65a9ca43050c38b9a24ed194e52181a16dd08b266bd45d2189a762bcdf4cd3b38656115b19bf2b50c6fcec9b22ca3257336192d4ce1614e4d9665f9a261b7c85a8db62c684af45d55d5954d5eab4b531484c949db760737) (br 225 (k 7 13 0x13b0b36f95f2b0df9d896a42df95b0c27cbf2ccd1324c36f8c351b6c52e5b0b12b5995b45d2b61a1733131386ea5353d49612494dda8c0c5057ac6911ae90b23e5aa4a62d0511969251c2c5a689ca6696a42bd4967a2ea4be130330c30dc24dab281cac84b6d138a92126d1328288a9b0329b0b6e8a5ce4df1b7154844ad866da8689c3e0b61) (br 176 (br 129 (k 6 11 0xd122e95a4230c675d48b25e99a33098aaf445490c257a4552b35dc288ad429d7a53552689865ab74273635b55953e2a6ba76c52762d61325) (k 7 15 0x10921e6f85e8cf3337d0fb596b4593326717ad93645e76c31be5ed750345261796eaf82d8c6faa287b85864b6772b12d4cd2f5e91512d4cd7b3d95a2e565154b6431306bcb57a4b58a52d5737d2182917485bb0b06194ea32134b5e9251be87b0d8adb)) (k 7 13 0x1165b99e52d335e91d8b8519171d57d5945e43130b35ed4b57870acc8b20dbe456672b2928ba568989ba1896cad216f88b45d5b16f2b99b0c44c68d2e5a99c2c314ad27c9daccd12fcc36f853af4d130d46db1c227b75186ba99c9ea2caca4298c2490d557a18f84917155469a5358a4ed09928bf29c9db0dbb03)))))))))))
(br 155
(br 57
(br 110 (k 6 12 0x4cd238b85253d8ec8d0590896c753b95aec458c5544b795a2e4ada2c3067579366796e51c4c5f85296a8b5ed2b61c0d0b) (br 98 (k 6 15 0x4cd4b5ed162dc4d3b48d0b30cb196344e5a44d596fa9611a672dcbf27cdf99cac5163a4ad8689a6691c846fa675308524566459264f9425f923474c35da96db2fab2aaa36abaa695d5364b03) (k 8 15 0xa946495a06e11c240d2129e4a424d12966dc569a53495284d12e86fd3485368709525bacd5526c2dcdf61a867aa5052e76a7d352f4462b2d1428d242688e126541aea8a26cbf2848ba4281c967a468c94465ab5186469a2aea566d84da657521448cb75da8661a2651a96b5909be48e1228cbb30cdb8ac748e94e4ad434d88d37d5e4652d9d92b36cb329d8627d2136c9b2cd6e4ad0b36cc3689132ed0b679334acbb36d7f05)))
(br 50
(k 8 14 0x2355ec532468a56af9c2bf33c99adc2f5214ad5e6fa6c98a1299a7221299af5532472145c9da96a1b4626a317e2fa9e1c453256672dd5e0ee8b1ac8aa5b3b17a9b5189dc5c4acadbec328a2f4519169db452b23aa2cfe5a25a5e906af2dca399c2c49aa685898a3a4894ac534426c936292a5095abf142c36f84dd8d5350e9610e4daf4c930cdf51b6c46aba324bf56a7a4c45396e6197f3d5e8990fe42a346d0e1a2ab55d2f58a16a5e93b5157e6b1f4c550dbb03085a943754b414149ba28abac703544af2872d9d882a469797caf22e959b6df33d86495154b6620bf6da572d45c418c591a96a19b7210a1316566dc563a474afa62a1af612bb)
(br 36
(br 64 (k 7 15 0x7d0da9ead48d1114256b2d1a31d0e23b88e2c88b3e9120ea6b554471f5364aa861c325555154b5661f5254251d68af42ecd1a2ab2a7a763463a70c149d913ac896c468a2bc859b72d45485cfe3a5747d474bd70b148e9234cc5ac0e122de2629d531a4d12dd86dd) (k 6 13 0x24c8748d0b1162ccb733cfb130bf67d462d8ce3f9769f93b58d514fe069b05e62abd2d5258191d918bd89c24378bf17e0699976142c52d4dd6fb0c166bd519be4f606e1))
(br 29
(k 8 15 0xb1a9e4ad3684986bb12b5d9c284cfc5d966618de5fccc9f98652d3f4ccbb5f89dd5d6f52d1367a8c52d469f9767f1a23858a2354a5a8b74ec671868b166a0a63095e94d29a9db14b55742dd1984af64a2ccbf9e85fc253b44cc36ec0c1fd4a33cbf89824d8aa52ecb52fcdd28d868490330d2b70b7c2f4e1819b66188ea72a9ad5052143796ebd598df2149da966d97685acd2a16e7d17ab34d8852d4bd2dca896e85a56af12ac368828d663851d358672bcb2bd17a8d11d0d489358b238566b512d2f566514b2955f9134ad0342c84a3abb14e5a96ec30b7238fa9b6e8df2942dd4a34c4d3b2775914a9691a4b623450fa5eb846d92b574db968b72be429fc758a81)
(br 22
(br 64 (br 98 (k 6 9 0x8b2bc9ca34ba93f22eaab2a0abd186dd12f89a9e9d8d236d3f48a8b2d1555a5418a8712665a516431d) (k 7 15 0x4c90a45af45d9b667986a50875dad45e8b75296ab3146499b645966890fa4155359a542a90a4a94a2ecb782a6c2232d4fe0a15eb78aa4a8eb440891290a829acb31657a3a842af46b4685b9ac89344b31656a16ab31652abf0bb8296a8ea848592621c9128a9da22a55d8b74d953344692dd86dd)) (k 7 15 0x1434ecdb42c42cdb51d2c85a8695cfd33043a9e4f17ccf5293636d4f485158e92b45e764ecb784986bb12b8ea262a45db154a849c218a31a328b28d86df25691a167f08d8a884c569a1a34d92aba4e53149457d16b1a7f5524a9fb157a30c8d2fc59af67a44d094edbb03))
(br 15
(k 8 15 0x54d4325b3b36d0b0cf42cdb51d2d3f1173308753d3b279864d8be4257e5bd9ebb1866897e469214c459cf490d5484a7f4d5e845a7f155156a2f44da94b5928c9444e15154d27725628a32fd1330dbb030c31dcbb36d46294ad344a3234bb33d1622d4edf206319165b90342d234ad767f05ea6cb72fe064ce162fc2f6964592d9dc4d330a592a3b2317e4d9430b51885a476f1475719d3f4cc688a93891551abc8992d99b7c2fd7a9ec0d6642c96cec8aa4291c742f52581a66496470916eaf5d84da76a319c51a2c37cccbb16a6ea4a96a3adf2bc5d95eb76193b1766fc7440d8a5194a5eb0c6194a81c4db681)
(br 8
(br 64 (k 7 14 0x36a7ab52148d4b45996e68c742dcc38e91a26e7a4765aa510b5f92b679b62bd3b5dc14454a5144fa3691a187154863a0e24cc744fe2345132a596b14928c33867252c709bcb71a87e4e52522ca64ed135645998a4da4b1d384e22e9394cd3f40c62a2d324286b29c7720c9b254471f4d116eb350e12bd026e4268c753b91a669590929606858b7898a329d531a4d12dd86dd) (br 132 (k 5 7 0x4cc99b0c8aa5b1348c528bf5e96a2fcb52f5ba92c0c5ea3ad1) (k 7 15 0x2f96f1329b31474e11764d99ca5922999be5d8c48e9c243176a594352dbe37575818c34c666790bd5d60633d0ba59be2351d90a720fc5f99a2c11b15be8a0c56aaae95a3867a22c314f5655744ce2a90d557a37d214ce0a22abb52cdf8ed8c70a6290a8a998dd4f498a9eaec9607510c336d463f9634c53b53cc35d92b44cc36fa672d0df5d98a45662152bd96edb465430bf0b8e9c33f)))
(br 64
(br 98 (k 6 11 0x19248b0c4b4dd488d313122a5a073b1862f4dd89a76a52729fa2290a4a6ed64376824b6234509b236ba3e97ae10df90a96579112665a2cd4342e7f1d) (br 110 (k 5 12 0x177213463a9dc8d3314a99cac2d61252c0c99c2c5bc4c37ea6348a76896ec3) (br 94 (br 95 (k 5 6 0xe11c248e126b14657a065910b19d4619c9957a06b3) (k 6 15 0x14a57aed131770330cdb22c21645a8c3f1c4995796e29c992dcde42d9eb308b53a24619b6132af1bccf59a54518992dd5e818fe9b08ec2d46339866d9163f95550e06d1)) (k 6 12 0x1f428545344fab51b42e9451f5255a90b3d2345acb42dd7e5396668c74539422eccf9e8a75a89a30cda6891a42d119689b176a11bed18ea94599b623b0b36d7e44d0b67885c74af4ed7705))))
(br 162
(br 97 (k 4 5 0x5fc0d332ec3751651906df) (br 103 (k 2 2 0x42d13) (br 104 (k 3 5 0x1334ad3b2266ec7509) (br 95 (k 3 6 0x51c4d1d2069b424e1) (br 91 (k 3 5 0x1fc52a3a84936bb) (k 5 15 0x13f42c599b70326c7f2568581bb3f4386ea793c5f256df1fd4a5452d9d94b98941476121fd36bb))))))
(br 176 (k 6 9 0x9ea5b6322a52e0b1316e6198b4f1034fd3648d7637ed650cbba5c249fa9695a16e10a592a0a4ae5b3b) (br 190 (k 6 11 0x42d9e5fd5c85dbc85d2c7f27661a12bb2269d976295b6df17e6fccc5d48b535095e85994e68c554a4556a5358a425134edba4ed3117a5ac264b03) (k 8 15 0x19e5fd5d6f0a32fdb695a174b286959c284cfd330db2baa7cb5158e92d546762973b84986bb1214ad769f9fc50e3a28c8b4b6269d862a326f3758670a12df166aa88d0ce45a9a84a7ebd8a96a6293b287094fdba4253b92c0c4ed21426ae4269642ce14267e9984ae3aa7cb5154cd3b14b9da470930d7644d2b48d0b4fcfe25651a871d4ed13245092666ea12c3186e16f8a0a3290a624264abd234b8ab28897e468b35ecf45d93d84b76079923a708c4c5505476c61fd3937cb1c0d33338ba90b153754b485333c8df4e50352d3345905376a2176a59bf1d2a33b4c65a28685c74e19f91d27eb72f250c65513853150e121c2df67d7b5bcbb52c6f9869da9e98cb4829134caea42a4b2129689a47091438e9c285a133f0e1298e18cccc17a6ea2341485498aa7a92c0f33d1))))))))))))
(br 162
(br 57
(br 110 (k 6 15 0xb6923055051999c5c52a5a8aa3b2b20b2114357d198b8af688d14ad5390b0c95a6c9d976a317e5b93648547131865484ca9c9f35d8a5fc0c2d4b795a2f0b) (br 98 (br 129 (k 6 15 0x4bd2b4ec57c9e2fc6edb8b34bade37cbfb1a2c22d6e6f8c4b794d5b54fb195435ab26d9ae5993e5f99ca791d5f9e4b0a4a88e64889c2286a7cbd2b4963ab691b5129ab69c375) (k 7 12 0x2bb3337c5494d2d25aaccc344e2a5050b44e662fd7552d1396cac4748d898a797f3361b44a592d5d92b4b4a16f94d235759cb6cac87d1e45295e61a345d1b6619d43ea5a46a669a25e990df4b54b95a9ea1d363b21)) (k 8 13 0x46495a06e11c2b2a824956d3ead4084ad60695c55c33d1322ed428d4b451936345669da565d895a869da4aa12fcd761a171d0579528caecb733d662ccc32352d4a85daccb536d032dd3619d1a93288c75150ff256889eae2b2aec5d96f4d234b51771d50a9426471535199da5e2a45da6cb7386564ac61b44db9692d6f8db0af5fd1f2fd76a5cac2ed8795aa6a5cbe424855d6353d5342ed7e4d9ae8d9c8a75752b22e9594ec32dc25586579265197689afc10c5961b466705)))
(br 43
(k 8 15 0x10342c6eafcad1035b95ad10e12a6066b97e40d3629511475b637e16c533c679264d90b51ad4ab916959252d4bf31495376062571f2fd4f9985096ac5375bec303914499564aca77712a54a1ba8a93292a5a56a96825d4993148aa12ad4963a5d5612eb3982aec5d8672a4fa968bb8e888ae2b2cf46197668c745ba167d4b56a23ab6a7ab5428b54693d234a54b52a33c99afcb523a4daee0a565414fc70d74aea342d45d3873a388df5062240e4b1d23a46cb58a1a295d045946aacb3a4c90aa5234314b74c92b21699ce8bf14ac32deeb1d415ba81)
(br 36
(br 64 (k 7 13 0x4f51d24a9e8fa44d0b30cbf16e70a9e3a968b368ad42dcdb2ed1d508a75aa342bc9b35e0a9287d1748d4662a95095a5b9d214af1c481c963a5b51d4b62240c2ea3b0b2cdc2c51191865d11682beaca468b72d4a928c62a64851c5758ea0add) (br 112 (k 3 4 0x8d11a62b0c6299f0b) (br 130 (k 3 5 0xdd254d712abaa84d1) (k 6 15 0x1253146296a19e9b1a4d121caf4255a3890a2b4a12d6ea92c7447525454852d4954c8ad254d23ad045490a5b95e45cd142d6a4692b11))))
(br 29
(br 64 (br 110 (k 5 10 0x5da175910a8d085ccd2f8ba5668a074110b2dcc54c91721699ce8b7344a9bac7505) (br 98 (k 6 12 0x16b7d5c565255592faa512e2ecce9fa643462244539bea428d282be95eb8aca7091b5d242184351dd3238a2292c7444d25a091a88a3b2d) (br 82 (k 5 9 0x10330c859c25bacccf26c9527a5aa0a46a3ad70fa3f91ad1) (br 74 (k 4 7 0x1a305494709363e91a68a3315) (k 5 15 0x598ee0d68f9661a8e22cc756d0e2598b33d4b57e5391d40cb368ad429d6a4d9a28d))))) (br 109 (k 5 7 0xa544c5396ec50ce3c9466fb0c46a3a8292a56aecbf) (k 7 15 0x29d864da1633d055d885494b2319133bcac454e195a548592a51cfc5aa0a4291a29d4a5698a2c8c62b4cf2d5254552b1710b4990b41895a1aa6518772555989c845a9365f91a4a88eaecb72fd5a294952b64a17e61c7541565ba1655d484a962c0c5f96e2dcbf81903959062b4b551835946a54148d11add25586d1)))
(br 22
(br 64 (k 7 14 0x7d344469223a8fa4a9a3050d12ceda30e7aa54b4565413852d52c94928fa254d1468a7444d196ad422681afc3eaec5f966c33456a46c742737d88ab2a09321a3112229cdf521468992e85464a88c0caf4544ad552373b218e8898c392d05114765ac523a828c5232c30b7bac741533354d3ba0df565565052e868d04b72355917505b08e22a493284a529ca333cd12d4b730d32dd) (br 112 (k 4 4 0x3149518b0311d5f99f0b) (br 130 (k 4 6 0xdb1baa92542be72ba92aa110ad1) (br 136 (k 5 9 0x8bccc5aa3a62c0c2a4d14b58a9ea3b1342c26cc32b4b76292adb) (br 142 (k 5 15 0x17e6e9428b1dcd1454751f48d3142dc7d21c9b8189336ca32ee2a84ab46295a855d525) (k 5 9 0x2d53d232dd1a32d22a929213758b590996e8dd62a4a5d5259681dd5299574ba348eb41))))))
(br 15
(br 64 (k 8 15 0x2a561444bec94928a126cf44ca4a88c74495115967a494fa2177747c61c263ab50bf3456b2d1c20d7285771d5b54a851428e9a23456a96a3426d191747d2362a4f48d52a5a9517d4fe223452b4fe82ac861a265d1d57d5c565386ba22e31abf11186beb855d4688757ce11365d8f69da1661a64714444fe07258e9112228d4765ac512a5095e27d36166e12bc912647525457976b55f9ae44d9e68c1416f59b08a55950a30cba388854692b42d322dc5f9865bdd44ae2f9d216998e8b0aee0add) (k 7 14 0x17e0de4d97e8b18d6e678c533cf70316e5f8bf99a8c4551937488aeb1d496064cd4326692d6c92ab33b8b89ca4b3b44c46ccc6ec0da22bd3340cdf95b0c4852b4eeb240d2ba0881a96959dc2de0661a2c6194aa98e92b4860abb27e9ca422dccf2ee5604b5f92e5d99e8b28e2e3bc2c5d852a345d5751d628b728cbb2fd5a2fd2a2ec5dafe0adb))
(br 8
(br 64 (br 110 (k 5 8 0x1592344be2e959a281d04344b7315322148594699ce8b5344b7bac7505) (k 7 15 0x26c7d222caae2b2a823ead48d0b59e870cf56d3449a46a945acb45b9762fcc335c7729cb33456a2dc5bad499344fa2d50a46c7450571beaca28ab2528514c97d46850586899757d5c5652bce1236ba2569d94b92c0c97a569dc55218e888a95654748d96b14284af4e49b35d76176b52157e4ad9e36da305)) (br 169 (k 5 11 0x11a446dac55749515d344a96299ead2d53d1c3251034e682dd1396199f05) (br 183 (k 6 12 0x16e8b12c6b5f907032069b1a24ce2e4d917505314953381a86c3092c754181a962071da1aec9fa7290a2f0b1416292a52a7a968a58ea0adb) (k 8 15 0xdd2b5153148d4e4bd8625aa9e2e8e2176ea92c745a8baa7a73410c581a6689a166dc44bd8c333cbf2ea9e9cc1481a16e10c5496b222a62a4b599da160ee549a29912bae9a254ab4528bb754963a29485936afa550334468c768245d0330c9b18a5b9864ab6d0b88888aa44c90a88a545d97edb186d18290342dc3a710336cd1484c5496b21a254ab4548c368a642edd5258e8592649291451174a79a4ae8b2689b71da088ea4a62c0c8bc4d0b12adb8892b45d2117edb3460a2a50342dc38b))))
(br 64
(br 110 (k 6 11 0x2cabea94b290a8d15f8ba168aa328fa5696d045f96a5b8c342cb7315324849fc5d2b21699ce8a92446529481a5689ad4d12dc52b0eeb1d05d5857705) (br 130 (k 5 10 0xa520caf254a126c9e91a3aa5a4b48d4a8e144c5f2bcbb5aafcd725689b3c959b6d1) (k 8 15 0xa14645d3442573d70aca384b74f64aa0ad47d2349cb3ab0a224464a3840f6b270c94b59e892a2270cf56d3449a4451aa508d4456b2d16e2de4ace932889132128fb0c89a06bf29c8faccd15a84cad4714462a17e59ad50a1a2b546c742737d889322ecaf4fe82ac844cd74fcbb4124b7d5c565216e1ae86d9a31111757e2270df55d468898fa92d049fc4488a365a141565c130b2a3b8fa2ee7440d215bf3a851c413703979bea0a5b110db1372f5654b81c963ac5)))
(br 169 (k 6 14 0x267114e51a446dac55749515d226d12a58a67ab4b54f42b4d188ab270c94ac92ba0b7436d2b619ae6899f05) (br 183 (k 7 12 0x18a22d6e10e8b12c6b5f907030bf81a6c4cda24ce2e45d414cd3149606a1b0c4bd5b24a8ccfd4f4ce060a98ea3303a1a96bb1054764299a7e8bc2c565415758a4a95a9e9115065a16ead15aa58ea0adb) (br 197 (k 7 15 0x344952a52b4843154e678445169135c875f85fa2d6f03242959ec5ba6c5b97e5aa422de06a326696899a2e2e4ad521155d164a9256060ddc8af6a7ccd5740da2c327e8188b908b2565414152a234a541552bb1462fcc590a2f0b1114758a2a4b728cbb2fd5a2fd2a2ec5dafe0adb) (br 211 (br 109 (k 5 12 0x1175650b022952bb344b72fd5abaa4b1d18a5f9864ac44214955d97f05) (k 7 15 0xe1286a58a535cdd2b4b53166689a17171bea58df99cac2ee66276bb95cfc4151d8591d89c845b854aecbf568e116417eb78eaa56a4a82cc755992861c7541565ba164a9575594858b0317e4b51740d214952f4cd05498b551a5629f334ac6ec0d86d1)) (br 112 (k 3 4 0xc515a62c0d0b) (br 130 (k 4 6 0x619777b1ae6797e5d53c5b97f39) (k 7 15 0xdd2b5153148d0adbd8bf1896aa78a936cba2d4e21525ba94b5ba8d12d64b1d16a33c87528165ba8aa4a9695aa51c9392d48a1a22ca9445288c52e8b72eca3348b553c5d5d5258ed043160699a266da1711)))))))))))))))
(br 86
(k 0 0 0x0)
(br 169
(br 50
(br 57 (k 6 10 0x29cbf2dca509b28d2b30e2ab505fc0d2b3445490e68b0cdb8ab143856a52c942a4a329d866b99e4857f05) (k 6 15 0x155214591ad4353ace6b8c33853f4264abd21270a268598649ad4c511a314b53eaba2fe7b1528284a329090330e7ab28c344d098ab746b9a26797b05))
(br 43
(br 64 (k 7 15 0xfa276b6c96bab52343e91aa51c2c3a769f8c384845c0d334acdb30c33916b3186388fed12fe2abd2da2e941ae8c322d7a46b145289dc956a4253f22c67acc59b5c9fafd7b3d09b6194f91a564ad3b4be2685b746296a5f9c26ba2705) (k 6 11 0xc3344bf1666196e1f5a2a52343eaaaae8bf277259e91ab5036efb153e96daa941ae90f276a7c569a46b145a92b4cd866797f052264ed8695a16dd))
(br 36
(br 57 (k 6 11 0x131424c31253eaaa496ba32484a07259ead48d2b29d9ae70846d351153d3138464c4e2ac517e5a96e518a361a16dd2966f8c344cdb87a420de6eb0cd12fc9f24ca342e6705) (br 130 (k 4 5 0x95a5f13136598b362b84d7) (k 7 15 0x45a7e4657d848e130c992a4890fa384c359a569b254bf3462abd1394adc224695b850b92ad4889394adc28995d1f4bd92b1411713166a0c2492b84d75e889a06e1424d75acf429d092d6064189b35d46858a0c5495314b559490d5586dd)))
(br 29
(k 8 15 0x2ccc32fcd113322cdf345666196ea5234243253e87daa921496ba2fe7a46ad44aa42aea9a36830c9f4adc27d5748d13b6193670d362ac50db28c4a96a529b73b56586a793630d2b42dc2899af0517e6296e958b728d8685b744955516d92d756a468d12dcb52354a0fe5522c67424384b52771945b0e4ce13255e9955656d2949ca56e128313276ae97b256281fcaa2148d458ce50612bd14e9597eb51b6ce870af4b5599595b57f159e9034cd3b4ac5f96f1309b485466f94a5a8e25bb0d0b6e85ea94599366794695b84d744e0a81)
(br 22 (br 57 (k 7 12 0x7d0d1599865ba948d090c94fa24a7daa9212ca88c96ba46ad419c8b3e8459f6aa4849da9e70c569a46b1436e1e9086fb0c9328d0b99c14599865f8999166facca130cb75291a2fe0b3d0b761a264d8c351a16dd) (k 7 15 0x7d085c94fab5254b6b143e96a4a98b550cec54b5ca884c9495316fa2d6eab689fc953952519316ca43d4b4fc819b661a2715aaaf44a98a446fab6a34233250d555214955e91a187255ad74324bf35cb35e845acc70ab2b6afe2b3d136958bf2de2628cb71c4df6193f85b7431536709ae0cf0f28d1937e2705)) (br 15 (br 64 (br 130 (k 4 13 0xaeccd3d5994667b854f26d2b35d13226db) (k 7 15 0x217253e8929f6aa38513ae91ab50fa5b87d5a91aa50e1465412d5164ce1235ce19f889b6cc30c38cabe5b9c2b3226bf1138c96ed18aaf4ba91f4cefa5075ace92baeada2166ddb470d7445af64ac517e33ca95293b5d47d50c6b4253f22c45acc61afc61b5d7a30c708aa54acd2b5acf425e9b8192351888a8c5d264b761a16dd)) (k 7 12 0xc3344bf0d1599863456e30cb79ea948d141444c93e87daa925ae8a126cbf27695c967a46ad42277d494fa1f6aa1c325266ba54452932889c2a7c569a46b14a5895b0d1336e1e9089d89645b0d2b42e670514b51a16dd)) (br 64 (k 8 15 0x1f64a24a7daa853dc2b6c96bab52343e9a25b8929f56a46a943851950461ad5164ce1235d4f3867e226db30c389c2b325489a0661a569b226bf113426325bb462abd19230d4f26ce144efa2f75ace92baeada22c504da268bb6d1c35d116bd92b145f8e142484c956a02f1bd3b2d56e51b0d4a36cc30c38c96e70acc950aa45a129fa6c708ce9fafc458d64db5d7b3d1ae529034da769585465f03345174852b618a8cbd2b2868bc862685b746da56859a25a97e266b34f52b33dc26b8386570f37e2705) (br 110 (k 4 6 0x40d130b7459179db0c37d864dcad0b) (k 7 15 0x84b24bf344c30d1599863456e266459beb330cb79ea948d090c94fa24a7daa9251b6ba2849b2fc81c967a46ad4708599b6951b64ab687d48539b29155b6aa1c3251b6ba27d2136d1a4855109b17ec39d8b324c9b40dc2a7c569ac51665196a2c6afcad430df43efa37ab26dced861b6c3a7a164d89db0d2b42dc26ba2705)))))))))
(br 110 (k 6 14 0x2169b147446662832d555154f6c645d034aeee53eda456b246676c3121519866487f5a9524cd2b43d6e5fc4c45e669792f29559416424867ed72425065a555654b64709) (br 130 (k 6 12 0x42c43e573b53cd716695a768ba325465e55d4b4ae724b5be87c4c2bb394f50f24a87cb676bb226db) (br 138 (k 6 12 0x17684d05115654f384a0a224e51970c0c5065ea3911117b1a12acd054799b0c4e5c2accacacada84b6c4657b57d7a708bdac897add394cd5f4668313) (br 158 (k 6 13 0xbf1c24854b2525a29cbf2cd6a2ccaa50c7f26ce14a9215652daa8b73849b9290a24a7d424e1ec8c316ab327ed7528b55052321525556d2bd) (br 150 (k 7 15 0x68ced092829183fa569fd94a5a19238faaa19f13286b696e8cc24c35991347ca1c8c3fd050b6896d4257ebd44422e2652a56277094ad765f888a8da259ad448d11618d12569fdfc4fefe3512c52a34a0da676c5) (k 6 11 0x90ad495266a5a428185aced4f3867e2bf4b51d334fce184af48493b426fa5a85e98a3bccd2b13352d095eb132345d0b70a235d))))))))))))))
  · exact (br 86
(br 142
(br 129 (br 92 (k 7 13 0x5a519232a8ad3891a21d4db410b7488ca214b528cea390a297682451b69187d3296a1b6919269b3a94421cbf23cf25193a136972748a1e4a31142a4346d42818d7535344ca69151574ce43486cc941ba941144654667e19612bd27e52f321b4314c6a2848f21e7aa50c8fde85ec647942a8aa5) (k 8 15 0xb337c59b3cb5314b712243afc4d49336d0e488db4d9b52154a26d092649129732ab0a533cbf55994678791377522d0955df410ebf314d1b78bf314c9bea746d8f636c9141897abea6d0d2748c519b6a7a4693d6d3652d3d4bc48d0e97d9d6626d3d1372f958b3a4ea7a1d7ec70bf18e4ee148a13663d74490c43a5ec4753cb568d143299217a8f25eb3216a7acebf26aa743838a134342cb749cfa605515a44115795a9ea1cbc8728c91a7697b6d361a42ad7e62944a8afa992f5230d)) (br 147 (k 7 11 0x13a57ab6a8d75673314a55863956b3a592609da5acc8324d361e5762cc9326c5eaee7a1be579c2b324cbb5fcac514ab21d5b59926999416454656d3753cad94a67b271fa58435175768a55ab6b333d7f0b) (k 7 15 0x13b4ac638ab274c7598574bd628e29aa1c7d2e5b617e57b1c5ea9adb3453585a5e2fe562e428d8b8fa1659b1c70a333791ccc0bf5792f0d135544e186a8c51a7e99cdc51936c72e42661a5e8992f58e5caee4628c63cd49a992bd2966fb461709)))
(br 112
(br 145 (k 5 11 0x195394cc09d931d5425e8a325c51d2d923289db13614c551968874be1f0d12ab9) (br 133 (k 6 12 0x47a8cbb0952bcbf47ace3289551d67295565caf4598aa338bd5767287c5cb39274ccdf5fcac146c924d5e176a1696a259545585895465b0d) (k 7 15 0x13704b61ab345e76bb17ea59769e8954be1e2cc8b43e2f2b0bd5867e59a56575574e66a4b539a988b3291ea285dd4d671569bcfc33cb52fd5633e6f35849475dcbe851acccf64c245fa7ea39599aa5f2714643a5f2d868bd4d53f8f85f8bb59c9e2efb)))
(br 100
(br 82 (k 6 14 0x10949c6d9466795e5d5275e9945ea6a4bd3d84adaac95ea78bd40e4ec72166d885c25279a86dc2c7fc292a8f0990b43d0c44111431cf2751746523d1911e4b9a52b45) (br 132 (k 7 14 0x147434d4b7868ca454a36393b230c791c3d270bd31cf64ed238a88f24e9ac34c75999efb12f2874d48cbacd61a5368a17c7b25d3a4d52f6394d3ec0c63847a8cc72fd7a228b331d2aac93754cc72766b0b) (br 87 (k 5 11 0x2628ccb5334556d1238ad650f14685d3c25f0d455197da5617aa32fe172729a228455361b45) (br 62 (k 4 10 0x27f4357d0b86a762b297cc48a5ea4e9b) (br 77 (k 6 15 0x27e969a40f65ec0d2d4fd156390f454ca43d2342c2f303baa7f355361a47cc4aea76a793b6d2764361f5922a96d1431cdf7d895106a385a0727) (k 3 4 0x5f8c759bed03))))))
(br 94
(br 132 (k 7 14 0x1134b2fc4de324ed23b4a1a16e52aac8f1950dbe9a48c852aac9687a8f1950dbe8b4a7b7d187725f75a4b45197f7d34421cbf28efac8ad291d08e4b0b2a26c91cb6fa32a64a390b40d0f8c93b4b4fb2325bccc7da674d51c4b69651aea5fc2efb890a51243d1b5a534a61328954bd3d8ccd499a463ed3316ea8c8ed2c89a5644cb59) (br 147 (k 6 11 0x87415a51910e0f55d455462ccab2e5379e9333ee5e244b95f99c4d5f6958a094b4b85976af12f52d15a0a6b3f1f61474b85a572d) (br 157 (k 6 11 0x1773957452d2c466a6b7a6e86c54464571954a5ccccaea66a59198ae6499abc1fd4a4d97286cfc86af642d15a5a7e6d97699a5e95a472d) (br 172 (k 4 9 0x21e8a9f699cc48ba1ea595e51956999f6b9) (k 7 15 0xa342c8a8aeaa72396ad21c4690f4574db59e1686a1e91cb6fa1b70b3ed2343d3f27f034568204798f0b4ccfb48d0f96b037d4369a2961eabb7d9acc44b6faa6a6a4b6824b491a069b15e879562333f8191cb742e9eb9)))))
(br 154
(br 52 (k 6 15 0x91a9ab9206bf3149c9373b0a0c0d72578db2bcb747cb387cc4a5a5f2742436d562158d31b410eb7512e510f2652eb7d2ea9cc65725789f5b9666898aa5) (br 46 (k 6 12 0xa32ad0b2dca0cc4aea733b2964a94697c9c7dc243c8ca4798e848ab33c8f31cb94650936847a84b3d05192a90928465ea9191e4686323c94309564becc6eaa5) (k 8 15 0x37e764fd511cae4a88ca5c903d08b59fcc44c5511cc245fc9caf0b9d0b0a27eb94e927173095a9098c943890b993a624c527b6d040f4911c9034cd3b42442527638ca5598a393c8c723c4fe62a8a72938e54242484e853b4e632424b922467dd484a7693a8499ada9ca7719c4855c3d0912763adea98cf47a6ea113d2dccf50996b2272b94fd03296aba7eb3cc485c9e82a50dc9e51950451ced7257850573031b70f2be6221e86d2d2f939034ed2731425d7298a4e4e58dda939b3d04d696e62931baa7aa12769cc654a51)))
(br 160
(br 58 (k 5 9 0x26c7d18e4799e5c90e978a2a9e93b1cb94a887255a2a5) (br 52 (k 6 14 0x2ac9d2e427c5cb6d3715c8f2bcb333cc5529b4228c42acb323d4a49d196b5725fa54939455789721572d1) (br 46 (k 6 9 0xda4a9a3271f4665725988f6298e49cb32e46dab2b7c28c72168cae52a37c7f28d2712a288c736ae5a2a5) (k 8 15 0x67a6c47abc329562074549d8e24ec7598af0de1ca443f8ee612259e0f43c904a6a32550aa890aa4b8e4c48aa8c872615ca944892a14f49d8e5cd2d594f4329365cb6c32889639729552914136aca9e93b1c8f4a8c4488fa9892ad6a9a49cab10b989034be4ec718e57b3c43a764786155b1423872148aa565276648230ae54a56531156678ca2073149d8e18572a5229b4154ca36cda40d23488af49d32d117ea68c715ecf1b663ae54a2bc5158e5c8c79396ea5c286d18927194af10aa52e5a251))))
(br 172 (br 52 (k 5 9 0x19493937515d49d176af4243686da476964451195a21e52aa5) (br 46 (k 5 9 0xbe9a22cc63aecfb2750f271f43ec24ba8c72e4da6892aa5) (br 40 (k 5 9 0xb33ec9d07993a764596a9b0da2290f86a445a96e679a2af05366245e4ec733cb9369a2a5) (br 34 (k 6 8 0x4249d18e5598552a8450a8a5593ba5136849561b4ab2dcc552e4484a46988a15f4b73454a5c99491a2e50a9b69) (k 7 15 0x59c2cfb24c9d14549d152d61a33cbb6b54d36879194b54a9a2af0af868cf369f40f29790f2743d3986886aecc73692a6d9a29b12724665c886d434d1bea443ec5baa32386c24425276388767893eb58a45d722be8bb1d7d5a415136ab23c6b722be99499a4eb922acf4a891973696446d995a2a5))))) (k 7 12 0x11715e99ced6d53ca5aa2a295e0da9199a5b3121abe95d4354231d3196c241a2ab16e6518a5b99e4aa3e76639034b5395c94328c8ba8f3d4be4e36d754bca31725f4b9d093295988db4f4b921298972be9b485aa2c8afa2f298aa32d2764dda7aa516321fcb928b19d6a548ca7e9695e63972a290348d0b4652d84b469aa5))))))))
(br 91
(br 94
(br 129 (k 8 14 0x1165c93b3b49c4ed3f53973090ab22d4e29c53a2cbb9ba563163d9439d93c3359a4f2f26c26d164ea62938a726d374c612599315c847c25312e52727c844bd66424b9538539772f0fd3f4da8c56c5742d3609d979169fcec4c91e5f26d4e4c53f9bb6c459665d8b34c51590b5c4f53a9f9514fe624fe4e15b4ddbe3a5fc138e62dacd7965c8f4c49f9662d663731b685d9e1248c4dc545f13ab36b886a6c8f29c9f28c51a7572bf) (br 133 (k 6 12 0x15b25d431733312e45a1eb30bb5354a2e5122e52e59899b5cb92ce6321243670b384a628eb6c9ba3e4d84ea7d66a32126b94613ab320ca31fe4ebf) (br 147 (k 6 13 0x23cc52fc25e0a398d6aca425f8ada561892f5126aa9a42959323da750999acc12e39ace0a908b320d535fa6c8fa6ea31ae959124d946bb) (k 7 15 0x4fc4fc9d426762f90556ca3bb88b6b8a335d773331c2e4a54e9169f98e295095db6c398fe4b95e1731f1dc7097239a9c2e491456764547b39afcaf5198e55c97cfcc707b518e6bf4d897a8c8b18b51ab69d89ba8d2f2d8bf6d8db4b9173309b4ed464ed173f59839909a9a1aa726c97b5d77231672b0b32be5ea3a0a2e4bb386569187f136479669d4c5092bdb70f))))
(br 90
(k 6 13 0x99a7695a17212fa3aa6a8e93f82c34415213149b4357635d0b51a7c9a81fa04758e89b35d5f64826d5f4fe76d72847552853b24a5c18c335ca526d852fa8e9930d4853255c0c938adc760685a46d1)
(br 98
(br 130 (k 6 12 0x5dcccdb27f3b05f98e4b8e6b32ee5614ad1618a8accc32ed6999c9c999b70f1335a54aad8934cd2e25aa0c9c4b9173b475670b) (br 144 (k 6 15 0x8aa62ae93b5926296a7f6525a4e9ae6195e5cd3411f5bd033c9428cd15151569a2630b47c3d9693aaca943253b35) (k 7 12 0x1534d52b3449dc34869a3451029a94a57d4d8ea4703103868fb1512b8ea5a4e9234ed2b12b2ce3a64c0e1a40d279a90d28b1d4b5a32f26613356e3ab321b31456068f8a6a6a9d9ae98a3b030f7339189bc0d2d16698c9cdf85afc61a82989722828127559534d1528a59a8a69573311e4dab65fc0e3adb)))
(br 82
(br 104 (k 6 11 0x1911046b56455b6d052325357d4d5191e8df45527a092782cf46da569da069188b4fd51424a8a138d0d745a7e47e1315a697449e0aa6927b2cb4918ab5354648e5e6da0b1d) (br 144 (k 6 12 0xaca177d634bec1430d665591e30d3623d4e2adae564695cd3482a7ea693b565054fd4dab94deca129d21e40d279acf46f9764bacb2d) (br 154 (k 7 12 0xaba069fa125d0ac9e5674bd4282d44979b682e3481a7e4ad3340e4e29b0f416a284884b1cd71e9815071a386eb3d119415862328fa135f2b33b2fa8cd3461c157230d4e146b340dae9d127558ea36d274f6771d) (br 64 (k 6 12 0x2b2db1046b28d0535a43c95c9c91c0c7b3d27a4d0db31cbb5593b3a93240ebe82c74829b631c9f4153f4acdb5c94f2d0a336d6682a7459a06d7) (br 44 (k 7 15 0x489056389ea0a8527d72b30b336d035ca0d1f12740d3a4bca363a246d8d697a0a8f12b27cdb40d729b2065d8db61a9c8283d27684a0a26a15459e9058ea842bf3b534a381b5c4f52fa9a7e4152f958a2d352d5f5654151d665b7ad) (k 5 8 0x27ab3acc9f2a69eb1d3f0b335e7a1e53b0311d5089d5c966db))))))
(br 138 (k 0 0 0x0) (br 152 (k 0 0 0x0) (br 130 (k 7 15 0x1429ec9c5d9be99c745d97ee135c4f64e6ba666db4430e1be7f2747d66519b647616b905c97f354864e4ccc722d868795608cae4c326567272ae564fc61c3db6087acc8ab92fcd785a744ea7e6504756727958d72e6166d87b1862c837c9d726b9338eacc974e9d4639ae2849724ca342ce15c842ca2acd7442cdb28c35213122d0b328a82752648135d3a7d) (k 7 14 0x48d0b25eba92faa8f2409933515f64d6435d1f43d2b30caf64d3425f22aa8c32be9a64a641ec976d95b9aa1a97a5631c9d98ea6933339186dc8d2b9f8ab26acc9024ccf4257335984faceb6a690d2e5124ed4d91afca693244956a327edb21a40a6b2f818992073d28c4ad66576b640e7ebf4be4f1d))))))))
(br 111
(br 82
(br 104 (k 6 11 0x121599164dcac4d4b38fa568b8b345c974ad0f6295edb09b5c96a5998b03026d466393e9d4b5720e68f1ec9f24d2b26d6a6295f0b) (br 98 (k 7 15 0x1e4592068be64812bc408534ac3f10e90ae47322e82b1c9090e57a3cda09721d7263869479b4baa2db450e167d95f4153b6d9663ed1f9f90b4ece19587dced31516432d22a0b65a2e92d2e5b53689da635358450a5b4528a3cb1cb99088b1e53f2bd519ad34829054083ba566d76495d5c879aa74417322075a2766b1d) (br 83 (k 5 10 0x29ab9474cf3242627dc0d7240d6a5d99e9b09dc0d725d9fc59a6a95a1ee1) (br 89 (k 6 13 0xef4d4749d2128ecf5612732b23a12a90cacfb178aca6a82cf49d477022bc9d476662673d474723ec9c4ac378be8f8eec32ecf20f66d4b47d4a94623e8eae5b69b0bb2e5f68ba56e1) (br 80 (k 7 11 0x1f64daeccf324af30c5c99e5d986578558fb0fd8e7913c5d98657b6eda6d0b92a88e4ac63c2e9a70a4e5d1272a8fe4d87f26c5a1264191e551fc9b36895a4e7d954ba70cf4424af85842aecb53f936204fb255c27d) (br 87 (k 0 0 0x0) (br 92 (k 7 15 0x20699a1e8f21f2b21e16a96a3c7d959fc4d53b3fc7c99a1e4725655c9c2253a53c732ac8909560cdb4869eb991283a19032ae560e6871ec43a2e8325c8f2ac9aa8e3f0b17655b841647b47cf29f89791ea1c0d2b8e86da68db4853f4ae5a50d9d9e93f4ac47c0d3a9b090a3e6d176da4269a4c54d6256d505273865a5353afb) (k 4 6 0x40c4098ebb20acf324b5))))))))
(br 130
(br 142 (k 3 5 0x4356667c9d3f) (br 112 (k 6 12 0x26e50840cfd2d86becc342c2be663ee7e87a54892144cd2f47d6633d0f4f89ba5e8faa24aa66812ae7e85a2eb5) (br 97 (k 5 9 0x22caf1274d49b465669d1334eafc13b2743d665d95ec52b2a7a664d676b5) (br 147 (br 103 (k 0 0 0x0) (k 5 15 0xab09fc34875f886a429bacc2ccb52ecaf20d4386a6f3f21d8a63bec4e90e57ccc2ed130b)) (k 4 8 0x4e90a5a98a5d9a24cd233b)))))
(br 78 (k 7 14 0x24ec512e9f84bb0c59ae56a3498b3518a2cc979a9135953424431599125a54d2cc89108a6c0d1f42d27a0855accb4d36b2504895a54d16643a9b5916893d0461967592287b1266dacc971225c9662ccbf315865d2884bca393a1228e06b325c2fcb5316069587d2bdb73f4094d2ccb929ac534c7440d4e6395e29cf6474b54492ec9) (br 90 (br 100 (k 4 7 0x186859f65d95ec51f687a06a7) (br 112 (k 4 6 0x474fb1671f43d0b09527cbb95a1717) (k 7 15 0xaf2569fcb49f95e25f0d93b0229e4dc84bf59e766655324edeaa30daca6227e81ae96d5749a26293c3424f0d5c95e81288598794febabeae5310f2a8b0cba9ecd4438e2618fa19f274fc4c4b33ca7f033a881acc974fd031d))) (br 98 (k 7 15 0x1274b48c919142a08bb6d6758d1a498df4da24e40a8498df61a2335d2169b352665353f9592b4cc99c7d664d459a7e96c351f7d9315349785b8447db69998695a162e4a727e0610abf4bd3f93c741169f92e57c345d5090ac9) (k 5 10 0x9592b3ed0b86b84868fa815042857622aa32857e3854ec9075566aa4fd2b42cc343dc296ae4d1))))))
(br 81
(br 82
(br 107 (k 6 10 0x24e8bb0cb313593a3270ccc68a6a8bc8c4092a4595e4fbec2ec9f3250a19ea6a3a559a88e9564e0eeb9344cf2d4c92ecfe4fd3753c61a3d3703) (br 104 (br 77 (k 5 11 0x2068f4fd2f48c9fc7c4be0691a4e85acccf206c724e23d3781b0cb5) (br 63 (k 3 6 0x2066da3c6b20d1f) (k 7 15 0x41c666e465672311e6391d2ac0d1f11f618552ae0727067d0c6dd6d4f16a638e4a1ab60f1551e127c5a3c47d0c8e17a8f298c73589bb3cab2bd0649c348561cec40e676276128edf4578dec75992d49e3f0b))) (br 89 (k 8 14 0x1729d58484cf46045eed4397d8fa4f47d474bd54e66276072724e3b93d49d134307e2793e22d1e678a2a4efb474baa866da3b1748c8e4f52d4749d2ac6496a4e3e97a0de8fa1c8fddc998fb273b82bced1d4242747d476de6f0facf2be321549d0b9968fa4ec848e93b3524e8e93a3ea04189020f25a95075130b27e4f48a96abd24663a432d0b25c98e9d2b81f9dc872068f33c562f48131c91cfd034c9038e90b4bd1f4fdb69b2869f9532f53f4d4b9918a29925ccfdf61024fd4d85534952f6164562ee1) (k 7 14 0xbb13b034fc8b25e8f99281a7edb18647b1c9fb1eb78fe4f92329f0b36c3f8de4fa0c819066b9b84cd674d54363c2d1714f85a6697b6c858fe2ac0d1e13b094e44fd7a4ea3b031865dc9c36d1ea78df0b4d85da4e6383b0b106479fc4e9545e93a8ea6e3e204592554d1b690cb440d368ca1670af44fa425ea75f6b9))))
(br 78
(br 89 (k 6 13 0x27b051d4bf3447d9a223e8595d754d8692452357837c9d721bd3d255194b53516b7d84933ac9336c499a7681cbe3abd05ecccfb938c7a1875516169909b1dd7a265a2db) (br 145 (br 156 (k 3 5 0x136578bf9daf4d7) (k 7 15 0x54cdb574bda869aa774b17a689925ca14c723a649a26391d5c825e6b5f9a226c854654e513ed7a4d50b5a9352f4631fd1942cb51a8b92d51303135a58b9428b92f51981cfc2771d5366a1c57a2fabd8c850afd8b3ee173321286a172d)) (k 6 12 0x99c74c91b63ba0640d362e5f640dae26681c75411a4c92650544d6c4ee3e4edf685885af67b31c226971f84a8a4d50b99a5a2acbf2f6074d17a5598e448c929ebd2ac8981a662f5b73f)))
(br 94
(br 83
(br 129 (k 5 9 0x1869518f53e869a953585378c9431fd372fd37091728ecfc8b) (k 7 15 0x28ebda87090b94d66259c845ccfc25ee1b0973334dd1514f4089fabaa5d4ca9aba6516a4cdf61227ee14662a8e87dd5d334fd390af70c566e2a22166a70c2470c561a42539212855cc8c5d8b348cfba893fa1a6a4d6671f1b65d98690a2b17))
(br 104 (k 6 13 0x82a04db48c4fd0347e12b690325d3f938578f4651c4b52663a424b92bcc35b527477622b25a9ba068fa2e93cbc15e84c2ca1c0d9e40d1f4b8b930e47970cab6ab25aa137d1238ca4f15) (br 92 (k 7 15 0x20461232184c34097423285a44ba2494f244b2244c2350591245d59c145992e828f669136438fb20d2e651034e5364386a04e3ba6c634888f11e3ba448720d66988f6751191fce1ae8af36e5a42c7f386ea7d0c396a129f8ce558849c3194f425d1f408ea9b5995d5d53f24f2d25a8ca6aa6c24f69512321859893191961285) (br 89 (br 134 (k 6 13 0x1433850b1473790eb9b0a6791d49e3e17882a04b52546924485238912147d47a6c849c28ea4e771c209afb48d0b4dd1f1325a87536bf) (br 71 (k 7 15 0xc2a6d3d2fd19454e112d938c959559849674d5c3610af7da866da07c30e25a90a4f4fbb5212708e19be644da3242d2738567b0e2c57ab29892d455c22327d134b584df44b64e8e8fb9da8649e6622e076f1574cd27859094edb753) (br 155 (k 7 15 0x49d3b4748f97f091f6909b72d0d25a8e23e93243abc93ab25f6122bd3f4bdc28ea0421d363b8735f91d49e32030b5466129fa5a2fd1914d5e458445f53584ab29893370a3a1f0ee23a812bd362557e3867a2d13e6797e578ec2337d4d612ac8fb4564e7092404a4d14c8b4082a1a8c22e8593a8e222d6a49c7142d324c5093852a57) (k 6 9 0x9faa296c9c3eadaaf56439919b284dbe96aacc2497a4e9aa2e85b8426d1f42e122fe621339797f2342dc24ce4f53)))) (k 7 14 0xb5214b08e68698e9748d1515e8f91e6390c578af40d8e7b09921299a44399c499a72daadea990b3861b235347d90d4ee473f2892340cfb213192672706b434439195693b862a3ed332b2648e32342c49df68f8e15453591a170d246999cc474af1ce46999f6c70717da16ab3d861a4e8e8e684a1b0326d1f1368cc8c4de128e93686c2d9ebf)))))
(br 90 (k 8 13 0x384995947dc142cd157da46212accd49981820a63354149da2e82ae50b115265758bb86ba5d016a04951735d59a4268cb442efa0a849eb25ca12819a82e503352884d8ee44acc91b5c2890264cd4ea24e8fa2e81a46a1df459a16754c8619446ba0493987591869982c345d53f186af4ce0a42d17709f44ee1a6888b9a30b50cc393886a6f2349e7e15735156d199868d14c1a7667c3461d3f9da2eb92ae071d) (br 130 (k 6 10 0x2fccf2669093336e7eba8aab9172911724b8fb4ccdb9f92d4485c97ee136d6667a544a8b34758e5595e2663da557e61a64999b62253f33c9736d2ad1) (k 7 15 0x81d3464a672719268c6431c7d919861f62ee107993a128a92712e5f9b66798e5d94e9b10993a2e45b0cd7649032e4618c364d0d5142e9a2ea84b24b91a45d212939d66a324c730c5f9f661c9c0c7acb24792864693c55c30d))))))
(br 71
(br 129
(br 94 (k 8 15 0xb327c7f0fea712263a944f87126d666d95612eb318e1bd0aa527caba8861a944da16b32af562cc9f2ac48a9515cc99c4d906559594d493d4cc726b0d586a24318e2e459c74d7338d74c486b331d21dd4b50c51fd4a09637902bf36d362ac972649b294b5618a52429f4644ed4142cd69b2323f9324dcf4951151c53e4d92abf6b85fa5f6f36ca8c363a8b24e9e89b1fe5e2953ba6a164ed3d8e8a6ab2395b4522867f26c2fd122ccd4599571d26a9bc2d6a4dd4d42c9da7b1d143476b285a6ab5d28529fc9b2d51d42f222943d0fa40932b5be8a533d313289eced5d1219da4e9ed949da7a9bd346dc744cd379095b33d4d9e9b7358cc2429cc736cfe4d86b98ac326c9f31c8713e63a5462b6c6d936639f6bfad8912e49b295594251d59875254a523a51554848beb22b0c85a59da3b195069a9d) (br 82 (k 8 15 0x53b0cb319e59b1c9e93ab908ea2c91275866795627a3ea3a852757223ab9344b363c644251d166ada74ab27095599ae6d95615645c747d2756a2ccdb63c2c5e537274c69b6a5a125125d8630d9e19d0922d561ae9a94253a2d0914e9d5a8c336cfb2858e7f03f9164e46f1953a6b6188b5a93e16a90b0dae2d5565985cb1c9d2d4ab35d0e13ab9344ab6da6c45aeaa888c9b468c554515551a68fa8e9214653ac5) (k 7 13 0x1152fa8aab61769ac51f430cd742e1a9ead49d50459879484bf1668117e5d0f35d4f56a0bab32bb315358a2cc975353a29a40b149d34cd42cd3153569a8897c38d1262ad9e58713e55a2c2ec2422d664ba0440a656a1a4b52fc618e6488ea4f8d24cacc9713d5994253d353b1d)))
(br 125
(br 153 (k 6 14 0xd723285b249a898c854b36cbf85ab20bed990f094ec4ad6663957274c4d73193135ce2bd242ae8bf2e66a95ad515054566bd2bcc72fe4e2fe7705) (br 99 (k 5 10 0x25a485176195e0a237a1c9559a949d10b0d23261d1949d364a97ebd0b320e4f05) (br 147 (br 161 (k 3 6 0x5ca8b174844dc352b) (br 97 (k 6 12 0x13a3cdecbd8ef9313a5283cd1d664d63e7314a26ab34e8f24316a3e8a13989aacd3a4f135a3ab621a3e2b9064c94a9712d5a93a529fc4e92a9883847149eac86d6d6f59942af) (k 7 15 0xc9073c9839e4c978664390c8c93c3996d7a57c9d2657e5445a9e59264d7b28e85a3e7326a95a2e47ce65bd98b5274ad92b48616bd126b92329e8fa52b255e0da1595ebd2ac994bacc22e95a431959a0c23ebd324bf599ae2fcc9294935782bd7a5f992b3218af35cbf29891274c641822f054bd7b255214ad7a55932b335d2f83))) (k 8 14 0x2fc9d93626d156489b2757eb318c5f9ae31e0c50d4e4d9b62ae97d4dae55882a6cd72ad72172cf41884a2abd36cab2656655d7f50d8f2128292d86a5690cbd1747c4665ebba2e8fe4d864bd1fbd842d054557abdd5ca19870d1532ccc39da8721242a1966bda1b2f47c8ac5ede971378490997a568b88c8fec360c98d0e422d4a59ca2a45c49a872fc386bc8439a96a1aba85c2452ce6f619252accc350edeaf))))
(br 109
(k 7 14 0x1454e8cec34851d0a59cabc8b272adb1d15056e968ba579360d43578af4b884d4d436388b26284d7d8f172a2a6e95abd4f2fe670b0a1618c32fd8e598529863998ec50e663cd54399c7c1129329e8fab6a6d4cada3f3313685acd7247ca6d3d8617aadb16bfa1ab353d1f8495b4ce630f)
(br 133
(br 89 (br 95 (k 6 12 0xce27885274872703683eaf244394264f7b13a5ab664aa8a8bab74b4cc5d49b2bd8a8290a6493ac708531d3657a668b) (br 74 (k 5 11 0x3848b424a5434bd2cf331474cd594864ea2a7670cac294e19593b85212a29c319) (k 7 15 0x23f094ed3149cb92bc18ea5a2a7698a4e5d16a4b52193893af4c5878ce0bd20eb690b45195786d4747d2150d63a1c908d15a8fa4292d4861a4e9e4578e163a3a908c9cb421d449d0a596aa2ce8d255ead4b25ca893ace9cc95abe4e47495c9d3b9989aa56adc9c8b2be1f05))) (k 7 13 0x3e9cc855293ab90a5534896899225572af0e6a1a7cd7112bf0d12d57a628b50c649c9d3333831a56b7d0d8320c9894b33578fe49d4b296b7d0c5eccd2eab18ea585a97f2724f5713e6bc3c5597e4fd2ca616d4b15e6b21cbf318afc18828f2c714acf2bce631cab2bcbf49a6c0534b99ed747e9687829d2d566394b5f8cf2fd062ac9aabd3731cbf4ae668b))
(br 97
(br 135 (k 6 13 0xab26d1917a829922ccc952da4cd8d6ae936b596b39a974d137311814869a2cc5e90252993695dc86ac2c1d36b28a8a519369143c1acd1593915225c32b20a9788fa4eb35366a1664bcd5155365733) (k 8 15 0xa5cec5a5b7a5ab6af31c5798ebdcac22e96566ea5798f151668b8cf9b9ae1668b95e43ad89d917ade4c4bd6fad92fc1aee193179ea437b18e90b1ebfa9e67d2c33ed6a58cf9d9ce861f51d15b4558a255421453b485662cd5b4557eaf0c73454a24d6620b97b497b233ab2fea3a2eaba3b4bada74465214370a476d247519add442956b82a2a8ccb6564ad350c7ada6ea1863a74af95c151930b212b6a1a6f094553199c9c13a9712e90a2f43a58972188bd2c6b07993cece64251614b4b6394b1ac84cec2134355a76970b3b45216285ed34b39aa2c318e25eb1e671f))
(br 77 (k 6 15 0x1fc6718caf0ce57a4c51c2f15c3398e932bf5b75e0a0f25294c6fa59834567a41642198931bd7e67a1eb3) (br 157 (k 5 10 0x17ec517e449a24b9594d4d1576b657b17270bf97e17abe2b85fe4eb667ace4f2b) (br 149 (br 135 (k 5 9 0x314e11c296ae412162ae4af1278356ca9a6a64cce4eb3) (br 147 (br 73 (k 5 9 0x8289e2952a908f2708e1638790e15ca54bf4855eb3) (br 89 (k 7 15 0x972bcab2be12f0e2ac432988a96c4b37d1c079a3a7d5f2fce6639835786cbf97ed7abe2f17f67cc9a87872fe5f9be8fab13e54ebe5f95f5b20a1e42b25caf5c8a29095c61caf82992414bf8ea6b330cecf) (k 4 9 0x121a8b32a58f296d4cb499f4326b33))) (k 1 1 0xb3))) (k 5 10 0x629cc875dd434d4a9947908294af424b75b9a95b3d8671e50955c9c50d474d64eb393584a630f)))))))))
(br 61
(br 66
(br 78
(br 100 (k 2 3 0xd7294c7) (k 6 15 0xfea724641b5c44acc21d7a52b442adae8ea4e59b141bc77484d10debd09b87b6d663f90e10533acd266b8fb36c7f5392eb90c521e4e0fab38e8bd1d4a514a7922572c7))
(br 132
(k 6 10 0x385352ccd12e4c913d475023a932649c2b51c242d3f3ed3340d5616a9b1fce18684d92e2cd031934a655caf4084812f5722ed56a5)
(br 69
(k 4 6 0x39154539f64cd56e12071d20642d1959956d7)
(br 159
(br 109 (k 4 6 0x29a6498b450c581a8a63b171d) (k 7 15 0x2cc172a28928698eb326c59aad4393cac4d57687a5e95ccc47576639372311f59926a194324d234ba6648cfe2cd434cd4548d8efb1220faa5254c528248eaa32a3221af5722e6c2a2843c753b48d4d4d61b03))
(br 186 (k 6 13 0x9aa0a8e9c30d5141957a8294aa78a52e50d988ab6b9c2a29035163a671354161a2694a9e8b52963a790e18694a9ea3a55) (br 168 (br 42 (k 4 6 0x4d49541431cd182c345c92b3d21b1d) (br 33 (k 4 7 0xb52070d10f40e1aab324939736116b45) (br 15 (k 6 10 0x434b5414a54f431d4599a071d0932ed0b9386d97eb926270a9ec71c3615166642cdb878872960667) (br 51 (br 109 (k 0 0 0x0) (k 6 15 0x17e8ca43275ec156b320c9393a730b1fc9731d0f25687a16a2ccc324d72fe4e9998efb2672329a5ea3a62a1b03)) (k 4 7 0x12121a64a553d23a86ad5050e12e87aa5))))) (k 4 6 0x4145296a82cf452a0a5ac7470a0b0d)))))))
(br 78 (k 6 9 0x10b1c57a6b82f61acc35d5e598c33f992a707da9c82294fb49e56694d748c873bb1457a3a25d951e52136c6a294d79e8eed1) (br 85 (k 6 9 0x1155d50951cb51091352d4a8da810c335d1da384d47502c509529ab2c84d19687f3867a30cc7344da31cc53463aa5) (br 99 (br 94 (k 3 6 0x27cc520cbb2bcbf) (k 6 15 0x19c6d22d2a3ca3a2252b26e1a2560ab33442469b3452b59a066d9f6c509b21d8a829273a8dabf04a94c895990621c951b57ebb17e3ea7caf)) (br 162 (k 5 10 0x1f43ca9a649c30d0e11d54d4761a475023eb14ac9c29689aa6a3a3ea942691d324756861ab5) (br 134 (k 7 15 0x3d17e1c4795d916951765395410e50986c535d764d09b051946d1664b93e751f4af15e9fa124c51d4243298a61246ea42cdb20c82b0c1f6ca84c8e5a49e2abd13b24efb40d23be8a8c25315e8ea1f6a1a8f7d1d59249c4dc0e3a27e554760ab5) (k 5 6 0x2d468a94c512a4d0fe4d98a38af4315764895e7d)))))))
(br 56
(br 76 (br 78 (k 5 10 0x62a1a48cb336d7b5921a5ed3424d866bc1435c792fc6b9dd3d8182a2796897eb32253f93a131d) (br 94 (k 7 15 0x2bca709b30d0f49e5ab78bb2d4ce2d45aa6d1648d5e0f4915d4cf454b5b09cc2fcd129e6eb099498a3a48d311865ad2a2a2ccaf1e92d41522167314756b0d03d456b23696a2d4825672a1b4fa8ea0462986c7) (k 7 13 0x14d324acc9ce11422ed4e559ae26c894ad662cd8e1fcaf22d2d6190b29cfb24ec370833916b3284d729c26d667964c344b4a117d3c94359868709866bc3481649213444d4369a2ccfa434818eb1435cbf5991223ab309a2ea42408fa9762c1455afa828bf2077d1c365166c9415219e86d2544acad2196850d27316b23eeda4ed2384df50586945079415664d94262c363ab5))) (br 78 (k 4 12 0xb3105236ba4ebd1d54d4151d1f509) (br 94 (k 7 15 0x1769b244bf29c9f31cab2ccdb16a2056622a40d669b55836a3282aad2210e70aacc709b1c9cd3e6727e2ccab29c9f6b922709038edd42ac9f3390e48833a6c55a1caca464e4ce3b5120636e76206393146b206a743dae2adc240c9b8ea2c4343faad3623a8112457194439ccab1ae70d854e20a8ca8e25aad2243) (k 6 10 0x8e84da430d5a9d48e8da4253d4756a4da044351d508f21f56ae104d1f56ac91c264a544f51d5f9a23858f05))))
(br 51
(br 66
(br 109 (k 6 10 0x2069f9669b0b32ad7a40d33529022acb32ed339dae45cd142cd7a2f5a25f9762948c8cabd205730910b99a071d) (br 93 (br 130 (k 6 10 0x3853b1664b94a2e50db499ea8c9c93939a18b9a872795cfc93a1650dae9dc849d90e4a97e5c9c333) (k 7 15 0x85a04e1265213244c9024be3ac50faa6a7b1523ad0a6ab49355ac345067a474a0cf4879a8b91a44121cda4f4b24f4509b5021666b97236a134d1727d6353d90a941651788a2ec346d1f53d535414c90d4266a425929521a63a4e7089b2944a906ab6b89b2649f6287d1648918a8143566bd)) (br 85 (k 7 12 0x9f2fd0f47c629660feb9314bf33e4e8bcac19f2795cec31459afe4e18c432cc934b916314b926aa3afe6663bec4a9276299e0c6b320ccf5f8bf9985e94b313851d63c2c2cc9a84e25a6d7a509324e83fae4b342c59b1ccf5288e9264ca6d8b03) (br 89 (br 99 (k 4 7 0x4d48726cc551462cc481a7f1d) (br 92 (k 5 11 0x11f4ad431272f8de8fa573348c978cf95a76a9a873f12b24cc6629369727ebfade9799f032570f) (k 7 15 0x4253b4c485a8695c9c2f46d488bd1b54a84a051d282a6d145ea3a45895ccc8b26685c0ce7370bd22c9743c81ac90b3169a2d4792866a3163a135a8b0ea3a7295a869dc9cfb22d0f82c3442d4a4d8a535d0b18c9b5e89b5f98a9d))) (k 6 14 0x42d7e6394a274a56ba2c9390b638a56ba6c93091a6d7e4492e6389b4f9265082fc635e8ea9b284d725c8124ccf5c89b27c5cb1d4b03)))))
(br 98 (k 8 15 0x40cdb0bf1569b47cc72f8bd21cc48195621d814cc7d2742f47d40926919382f6066da6c7d2466249c8b4cd0f6192745c3ea04950914c64e4598ea6c35c20bdc0a663ec9c618eacc5d90f6189b5066213655987595064e4892b70c549985a9087328a70b1cfa07990d14554b47da68774ea3a0c2289227331c9d5e89d2f51d1f5024752768a945593e4848729e68c16ee53d2b3471a40c9f30cbb1f4834ac489c2b3b08bb2acb33463e379b697) (br 78 (k 4 8 0x832247d21693afc6888eb46162a912318fab3) (br 94 (k 6 11 0x2ccfb3444acc67da064184acc61cacd77270b3534d19089f2be0a6d97f0b1225783ea546b414db398bb30cdb2d4bf2bcca25489144692b6651668a9f49186a6c689027f27e4fa06579865f8fec7) (br 90 (k 6 12 0x1215754220974385099ea542d0ca559345752b4a90290cb4328a9abaa122502559b48bc7415993bec7f50d23be8ea2cc414fc9782a3b0d) (k 7 15 0x968da9b19296a832711759a56e10975598e504c925c7f0ab1789a31f029b18ee19e8d109b5091268b1c688fe4d9c2ab142689ce9a136939c244accd135d3325e5aa50da409a31d1426b956579122854d35d661fd9e42d8e26cd76490b3ec6370c349f9122bc9b35d66709a2638599ae4daecaf31cc352c146b99e6395e82863acc638e69518e6d2054a7d))))))
(br 46
(br 66
(br 132 (k 6 12 0x9d294cf3442754a8e902b90bb43d233fa4e5361629c81a1e85aac99a1edb8c8ab32919176e1c8af42f53e4e94ac903854ebb2ad7a3e82966b039ea3ab5) (br 78 (k 5 15 0x14e55966d708cacda22cd8e64a94224694d5191e505474a1599f63a8c72fd26438932cdb6b9) (br 69 (k 6 13 0x9dc2d19514ab31ca099214b0343d33858b55066a8c881a662aa1f0b464c5b5886c2d0faba5ed705094e55c3e564ae66918bf5153385933435f6e125e95a462aca581a1b1d) (k 8 15 0x5eae51d1425ca62a2a3a9105aae489284d18588e3fa942fc835ea1ae117663863d346ba77353251d255058c9430cd2317e9310c515728eb6c4197eab3f9451f45e942911355aa0a40c8336d7ab916a86c74325ae2f5220d31893a1c4366aa692f8e8972557ab90a15d90655b5d8a17abb1f6ab70cfc8e88eacccf1c2c734450ae60a105599b6b931c2e5199ad356d18e64c84d10b3638e71d52954559124f85392eb95998e4c9a2102938932ca1b1d14e21d311d52e50cd45592663b858a6491d2e47d3856a2ecdb24c972acd727c29a5511c9ec84595c956b32d4c91722387270b1d4a79))))
(br 161 (k 6 15 0xbd2d4648ca50a0a2ad6b3f1ae6892a5acb431d4a8298a4dd6a55031ee75d1150d484639b74f4acd1628fa0a2d358a32c854a7916630d3b2451d538ab2cdae9d23a2f4e15396a2f5af09) (br 151 (k 6 13 0x29c7d254d129abea82274276b30d5b48ad15862753f9d90d9890f48dae8eb14599ae99a064fd3156df727102535094a8b32aca73ec7f24ec51f61ae1) (br 41 (br 98 (k 6 13 0xab15cc7114d123a8110f709af0d1868e8797094b5117b752066392e3f96b3f0d71a4a51f4f235c7d9f87c8694aa68fa550b37094a295ae8b) (k 6 15 0x1091c315067a3aa11b49535cd185822d42449a2c72a8fe255c2a514a7d0a15992a1957eb50d7295098598ebd)) (k 8 14 0x40d1f61a1e989ae8eb148ec2c6198e59b842fd87271a26b8a5274b51fe4e2950d1a244a744eafc5d966bd14ab585848d3ac34744ea3a5e8554aa947d24652b5d8a0f2b308b59956538fe95256b507f4a8daa57085e93a5ac2c308599e4e66396a294c335d164eb144594a22d2a5ab842f6b1a243dae21e5f9f6c34c4346067db5d1d628959f7511669d4b509938bb2d495912b3858b314e952d4a57085da9cbf35c2fcfb61a626ba3ac50fba893a96a132724e8e92284c2c4a96a52b84062ec4e96a550c32d6566897ec514a345ae8ea130b0bf599424a94a5ab842f57)))))
(br 41
(br 66
(br 132 (br 82 (k 5 15 0xa2d126d7a368facea7a8e9cd615148ea0426d7a67aac8e8faa697ab9) (k 6 13 0x384c904140ab2244559a491a3a81386324355914b224c84cb6ca22acb93289f64af486a7a164895ea3a4351d2f4ea4753226c956485daf47d475c2b5)) (br 69 (k 7 15 0x204a6a6a82c35370415657a268fa8a93586915628fb82b5c4c9934510b3157a3a8c52f69aa08bd9a828af5933118e4ed315e89b268d73e87d2f6162aa942ecc75e882d4c9531cda3ea8a86b8497a46958650ee62c36071d) (k 8 15 0xab2425f9b6bb5147f216a1a572714f2fe168c9c2938b73315985a5693a1a919b6b0c3c5c832c35535857a2e4bb324b35153752c0c1c35350cb37d92743e5618efb4ad0f99a464f52f13c952960620687a6db6475050bf36e069b23a5c956c54cc81c9c21c6b4d98a971ae86a630f21e99a46e11f6499b67f21cfc2ea9fc14c5868a52a2b9255155d67a18ea50b348d0286b163a314c92e4fa550b92ac3a4cd039a8b249c63c0d4a31e0a5a8b334489284b2a9a40e3a2866ac51c2952d61a2e4d12845998e64a9515254b59e8399ae70b14c9254b5268b3324a12e4b50b990a94fa79)))
(br 94 (k 6 10 0x276fb4ad0f0914d95e63d0c22cb518eaf1b4914dd446da56344d731e8631eda7f13153d3b1666b8cb09a9881a9b099b92d8698f0b1312065a9f9162543d8698ec5) (br 98 (br 62 (k 4 7 0x28a9092a2445540acc9f12a0c902a5) (br 142 (k 4 7 0xbf4be1a3998f0305556d6652a7f27) (k 7 15 0x9caa216b854514549d3118e82b2a0a952caa2b444c54aa2c84655894c55170898a1e4bb86ca4542d2ea45594b5ac89398670acc6ba9e9dcfe0b0d12a4c5456d9a258531454624c33862a93d653986df468a421921449782934b51d61a0aa5a8eb0d3447b6d0d2488ea5a95913b30d664bc14c92697d595051c32d5453f1ed746889734468b1c9a484a8a435d4fc9fd149fc561b4d))) (br 90 (k 6 10 0x20521095398cab6889409566d04d5990590a572d474ac8fb40d4348efa3a94342c9b8e8c34760b0d) (br 62 (k 5 9 0x2ecc32bc0da4aa8576578792bd66a51862548152c14d7) (k 7 15 0xdae118e558a0d4455a8b432b264a83273867a26c68c2c59c9c63a438924f7d286859a34d324a69924d3865a0f245a6c639fc688db63c2c6392ae136a942acd6166811426d3c90f1d15954536648793264e85861957154fc859f655b372743dc30d043acc899395ea7986708a12bca718eb335cd124e4db0c93c754b05))))))
(br 36
(br 66
(br 151 (k 7 14 0xb324c8ac9c868a7254c55e98e21a4ec24b93153159c8c5d9164856b3253f4dcec70a768ea432b10f49e6695aac4fe76a2972988bd2745e8fa9ea1ab5848b31cd31938bd2cd2199bec64a4e3266253535326122f4c58e9730308caf515849098e972db) (br 161 (k 6 13 0x13d4850536c324b5a585caf67a4aa423ecb38291d515b73f11d1f58a1f56a2d4d1829e4628b98295427a909b71924659e44c95e90d5647917a954f56b09043a9cd135cb35e98a639921d5729d) (br 171 (br 31 (k 6 11 0xbf16aa731cb981a6c831ae41c2ca290d4f51d224f22f51d458aa5caec5cb6c2750d84a8a275ae98972b3) (br 1 (k 6 14 0xa6b2aa0a6a82b5d452829acc431e071d17a5a93b271915e9655ac24275095eae45d97a43a0a85b844269a64acaa096a9a90235c8c8fe87a170949d7a18f0342cdb8e859af4935c8bb42dc233e0a2b) (k 7 15 0x61d3f274a98ca9b93a86a0ad751462cc431e071d1665e96a4ec9c5e9a25099e5391d5a9234cd275fc241cd095e89d3aae42e60a5a97ae10a72ccb9628431c28b193095e870a2c859c30923a795a8934cd0b36e0a0b991afca72cd3a2b))) (k 8 15 0x10b4ac4c5154d8fa6b973032963fade63a1e819cc40d4e6d97e434b95dc8c2f505274db4d8c73190331e1662acc959b62ed0f41839906bb42cdb9988698e5caecfb918b935e0626cc7598b321e3fa069faea4318a4d8ab70a2c4747d6292a829e44161a2e4fa9ea3a550c95e8e15ac249195659a74561928310d330c72e5767dc8c5c9af030bb4d98eb31661fd034fc8635c8726ce1458268fac5255053c8b32e4aa2f4b5848b34e8ac061551949cc51669b106e10d73849b4590f49c860fac5255053c8c5414b92a8bd2d6124e8ac2f6b))))
(br 151 (k 7 15 0x4f52d49c5653626d92564c9a18a12be4f0d08493b35e7ebb21eaf4d8fe2be4e63af45ec140ee9eaccd7176bf938be8ea1857a8ea0b0d25b37514ab4dad43253f2ad4e5f9666ba4e9d25a454972b3236191525e4e13693a7f0d1f6628e9236bb1416653942acc358ae1) (br 161 (k 6 12 0xcf30ca72ccc90ca4266e4b61a63af4754749f9a25ec142cd865e98e64a7410249a25666b91d20b0d50ad43b8b34fd234d9ae4fd274163a415c2c5) (br 171 (br 31 (k 6 13 0x1272a285a4f0d09b849ae8e9863fa4ebd414e10bf508614ccbb25d4e59b1440e6e40a8a5f4bd42d1d4161ab518a9ea4e9d) (br 1 (k 6 15 0x544b54142bcc74daf47d2744ec9c5d9ae9889b4164e8e986c517e8296a368ca3eb842128ea6d7a82adaa89035a93a31a4e8584e8e64bb0cd7629c22b) (k 6 12 0xaf49d512d5051f4578bb246af31d36bd274344d75057a8ea0a5a93b0b1ae98898a2a9b2750593a3a61b145ab84b691d2f5052764e2f491c34754750521a3997ab54da1630d3149cd74758a2d5c22b))) (br 181 (k 7 15 0x13b0b0a7869232ccc35ea0a3a8fa4fd6a9b13a7f18693a3a6bb14628fae113a15eb51669d85891a74fe48d41246bd47459c1495ad5364ecc3474d7629052d47d708ac4daa28590b82a2a2469b49c59c2d7a2569b15e4dc2d6a1fd3a2065da1ec34c461c9d1d35d8a204552d47d7080c4e96a2d4bd2761610b5d94f0d24661af51d17b052569f956b54d8879169b24e87b0cd7628bf414b51f5c217) (k 5 9 0x10b4acdb17a4e9c262acc4dacaa697a8ba3b0317a275926db0c8693a43d2d4fd1d629c323))))))
(br 31
(br 66
(br 78 (k 6 12 0x36d2b4d93ebd0fe6b98aa71035392e6bae4c709b35cb981a6663a4ebf1235fc2c26d4a4c909415594757a5f98a5c98eb318a3990e6b8c55997e6394aab) (br 132 (k 7 14 0x17659a64e13245392aac8a727d372ac53ae63207f4d92eb9149192fcdb1b70d288ab33cbf2ec67a32a7264ca19451464e1c8992bd05994e811657a17ebd28840956bd1f6ca166818e8bd5951d4c8ea649c2b50ab1cc81344b95e89a3e8afaa22aa32a68799ac0d0f49e7a2e4ab4dd1f49e3aa5) (k 8 15 0xb326cab286bf94b4b23a5acf45ecbc52a1b210c5558c55993c81a665d96abf16187a67051455ca3adb043aec4d98aab36c338186b36e4624664aec99a06a3aacdb3189716c40972bb43cc7598559674b17a8a96b3d0653596655cbc99c845993c7d96699c149b8b9a2b6c873f105314e1868a51b682ae495455759e8c74150d3163a3e9543152759487385352d42e52e449a25a98f058694a18e64a95052d67a0ab29d6a52c0c5acce3a3e9e44344161a9e8fb3b21b454d88697abb42cfb18f3370855c0e3a8b)))
(br 161 (k 7 14 0x28470a9cb30d135cfe4b44d1f4268fa813453670a9468c745dc1487a0693a7e84884cb46114e599a3752461a1fe6e63af44494259ad4408ea348bb43d3331d27968a55acc948cdb9f8a72d4a51f4f21370d484538fa4153cd12ab14419032ad4e6b90b315669d) (br 151 (k 7 14 0x48d4b2d14a68cf47d4750d0e6459225798ebd4147da1e435374fe4681956b50735954aa7a4640cbb4cd0f6193b48e621cdae2629fc0e3ac50c7618fb30ce68191d4c4c5919fc40b325a93d45d2a255051f61ae120727) (br 191 (k 7 13 0x47d474fd3745d2b43d0b36c10e82becdb43d1d4d92b70909213591bc84dac57d1cc936e16b327649d4a649b6c309135d8aa8a4e4d94d8593d2fe3b0321a8e9314758a314fe294b5315374d937435c323) (br 201 (k 7 14 0x2cd332f68babe85a828ec0c87a17951ae5fa6e95d4c708fe62ade414e19f8e15fbec9097ecf2169d1f685c9c6b881d3cbf184919dd2b3ed8a2771f4dd2b43ca597f234d857cc4d74251d858bf414951f496a94b5708c33ed0342e4f6b) (br 211 (k 7 15 0x87a0c879b6c32cc85ccc5d9f6315863aa57230d762a4e85c0c324db619664fd0f919272470b998c542e062b2be47536416164c4d76293370dd45058a3f93631646859c3390fa3ec629a3674acbfa984aa063fa04ae204ca1fd0329e679cc659b87d42d1d314b5a28bb2fc4aacc651b4752bc7d256d2a2a96af50520ab58689b18ab324ebf638c542d3d49d3b57) (br 221 (k 7 13 0xfb24e87a0c6db0c85acc85a4f3326e708bf6292b85c8c9f8fe93c0c4acdb4fea64ad66c1927998e11fcc542e4627ec542e062b0b52761642c9fc8d364c58a4cdc37513135d8a939234da16315c339095d4c613ed8a29e67c8d0f57d6d4d863e55533eccf85881195454dcc7435c230d032764f57) (br 171 (k 7 15 0x12d2f47d1ae53b2e4f4d1b3a565fd4c2547f4095c2d5026521681a4e22c6940c7f2b8cb371593867a3aa5a3ea3a6296b450955d96640d275f8ca368ea57a0a3e8849237569485a0b2d4557a2477d1d51d4156b0d12330d034d8c5598c5414bd5fb1c6b95362a169ea4e9d) (k 7 13 0x13b0b166c190f4198621e9561cd791a6c6190b91a067f10d4a8fa5ab8498a9a59a2a40e7e20731454a51f4f22f51d4593a564bf91b14419b643d8642d664554b4fd0f9187742d3d49e661f69fb155f49d0b818ac6b9f6afada2749535cd18590b43c8330ca890f85c8d3617e4dcc58a3ed3370dd45eafa0bd671f6824fe0a31cb55747d315c339)))))))))
(br 151
(br 26
(k 7 13 0x1512fc63aa257b44a1151539436d2766195e509ae6898e29c81b44ff4309d618a59d922988bb41481a94c38e90f48c5faedaec51863ba668195b4c5f66457f270c531d2b45d021573d1b47d4a8951946d1d47d86b845292a86a0a12e55ae47d35d3b3185e94a87c254f4ed1d8c82f6129faec932aca1cecfe246d72458a26a9095733286a7c0c5f9ae2fc7f55bee4e17abb3edc285)
(br 21
(br 66 (k 7 15 0x97464bb8485dc267e8ac8d274ec599262ce4e18ab391ccc16a9b3147322c93538c92f49d2e5275f99e6389b59c0c4fcb3454cf29ea5819769daac9389e3f93f19331294cf818ab22cc62fcbb40e66919034cd2739909515310e72759bec0b981a1e4592e9b1ce12a2a3a40c734cd439da9edb) (br 147 (k 4 5 0x4ec5fc0c2f662adbec59a2b33) (br 112 (k 4 7 0xc5664b52544aa0a328da3a8fb0d) (k 7 15 0x7324c598da678a71a2af5e891d4c693454a828732ad6a9b0fb47cb54da676d09b5284a3289b3a8bd4a96a8293b51039a06a52bd1d2f5052d5364ea67430639a33d4b54aa6a3a86a0a3a8fa15c4a994735a954344c7a198c9d84bd4d233ed866b94d5b47d2f5514fe6240e3ac5))))
(br 16
(k 8 15 0x12aa7284d15b4208c65092a31d662cda26bd0caca9a4f52d52a3a8285d8ff532bc91a073725b0d31d7a28687c35451ccab5aa6c4ee5a21ec335e1a5e8972cc774ea3ac5206998d73984d9aec340d333ee8687c9c1f69586b8490a4e84a7e13a5c9c263c3cab24c909572799a562f48c98ab32129fa6e464845c8bd43612bb21a172cf4c6434b5142ed7a24e4259cfc39967270e13157a2f54d90ccdf616b2717b311564e8ab5ec745e9a2649424ec244ea825eae4484411e45f4d8fea51925e972c58191d09b53c5f1cd7a3454b0913a53d095eae5b685)
(br 11
(k 8 15 0xd135cc702f534c9868a8adabb24491a1eaf31d7a2ed0f1ccab31cd122d4a8290d514ab5aa6c3988e2ec9743d8620696a6e7648dae1f4bd98a3ac515b53cd72fd862fe064fd3156df62cd5b9990343eaf2710263a464758acc96a4f46d1f52a5d52d15e45a54651d46d4147d86b8452a1a4aa0a176871f78b1a2d74ecc6166bb1cc9710e4b94e172bb1ccbe6d89d2d57f0317b54606424d731e7e8ac8c84a626bc3d360c981a4731246d72e426c5f2ccbf81c758a4244ce129dbed171b695c3e324fc56d66b4a2b331666395667a9e53d7f0312e2cd365f9ae55bee4e21a5eaec7da6c95aadc285)
(br 6 (k 6 10 0x24f334ac5e9094c567231095d8b34ee6617a55aee4e24c6348cfe45bec408eaa6a822773f16b092748b5e9920d63ca6c5552c0c2f4c92ee128e8fa31d4a48c932cd72db) (br 1 (k 8 15 0x12750c2b30f599564984d6e65dab6a1accab93ccc87cac2f59f21ad753d762cd162cd0d344c74ad3f45537230979fadea58b612659c257617a59aed3555c26c633157721398bd2ccd0a9b2199899aecb49ce4efb0b53153d2751d505021573f09b5399e5d967091569d22d7a2d4a117e9d6480bd0e31c9729cf22fa6c4d9fd4b0304da9e2f8e7094747d212b92ed7a498bb474b95050214309648bb29cd12cd4adb) (br 66 (br 109 (k 5 10 0x8ca9cb35e9922cda25fc242754a40a1a1669d4257ab924626cbf81a671d) (k 8 15 0x12149d0916653cfc4e9727098e2ce3e559262cc59cd48ac864f3321f2b2624e89746486aee12177099f9098a862ace672329618ce1314e63f931514b90635ed675e9669aa1b095d9315153b28659c2484a5c7f9f86d2cc7321b4393893acca99724e8bb9faf49fa9b2199bec10e3baec49a9c5eaacc704322cc95e93a5aafd0f4d8bf17e678e62f4bf55927095444990c551569d3f840932b517e68972bd274c62cd4f3ecbf2545ac34848b32fe7ebd2764e0bd326629da3a9b2e450a458b03)) (br 171 (k 6 12 0xfb17696a7e29b7b81a4687a6c176fb4ddb47d8b5415375117a6ba3a969454c4d7a98d77db1481a1f2712a2ccbb1f61ae1) (br 186 (k 6 14 0xbd414b5254a135cd131c3b8bd274ab5397e689fc5054a64ab28e8c986909485152bc95c3d3f40cc75e88ec34732ad6a82a6c266c3ac84bb0cc7a7a8a98b144aa1ae1) (br 201 (k 7 14 0xd727698a3a7f242688fab68a596a3a3261a22c73195372bc969230d31d7a82832c34732ad6a9b10f4da9e2cd7e9591d30cd73b91d2f52d308c34ccd77db14cc96a4aa1ae11365f8ab99a062ccc8afdf727) (k 7 15 0x36ca8a9ca123ed15b4324bd33d4e31d66689af430c930cab31cd152a3a1952d14ec98689fd4c81cdc4ed6d9691648c34c75e848eb28ec34819ccab5aa0a9b25a8aa629fa568ba1e918d7474bd4b4c248df6c512b59a2e6398a4a8954147d86b84a59f69f99e2ed3d8aa6727)))))))))))
(br 161
(br 26
(k 8 15 0xbb18ce10c67098e2ad5331e563ba7ab33ec2ae7aa7b5c52a1a63a0a4a97ad114a36a3a5aa846188331e9e1dc6b208619dee64fd23959a2c50fa9981caccfb344d7858c320c9f29caa30cd7318a57086bd3c539f66b9052b3458a170c92f4cf538774ad8a38430ce18693aa998f2b24e7759855cf54f6b8b7a1aa2d2c4347cc7688ac49d2b5994e6885ad7535434d13c8d11e67a2d4c94f432612bd2752a0c752a1b4d2b2bd3245e98b359087dcfc86972689e45c9560a2e43fc253b6d8b33ec2a93a951a24acf462992689e44fd7a648bd3166b2127f052129db6c5685)
(br 21
(br 66 (k 7 14 0x20699937a5a1ca2cf521414db0aba592a475352567a909456d92b36e0b3f0e186a6e99a8a4d4e148d054767f7523a8285ccf5754754a5511d1f58a2ccd1828b317d235a91d1f4c9529e40a4909b719194513257a48d315a8bd3454b0914e5c8be27d1f59a469d) (k 7 15 0x6d2cc4b47d18e6dcc855a8b3d5b78207a36cf47d4b502566422bda2a547461c1484a7e9b8a73461a63af44d8ee559ae1349559ad45296a1e8ea3489b53d2b3465a2632dba8919fc972467e4854d1c30d2071d1f4f21763998e9b1052b344aac512b629a24ccaf40d3f5392b0a71de96909b6d14f5669d))
(br 16
(br 66 (br 1 (k 6 12 0x127434db2ad37514649c24c4e19a93d8ea0a9191d515b73f18a5c9544161a17d1f8e9e4114fb5e98a6399221c935ca742ecc952a1a27a909b7195a4e13257a21b211e56b09) (k 6 15 0xa736cc735d3f062942bb9f9663992e4fd8e6b8c7a797c204ab5d92e63a7c2ee6691a16559b71f10d31d661e50d31cb95d90955c3c15cab2191d414aacf)) (k 7 15 0xc33844fcd1425219e8d1484c93865aa6a9468c745d9870504d599426bad48f8ca84a7e4266e2bc7f2d61a63af418c55599f66b86353a74154fe5a92e434f21a53ac50f25784dcf52d534e152a3a30e0a09ab3284d75a8398dabb25caf31d7a18d3a1ac619dd2b0f25a93e9b3458a17))
(br 11 (k 8 14 0x2cccf30ce10f2c90aa3461643d3f33d3631c9570a951d055a957661c14254895993d509aeb512e488972d49186a6e42d5e63af4858ee7d9ae538d131a741dc6b29c2ad4e4135e9e43d3f1229f4d89f9590f27da2c51666d89d63a1229c4bb6cd731c6397e9eb785ca8abb28a9736cc735c6b93e7e0c581aac7306d408e655aec7db1d3e1355d9573348d0b36e3e29ca998e86a56b30ae329038698e5caec4ea12ab87893a1e8190cc714a829559e85) (br 6 (k 6 12 0x12eb32ac930b317d8a6496a529e45ecf43499270a544eb1a46555564b55e90264c849f8f22a93b052125c8c72fa9e40cc725d3647e76db) (br 66 (k 7 12 0x4ccfb21a9bd2ca2cf521414db0c77da3a9586bd2c9acf49581a46475456dcfc24f1d1347d6296a2e4992d4d18287d529e423ab32858a829721733d4754a5513b49cfb5e98a638b336c6321c34a4d7264a741f670a9cd75e8bd59859af56a2949d649a24845292a81232b4af57309) (br 78 (k 4 7 0x18e61accfb0eec50c63ecc347d8aa7156d7) (br 98 (k 6 11 0x325052d436d3649e9e959a32d1315165b7504d2d50234d442ec9a5163a1284d1e96a434b34a94a242c73e9e452966b9882959a255) (k 6 15 0x2cccf30cc93841b66db69174ed3f48e7a9693d1932d4a92d68a42484d1a6a9468c744092a68c1425489598bb33d42475aeb510f4da3e84a7e4b46123a1fe1375244b58692d47d099b98ebd)))))))))
(br 171
(br 26
(br 76 (k 7 14 0xbf35ca13456d0a39518ea5ab395a764ae0624c8325c7f7d8af4b577270b0a9ebd2d5ae24e8e9b72b598908f26daccc768c2c5152752a628e853904bf345ae27586c518543576859f6e10a3a3ab395a765da062fdf609536e56b30bbb0a9e59b5c5998ed185905256209a2a50bb2097e68b5c5fb0d8a34491afcfe2ed0b3edc203) (k 7 15 0xbf3ecbb0b92ed4a8aa1a4aa0a552126b98c5d99e2ccd74f98f0b17a64a628e922c513a84c9c5db848ca4e2ce16628fe849c240c8b3ec3ca7e2a916bb0f24a97eb321662b6f4e1547922d091929da68ac13f1d4083592a5facc8598a8b2ed7a166d74259213a5ec848ccf47f2429e93c639e54a3ee0a315b62edc203))
(br 21
(br 76 (br 133 (k 4 6 0xc520c49976a7b5cd123a36e56b3) (k 7 15 0x40d1743c9fa5635d3b4764654e1e9b22e99db453942688a6c8d41475054da67510a596a9a428fa8ea1a828735aada551426b9a2b698c25d5391a56999538ba1e4c4a535d1d308c335df6c51172ec61c7505958c34ce764cdf62750981c9c31d0d5d966435f6e1)) (br 109 (k 3 4 0x9f29c36a2abf21eb3) (br 93 (k 5 11 0x43c9090e5f92a82d444cd17990e135d177527a5f92a82cfc5510232a1a79) (br 133 (k 3 4 0x24cc70f295a32b3) (br 125 (k 4 9 0x5398e67c0d3319e639cc6320c5f99eb3) (br 145 (k 4 6 0x172bf31ccf13631a323aa56b3) (k 6 15 0x11d24e49d4f33d4b43d3f4ae6a33d67a990f4ae9a52d278e86b22e2f0314e9f86d5f99f3b11d54d4d4ee0733)))))))
(br 76 (k 7 13 0x4ac9340c5faecfb133a8a129692e3921e63256619277d95149e068792d1869dded1d454a52d6469b127474db16a148fa9b126895988953d422bcb52cc67a6d4f6b867abcc768c2c458e68792e63863afd0fa9840d2d42e769b294d7474c24b49d2fe4e0de9b65d2b18ebf7db14a9afab78ca2568a12b2b4fc9f9b885b15052958e2fc954161ae1) (k 7 15 0x1454744d66e9fa4e9592b52d278e8bf8bc0c2cc9b27c4da9cbf33e0693cec4754d81ccc26d2b13c8b5f99e6389b4645f9d52b59c8c31cd72fade378734ccb313c4ea2cc75f863a6ce167bec599264d89743d3e6789f63c2c0e6639667da56bf25d3687b6c829b64f97e1ae81514c94c44098ea5474e1459195b5514d4c53867e24c9f114c92550523aa53c88ea94aabb))))
(br 26 (k 7 12 0x11d1f5154349d12a8293b190f245a124ec2c8493a7f0756b922c5156e112b819092bcd7a8ada15ebf17e95acca123ad1858a11f424d7759ab69899f0b9392b52d034ecfb30c86aec868db255a30b2a85e93aa50f2a0a0a52c745fb0c52b5d8a575851b43ea54628fa4ac35c299) (k 8 14 0x95c0c2557e5394268d456d0b52bccf5f84aafd2b5991d68c2c7d8fa266c08fab356d3133e172717e6893d3372d4750d1d4b52747d939544fdf6a99b6166418e6a998727958fb36e3e878bd294b591a6c8b992638a7414a52bd2a194ab5ab8422b0d24f1d1f4f2ba88e8fa799f8bb5bc7343d4b49d3331e5a2b282c356d0b45da06639354d4747d2a859c3481c74bd17a59d4d162cd234eb1481a665d8ab36e1e20b0d4f51d1f48694a8ee64aa42d1931463a8b1d14e55b849b45862acd234545c9c295414a53c891aa69da66bb3ecdb127409725592363acc36cbf3f92a8aa1a938aa2e4ab3258b039f90d1664f9565caf45593670ad45993668a96122944598e62936b31f64d96663c8d3a85)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 0 := hmem (146, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, false), (147, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
    ClosedState 116 238 (0x100089000000000000000000000000000, 0x401085c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x100081000080000000000000000000000, 0x401085c768601000000000000000000000000) ∧
    ClosedState 116 238 (0x100081000000000000000000000000000, 0x8401085c768601080000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 90
(br 129
(br 159 (k 6 14 0x43dbd45b3a9e2aca32cc29d72b7d2e863b8ab2cd362e57f1d04dae5458ecac0ea5ba6e3a3e840c75730d2570b15b2ad3b5997f17) (br 78 (k 6 12 0x8b96652cd452cf44c93652b74295bb2f1bb2b1779a8c3294996ec3d0b256899930d0b95dc9b5994b1d) (k 8 15 0x1731d3ed0f42d170fb599264d96f130b93ed5661a1c47536959f685afc1372f8984dcbd2b87a163762e43456d163a2722ea953d1d4204a56ea7a56cd4c5172989924cc34a29023761b1dba8af9612e5372b53dbacd4c526a64c3490a7b1dd5864a8f0d42d1721b1d26a3e89aa04a5555ba9e8c9868cf5dd314363b75cc885961324b9206eb353144c66a468c364c351dc3954174719a82e44d194bb35ae91a3e8c9568127352e8e26d2347d2b58a3847094b159e899161174879aa04a56e8a1db5bd5d4d113787186ab05dba9364289256ae63a264374b34dc747d13d8eaa64554b9ac4c5c66a46ab240ae61a79)))
(br 133
(br 85 (k 5 11 0x3844d559434e15c9ba56bec90cac5291d43572569273fdba2e4e167a3c414a56896e9b) (br 93 (k 5 7 0x1bb270b9434ef1f12b2b0da4494a6ea6c4d9c2989babf) (k 7 15 0xaf27c2bcb968a9e64ab62e4dd2b4b7324d189913384b935844ce196a1ab9264b7324ee0ad68a1ca5324b98f8c97d8b93757ea31726888d2657e578d15b8989ba52d0c6e98c52a0a734fa6c26c70bed3e54d466490544d6e2248693aaf12a9b3857e93)))
(br 125
(br 134 (k 7 15 0x1727514566455544ea5c8e48adc4899ff890a8ae345166b94c4ea5124e21e267f895ce5728124e4d55351e2a90b243764e95a6244d2b8a856c9d1548593591130ad5d9ba62bfeb23fea6324ffa3a644fdfe97849976a3cfd5b13e5595eb3938a28fb2d49e2705) (br 138 (k 5 10 0xff27f452bc368fa9ea5b051356899e7526a8d2643f99e46a944f902c9) (br 137 (k 6 10 0x5197e4d8dd4c5274acd42fd535319e62972b308d294ff9aab228a9bcb5273fe0ad10812e45ca948d9a9fe2ba46cd6b24c99321) (br 130 (k 5 9 0xbf70acc9b254d14ec33d5e4ed4a4fdff2109f9676d5764327) (k 6 15 0xacaea5d4a59997d9ca4f350e149e6a3865f2d3745b4dd1fe38cb44b5727f9753d1724d9a26ea7a2e89fb767242a942e53d9f94a67a366a07146abb35376b24c99321)))))
(br 137 (br 89 (k 8 15 0x4b5553751515e274a92849712eb08ee81618154ea8b98ac326d273522a2bc732e45fa846d9ad644492e4a885498288bac33151e9b8288e22eb0cc54e8e64087d2bc7367c145158624c8967c744b92a9b95b2551e584bf1dd0256c3d4bc56a559e4dc9d49b844093a1ec6b274971dc5d24d8649d435786d4ad2123b0d21ac34d81ca6ccf39a64479424991f1ed2b56c5cccc7d9384ad1ecf344b95489d1ccb94d88f1cc9aae5c2a5) (br 77 (k 5 9 0x2626ecd497ab212ac99aa0a8ec35210a16194e5faa482a3a4694ad1) (br 73 (k 6 12 0xff23cbf0a754a4268a1a8b8bfe9863bf8a72fc68b3c974b1ba4151d868dd3162e47642275a243517346b66b1053251d8695225f7b0d76709c77689353fe4218a5fd15614362e7b) (br 57 (k 4 5 0x34517254688ee6b14e7b) (k 8 15 0x8693a8f24286a2e68a8cbaa924cb16bd85caa517344950d8d12fca7b589631425c959aa42b96196c90a2e5481dc84d125aa945d4645c973b0863f9a22428ba1a68a8c960af1e92a97a8cb6630533f8a1374af67a6615e435ed331d8972dc86a3c972b1c25c86d2544ca3add12aa7b14b9619ac2e4ee5b92a6e9426799218c775397e3fc9a99282a3b0d161224bf40c5c4d4c543505a88f2414c99693a9512e2a8ce4365a771315f98a50aa5867b))))) (br 149 (k 8 14 0x909318ea1ab92dc7094a57aa6cf23a47473469924c89f7087729d4a7faec254bfb18b922e7faee667b06b4f9525f88d4a8d127ca9255569b04b9dcbf8b93643d214544ca8290b752a6544092bad2344aa7a5f91b3522ac94761a25453314a126cadafd52c326a5293522b591f49b26a8aa5ae122a96a64a58f89e8f2ac97f278e88ec9e42474a9a5e998688aa4e9895f3522b1d22a8eb84275c23985d61a643ca962e035a058693a7698937352648aa961eb3) (k 8 15 0xe114d21474ad0fa474a9499562a54ad11354762e90a5ab9132708e6bf17252c7d0f0a52e44097255aa4951c24d972b38f859a5ea1a96a4c7e3a0a539902b327d218aa1a0e69ba4e770e139a4e9dacc205c28ea1a39972bf8b8b325ab92ad338792143ca7ccd0d7faec3763e47e42112b0c7e2e1215c9431f548226b6cd8b952ee69bb1622557170ee44c7d0f5988bd6d6b28f4b0778b9ad7e414dd4f547324598b3515594e66a376431f47449e0aa39278e9929ac344c566679bb0f08f2c63c9dd1fa58b6112b3559771723affa189bc8490c7c59cd48fa5a8aa54a91525cc6ec7d670f1129e95214b3d225663751d414b0a73352c7595fc5e76c3))))))
(br 150
(br 86
(br 142 (k 7 14 0xb33452b08799a5641966a19332868328d31a7b6c4ac9b36c6d9266e4acb3324cf478a325e5769ec8a6c52b6d8e2cc894e89b36d731309894ab9286c744db618edb9985798e64b6cb722e5631c8b2dd565dbfc9a95268b22c190655c2fcfdb636d3355d5f898d110e358bec7052a8d8e6dc4ece69c893863e14a58d33a68c6db2ecab958db5fc2c85a5f27) (br 100 (k 7 15 0x4c61aa3a4ea367d4b59d1f2fc4548acd531136ff14b9899f0b8684394aa320c86a6d8f134ed330dd2948d8992a1524aa1a70c4d372b0a38ca2a87828c9fa1a7eb3bfe168f9451a4629f4a72ca18eff86cc515899134555e18e2ec4d0f45463c7d4adb) (br 112 (k 6 9 0x28c9a9b43aa6a5b94a62a2c5b97e5da8a9aaa4499565296e2fd8a5dacc2e696559669e8b92cd469f) (br 154 (k 8 15 0x4fd0471624639fe5510d124599c6e2a0d146396f090da25e9b2ad9eb91410244fdc4c2059c4ee365504a0d3c9f3ca945158e5146d6297e84889956cf5c836e9eb293eb9314d118e4f9e54a390aa6e8c28494a549146395e5b98a33ca35c851882d11b475116612ca459664f9e54a5110933d0e4fccf28d7217651ae45996e6113e599e54a5d24e89a124ad0b52e9ab8a76558455fe93a121ba875c626c72bcb32dc9f89f52ae4bf3a9a4548db5c9155d96e6297e8d) (br 160 (br 58 (k 5 9 0x25e9b3fcaf09fa6cab28d8e59a56146c74fcaf2cd2aa5) (br 52 (k 5 9 0x3fd0923e68a2684d151508ac513f4acdb27ee244d715f4b93689f9b70b49d2a1fda2a5) (k 7 15 0x26d133fcaf5b489a3f454245c87f309324acdb26d2718e7f4a96527c89b889f226921664f9e45ba2462154652643168a942beca62a2aa2a1218e4f9e44fd2495264b90dad1528e4368c26886d249524491404391e45b1cda2ac8b9919449d8e55b454a1b5721a2652768a511fe84889b1d272ccb72e493b454a5d))) (k 6 14 0xbf46509262849730f47d1505ccecff4be26939853461e8a887a128fa2a951b4d1a69134550f12b4dc4844c2cdb3454dbea920db14659cecff89d96e2a5))))))
(br 110
(br 142 (k 6 10 0x28ab2a6a32aa4753143f96e858909a3756c4ba9d8a4a6b99197125169aa5216618ff42e5626ed11fe9bcae2699) (br 100 (k 6 12 0x28caf294a0a5e2b72f868952966a90c4d3b052b1d2161ccc3599e05745a6713484a52fcaf61cac27ca354895a1a9a953134856e16e9b5fc2c296165153753676bb) (br 154 (k 6 13 0x55388922286a9d10eb6b144d9fea90d244c89c850b43eea1645118469c48b6b33133fd2b2770f42d27b08a2c7e9a9ca941cd665796e47d0b5f8495372a24eb327cc7528a54a89ca94815b58a75) (br 166 (k 5 8 0x43c47ca2a772b859fe484874be1ea51451d5318fa1341) (k 7 15 0x6161697c4d0f24ea3a12b3216d14ad3f0ff9582a4bb4528a4aabb65314629d468a76152614c55d5022cb1d2bc4a962612b4be8a93a94c314f2fd8e68abb138f9432cb272bb1384862a64893462b4113b3fe268485156d4c94ad88a5ce8a55b71229545b0c4d09099529a284a62a2c7d15a08e371)))))
(br 98
(br 166
(k 7 13 0x95ced7705291adb5c88f61d3c63a5731384486560e6b3998c32e57628345141a791ab92871d0a7a94c9a0a3aa8cc5b71f0a7b6d37a9a96998a946686294b9232a713390a3a8c8d6bb0528da4bc86a6a1a6e564d519454b3c8490a32a961bfc5d87fa83434d850d3645c856714a5d96e5ca628eb6e564c4e18f97f0b17e13e1b57657bfcc72e64231e0a7084850b4d54b453863e1728d386321b663bfe2afb)
(br 156
(k 7 13 0x44d2751d0b04cafa54e7713528afa95651d573412342b6a545626b1a16939132328ab6cbf52e76afcd48a8638db31cca625374ed371342d275290b44cfb05049c4d4a5f96e5d88c97f135994b9593ee11c331)
(br 56 (k 6 13 0x25d3f4156d2747fa64828fa8d0b35493a469326951427f7940992469714e8b3454d256d3f2ce8b350db9f89f59a2b1d2762663b31166102b331c9f435321770d27d1ae1) (br 36 (k 6 14 0x859866dadc9fa3a9892ea929c9d9133860ab31b642cfb9f83bc15355989f2cc958ae246d905ad89722c8358d531ed3b4cd2b36e7e26ae11b70559a2b61) (br 76 (br 89 (k 5 9 0x2950d4554120b1f43c594e1a0a5e82c4c186271d256898fb27) (k 7 15 0x2a4bb14385a6695905385f66dcfc5393e1dd272f8a3310c336d6e7d8d136d4e4fc545b93e53a5c48586999061b6688d14860a3d1b63b916c94744acd1a08b49d398a8c151dde8db3453f485711cc7d4772244c28ade9db634123e90b0a9fe257d312beb251da7897c4d0f49cb3c2c85e6c972167d476ca31dc2a5)) (br 196 (k 4 8 0x85a3e70a9490a3286a3e70cfcb31c315) (br 206 (k 5 10 0x1454a5cb224fd0457f4ede8b98693f3541485a3289a565fb851d) (br 216 (k 5 13 0x5aa514a5ca741a51a4e84ce4285a2aff47cc349d4a3e89d295c23857361) (k 7 15 0x45594b88c94ea944553fbc915a08a5b8cd44f94a5fb846194b05232998fa2870b4cd2b10e9d9c2a0a0afb2be82a76db9fad250ca71b6a5cacfb49c10a0a70c7c4d487409924fd85b897182c854a1526394efb14e9326d2b256c310f42d4a5b94e3eb6d2e276afcd5414145fa0a86b8566505053862a0ff53d27134ea1932149d0b9d8a7a047982a9447d4b451f48f8819a91ab911a5fb841b61)))))))))
(br 134 (k 7 12 0x30cb91455ca7412b61accbf29d3a689515c5894fce1272b8b128d5ccd411a9a8db1336d4e3eb242266d9f6b32fca74e9a305186638c48e3055481759e4ba7f890d4810bf1add57209e53acd3f4c885afd9295) (br 138 (k 5 12 0x991395353509ab1e26e10fb272dd662cc7f226b72bd276884daecb733d4ea53247d97e8d) (br 130 (k 7 14 0xa708953552bf30ccf3443fcba1a869388faa2a9a2ccc328abf4c8bf31da2951274e57655826d8e26d9f134752143c8998e9d97690bed275991321689adc89a42879f693accaf68887aeccf53a9444cfb1121c2c8a731349e7ac3598505671322632c75455f94e9d) (k 7 15 0xd11322ccaa3469b451662cd7e750d14acdb9f99459cd429cfe2ad6e858c70a08d2a92deead8ae4b316ea72e8a916535257852cca7c48b72acaf13654a4eb329d32286b9286a8c7c95c2e9aa50ca3aa6a27e9593ed8a42b95349b3454a8d)))))))
(br 130
(br 78
(br 97 (k 7 14 0x1190bf2a69eaccdd89a972f3fc5f94f2ccbf505458f8bf97855a77178c8db31e3a3744e67ab32fe267fccc4d50d8f889ae6a1956a5acd3b97a2f0f09cace6a548a5acca98b89b50d5352e1a1363694a4cc4d8f27) (k 7 15 0xfb44d8a4a854c4d3342dba50b1c9f22687a9ca30ff295f6ab119435f629626af136999273ed1d36cee385174752744e324f51909152c8b26d2652933133ed8eb311d4d94299956859b649d3342cdb62adc578a7ace8fcfd5b26689376161662457d44c9d3b47df6475b6266b351459c9e26bf))
(br 82
(br 97 (k 6 11 0x13908fa6b3a9ca35272dc9c91d1f64e31d5231d6eb30ab59a6c5849b4786d2a51d3293350d3749ce64551d49d217fb144a91f23d8e5988b136b345e262ce762ce86dd) (br 103 (k 5 8 0x47c2bd4f90cbce14545d95f0b14b3ec9b475665395f13) (br 99 (k 6 11 0x12f47d15474a8c9c1e48f9ed67331c2ab0a12ce3ebb0a38f89326d3922e270b0a928cab51666858a98f9338989ecd5214fe4efb11362a3adb) (br 104 (k 6 15 0x44ca799ac29fa4287b6c9b3fcab42c28b338fa5e8b8a926e3a939f624e7320626b31525babc4689bcecffa6a3ac5) (k 7 15 0x485fe8fa263fd134da3adb2164cd0b49df69f1b67d84abec9b29e8a4ed214752745e6e2346d10add4750229cfb2b93313f7da6e99c84db49d0f475febb106509f6254e153aac18b21455f64794e899b6af026ce6c59da3a4de4e26f3b384dbb0927384a926e8a898351f699a8a89b746d4750247956b313e3b916548c543db659a26b7)))))
(br 98 (k 8 13 0xad9670d42c43566167132ed3b6ea9b1711d44cfb9b85f967134758ea98dd474bb7fccc9d937435868e93b4ddff2116e369765393b4cd1359c3c9c85d95efb30dba0af6ece4da1c49921a4cce4265f76159c9c7f9272bcff9988fa4e8bcecff61857a9e9da8eff49df62ccd117e4a942c78985ba731330d1d3fdb7152664dd5326668a5e9395225caf2a48d90bfcc713950d2193927979c30d7d88d374939c30d5bd3354cada3e7db1e1622a8e9425dbfdb73f) (br 104 (k 7 15 0x45a64935995e22d6f132ac1223ec9d2144d6657bec244875f96f0b226679f6891562bdf631cb785aa411547e26859b69da653644ccf31cfa438b32fcb742c1b5665f9465396f134fd3b489fe85226858af49d135f91363a548e8a32a4fb93a2644c48a270b5b99e8d) (br 76 (k 8 15 0x1f69d93e9b21a909b6bf1c2a729a538daa913b36d368ea26b317eb70db3ed135f9424b89b28566c711321d7e5494e5788995ebf59840a6caf142ff5d89ea1a498ba6dacca161a5421a36a6c69224e15f9424352a750a136ca9254a75d8c7255665796e619f436d4e3fc6f4d90b3ec4fe170d44cdb5f96e2251525d868d24e8ea2628d7e5393d26d1d4ccbf5995e26685b1caf5b85ba92c7142579271715352e4e8ea3e87c3586dd) (br 74 (k 7 11 0x9b1b689afc38abc36d565da26b31f66da26c71f689b3c5448b2bd66c308a956c645a7e43d1522a90a1ec3216af18663bfe9a2cca48da90aa2ceb0cbf38819d3f544ba1f4932729b33487120dabf33cb32ed0aa1) (k 8 14 0x1a4177395d4d26d1f42fd0e7f9745d95e2b33922ada3fc770bd4f05193a6cfa0ee45b0c873fcba30c9b166771f4eaa10b36396e5f976baac2811528913f7dab63845f1f49b508936e8db13393a264fd4d225c2a95f8bb598a9384ff5b8dd23cbf2cc36e2670a858e15253c4d9e850759c86a389132ed0b53c892e83517e7f974651f4baa05521ba93a1ea917e5598e6796e598fb49d3b3fd433f21a6e91d43440b75535117e5996e6799d0a911ba1123da2ae114eff13e359469b50917434db44c20d228ea262254d70aa57e2fc4188e4d94e6d9155fa26a15789b2fd6e22c44b6cb492ea9618fb44cc329d9e8d)))))))
(br 110
(br 142
(br 86 (k 6 14 0x8b2a5033444da565d8a31ad434ad032569b85a2699b1c819164993659a268f0c73596e518915f8c74388b5daac95a2737116499468995e44d92ff) (br 76 (br 137 (k 4 6 0xbf45cc74ac5494a51c0c5195f15) (k 6 15 0x49caf95a96a1a76b320c8b0f27fa6c9328c638af8ba1ac3186688d1408e62fd1e2fccf136c35586718a794258e1e45498b2f18b3186c0c5ba562aca32dd0921d7f0b)) (k 8 15 0x26aa894517555ce91340c5dc4a354d13e4b96e8511a1fe5d5348da2aca10264a6c649f4ff4285d2366a14624a6cff2bccaa90690e50ab2aaa9a8ab24cca4688540a4475043e7449549222a4b725c9f29d0344c4facc63a6e7fa1bc5428859669dcfd151864898f03c490316685244a9a6b142ad1515653994ba166ab25c9b27cea5785d38a9a1754d5491ad1043a2799de999615b5c692ba2890d15373fc5d9a27f42c55adc619763fa162ecc9548b36896e5dba86790eafb1d3707abaaacffc4833c8745d5245956c7156bb2dc3fd52c94285b95e61976ab2668fa166d656c74dcff1462e90e90d169aa5)))
(br 154
(br 82 (br 78 (k 5 12 0x10b47c6a6e29e94549ec31328c8723fb12e2ab8e64fe75891468fd345190f39) (k 8 15 0x5d53561665810fbb0a9b211773931227e81e26a24f702909411a76258447902be98e9bc8458643b10c242d2b45ec3811085b642c0d846a5453f2bc553fe73bd09087b1742d13b09fe10b44e4361c49812a3610a744ec3211a91747c7fc3d03568c79c9614dcff2c23518e7fce44ba522e9589790f1747d13569274bca344ec247e9a44d0b15e9faa34d1764244ca322eaf25e95a0689d8e73451560514863f457da62619374ce06958c340d2b4c62e28b2152d0345d334ae16136c72c28123c52d2b63cc61e7f921243710a35f26690c5c87b3c87266a2a4361266ad19e7fce62775)) (br 100 (k 6 11 0x53642534a1216ad9887dd84712b64e9b1525194f5695f29e41ab4bf315362dcd239c4c1d4874ed4d5189da84a35d89d5bb0c2b5165493eaf) (br 64 (k 7 12 0x2a50f1324297a264bd13b093bd8b3a274831b4e2baa6c2327343424aac3aadca34e8350421a8e2655410d6ea550646253b21c452ad6495936176eb4550b0c2a58e628ab61bfc899fe2ed863fcbb30cba91) (br 52 (k 5 8 0xb32dc5f95e4f96e9d10e579265b97ead15e4393e5bb145f96e26d76619a28d) (br 46 (k 5 7 0x735996ea13140dac743ab47f82a8daa1619228d) (br 40 (k 5 10 0x7fb1ccf13ad118e57a84c5089b1d5a5796e5f98b311568997e5799e62a444da26579fe2a9228d) (k 8 15 0x9b21cb72bcbf1665796e0f36d6186395e6195702186579c54d50427d8e57ab662a10aad1314c08af1c410a8712654d11649fabaccdb6e2166829d04207738a9aa15045797ead98a549c871465396898a27471c4889a4e7fce6829102a6c2cea9a56dc45095389168314ad274e2369a23c8b6b22bcff12ab08f230b0caa1ff39584ad025869fe398f23910d1ccff628c31553a6895b5948a34504ad0e4aa29aa0a84490e2ad988398adb8954688e42ad6434479ac8b51a45)))))))
(br 100
(br 166 (k 5 11 0x1214354145d194ed0909b5297e57b0c2772181a667fa8c87a1abb13b23cc790a3efb) (br 139 (k 4 7 0x12b2568322c9311686c4d0b17e61a2b03) (k 8 15 0x4cd2b24293a128fa7afb09ba98595367dae34586a57132428490d89a1e8ac0c2648cd84ada28a940c8aa12819b8ae88b2be2aa2c849f17e61c0ce64e82a5f6999872147cec868a520e062be56295f7470c78a933899334ad86ff17598a128c8b08baceaeab8c84bacc5195f68a1fe52a4e89cc519b293114abec86aa49d032632144cff86c2c4cd3d4bd192baa4c9d156390b9f89997f0b44d1f4f65644d194560741)))
(br 160
(br 82
(br 158 (k 3 5 0x84a4f132ec2ae4f17) (k 7 15 0x42d332731f4bca9a07132568b91757e7244cff93a7e544c326e064e63e45e122576155e174527224e991a2ad22e819a339a2df499aa6a4a7e81a128591342e5642e2f752264ad2745d0ba2db440d3f49d0b4268b652667f9f681a1642e574d))
(br 58
(k 5 9 0x28442a444942444e4e8f8818b90345e129924e97a0654d3940e275513645d3f9396e8cc554d)
(br 52 (k 6 13 0x153955d46548a5483a49efa2ed1485a2ec55b48bd3489a2f3d4545142d152355d56dca84eb5a852a4c522afa274a95b4922ea2a81) (br 46 (k 4 6 0x3146292254d148497e439864552299) (br 40 (k 6 11 0x7fa12489a24e89b2848a8522b890a13450a491950d132d968a9eaaa594d11b4a89150a1fcb71162a5944562a9a99) (br 34 (k 4 9 0xaca6cff42444d094553631dfe4395e5658a99) (br 166 (k 1 1 0x117) (br 28 (k 5 8 0x3140a9a2994c5255337d10abaa12212652b42fe1257a548490e3996e853153365) (br 22 (k 5 11 0x2a428b755b72aaaa2ab28d5890aab6a8ab2a2a4910242d093695242c9b3287f8a8652558a99) (k 7 15 0x14527c84d84351256d23f5545484a2bb12aa62a2b891368a9777509524a8b7d1455b53189a123463e3162a0cb454f55524e5bc54c5bea64baada47eaa9e898ada84a66fbad0411943d1850a2149284aea227034c53f15e8ba7f2742c2164f094553365))))))))))
(br 166
(br 76 (k 5 9 0xff0fb2bcff95c346396e5fc2d09256314632358685c5c9ca1e85a7e86a131f) (br 58 (k 5 13 0x254c512a2c85f6eb312bd094ec3d11e55216424e89dc849d34672a5) (br 52 (k 5 10 0xc31fe853142a5ad5c479989174fd099ea722ccb72bc5d9a25b98657aac7d936c723e42a5) (br 46 (k 5 10 0x15345594853144250b4c4ffba87a0a998ed462df4ffc68b331d0a072424b2144c3212a68aa5) (br 40 (k 5 7 0x2b4c53448fa2e958c509e95b1c8f11a3faae42a5) (br 34 (k 6 10 0xc7554c590a7aa50aa3ea124e52152e843e8819f7214250f45d4a7fdc42ecb731485508791054a68861a951359) (k 7 15 0x212628844292a62d6457a137114590a629c8a298e47957213fd092764ce6284c7c3c90f17b888921451934d1104911090a4316393a79ac84795663a12acc8712a5121528c52129e86122444dd47990a96e2292b89a2a5316b22d212579fe3ed0940c98a670b055c85398fa0685cacff1ff0f17659c5d4a39)))))))
(br 82 (br 184 (k 5 10 0x2272f51d313fd1784d144c61e9fa665962f3d08bd868a42adb21) (k 7 15 0x2c3214c53926295a261668991e98c9d438bcf463662429171447924e44d365b9523d1528522698a12a3a2f759ed949ca7e93a16409178491742d1f09f429752e895234638c41a8e47d214d113b4f906c32122e84cf4688a190ce6b24cd314250b49d1f486fb45)) (k 7 15 0x9eafb1342d1f42498c348984ac9d038695345d0b47e1234673451099ea3e435094e68b8525e6355d98a124267a4252745d0ba2d942a30d42e6284a8b751274bd334f5314ad5428caf6194e568c3598a3a6d7e26d276392b5bc545f94e26d665b9a21669b0e50b1fc8d29d9e8518e5150d4c5395993e5094ec5)))))))
(br 134
(br 142
(k 8 15 0x4fc68a34baaaa6491b352eaa6ad2648688ab4d2647146a6b4505f96e68c0d0b2ee7e67a62651524886a68932389035a52716695cfc974e9d468972154751953a7d067aaca925d722e56e2573f5f8b725ccf4c836cd28b85f3a9c24391ab911289966bf4ea14234c96455f859661b49733c32afa4688d979d419e7917e51194d27091a8527a679674517d326629f99e59cd606515851d5358485999f2b50e4ead26242e9a5992f48489ddc4bda44289b2455a4f9525ccc495895d8e5eb381852e870b0b9a5a5e5fc0c81a2eb39f895ace4ec5)
(br 112
(k 8 15 0x49c2ec67cd64ea2887a2e9aaee2a51e7e43d3f4d91726b2725f0f618a2a7a9ac9c62c55672b1495561e33c314ad598ad4be624ad9f279a92f47e12142b329c136b7136a72ce6ac52362a2fc4c5514a8eac294952e6a4298b278b9157fc4c59ac611abf324c516662cbc2e56698cd462bfe4e3261289bec262a2a554b0c559485a693fa2cbca2cf44a8f2a889d53561326b22b67b359584ad42c3324a70b331cc32865e5bb1455a362a19e9aa2b2f52c9acac9b94997cc48aa635389c0c27ebf18b319393689a86286a9cfe3e44e560967fd0d5328c93a6a070b)
(br 100
(br 98
(k 5 10 0x4c48fd3410f353fe267dc544d53189c3ca69322fd862bf3589c0c98a2b271f649cff85a073f)
(br 78 (k 3 5 0x8bd353f14e972aa89) (br 86 (br 129 (k 4 8 0x13598c552b0a9cd5498aa6e26f3598a5713) (br 133 (k 2 2 0x26b27) (br 109 (k 4 7 0x11525d2bafa6c45626a295ea5cd543) (br 149 (k 3 6 0x4d54552d273fcfb) (br 137 (k 6 15 0x49d095145ba4e51c5418e4a8c6afc55360f251c550e578be22d5b3692e1529b2bd5b3ed9f3545cff) (k 4 6 0x1353fca29152bc6d9ac9d2f)))))) (k 7 15 0xa1312509c4991a4539155f93222a67d34995091255132248e2451123fd4e350cf5d93e5194261931454895f8bb44cff1fea953a544a94e5d27e6791229cbf0d45d284998a84c89921d3545cbf311654c8d2afa2e43cfc51c5461a24cf4a9940ba554254217654a849f4a9092bd4e6d17e508bf2a52a75142478c34a8652554e7d))))
(br 76
(br 178 (k 6 10 0x12b49cfb24e4551a515155698b2f0a11e52a8a90a4dd1a62c5c93a2e89a869599198aab0b18640e6243d174c6134d) (br 184 (k 6 11 0x18a56a841e8fa56e54a2e444ab2b551154a9153689b4f4773e95b7d19e5789595b1564d9d56e5e8ba168d11543e5e9ba56254ad98a3e8ba174d) (br 190 (k 5 11 0x27aa78fb9ca63156148add4ad11f45d278ab1451e2a2292b550fb8ab0a4c52a5698b4d) (br 196 (k 6 11 0x853142555d8ab0a4298a8d6444e51a4eb2b5507d9ff15215854682aa858a0aa34b1515424a2c8aab4d) (br 202 (k 7 14 0x4541ff151ec974fd42c51f49e9429527415b2f3fe2a454974fd8a5752a8d15a5098a4aa639112a4ed54272ff2be5650d2b988a12a4ae909a2b0a8d08d61b164240d3f3ed2b8a8a1b0d0b8f8d2c849d47eab4d) (br 166 (br 170 (k 3 7 0x9ec85394549d4dd1f) (k 6 15 0xc3021e9b98a127fa5485276ea8a88abfd8a790f43fcaf2fcea8a92a61887a2aff30d8aa10c5619454555e5b6128d)) (k 6 13 0x274950b44c47b25d8a2067db162a368fa42975315154aa844292a2db2f3fd178a89762a340aa1aab48512e8da288d6292b9135a22b2f22b3946849e8a451553b55)))))))
(br 64
(k 6 11 0xb8c545fa54aa9396251ab91b47515f1b5722852a8517ea934440eb62845121d178aa7e1e566c515517ea159a7e9d)
(br 172
(k 7 14 0x4851f5a5095748f867a85613464225c7b4ad148fe145ca128521661a068f93f8bb1490a6e8fd54819f7150d13ec95a2e8fd35773d85c8da4ece50f4252e3ed039f8caaf2b93459e2dccf0be5b8af1e772c58a93940d090ee27281d3509369164a9ed3f1725195a8490e6195e4ab3c44e72a695a84c55424e50352d3f49d99426ab35)
(br 52
(k 5 9 0x5d4251546d45481a7e5f64e84a2a791039f857a7ec58a87f9872b28cfb1ff0b40e9a8d)
(br 46 (k 7 11 0x14518ac323e8bc24626569ea729ba5e8abfc3c89fe05994e51a13a84a72a11942aa125c99e33d4d4e4728dd0889aa284a846519e6197284a2a8dc49133fcb92450915a5b93a679a26289f99e55315728d08d6655142531dc9e4a335) (br 40 (k 7 15 0x3ff0265662ad08516e62a6d273fd5aa142456942b9244272b9425429d15a4e9228499489a135513fc0b3284939bc8f29e89733ea2a4833f43391c6aa3148a98ac31fea2ae4819f690c269a18a56ae47dc4945424b918684d36e233d152428bd36ca8d) (br 196 (k 5 9 0x36ca38c57fcacfb21303109508ca426aa4250320684d345ca12cf25d3f4551b35) (br 184 (k 6 12 0x45d4262b0c4f6428bae50910949d5a6293a49d15206a2ab5421e8cabe909aa94542467c9c0c2ad2a98684c551b35) (br 178 (k 5 11 0x10f7f9872b4553d2061f695c851543d031ccbd3745c2b56146879285552ee8aa347335) (br 190 (k 4 5 0x818e45692a8a8394551b35) (br 28 (k 6 13 0x2ff0298ab4913144e551639665f9396292ab6a843d16d509955522e5155558d0f5c955455fe849452e53d535092c2a6ce42aa1349664c0b33513026897284d5445599685425497268a123cdb66a8d) (k 5 15 0xad3149513b395556103fe9aa2adaa495aa13445915a95484aa4e4852434d5c927486128d)))))))))))))))
(br 138
(br 98
(br 142 (k 6 13 0x11f45caf266898b4d8ca0a2d3fce95e19493d5d2f56a9b4528b7d2561b76328a3fe64af89a4f37059a2e2681a669fb1c31e26ff) (br 86 (k 6 12 0x2e994495348f564565b6ff0db1e7725089db6d2f18e459669dc4c89a2f9da089db6c79a6859b1eb2a50a521caf3291e36dfec91fe13989d05a299) (br 62 (k 5 9 0x2fa1765bbfcc3a6a648103cc84950a2d1a68612547929a99b8a944cd2b30d2a2565e43a26e1) (br 70 (br 112 (k 4 7 0x516568b2549f12f53c0d13) (k 6 15 0x10f616b6be6242bd6340e8aa9ce6768bcd49ad7415e69514919adf45166b71099b68d2a2b24b08a9ac3355f672a50b1d15372bce62491e5652f484c336dff4d)) (k 7 14 0x17d9aa72e1142c9272a526a64892c4afa254a12647fb245d966e12ed747f9865782ebecc326c508822c84d64a5469244790b54a28aa511e9bb0c61bfd3247cff25f0370847a94af27648cdc4ec9b529a26d986ff31c8fa067fb84db4d)))))
(br 86 (br 100 (k 6 15 0x254c736e62579fe8c8bdcd63e93bec4dd536d9ff3b1196dccc23d3657cac255368c9451b618cdd4f9a833a6ca32325ba2d0963a57131365285ba2c9fa12a32168a12f4dc4d45474a54258f03) (br 70 (k 5 10 0xbb4ad131dc87a3e5fb6c5d9b65791f1711f0327cb713ecf) (k 7 15 0x13d12244cd244d044d96e93e444f90e1a5567f9e431d851b4d3690c7344712bccf34a4e511667f927113a091350cd58e44cdb5b97e75146978db3fc22cbb2866ac718e47acc31e6acf24e41a066d966d12a819f132543aa8cc2254d2c7284792ed36043a6e265d95681b1cfe44c59b44bb5ba943447f2fcf218e5799e5da6c7dc9e820db6897e5dd0468e956e18f272dd4299))) (br 70 (k 6 11 0x21270d34939c2991c25d986c9058ce129906a709f2e92aa15d8a15b94d23c9b215921751325586a5) (br 82 (k 8 15 0xd131e82ac992853844d50a64dd44aa92509272de82284a76489570a65392726489962559326da284b33464e9a85dcf539708e1108acdb4394d47f384c9429b44f5424a93d9384d4799eaccbb325c23f96e1fce1324b75393d689742ccc32ec854d8c33f8bea9268a64511a2754ecff5b945584bed66e2264854e67a0ba9caccb72729eaedc27d17150852288f25399231cc92ecc31766d95661bfd362ecc730cfe2571f43cff5b831e065ba665dacdc34d0b74d566206b3535362ccaf535a31d) (k 7 14 0x70a32a1344708fe9905d64932142b329caf256c72fcc970d344ae9a3a8e10bf70d3532649a26d1414d97d93959228baa6899acc599464db0caf29c89afdc20bb755366a00465348bf29d9268cf41e536939422ccc3709a27d)))))
(br 142
(br 98
(br 147 (k 5 12 0xbf52d2159859a64ad52cac2fd4b6bd2150d2f59943bbad33342c59ad2c3) (br 129 (k 6 11 0x1354bca526a99897acd3f226a54edbc67566b499d9f94a27e5f9949d568a8ac69fdcd4b5a519a6d14529312334d5a6a22aab4cc5352172bb189717c9aa56a5c392f4eb1c1771298890adc8d36d0ab9) (k 7 15 0x612e626959938fa5e44d2b47f0ab312b59a5f6915a4ca945a5632bd51b88b334a5f4d366534afb8cc42632b44dfe50d4f4bcff4ad13638a55c8af9b87914d2f4ad5559c8444d662ecb3a1969978af544d1a6885d36434514d0a5a78ba29ca5bdc7e86b18db1436dc7e6697a76276db14a639764dbfc9795a2e2434359c50d336da432b28641c7cbf8588fccd4b4ed2f4ad673f)))
(br 86
(br 147 (k 5 9 0x145295355991333135515662cd362cd762ee965fcad0b) (br 132 (k 4 7 0xa19665fc0d1f3fc8f97f0b) (br 129 (br 99 (k 5 10 0xa18b7296265fb6c4bd3da190b95a269b17eab13652c9b8997ea3136b312e599129d) (br 100 (k 3 4 0x12e369129d) (br 95 (k 4 5 0x652757d51435a6244946b9) (k 6 15 0x24446a6d2b23c832dcab2f848aaca727cda1568d27cb74b87544836aac9f36c9b28d4ab912f55b3c679565b93ab3)))) (k 7 15 0xc8a32649a263d0d172fc1d535514a5234c9a1c7d3b0db418838f8ff2ee8659cac59d1f2fd0614a469931f2fd4609f8c91a64b6d8359d596455f23f4ba19270b192468548da69384688ab20ca35c9d455ba885328bf24cbb42c89a5c7095e89ace8a2dd0b1b54a16e649a26393ea51418f9fe85cfc63ace6b33))))
(br 70
(k 6 12 0x1322fce33f5a54d2144c8d1a6d149fcd45c89b8a98f94eb9a694dd8830e9ab92bcc94782eae7120a76d88355976b94282149f5c9928728d3621c5d0bab716e899463533da2a5)
(br 66 (br 95 (k 4 5 0x109398bab31924c95289) (k 7 15 0x4acab1365453f5483ccae4ec7226b7102bb05249d21aa92b28aaac0d274847a615455d44d9669ba3f552aa93e449ba57419f810912408f4819662984826c72279fe95913a08f4ce1063b956b742c166dac2a7a9b3cae41cc811dc9b1fd7267a9c449363e834abea6952b716e2f9d42ca6a26c8354a94e121d72294e153a74c9)) (br 82 (br 76 (k 5 9 0x2dcab2bc51a262e8a344e821492b26ca2204ab2747d3cacca7) (k 7 15 0xa71e4c911347d72539fc57d666894e55adc2ad730b135369529eb0a448c2a7a6d2fb350f3212dca9ba9272dc1487aa9599410f48f194c9d88b7324cf53951144b30f44feeb416c5a25d26a29cca2cd095d42cd5735a08510d1ba997225d56529ed264e24688a7344b93fd6e2a8a28b381d055532552286a4b6cc34ac53c0c95bfd3628b1f23c5ca6e174d)) (br 154 (k 4 7 0x2ea06ba8e33f26e40d194f4a0db6ea17712b3) (br 162 (k 5 9 0x4c8e33f1c20f4514c826dd4ba38acc62d3d5c46a38da4d29c24c9923e87d269193846a5c4ab4d) (br 50 (k 2 2 0x27f55) (k 6 15 0x40c38932b35342baa69a2351f489d55660d555368aaa9b33c294db4a12938baae449d03aaafe7e2cd2e75)))))))))
(br 166
(br 154 (br 144 (k 5 12 0x2b2a10a4511e5190baa94b956589508a268a325d13f544af5c8fb27661a674f7fa34c9) (br 140 (k 5 9 0x85a773f2174540d3918681afc5ca767fa8a64b6d2f) (br 139 (k 4 5 0x529e4578b952a845ca34c9) (br 133 (k 3 4 0x4e46d97e40cf32b) (k 6 15 0xa1966284c33848d324badf470d56662846da367287c7d313fc09b30d4aa1144e11768d3261e9ccad03))))) (k 7 14 0x4fce18fa5697cccfb4c4ff152689f73940c95a2e46c2c3fccea8a7e578fa428990a20eea521cc34c974752bd4214b510c48b14a3dabc5ccfd1a10661bfc95a3d9321175908b99fa7236cc94ba82599c319))
(br 170 (k 7 14 0x3852f46452cd44d5398fa5e4d62687a329d0a52ce728c89ca966b7d2826358114a46afb399aa42b4db42366ab491f49e7e1c281265675d4c44c53f1448b27e4b9168d3250a3896d5f55d2355f18c756e4becee726d2629ca327d) (br 174 (k 7 14 0x2e95b17672b09274fd3341234a0a4298b24938bf25632e123290a2e8f86dc7d1340c8fd454b5149d9c33949eb63ecdb40d172770b0db5cc7d279f9412729fa06e122670c65665d4a09c2ad24f7d3266335) (br 178 (k 6 13 0xc9215892fb39262b690f40d0b45c9ca7f7552a3270992ad0f2a08baa955a5d07a294da42ab645e7e8d13f4688db688ba57034fd2724f0b4655b45) (br 182 (k 7 14 0x27d754844fcad8fa4e898ad85d044e91ae10c94ba7e0f28155d66584beaaf39528408ea52a84c92ea9fa4f415f409ea51d5421e8cadcafb39369415f557284989592045fb85424cd3f49cb7ce682be9b4ba4fcb30da19caf3a8afa766548882348f2a5384c9568b0b126148757e7256a9499a8a9cd6c2974f2fd6750e4281a2e8fcfd1b35) (br 70 (k 6 11 0x9d121acce5711b68189fa8a7fe34f615f45eb2b8cfcda2e4914b84ee7422f8554773395854b3503291e7f8f2a59aa32ad0979aa7236ad2272c4927b08573fc7956cd54b7d) (br 62 (k 1 1 0xc9) (k 8 15 0x5d2894b410d1a0a64c938519226166a934682ac90b5059d465c2ad2b650a3247d0f465669f992175614e4513254a25c6d2cd3113ee1087488d21b6651d461175421947a54d373fc65368c73fcf2a50a51b4ca4793ac956cd49c95a22656d05314854a27341464c9564ad2e836c871754245d22308d2a51e51911ec90c94b90336e7e4656621e93b62c4a73413254a9d9ae344c6ea63a6e49dfe21c79384c9c68a8a72a53847a166e13244e50352d0f70a5c2e8874be72a54e9411378bad3394bd3142cbaa62a19595a5319cc7d2719256c668b7d)))))))))))))))
  · exact (br 156
(br 150
(br 130 (k 6 11 0x598ab27ab386cad1513795a929a95256c97868b96390f2fd67130af89b6c49a6ea189bc9d665f8b0cad5b50d726ba270b) (br 158 (k 4 7 0xdb11397a46a3a336512f89a32e1) (br 95 (k 5 7 0x1671342cb2932a09c3272262764685a2c91aaf3f) (br 109 (k 6 10 0x2570f59d434dd0b47c2947b2bcc387d3c87ac65798e454c56d4a7d4e8243cc79ac4c87a9e42eca42e9b31) (br 151 (k 5 8 0x12722a18b53b28bd2ae6a2ccc77095ba0c4c9fa1b3b) (k 7 15 0x4c63f2318691cec2cd7a5ac2c5e868d94998587f86b2e6fabd626462be7631d5d2c32b2ba9dbfc17b0f59e46a78a651ac693967abd4e8225663c8d652cc63a57414edc22ea4ec3fa518e5793b50d5387a4e530af49d0f5e9272cdc29dc8e6b13))))))
(br 130
(br 133 (k 6 12 0x50cb329e5f9673f09ba7a6e5f8a5485ae2654159c9c50e430f4cc2953b629665f9335ccac142c55155e5997e0fa99d3d724ce766bc642f47d2354a4b96713) (br 109 (k 4 9 0xb356d3345412f4f2fd0f2be662be5631e3313) (br 137 (k 7 15 0xdd4658e59d74a3a5e9dd2464c9755d27c3a66d58c74ccbdba859b1d274cec643c7f2a87fccd162848f2e4c557cac2acb95857a5498e2f4a949cc7298c75087b014dd2857f59cd4978ad9bb2f4d551879465792fab83da75512be4f0d) (k 6 9 0x53d5b1872724f330c393a7e9ba668cd0caeaca57d3b59632a28af86859d8461a4ea7c361f2b0dd116a72fc9b9592b4cd76ff))))
(br 134
(br 154 (k 5 10 0x12b59d2f1036195edb06ec3d0349d8f42ca649c5aaf74a11a6eb0c28ad4a72ad4313) (br 166 (k 6 10 0x10347c5ca62a2a157507b17d1a6e8d2c523f551866b9fe57c54959b628d3147e16819d42bdb685a06bd) (br 172 (k 7 15 0x3745aa2a629ba4516a628fa4ee54568fa6edf4276268f97695a06655852cd55276762fcdba38abc4cbb7faf42b49dd689dca8db5d47fd5489ad4899ff155e9446ea2a62a8a859744ecffb58faa797d554dd4c9a4454975a9663e8b54e890967153145dad57a810d79f8c5a88dd4e95e40cc2aab3b51c95bfd7a8d) (k 5 13 0x17b13189a4ea8dad5f12f54626a7a6293d4d432ec89a62db11657aa33b0c789a86ff1a30b))))
(br 110
(k 8 14 0x10f1ae9887b26dfe3fe77234ac2668fa1f4d57d3b52890a7aa5314d243d323447746b0c2fcaf4853d45656ab17a548a55154d28b35909239e89da46a5519372ad1abb0aacec639a2991a290a36b226254eb3155b555085316b35d2faaeaaba11534ae5ea3a778908ca2d51a9a564c47daed957a2a695a653b0695856daea2abda0863a6cb30a2a2ab24cc37114c749cd228c31a56af31d2729942ab0b314ca199cee6b13)
(br 158
(k 7 14 0x25e91a043fd4b4d3844c62693a325be1e554a517263adeb0d951526668a2b7d266aeb864626323a690349c4798e54ac29bc4cae9a323a3899a8cab266bb4adfebd1852bdc240c5f9a2a31c2ab2ed7ab5)
(br 138
(br 86 (k 5 9 0x54cb1b0f4553d312bc2a576ff06395ebda08754ec8d28246af66aacc4cbf) (br 94 (k 6 15 0x11340c819036b84db0e95916552be26a7d8435ec257a3c59d5b8190318a539670f232a0d5e2644d3f91d4c55d332be26a7a633726687b7eaba476f15ec71362bd5628d76ff) (k 6 15 0x17d0ff2be4c95f7d52d944c98b413842ec8993e81b5ca1528a9ac255cd42acaf9adf58a4ca34344db2a549564a314262c8490aceba8ffb1a7e57ab251952a49f54a708c5284992a51b4d)))
(br 94 (br 93 (k 4 7 0x43d2b40c295ae4d98b2136ca3) (br 145 (k 6 15 0x49c35d610e88d26921aa98a810d7a9aba6523e97927a9df49ddbc6d94e45a665a95e9d02179db0abab7d057d554c24ccde28d3343d4e26cdb2bda2b923e458de99b1c4cd46ff) (k 7 13 0x1b651a954d4fc6d9fe1af212fcdb85a0695842ea24595ea52a681d6e265320693837ae4d14b890a173328d2752919599675d52115ab31b6278d65197eb3e154dbe9331bc8b63897a42a556d4d2265fc2ca37fe946d859c861757))) (br 166 (k 4 8 0x8fa332108d34881b0e91a3555ac9c335) (br 86 (k 4 9 0x2fc7089b3848d18d308622092250a966ac5) (k 6 15 0xa11a66ac538499282529c22be55b5c9fafc204a19d8c670956c59aa74ac83454aad97e91ccc8997e97d24a29d4af57c899b65f852d64692855656d3faf8eac59a9328d14a44e827d))))))))))
(br 151
(br 129
(br 138 (br 149 (k 5 13 0x15757d355370ebaa7f0d66470a27614dcb4ad69fd14c7) (br 137 (k 6 15 0x8b18d26d16b0da5572a69d89b4eeae4eef631e678715a8698a1928b5edd426cbf5e94a6882ad7a64d04d14d55b09045a9dab60f164996625b36586d6bd9454dc9714f7b2ad36584f651c55a9db763) (k 7 13 0x16ac311e9b27648986989c24ed3130ce1b1aea1469b6edab14663dec4daac2f6f6abaa6b1abf3b14ebb84cdc2ed4e376d1b16a79d85362c4f1b864a9cc53982c27f5d8f639a9c932acbe14cee17b3b314ad599094757f67))) (br 134 (k 7 15 0x26a9d2f4ad09bdd5994d4324fab5ab8b930e4293a8a4d613312be8e9c24757b69187539215a545619a284d345a89b4dd092e53190a1e26e95a6d9faba4f2331626d7e53a86384b914e5fa6e564ed431decf3f) (br 98 (k 6 13 0xba9865aa4e90cc4709725aa6661a4f234fc4fd6955972638b323c9b27f432fedf1d2422acc78ed341365fa56aacfda1295695363a98a4345) (k 7 15 0x4ddc28494393a5626ab326e1e18b5f551ba96a14ea3d8d279acc626bd48444d7a938bd36e1e90d5484a434d5145591e26d8e4d5234c5725545c9933f0995face95c8c31eaaa2d353a2acad0754247d5c976850d25d27f5f1564ea8b4d4eca6a629fa4699528d14244250a2495ab914e4d8c95997f6f31d7a15a4d9a2ab14e4d97f6f0a74ae7e5fd156b1d))))
(br 109
(k 7 13 0x30caf18699c7463a674f13a428c79a885868585028697e63d9e2b0921a84cc48aa8a5784bd5e1245509638beac35b0bf344adb0a8a63c544ecab8ea82a4da6671322aa8a8a9fcac86825d673b4c6b64c5554b4c52a6b098f154362621a8a9fc5765ca0d6cbb95c3cb79125095a4252163815abb0fe7c67d5f39a768999c8aa3ad99869ddbca7a2661b1e671f)
(br 137
(br 149 (k 5 10 0x13d53d7b2a620ab295b41b4c3c5055387d8ca38c32b270c567a8ca3aa4d5c629bb5115e2bd8f45) (br 147 (k 7 15 0x7151b44bd067545a29987324ed6b30b96898e59b0c86b360c786dac4c98b535268e435355277e3592628b0d5255316693bd8c719caf64c5f22497297563445193a57c34a8d4eb69b1726898f5e966638159478f31cb386899ace9258c9360dab56ea6ab0a3926adcd566167355e85edec6198c33946772ce1a7b) (br 153 (k 7 14 0x16b5ec5463256d6c8b159b09726382f62a82a249ed3ee227645967452e4ff31ef6d117a6295a565795b56757d452c241541b3d1c4b756cdd3e2a11b15d08c716663a5c63edc5cac27f98ea9159d5a9e46c56b611b1525c2af46aaaa5bb3515663a8a31cbaaa4b0edc63e4d81adb42416d349) (br 135 (k 6 10 0xff2e462aac3767a3462a2a65b532d628e53a6cabb195f54d5596931376a33515b4790554b02c9d24246c9a5ca94565a2a69b2ceae326d30d) (k 8 15 0x56a2ca9a9e9b116ab0c192661dd69ea9ab654d177b2f6282a7b237b8a915399532d09b15a62a2cab2be2b455446196654db72bcc754830d6cddd290d52726344b0aaa64a629eab270c343267aaca63538a8c754ea221a6395f15a2d5c5ed524b8ab3fe2a22ece15715a996754eaea88a3a28bd5789b2a58f6309d2b5564553611715606f616aaca62a290b0d524d109b8ab1c436769721a3462b81ab89a9562ada2a331ec709)))))
(br 149 (k 6 15 0x666aeb0b0ea9953b1aecc718eb35453f0e6a992618f1525ca961a462b73b4c56618e4ddfd970c3a9956a7136775dc3d451765353190aa2a289b50d239fbfc58cb38aa8a2c715c9aa31f) (br 145 (br 93 (br 99 (k 3 5 0x3c9fe87a6c8aa671f) (br 84 (k 4 8 0x86b5d4f50d5b3fd372671f) (k 7 15 0x9929a708c51f532204c70d13229e98ac7535386b28d368f8d726c9993232a3aa7cc955486fa47ede29e9b29ea747e1a06b5cecea753d5b26c4d89ed77f9212bd512a2b1adf099baf43b93626eff53d6326d4e8b))) (k 8 15 0x5bc35d4393a9ea31669397359d21999cc7f2bd0f36e1a2d747ef6a189f9a2bf29cd7c598e135524e7334fca3a672743cc7599ec4c9a2598b33da4c3589e49d634b98e49c3735c344b94364ea79acaf51893accf62ccbf49d6c708fa488915fab66889998e879cd6657a2c3989d16d6325c16cf2c7178ae49a3e25c8f9cc8b3597e2d4dd434970e64292f094b4a7ac66395f152873f0ff60cafa197b5f9aea7c9c43642968af8aa7e93dacb1a2ab7a7e166a9a7e63d1c6b5be4f8b1192fcaf9388d8ad6d469b09d6494a468599a26b0ee639ec5fa2c25d1524aea2d4c938a6c4e9316e8869c4bd9763a64a83b93a8599ac5fa2c63a6d322fc8b12e9b22a96d6e9a434c52d5c2c3)) (br 153 (k 8 15 0x4bb44772b69daa456d1e3bb1cad9213d8de54d3b2f654e76338d71f3993b1ad2e0f7276390949d3b35c9da4e6bd6e1eb3186478d731eb635cbf0c52b454a76de274733392e63ace3e35cbf7fa2c2ce4e7fa4c17eb3adb16a195b344b5455216ba9e22cc725c9d8e66bace3e7fa8c19e76cf9ae2debd274dd332309dca72f69d81e6717ce62e52e6385f26ad72fd1523d4313b5b93893d6c8ab5e1eab03bcd4bd6bace2f6a69f83fd7ad72b5162acff50d27908618e677638a7bfc8a8de2fc7d4ebb) (k 7 12 0x4846bc348b2a42f4a935e870f49d1f1212a43ba4263852b1d1e6bd0e4e2ed3b31e3e0a99db5c344c7a1a3c68952a787b0c87a4e8f91654aac314f64dab61ad5b9d89b09713ede1cc9b22cd616d4f3b87a3eb3)))))))
(br 161
(br 130
(k 8 15 0x97ab95e59c4ca795e968af53e273313389a1a8cbfc2ad8f57e668ca1686cac166519b6671666ddbc959464193e4ad6661a5e663fc7c28a9b9c261c7caf99aec4761647c8faece12be6658c9753cbb2bce18ca1a17657cce567fcfc55cbb2bc15f6f26e9f3f859869b8c32ec59c2e662ed1f4ce572109fa9b2b5585c92f0b4d93b58d3335d660e627ade4bacca9618c335d760972a5672d4f5333746ecd6270f242344c52853f374295a28791f2ae824ca66b324ca392621ed15049959a6e565192b4ccdd35d761ba52b44a907347acd86156d125aa3c362727)
(br 109
(k 7 15 0xb329cc311f42d03a6899c7d134ad5640caf4dd2b44d1f9da9485863cb62631e3e4fe06ad22695a468faa2484af4c67e2469da6689cd61229f234ed374cd2b15e3f98f1318f1f2ee5a4cd234ae7a4753514e4ddbd5f09b2763b3f81af46390b5d91f4ad239f8bb25d6330d139989fc753581b145d91f84897574bb9691d4d6070d)
(br 137
(br 129 (k 5 7 0xada6c98aac9ea8a8ea6b7f2d2c5ad6add7c4861a4c66b0f) (br 147 (k 5 9 0x4db16ad9570d2426ecf462862d75baaaa7b4109b878be1ed5e26c7ba7c8d45) (br 153 (br 133 (k 3 4 0x9bbfcaf2d34f) (br 53 (k 4 6 0x53d0f2d6add7c8f95eafa1f4126a2ad7aff) (br 37 (k 4 6 0x18f2cd6b067559dc59a1e3bd6d7b) (k 6 15 0xc794f4dd1f3fd8eb3966dd18ea4ddd694c463966988ffbbad36b18f23e87b1d5659e2c8ea8a7fdec31e3e57abe879ff5b)))) (k 7 14 0x96c7d4f3fc35d4f1aeff5196656d31a2d5c55ece2a4abc871e136add5ef643521a2abc2bd3655a168faae26d5b2bac39a30b2aca996b1ca7859ced0babaf631ca3b1c240e6539ac9a8ee7619cf64ec42ab69dad64312fab23e5392dadded631934d52d4f64698ad26e9cd3626c7b498ae92e54ded864b50d4d5570f))))
(br 81
(k 7 15 0x29ebf8d73f89b35d5e8f89095e9b2ee7e1214dcfcaf31c4dd5e132323e57b0c1a2509ba8335c6396a2ee7e9b919565991f53c4f2bd872705ecd41cd273d97661c763f330c755e4693863c8d272f53649e7699956ff0849094cdfedd17a42a1ab92850621ab9284ee16a68cfc9fd3c2f0dd5eb2286ab2ff2bd3662d3317a5289f3f27e39a771f59c2c6b86b8ff1d49e7e21ab31dcb535d3f03)
(br 144 (br 129 (k 5 8 0x57d0f4d423ede49d374fafe87cc49aa124ee3a8690f57d374d07fb7afe4aebf77) (br 133 (k 6 10 0x2aca2a653b132a7a6668b1484a6a9d2aa424d19a8bb31e3abd09b2ed23b7aa6a2ad4848bb5289f2d4d11a2c72ed366bb74579730d) (br 85 (k 3 3 0x4cd2b2770f) (br 89 (k 5 9 0x6498a86c3d3749d2b10d3161e43e4e638a79fc8d33) (br 77 (k 5 11 0x7731c21b3f27caf919869590d31e1e2d4bd9aa3ebb) (k 6 15 0x31cf70f4dd3349d1f4ac1ba815361e8fa4e869533b1532126195f0d31e4654d0d51676205456b93b30caf35e6e476569992b35d534ee4e4ee3ebb17693)))))) (br 53 (k 6 10 0x12342d1f1fe84a173305da64ab8ec9c27735265096ea9a2ce1b0f10d4fe4e26aa0c3cabc765630dfe21e93aec87a7eb391cf485a6767) (k 7 15 0x47dbaa2a7e81cd50926a81b150d4c49aa7e62c8c86a8aa0c9c8598630cbb9997f8184faec81aad7193c7461a662829ac3d1d9584cc5ac3d564da1b2b7f84fe3bbb4250f2828ec9ca697b1913f8ea1a49d7a33818bb0738792e63acc5dcfd2d9188f0a6aad1f0329cd709fc74bd81a56b316a86b0d2314e6baec9f3d0a6c760686a127fa462bea6a7e5ea1b0348e7b67)))))))
(br 176
(br 166
(br 129 (k 5 9 0x759fa8a9aa570d2b45e95b15242485866b9c2c5) (br 133 (k 5 10 0x2ecc723e6e97e599a33f2827f941a29af2d20aac9b70f0d73752b908a396ccc265ba4b57b09) (k 7 15 0x2c653d4951e42384b99faa22a30d4de1236cbf0d7a7c865b2327e4fe469ba5b3b242a3a2a63a6e1b69097ec5192bd17e6da43158fccc96891cfd338fcac2ccab48c6ea1a8a9732b9090d4567a2765ca6ac54f50d455b62cca7b0c5c966adb6e0b0f0a75ccd74de7e5798e2429eaf45ea6d0d414c52b576ad9212b53d17a6ea8e662b65643d1f4dc6e98b3361887cad5b17f3328d56ff)))
(br 130
(k 6 13 0x27d7b31e4e9fa1e90a330b1635ce172b0c7939fec313b56e1e8aa6edb25aa29ba11eb1af2b3cae2a9ba323172b4364f13)
(br 154
(k 7 14 0x10d2b4db0bf99a5685ace40d534cc6ec2e424550d6d9d53d0d721681b14b390a1a0c590c8d0b4ad0db388695b234deb2435b69ecec22c9b56c90aee46958d7244b949e067f92185891c852b43503455b6bd266959b6879ff5f13d8aa3286a1ee1)
(br 112
(k 5 12 0x1410b34acc789cb47915abf315592930d5148992751cff8aa1b3d)
(br 160 (br 158 (k 4 8 0x99c4d3b51d3740c81c9c96ab70f) (k 6 15 0x7527444d275ea94b51234dd2724f5330d03bd9132feb65d92d30d376dc5485b1493d5444d0996a326562a0afaec4e4e5fab2dd20745)) (br 100 (k 5 13 0x55549465595946e96b4505aa12b2ced2b53d454fe42a4c34426aa5a98aa2cb495a8f3d) (br 172 (k 5 9 0xb2ced2b53d3f5249993340d2b9f9ff152773d24e8aa5745) (br 184 (k 6 13 0x14512354d134265a8ac84aaa32848b298a5aced75555374fe5a26e95a8e9fc852d3fe2a242aaced4f8692342d4743692bd) (br 94 (br 196 (k 3 6 0x1132ed2b40cff21b0b) (k 7 15 0x22695a4e7f8bcb0e84d96172d554594b555676a3a930d25a4fd2db2abea99ff151ff3d0b296b3b96a32a4aba8aa7bd11753165aaaa1a51e2a9e9a4af891a1737b2a8e9eee49e93f4f52b86a2aa4e5427f6596a93a1)) (k 4 9 0x7fcb45d90b14ad37490c553d))))))))))
(br 181
(br 166
(br 129
(k 6 12 0x9fb1eafd9c8f56c54e7a4355351535464a54547351b5c9f95391afc244c38698ea28ab516425153530d7f2b)
(br 135
(k 5 10 0x186a99264d4a9cae46859572125661a6685c1426e76b1aa699afeb9861c355395ab6db)
(br 133 (k 6 11 0x1352de8eac67f9af2d29e9bd14a7afeb39665fa3e2e59f2bd7754d633fe5b3f0bf5ea6a2cc9b485592fdba56c2415e7fc766e2e4af3fe565f9af33) (br 127 (br 85 (k 4 7 0x90ccc9fae64f4bf4851f99caca3) (br 97 (k 4 5 0x434c72671f4dc5da672b) (k 6 15 0x5cc4252d5f9366b9215d890c65519f95e63c8c47e47632c69f98f5356c5dccc58d7b9092147e672b))) (br 149 (k 4 5 0x4fd2d2fc31d5399a7f1f) (br 109 (k 4 9 0x47839dbd565ca6ea998f332a73f) (br 145 (k 6 10 0x31c84a424ce7a31c9d9696f31d378e863c261a35cc74362aa32668698e57b0c8698e18f155467a31e42bb) (k 5 15 0x26abf4152155a7e5bd1e5ca6e638c72b5773308b0dcb320a4eb1e66c30ab31cbb99d6c90a6353))))))))
(br 129 (k 6 14 0xa2cacd724e5bd2763d3fad927b9a573d59c51656b3c8422a91cfd8f5bdaeb394ea32469d8962e656bf36c43569456be5f895aa693c361f13) (br 109 (k 5 7 0x12d53d09484b3115578c799c4c95ae6ad9354369f0f) (br 133 (k 6 9 0x17247cac95a6cb326629545579fea7c4c53caf8993659a8c86a8a5690d4cb075915eb7a9e8796753e7f05) (br 137 (k 7 11 0x10d2a4505372e55e99b44c71373fc869ff0f45947a99234ad53939094552763ca0a474f3fd8e9b0b929c9e116c7578fe3747f2e4d74cdfe2428b5ed535fa8c4862a93927689751c499548992949d63b0c2b6a34cd7e1733322ebeb3) (br 135 (k 2 3 0xc348505) (k 7 15 0xaf98e5fdcd669bab69dcccbb54d4f0c7a788aa13379fade4372235cb3cf94f4fd33456b20af6ba8d4f29e4fa9cc314663916b3b38b7a7f372e28cd3ca98af65d46b99869b13bb7a7eb39086b0b935a8d5b24c2d5467b1c239a2c519169fa6c4e98a5ab0d7f2315ba795f53d762675f31d8f5989ba1a5caa7212fe472b1066bac613b3754149d2d5f8a96ba8e4699933344a931d86ff)))))))
(br 186
(br 166 (br 129 (k 6 11 0x849c26bc546b97b3551463a8b1d14e68a130d12b8e9c24767a52a6a1931d3857a9d1c26d97ead135619216b9c2c5) (br 133 (k 6 11 0x8ea6a82d748fa63413449893f515474d531a78a99ff3f4d52d68c849bae620b8b4c4ff958a2cfd664745f2e57e2faa9c84bf6bccca79326dab282c3c1b65fcb5355e890ab23ca94996e95b09) (k 8 15 0x63c7d09475211469ea0a2f63a90aec5f9ae988614c6b6b32c69f979484bb998514ab2ecb382a43332fd931725dcfe3f2b1054f65659886cad870f26a8698a8a9155ed6958d514fd339ea5ab3861cac9b09b284c57fafab7a1a63aee425f8dd4f52d17b1d4344d8a65997e3fab663c54599367f9ae5ca949d51c8c2e31d4c50920a8ed14c39985ea628eccd15ad88aa6a8e8ea64ca952dc48aa1a2bd5a6294c7f23a8aa1b5b466464fc61a7f1f95899a82b929eacb0c96a6a2f61b314261edb))) (br 133 (k 6 12 0x44c815954128a848c55953529642518ad314a56d9d4a2a1aac94b83109898a5476426d9469913340e3a8494f4fd2b909464b53342626bd11399a1f05) (k 8 15 0xa9cb5314848698ea99219aa8ea08c7426632320a6d8bb36d7b226b1a9f155450991cdc5d977566f66dcfc2fca76d9761778ea82afa8edb56e27332eeac899cdd51af933a3aa64c5494d5512a72d2fc5ccfe472b14f36e46ad854d05a4cb53d51d19485318992354e570f2569991551d3f4350f4652b9a94744ea61b65dccd4528ea2cac86a8b3f8e89fa8cbdc844c51d4fd36bdafcada6edb4ae464551d43d1323adb2ec89dee83030a353d36d593751626c5ab648e6622ad72b435ca14649b9094656c8d76ff)))
(br 191
(br 166
(k 8 14 0x2b62770f56e3edb1194c61e96b0d37061c34909c35387caca9946b190f95986ff24236e128793f28caf43d8b12d5e9ba62df53a2af0948490a7b0f2bc9da565da6b3f86886a5aa32bc61c3d722ae4db16a327abb2bc5dc3dfe17b519770929e84cfe6f2320a5f88fb1caf2ed4f908a7c867e0ffa79332136d414161e242ac9b6a55949097e6dd552d0bf5ecd6130b22a27f159a8accd58a86a168793727a9d276619c30d91a62169b7a1aa2cec86a8b3f4c498c8cc78e915434d11a33d2629b93761afe5630ed1a133b43d5d48c4dcae4303)
(br 86
(k 5 12 0xbd3453686a0643d6640c6b49c4cbb16649879819773d13587a1644e06db0b9819b6bf)
(br 76
(br 109 (k 4 9 0x98c4d4141487cad3740d0b21b23) (k 7 15 0xa0a3aa390f2fca3a8cc39d93bbd93b4dab693c4c89966618b34584ee6f155f56f4b5534d90dadc8c4ee2687a0a9192343d872b24e958a34b646bb06b97e8b30c2b9d88eced4749d23ad90d4dcc7958bd31463c75234d9235dc0c26d464262690a0b0b))
(br 66
(br 206 (k 5 11 0x17b6ad5b17b28d36c5ab7032ecadc4c899665dcac90ab289a0b0b28a8ea12db) (br 196 (k 6 11 0x17685a57211acaa9419ea1a8e8b3128b324cd71309322e06bf1274de062b31d919fe89a16a32270522685a1e95a46db) (br 236 (k 6 11 0x11d414ccb0e9faa2b511d3860687a9c82a6ad124e9fa1f4127a89a166dc24a087fc84db44e3a36caec85676366a5067a5c535869c24560bb1) (br 216 (br 130 (k 1 1 0x113) (k 6 15 0x27a98af42ef3b408c6484db3a8ff4dcd2afc7595684c91138ea2a2ab3b4ad3786aba3cdc44ee06939fe4dd5d90a56b394f425b69ecd487a4f4117ee1)) (k 6 9 0x87a753f26a8e9c28b1465da16435874fe06b527acaab29aa0ad10a5474e18185fc0e5687a9c93a7e87d04c5a7659a26859b709)))))
(br 56 (br 206 (k 5 9 0x40d0b2ec1d55f8e97a82b446ea0ac31b695a1e82a9cc5a266da1709) (br 226 (k 6 10 0x136a31470b30f031ae9ba56bb2e23fe6aa2ab24dcff5155f8ea0ad124687a8a81b0c9b9154b64695a1ea711342d6a4e9bb09) (k 8 15 0x1a113a5a98a31a0440e4251acec19b67518a6908ead4a13744ba767636cea8d2263fda2596f2b88a32ed6a53af42f6265fb249e97ee11b6539870517e9e84ea6e86ced7157e3a476b22b290a7a6dcec40d6a6298c909b7719a893a06d153ca75e8bf709134acdb30ca782e24527422bf1d6557d408d248479b8890a0469243719a91360d924f5c242e0a123652763fd7aafc757117ec1a929eb246894e61a9e84cd49eb8485c1713d9))) (br 196 (br 26 (k 6 13 0x5da07211ba35c4c50972375ae5994ea324645ab695a7e81afc8ea82db22a9fc141ff151957a8e91a4e8d129ca13756a2f4dd4754a375414558a27ab6ab33b18ca09b6bd9a92d4fe0a5d) (k 8 15 0x5e85e96a54b74c520c4c1058a3148d8aa6b211ba2ccea374bd9a91329d6a40e2aa31278989d3164695a7e81afc8ea2aa0b6c43dbaada2a9fc145aaca294551d4b55e93d27b656ea1a484e118e7faf50d17eb516a5497add14a28a362a43d414558a27a61eb33b0ea63256859b6bd9a90b36d13829742f62a3298a5a93a2e46eb5cb329d46474692165daf4d61c262c8d134ac59a47035f935505b6375154fe0a1169da4eadc4c9dab72309ea1b3b56d162595b44cf7031664353581cac51a0b0b24695b6c435ae53aecba0d08d8a8a13288aaf4ea234892a4a16e8754e8db2fd8a206bf5a8dd56d154fe0a25a1693d36e6aac992a09154b50d504c928cec8ea829a9d429ca15a8c54e98c59a16519766daf48aa1a62b845dc14ba21)) (k 5 8 0x45c4d5b48caf9c25ea0b2b2ec8ea0adb13f28e0b0b)))))))
(br 196
(br 166
(br 129 (k 6 14 0xd730cad3861a528bf62c8c8aa173343c4de2a9a98b192664e9564f61a63c744dd7f2b084ceece4365721) (br 133 (k 6 12 0x2671d4250d0dd4b63a18a6ed3d1f9ac84294c54d5651855390d9c5f6435924299a5a1a309565216ea1aa30a39091d4d50f48666314b935e5b0527e84a66bf) (k 8 15 0xbb2ce7eb1ced5b13a3aaca9a8d14dd5952868a8dba5689fa133715a629c30d31e2a2fe5a5f48aa7b0d31e43230d131d218ea6a96a2a13b59977050d759986bf4842cd73b891d4eca6424b955ab631cf6db8fccca797e316a9ccd638fcac8ca561ae54b0cb32ad2309d619565295e63cae424ecab2ed5b0c386cae0a29452aac9d4349129e4b4c2acae495a3ea7b0caf425b70f25a90a2a24251d3c91b5d3747d632429ed4d76ad84154e6b98a56aecbf9990d4153d2b6562ec5fd6c90aceaca7a5fcad8647d6356c344b982a7a5fcad56ff)))
(br 130 (k 5 10 0x63b0c4d899cfcdd9bab66bc2c86c3cff14aada6e6e9375f4c78a92b4364e49e1f13) (br 109 (k 7 12 0x1412433555495a6a90cf45052389a6eb798e5798684c548492b4dd0342d7a4266b0d2769fa669ba5626d7344e064dd2b44cc60ea1fc8c86c4c95a266314a86a0721b889ba1b134ad7a242bd22690dc6171d) (br 137 (br 133 (k 4 8 0x31d33505fe57cb490c744ed4990a5b0d) (br 173 (k 3 4 0x1031fe9dccd27) (k 6 15 0x1273069194f374f44554661a06598b340f06359233f90f28d4ea3a673b29e9e85c9fea354cc31729bace77ab2064ee5aa3a3a3fe663da4f8b2769b97263aa617f0d31d53a390f2fe472b))) (k 8 15 0xb343c4ee1f2b1694fe3a93a12879654d6321af094fe2b0321e1aebb1873b176bd8669b919662ecb39988acdd7359e065cd4f85891a5b3715e81c344ee1ec7a4f5395c84689420bba7b2eb9c8d0b56d034d853daf65d379dab64dc8c9f9fe86a4ebb27e8a93f036b837a8f6f1154b6df234cc4fc9c376ceadc2d8f2173f5989fb2eb9c8d8f4cd4f53a8c06b519669fcec8b14693af69b56e460f72399927958b3a7f3b62d7b12c8ad6c9d91dc591dada2c5ccae0630dfebf)))))
(br 201
(br 166
(br 130 (k 5 11 0x31db6c5977334ed6312659a4299c2c9f97e8fcacada9e63a5686c3c2ee56ff) (k 8 15 0x52c75234d44ae3b034250f257150d1575339593f4cd036b89f9773b4ac68c2e3e4cd234ac232ff95aae9f2103fe42b7aa663a6ebb91a3e8591548607672665596615e96a6ca735d7347c5dd9c4dc864647d5b859671fc9f81a8c42e66b1aae3f85c9098689b6e89b4ec8cab2cc999ba86c2d464c486adea2a8268a671d26eb3c244eb5cc381afc99886a6a8cd3d2b2fe460bd398b64b50916ede28a733394663ccc63a1abb1096393b3f8f826cab4669e59953ada572d276ada569ac348fc561e59e06db))
(br 86
(k 5 10 0x2ec4acc749d0f4d95f43e0643d671313389a168190d4d61edb049a44b9819b6bf)
(br 76 (br 147 (k 4 8 0x474a381a6d334ed2b137aca0a899470b) (br 169 (k 3 4 0x16725a85cdd2b) (k 7 15 0x2eec69ba84c344ae0685d1459b1cff22a5aa1225659c8513295058e90531cff5e9132fdba969845661aa2ade7f85aa132d2f4509671d256dd30eac20e064157661896a5685c349d515056da348e8b9ade1795ea7a6cbb36c9d31e4622d3b26d4f89891a269b1aebb7fa16a3))) (br 66 (br 206 (k 5 9 0x4851354d332f689b572324687aec90a270b226db17e9fa1f2b) (k 8 15 0x15d14f4ad37908b5455038992b6dc74a0a3add1098eae270c346da43352265d9b7051fe3fd45c3999218aa36d2331d0b43cff9f8ff4588b21ea74e90348d0b36d13848bf3fc8b26ea998e7fcfc86a3b5110f538fa9d226859b7091a87fa2c451f481976b50e186a8a9aa0aa72428aa8a9ab446ec24e222d534cc931164993703226829270b21e84b6d1fc52069595bc1ace4351d8991d4d64229541475b61470b44cdb828db48505314c3a13156346d8db485034591340d6a84c74b2a3a82b74aea629ac3763d9)) (br 56 (br 226 (k 6 9 0x1032ec96a6aa2b449aa0aa71ba82b0c8aa5a708e18e8ff82cccc5a26999b685c245c592242bdb2a6a8e8bf708db30e0bb1) (k 7 15 0x40cbb0db8297a3fe6ad117a9aa0aa71ba82b0c8ea6aac91d708ff82ccc319c3091a1206cab8881a1695c84790c65ea8c86c4cdb8e921217679a8869fe63c4d3559c7fafd922fdc244cdb30ce182ec4474ea3199226f1d4d57aaf965c19c228b0b30cdb82840d957110b4ae42436266dc744c54989acec1b24b3a433517ec1b841c92bb890270c1763d9)) (k 5 8 0x4850536d132b689b44359b6bf46443e0a5e9c32b))))))
(br 206
(br 166
(k 8 14 0x47d1d4844163e90aec5f9ae98ab6b30bb4fe424f4bf30d219988ead22ce0b33484bf4fe3f2b09ea42ff43656adaa70f0a54d612c8a2a999334fd0fac96343d514fc8aa3b339e8bddcc8b2ed674ae422af094b5154cc3f9173f4ad7f231365797ead857c75319b898a3abb8be1cca32ed8663ccc5de66a9cfe3e959314261edb21e84a1a4cd3f4ad1f90aceac887cce0a0d1b1c7d5b5193f4cd7f0b10927cbf4fe4699a1e98a3218b0d31d458e90d31d3751461a62bf959674ae4303)
(br 86
(k 5 12 0x24e9b56e822be3a43cb367e467fa171315b4acff476269992b26e065dcf457e2687b6c819b6bf)
(br 56
(k 7 15 0x5c57d59cbf4f4a4a62b290a57e8a9ed6417e4dad47d314acb75324dc90a9268bfd0db88628fa995c43ac348531913afc744aca22aa98ace9bc84db3a93d36ebf3512b2ed0342d6a4753d9989fc34899af533fda223a6ead4c559515bcaf45ea1a2f53a62b8499896a1f134ce56619b705)
(br 46 (k 6 14 0x21eb31ec975ed16adc4c89ab72323a51d234d6b6bdc0c4764689a1edb1ae89c2c435ae6e98a53aec4b913414dbaf93e40d7e9fa1f2b) (br 36 (k 6 13 0x13650ad47d2745ab74bd17a3e8ea4cd2b6ec549591348536688ff5f9b6c522a6ec149097e9ba26a99414d5661663fd46aca6d1356e462275b999234cd76485138591d425b64753121f133865685) (br 26 (k 6 11 0x56cadccd0328a9b98ea993f91a0b2b20a44d470b22a82b6c48dae53aec22d5b89a463168b5ee0640c9d4fc8b23ab39592b414a344e162253d4aca75d8a52831d425b685) (br 16 (k 7 14 0xf31d0b52d0bf8aaf45ec150d1d441512478be5f942b525a5e8799384dc755d2f4c2c52464ba3453a7449d0f5998699a5685b748ea8e3daf689913adaa65553726e486f69b44d5b91891d6e66243231ae5398b335d92144e1642545475b621f134c51d21ea53865685) (br 76 (k 6 15 0x17e9b1836ac9329d3713226619ad8b22661d6c44d36c5923adc0c48eb7332be4deb2a9a1e91a0b2b0ada6e4648d5395aecac92343e8282b6c4ce0a899b6345470b) (br 130 (k 3 4 0x4acff26687c4cdb) (br 112 (k 3 5 0x8aa3b1328cbf) (k 7 15 0x899132cc6ba98bda6d1356e4656e669592128d762572144e1644d096daf445436e827fcf50d5ee0c6486da3ca94ad7a21abd327066317ec8ace90a6695a16266bf3fd0f8991d6d9d4bda5699a265d9b75f)))))))))))
(br 166
(br 129
(k 7 13 0xc5514a527f1d4546393735e2a2761a4ace14c5095ecf48a92363d2b57d3f9ed9c42e464c48930e568a92b48d311571d629234c52b21b1d5e89ab150d2dea2c742d4e84ea455abf13f4c6cead8c34c66edb0c72ae3a9a93f4dc75515352baa2cc61a4fe2aa317e31e662325fced2363d5fb390d5165721)
(br 133 (br 95 (k 4 5 0x212425733f29e26eff35d1733) (br 130 (k 5 8 0x1ae24d7328e9eaec852d10f95ae64ad6f525664b66f33) (k 7 15 0x474a5514d1525354250f4344b55329f453750d958a2a1b4f29e499ad364aee64ad3f598a79773321a5cabc84a5a4cc3dae53d3f2cd093463f2113f1ba849aebb90d9c5e8b96291f68d734dd332ce3a86b6c26cb35290a4693aa28b39a8398d6ad9dc832cc9b6ea1aa3))) (br 127 (br 85 (k 5 11 0x146bd434c72a55b11f82b065ea1e96ace2e70d909219e97f2b) (k 7 15 0x1634fc8b3169b1365fa6f7b1466ba6e8fae659d7b5cc9e9469b17ad74dd1f91890a3e51af4c7b189d9aeb3a3f2126f3da9aed5b2f613d5ea0aa735cc52b577330a14ce4282a7b2b1164d8a5414c55d863ccd45ad8bb11f8298ac197e9ea433343e56c3)) (br 135 (k 7 13 0x4351515b53e4699a628c90d95cf46b8b35f49d2e50d2a586558b32ed4f918a8cec455870d2e4c795c849d9565dab61870d95c14a9ac69993354d238f85be9f2358d7b23f534d9ab2331fb991f43553ad9534cd31464b795686aa68cc7d5b5985cd4ca78bb61c3656db) (br 149 (k 5 10 0x58d514b4a8cfcbf0b1a9e53db65fd155320a5d97f8b998ab31cb93850d5467f1f) (k 8 15 0x26b530bb2cec61fca9ac6bb9fcec47d462cd1f6d97e2ae57c353731e2a47cbfa88bdd65832fcdb1766da32a998f159f8c72e49d23edb2fe5a5ec9d5f42f5464b95eb915ea7a7f0d31e43230dba78d756d3a36cd756e6e4752d4d4ad315726385997e90a0b3b28c8297e51d6c13a735fa4282aac9db07231734dd8354ce62a6af9cc6e4b48ec26de2628ea122fc899d9ccce9f8a117a4eacca75188ed3d8edb0a76d8ab82884aae423158e56aee3f33))))))
(br 86
(k 7 14 0x4ae4e8494a8aa1eb32ec95a6626e599745393e073d08aa1287a4ebd31ea79fec734536345261164dd7d0f81899d7d0f59c4c8a88aabd5f2bb4f4ce264b61644e064b5154ad3587b6c26a5ea44b98185cc0db6bf)
(br 76
(br 216
(br 130 (k 4 5 0xdd4fc95a17871b6859fcd7) (br 142 (k 5 9 0x127a793fb989dafb234ce6e95c848691540d46d58c23450346c4c95915899ff3d) (k 6 15 0x5acb549454dd0655556f31d7a4b50b5558a5a863adebd2d62a48d0f44d2b42dbb6512db29baa525aa8a437d2422f4ddb29ff3d0c796aaa167132fdba24ebd454dd9ed0462a1ae1)))
(br 236
(br 130 (k 4 6 0x1134cd2b2ec87a42db27f0b) (br 109 (k 5 9 0xc596a2a9eaf491df45ea62aea7a9693aa298b41) (k 7 15 0x8199759c5498aa2a4945262aacb5496488aa0765529474eefa3455352503a09c240c8d8ec4c2ee467fa164ed2b42d094cd0389d9c4c53749d1d89a069997695cf422c9b30e4648dfe4252789a669589b2468b4ae06bf2124c50986a8a8aa7a5289ea4f2b206bb26e9e94693cec9fc2e3b21)))
(br 71 (k 5 11 0x9ea565f93631ea62a51b1349c2967aa2a2a4ac9b8ea83033fcad9bb0b) (br 56 (k 6 11 0x4f41e4bfb8b24c3986bca13650c55aaca8a9ba9ea8b5927e4cd099b889ad61aa2945424b54ec74e1226619b705) (br 41 (k 6 11 0x12331d2b16756e4693dbc899ae99ade93a56af4fc3160693afc36d3d51d0586c3c6bae685a46b3ab661873454978997eff) (br 26 (k 6 11 0xc54f47d28489344418fa50905449039e9a2d70d62f91222cdb9eacc5da9c40ebe87a7e57cac40d233fd161fcd6959b6bf) (br 147 (k 4 9 0x44cb34ac5f2fc89a56af274a0cb509) (br 158 (k 3 4 0x13f44c98c3cff) (br 169 (k 3 5 0x96c35155152b) (k 6 15 0x1235cd134cd0330c7326f7d5bd45186ff274274c7919fe1668b5ed5b26caf89a16a311648cff42d469587c918bf7fa1e61))))))))))
(br 66 (br 236 (k 7 15 0x1155152143c9aa7a4f606a290d4f4d1908d193e641ff3b54e62aaa7aa093d99a8b8724695a16879ff3f20abca7a68a66a0d44414dd99a823e870c0d0f53a745ce065ce46859b650595386270922a528dda089ba572136ca8a068ac4e3a36d6723b219a87fc748ed04a0cd67a205714d61a2750d475c24acdb44c9fc560bb1) (br 226 (k 8 15 0x10b43c2b6ff99a8a67c7f5be063464f991314d53d8698e7fa8b8724695a16879ff3f1163e8e1414c53768240d2343d4e9d2669d94189a166dc248698ea29fe0f8ff51486344a72a8bf43c5fbfd1647482cf46896b0da893731cff9f86b9fe52a2c89a1e70a9c7d4e9134ed0b36e123522687a0a3753d4166640d0b2069b2ed6a24e7faf505688e1849c416a84a6e2649a6656c908f25fa2c9326e0644d0585915425b68f) (k 7 15 0x1315044dd2b5764240e264ddb71d1fe90a56b39b7350ff8ea6a2f4dda0cf4b8a6b0d23a9aace5fb8445627051418a885a57212071336e3a23a6dd067a1fe63af4a5454c59a91d5c535869132fdc24acbb36e0a3509ba572136d134c63a649c236c9bc866a44d2b828811a67a71063a6c9389a6643515243358192141616294b3455b68f))) (k 7 14 0x13d10d0e46945676434ff5e8ffafc7413faaa77215463a3ca937112b43642899b64c57a9ed9491a061772342d2bb38f21fe4e98f4f20737908c56d8819ecd45a97a082bd89b061febd5fb2489b065fa7ae12269da66959b6619c305)))))))))))))))
  · exact (br 86
(br 156
(br 112
(br 158 (k 2 3 0xa52d545) (k 7 15 0x55ae4bb2fc559353fd372ad7e5d895a6aa95ccb42e54a167132fc2ce2687a2f4b0b389a7e8797681a468bdd4a0d666abd15695a922265f90a388d250aae6a2ad53586ba4ea6ec512d9aaca428bf4dd8b4d0872fd8b45))
(br 94 (br 154 (br 172 (k 5 10 0x4562699a5649d76918ffd2a342ac9b89a465d966dd093e74dd69515b0927a9adf41) (k 7 15 0x2da45922a492d63ac2a995686c4c96a26b91134cf12dcb4234bfd2709121ca8a5ac719429e5a45aad0d898968ab135c93f2bb2d14a32df4dd14e68ee42ed4eaea66697f8378c296c4cd1939745052d5bca0df41ad6f2151f6111f5325a45aad0d8997d22695a1e85cb5235c8a78a553cb57d375ff75)) (k 7 14 0x29b750eb65294a7913a092342c89a9e93d054a232a5a68a0c4d2748d191b70f24687dd462516a09d6ca36d6122693b1cab4dc2db4189a77895356562cb491a8e7fb2a8cb12a68ae9324fe2e65b2893a970a2468ba954dba851624c2d654d42cf42cd6925ca3aeb595358a1b68d195695d4b4b15a542c34919fe8ba6226659d7c23d1a91b16b21b691a6686bfcaf2969a2325598b13113a9cee8315)) (br 82 (k 8 15 0x28d1347956b3119a6a9226d2708e4daef459ab1c21ca39aa92bb0288ea458de44cd58e5999e31c53b6d7231c93acc611441b47da0ae5a234499a4cb44d57659889a064b537351237f93589a8b196385d98e51535892669209b47d6d8989b9a8fec72cda3150515b6ac93b4b6266111e49d1363a44a287a44eeac4861174b6996b2a19a8691563495950cd4da2643291f4cd154d1326db2ac4a27154d44b51551626ac985a2175c4cd49953692c5) (br 154 (br 52 (k 5 13 0x1237fa8a89a4e5fbed3321b1724e4dacc152caa7655a9afb96ae4c51b6818ee5f92d5c98a8d) (br 46 (k 6 11 0x5b45551428a825a9a22abfc8d075155455650f27051184ea688510a28d5aa1ad08c7a0ab2b90bb2a5fe93972679a291) (k 7 15 0x44c6395607228c4d41b7ac36d21a552166e5a18991557577a0d14208a33b04118a67d1455898c59da6c44ca3b68aa19f87a28cf57c9c28b72a096a68bfc688ca8c823936b51f63096b2d464a22d74227ca917eb5a0ae4a2972d091324e911465d9a2ff16a62847c55b64fabca290a5aae6b22b24fbfd533748f09b2bd13ac87b0d1155f92f452d4cf3445aae75a8d))) (k 7 12 0xdb33cbb28ca298aaf28a428af62cc4999462350d1532d5d98e68bfcb9085869a20cb0d0af869fe5d936b54c8d10b3939224dc354d62898c34318ad642d4d1515ba8a8c5a68eb652ca5aa9aa29455358a44c54dec4dd7cc51b62b41)))))
(br 171
(br 166
(br 129 (k 6 14 0x1092775126a84935544914266217ec2a14c93163a4d52b8ac357d263450fb4797f53070c8d2b86cdc4f5338e9355b6623ec9b58d4f2635d5de12c70a34f63a849c29d) (k 8 15 0x12b8ea6aa4899cdd494ae5b0b070a175d3453f18eb294a5c9ff2d8ec8c59d75858bf95c6495c5d0d2668ba564793565e1a5d891cdc9aaf70d9d85794b2b4de8a18ebdadf238e8a34f5332bc47576bf26e9ea96ada6c8f1234ccaf2fd7a63a1a68bec5265a8ea8e9f8fb4de66db7fc5422abf01f9d55d9aa3270acca752c12a5e9fe639737551ab2a5a6e46192469433726aa08accd62b233749aaa2709bb334c52d465f65251d515354b51945e17092164f6b60bd385770d42c9d9591e4354e43553275670f))
(br 109 (k 6 14 0x14a62c748bcd45054f4ccd14aca78ea767da463fcc94d61a2c6af15e4313c674ccc789cb42628f4fe3a85a1a2d28f57e2703) (br 137 (k 6 11 0x4cd0f2cebda2e325268585e9a2634dabc1babd16ad157a8c17a8ec353357864abc99a8c9740c3e932bd4790d8793ab32161932d14aa2c25034d89b3592351cff564c94746b4190b1ad66c7) (br 158 (br 125 (k 3 4 0x11914f93a7f17) (k 6 15 0x21ea2a3a9fa5b2b22e95ccca31513763a84a7eb48c754d09516625f61a879358ca6651e4e95c0cff)) (br 172 (k 5 9 0x1bb2347486a8284a3aa2c9c6ea3a8bcfc8eccc9191e4e89ac35766ea170f) (br 165 (k 6 15 0x57c8c598a0c750d516169ba4e7fa567dcb4859f73310b49d235994e7dc250f0b961c9d42d099aa1a98a1e9ba5703) (br 179 (k 6 12 0x22e87aec6ea8a276972bca724cbb96a66fb18a86c0c325417d976792c6a794f2bd3f919fe2172d54541515197da2e99a06a3) (k 6 15 0x12b4656543545216b1a665dcb425aa8a2f652d61a6e90b8e90ba2a7e2d4a5516129986ec8cfb0a74c63a4d62e9bc0c8b9f73316f574a985a6e7fa66465f65dcb6eaa314128e5a6292d5461a5d68b91))))))))
(br 176
(br 166
(br 138 (k 6 12 0x2553534486a9eaca4687abc4dd3f43cc3a5b1f6d82f67eaea6b2d4f5334ddf64f4b58ce3daec5395e6397ea391bfcafada48d3740e3309) (br 134 (k 4 5 0x1593fce11c2a2a6b0312aa2a7b09) (br 158 (k 0 0 0x0) (br 110 (k 5 9 0x91c24ff24681a66a31414b5195161223dfebf28a91a5a95a1f4b21359) (br 150 (k 6 15 0x2fcdb0972259f7faee4d8ffb1a9e1b7355157270c7c2fd4b7f96736e9e9dc8c3fe5653e76859350eb5d7dc6448e16af8d2d9c68d2d4aa2c242bcbb31cff2e5b70f) (k 3 6 0x17aaccd50343d09))))))
(br 154 (k 6 12 0x11348c5e96a599193feb66eccc87cfc6ed147f9234350fb39194351f51867966bbab76315e59ccd0f0a57d9a2c789885a5d3f2cd232765da95b72d0bd899b69ea5703) (br 134 (k 6 11 0x13b40c5672aa598ab2c9c84b4a42aca5acf5511c28487f324e1246cad28915952a36d8a5acb433ee245eca49eb345) (br 98 (k 3 4 0xa593b6dcb559) (br 162 (k 3 3 0x4649d9c32d) (k 7 15 0x17511343e4e95a46bacf5651c35152464c64b52563fd23a49a2282a49a2a517a52dc4c90eae1ba92357d534ed8906da169759d333fd4a1fea54cd0452b252a504c93876a1b71354d3f2ed2b49c4a9a30f21719b28c93456b2d))))))
(br 181
(br 166
(br 129 (k 6 13 0x4798e5593a11e86957751576551515438bd324bb16695b1d0d3ec749ea6a99a6291c246283faf4c555afaa98c523e8a4ad351fcc563a944ae1a8e98ae1) (br 135 (k 5 10 0x3fd2a434b93feb2bb24c13246926bb4a9594ed0e9b23f4b11595aac8aa1ab9aa6b192647e66db) (br 138 (k 6 9 0x8fced53166425538fa6f3323f2b137a289aa8337848af9dbec8f9639da66ff29631cffbd85da970d31e6a3fe3323) (k 8 15 0x4c68a9ea765cc5c519565d834a8ab8cdcb8d0e164f6571d0bb28e3aff0c59bab72323a5298a70a6b1f176b39b64ccbb4fc67e634b58d4f296e18f83863e95a86ff1518fade31cafb3cc54f91a762a46152cb92fc2ed7e6da96c55945ca942a6f2a8ad2b89a3458e87da8c8b2deaf1fe9daee332d4348f88d386667f89acdd1f26abf24c21546a5a6c8693a4d58eb3919414cd3145d1910b1d514654752352a52d4aa2cb5358584294a96a6b234654b26252ce196c7df709))))
(br 135 (k 6 14 0xe11032ee62bd3241568495e63c4d0b2ed2b9889b2ee462ad039fcd449976dd0af3fece31ca949cab24e272d) (br 129 (k 6 13 0x26aa4c5d4513b8ba12dd4cc44d4b4fe6ac526b0b1ba4fd8b1911e4f96f4f68eb3931a78a2cf51352ebe14f6f1b78b275452ce7f1d13f8e91d9ac349ecac2f565514b54351d4fe7b27) (br 147 (k 6 12 0x10d475452ed331c2528b8c75413856a45eca4768b3d21a8e98b912ca5a98a4eca1215512d4c586a8a48d2b8ed6499d2c578dd8ba8e54e8313) (br 132 (k 5 8 0x91d2d335bc5e95eb32acb79355144faeb1c53caf91a662ccc72e616465f64b63ebb) (br 150 (k 6 15 0x23f332a2998a9b1b1c9aa3e576cedbcfc5dd31899b67d9a185a7e91a1a8f91fa8d2c6da966e83ec9e36d3d54b1c91d2c7f9f691abc85ccefa51ea36f16754616919518faecb19773b) (k 6 12 0x31ca32acbb0af52d778ea6a6ec2c859bb194ac52d5eb7abf133fc565415763aa4a3236d133866b1f)))))))
(br 186
(br 161
(br 129
(br 149 (k 4 5 0x1371d43d3d21a5ca8a95) (br 140 (k 4 7 0x4d4aea6a4d67e33c4ecfd459ec753729ac5) (br 139 (k 5 9 0x7f52aac8f274295099aa66c754c58d4b4fe6aa6a8b37135529c2c5) (k 6 15 0x13113f1376f5c96f4793a4cd3563b6a5dca8a66aed1cae93a99d9caed7efa1775ccff165c53554579a2c744f63a9aa6e98c24a3a669f94f4fe6b0b05acc53f4d63a9bc34a0aa70f))))
(br 135 (k 6 14 0x3fc4b90b7b4db1648cffad9235051fa58b349c4c59ccc8691f2b09acb626294b995aaca697a6285cac67fa565b0b31631efab7aa68695e5c9c2bb) (br 132 (k 7 14 0x26e274b29268a2f0b2ccab19c42d567f22e8f9fe2ccb9919f6a3166559f77b08fa8e2685967630ff5e96a64973331667da46c0b263ee663fd4f15af621a9544d3db78b1c2cfb44c89af62bae8fb2cc9ec72168fa1a1c30d31cb9919f6bb) (br 159 (k 6 10 0xdb26b0b23a62c652b23a2ecdb9ac7cfb3fc7f90b959331325a9a30b2972b8ea1a167b8c764612351a971d3863f2d) (br 162 (k 6 9 0xfb216af61d7b23e8ed2c68b1cbb1358f9354f62e1ba64cd4e18c89ab1cb52e4c91baa92566db463b33) (br 168 (k 3 5 0x11d534c54f537) (br 165 (k 6 13 0x5bcc715e63c4cbb3ec5763a62a929aa9b0b4ad1729a62a931f15d2d535346162a4b3344a0b1d5b4c54989a5618eff9191d58d4153579524e18f9714c61b2d) (k 8 15 0xff47cfb2ccdb2267da16958ff1464ba6abbc2cfb376deaf2178722695a3f7b0a3344fb5493147468a8d2e42cfb09fab0b6198eab392297282529f668a8ede3fcd13ed4f29e689f697bd8899ff5d53d4134486a32fbb1b1c53e468f8bebb070af4b9315562168c9f6db45cd12d4c9518fb53897598ab5ec53e268fa2edb4acb78f6af9fe4fc2c5be268cbecb3638adc4cfb4ad1926a4bc2d175791f3ed172bd7733))))))))
(br 81
(k 7 15 0x15d5a58eb1a972347d1742c2c70b465358f8758e935525530bb85a6a1f53525552c7276472d5148e91f91cfc85a7a42cff8e852cd63e8bccc4e933295458ea328bc0c4b58e5f88f434ff649352a57a4654a4d5195787fa06a95b63b15)
(br 71
(k 6 10 0x63cad4b4751f45454db659a170f08551535476170916647cb3548ff2bd8a4995623a9acad4f859f73314a8a919848bf8e9c303)
(br 191 (k 6 15 0x262a7c8d194743fc9d2acb931d5395a3e539670f5147fa3b1523e8cac62ce162f54954c9f45cb34353791c244650d47523849454754a255c303) (br 61 (k 8 15 0x10b22b2b2969fa2a87c8c1d50f3488eb1d0b2992aad8ae47517a28c94e9733318ea292b5593b032168ca3e4752b8a91747e122ad0b36e1e077384b95dc7c70aaca293ab342c8abee66212c751495aac9d81e9cb1b0691afa29f232f8ff8a94b3ee12434ff8796f1fe70a54639f6b79a496a7a8eae49d10ea5aacb7a9745998c734f2b5144d90eab27607cf23e91a2e3863a3245dae49d2ae5a869173ed23436124b4dd4361e2465dbfd6f2ad0d8a8425ba8a9c28693a9536e0793) (br 51 (br 221 (k 6 11 0x1234ac4250f6e8cf2ce5a3fe2a70a1a951337da4681afc4cd5395ae6599367d90f8fb6c8fa2a47e8a58e1247cb39993736cbf8194f47e1fa7) (br 231 (br 201 (k 5 13 0x1230cf4b54a4c8b95ea2a70a1a64a548592d4552a872162cdf691a06bf13f45e565f9f643e3edb) (k 6 15 0x53cfb18143c9740d15528bb2bcb3344cf4c85dcb5695057a70992951f640e6e8fa1c47666bdac65ee4695d6457a06bf25a8a91f87a06db)) (br 201 (k 6 15 0x5ca94c904d92257b1cab274ff6e91f43d2396855c24ff8aa1a9522a4b5154aa1c4cdf659906918fe57867a657681afc4351f7f92d9891f8e972db) (k 6 14 0x40d0943c4dd3340d0f6e9094651f43e5a425633fe2a86a5452932648a514a7f8de993252a792668793343c8ac0d2a872668a91591a5687d644752396a2a4661e81b6c8a93784a06bf)))) (k 6 11 0x2bc7f0af425ba2bd8a8a9158eb1c84a2b0d09b24cbf7d8a52f57643db6ff212314e199909639334b9313850987aac42ce143d19969098ea1ab9)))))))
(br 191
(br 161 (br 109 (k 4 5 0x26a8f57c29c678ecfc9f) (k 8 15 0x18e5ddbd7b1ff636444355e25c59aa58f132465dcf4aca3a9e891c352d89c9c91a9a9e90d6956a1f6434c789b6b2d6287fa571d44d0d9ad2c7d97645cff4764f452ce6d6969e9233ed1793cfc96a9a86a7a2e4bb5a92d4f51d528bb2cd590a725cab7f9f74b15e63c4d3d9a89dc4d1da2c2431c529feab2964324c9b276b39584eaa6b39195952e1613ab3136c71fe9daa6ab24e270f14a49a6a2f487acc23a5e9fd0f55966c71639ab3e261659ec7591685495193d28d13b385266a98c750f4ae9703)) (k 7 13 0x1c30b2a659cad4b2165d96651c7d1d0ff53ea64ec8c146c75289bced5e8e93b4b4934ddfe17657a9268bfc4d58957c36471509ac553147d197d85dced377fa2e0b3b3ab2a5cd49a92a52b8519918bb564a552c752148bb5aa5ab33536acac761709153559b636d762ed0b4984daeccf47ca79189b15663a94af425670f1c247523a5898c7535519314251d3867a295234c463c75b622b0912348c757f03))
(br 196
(br 161 (k 8 15 0x81b75495345d8ff5e94d4690964cb4a6a06a494996c344ad239eada49d03206ccae3098e8bd1b6652a399282a699295524a8b32b8a563fd6349e93a596a94146a5c9e3a6ea9a27f279ea328783ed3c136a58fe8c9f4ea4ad744aa9c465135e9c252bee5b6512b4fe668194b43d132565a84884c767a5251d23b59868bb6ead4b7a7a1feccd6c898db09212a52cd4d998919ff09a59593fc476cea5a7b099f94b4f455c4e1e297094ecb1a6684c4c8ba2686b6e062cc5a9665d27643546412767fa545dec62ae1e998fb4258f13216898c791a574b14d998bb53913435237db6e5b351fe56c4eacca54fe3a32adac769a3fd4b23a9db6c63c4e5a246adc4d4b878db44e06c5) (br 81 (k 7 13 0x86c253306da3f9548cc9969ba86a546d4b98e9856554996a949987dc64b1c7d4b969ba86a07352a29ba2e8ca5b65137266c72ad0d84884cdcab31d4a2130d578c94dd1f4cd2317a869b654aecc72fdfe23d0331cff2ae3b15) (br 71 (k 6 13 0x42d4b31c8b8c52963b3315e7d9ff1512d435197d93385c242e49b59d5b47db6859670f059e124ecde3286a1e8ba66958a3ced334ad0d8e9c303) (br 61 (k 7 15 0x52c753d0c52e5355f92a3fdb647e972d12d4f52a52a6b0925b0f23a45c99c258e11f5498ebb3ecdb7fc548a8fb84c3486afaa59b64e98f0308fae4ab31c9dbfe5a4b5354f61231cff87884b1cff8a9151f7098686dc34ab31e07cf1b62071d3fc9ac257d6396f62cff5f5562553a14a4acb51d5ca1b93) (k 7 12 0x12b48d0f40c87d6443eb68fd2c7fa16454cf7da4681afc4b4af7f9565ca1adb11d84a1e1673348d2b8a9152467f9567da170923b3340d7e1fe9b98e57a1b1523ab1a772d2767fc3d036d91526b0943e7a67)))))
(br 201
(br 161 (br 109 (k 6 10 0x176c5045344a98ea634523a5ea7f3511d48d1f9f92347e962cca5a5e6626a52b2486af44aa8ab9579772d16f27d3f8e9139aa1b03) (br 137 (k 7 13 0xafa9ebdade5756387a962bdb16955d998b7adabd84cd4192dd99a069398b450ff4ed1f8790f5be6aa8a8a5164e4d54f33d5f81c345156f9aa6213aa8aacb32be671d06b578ee6797b1a38f2b67dd9c77518fb1de1628d7b19f0f49c91abd36292bd14ad14355616aa0cd49ba82c9295672d) (k 8 15 0x10b3fd033ed231668b9a26ea1a3fe8a4754ab2896a1b0b15f2345d3340ecea329a49d173868a868b79ba9fa6735594b1ad2a89374ae7e81d35454342ce132db3a54969927fa461ff4521ab525a4b57aa5518b55152d4ae448ea8a84a662bf338b9fe42cff8fa1e9390f22e87aac9326cbb959177d8a321a63aee474b26a988bb15e47c2d2b3fe3a26b0b4ecff434fb27e63a97238491d246dd2569d9f74593891cd54d0b591c361f59))) (br 81 (k 6 12 0xdd51491a3f0d47486a6b0323b331f64cd358f8ff8ea472d07fd65671fe63c8d3752d2d9a95247d3718f2340e324d4a9346db15) (br 51 (k 6 9 0x11d23b091f695a471543c8f9338584caee4648d3524698d65f681afc47e3a4ad0b48e6a47d234748fa7eff8a95b47e5a25a8aa1b2b2cd1f87a06db) (br 71 (k 5 13 0x8aabd6f1fc97424c714b36d661b68b25e3e959267f9567da173312d435356da170f11d6d97f03) (br 31 (k 6 11 0x36c1ad764d9b64552d7dc8c4e9568318e5593ab30fb639564eccd0312336d0342e1a2ecbf15edb7f9531ff3343d031665dab24dc258e1764ba1afb42c59a130f55891cb50d43d7253) (k 8 15 0x1151f6274ab5992691d2c48d317da9659a1c8a8fb24cb348e96950b3959f62ecfb91d9c559fe2be122ae2a96afc2ce3a274b996a1e8aa1adb40c91a0643d1f48c99966919e47d9fe9193c2acb33c974599f691a1e9621f3548c86c2ce112396a1a8aa07676448ae0d2a2468ec250f0c99ab4ab6c56b221a8bbed0b1f6499072340d7e2a31d22e91973352bc6395f154345797255cb45ca1b0f40db6530c7918dd28a2758a55c7666212c73fcab8a8b925c8b274ab9693348c59b6e1e819031725590f47cd648d0f4b24687a3e54a1670891cb50d45503b3a5484a1e2467fcd56d8ad643ed764595e81afc578af8aa5a87a06db2985c84a1e2fdfe4fd0f2bd51267096386dcb51d4357236d3a3ed568192322a3fcab2e5233cd6491923b3a1c55a474b0c71fe167da46bf1762d9516395e87b6c63c0ca62b))))))
(br 161
(br 109
(k 7 13 0x468a0aa298a9ba56d54b1d0af3154aadaba59a9b3516318f6f52eca2f4c92e4c79a8c713646a5c8fd2d4a1fe52a628eb1d4b4ed8a47d772d2322be264b63e8b868a947fa268ba5c3fe675b2ce3a86d147da3e1457fa6b192ba998a3539a31d47d2396cfc9aa6285852cd50b4c58a51ca293a98a9b4f11eaddbc9f28a4d5724ecfe3a53d5f8991d57e1b03)
(br 137
(br 129 (k 5 10 0x31cb356c4351da39929adbc6ead34f2a6a0a6b0f2d259d7ca2a1a9da321e47d957639aa4ecf) (k 8 15 0x33cb319eb392633d462f50d558975991f53cb633c86aacff4b26eaf9fe858a4cd6de56d3148d4fa5abcae93217b234d4a57d935295a2c717a25d661f6974c5695394b37459cd55e28efb42cb3149bba8e8fa9eab63ccc4da3e53d46bd966b789adbd5e52535998a7cd5452958f092469892d50535638c71fcb96789a98cff23c9d2e4c75789ac346294a35a6aa5b1c9d5992d43535558b326b0d49c3cb29651d485314b554c67a9f17868a096b5d6e8c9385412835396a8b27))
(br 158 (k 7 14 0x2acbd21e57aee2e9691d93cccff0ab878e12ae2e49e3a26b0f51d3f3fd1d4d9355dcaca28a290ab2c75414988c9c2b2a8b17277274ac2f4d1d2a8b1d529272cb1d4ae8e09d9fab71d425314350f27f174ae6b031475453b5064e95a6a99899af63217a7094b278bbec2e4ff5a94a4feca544a554cb94fcaf13ab38786496a70c365b23) (br 172 (k 6 12 0x26a5296a6ec8d1f26e296471d26a98a124d63e26a68c2c57a9ebb17a59c7d2b3fe3b331232cb312ca5ad461a8fa12a0ada18a59c8c50aa32b8e93ba2c9c5da564296a2f50d9aa9a3fdbb0f) (br 165 (br 154 (br 145 (k 3 6 0x1fea7a92bccb509) (br 150 (k 3 7 0x505878ec2cfb4ad79) (k 5 15 0x5c509a7c0d6718181cfd370cf53d3f81c5cbb3fcfb22e7d9ff3315da7cc50f0ab2ce1e43e072b))) (k 6 13 0x2d48190331d493c9034b546325233fd6a2f4d12d4ea42c744c63a96c34a094f3ed415e65a81a1f651274ce3a4769a4754d98a823fc5d95f0b21c8d49cfb96b148b86eafaa69ff716063b45)) (br 200 (k 6 9 0x2752d2328ea4c96a94c93fd2325a9face818ffa290d5a92d23a96af54aa32ca8690d49e8a31c9b4265a95) (k 8 15 0x2cd17344dd43442cfb649267fd142ee5aa29175163aa51233ee4e9fd94859f68b84fd776f91859aed0b87863c2d0f3ee664750d8184fd874365b0b3ec2e3355967f2345c85a2f332669ba6286a2f0351899bec59aec6494b031767d9fe8b8bb3ee6681a8cf36717196aca47d3f4ce9a47d2745ce1a294d8688cc2c85cfcff4c45bd760b331edf093fef626b093fce19fc8c8ccad17156424af5d9670f26aa2a2f3340ece95)))))))
(br 81 (k 7 14 0x4354b9ac8c8ea8a9ac2c91a7a8cbec6ea1a5454b98a2e31cab274a55163b0326aa0a62a2a7a8b88f9a3452963b332b6a78a4a954528b511ff358f90b47c9fa76fb8c9452963b2d06d9092457a5f99e8d14a4ed174cd03849330869bc8d5ec90eaa1109126f2b8cb66a4d552297352a4d1b68db27e4fe76fb0bb7f98f2340e3315) (br 71 (br 211 (k 6 12 0xc72bc58c93a598f0915331e564ae768f96685c3c31e3e87966498c5559f63ed4b85ccc1f69ba9cb35e98e6798a4eece31db621d7f03) (k 7 15 0x1b659c54931fc8aabc7da2ac71665798f0916318db64d9265992d376170f256a78bf31e3e47e1e21ec52a56643d26474accad4f859564d5095450b7dccc15122d4e6b21c9559c4a93643acd7a6798e345b626edb59ce16288ec257f03)) (br 61 (br 231 (k 7 12 0xab31c8597b52e47092163fe469dcb44ee1a7fc3c5da1e5790b4758e216c7a28c54e973331154ae1aa295663c0c918ff4ad452acc78a92b29d1f2ce1e4ad4f47d3b3ed4b24c5c93a7fc8e5a4ad2324c95accfb15f8fa56599f6db26257d2c7dcf6664ad3b274c72ae07a7) (k 8 15 0x3fd2321627f7b52e47092168f8ff91cb49192659c3c629a2648c54d50b638b31d8ae4fcd1216c7a28c94e90b3ed733310b4d61abe9b6a293a4258f0318a8a896cc481c747da6681a7b0963909434ae43d235cd337f8b3cd4a53fd56344c54e9655c8fb1bb231265998e55c548596655c3c419265bcb9274ff91cb429db649a4655a16598977dccc4e98e4d55703158872545cb6d3d18f1517699c246ec3c4e98e55c0d0a48c9b2468bbed2b43c45e56a79337dcf49589b8f966db1159190659afccfa7)) (k 6 10 0x2671f43c87cac4daf670c8c8aa12fb26658d317d9153864687a1c4ae2a4567ea8a063ee1287cf44dd7b42e3a4751f48e5a18ea52bd1d136ff8a92b47e1e81b6c91a2a22b2384a06bf)))))))))))))
(br 156
(br 71
(br 81
(br 138 (br 150 (k 4 11 0x14b4f9aa0a9dc4cdb51d373fd1f) (br 87 (k 4 9 0x20aa088d2966ab6c4d373fc9ac5ce1) (k 5 15 0x7da0d3336c2b6b594e55af4d733e268ba76618d17d9b763061cd4e15e94a6894375))) (br 110 (k 6 15 0x28467ad426c7f6196a63a62939f67f8c38fa26a524e999fe0de618fa45a4448944490fa459c4a0aa62644d6622c8cd457581af46193a57a342f4b333cc754e2622d86a4a1a9090d7f9f705) (k 7 14 0x57a34529c255ce12fd669d0de49da240c43c4ce149d6649eb62a670ace9a14e59a164319d2e20d495d59e45d27534ff9eaf42ccaf526268f89dc4d373fc9a9fea5a8ea6c7c1f4b55997268c2cdb5ecb46d8bd4bab6a68536428bae4d75289d4f48ca4285a4ebd2fc4f54a43b1d6649cc367c144142d19e755a93a106cf5a497468299b681ad2b356c81b3d7a55d4b4853747e9a2f6630d)))
(br 112 (k 4 5 0x11f43c5f9870516a3e91b15102206bac5) (br 130 (k 7 14 0xa72aca51dc9b22c36a9299a2a45b7436d4e85af4369ba9094a4d84ce572726d0b14d7ab316650ad41dc8b61b5c89a56858c335d13879139981c90eb335c96aae4ec51ba5dc6f3766613a2755eb33764ebf04de25511664bc2e26a2857a6d2b4cd0b1bafb939271fc9b28586c7) (br 160 (k 6 10 0xb34e8fa688a59691f43e9ac514a44d276296abd25a1567da8b133464e8fb742d4bd5493644d8b15) (br 166 (k 5 9 0x8ba1abd17a5491b150959768a8691aaaa5ac52067da1a87a5add) (br 178 (k 5 7 0x4b52b21e81a571517aaaa7b210599b6bd9e9598ac5c1b6bd2d65b0b) (br 133 (k 2 2 0x2d4a5) (k 7 15 0x5aaab0d5752d4f51520693d7c93d4cae93153e2b171866dbfc7d97e628bf21cc58b88b90eb5286ea4c4c556cca2cd5b33e8a5288ba56b522ebd9eaaa2fa5e8bab5554c5295ba23452a5689b149b54e2a2fcbd33d3156cadb1462994329b689d545f56667d14a52aa6294add0c5294bd37516de8c557ec657c56762d5453745ec55ff59))))))))
(br 66
(br 76
(br 112 (k 3 7 0x4ae9a63c14b5274c5) (br 130 (k 6 11 0x3fc8aa6cbd176a72ac5ea26d73749394a6b848c34812757ab304129576b508124c5e9ba9121c9d939274cd15899277f90b44daebf2267f8fb2764ec7) (k 8 15 0x558ab3fd7e17e6722d8e29aa962b746ea9a9d152226a929da2a506d174a91d445295ba46ad463a9a7faf41b44517ed1ac91724e6ba63233fd7a3769b3d1412d57a6e8bda694db6851682dd2956d4f54d5491a44d3162c54454455a93a629273149d2e818a95e16628aafcd133c4f8a1369b6bb0be39936b5468dd4c48fb5c63976ffa68ff36c1a28dc29ba5aaea8aaab595e92b48490a2a8fbfc458ce2ac4c90b5c5eaaa5ac9f130d)))
(br 78 (k 5 9 0x344f652967350892cd725597e1c4655ec14599130d068acd4a4697edd) (br 69 (k 5 12 0x1c250afca53444547b48d03539565f9a2bd2cc5eb1cdb) (br 42 (k 6 11 0x67c14dd294d11133854e29d36505ba103354f4dd4dd0d689b6bd26a829425e8bd40a1ab30b3a0b4a58ce18c8ca294b39e93d82a1ab9) (br 168 (k 5 10 0x47d3148d1936c4f54d3fcab5ea6e3fe0a6e9051057536e1a43) (br 186 (k 5 9 0xbd3847f97e8f8db3fe4c8697a6e9d470d9ca123291921455197f9ae989c33f) (br 195 (k 5 8 0x23e9195cdb1c2434bd374ae2f50d418ff998bd435b643) (k 7 15 0x22e434dd7d90d81a169195c829fe8ab6c529ba2a50d17681344899565daf4ae15685af4773449f2cd062fc6ea6f1f3fe66414d12168f9febd435b62f43b93e679a2599722ad7a830bb9d9662f61691e844117a86b6c7fccf7a3745c8bd329568317a86b6c5fccf5643))))))))
(br 61
(br 76
(k 8 15 0x12b524598a735cb326d865f887acc832fd8f0518e5d9522a5c24b56a8289b384fa46c54858ab898486c29d23489cb496b1d7d828ab4169a8a85054a16afa70a754d2368ac505faa4488d23ea2a6d116821fe639b4d1ac91f45d0fa68c531d4982b7426d6a3e821d86b51f44593ab1aa2dd16a509bac52282bd022fe8e859feb518a9d1f72a5145dc54b527e4e922c54688a8eaaaa34c53769a02d578ce2a916a8ad45a8fb7555493b148fa628b98a6ed36fa3fd0b0dd5f8fb42d8e2d5764ed87272566dc3ca3a7713186898628fab3216a1cfcdd93c5c5d98e598bb5156a62c84176c51b49d488d23ecb60b0d14a3296a6286f1677d8286296b415944fe2e90c14b2ab2a3a0b3d454ddb09212ab5918a49d7e6dd1c6dc5d0b2162ecdea39b7055361a2fd8ebd)
(br 94
(br 99 (k 3 3 0x11f26c22e46bf) (br 134 (k 4 9 0x49caca2e8281f21e6b1317f0b2ecdb24f03) (br 85 (k 2 2 0x27abf) (br 92 (br 130 (k 1 1 0x113) (br 158 (k 2 3 0x15953517) (k 6 15 0x44d1942c1bcaf2fc61c64271fcb7d6ec6e18bcd8ca52441956d556c652aa475d38b32bcc329f2e7094347ca525cb3becd48ca5b4d))) (k 6 12 0x4644d1dc8326c6513530d552aab2233354894aa6a7ad1082a9e322ccee9e9234fcca399032cd362d5154153d1164d1950b5f85d503354553d26b59689bb61)))))
(br 134 (k 6 15 0x22e53986639030502d27505514b940ad4685895a9d47d20b7d3742da50a8a48a04519a9051f712246fa8d028502af5d56a489a25c8ba4e9ba3485ac9c7fc860b590d1469ba34a0b4d) (br 110 (k 4 10 0xa68ffc48bbd0aca40e82aca945115e5da3505) (k 7 15 0x2e59d3856d044a95a27f9869d17e6893652a34345a12cce1526265263f2d11b454f43ed4f2fe169986196663a74b52353d4ce2e4cdfe1666b9869d4f48d93a5a22cb389c14899b635cb32ed4a27b632bd3f4b4ff2ad6b15)))))
(br 56
(br 76 (br 112 (k 4 8 0xbf2362a96ad47d27440a9aa4a8ac5) (br 130 (k 6 14 0x42c2747d539365e94245cbd6eb0c0fb0d20436a7a9d5eacc35d6685986b50368de9d15cab5991a49cd79fa9a8a9babf166256a922e50e1495c35ba5eb1c374b3898b337586375aec5) (br 166 (k 4 7 0x755144b52337586485aec513b5e98b15) (br 178 (k 4 7 0x68a1edd205214546b65a54d3731e7a4c62abd) (k 7 15 0x4eef640ebf1519443662b512345eeac50988324db5c408de8ba8e85acc2297add18667a842d45598ab69f96644c876eb1493a1621ca336d139dd561a2d4c51f57d2342cd2b86d6ccf1a2dda2913434dd11786ad5459e8bd2d4dd22e7fd7d6d12389b162b59))))) (br 112 (k 5 9 0x1668ba069aad4910b5918ea9a8bb40e2a4d85f90b57a047359af426d7a63a0a9d) (k 7 15 0x28a33caacaa061a46ad49d1124e92246b742d4659ea5a13b579ff198a84e9152cda9409544da2a599a4598d2919aaf40918995e8b9fe98c5448cd45a8cb3d5e848af48d6ed9419e8a87a46ad4911761a2ccab4e9ba3487f99e102b5599ba63cd45aaab3d26b155ed646e89d3451a54a5a3fd31594755e8bd8ad342cd3a6791a548cf30d6a133899b685a4eb322659b757b05)))
(br 51
(br 81 (br 110 (br 130 (k 2 3 0x1273ed13) (k 6 15 0x284819fe7da6296a4e8fa7a2accf5ed3b8993590ab2a51763458657a34ac915a0a9a9927699a3e919febd)) (k 8 15 0x1133451f342294ab1d4e14e9139688926d1b3511b454f45c96a22e89ae4d7528d74b8b92d4d72ecbf5991367c14679ae22e818ee45d3b6195667b5caf18e6b99eb30662a8fe9a93645b454a4cd494fcaf4b470cf48d5ac545f42d2356a328ba8a8fa2173f56ccf2ce0a4c51747cd1a68b90208f6b22a972810b43a94505055245425a9a26da366a235355353b0d2621225a93a59598ee20abf4193d434fa13ab31f5363291730d2d4f50d4157230c86a7b27455a2bd)) (br 130 (k 7 15 0xc520cb3224a11b67fafc89887b0cc52ed6630d123154249cff4543fc4d7e4b5136bddc5da165e8c338490a95156291256d3f2cdae15eb3225155fd846ba266d8a544cd7275665796a2257e2ccdb5e9bc7fa5a2573f2ce1a514ab4dd2d85a1e8987fcfc55acca593a6c0fab32854a5e91362b1c29586579ae1365498a4fcad3363913455335f97add) (br 112 (k 4 8 0xa90bf1965ab51f48d274c5) (br 160 (k 5 9 0x22abf05a98b5d555ba314b596a2b1325a4b46d8a97adb) (k 7 15 0x3ec54b54b53d276dd27a62a2a6e98e21a5998abb26d3b206bf2767fb6efabd14a2f426dae26d4742d664c50b51cff5f97d6b44550ad467d144bab69f966c58691f48cff28aaa96a5298b1318abf6e86d574d1127545432d6467fa2ebd1172fd475aaab0d9e85297a9b1ba5082dc35212d6da8d13f4ad1f868fa6e97a8bb162b592aa5e94a26cbd2a450a362a21b212fc8d5558a969bb4d)))))
(br 46
(br 81
(br 78 (k 5 12 0x6a32cd4b526a5a942b317aa525b4d4f5452245c8c34496705172639670d) (br 110 (k 6 11 0x2ed123e96641a943a8fa154b318c7d48952bd1194ce269fa1a909f693c14548fea8a4e96916991768d) (br 134 (k 4 8 0x2648299ea1344829524c8ca8aaf45e9f475) (k 7 15 0x549324fafc5352d4f5726b87730cab344cf31c832ce2aa50ca4589ab69c28291a23575a28aa3ea7a2e45caccd1968e15b5352353f13268cb62ab516a3288cc5465414fa4c8a5035a5d2389a3e53cd54d14a2acf5055c9355353d455a225a9ec8d1533d7e1cc89a7670a048fae566bd))))
(br 161
(k 5 11 0x689672d5296abd51430d664fd4e50c142960ac525add0bb8297b0d)
(br 41 (k 7 15 0x17ec55b47f234e142caea1b271ae989fe4f50d93a16315c33f0bf62ada469c2858fe938ab31cff4367f8718921ada859c37520a27ec524f0586d446897a6e91a5acb45150d858b5468d72cca2a958a2fc8d315c28b18a40a6ea29fe2361a55) (br 171 (br 31 (k 5 12 0x21aa72fcb3374c71661f21b511ba5acb47f98f3f1763a93e418bf27d4244a2c8296a9d) (k 7 15 0x20ca12cc6797e5e96abbac26ed8c37906398834595486d447fcfc6e96b2d21a82a7454a161bb4511a70c546d1bab5b18a2a1a63a2f0e2d4284e640a1a8b2a90da890d31cff9f9054348d374b5968b54e85c598c342cdb2ec41a2ec658caa436a23750d235052d65a3fe7e2d53a1fe63cfc3696b511ba5acb4419544893e6ba2c5aa742e03)) (br 181 (br 11 (br 21 (br 78 (k 0 0 0x0) (k 5 15 0x62af6b6abe46a1670a2c5da1e4331d2720b5117681a4f632073f24e7091a6e96b2d)) (k 4 9 0x29c7d27e4e9aec51552742c45a348a98ae1)) (k 8 15 0x4fc82a1b511672d1525a8fe551228b18a9d08920caa17ebb2449f20d1648d039f8a5234b53765a2474b0b53bbb0c5b291a858c542eb245682234b342e0a455c36120ab18fe2a8b3968b34ea7e17ebb2449f45dfc31446b746ea3fbd45a4e52d0349c41a4e55b190d31cff9f8b53765a1b5230b53a18b3f20a86d445acb46295246a2c418fa5518a9d1a8516965da1e8b154c720b5117e53cb481cfc91a76fe1ba86a0ab1b7a8b1548aabb3f2ca70a0b2d20b512469db08ac1fc9f218b5968aa4593a11a5acb4551064fa2c9ddd8bf29c9f36c39aecb322efe18abd2350b18a85d648ad044696685c148ab86c21064893e6b90f47f7a8b0ab6321a639ff3f1ba5acb436a4616a749f90da88b5968912ccd7458a11f4832a93a35105a894b31e5a48e7e48d3b7f0aa5767e4165a416a24ed845603)) (k 6 10 0x105166538ff6318a878fe85dd4639566dcfc5397e598bf5dcb4398fe551b659a745097e448ea4893e8b))))))
(br 41
(br 81 (k 8 15 0xcf117a6b1a2e67a9691a2bcd10733ea7a9687a23ace2aa51c223eb33465a4860a2acff194810744d94e8d9aad40b57d2356a32a8a8ba2a3e93f56ccf2ce0a30d512be9a07a812bc549228d0b95a9d4699ac349aa5a4d519605593862a9899e3289aa7b234144193e4da94898ee99906975c91f4d54d4f50d26b15688554d425414b52a45a9524b994d12e54e2a68695e5cced310bf99a0685b8566bd1124891f20713484448fa48d654a1362aa4449184652d450565a1a327d2a57a26a466ca8aaf4a9284a54693f44d03435154c9273fc5eaa686c4e0add) (br 87 (k 6 14 0x1215561aa6aca5a97a8d5045e94aa927a82a1a4f6468bd449ea2e90a8a8691382d0c45d0f27f056e91a5a85dbfc9345d4786c9c5296ae1) (br 69 (k 6 13 0x44c96a9a9ea2e86a0b51136548b546db4434db48c8131d454d93b5154a31cab89893294816bb142d4ff2954d9688d534bd8691382c2c5aa0a468aecb5452358ae1) (br 42 (k 6 10 0x1fe2ee5abd53459c154514a3e97b1515396835d7a81828faa6a8ac502f566b551515166c5ac8b32260a544bd3169b0d) (br 150 (k 6 15 0x18a449ae24ca55ad6653c153d176bf36c5da4e24e899c2c5167052f4b54090f2ed27be8db559fe9b8488823ec161a226c50fb44d8b05434bd3758e43) (k 6 10 0x136859fe8714f1329e7f977050fe5dafc4dd2127b27828e13fd6d8a9036e8b510ec5454939ae7fc14bd5361b3f0b694b41aa9173867aa698a2d555624755361a0dd29487274ce0b51))))))
(br 81
(br 110 (br 130 (k 5 9 0x15259a662ce6a86c4cbb0c789a1a93bfc549766b986fb) (k 7 15 0x28455ad463a467f9f698a5a9394916641cd63e1569db4463aa6260cab6cd6422247d246b2a5152266d16195e29aa927d768d063c8cff123a10b2548ca9091ab6cd54d1c8651f48d4651524448cd54d2882466b132ccbb40f124dcc718e39a44ab5b6820fa9123465126b2bd1a2818bd8f9595b62a5647586a9a99)) (br 94 (br 104 (br 138 (k 4 6 0x29e9d9571910d48b025a94b35) (br 158 (k 2 2 0x294b5) (br 134 (k 2 3 0x1352d465) (k 6 15 0x22691d9448d4aba96b7d009626a5a95755b559408baa05722955614a592e44914489acd3a232255d5594889746cd54d)))) (k 8 15 0x1ac599aa5b230b31533c4b6466522a9aa0a5a9521dc8aa5b192d5053e93a0a29aa5b232629fa5ccaa710330e2a9889922cc3678aca629ec8cca0fa81853154d4b54144b6464c52e655394a9b0a5244e124e82e756d22e45a0a8a9353d0e15fa329e8d5020b3055352d4f66e22cb51354092259414409173d4e92745cb58688f8d2814649dc148cc54beace45cf50d3eacc2be266da3e8581d243551344e90e650d6538d441a9453acc4fd2d3294a48a5e6a246aca9b552a2a59ea1a06696a76a54fc9eace0ab9)) (k 8 15 0x44cec8730c43986812ac599d4e1103449a25389d3fd3652a342cd498993e26b1348d41235a2343352663f2d13b454f490a4e2668bd358d528b92d67a1a4cf25ca5468a536cc331cb34e859c4cdb96c148ba262ed3b22c3ea5a6195ed718657b4431e5a2a49b384fab32354a4cd492358d0faaf4fc2bdc2accf426552599a32d5ac540b57d2356aa28ca8a8fa10b5acfd5b33c53ace0a15f4541457c54a93469a12e2ccaa5453f1ea04455426894520d5248a3433cb32e56a751a66a4148d1d459cd459d353b0d)))
(br 161
(k 7 13 0x2ce26a59b6aa9473fd559e96abd23ea38bdb28db5b68270b142bca93449d89a961a31347e5a5967add07fa3f596e9c345026acca13744e8aa9fb1485a4355166679bb45acc342ed4e4d9ae53c9f6289eabc9f43d6649ce13fcd79f9134ceb630c59af5bb05)
(br 171
(br 31 (k 7 14 0x18a5ac4c899b70f0bd4dada2f4bf5496a5654d6291a2a5c31518a5ad145aa5b3d186a5a7a5f927234c589b7418b2149d174ad4527689a1e7fa2e95c56b217a62c852b45e9b0d09b898e699906858c72fdb6234831cd335d8a93fcdb31d8705) (br 1 (br 11 (k 7 13 0x10d485154f422ec58694a33ca53768a256b52967a5b4c58ad643748d8a98a35e5a9e8dda2d948a8a1629bb4d089a16c52d65aa6aaa2a62aa2d045397e3ecc529cbf3489b544a942f0e30cbfada8a6bc1482a2ae1) (k 7 15 0x8326cb324293a5691a7449d1743a0a8988b5f9b6414db2fc3e24c831424d9068b1ccaa29d3b630fa235273850ba290513cdb138bf3f843accbf349236babc9ea1a82d448ba473f07fb28db2fd9556d4fa09c2a686d986c52fca735e0b2d)) (br 11 (k 7 15 0x435214f4a555457c545e96a629baa2a7b6518a4ed0f49d2b45cff86927a289b5b4a2ac69fb162a85d648a92d628bf6ed3430ad2a9565654b596a9aaa9594dcc557ca98aa8b411363ecc529cbf1e8fb314a72fcd2284b52ecc32feb649d0ba289f6bc1482a2ae1) (br 150 (k 5 8 0x454ada9f411af6521f4d0b38997ee14f436cc3629ae5397f05) (br 159 (k 3 5 0xb34ad3145d23) (br 168 (k 4 8 0xc5aca9a3aaab0d4f505) (k 7 15 0x3752316a5997e3445a93e4197670afca12569b2cc99b5d17ab10dada8a6b93a550b5234e18a94d868a535c978289b2cc9330dba49ce142f7a91abc5d95e678bb2848324d7e539b650505b08d742d1336cb3bb92748d361febf415bb63)))))))
(br 181 (br 11 (k 7 13 0x5d97e27a426da0aa90b335d7a3e8ea2ec8b5296a9b16a82a2e345fe37a8e91a3482c2c1772d58c869f8811d48d459375354529b0d1f4aa4eb14415456286d2a62ae116630d27235ba6297e4cd271770f21eafad84eb1c8b43cbb2bd5621e9fa2d2720abb24e732464e956af6b88acccbb31c6eabc57c9e8a22d632753f5455f49d0b386062b) (br 1 (k 8 15 0x2f54507a328da3e91a5ec542fe5a4ea8ac510343a7a8997edd09d45eb23169b0d10f61a1689a665990f1cc7f1e8b35d9066bc1420e269e8c5908bb1666f52cdd31e0a1dc8b20d7e315b6351153150bac9595e89191557cdb7fa8ebdbe945456823753f2ce0a455c36112342e96628b382a422066b899214151320839aec91acd1330d0e49cbb31d035f90542d0d3149d6ddfc5da9687a0642c59c5c6ec7d2b207bd458431368bb186dc3d631672731d4b9696f434ff9f91f48c9fa471717a2d4e85fb0c9348cb35783162b5922a5bcc7b2af49e9b65fd346ea8a8ad045d8de63a9622dbb0517ee11a85796640d766b0af89a422ee0a412762bdf6870b3579165d98e35e06bf21a4fd8a4ea3edbbf93d455451fe91a17590dd4557b7d25aaaa8a8ad045287d599176ea2b0520a8ab86c22b) (br 21 (br 176 (k 6 12 0x25b3d455451baa9a7a8a9fe4f64685d64375155edf42d65aaaa8a8ad04528c55992b6ea2b050a582a2ae1) (br 191 (k 6 11 0xaca8270c4c2ccb535cc32ec830518a598af6b8bb3fab6a2a066b16629cfe2ceb64fdaea2a1c52d0b49a4661a06bf22a2ce2e95a3edb) (k 7 15 0x43d0318a859367090b36cbb40c7fa3e87ccf564cd03dea2d272265da6667c7f81a4e4cd2721d8c8596649a4681cfc70a9a2ec6dc3d27374c25366242eca22d2331e972d23e918c749ce18b8b54f4bd16a7482a2a26c8d6eabc37515ac91518f655e850b6d3d18b212fe9a37545456822fc6f52cc726693b760a2fdc235))) (k 8 15 0x42cb33845ea8270c4c384d73d1ba35d8a70afc9eb12b2c842fd06374c7618c559c148598adb059cf54d5ea8a4f46d2a4e11f48d2f62a18e5997691cb49d5158a206874f4bf18b136e84ea2e85d6498a2f4d8697753462c555b1367db7457acd3f82eec8a8dd4f5153fd2342eb24547fd657a127919b64555f36dfea3af6fa16b2d555454568230d1342cb38291570d8491a1622caf0d191a1a4118e2589a7a2f50d908b3166538960a2ec9b44c5d95e63accc3438bb48cc31af035f90542d0d1d4c5275b77f)))) (k 7 12 0x22b2343493a065052342ce1a59ac3fcd73d27a5e8c52f61b2116649e4689a1661a1c85a4644cc348d5e938bd6392381891b1576bf17655a1642d662ccab898a524eff61c1482a1a3a93a2f49d4358adb))))))))))))
(br 130
(br 147 (k 6 11 0x2e62e868b3375515e857d44a3aa39368c4d3b2664f8fe67a7ebb1212ad7299932579ba25cdd26d7a1433f27d76fb21ab59f626cd7bd868a1b593fcc63b8af53ccf8b89933ea6c3) (br 144 (k 6 10 0x6796352e3ec323eb34fc59a7e53cc34ee3e9bb6c30d4f8fccc2ee3a9d8970ea50cfc9dacd724fccf5755f0b13e578b92f4af9f93f4b53b4ccc32ee9a30dbafb) (k 7 15 0x18f1dd4b54c678c63b8cf2971ea9c4c57accbb29edb4ec44d3b688972bcbb61d4759c2c9b94aa6bec5ea9aff2b65991f464fb42d13216b3226d12268fb5e2793e57c5d7229f134748ed44ff5e8548ee295b71f46454c4c25e3e57c5d8623a61849285195cc7c4763e7ddbd77330af8b8b52f4b953e3e7d9fe1250d3fcfb1d65b3f)))
(br 110
(br 153
(k 6 12 0x47d192069fa4e4fe3f1d1758eac35915eb094b5ec7ba785edd5215663e53d3f819137dcd4474d153e3e7dd3411eab899f74713ea7a270b11342c9f47e6aa4a7eff)
(br 129 (k 6 13 0x558cf9da1629e6b214fc3e98ea09a223cc73c879c3945338a7a8a122ae7f1d27e9ba429ac64515596463a86a3290a2727) (br 147 (br 137 (k 4 8 0x147565655ecd12b35d19ea7a8f530d12f6bb41) (k 7 15 0x27a4ee425bc7f3ff2ebfa9e3454f2385996a9b52d3b2995960e6e6bd7f24337358578aa4294a4765d4f419af230ae3399ea78fe2f4c92b264cecff50438c751e174712663e475aec31494b6469ea8e9da824ee42fb)) (br 132 (k 6 13 0x2ee7e5789b56d3bab84dc349da589b63c8c31d538f95ec311f5995626d8f0b14b55d86639569da16ff4f42ed3f919595353b90bec1fefe51d4152d5ea7a3f13) (br 159 (k 4 7 0x26f1d35c98c2d1f3fc42e42fb) (br 162 (br 125 (k 2 2 0x27721) (k 5 15 0x1672866abeae2b29924cab2a9c4c8fcecbb42cff)) (k 7 15 0x4dcff2267fc2cfb2269b9fe7dabc59e268fa767da1659d8ca0986b0a9eae8994c54f30cff48c85beece25461a9555576a2c71f68faed3d1139d8469930d4dcc35795615e9b1ecab6387db194f27d764c57d4d491d654d15e3193f3b7d91358cc7858c78fc84574d12f2b894b358989ba46d153e3a8fa1a32555565353ed4d262a7c2d3747e434b)))))))
(br 134
(br 129 (k 5 9 0x4d45367a9fa624266b1d4dc9892e4793e27d6667c84679218eaa633e7727) (br 147 (k 6 12 0x284b334491a8e9d826e46b52d30945d6668972bd276508b525566c910a5d97259b84596462e5871d) (br 144 (k 6 10 0x262b55542e97a46d64236b3892469d97a98df429ca191a3e7d8af85b24254bd234855564651e3e85d3418ebd91a6e3a90a2bccf2ccab2ecc35aa8a346171d) (br 159 (k 4 6 0xb2959aa96a9ac8c48eca7096152e6b2d) (k 7 15 0x15e4fa9eb9a631751c89cec8bcdcfb04dd2d5e4fa9e5d89f638aba96afbdc8c59a46a7c7452cc791bfc2471d5369663ac6a2a771f1233fc68c2d53ba8ba556c2c48bd274b5172752cc3ab3e6a169bab12b0af6ca26aa73451a554952d5322555d42491a6e7fa3ea7648b326abd235c32d)))))
(br 94
(br 142 (k 6 8 0xff4dc248434249d429652429dd5485a6ae429d1e215724666eb329a2d5352953a2955612572265755366ed1) (br 158 (k 6 9 0x4fc9f93fa991333d1e4e9fea7312b0aea36d2342892a6ae481a4e89a46d117244c4a9069d2e55e9f9536792745d3336d1eb3) (br 166 (k 6 13 0x11f62e427fd8cc72176f52c24319326133f22f3340c8caca48d334dc4fd674de129dc2d192131f3fd2a2eb231ff1f46442647651a29da94fa3fce14eeab2d) (br 170 (k 6 13 0x1592b2388ea2490abec853f40d3b1fe85a469d9611c4995453b8991fc1935a591fc88bcae3612655190989bacb541) (br 174 (k 6 12 0x9fa55a52656114f3fd09244a78d5314add453eeab09d4688e1b0932b523e2277f13d6f22690a2eaf47d6618f0952d2d9191947e7e40d9e424672bd3f0d66335) (br 178 (k 5 11 0x23289a97094fca5976638a7adeb0cd45cb1d53898a9c4e16939271c6332d) (br 154 (k 7 15 0x2bd3153ccf909ff6331c85a3f6f24648d3745cfb909218cd5c48d5990d2c5c9c2989fe8ba328fcfc23242ae54a4ba7e5391347d673316689a3267a7f030a72e52e5299e47d662cc48b4451294355b6ea5bc1ab43b52eb7d5b4b6aa4184b329cd14a8a556ccf32893a52eec2195539a24a92270c8d3f2cce32d) (k 6 10 0x1472e4b6936b30ff4c92e33d3f5a7120d4d133cb3baa5448d3b4ccfb2ed4e5856668ad44c90b504996274a2c2a7ae49b346eaa5))))))))
(br 90 (k 8 15 0x48d314cd3f40ce12b68f8b31c6429fa1281a746b93668a342a4b33890a4c89d9565db5d1f1aca717281a8a4eacee614a91a04a2c5c47903485ae538c93890a4caa49fa79034d88128a391449a852ae4abce9744ba462e9244fcb356ccf85a264ce077568c747fa0667ab69f97d8ba464cc9fa625153f679570330c90a8a81c4d233fe3b3d053e5c6526d612549fa490b9f8891664aa6ca0d3ca79742cc954ee26b3d866a42c3ed23b08e335476422268fcd4ce90b44eeb1d234baa95a32d) (k 7 13 0x2426da9ac32e468a9ab3123619d4649a248d8638cd42e8e259a9b4506655b0667a2ea88d73a8bb40c9f13b9aa42b922ea0acc0cd51bab44ba26cd722f21524a8a76a2b469a18e57b448f95ea28e62bd024eacd32a5089164b35c9566488fa2659ae4c7324cf19e8f26c5999e64b5d4a851862154a8d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, false), (151, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 1 := hmem (152, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
    ClosedState 116 238 (0x100081400000000000000000000000000, 0xa00005c760201000000000000000000000000) ∧
    ClosedState 116 238 (0x10100081000000000000000000000000000, 0x85c760601000000000000000000000000) ∧
    ClosedState 116 238 (0x80000100081000000000000000000000000000, 0x401085c768601080000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 153
(br 92
(br 94
(br 81
(k 4 8 0x7d97e539ec5ba5c2983d1d47d214558ca7ab3)
(br 87 (k 5 7 0x14e4ad35314fc4793e3a83d575754aacc4692aab) (br 75 (br 83 (k 3 7 0x59d453f1ec83424fb) (br 91 (k 2 2 0x10b25f03) (br 79 (k 2 2 0x112b3) (br 86 (k 0 0 0x0) (br 61 (k 0 0 0x0) (k 5 15 0x20e95956675d5514fd8a708c685a12b3232fb2a29fa1283)))))) (k 5 7 0x8d2fcb708959a267d9b6a71562268191eab5b93e91))))
(br 129 (br 132 (k 5 9 0x56b0a9aa4292aab7d26a92a5e4d62f6d16656d7f1d) (br 159 (k 5 9 0x234ad674b89c29aab2a7cf459d594bd3d59a9e958891b57f1d) (k 7 15 0xad4951d4f49ea3a2336d232b4df5595049ad7521494465665297f1d2322d66a46cf732790b3333074e521277699e88bb0335b69599287d2b68a552fa5682d51d5957459ab73552e3a15b9aa971d5b68a3854b4d67a6155baa95d4e5615553d52c21ce1adcd46225c51cbf53e3aa28e118e7a792193548470cf4ab7515a53d2f2fca64ee2e23d374acbf2cd076f9f751))) (br 109 (k 7 14 0x13f14a67154235565b93e7916e3d93e9109528566559265f93e988ab225227310a4650b598ab2b56e2dc8d4653e13f6291a9f44cb748c3c4ed4e5985392a5598c7312ab38f85392a4998cc57f8b387a16bb13e2fca7a68a1a43391cd4f2730b2dc9f98a7e27a9cc652b45d0f4d50b59abc2628f319fe4d5f62cd3729c2cca78e95b1f12a56bee3223cb38596ea3) (br 89 (k 8 15 0x13f1128ca5735554aaa8a233458b816b4556732810b35512ba2aaaacdc46db69f41e58a7096e0f2b754495cd4428f2c5226e12e9352dc5a2bd3f11d5f22657b85512dc7a38444cd55536d744ad17b89395ed5f2dce1aea424489ac7d17257212693508f215745a42cb73847a243074ac8936d345f62e89a4a90897a770f49513484a35b82562f4544d3f48632145b8c5d2b575137091730a576b657c4e6b3d2564853d4be6a28d6b4bd054f535516324652b4f5c24ad8a5bd5f23295cfcaf858b7384aaa6b1920aa5cae3e5d53d4852b2be271d) (k 8 15 0x8394abb0bf85a3eaea7aa344c2ae9a0c6ad21e8fd366a9e93db3855aeca329b35ae8fb24c8f42ca32fd21a995d5353d42c47e9b219f83869a37d1aab156bf15649abc85a3270ab4899c33d95a5429c9723aa515eb191298a12955d89585a260bf40aecab42d471712e3ca7e57853a771706b4f6569fc3c4ad1919cc63991953c7c9f87b8f9217fafc18c734692162a33075d906498ff14d4627e62a0b252345197eb3a7f1f16d9fc648fa32a6cadf69f)))))
(br 83
(br 125
(k 6 14 0x12e6f91e979471f09516a6294a4a912b37092b47dfe98c442ccdb92c249a9229894a62c54629762fcbb4be1227ec524a9eaf42ee7ebf70c64112b531566465574bd1528d315e8bd2cdb713)
(br 109
(k 6 14 0x18a8ed3d3750c8e95f2b4146297f11425150878ea622ecbf84a764e55f172dc5b8ff16652d448e94b3f29a5ea3b095d84ea1c91295316fc7c4e85f9931518a64a953145859ce57b53d5f13)
(br 137
(br 85 (k 5 9 0x1125e9314557e2f91e45e5e8b4245e90595a130f) (br 73 (k 4 10 0x8b2be0a22d022cdc24c92b2b4d521) (k 7 15 0x4c42bc8b5ec544ad4b2d2d5cec7b16d3a2752f5a92b8788c9ad3b23e7b518399ad3b4ad0fc38df43c6f8b687caec6848c518b3b2c34b4ac9c96a7b5793b2bc5f28e9dcbd0f2de4d517978be8792d830be579ed16b3)))
(br 89
(br 135 (k 3 3 0x47d3126b09) (br 143 (k 5 9 0x1054bd6313b82a5e2f52ae12944ac245da1c43a62a3) (br 149 (k 4 6 0x111415211052555e4793f17) (br 131 (k 5 8 0x2769896aaf09d398b5534bd5792e16e5ecbcaf45b84a196f09) (br 155 (k 3 6 0x296af4fcbb22cab) (br 161 (k 4 6 0x2ba9cabc57a7e4faec97d2cab) (k 6 15 0x5848928a8ec653104f8bf9fb394a57a8a98a773d28a84ac65da77bb116a2a765d957af276af97655e8cb78e14e4b557e5c27d737098b8b)))))))
(br 81 (k 3 4 0xbd4845ebfc95) (br 73 (k 0 0 0x0) (br 93 (k 7 15 0x43d071c22354a8ea122947b25c894c5074ad37458db1723a36c84235195283126a8b7f94f5789ad36129508295656262709553b8ba42384439544387e7e3fd074591d84a7c848974c5434de2e959094763e838b594c3f0be44add2f18ab6c1dfebd) (k 2 3 0x11d45c91))))))))
(br 89
(br 132
(k 8 15 0x70a94b52641f512838da6bd8355c8fd55414a90b4c8a52dd934d0409f46d4c84497e839b56b6d11283892a2497c6490c1d6e6385ba6a732bd7e9d2865ba168ca261af518c255c5d2f2df1343e6a47e9a1b49513f7da8697a0687cd64a09f225412d47f358aab45aaa2546d298ab245c519257daa719102569137d17e26912b59a9410f420489a0a4b192d42d68292b844295b358a9691448fa2a8bd069abd2b6c293fb9a325f8a5d6ccad9c9fd0d378b93f2bcbf858612325ba8e3f1d)
(br 112
(br 143 (k 6 9 0x36d351d0de4f96e5ea74529325593e43ad45692f52d7a4156a4c56e971534c9434b91d2f53b4faeca6a3a4ea26c7) (br 137 (k 7 10 0x51d3759d5741c4d517458c52d4e64f46d3149563afc45a2e9b97c5f95a4f51db493b83ab64f5991b51d2f62b2f16e19cb72f85096a49cd52b45d7f5f23a0ceb5256b731cb3a2eaba5683ead3a15ab515cbf0f6b731c67ba92b56cfb31ec6df) (br 125 (k 5 9 0x18a5d92f4953d5ec652b4c45692b2b56a6297eb1c4492a570b) (br 133 (k 6 10 0x4c54d4752529295abc57e3c5f15a57a56a9d7ca6a3a416573f13b45976578ce22cafb58af83946bf) (br 129 (k 7 14 0x955652f16741e5e3789f17c6f20e1fcbf3e8704fa5f07cf9cc278d64dd464aa96ac90750e5e2553745cabe0d675642c87ea1cbcbe2b2a5a5f9b25f6b60c4620ea1cbc15a86ad9573f27d0e20f2f37c9f39e2c8ba3a8cddc45517b3a0f3b) (br 149 (k 5 10 0x8aa970520b115046f8bbd7cdf1067a2e89f5f93d5152a5ad8f4460b17) (br 139 (k 7 15 0x970635790e11c96a982b1324a8e4bd456d66b17e5272eaf8a30ad5fb3997838c7a196321c5fabeb659d3f50c57d6f167b15e3797e4c53d527165ae0eb388aabeaf58c97ada2c50d072fcb6b8e45d9d376a58127b1d5784b16c8b1be7b60d53c5b3e10e635acbd18a7b54c2b15e3992e5bbbd2c5a9064495e6295a5286d16a81295324b96711cbf45aec83a72b09155296164d4b4e66a0be5fa5eb7e5ed73b) (k 5 11 0xe62c2a8c965e4f9bf5304395f1545a773f5249ea92a9c645767f11))))))))
(br 87
(br 133 (k 6 10 0x11915d95a428e95f89dec50e3251d4355d5f43e565349d839cc9d92ba293b8cce4569494ad35a289acad074eee24af0eb5) (br 131 (k 5 8 0x143624a196b6d5ed1322f3b1054853e8992b44513486f639b145ea2e89a4319) (br 135 (k 4 6 0x13526ab498aa1c4c4f525a198b31) (br 137 (k 6 15 0x1ec8b5f95aa36ad3d44497dec30a2339256471179ea227112a4e9152b59228d3d5e98f190bda735b5a4a19e95a8cd0c4ea3a5e97b4e6565f95ac5) (k 6 9 0x11136c4e8df2d63b3523a4fa73191355156a2d74e16a5dd153e712c255e32adaa33b0ada1cc4255054fa22c5)))))
(br 82
(k 8 14 0x9e95b175c55f3244f46d5a845ab46d64cec1a55a4ed145a9174bd2b44e7a4ed471d29a4e95a2b5079d94d5b66241d55899692b63ac50955693a9e881cf4a336d2f4ad1f8e8a310e49956c723ac5899634fc43a2c550aa23aec4ea3ac59dc64559454753b44ebe27575b78a6a628edbcde1bc5f4c53b9fa1f0b1469e9674bd2143d1f42c97c1e7641ec623e85a433bac89e95aaf9444d53a37e7a56cec9e93aab8994d2b6622268fa5f3b5350b23e85a2690aae3ab7)
(br 67
(k 7 14 0x1350e3434dc5097a56c64c511930a2258d35465471f15b3895baface27a71a18ad214a12f633032be9bae65fc2c284aa17a558c8338f335319192384be7a7da2335af9031ccc728dab61d63a18ad628bf57e171313956963aea7a2fd3d135d393ead2649aad63b450a38fa068590328c87b568b89cec628bf85a3e2b50b50e2731)
(br 137
(br 52 (k 5 11 0x17a31175392241be45adc37af53a5587da758a648bd4a93273) (br 47 (k 5 13 0x1194acad0f25d117392d44e86f42d6e6398a5e96a275164788b2d55623b195093273) (br 42 (k 6 12 0x47c4297a5d18a5e8c464a16894e4b502dcb23ea04511c45ba253a64882a745fa431d0df3d508c542d3273) (br 37 (k 6 14 0x1ed3a33916569925eadc630ba5a9c449a72c550c31d1f0b047978b78385e324bd2dca34789d27a95a0ea12ae1e2d48923ca36fa3e73) (br 32 (k 5 7 0x4c8b73e99c264fa790624496a314bd15c9d9563aafc3eadce69d) (br 27 (k 5 7 0x22c8f917392246297e2acb7af8b7314996f8c72de1e2263e73) (br 22 (k 6 12 0x9d1e4a322c670f25d0c92f56ea1a16892d44291620eb71d53a5e8754781f8ae8b1e4c719cb5558bd4a90b5193273) (k 7 15 0x2569d4f43086f2d53a275162dd1e2d55642d464cc745e83794644a729d2f4c95b86dade862b511184fb6288b6ad8757e167d18a85a873108e91e559327328cce1888e8ba5e9cc311b6ea5a8a11f5162849917e83a7a3da57451323da2ea5c74314f6a592a7d4e864b188ca0e95a753da28baa2297a745fabe97a84998e8bd116b715a83b150b3ea6223))))))))
(k 5 12 0x17a4ea2251add5f1c4c54649fac68c98b1708b5b98a8ca770315fba8deb785f4ee7f0b)))))))
(br 95
(br 87
(k 6 13 0x13317484952a29aa728caf6a7b6c930e688aaca318e29b69234da2f836e9e70d34f64ad379fc2c6da2e36e2a18b392d663130b7a965aa2e161cd7707)
(br 112
(k 6 11 0x18e5e91551845cacdf28cc749c4d3f095a84b52f5165583daad8e51c2c2328b24c819583da8cb55e90947d1928d3efb0ad2ad16204852248d2448e8bec54f98ebb)
(br 127
(br 81 (k 3 4 0x63cc48916f15) (k 6 15 0x629124a916569325e88b5093adb2dc830db5696a13b9a98b1547d3e5ea5627c7b63bec2dd4d16b6941d170b11f6d8996392a5442ab15354f96abb))
(br 132 (br 57 (k 4 6 0x23e7dd3427d7a64c545bcc507) (k 7 15 0x98c2d2f3ed1f1565696e4f9465dcec21515448ba47d15a7d8c8ac4c28a0e1a471234b7448a32dd314569e4f8dc7d97656d31455464105d5e992499324e93e550ab81a2a4296e36d1d4f98e5d97cb521622a97a2735464c742cbb7d84ea2cbb468c287)) (br 137 (br 57 (k 4 9 0xa1554fb103484c75096a51c545b96a51cc507) (br 52 (k 3 4 0x122894c507) (br 47 (k 4 6 0x20e5853548a2cdf156c7) (k 6 15 0x47491142559125a8ad2aca128c795d451d8d231516a6d09122516519ec4e4894596e639465acc5071565b96a4e9464110e21d26418f64c54655)))) (k 6 10 0x44551222aaa4b0b216c52dc8590b45ed251a2242cc5207112073d438b4912889194d50f032230b2f836ab4bd2dc36a749928cd2244e71d))))))
(br 98 (br 87 (k 6 9 0x12131c6392b5cd3744c958e70745c2c45e564784aa945ec553189aac2546b95a9e9b8be4ad3f263211314fc5e0ebb) (br 85 (k 6 10 0x1061b73f50ca2c7d2f7d91ea523e2f5034adf6e10ad1168d5551d2754a21e9791e8b21445d8c798aa6313) (k 7 15 0x11e4ca4d4b1340c8314a89bec7d9169f07b5290a4c92a459264e8a55084893a45a953e3ec5f23d2edb0db44c8340cfb27d8ebd1165e93e14a83c4d214be0650d374aca51ac5093b136dadc14a569845293e4b444838f8839ba561ff2b4dcd620690a944fa425e95aff8384aa5ea522a85bfdf6bb))) (br 74 (k 6 11 0x425135595e119a2a62a526b0926a85bfcaf5d8bea26389e4655a54127a8995f19638a54249f21d92ad) (br 125 (k 6 14 0x109385135593e1117fa1221cbd2ae27351c5512270b22719638849fec722a85a32bd25f035d842d4ac737c931134266aaea8d924ad6aad) (br 71 (k 7 13 0x102a52758edb20ca303c94c6f6d926b72d4ab1b631a064f8a32ac5ba1691224995e8818c6db0b745531295b71322c294af4c5b63591689a8c4b94a2f497518f645c2d8e29edb45c295b689a8c23a16c72dc9f6496aad) (br 86 (k 7 15 0x2862953b9ec0d0f3fd0b2068585bb6cbd27c8322c932ac6dc2d0335cac1ac4698f2f2224688e875d843a2ebb419464f95310ebb14ab72ac9f28db71f1b64588cc548596ea54c58e31cdb6496a2bca35ec4c2f5766f96e49a268193f07) (k 6 11 0xc755cac8aa62156c740cdb5bc4c13aab8992e51c7c81a1707256216989468a93ac789a0eaf08341d5ec9146b5))))))))))
(br 135
(br 129
(k 7 12 0x575552573548525242aca5ead93d4d49aae6564551983cec09595a5e83ae6b29117664a0e5a8df36c8f41d734f27a9a99e5060e142b733cc72ccc58a867cd52f506564f46fa9f354ae324d44656667cee431305cd6483d2d13959358ca2e06b95a26ab2ee5ee1)
(br 133
(k 7 12 0x4c6436305aaf5565b98e204bd23c2bd72952b2ad2849341d0c4d52a6d8c52be421b6df45cb55c8e19292182cac5e99e5b9022acad4258e2e5096dc7c2d64a4c519579252d572277212b517464908bad0e33350afa58afa1889614ad98c9612b3)
(br 109
(br 89 (k 6 11 0xb712a5b9424f9762327d2648cc5d4b3b2bc5796f310af2747da09be4cc4c5052f4c52558d135b97354d634ed139a84ee434d495355b492af63309) (br 98 (k 5 10 0x12b1cd7358d071634fe5643a0e8fcc441aa6b1926b90418e64f926bb23e56ff14a2956e4995713) (br 80 (k 5 15 0x58d3f1ed722962698adc9322c972acad226af23e89b1cc9) (k 7 14 0x47d359d90e246c649cc447bfcaf1355b8af5e993132564895a4788524441ab56e2dc7f5587f2ec9123e98aace64acb7244adb992b41cadb183fa7cad2ad26262ab89849a3d1357ae446a3227cab2bd7295))))
(br 93
(k 7 15 0x3860a9ecac37d3d7fa2e82d9d0713e8f906838830e6a72549db14ad95dcc4ad4e838ee4ad1f41d0663095414c595a0f5b0ee2f95a83a4c295359d9722e55baca12b323e04aa0b4d64d6953bfc5395ae12a2c3aeab99593b59d4c097295febbd4e56ada9e8f8ee839262e50959d2c2be627094d4fd21a793548452d44914c4e12568ca5e5353190a6aaf24297c267743)
(br 89
(br 137 (br 140 (k 4 5 0x12b2af412aa6066b7937c2ac8b4ee6b09) (k 7 15 0x1314e51f4844ace64bd3b5790e29741276df26297c24aa2126323cd498aa6b3a428f8b522d0937e6a7113a2849322cc929cbd2429d3e94137caa274c92b4d237c9ad054a37ca75c93584adc9a9355065682aaa4860ec5)) (k 5 9 0x4ec908f2a0a4ab7315190c53592a565359dabc9d9771cc53cec53d8c90cc56e26b3b62a32b9))
(br 157 (k 5 7 0x12f5e92f56d5d86a428b05eae6b24f5139a88b1ad6e44c9ea554b2b) (br 69 (k 6 13 0xa9926e1244af1355a5314bd076289ab155e6f96a315354856e63935484af12f51e62adaf49531c90a82989212f94ac52855713) (br 137 (k 5 8 0x4c94e5796f0d192951425bb1c29c98c261a9082b66309275155e98eab) (br 87 (k 3 6 0xb70a55b64a8bb14a1) (br 152 (k 3 6 0x13d486c64999d3f) (k 5 15 0x5aa2e8d314b724a9f98a5393e6795a4e96a5b98e5eb8470a44a5)))))))))))
(br 129
(br 92
(br 159
(k 8 15 0x1f66faea9e93d8b8db52e133505197b358ca6e9eab33942c28b3d8cc450d27a8ba0e9da1286cbc156324d98a45d0d2aac52dd194d67616aaaa326dcd4a8ac25aa6b2f848b0cf56d5768b251734645bcf56642e9e17651ad4df1b74f0a3b990eb32125ad6d36136db52c6d97a5bcf46da973b1b6accbe0e0df4d9264f96a51d5451d9c929be5ac348b96a51a857f1d0b726cc58eacaa290d284fb5f862c75252fe964352a4365e26d5d4967b2b)
(br 132
(k 7 13 0x17e41c83ad74f50e771d0b39dc35132a2a297555e6b194dc59d619d8b3296862ce6e83c844a95a50e3a47642a0a6a86cbc1b6471546314a9b42cb79d890cee6a1765b9676752d21a1a6e17a4ada50733e5f25)
(br 168
(k 7 12 0x4f4bd5744f656a1a5f1d5149ba0e4bd665f93733cbf41cb31bc5c9baa685a6a979074be3aa28bb12eb328cdb2fe2e5351cbab1a4292bad95b137774b8ad4754a24a9b2fc978392b25683678acac73d5b44d2324f86b4b9471d2869092b8ec3566df24a19eb4cae1afb)
(br 177
(br 42 (k 5 8 0x3ee6aad2228cdb5212f44ae268ca433d25688a430d) (br 51 (k 5 10 0x7f4bd074649b98356ccf95a5edf4845d9b67d26e89bec979b717) (br 24 (k 5 11 0x59a6e88a568997eb537cfb23b170bf2cd6a4d5196f855977358b935465f679) (br 15 (k 6 10 0x475394dd174ac67a9e3ec85131565db6c67a0ebf2322acb35a9354ec679572b4dd2f6f8b32ecfa2cd378b9f679) (k 7 15 0xb537cb71b689cd50b4e46dced3717f172265fcac2cd6a3ec844f54f27a70d054542e565652b14b53d478ea27413ee6a34e5a5131d42e769b859ad4df5065e4d53d5147d3ee3217f354bd378b8b51f64279)))))
(br 186 (k 7 13 0x4744ae82a79f46d4634650a4bd2edf232fb21a2dd0b4f52f5145156a6fcd63a1f4fb8c90d5153d1f6427909aa7ab0ad2a59e5be476ba4d5374ad215a9197d8c41bf353c86f9f69b50cc542e568c885b7cb59090ca2a0e4bd114f61a85a321f64255) (br 60 (br 213 (br 195 (k 4 6 0x12f4f49a92b9e95992d7492da483a5721) (k 6 15 0x56cd53d434a2a6ab6ab29ec7459a0f2520e6fcbc56adb9325f8116685dec8c8ad92a1b6924a97dbc8ea828ba7a4766a45d3592d7521)) (br 222 (k 6 14 0x4f492d75a524b8126a9ea572123292a3a4766a869419e90d4f70e4d53d5e54542ef6c092fb791d436d2227354349aa2f1d496ba4364399) (br 204 (k 7 15 0x10d21a92a3ab50f44ad595b5258ea6a46a1ba52f2466da3e9859e92f86a144f63a8c8b32950792a5f6f23a8c8b592a1b6912f4d63ab69352555a4691753e7b450b8ad73b515438ea828ba7a27b1744c59c766a445174d64b5d27ac2b4321) (k 6 11 0x4951345d194f42dcc533e3a2ccdb5666a276a0cae7a4ed1750e4b5d6c49aa3a86a7b2115d928c58ea3369)))) (k 5 10 0x494fb22717257a525e92a2f3924a8be0492aaa869178eda56f25692a2f5d19e8394721)))))))
(br 137
(br 89 (k 8 15 0x28e51e13370cfa3a1aa2a728c93d4662251cb4b854b516832b17e6796f16b5f33e8f21272629c2aea6f172baa2a9237e965acdf9ea2e28b2b55d1752e8233e8650e422beb78b76f97e67e646fb565fa76771d30e3398eb79092959e276df1be2949e21b421570eb193ab52969db26ada2cfbaf95b2eeadd2c6fd0e2e51d6f9bcd4b792b2acd649a8e24d47cb91523ab52c684b3c8aaf5c205706f069d95649a6ebe37cfb4248ab84e21f46f37d090bc5ad165ad564db374724d6e4755541d156296f24c95b3e6a2df4558e872f) (br 98 (k 6 11 0x9322c264fe47aeeab2dc2b4bd5f8df5756e6383994a8b0cefb55c545756e5f95636da45b97f5b0df5b88b275567b0ad5f96f07) (br 95 (k 7 15 0x4ed394dd174ad1916e5087d9429b3c8a33384d9fc934589b3ecaa126a1434fb2f92f8489b14243a4ca32ace62648b6ad0948c549a91d9ea7226e575b0b5136b747919486aa26c8d5ed192dd43071265a95639946cf) (k 7 13 0x5b94612641adca316aab448ab2d4a337cc90fa4d88b47adc4c9464892f84b1e2a2aca326c47adcc95282f51ec5acea1adcdf8389328cab31cbd67ab48a94a11597abf410f69db7d6e0f2c7275562ad9e4589b28c3846361d6349946cf22d6a28cb729592a1))))
(br 132
(br 125 (k 5 8 0x1494dca19661b73f50d379ac946496a4ec9dcfd7e67893545354ed672f17e36d359da82a1a8f19) (br 95 (br 57 (k 5 12 0x1365bc75454652119733e76a8a9e5cd67a5a8b2525f3550492a9690a830725ea0a6b17) (br 72 (k 5 11 0x5ba173b50485cfd3526b3716792cbc44c34449895055a4cc542b7354dcd647acf17) (k 7 15 0x13712f448b71c5668399f3b26e97a4286d8c5688d4499f4f121468ee264c267966872169a93b4d6328ba42485179ba5e23d55434b342d0e4b15a649262cd3a4c8932649d439545596e4e90d5986b1649aa4a9ba4355216b311b0d4397c9785eced3f27f354dc9fcbd1520e9fc66fe4ed0b465414bf2a2f4c9256d246515132895193526eb0a8a47cbd1a41e429b))) (k 8 15 0x12f0bb9788f51a97370bb33e5ea5c1c9b93f41d37b3a0ca590b92a6e4fd474dd759a8e12dd3550c5bc950d97870a86a0acaa6cbc4de9697cd62e5151d25eaca93355b5252de2a2cea1a8d3714685a869bc95355d6325849b9dd0746642b326a92a2e9791e838baa423e93a5ec650b38566950a550c8a94652cdd0797897c952aa589aa172516e9aada60d9512c7728cbb24e4a50d4986cbc5cc4150e5e438b9cbd471d46485a769bb0a83c85669b)))
(br 112
(br 140 (k 6 12 0x3ecad9ca6e9a91d2b6eaa314159656aaa6a4d4adbaa5418edf505174e97a2f55a4a9367d8ad2dd433d) (br 142 (br 98 (k 4 5 0x31cab166509e46fa2ea7a0f2f) (br 80 (k 5 14 0x4f4674bc4f53b2772f59a56479364fad433d66a7a8c25eb3166a35aab4ab31cb7) (br 77 (k 4 7 0x17a0fa791c56a56932b3) (k 6 15 0x1bf3f10ecfc5e7a2b73d59d4b9d8cbad4ab2249d2b49913343978791ad2f95acd4f0b521d2f5999e5bc1c4e932518f243a0c0ad5a9328bcbca321d668f)))) (br 139 (k 6 11 0xc71694fd079ecbc59a549e95a9b98ea13155d16662c54292a8a833d4bd66282b34a851ad4c75098b35) (k 7 15 0x2b2a5a7b4d1ad2f34b351519ea729a9554356928695cfc56b3e5f115046296e95c1c0bba6d661aa2c2c4ad2f28d6e679566393b0bfdc44c9bfad4d4bd9e8b522499b0a1b2f4dc559125e94a0fa36ad48927aa5265673c8d62d4bd2665ea5cad6605dd3cdf41cb32f69b2f4dd39142becd58b15))))
(br 142
(br 95 (br 67 (k 6 10 0x264912f4458e66d926559fc56d5f9294f5465e9da6c56e7e8ba76a7cd44967e9a8cfa78ad2757d4d4c933e77192770b) (br 57 (k 5 11 0x9285adfd3d28e769b52c26d358ad3c2229bc18ae26d272b45ccf) (br 52 (k 5 11 0x2b455a229d264a34d43164abc88923a1a298de27491315076f86da79329b) (br 47 (k 6 12 0x4ad3510b3b1565bcbc459b655c5c15c7f2ee7eadabe1432b8393fa7a164d52537c9953e5e2d497a424b1be5ada46dcf6769b) (br 42 (k 6 10 0x2ee5dcad174d52f10292a826f9333b142869336353ccaa0e599be4d50d41e4a2be59aef2b1673fa084c9be5aa269e264da9b) (k 7 15 0x12b21b632d22aefe5199f3b2169a98b4f18a33a6f8df2aeaa8687c55a4a6fcf51113248a8d124456956c95a7f152181b24cab52d0b1933b13292cbd660bd928a6a09326f96a1f24a5a9bf3d4460e16a4c87c8336a6c3fa164bc434556e6289f37cb5116379be1d49d4ecbd5aa2462c542f64aa09be5aacc4ed6a409221c53a419b5364b)))))) (k 8 15 0x2b418e36d3d9ad0d5a831b64994a5a99e1bd7752d5b0706d946a7a56c72dc5596eb556a3c4bd2128d6e459325a9922f4bb31c52ca336e7e529254eeef4317a6396a5d96f5b0bd6d96e5dc1c35a5e31cbda5cad5a9b0b56fa4a4ef02a08a34861624ab5cf63224a97a42ab0fd6e4ed632753f25e9093b3c946b742c9fac6baa57193e8ab2644ef76c1cf45a93a3498f4b16aae9bf210b79265dc9449b7c993ccbc83a42a5a169d925264df979ac2665e6f88fa1ab6a34d8bd09e5ed0ca188e9d99badcd4a5a764954397a6c4fece9ea6aa1a77192769fc2d0eb30599574b95a2ea38ada0f4b646869f94b9aa764ad3f4eece2cc1754b2b1565dd3d07244928fa459be4c8829b9784d67ea392537e769b4bd671775346152a7f4309b2444d8b21a8c2a52f4b72ee76a1a5f076d899274264df95a769aa94459be4ca6e42c5))
(br 72
(k 6 11 0x5fa8e4acac17e5dd3cdf8acd428cab2f49dac8a35ba6b2509792c2c2768d25e519b6ad225766396e4a942a5)
(br 82
(br 167
(k 6 11 0x36cc733c26d435e5670d47d3ed5abb0815265e5352a4bd196d8b9a728cd36422ac9f25e4faecdf9db14b5)
(br 172
(k 5 11 0x5140f23598b3b958c59786d92c545164b0b29a42c535373bbec8511)
(br 177
(k 5 13 0x1176d92abaa7b3509acdd6d59e2b2f22f074ac97a6b1142c4d5376d92a9ec64598b54d98b21)
(br 182 (k 5 9 0x4ed2f18a59c5d0742c9ac4440b5ac289ceb58536a6b250811b64a9ac6497a972b) (br 187 (k 5 9 0x4fe8aa887a36d343ed8a50a345d50b465119a94592a56ad16636d8a9d) (br 192 (k 6 9 0x66575234495373d0fb4d13d2f9073990e333251ed369d24aad0b74564a9a8c58ba164f632536433b) (br 197 (k 6 13 0x5d4458623ea7e1eaa34d174beaa28d22a4565e9589592ab48bcf4599924191962a742d38752d214589aa2e8ca428b2a94b29690e1cf223290cf445a438dcc8c54e92f4d67e41ea33b) (br 202 (k 5 9 0x2cc952faa6b14ad2728aa168ca5650d2b90a6c97a1c5349d4f64a97a562332b50e433b) (br 207 (k 6 10 0x2b48d4f4468876f55a42d35a6a7a8b117a68ba9e95b7515aa6a7b3f24245d2f4ad214587ddf4ad2328ba433dcc9355367f3b06fadd664858a9d) (br 157 (k 7 15 0x1210b7a6864d34da2e890b14a146a7a2ec4cb14b76f55a8b12b4dd5b4590c16ead28516629549ead2a5a424d54b4870e79121468aa2ccb52ee7a4d54b569352348ca433d3ce6490a335126a8ca573f06fadd664658a9d) (k 5 9 0x2745696a59a1c9a96a85a228c9f61219793f4d4464a536829b)))))))))))
(br 144 (k 5 11 0x32abf8df51a7ab3286a7d34159358af875f96661e569b92bccac715) (br 140 (k 5 7 0x5ba6abf17a2f57e37c7d4956e64b6c6d96ea3a6b3d) (br 133 (k 3 4 0xac9455fa9725) (br 138 (k 6 15 0x14f0c5324db2dc813cc94314db324b76664a8b24b3f29e9fa5f3958d3751ca78db5653d6f89fd5d395acd405f5b2ed7e97935564d72b) (k 5 10 0x4f457d6fc3a72a5b329f8813245f89d5eb6cb716f3f83c949fa1b2f))))))))))))
(br 132
(br 125
(br 143 (k 6 11 0x1766f93a2b34d9f89d53515a48b9276bab314d9faba92af4574bd5195659ade6497e0fa46ae4b3325bedb2bea890b9f9515355f42e6e51d314fe4ac7) (k 8 15 0x5bd4337c33dbf5f55c2f6adad6bbd2d679a85368e52aa73f296a9b269b9672fe7e566af3527e41d7d439d8abcd45daf45197ec7286db85c944d5be2f6af9579a9c2a1c34bdb4a5b5579f90d2b54d70aa25e581565575466ab30bb28d3f4da6a70af45c97e5e92edb92cbc146639bf35898b594fabcd5899d82ce96224b3b3a27359bada92c5427ea2aaf0b216db1679fa8aabd0d759aa8229b3f55d5313f55eced69b7359d8df898df0b350d3ba6adb3f14d9fb6c428e6d292e6f976bacd65f19))
(br 137
(br 99 (k 5 8 0x16d2555d26b0d2748aaba8696307ebbc555d9aa62ad26a9093542e62bf) (k 8 15 0x26aaaa1a852635d14f47d3655a167326297d5c5e966abc54709499a91f4c6eab0a86ab9210b32feeb354593155c2ce6a8b398ab12145afcb933cff4b09dc35550dbaf96ea0c56628c85ba3315979155766a15750e625299e83dbe4226a8ba7626cab98a436fc38aaa6b6f576f62545d66b0d0cf9ac5c83c8696af16e5fa6a5989ba6ab74e93556aeab688d5b6ca26335ae93142d3546521aa84cace2a2932f4555929ea4a86a5cd5554861adf))
(br 133
(br 95 (k 6 11 0x37d3f27647a3e98d8c31c9fc84aacd531494f645cc74484daf59ea32629fa6e9315e2feafa589b2154613d8e26ead47576b3) (k 8 15 0x2f4db22e2ddb6b3a3c23db75b12a5e9434fcb76dc7c8b97b3719e18e8f4c51722ecf47c98cfd1251521496c213aa30bdb3a54a1ae68fc849ba3e90dd4db8c93f2ed1f33c5191663a1c639164b17c31e3e679cceeb3046af4819083f922df2bca323e51a14736d93b465214c4abd0d3f073518bd5d98f1f17642885abcdd669b1260ee9a91e4db1cb322cbd5185d98e59d9d2a477224dc9bc751f4c6ea0895acd53b324bd17b254c51f27e9d94d8fc5e962cc63c9463c7eb2ad))
(br 127
(k 6 10 0x4d5314bd0d2ba2dd7b86c7c5150d53a3e9b97f2112f41d76106bb8f9925795b41d1f5c97edb0b99795e9da1a64a628f98f43)
(br 131 (br 89 (k 5 9 0xb71195cb7c4ee8614a6492a5e95b3b8c88fd2536bb) (br 109 (br 95 (k 3 5 0x98a43631cc93) (br 91 (k 3 7 0xa727c9d50cbb26c97) (br 93 (k 4 5 0x50c552349f155476864ed06a7) (k 5 15 0x2349123e90a629292220cfe33a6c952949327c7316352d435391e4baf4c9)))) (k 3 4 0x58d432f49f))) (br 109 (k 7 15 0xa31468f16313caf4fd57a1a96a72429a93f48632b30e6a5966bf17e50c6329cbd92b532fc2f632b35da96398d88f2a4a2b3f086a6d435c9565d99259d2d464955b14e51cfd3112a3891a8caec26d728c94a389324eacc5ca864ed660e6b34eadcc90b346676a5afdbe63c7c2c69fd0c63539434d4a6a6b195987314cb35f87350ca5acc50d5b6fb0e2ce96a331e3f2f) (k 6 12 0x13151afc5fd8d5326ab329aa750c868958b97a4f82f6f68ea6d664863215335d2cbf70abe5b8a6c86871f17a5251d598a1a9cb9232b32fe2f2f)))))))
(br 138
(br 125
(k 8 15 0x257716646b441a68d63c8ad26d46a5ab3355245984da6e8ba58679169b1fe7e18c9f13d2b536b31b636d4a730db1746b4158a5a9f4876f8b32d45f96a5ea6d4633cbd48cec5292b4dca31462fca39fcec9bc45414d8bd0d651a6c5f1a49da3e8b9cc6fac6167575ae7636e6e8ba1c56afa9e91aa59acc455cdf14e5d96a6397b3f9a89aabf3f9885e9b7359b8c725ca352c7958e3eff26a0f2ad2fc9aa32b326b0d6f8b346422e6a8caf54614b438c6679565e8bd2ad17352a69acc49cc658f13)
(br 137
(br 99
(br 87 (k 5 7 0x4d44d92655d3c9ad74b3ab6a789b36eae27335a5d0499) (k 8 15 0x3849eb7c316966dd0451d3c37cd69591e4c869324872943ba65362ccb74983aab4bf2ddb651862a6556670dba08519f4ce5ec932f652acc5696ca36f87c36c933e8de2843392f4af329b14a2da4c5697edb6f8568fa9b2ae9e310c392f4df56cdb7c509467d55d7b4d819dbe9b20c6faccd626c8324e562b4932f4b72fdb64bd4f4ac959266de1ca7def324328251cffae8ffb58aedee9e4bd2b2a695eddbe4dd47c996bb7859cd4c54ae96122ad284bf13282acc5ba4cdb25e5baaf0e306430b3c19ac7f65d6f15695d1f9e4f462a335764d6f16b5768eb3aae5e54197a562ae9f87de92f2cd2b14a51942599ad9760c598bd2ccd76f1c28c96f471325297e509465990c5596e59a4f5628f35485314ac50545bdb0eb7cbf328b))
(br 111 (k 7 13 0x16e8b17ea31dc9da3e26c8b1172f47d5b4ee6a25ea0a629aa6d3b22ea64ed1d90acc5394a2256e5f84595f3b3225ac7450cd5195995390cac15f3147d5a5f9662348b2b4bf15ab712229265235414650545a9c5694ab362898a3ead2fc852bc4ca9d92db05091b5f2dce19ea9e314b79c8b0adf4f4dcafaf67099f535245095a67993754e66a2dcb515e6db15ff0d) (br 81 (k 6 12 0xe1464b7059cc53947edac496e70c3457af21c267d8d7b2734b59cd42fc772ce6a5ba33210beb263a96e9b56d4b2aec62fcad459352dd5ebd) (br 165 (k 6 11 0x2fc51caba9d7e9b17eb317eab08b4352b4d93d5a4cf50535315662f556af0c5598b34599e499567305797e9b2ad167f) (br 183 (k 4 8 0x978a79a98a8caccab2d6bc97e59932aeb6d4f) (br 195 (k 5 9 0x36c2cdb6b3a1b2f56c4bd07a2abea4ab72b53c5ae5625e9b465662cd262575f2ddb757) (br 201 (k 5 7 0x7936d1a59a6c4593533c9b599564bd354adb763) (k 7 15 0x3165690a2c4352b45a6cb32be5bb6c599266d9cc56e1a21b2b2b68b4d93531519598b55596b5055d2ddb7630b76d89e91baf33d7f41d3655ab64365ea7a5621ac55b519abeac4d9b62cc9ba569b2ac5bb6ec79f))))))))
(br 149 (k 7 14 0x2c661d06a9aed3f37cc70a7b1aeac38709e4b5465be9fa966392eb3187465bea598edb15e52956398912c6af294735daa62f4c518aa559811eaf58e962fdbe11657a848f3149963acdc31724c2b4bfb18a520ee64982d516508df4fe769b18ab6d144dcc43c8d662a945698aaf1265385eabe96bd8afab8a714e8b9f850afdbee12dd664c51d294732dc6294a5baedb707) (k 8 13 0x15ea756c9a992bf26a5f95a62acc6fa3a3462b4bf4674eb320aacd4e7e13f2b54ab320f0e0ad52a3270acd211370d1368e9c2bdb1c7c2fcafabec6399462bd660aea6c876f9773b1190fe9b9d89dcd66222f5b52e3b3f29659e1d758fb6c05fa0a4b9fa6cc5598b35e8c58b8b715a598a9967254dd1f4dcec911be5daea9f88b4fe9731039d8cb324d8a24c83ad96f1d6dc1c4dd1fa990621aa7b194622c9f5f8bd28d5a3149fa765e95e2f4c59ba6c20d77071471f08328d7658d9225d8a57a9c264a75d8ce3995e63afdb6ff))))
(br 144
(br 137
(br 131 (k 5 8 0x9b42cb312b8594b498734dabc2ccdb22e3aa9a2e4c616df) (br 103 (k 5 8 0xab13685a562ccab26edeaf0f24c55f4b1195994e5a857a6d72df1324d97ac7) (br 152 (k 7 15 0x10b15f4dc7d59cff45d2c670a52f6165ba6ac70c52dd16df2969ba762576326f6f37cae96b4bb5abc51d5e958c55751f4dd3545d8e6fdd442e1a628ffaaa7b3910d55464aab1d2f58a136af27b4bafd5c9eaaeb18b9234a5cf55f43) (k 7 14 0x2d49b2acb711a2bc8b1863ac52e442d7ecfade8fabe4750d6f88ea1aaf16a4ca2e53a3ea331c4d67a369758ea1adfc28c72bd1f22e8cb7f7a37cb92fd194ac5f9395755e4aec66393d1b51d435bf85d78df614bf4652bd0acc47d662eab3166671edbe22e6facd8f77))))
(br 133 (br 92 (k 6 14 0x6dabc86a8cbd11a2cdaf55e9a5e9318ec5c2559d5f46d2047fa630d21b1d4d8952bd760a5434f257a55562fc4aa5ca551b7c15eb38e91a4fd55343393433186ad453459a630d57b32a897b25) (br 95 (k 6 12 0x27e6f8bd9885ecc69ea28a333e3a9b22e83907419074fd262977368d6651abca7824d1651a3ea7ae74b31caf98a0eff) (k 8 15 0x2bcab62a0c3154a4190e7f9dc23aa55d94267818b73459cd8350c93579070718a7f9471f0ab5290e579fe51a3c11e95a0eaf0611e4a12669aa562a54204775b99e6394a5596a22cc720e98a3abb274a105128499a693a8ea944eaf41f53146abcab62a6c5cd4345e9a184a3ae93a4aca5a7e9b21e762bc2b30751d7357d2d3f988c8afa9d24a4ca7651539aca2f4d117a6a7f315284da2f435cc2be7f07173ab98e9fcae3ab3))) (br 149 (k 7 11 0x4fcaca7edf29a9f94d575bf3b29b310c3b7d4b25cc7a693aa50df2ed7252aee416c606359d0c5991649b14b71722d4df59a6e3a2bea5b0f1d29ab2a8b2f98852a3abb37db70715e2e4a731caf6f94b15e62a0c2dd1953d8c5353d52a635324c1950562a32b92a698afd76ff) (br 127 (k 6 11 0x3145e99307a9cfc4595e51cdcbf47c545895ed19a9b0651dac54e7f6311f53cdfa6946534f62ed2e2a2ccb0f5320ca398886d3e7f3b) (k 7 15 0x315632fc9b97edb0713145dc6676b314e599beb185292c6397c539669ca1c8ed8d4f1bf3b4c4539466f93f2cd76b90bb4e54e5c966af6dd0c314b35297f531439f8daa994b5993f0b9516a23399926cf25345cc34bd9faee7617692a7f3b9889d93b52cf62ed4ec1d3428db68d2754b1f0b352898b153d5445d9bf438e827e86a7494469264faec7319cdf5c8b9416a707)))))
(br 156
(br 137
(br 87 (k 6 12 0x4ac4650b55d6795a6a4f4a5cd5435a62e464c54d65eb309b2365616663a569b4d65e2ccbd31e32cf0fa4695a2accf9aaaa9ea9432a88ad44ca777937d1786aba5756d236caaaa7b31) (br 99 (br 78 (k 4 5 0x4d4265c23eacc4d53d5998aa5) (br 69 (k 4 10 0x2b4569565e9c25b98b311b44c95ab327aa5) (k 7 15 0x7316c5dd6667deca7a2f9314a398a5518b76f14920c993143e90e9aab566368b74499e26aad1f53d52e1c398b6b7935c987d20c99314a527a36a32adc3ef438519598a0acd465b95648859d754943467cd53d5686d15ab3628ad4f54a5e8b72accf142b331456a7aa52f43e1f4ad18b0d4f4bd18a9763))) (k 7 11 0x8bd250d2f49d22e9a8cf2ce1a25eb34c4248eab3b3d7b632c69aa3e989174e8b35a55b21aa4a573145d2c989b6958a533e2e21a9a9542a9cc2a9b4568c56636d1726ab33392f46459cd49aa7b2b16652c5d3a262bf28ca72948c97eb31663d94a98add16df)))
(br 125 (br 99 (k 5 10 0x11f4ad1744492a7a0b23ed345d4f4ad2768aa511f26a9ec655a5097eff) (br 134 (k 6 10 0xe643ae4446629aa5e4fd8722e569b2569aa2f630db4165697a2f4f13f92a5e95cec5d97e9aa5eff) (br 139 (k 6 11 0xbb2fc5d98a5fa1c5f0b52ecbf3994d43d1451a0a36d4aa6d8c6297f4f1469fa6a52cec97a7a52923310b336ec62aaa24bd055367eb9) (k 7 15 0x13120b1949424d7f0b0878f885afd2f2570521e7647ec641511ac88fa4ae11f487a288728aaca3f2f4ecdf28d4a10f6d414a35348fa5682d757252662b313d2ad1995a769ba624149d9294b8fa7c23298aba92a3e7f2147328d725988fcec3fae58adb)))) (br 133 (k 8 15 0x2ccbf143a2cdc2cd179d94a4d5172ccbd4ed72a285fc5cc72f5c3250a3abd516561a5e9b6ae93753c9fb6c9fa9e9bafe2f3110d4d5175c96628cff31cb3ac8d629b3fa585c9ff0d2f4c72cd7e4fd4527f313fdb71f21a599fe708316ead2b2ac2c3662b6acaaea8a9ac4459917c1b22ba8c7172bd828a6d14ff6dc642bec6107316fa7e37ea6638c74996622f6349498b7d574fdb64fcc72ccafb6c5dac8df55cd64ed451664e959a6b8486a9a5eae60b2b) (k 8 14 0x14352ca593aa1d1531052d0e8a0a7a197f4f579634fe631717e2a74f5da8650c2becea1aed6613adf0ff3f17b52f265ed6752ee62cca5e4d739fa864351752c59afec6bb8fcec515318f90d1b7179daa72f0b35f9454365e262a1b7cc74fdb6176af1635dae49ea9431e622ed7250d5edb0c5578af5457298acc5f85097eb39e859cd65e2ce0ae18bcac4dc53a6eb3cfc14aa72b576ad97f3b50e3298a1a28d6350e3e18f0d414544b74d61abb1771947e56ff))))
(k 8 15 0x56d4b2fc2868328e9e54e8a9882e53651967438ec7c14653acd171662f94e43946db8fced2f159599194944dd3da1c7427ca725d66a9cec5b58aa8a87316dc1c4bd3b8ca6215e6292663d0e3a86bfc13e2ba8e79166bf18aa1b6e3a1365792aa2a76b3928db5cc36d3b8e945316ba514e1a6a1ab358d438f813f4d47507445b68322c6da6d437fcac1c30d8fa2e8c8a320d4f41c8b9b74321a409436384dd0ca36dc7e3a30e98c7d1d45ca1c648bd2e6a9d820e9aa2a542e506bf08cd350629b6d9313626caf25db74395c2c708db2ce5e9b8a8a9a7fa8f0d5165613186cbd2b5164a9d89ba77253fe0a21aa2cad354ee165d4bf59ce114d2b5c23ea6252972b34aca998a5f96698b6c1f662c78f85f99e5d93e95b84a19464093e59ae42e53d2ecc79a92f95bfe32fb))))))))
  · exact (br 138
(br 109
(k 8 15 0x1b461a3a2e88a6491d38aa42a63a969fe810ff3ea5a98a649aa5e4d96e2a46d4d4c518e5996e62a6c95a1eaf9891f4ad238e8c925a3a95257afc7da3ec726cd112e87b15fead1fe266ff2bd035f96e43cb72ad762471d27eff30d8a8d0c58fa5691854afcd11334bcceb3a1e9bac69fb15fe8505ddec96d7c5f98e68cd4c57f87d604915155961856a5abf2ccc7324c331662950a32acbb31c555418fa5a9bafdfeac8bf344c3a295f05)
(br 145
(br 99 (k 5 10 0x1363f95a6e98a5bc754f0754b51d5990a40d8ae126f27) (k 7 15 0x27ad72bca565458e7a92a5ae127a6ed654f22f2706ea05aec089ea9a62cfd2b8ea9e5351d70a4f372b2a79c293862b5d4f474e149e6e651c2aca9e938b1caca7c0d1749e6e731c28ea2eb3aba4dd4f475a37d12768a2e819f76f0c52ccbf7085f8cae1c089eabae1ac85f8cae1a7a4f53))
(br 125
(br 98 (k 6 13 0x46a1d592549aac6599332cd8e515899fa2eac93795abc20d5352e6a25aa595eb0cd5532c33f999352a6a5a7d333466e4d5638fbfc55e6692a6e81a2e3db5cc3) (br 154 (k 6 15 0xad234152c758666b5a9695a6e146c62fc56cdd4b4168aaf0b8cde96ba9535f67b311458b8bb40e6ed7082a7aa59468fa6cd72b5764cd1f6385accd7eff09240c4951d1f5194f3fd4747cf6c3) (k 6 11 0x35c345679ba3eff0a96b92b45d864cc8d7fdec1fd394949b47e8a2569ba6c9129662345336b8c7345ff5f0af3fd5a166479aea9529ba4ad1a20a5fcad376d)))
(br 129 (br 159 (k 5 8 0x1350576ba6270cdc5167aceaba6e955565414d63a811379aa8aaf8c526dc2ab) (br 177 (k 6 9 0x955653d2969ecd5472630f474559313866e156874d853b0ccf2dd1e2ab454dd666ac5b9678b5eecf2f29aa594db0a6f2b) (k 8 15 0x1ba386ba22a6a40ad45a986d132470a548ea9452ab499a5e384d7b084badf3355d4711eb39672fa296756cbfa99a31dc835cc43986b32fd2b5589ad14c34c66e25f4554c572b25fa5e8f29eab4acc4cdf7a8b15a17e6ba6f8b26cbb5ac23e66a3a1e9bb7b5b4ad166729e31c551e47d21e6216f3156479528be98eb312fa7ace95a9dc24cc675bc55df4c78e89ad85476be1c708fa2ccd135d4a265ba5b54d2fc953758b75))) (br 97 (br 165 (k 6 12 0x45d3531c5998e9a91a8f12d665566382aa4a969175329b614dcc747cac4de2e549a2638bf18a938dc55a6e6b146569924ea3) (k 7 15 0x11f4f45763e87acc28cb79aaa447d27528a32a5274a9bad111e28d7e0a3458f2ab2ee3e23dae0ce6faaee6314e19bc5cc70939edb56645319da74bcdf5589ea8ec4d851e21e990b387a3c709be4ca2c93c94b7a9a6e20ab33758f2b)) (k 8 15 0x51bfd054bcbf47c35dfe878ad14a958fcd447e6a9f07128dae35eb63866f170e145d275f9ba9bb1c9a93726e5798ac7709372adae0c5438e71d2944fe9a3ea3ae11c36335e3e26aa9e1c9bd8caf938d787acc9392d25ab5234c5224bf7095e8e892c9e6e3858e254a912a5498e4147993a94314c749d4acca6f1d14b4ce4e87ac6af04cc152f2558a49d7ee1558e14c42ad7eac89696aab1f55982c9c58d571f4d94d4e44795e63a6f1715da594b9a8e15f8c751d532fe4aacc9c4b6a647896a546b6f48563cc49bc75672b))))))
(br 135
(br 130 (br 109 (k 5 10 0x1174cc24aa0c7d3f2cd735915b4fd734f166af09fae4c595a66ff) (k 8 15 0x1c467b44a92971713f535726798e294389b58a2a425c892952a1ed52b914aa703fb068fd8d4ad133c6898ea996e53b75872b16e0fa4ed04a1cb4a1a3f5356c4ed2ca9cd539938b712b4999e8fd8c4ad7ba9a9727619aeb30bcbfc22d322ea7e36b14dd2ea4295eb92ce56bb07fd3572628c5638a945c4a952b9256a1a3ed111e8f96edd13268a2e54a9d86062bfcc354e56a1a9c8fae4dd5d895a3ea1ab2c3151ae95e3e93a6ec9d6733)) (br 110 (k 7 14 0x4a9169b37d1749c8b92f56536b589a96b3d1163591733f7ad1a546fa732f959674d5172a663cae96c30952cca7a3e8b27a4acad6b18a9ad2d2f61ccc6896616ec36384d98a5bac6c349d3b232565a92b565666ba4e18a4f95ac798c0c0994cd664f95a5bb1e627f9af0b09eaab5949d022949b30d8ebb) (br 98 (k 7 13 0x206976d34493a7468ab44c53fa5aeb352624c53f9aa472f2627fb6c579354e91a950d1b693a9f98d5b49d9ad54256a1d9c4ad3f7fa62db2574b9ad34265315d966ad92b859ae9186bc2d23256c32cece978b92cc9196698b0c5c6629fb16b3bfdb72d) (k 8 15 0x59cf52f1725948f26dfe9a966db0b3978b92bd0e2ccc331c993c9771234d96f4f09b3686d42985c0b23599e8479b4813ea5a134a99b535a682edb65367aa58db45cd1576b2b91b636d034bd8eb79032cd1e52d2f36d3555cc48b9a2544afa5857d2d4343a0697c9ce15692d2b33d12b26c8f47d595c857922c723cb998857d2d2f4b64e70ab52a1b659ae4c92b2c30ada590e4aa5f274ec94634d15693a5f58525e59ab49d59e6a45c9dba88db28386972b0cfacd0d474fc9fcc44ad0bb393f27ee114f81a16959ff31a5cd6ba27497cd6aa2a35953ca79fe2acbb04f81d2cff18713d725b9ff2b98cd67a4d461d9c959a33d4be5ab5))))
(br 129
(br 146
(br 78 (k 7 15 0x27e4b9665287d2d45ac34c52969e25c89294b3b68b51a2a5acae44354d5458a2954da78c54352fb691729b374be8ac30bf345833a861a6c6896a6194aa723cbf12f5b53685e0d0e2fd6f53d2f4fd322877717f3f17f5baf85f90e48cfd56323a5464aea8ad11866d322aa9930da6c742cd3f5f8b321ca52875bac8bf53e5f27) (br 90 (k 7 13 0x9a92b3126ab316e8bc8ca50ab5163a26261d2d458691d5167a54d352dd5f4f6ba28b0d09bc199f1d5753d1889ac353d26aa2c742a75d85abe4c5539a96e7921dd435c98a4659ae4a53ce1c314a198a9ac344ddbc43aae3a3169e50cb73168a0555c9ae52cd49b2dcc59882996ebf4be4f3f09a98b0d514ab8e90b4dd176b9356194a8b) (k 8 15 0x14b4bc790bba29561fc51a6d55464b75c8d163c74369f48c8d7a8a8635e6a5993750d2f48d3f4d8ab5bcf49eab2368c768a6b4d2164f4db4be864fece478fa2ac9f94323ea2b9135a8b0ec78e8c1a2f5d61c8b4fe621169fd7445b468a11e5cafe4ead30e9f83ca83599e89f89fa174359c8fa7ae4c39169fcc45fc9d5a9524e2edae489865543a956795c8a1aa285a6a4fd514dc745b99e7d17d5a57e5b97691055a1d7f271a55f4f2b956c34a88b99f9165a57d23a3ed54c997955ac91d2e4c36d886a9a9aa6cc316986a4491a04ad5f94d1b43d4352ac5)))
(br 110
(br 147 (k 6 12 0xf24edf4acd448517e31cd127626752a2ace14b52bad8a7298ac64be7ea8d546296a2d672aa8aca66a30d0a3ac93f5f9555465f1d27e275631e551899634fd995465f35) (br 142 (k 7 13 0xc33149f8ce4ad134593f19c89a2edeab186628b555df442d6d98895c2d5f9fa86a6aaa079ba902bcaaab5234c52466a3155550d35a8c34c0b1ab7ad226b9952d693c8df0da9930ea230cad2ccbbb1847966a513685a66eac7) (br 107 (k 5 9 0x28c91a0498a269e8a8a54595c69a9acdc6197e62a3c98a269ca6b0d) (br 137 (k 7 13 0xfb2cd75166a52d5434c4316c62966624595266a5156a22a37d54d5b9ccd45284e8ab9952c54d8a44dd5399adb498a72a585595a5ad8ca3ce5519ad94136c7569865996b5d18a46a8616ac550e624e66a2accfa8c34a8ac64d66355) (k 7 15 0x36a6486a6a4ab142ecc9458952d462a66eab190d4d67e55a6c7d0b542d36a1ada8718a5aa662eb3526a8c9556293395348c5265223e85369f2b26a9ec5d234cf0233cdf53eee19565344a7b16da544b55556d10da6acaaab16b222c6716a48cd56d98b0c53e326292f9aaaabbada26d65234c5556b22545966418e8f2c69faaeea5acd662a5)))))
(br 134
(br 78
(k 7 11 0x56cb350d3f0bf9f9673d5342deb6644c52d5664769a2e4913867f2b0c5ac8b389843cfd7f2716ba2a6a9c8aac74b59f7452565596662b85279fcbc9ba5e315c2544c52d57228e2ce7e97d552b18e852d4c58ea4f23)
(br 90
(k 8 15 0x35c9b25e91a1c42cb74d66242d9e9195f186871af13b185bac731342279a2cf48f32246a3c395452d635657598852c9b58e634348d27aeac22ceadd0d5f2de7a4c53747527a28b3754aba4f7d2eb931563d96693a265f131beb0a7326cb79a9e44d531515363e8871f626324bb619ae8b14e5f93d4c5635648ed3d364750b4d537a2897a6e4e33cb757c97c9cfa2be5597d9328c51d9c4c6eaaeaaaa29d57257cc54d5394dd310b75fc9daf3f)
(br 98 (br 159 (k 5 9 0xc9234a7c9c951563248d4d65e29cb34ab842dd7ed725e408ca4aa44b9) (k 7 15 0x4d5392cd4d12f51d0b98a964c66ea6a729aa564c647750aa919454d55b4c45589898cbd236d92b63131584a6a6a9ca15451b51a1664da548d264ad648b79b65f8d73118670ac32332a2c16713254bf196569393752e4751)) (br 86 (k 7 14 0x26c63a44e15853d54421e3a488fa5c8d22dcb970a144c6ba2aac2a8a9a4e51d5350a750eb95042d95a522e62a8a9a951662bb633ee6245a7a57d0b9fa7229f312ccd19b96b29d6927b4f5763a53cd1574b793aa34518ea69c267931534cf2dd5126f3f538b72fd161d57d22d2b545f735) (br 66 (k 5 8 0x2dc558ab1554e25f3f56dbeb91315f89b5da64d10bf2e5353c87ab48ca95) (br 62 (k 5 8 0x13d4e4651d45b9a25cd142cc9f152a7649766197295) (br 58 (k 5 8 0x1beb93244c97e6385faa4b36497d0f55d5148d5557295) (br 54 (k 5 7 0x26ab9264d1324651554c8b32eca7648795548d30d7295) (k 7 15 0x61d636953954449e7ea6a624bd142295f2ad733507a555324584adc2939ae4dacca72fcbb3c8bb25d1a1c2bacacaea9a1864f952e1bacc5551ae2cec6a59759fa4ecccd498a7e9aa6e93d15920f6478ab27c816f9e555234c35ca5448d7e649a22622fafc6192ea72ad2a65)))))))))
(br 98
(br 142 (k 6 11 0x13548d3117255cfcaa9364fd31a1a9e26b8b95cbc979314fc68cbd55516e2c2d644eb0e2b74f37ea256cb39a89ab1d8b95854da65e22e6313266a1956a6a7e4fe5e4fe6291b6c49d2f4fd6698a46bf) (br 166 (k 4 6 0x95232a5cd5592fc8ca46db) (br 170 (k 5 6 0x49d3123293df56d25e8ca744fe5e8ca622551b35) (br 178 (k 5 7 0x13124e98df56d0e22455268ab49894ad692a25ee12945d56adb35) (k 7 15 0x4af1b515c56118bc0895acac2d293949c9fcbf1a98d14468ea529a21d552174412a2bcac3ad9aab42fd719a9132fd5a36e149aa4e0b52b6265fa97354deb625ed22329d0b927d194ed15661c23e89546d166291df4ad96652a7ea79310c94673abea768b750b3899b65fa4e978a99894532445ac64ea366b6d)))))
(br 142 (br 90 (k 7 14 0x9b56d692462fcc3b7a7456e669fa824fccf9e85fa764e53d5b9ad1426e7e398a56789b51d2761852a9d76ab286a3a4695a26a2870e1c859c29add426c454d50b9894a59a479927b453c8bf6a450d4e5997e6bd9c4d9663d8bf569bee88dfda88537f165f26a1f6eaaaa8a759f85994a3aa8c8f2b53ab9) (br 86 (k 6 10 0x12b5d97e68aac5fa3cae90a528a79a8afa32a08fb3fa289fa46a723ea2b90de308624c9a250499346c62970e1bc99a8b1c3467e59a9a23d4329e6a9d) (br 70 (k 5 8 0xbf324d12bab95f42dcc99fab6a6d14a191f350b3aa2ab5c9766496ea5) (br 66 (k 5 9 0xbb0671e5be538fab93245c8aac709b21d7e37ca75c9929d) (k 7 15 0x6d53d534164a9346de5598ebe85fcfe8a6518e68868c8efaa29542e4b72fe7ead83559cd426ca735e8a4793a346de1fc51aa45183a9b2dd7209d5496eb326c156ce5bb458ea50c711ea88f6b91af6f529b413eb319443c8d7e689235c863accb7166b7b3cd7131515556f9a2b9529d42a8b336ca32dcea16e6497745274548fe5bae54a7d))))) (k 6 13 0x1343c99495153a59b42eaba25efa8d26ed491661531be87922d3f27aa65bcf459859d6d3f28d930c327eb659df4755c96e5f9929d1c2274ab898559776317e988eb3f275722ed36ad))))))
(br 147
(br 145
(k 7 15 0x2962ccb8b454ba9cb416ac1d0c5fd3cd796cfd1709d1924c52ac2aaac754dba286c72e55b5d29ea9a7ea5965a19835aae2595852d6c216a8be0ca3c4ca7ab74ba892d645132a2c8d0d4bae89fe14a3a6f65ac85b986ad9772f2879144d4b29751566aa5952d2b297d3d534dd4718b4b98c346893fb7afa1662dd5b68d666e26cb32fc5fcdd8e31eba2b34f52d5b2aaa5d0c2d56931565556b3374be1b1d)
(br 133
(br 137
(k 7 14 0xb331d3534433d95155319aad4a526b5526ab8aba63d1463a6eb8a9668898aad955c66aaa8c7a2b149aaba958a3266b32ad8e4d5a2dd12e6e96e678dd25ccf518df344c62dca3358a339867a565b8ee9b3d8b754c771a267a8d0656c6fcc4974984a90a4e98a9909d399355792e51ad4d15986796edfb62caad45b96b5d19f4f26a96b45570d)
(br 172 (br 110 (k 5 7 0x3446896a264b5988b5276a30d256b6a9e98d7555) (br 146 (br 149 (k 3 5 0x13754d4f51d41) (br 174 (k 3 5 0xad2d4af5449d) (br 104 (k 1 1 0x10d) (k 5 15 0x23eadacc9733e8aaaaa62d6a2a78adcde96a3a630d13752d474c61ac7)))) (k 6 11 0xccaba31672aa96b37d5da28bead49559545a8c342c73f51d45869414cd66504df4cd8e17da92dda2ae8b5614a5316571d))) (br 165 (k 6 13 0x5dacd8328a5456a2cca54c4cf4d64a4d5a299cdc25c6393abf33d665466eb1dcc43537c9b06b9ac61ec8f27ea325d675b1ba67a1a689839fd3c434dd31732c3aa2b1a7f1f) (k 8 15 0xf6931a263aa6a31812748660726bd9765188735ce124acc6ea633310d497469586ecfd0d4acada8f2615a4eacc89376a61764996787276e6376679116e9295b4ad664c55b09dc895eb328f26276e616a4eacc51a98af99f242eda370d6628f2616e5dcfc9da9ae699eec8e92d2756d2630d2b4dd4772628a6fe4d734ccbebe96e2d4c533e4a24ca9a8c2b49d21b26bd87b5d946b31ba98ccf3fad05da4a5793f515bf0d0b79fa6244aa4d14186716a4e95e2b54c6e93a4327eb8dec68b1ca9aed66376664fcd10dd68a66a0a3a54e4b3727eb1c7c1bb375f61a68d3d4783))))
(br 137
(br 134 (br 85 (k 6 12 0x1511e4af2745493125c8facd722e44b17c732bd9e5bad43156a6115e4e8af4b8c72d4c69908d314992b4be3a8b35bb4419c9923ca3a889923c66c3) (k 8 15 0x5fd9350d6654cbeacd5164eb656ed65b15e6397e5b86737caf25cb712d672b15bbdad6a5897a4c9933c872dd666b064ace5611eb3a59cc5b9ae5f8ee264b519e62abf1717edf17e959cc5f912af599ec2cc4b2deb62f657acc973d8b727298a6aa3ace56830a896d93adaf60d6af166df23c4ba58b32bd992748bb4659ad7513d8436fd4b5ee564ad6ec315e32ada488b92cc245675b358c9b52beaa36b2dd9b16631e2c9a875a2a725bdecf656c975a4dd4c696a30ad2568a9a86d21cbda56a597b52c67a916a5f15a5adf45f95a958ee33d6793336d592ead946b796868992b30d125d66a7b14ad1a246ae451d1f59ad6c65f4b7262a5ab6630c78f2629ccac5a93267992b30ad4cb1d5e64c6491a5f18e59adcb88da7521d3a1ba67b7c62b0c6eab64ad9e99172a2ad6a29b)) (br 110 (k 6 12 0x12d5546195626cad598ee2ccb540cd45b99f5d04ec15554d5364d6965584da64ab2dcadaeb1c988fa6355916ec74dd5319eab59caca98b7ae8a9d060a2cd1f9ab444e66a31eba2977d64d8717) (br 130 (k 7 11 0x6b98b5b33c62cac52a57530af275725f8acd6d8b17062dc52b54e5a36875468b7aeb440ab62cb4b92754a67b1ca9afa6fd7d544beaa2b52bcb7ae899314d1172caa8ab52965a2b7174acbed4cfa2b735283172e3532d29cab2aecad3ab3) (br 98 (k 6 10 0x2fcdfa9acc95aa45292e59956c72e22dea6d1096e154a254d1ad8adcb4ad59a63351355996956ef65a5316395b2cd31a989730cb3615318bd142ce6aa29355158f55) (br 170 (k 3 4 0x11a54cd545) (k 6 15 0x2ccc7345350c5ae4e14c656ca99568845d2bad89330d9e5f4af4b566b965456a5ae119e55153aecc66ab5059cd56a9d0b31a2ad96a945691a4e8d116b355c65b45))))))
(br 149
(br 130
(br 97 (k 5 8 0xa9cd5194e5591a24e9526395b59adc4de5a314bf578a1aaeaf53cbf56d3b25) (br 93 (k 5 9 0x14a4352a4c9365f9ba5f16a52857accbf4c93f42c94b7) (br 77 (k 5 9 0x4b46d5b55d23462b749d25ab189693ab92fcce4b49d638cf2648f5792eb3) (br 73 (k 5 13 0xbf0852729ac356d18a5bcb49d5c8854892d528fa2a4712648f5792eb3) (br 65 (k 4 7 0x4cd8c714dc9d15e4fc732bf1636ae2b3) (br 61 (k 5 9 0x266b91ccdd2fc4b572316b94e9564d61a4fd2d638574cd1f31cbf398a5264bf33d5eb3) (k 6 15 0x2e4c51dc8f2fc244b71f485294b94f8c52fcee3792513ba94786f1acab638c72e52e27c9723d5eb317e16f5f1bca3a668f2bc4fe7cbf47d6673)))))))
(br 172 (k 6 12 0x11a2ee1595594954e42ad5a5a94a2d4a54ec948692ac51fea996e1324e96b514e61add15ba8a7e166b5154851a559566a50a52e567854945ba4abb30cf22ec6296ab330d7f1d) (br 74 (br 193 (k 5 9 0x4b4bf2345dab49d29496b1425b4bb2ac2297251d6ba5a55b33ea252e630d17e5461add) (br 200 (k 4 7 0x15b2d5749d294dd2bacaa4b0d) (k 6 15 0xe670acd3324abb266c305a992b4c9531ae98a4d531869ba2be67acd539682655eb34986f8f6a1aad5f26b7133d36574a8aa72d21aa9c957613b25545874b))) (k 8 15 0xb30992ad66df156c733c63a6633cc72bd667b19e4785ca6eaf31d66931be578df628df6399e9b2ae49551a1951156e639a66a9aec2764aa8b0c4c666a985493a2655a912bd66315256457155d060c557acd2609d59b7426566c5234b54d85f0b5d6d4462c957611d5999e6ed4462a6ab70b34ec9586bf0c5599a26399e4cd5309d4889957acd7e495915c557418cf2b48555c7b23c59afd264955111a6e93abf6193c2ad8e679263149d2cd7e2873f18a92afd765445aa4a4eafd865d09d2d4ad5989d2d4a50b91f56a569ba3854ab316a969ba529936fe6a156adace4a9b1565a91a52a4e964b4dd2953517f252dd762d48d294dd2dd8679))))
(k 8 15 0x15d58c8f9af3545c4768ac2adaadad282a32b08852d5053748e9baa195ec7ae9252756d574ae8fa4ea6f0520adda98ada87053762e56d87274adada92c145f5734e6b72f145add2e6ab320a6e8dd688dd4758e0d18f95b5fa4aa7c14adcbe6a1bb5b0ddadafcd78b8dd2a4d135d170772cc57a54a3868dd2958e2dda23762f59086d66fa4346ea8c33c9a4a5be442d4dda995b2ac96ac69b1dcb193aad95eb3868dd8bcbc314cf23e6795eb316d2cea25bb761a2ce2e64d252dda305a195345ca7cd4314dd25ab32be1a21b934955d68867a3cdd8bd0e96c3)))))
(br 150
(br 145
(br 99 (k 7 13 0x16e5498a0ea92ab4b731572529874f0694a8dd489724e82ae54b92455a2b54a2649d2ccad294b72e58b13095b6cb344d8a594dd30ca5494c5a185fd9e17310b3aa94a294b72edba2955a44cbb36c68952ad2dd8b1d0992dd8a3154ae1) (br 134 (k 6 15 0x33d2f1c2bba62a3a5e51ec6af2c77b26215e4baff135dd4f38686a9aa2a3d5c58d869897244d31b894fc1925555c34b03d93267a555b35e9e2a74f50e5ebb0c5709892dcc535c62b869f3f) (k 7 12 0x4cae267b0d1311a62b842fe26a7897a9e992c697a2771534e625632b15c3532b4528a5656265055d5f44cd8aba8eadb2cd3f4ae3a70a743854f9f8b5688b59585a94ad14ae3a6d96e0959faa49f12a5da4adb3455a4fcdb2dd8ab9)))
(br 125
(br 110
(k 6 13 0x4dc2ecb59aaa24d94a4bc9962d3c294812ccab6390d2cd9e5a863d0d514d586434c72cd8b1315e558a5314b3916ad6396a52d2b2bd5731d86ff35c31cb535cbb85a8731)
(br 86
(br 93 (k 5 9 0x131869726388b7fd2c5999ebf116a8a4b3d19e9f9672f) (br 99 (k 6 10 0x9728aaf097a294a67ae425db64fe965f851cfca5b39165a6faff2d24c9454dd672ad664e54b5294f4dd4b67c4c34a7549686a5aba9cada14525462389d55331) (br 103 (k 4 8 0xb944cbf2cc49936b1906436262b966af) (k 6 15 0x3222e90ea928ca5087579469f2549593eab0a94e4f636b6c2753e55a5e899b6c5051a7c952a572b52ccada9a9f96d98966bf0579ed3f25ca5075725a966d1))))
(br 98 (br 111 (k 6 13 0x4dd4b4bc5368ac196686adab1a56af29e3593f43a5eb916354c994167e27cc72ecafa694d60c994154b266874bd4aff2a686899c14bf59a56e12b631ca7528992fc9b4656713) (br 56 (k 6 9 0xa28fa1d499489451f491ad90d70a5c2fd3e4a98e6d9a34d1ae6a45da45fe4bcbfa292b2fdc33f1051dd2b2fdc261a26b3) (k 8 15 0x14a9f9675727eada9a52d0c44eb69fcbc42d2b5bd634b94b2ccb7cbd0b4ad5e32735226d14ae665bd390ea92a5c8b2c67f9f8a1bfd8e7b14a4bcdb44c6f31d2e3851330d66117574e56f2df330db22c863190659a733f2de9cb1cf63f27ea68c331d664cd2b1263f91631ac641a673f09f57916b31666d97e4a9a34d31cf64907d4b8c74ad4a384c358d66256af0b39aa566dccc6b92f3fd5e458ff3f28a25dfec73d94c528c35992f36d131bd2e5bc8b2573325e6d97e59a733f31cf667))) (br 134 (k 7 13 0x32aa89a5452453117e751be47946599459fab698ae42ce8a54cb2d0e629927e186b325d3fa286d27e519d43913e3a902166df2ec9736945720ea4a8e24cc2ca998ad46197242ca91d56a7d18e5c97e2e4c33856617255bfce19fab69d0975c94b2bd865d97e1beb928cbf2ee7e30cbb2d6628d) (br 130 (k 7 15 0x1a2811e499172449324d24a2d1459aa861a45d5496a224b34943f936549ec54a4a8f5c93295112d09945a922b69b41527b23d724c8bf35cb94956a751725992b3456a7d0d734445a6e6abd889a563994f355b4fe27d2b346861724f97c4cd9c5995e5a99e4c9d48b548a74ac51ae4d733dc2a50a36195e5f84b9ed725da3459946254b336ca35c89b544b36397e9d) (k 7 14 0xb330cc74ac54a4a146a95c8ee6797e2fd024592a2eca71b342e8ab1a633f598195725fccc6d5542ae26a2acca597e9f05f9748d5c8cf5c5a1a2a566a1ad312545d99f3d2623fafe565c4ab33c89a8b3532ac18c65599f4342da2b5))))))
(br 127
(br 109 (k 6 14 0x1f50547437e564ad612fd4f999ec568be639768289593663b7c7f2ed8b3f15a176ada2aea296ad50d2aaaa3a31c5494edf2ed8b3115a37c9fa6686a5689a9c9f2ad8a5792b28d43638c56197697) (br 137 (k 7 15 0x52cdf0649d4652556516e4da95ba5c89b50d5a8282ddbe9b2ad8ac70ab6297e568a52973195aa4618c7b4862d2d5718adf31e6230c4dafcc518ab2adca5ac6ab2d5bb0d0d754916638c718ea330eee2dcb535cc530dbb35) (k 7 13 0x12f2873331c29cdf5c88f20ca71ad8a1ac8323c6ea550520ac529699a9d8631d7e37c6f96ec34dcac29cc554a6a6385a95a62d2c29d6a5293156cf45b98a5cc16560f72b5f9aebb2964196b54d334d66eb394b4dd335f86f976c5374ad18ebf959af0b)))
(br 137
(br 99 (k 7 14 0xb92ad8a56a5c2dcab6295a26c629a26fa4cc3bba942fcdfbb8afb38df4ce5eb30b92ad8a8695a3444d8df5448b49956c52b54a449574cc4a95a9ccdd678525e25c4fb78cda6d2b42dbe2659b4acb7aae721a491ae8b3dc4a7aae96dd20a8692b2ccaf132ab6e8991bd5acf0956f95e5f8629badf256cfb394b50d57bf9331c2a1d5eee30aa9d9ede1434c9be61c356754e6f31) (br 109 (k 6 12 0x17221cb722c9986b7c4e55a5fa3aaf0b72a4a72ad8a578af29d9229d86970c32dcad4bddc4b9055789d344990a23a89d594a9af932c54144ec75beb305fa56df4cd8a8e95b31) (br 134 (k 7 12 0x35ca71664bc8f53c59afeaea312b55f26bd8cf4c74a344c3549315c6ba4be7228c8b2b6a79169b42edeaf16555cb35c459d7eb60c5afdb4b6923a96e8b5b14b551662bbd2cb4851ae45bb16b62d6624ac4da16b93459e4c47d2a2af31462adcb56e94b256a5cdd7718a5c96e70d5c45b16adcbd66df) (br 149 (k 6 14 0x4f54b5dc4c6969ed5d4f10bafaee4ccdf2cd5155d4bb3905bc977ced845ca96abaeeafe2c62e9699a9eab0b3224cf375be61a9ebda7a2ccddab8a7aeea937e665de97370bf18ab32d4c36fa9753) (br 104 (br 169 (k 3 3 0x216df2ef4b) (k 7 15 0x2db4b56d2f50d3d0c559ad34514b2ad0b216cfc996f6bca5cddba50d6f51539ad98b57d9b56d0bb4899ae50b62d614deef671be2af65646964496f2ef4b4ccdfb3e3c9ba9f8528a9e87b5ad3755d6da596f55d0b2ef4b28ecf7b152bb97e979beb7a722cf6f57d33a197d5dcb9514b3aef6fa586eaef6750cc5a794b9bcd428d1d37c8d2dcad5c8b52553b5d)) (k 6 13 0x51d2c529725b98adf2965bc975754b57851d6ca537666375be296af28c5fcccdf54c6fcbd375994525c56a9499a5e9bacd17352960df97ace2f8daa7d6c56a24629aea52be97a6eb316a56b3e6aa9))))))
(br 107 (k 2 2 0x167176bf) (br 112 (k 5 10 0xb34dc9ba6c4fcc759d9c7927e8698ea34ac4955a2ec5993ec72bd254ccdf6296abf) (br 142 (k 6 10 0xa5a6b3727eae9419a93f57723431a2638c75157d62d662a56f52e6f671a25498e4194bc18af31d5d2ed6659e66bf4ac5f859a6f355155a4692b4dd8adb) (br 177 (k 4 6 0xa5d0d67316a69b6a9acf2b) (br 182 (k 4 6 0x50c2fd8a56899324ad6e94b31) (k 7 15 0x2fe2c2cccf2ed5a469ba62a1c730bf152a336e7e6393f57553a59be9b12b2cece51931a5a946394386aba435b6959474dc9ad0e8aaf26e5997e23cbf37ca1a6e8a2fc9b4afa2de92b5155e5053337c9b9665fa564dcc766494dfd48b326c99afd2bcf85a94b31ca8a95bcbb37c3d912bfc5ae4ad95d36cae9be9fa6d2b15d4ca6692a466216656d152b5294526295c9486a6a95ad4d137d7377))))))))))
(br 156
(br 130 (k 8 15 0x53d4355c45cb331e27192eca6a32db4fc0dda5c5e265d9176dcdc7093da29594dd45a19170bf8bacc55a96c716662b6e273316914acf07d86b755b89976a5cbc26ea9d8d8652d5736e9e70833d8eacaba9eab6aba970d2af3719763a975389cac2acd7a7a8670a2663a8a2c654a268929b4f4f5859b8a7c5d5f56d5351d434fe3226b139993528b0d4fe5e4349923cbf14d576b2b92c62faceacb0ca9b8656fb18e89a869b8b931cbb2fdb618e5d95e5bae48f17661a9cdd2fe5636cbf374c79993f374c74ce5eff) (br 110 (k 7 13 0x45d334bcff13743a7a35e5e7fa6630e3e98bec0b786cbd3d2fd86436621865acf52f2fdff2b1a2958b6aac2b556c74acb333ca5a9eb7c5e6a594b54d46196b1733ebaaa82dceb7525f554d42748d5796e31caf55b14d10751142d1f70298ab2545434c532b586c4c68aba2a75d55626989af23) (br 98 (k 7 14 0x15e295954e8faa92266d8b4d9df6a98b38bb4446e14635456f53a1c25d1055a2dea2d06da0bbc4d66708baad23585becd42748d9ad548ba628f95285861b6d4b5566b4d25685a3e47d2bad91350cfb42d374aed21874750c85cdd2f4ac6dc5e624c42fd1b2ba68fb0bf98a570b9f8af18698da4bee959128a3a932b559c3523) (br 82 (k 3 6 0x33a32986449029d) (k 8 15 0x2fcb31b425cb38fa5f4534a5ca15352269f8b330c5fc4e3f5518e9f96e5f994689722ed2f2bd3716e5ccc68a12f453a895a8e85a3f4d56d3f9a86bc7d13aaa345490a3288bc4cda4fcb34e89fae51a23e9a8b333e5e98c4cbb15f97859a7f2f9a94398bec899fe6b857ae4d72ce629ac2c978af266262ed3f5fcae1a56cb3614cf26a297352dd3189a862c7314d6170da2a46b52628b85ba16510f457a3465a2b2a2357d9a99523f856342e6f2a0cd495a6b5d5945d8cf9ad156aad25e57e6232a46ad6573d)))))
(br 153
(br 110
(br 154 (br 142 (k 4 5 0x3456f2e2afb1c8594661abeff) (br 107 (k 3 6 0x899768fa54b311f17) (k 7 15 0x6483150264a748d2b6da18eaf2a8bf2dcb32b55d348288d6c758462dbd4a31cb3315231354c54d4d8f91fb784ba248bdecb58996fa7b0c3ecaf50d8e52d056296e5f986858c518ac74acb694ad189847b0cbf44ca33ee3e52cd13ee5eff))) (k 8 14 0x654566562553a4c50aa5b144ad3f54c6bd455f05fcadfe6bc2d2b752a229e85a55d1bae144adfe61b44655194a9192deea226b734a8d52951294b75acf4a8a3235c952470a35c6bc643a8ca68992b7ba9315450b5ad7445cd131d2f4ad4f618aea573d11963aba9bd04a7abb51898a198a899f69ecad532267db453f7fc142b442ecea53158e10b5298ac759815f1362b1c4f627371164fbfe56565415342dc554654b75216a0ad5a31d))
(br 130
(br 89 (k 7 14 0x314b729a9b94d50d5d2deb29eadac313a3e96a47d3512a9e93b192dd722a4b75289d2a55f451128c97e9f88ca756d1f45d916adcf62ee12faa2a7b2f11f70cac232a6a5eb92968a26ec52e4bf70bec464bf2252b4e88fae55131c3edf545ae8c55f5451f6da4bd5f2bf776167b13) (br 95 (k 5 8 0x4f47fd45751594eada46a7a8907b9595161d752763e8bd34a79c33f) (k 8 15 0x54b84af256ff1524c94ac317689adc52ad42753d27b1727b2b31d2ec282bd756d4f72b49517a68bad345daeb5b4493d1f454a2ea2d35751f69d528465f65d9fe8ba5692d748bd353d9fae4578af172c77d9465dc5cd6e262e4af3fdb64d51929aa50b74b94645a3586d12329fad2aca4a14aadad2ac96956e82929b47db68274c37fcac5cb6c7faec7f92b70972fb04ee0559506562bda3a50c3959766d891254e17dda55149517a68ada4aaca75691f4302a8cd5533463e8bd36fac5)))
(br 98
(br 142 (k 7 14 0x262db4d53f18e9a976a582acbe5fcfc6197255a7e4eacd316dc7cb4a7f2f03a95698b6cbf7fcac5994553d4d5f843b46b225d312cdb661caf4d6970b09ad16b6159505b6974aed2282d12a32b37aadb0b3559856e8ad14ad35528db98c4c6d8c2d6525535519f9a323) (br 146 (k 5 9 0x256689936d4fd3528aa7ada9d26aad15936da2be9924aa6b4d) (br 145 (k 0 0 0x0) (br 166 (k 5 7 0xdb5f54b5d45fa866b95952cbf1727fa7edb8fa6345) (k 7 15 0x15b5158571177234a54ff3b816d5bd048acd7e8c9a214519528d146a6a2266db44bb0ba3aaa42eeb5c0ae3356f55b4517e54a6a0ba3aaa4429925acd55b9507fad66b85070d44da5477ac289d59b022a2ded6d8518f691374bcaddead2c2ace8a236637d2325492a689535c41a5a3694c6fa2d51915b369677d9add444cdadeb0a5994abab02282a99a29ad6c52967850db8bddd69a2a636d)))))
(br 142 (br 90 (k 6 9 0x27d0b24685cfc9ea4a8591f4bd0b9facc5c854a9cbf7f8a99bcac15713ada7e518a95993f85a46d1) (br 82 (k 6 12 0xb30a2b908cd153d899fe91a16d1246979fe1195995a68cdd3153d4385cfc2ad5f898c37f91352e1735216a58b93462630ca8c4e7b2b) (k 8 15 0x4fd2b0cad1114550ff9f8ffad9662cf4a2acd4ae9a28ca169581aacc7fd6c7fcfe6a9d08cacd3f5346a9e843a9adb3447fa26adcd55a2ba9fab4d192885cfc56d34aa4fccb45172688e24fe6a4668a2e64a328ff2dcbf38454ae55a7516e15a4bb6cb33468a929f43fd7e21c753857264863966caa575d08ab88e3850752cce1a2aa45c9926d0ff9f96735569ae8505692edb27cd1a284ea8b5b11f6da16afcfe6a8d))) (br 90 (br 154 (k 7 15 0x2747094e458a74ea5c4e89d4bdf44a8de8a2b94ba34176b9385512c2a8d16b6ad08b952b93852f3d176152b93852e6d2ea27ab94ba8b850a895e4eaeab9ada2435d7270a8a928e14953a226b9302e19e95ab312f7d8d78f9fe85cfc2a517302e12de7a4f51aa5) (k 4 8 0xe142c385437da465bcfcd11c2a79872b)) (k 5 10 0x4acd15347d1f695cf4a29195f5595c8ae9b657c2d434fe62232b93246570ab4a294a9d))))))
(br 149 (k 5 12 0x4c442d5f5354b4bec70d25e2fcdb41c74b1cf4b19b67ddcd252626ea3eb3) (br 133 (k 6 11 0x434b5384a50fb52d67314bf86cc4a797e8fb744355d98cd49a9bb19262b3831f06a364ca5d8e3f1d) (k 6 15 0x47d054bc2cca3708c9d155e5c8bb54ca37fab26e8c5414e13763e3766e24ca347d3d4be3214b4528aaf5de4a1525a8b59ac353d494a526add98bed17))))))))))
  · exact (br 86
(br 150
(br 125 (k 6 13 0x1350bb314a95eaca424a1bfe6a938bd4d5c3191a259c8c2b66ecd66693c4c4ba964d4b35dc7c629279a85caf6ca48d3f33d1a4c85959d33ec2752c2c5514b0cd5c30d) (br 137 (br 109 (k 5 9 0x56c4554e68dbc5e9662b763578cf5715e8b22b331925cc3c4ba72549418aa46c7) (k 7 15 0x772fc18d8e6b0876396f6797e3b12c87946474518c72743d9e19e635788aa65414d44ba2b093458e9b4ec18d5e538ee4ed467b15e14a64c545ea5d8e17e68c5523224a531d468b133426de43e6ab3a765aea626b09314d12d61a4d53b4368a1ac689329b22d8e21a84abd57212c79b93ab3191599a2212c92661a931a2869354561e344bd28e4e3449922d8e16fadb426ecd4c745666ab)) (k 7 12 0x63972424e167d671f17eff06b5d86b172bb538bb1ad7e2fd5b2ecc7275164990d31cff18ea4b46a9d3c3fcb95d99e53d8f1f2753643486cd45ea6a63c9d632fadac74424ea9398ae1275672310d2cd773b266a78a5c7d19232974349bc54a1cfdfe0976393b1d91a1edb)))
(br 138
(br 109 (k 7 12 0xb34ad1f11f4dcec9aa823148d529373109b55a8a2ee6e63c7422ec638a6e5988b25c435e9336497e50462a653363c4c998c3aa6a75d92e8798e31cbb51a7eff1662665da34c95066a2ecc7346da0d186c4d0f31ebe918afa83134ee32af) (k 8 15 0x49e1a5497a52d4c8ea8cb311d4263e7f98e5f91f22eab31d912a69ac9d0f59ccc24d5331c8698ec8ace2e4c61e4ed1d26d572b0c715ebf13f4d8d64354e5faedfe14e5f93650cd541466122ec62b1e3a938295618cb1c56d3763cd591055d4b5c6b6c92866ac8c35270a9644c549d8f1d59c8cad9429d90f132265a2a09414d612c721e84946a71633250f958c963abd362bca33d8629a2af21a5a9a2a30871c4639a8bd21a8718cbd98aa0a6536c72fd162a50d19e86b452616ac92f51d1353450d579353450d51867cd47118d193158e998fc86e4463aa686c3d662cd0f28d332f4c70b53161e9998e8b1a286c2557130c526c68a8cbb10e4aafc5fa3e8a2ecbfa9ac2344c528cbf23e6e4d42f51a872949b1352f54ac555864c4c648bd2366b0908d9acc61a226a796d98dd45b536504a19ac258f03))
(br 142
(br 147 (k 5 8 0x48cab4ec2ed3b2ad7f0350c5fa3c56d7b4d66650e06276464f55151722b3) (br 132 (k 6 12 0x2cd77173fc7f9724d569535492d61a2ecbf639a24349ab1c9d59c8d3b13553ae631d354d8a2cfe8659d6627e59cd57f03) (br 159 (k 5 10 0xbf5cd231369597e2be9adcd69a29454e89aa9c990fab53461a4d49b5cc0cff) (k 8 15 0x55c5cbd29ec713a5597a45d7b59d8e64d5b9aacc5c98ea294f4ee3edb0bed44a95bd81ad8c72adba31ed3131456d889ae6bcd6d819abfc2cd8e5a5727fc8c6e859b3cdb2f4c52fd1e344599a287314a53845aa6c52af55653c6dc4c628fe7d156871a29b6394953455e6aafa869ea9b752639929a5aa7aa4da4a4ad2a6d2c5997957e9a67d161a21535514b51355d55198a46b49e57227aa4c8c5458a4295fa2d353b03))))
(br 134
(br 156 (k 5 11 0x16a50a8a5c87da074d56d3f468d33513f9ad6462aeaa2a9a9929a3a90a4fe6abd) (br 132 (k 7 13 0x11a3c93abad35494c45349958549386ea7521417a5bd923f1923cafaa750cd2a9257a364687a2e2b6af95ba1aa69eab3632a6a4c9e2735085899f681d146866244881937355153d648bacd56951561524ea56532b5) (br 143 (k 0 0 0x0) (br 147 (k 6 11 0x192c6b03656948bb148bd244cad42f4a7b24e15a6ca428c95acf4276b37d969ac859bed0370d14899132ed4b3ec68c8c7e3ed3f5159946a1f35) (k 7 15 0x15789cc41234f54e6a70c8d612473d22667d2458dc29dd3464ac2a6a93691929d8c9988559774970ac2ac868a2ebd3267a58c6d917b1cc4a9a86a4c8cb355e6a13b81a9d17a6c3c386565ca7645cb53456b87d2c919669d8b1b84b94ee073f0c933dc25c89b2d54f4d62745)))))
(br 98 (br 166 (k 4 8 0x3fd31059cd4e18fa729f89aa94a93460745) (k 6 15 0x4e527344a92631f19295a326da8681a1e938529c3174ac21c9b2d4e15598e7fc3d2747e622de4ec4ce13fc89a333952c7da7327ad8fb3fd274667e14a5eb1d372758d4e64735)) (br 94 (br 154 (br 143 (k 3 5 0x7f94a7097333) (k 7 15 0x1034cc9899e18e55d6e669cc4c8195b4c627093fc2ac9b23e26999f65dc9d2b085694dd606669fa731914349e066d90933cdd89c3c84a1e899094e5755c8a7cc54363c8c44d03b7ac2938e149d5649caeb32121bb032be2695a32aba9737)) (k 7 14 0x2639522621f4d55ac24652763a6e7f881e34a54e448d8e7fe94232951974a251fe84844c647f52a172b3d32a1558d03f9a441264b92a8daa59e8eb7d09ca14b09567fe967b6d2627f90310a95ce53f45c504c938627092127fc3e7b75063a62579ff0f2328793268a2f3921e57ac7274fe7b65)) (br 110 (k 7 15 0x46549a69592145997642d3571ca94d505a2324a4d34d1be8d1b6a945290a6488ca94993fc8cd24d12a69b751a54e4d15d48552a826490fa6d94b52069d95e40e2695a7245cd152612425398f91793d147f92649cffb68d29884da8687b1ca2aed4a40d2743d922ecc93451b35) (k 6 11 0x15eb9156d12fc40c91ccd722f93621cab7f95e8d17e8488fa46b944d09469fe5d0cf2fcb3438b355b849f91e9b93ac9))))))))
(br 81
(br 129
(br 138 (k 7 13 0x16d3448e8a59a8a72cdc2192b5296da8b0c97089a93645a9c672fcd15e8acded1d4c48ecd49adb4796e94b7526eb0aa62cd4f349a229d372e69baccbf9a8b52051d16b35346da1375e99e5d986a71614357ab3295c3091365b4abb397f3f) (br 110 (k 7 15 0x2d5652946492754454a4f45a0a629c97a137412948d2a2bd9e8bd1ec6193a5aaac5ebec9b9ac4d4d24e9c97a27f279aa9b0d085295556259226ca92347555454aa2a5a688498654dd452d35555e87da6ea2b0d3118699c9e6b211379aaa22a7519884ebed4f176bf938a8d3613231361d45517e852d4baa7f554d61a6844f3468a2fd6744d8e2fd4344d571d) (br 134 (k 7 13 0xc924433cab550cf409326519e55d4b4fe4630ca92e64261c4ccfcc34264e951394092252d3f485450f52a7517211755172329d4955e9f4708754fc32a6b0922d7a85142689351d5bd1a250a1545848f233d162fe7e8d1562cc8d8e8cf2fc8d3a93126a98c253f22d7a2fcbd4c8a72249516653a6cc364ad44aa6a5ece152d2117f27918bf9f8aa96abd265669d) (br 142 (k 5 9 0xab0d1a28b317f3f4257255ad48d27e14f4da96bf91a2609baa96abd59a744d864aa52726d66a5) (br 162 (k 0 0 0x0) (br 166 (k 3 4 0x9d31c9ac5d21) (br 170 (k 5 15 0x1614f5412669e9ca63515d646bd15991a753f0999329fc8d7b2715122d7a5293b21) (k 6 11 0x988f64b8b9585662fcb367a7ebd17aa50a8c8c24a766722d3f5ea4e27e67b4a145669baf61208b98af5bd5a6273d05e96652cd470ab375919235d67e9d))))))))
(br 109
(br 138 (k 4 6 0x1372347c3fece8b8bb8fa9c8fa2eb3) (k 7 15 0x23cb30d1478a95994d4ed36a5234528a7c8eea48d1747cb34fcff4c66a48d39464ff45eca235193243e92b2da692d29eaca63233fc919669da631faa9239e9234dc99a131f262ff8eaf429663ac7435b6ca29663ac7432156dba853c8cb355cff3ee6a192b1c8cb3968974d52d2cd31a2891a62bd24698a36424d6730d))
(br 125
(br 110 (k 7 14 0x1665796a1dd862b2a5688812ad375ec842753790c8c59485292b55554528b3593a722ea54af4c99089aaf5714ec5e9d45a9529996c342cca2a4ebb90a7299c144b539869515d5454b5399ac4c68a6b1f) (br 130 (k 6 11 0x15b2cd1927e2c29ccfcbeda55b86c9c4cd3943527ad90db4c4c9f859a6459abe4f170adcce6a8bc7c2e493afcbd9f91217b3f4b94d528af49d6721) (br 134 (k 7 15 0x135386475726b3f5154b0c9192995a85e91a70e56b227ad2a548d1d6ca42949aa8af56c50cfca3976b39a85a97a712ca992166225d315a68b27045af662286bd9f9662ab23144894c454acd9212a9b27f43a6c845856a5d561625695f57a2d228af6ca4fd5b46965254b55f532312b2a6abd235c32d11a0eb3f25cb39aa9b39) (br 150 (k 5 10 0x16652ae255cd49938491a3e525658c8a55a523536f6346ce47d235366a2774d48e424667ebd) (br 162 (k 0 0 0x0) (br 166 (k 4 8 0x4d54b0ff546aea59772147c8fa7b33) (k 6 15 0x5256745d3f119a4a7e98c2498a7e13349dfe5ca6f232c29bd6c465ff3f2969fcc57a1613fd7b3f1febe973312c2b3b69094c53f9e893a73231ff3f22449d4b5eacd3a11e4a9a24daf53d2354b35)))))))
(br 137
(br 147
(br 77 (k 6 13 0xa51a2cd95c12a4696ac94161a1535fa8659c34735457a43475545710fca121abf6395168a642e4cf3190d599356395168abc14b2d545554f57a8685aafcd14b73749) (br 85 (k 6 14 0x10d524266b18fc739aa1aa4b1c4cd4c68e3c4ea1a5ec5c23d0e4e89da394ac7f2c15b999dcc79aa2e86857a9dac2f4bf264d1a98d12fd8f8b) (br 61 (k 6 11 0x10d5f8eb7b63c15e1a771724e95b86acc59942a8aa41dd19599ba5faa2bd21a5eb36436b7170b586a8a4e94a2fd7b49) (br 37 (k 4 6 0x68e2c86923494cc525866798e33d666b) (k 7 15 0xaf4cd6663cd50d18f4920b17292b7d4c43549639058b87735d576ddaf5fc9aa932359aa617a9922eaf0d79aa2f33b59ac9997f5ceb7cb14963aa68b8bd2e4d79b1ae4782c9a29998f3543463a1b492124c9a353ade2c4eafa4548ba6a2ce937dad89c93961d6f2654d574654f272a4d6cea274b361d437b)))))
(br 153 (k 7 13 0x2ac8b1055651d2f6e28ab44aa91617a639669712d5cac263aa49eab2aadbcb0ce6b623b474f545564cdd3c584ab31ca19ea9e9cd6e2a20a2bd7a6b1fe7b272338a51d551968c75793aab6ecd418f05ad8275665fd6d7a0d1ceaea9cc16d3490b7cd49eaa2a0c151dad89d234a2c76d317) (br 132 (k 6 12 0x5d66aa29ba9ea15573262ac9bb1a5c86867af66b811195e8bd3861a625a15d66a14b3568c54c0a2aaf096d6cab4bb021377b5b5194d62ac7) (br 138 (k 7 13 0x2c2b3a7aacab7354642f5165ad9b56d6653d6b29ebdc78a0a9f35b8ace2d4b32848b62caba981248b2c94f3513653db51968d8c5e9a2344a74dab645dec4ed7a5b4a93861a4dca915340a6c91c35a3572b6b588fa6d5bbd9562f5161aeae1d48b59d6f2fb9f55e5a4d55ec7) (k 8 15 0x16722cadd5d9f61d3b31c548e64d5671170d1925f9a26115673b195eabe94a9a76545a959d3b6e86897ebade49958463b1ea9daeb6584b0d555350d3d918d1586d36f116c7ace53e1a149556eac49336f57af653d49346af930b333ca59aa7a6e93586a0a2ac5e8adad566539173526a9eb4455ab76717b82ab233cdd9aadb0d26317b194941517436ae2f43466add1530d63ce4c9993b796f5798e0dd9ad8d6d152c79c886a72ddaba6345)))))
(br 145
(br 90 (k 7 15 0x109474b94dc9d9a89e93b3550eceb31374566aa927298a7a22a84d4c9d3fd379a8a9a9c3dafcb3b3af484acaaaa7a8ea6f4923a1ae84a4f613fe2b3f1716b4874e97a2e65a4d4bd4b5ba22cbf26c7fa6f4f8e94f4de2b21212a7a625f64e22cbd1432f64e81236b210b274263a49d9233b094fd154b493a7e8aa5b890c92f6129fdd484a2a8522a96d866b0d23a425399b8bd2351d86972d1) (br 134 (k 7 13 0xff2e54335c33e6b4f264c926ae10b94a90a54d574b4a7d2e6a2969aa548570898a5a64f4a9ad2cc7a1c2450ce14d6133f27a254dd15ebd2e2a13466a4f44a9ba44cd4d1c48a126450a54751f48517ebd708bcb8442a6b4f54c544def629e9521555a1c84b987e8498631d8fa78b9ad95521509596861769912ac92e49d6b94322a2f66b09599a327) (br 138 (k 6 12 0xc73fcb7cdc9f9a33d5f47d1932d23a288ea64932dd12a459529fa343850949ca7a1293d4caca4f7d24e8edbd0242519384af9b91f26c45936bf7f89b23ebf63af4102e126b1d49d663fdaea5) (br 110 (k 6 11 0x13949c2cd4353cbf639fe7b2429fa5a9c92784a6ccb91da1a9e8fd2c4b5394c5274258ea993a9bd6c4851f426a62cd4329e9b2fd8e4266ebb) (br 94 (br 158 (k 2 3 0x1274e52d) (k 7 15 0x5cc24d1a0a324cd3f49d2d388a19672147ec24cd8d4291f5267335166b197e54a9e7084aa9c9b9723550d31212b32631f9add457a969fa4ea4831d330996a728cd942c23473adb90a9cc84a78b259ab7335251f9ad541774384aaaa79c253cd14ccb32fb092929cc651f9ad34688855c8a7a32a72cebf7f98e4866f1d)) (k 5 10 0xc32e4c72cc4ca9a9ab4426c5d6395e5c8b3a3ec72e5666ba6ea514a8d))))))
(br 89 (k 7 12 0x13d2fd1950c45612b5a822e573bfa86679ae374855fc9c8a9214d549b988aa0b352ab5352591ad9214f5495168618ea2c754d254adaea9f93f9aa9a8eaf426b27ada870515331eb6b9acf158bccc4553226d0986a924563a5c88497245ab76317645a968713ad72323751d54cee671f) (br 153 (br 147 (k 5 7 0xdd53c6eaec8a8a96eb5d4306b1bad7ad94ba78dda1a768f) (k 7 15 0x55cafadace5da7ebf29c476b6a6a7e56d732ee2ad712a56d215a97a2d4a129cd74b89a8df054769a1dc46a3c3bb5d4a11a9cd449cad7354644794e63d0dba14153d5331eb6b5cd445a5aa92a663c662a1155a90a529ba4aa9b3514a849732122b171ba5c97ec70ee53af5771f0e23191a6b8a75485edecc7526e629cbf4fc5492ad75da86ff)) (k 7 13 0xb3a3b1f23f53524a94fc58d212567ea9ab6a18a95ad416bc9c414a5254d654a871709fbfd1753936bd10d45963a9ace1c28c9ac566c6a5dcc6bd6e2e9694b4ecbb4c44ba6252c24c721a31d536e99e5151d84c7c3b90d53ca69dc63a59763758ea9cb6861bd535fc8a9ba67ab6bf23c8ea92d7156b594fa58dd294cf9dac209238d243199e63c74994d91d265313b8dd6bd0e4e47d1949dfec3))))))))
(br 66
(br 76
(br 109 (k 5 7 0x9b2a56d234918a92362abd1fe89b1450dfe89a130d) (br 89 (k 7 14 0xd131c5daae9fa863390d8185d9a30d87895c3c33aed03399563750d4151d63a6c1cc436e93a5aa1a18e5fc4e0a4844ec0c5fcce3aa91564e96a595055c509868c72763a2f42f90ebb2266bb3c3bafea8b1c9d3991d17a8e93a731284e95663cf5454844ec750d416864151587c9c4ed364364e436262ad0d49d512763ac5) (br 125 (k 6 12 0x539575953446b3c9d19e46ad4d12b298aaa4cd279e88da6af4536429c890a833f25e8aaab145358a6897a64b744fd4d5d96a5e9a305) (br 85 (br 93 (k 2 3 0x99b5ca7) (br 90 (k 0 0 0x0) (br 103 (k 0 0 0x0) (k 5 15 0x1a41ba4a98b5963c8151e0687a6c899cc2a60691294d71424d88ac4d7e998bf27606c7)))) (k 7 14 0x9b07f2f49134536a733cb510d514c7204c924d36bf09b5fa2c2566b509124a90d2d5050bd288bec54d886ad43861a8eb15050ff4588a369528d5f8386068bd5c9717a4092a5554443606a1a66919ff3f17a4ac244a91a795388ba9f5350c4f61a8ec8d336baec1035e9a29b33c974cd4e13703275335f9ae294731e49d6391713)))))
(k 8 15 0x43c8b2424c61e2767331c52a128b43c23b175ed534d4c7ad97f2799acc99a1e1415998f0f958e69d8d61f481295160934254187a4eb333cc74d993125a9285511e45a94e5ea130f22c5eccd571318e5f82a54b3b4ad66102bf31d360b329d7a679425fc245398b5112a790c2675583857a62a9cab14a70b3c55afd170321a2ccab4b8fe227355554d514a69c30d3760615f5e992b317aab262adafe4e4d5695354524305192dd99bec4b8549565392eadaf512344c73254a344a529e2a31515434999cc4da5d66db))
(br 61
(br 76
(br 99
(k 6 9 0x819b69b47c26d866da3cbb13a529279997618b6710e7747e460ee23d0d7f18b67818954845195acc2552b599765e9b6bf)
(br 127
(k 6 15 0xbf2ec8b09513c7722d861f6af49d7e17f2762831c8c8b5dc345fa1e48d77670d726e469d9317dc845dcfc48d6390a7e87cac2a5864d9ae5395e5fb444c53f44d156285f9768d254c550e1adb)
(br 85
(k 7 12 0x619a25f9769517e5992add176b521abeadaa69bac50dd2ed6a0ca2d1349fcb4dd6286eb14b54153a315051352d3752a810d7628da4e8c335caf5a92a2d4c512a26d6a62d6457d35051cd1c2549d1ae5dad4c5456b2455053169a1509d3752d628c529d666b95e5a84eb149b68976a5)
(br 134
(br 109 (k 4 10 0x50e46989951517e5dd14751769527459936c5) (br 93 (k 6 12 0x24e8f9c229d8ab31cc3594e384c559ab627a3ea7c8cc312347d174fd4e28b0945d67431c32b14e4256703) (br 129 (k 5 11 0x2a4a10c5344ae21c36498d6b326c970e1599a250b3c3590e4a8f2a7) (k 8 15 0x17a5fc9ca9384c515e8b8508ef439394b5cca19a254a96b335e1ec30a18e7271af0f61a4c8fa2c618fe9b057d2c974e4a6a7a9cc3d872b02bd4b40d6493a1e8fdf493dacc961cec5994e6b8829929e99e9b2355e3f9261529cc3d864592e0eea19362249b3990987acc9718a5fa0a9309d43ca1426f64d83bb5b0e4f1312d2de4bc85395788babc8ba5853acc6350d239f8a9284af2fc2da9630cc506d4739ace4efb))))
(br 78 (k 5 10 0xd10d161af4a91aeaf226a7112958829c482c9d7aa29a262acc6297a4b91d2cd4f0318adb) (br 162 (k 7 15 0x40c4a9a3154c4cf15edd1166de2c6d9a25492a45a3c45936819665d9b61f1ba18b0322caf478b42a5866b94e6797e579663b27a96a3a5aa0a325ba6d924459524d96681976572568ba065853d26c28cad662ecc6459b67303eace3a9e92a8296a15e7d2e2acc762a6790349dba81) (br 71 (br 190 (k 5 11 0x45d1f43c8fa1f3322c9326c90a2efb2628e91d8bc4c4d9a2b0c0c2a62a9698adb) (br 197 (k 5 10 0x22e8fb0c8b24c9b22efb11d8bc4d2b11a4a98adb) (k 7 15 0x4cc9ed0c9b22efb19e98a2f131a24d99e53c0c8aa5a62b6cad95b96aaad0a9a26cbf3462a24f156288ac5cfb44d036e92b4860b611f68993d346066d92d68489a06dd534c541462c56c3c30d14862a679ba50c9b3ed1319f0336edfb515b4eca532586459264d9177d9054751789a564f51d819154b4c56de9c8fa2e2ce66459264d9177d90547517456269584f819154b5b799))) (k 6 11 0x1278aaf49512796b1496ad44a852af56b3d12d43e7e95a268ac1454a2e95a06279a28aaaa82a5add))))))))
(br 129
(k 7 15 0x4a9663753a1f695d34354e51552b0ca908e94add2cd8653ad429cdd3456a2d49125566cf19e2d4912a4aa29cab2949b136b384868a7a9adbd61a88a7244d14588ed353abd06b4ad1361889b0d366d88b67d2b3456f5854e22d66c51a22949d2f4c5ba93d2776233c9233d69c4a72b0ae4529525cace9589b4ad66c7)
(br 125
(k 6 11 0x1132568ca5a4661290abc8b186679525c92d5eb06242b336d2b14d9cc5d5e425174b0d72acbf8b8ab2fcc63b85724c7359c9c26aaad6d3d5ea0a90ad2a69bb33)
(br 109 (k 6 15 0x5f8b330ce622c93278b7331fc529424d9a264952226a73449b5ea5c4cd151392a6b64ba2a98c4d2b5e9174e917528a57fabc5495e3157b1cd365fb1c5ea2b0f) (br 137 (br 149 (k 3 3 0xaf5449aa2b0f) (br 139 (k 5 7 0x1319cabc66d5e399614bccc16d3333d56598af2ad8727) (br 134 (k 5 8 0x3364e6f622ca7b1abc3b9665597b2bc7f2ad6b61c9c4dac230e7b0f) (br 179 (k 4 9 0x45af4a924c2bc8b43d578cacc775854f) (k 7 15 0x3794e54ded8f1dc54a2c2b73564d714ed7b26d5e14eaf426c6ab833ce735939356dca92bd632fcc555d162e61eb312743d663b9612633d5fc7745855936af22f1e2bccf43d1515eb322c9bbd88a99e491564e9c46ed86e2bd))))) (br 153 (k 7 15 0x12ea5b6f432fc586b69dc7cff49c8b9cc5c95ec714da1c3c2a686ad8562d98e2b6a5c253b8789ad6cbf9396f67cc716e3eb315b5994e18a8ca94a12fcb533e63ace3e879fe8b1662d94e5facea78e62ce1e7fa4c3bace8b95e7fa4e26ab1c7d473fd1687887a2d66ab) (k 7 14 0x10f0af5aca6decbdc5e1e6386e94a67ded6b938a19170f0cfa18976bc9d1f9d82bcc75264f43ad8af43d2722e93a1e243175794f1b4e621257a5a87b454f2790f63867a5cef43a5857af7152968b55cc722a9c98f1f3fc2f69a98868c356131e2b0f95b0c1ce4e2798e458a3b06539265798f4387a3e1270f47e56b3)))))))
(br 56
(br 76
(br 130 (k 6 12 0xbf18e8f8dea3a56b30912bd0f599ae8b24c9b099a4eb325eb617b39545ba2f4d14ae2b130b33758a578b35f8dd5ebec1cc935992e6e887afe3ba7a7ddf69a53489375fec3) (br 110 (br 85 (k 6 13 0x1514b5094c45a98a4e8b513ac531e1a435550e8b50948a24f152d4da31caf4a9a3591fe22b75676b37128e499093322e923274e515acd94869526292b4d) (k 7 15 0xbd284b52fc45d6a959365093ac309d61c0c5a98a6497a54bec2d6a24d8c76285a98a8ad853d1dc9b4ace618ac712a5a98a9183a368ba549cc9d129612773d34481a6d2ba18b0cec5b4f4d11dc5aa6d2b87acc5358e4e98a6194212a8a98b0f5997e93)) (br 98 (k 7 14 0x297315853f49d5927e59c845955191ab69f9034fe631d0b3acce42077524246e949d4e61b4d1034fe9644cde8fd54122bd91a3a709213851d43e9a27693d84d12fd662fcdb9fcb495a968f98e31cd12a4b3a6895e3486a436131e7e98d142cd769da562ccbf31d164985998ee124d1d81a266d834b855715) (br 78 (k 5 10 0xac9c2a68cb0d29b2d11f53586498bf599571d0b38e9c27527f45166167236197eb5) (br 94 (k 7 14 0x2b6a6a7e91c345c539cab12a6cb49bc746f58d4e491e961a27ea79e93f969948ea5a44cb6c351d4b6ab7521a81a7e968814dc1ad3661a2693c352d4756649d3924f1d4b5ae4b48d5fad452d3f40d27ac8d23ea625d5a5234c92d4559ea9a167951f48996a543257b166b54d91a176819b6a7549132ee4f15) (k 7 15 0x6d1a3451d45dc540dae12a5664d97e2ec4ae8a9b956b326c90a2e9fb5c9b9febf8e91a1c28eacd3f4865a28450b0c8923caf2ac98a465dacc8ea4689b5ccf0cddf51d1d415599aec986ad47d189ac9c2384a9a694d5f4ba284e13e8c946849d5e3fb0ca919e458f250acc1b4f23291a30d09a18a193952bb08b5989b49d7651552c909b4ad66c7868b0c24a95154d9688d2b23688ad6595be91b0d4b56a95))))))
(br 109 (k 6 13 0x22a5494e4d9662ccaa2ccea32af4a10b35ea544b94255966c517a4a92686a3a0e6bd475664b865155129d) (br 125 (k 6 13 0x813245d4f49899e8d9a9c2b526aa6cb46196a9d206579315a64e49e7a998b35a54d96af46195e6b99e4692d4cc96a667fabd7a64b7455c59c9d8656cdd5e8b356d4d5f99f05) (br 129 (k 6 10 0x3149d0875a93a750c35a8fa6292a811425aa3422d566396a539522d4c72acb34d93abd13a508ab1ccc32cd8a6399ee1) (k 8 15 0x10f54c9322e8493b2acbf93a3e475454ed2143e56b30af2d4a129cd615f4b31c97ad8762123ca5c4b99c5e9fc358feaf5587f31d3628659aac578c54b98f5b0ec449663feb68b14335d1f6e8ab449ae6620559324326861375b1cd665f9af27192539670f0c94b89e25ce63fc7e764848ca42af55cc712e5987fb14bd98c3e56c30960a715d5e48af4cf2d90f31cc3958a129cd62f48733ce616ac931505274bd272448a1274d73152e30b0d1617eb51665097e5eb0d094d92b4752630d0902b61c9d0f1526297aa4ccd5713)))))
(br 51
(br 76
(br 109
(k 5 9 0x2fcd12cc5f967151565d9670d22e95a3e8985d1febd5b45e8ee7d2362a43d13968b32ee1ac5)
(br 93
(k 7 14 0x8b40cd69b045a7e9bcb54513f32a8a5a8f24ac35054dbec4d92e2f85f8f88ba1b4d22f3f7db1413662953214251749df653c8b98d4330e764fe664f4939c30d91b5c82a2a4f491a4f15a991d2c29e9f68ba5673a28fb48d0350e6e2469ea067da6d6d2467d96da1895c8c9ca93841e48b4d90ec5869053158eb30a924e9586a3a828630cc4314d330e140a6eb31fd6a24e8eacd8abf)
(br 89
(br 135 (k 6 13 0x48d1310c6b24e1a6391e9b28689aac2ae6644c6b22c9b91d6c154d6558c65498a56d373b1263599f2b) (br 161 (k 6 15 0x4cd3f31c21b274feb66b24e4b98e9f8c581aac30c572ac5f938e690a3e9195e9fa069b0cf93a2681ced2b) (br 31 (k 6 12 0x1051d49d2d49515e99a0a52a3a4e8bf5ab847da562d9546317e688c33bb1457864c4c6330c8ea1a6ec8d8e10d47819569b) (br 18 (k 5 8 0x374732ac93a0640cc72ace69b24e6398c8fa261dd614ace6c512d40b82cca923692ae1) (br 5 (k 5 8 0x2d4638ee959cc5798e81a6c6320a8e96ae12067d8eec5) (br 57 (k 6 15 0x384c51f72717a82a2a148fa6e91562d847d8fbb08565851655e5c49e76359562f0b5275c2318c754cf417afb1399e3589d558c6771c231a2491a76a98af899168192340d8e9b306a385e35a3f2b) (k 6 11 0x103095415ba5aaa47d98e81a26c511348d8e2a55e314bd81a6c374c54b4c9ab27093d64c35f63ec5b9d8d63746292b0d4d83c8e5412455727)))))))
(br 85 (k 7 14 0xdd2749b93f9592145df689a3e40c952a47f4db143758689b5c4693a22b6126d1f62b44af1ba9593343d2b2573f629364aad4375865ab3c09d61923034cd3f2e93f4ae8e33d027fafc4a877628411e4954d97ec7) (br 129 (k 5 12 0x1f645b14554252726d4a26d52c308b18c9523d524d942bf1362856b16d26c7) (k 7 15 0x11393a1e578af434bf18cbd2a67624e579aeb6638bf1ae5644cbf2db0c2fca1424c761a2c629425f96a234b53255e2a4792447f1ae8b14a5eb1d869b15e4d85a98a6894a50952c32629b1864dabcbf938939f89726cbf45a66fb))))))
(br 156
(k 7 13 0x15b53c2cc8b9a9356390531e924ee2e08badcd55986c4c3070f618c733d2622c9747d0f598bd8b64595ea8c3d572b166526273318a9a91a4e89bc552745d0f5e9134ddba256bd18645cd61b030b3578fe4149aab30d939163766681bec2358a4e92b47d7a22ebd2061adb)
(br 166
(k 7 12 0x47c21f5b5997e9b863cce3edb1430971ce87179998e50d3336e1ec322e7f88a92ec35061f2b1569d9b614543d4ac3506561bac3186d12a4bd0e161b3c4db1e9e4250d4ae6e4ad15424aca766dc757f0325a3f9164352b45e0611a57992bd41666fb)
(br 176
(br 36 (k 6 11 0x4b5412de93cd50526a86a0a890ab999274851755d337d8ab898bd81b7444d3b9398e81b3c2cd8a5e936549134ad6b15) (br 46 (k 6 14 0x7da5705434b79524ce4f5b20a86e845998e399524311335e4e5f18a6d863314a9385663edae9717a25e0a8940c9398e81b3c7d9262a47f55a06dd29e59a26958bd6da0715) (k 8 15 0x17a93cd496b2aaaa8b6912bb4c14c543462a0ab4a1ba113b6190d898b32bd337da06dd1134ee4e63a06cf17e59a3e899b643e5681c548292d4d50d416b625c732a5272f8db4494141486a6a82d6d664153526b0dd0a0631d03678fb266ab24d036e9bf43c8b1d62a35186959f66d93509e93af50559887a66972a459a27272f92d414a2da54a4d50d448972a430d436adf699c9f5e22487a5c86c9ca9d0a061f689c9c9da1f6f2a5036e92722cc740d9e21e8fb6d1321f2b1524dc0e2a0d)))
(br 186 (br 46 (k 5 10 0x87a86c313345a1ea1acc25d0f99aac9998e87b6c87cacfb2b240a822cca95e9c28e93b03) (k 8 15 0x30c61aac45957131fe8fa1edb13d87a2b2b2ae45a66fb17a52a3a70c0c26cdb4ae1e63a062adba5bc36cc66293684a1e971b6a9ad91d9899e26c4a8f2ab2862a491135588cccd0f50d86544a951521959152a5b64cdf627463314a93860621231666972a46140c5595281b746ea3b3133c4489554943152483470a1226cfb2adba0c66293687a1297184a9ad99e476622a4a18a8c34ac5b13a8b11695acc959170310987aac99a06fb14a4eb6c6a21)) (br 46 (br 216 (k 6 10 0x1654750d4b431e5b6924e63a06cf0fb44e4e81a1e63b743166687d6cb4aca90a5aa0c545f9a2958a4ccd031928eb6cfbb78a52ac9d2d4d6315055c8b337531456439d) (br 226 (k 6 11 0x8b266ab22a8c97f130d155917031053764e458dd99a06fb18a8eb6ca2a2a90cac958c0d6d69456663f8db2ccdd8793b44cb4bee4e36d8e435152760789) (k 8 15 0x61a2c27a8caccbf47e66ab156458c78c97f130d155917030c31846f1f4d1506062ce1e90cac2fcb3938fe4590554d21998dd81bec295315592e4e966db23a49d0f82a1a1de5a2a705434639b686cb6d249cc740d9e4151d4d52723a86c249ea1b0fad8b34ed0324e81bedba294c925cd73748d31481af4bf1026e92a4698aab25aa92269ba56b58ae2456cbf23aa2acd1f9993d2fe261a2ab22e0617e59c9c8b40c6eccdf625d312cdb621b0f51515486564d496d454127a4365aa0da5a124e63a06cf23a4d64e84a1f5b0fb44e4e81a1e63b745a5819e903a0c5713d9))) (k 6 12 0x204a91f495274c512b47d7a649c30d414465f6899052d4c5476668790d476135b0a95e92a4688d255564ad6b1520663b3c61913599562ae064b50940df6dd)))))))
(br 46
(br 76
(br 109
(k 6 11 0xa90fa6896652ada46c544e85397ebb2ad1b0d17ab2845d4f4c47d909217f92b45a684eb0c693fe1ac5)
(br 93
(k 7 13 0x17aa72248d2d40b67f234a953a549391aa10872089a528fa869274a97ab30653fd6a35c694aafc1e96a4ed3340c59beca65472e5150547515329454569e1023e91a3ca9c9731d1f3ec639c28eace5635d7ec5)
(br 89 (k 7 11 0x9eccd3f344c722a82915187055291d2544d5a93144cd76e93aa9097ad8739d8973591340c47559f72713d2844d5a8fa8688aa2cb54352a294b54eb848187958d512747d8d6774ace64fc9d1dd2b4b98e21a8997a8eb2516c5) (br 85 (br 99 (k 4 6 0x9d254c50da3191639a84bf) (br 90 (k 1 1 0xc5) (k 6 15 0xee5490245b1495186dd2844ac6b3ed3744d8a1303cd353f3758a509d49108b43d8689b5c62a3e6eb444a9bacf24e24606bf))) (br 97 (br 99 (k 1 1 0xa1) (br 69 (k 4 6 0xb518a3149d5fb2499b5c91) (k 6 15 0x15252a5c9ba3e730a193a7facf0f4cd03538ee5f96d5b10f3fa066b079544931549d538c5284792752e5f83c93b0314e54c3c7635cac3ca124864e4f606fb))) (k 4 9 0x16c8b6394e6797e5aa4c6788b49c7f5f94efb))))))
(br 109 (k 6 15 0x3151d0bd474653154e6394255a5c89232c9952464c72a4ab8ea6a4d58aa50c5638c599a1e4bd6c314bf818bd3248d296129ca1f3118a689525598e5fc541f733398b62752eb3) (br 125 (k 6 11 0x242a2a7284890d84894f6dec32ac0e12369236b0d2e3fc9c2fcb3a5a268b226909ba9392f331352a57a4693a52898cd5455a9091e5bb03) (k 8 15 0x54af491344a1314bf17e13a6b8185fc0d0f95a4c2d4fe2f4c55266645853af4b53161e2fc68922679425c97f091a35117e8b1e60614a489730325c629425a922689730f95aac8798e25d5618e998c58795628c4d1643d27a590f0a5245164ba2644e1e93cce7612f3b16c3caac44dc28b819032066493c12e060dd5c9722a90b1c49c3e56b30ff49d0f1fcd1a194f818639544b8ec8e96a5ed447913581a746386e5609e3f98f2bb5ab60c5236faac99252a5c799d85a9cca7274296069696a4ea4e7f0611b45c9fd4a4eb1cd62740e5666b8c69718a4a8f24ead42756a8ca84225425a89743e322391d192690caa162a9452a265a97e7f45848c0c790bd2d4c67091a2198a3ca5c9588ba275117f091e6060f32b50d138794340d13939fc3155195a6a7f87f81a1e226c529a90a266399a2d56c3))))
(br 41
(br 76
(br 147
(k 7 14 0x5f9aec30ed5b24d3305b1fcbf35d8630ce73b18e286c71fd869da6c358e615154d4cd1524634dc4c4d9439dc0c6195e5f8971cc2559bec51ca53fd8637509899212cc737daac7d97e091a1966fb40e7e678c9314a598a2abb)
(br 112 (k 7 15 0xa52a59512a54d356d414284658a92a6d1d44554a7d2344567a46ad45269a3eada40b1459a7e63cb45598e3e8ab62c74176a1458a7548ee2bcc74fd0f117034a895368b33a8fa828a2c550f22a91cb58b0d) (br 98 (k 8 15 0x1d4612670544cbf21c7f9ae4ccdb3eeda4cd233ecdbd9923a1cfca6a8a40e3b510e69f8ab2cd2e3f859bed0f5d9135fd8f2d14aa29a24889a0e9594161a21a91934a5a6863dfc611de3a23c731b6ab2d51a2fcb326cfb31dba12aa51f691accfa790de5f91e3f98e30c39926bb186b31a8639769fa0b0d2f49fc752d3085db2e50c541bc875ea94b3a99f6550b348d368e92e4754a1f6b3438972ae2644dae8b) (br 161 (k 7 12 0x5496a3ec748d254549665a8b34a92d4dcc7b29534fd4140d21aa8ff4dcc7a68ff31e3abd17668855a5abb31cc94a84fccf53966955e8b319ea15ac34a5ac648d4b4ad8e9f84db0d2b44e1e998b381b746197705) (br 168 (k 6 11 0x98a7e294b59692daaacabd535451365496a468c75ec7461a067d9034e5362bd522ad1add18647cdd7da2705) (br 84 (br 203 (k 5 8 0x40c86a0a5e91a4aa2c5da1f2d1214ce2e89a1eaf) (br 210 (k 5 8 0x35ca0a3b631ba4e52186a3aaf0dd89ac68ecb4599a26ba2c9989b2ac8b899b64cdf76d) (k 7 15 0xbd4152d1ba8696aaaa0a434dbcaced8153c86a0a2bd2d2adbb1325aa6a1a6eb5c4b66e55a1b1d1ae5a8fa2fca75e91a3edba6ddb44cd45579169faea9c89ca9687a4299abca0d8c4aa2d3fc4f049da3a31d0f22d338989fbed3311713b69b7b3))) (k 6 13 0x23b5541436d8e3997a458fb5da94599867db744597ab50e6999f68993f4d9563b8a1459a22fcbb2f5b68d1ba7d868bfc6f36d1a6314a5e96a22cbb2d51a7f)))))))
(br 156
(k 7 12 0xdb18a549c30321f4b5bd3314b4ee0695a66899576306b9589bb0e26999f62f48d5153d435b6af19ea6a62414b59e9036ed44628a51d69a18b15535055e8bd9e8d731ccf3e94d4161a8b14920b0d186c789966a590d7d9b72d)
(br 166
(br 129 (k 5 8 0x314912ccbf26ca92845490f45ea2b18e184916a5) (br 125 (k 4 6 0x243570af90d2d2d15e8b0c733) (br 153 (k 3 4 0x10f0e68fa1eb3) (k 6 15 0x7fa1e4dd2d5b21e37a3f3b18663aae015abc79538963f8d6c324c9b22e1f2b079a195e17a45c3e56ab18659a86b798e45a1edb))))
(br 176 (br 36 (k 5 9 0x6297a828b32e4be25a99af5054499f5b09b61a667d9335995681b7489a66959b715) (br 6 (k 6 12 0x62a1a4b52782da461a26818b62a5f6358794d92655b74b1a3ea5a4e8792d436124f6675b1864d966a5a66315b62cca926e0715) (br 138 (k 5 8 0x256c326cb352d33212459370311a4dada5498adb) (k 6 15 0x22ea9b0e76a592659a667d8bd8189db0d4b3ec81a6f962046b1dd4b2bd56dd12dc4b2abe92da092d82da4b1a3e87a963754b436123ee4e374c52a69acb6675b)))) (k 8 14 0xfb30cdb0955ea0a4ad6a564e162b42b3156458aa36e5a234b584c5463a06cf2067d8fb40d6655b74509034c4cf5a8754a87533cd74557a52d032ccfb4ccab6e887a66ab2268b1cc87a3e95acc43caf55a5689b0c2a57a8694a31d8adb2aea5a66fb1266d9163ac0c6a2063266267ad49522a67af47d96655b744cd56459661acc74ad136194b185152a5b6485337d89336c8b1d606350683266267ad4950e15999e2562abd296819667da6655b743856a3a98a2d53d4754a25c5ac0c73454a95e8ab6e8d44375)))))
(br 36
(br 76
(br 130 (br 163 (k 3 7 0xad9ba8ac4d4b4acfb) (k 7 15 0x113115898dd7d956314951b47d27499cfd153774223e35acc8b1ccfb4ccd0aef66812b68a9ba3ecbb37df449c93e4d662ccbb2acc38a9ba4ce7f6b26655a564fd4d22f5b7d91535e269309d3169a4b8fb2adba59e2a0b549bed434ce7eff)) (br 110 (k 7 13 0xaf3452b03f9ae963267695936c30b61fca9284b54d84da9ca12d4d62a4b51425ab0ce63ac0c818bd192af61bec5656b4ecfb2f4c993a561cc3ca8a47abcb54d8b55355230cbf18e9b62acc3f8d74084d98a81ac9138ea9a4adfeab) (br 98 (k 7 15 0xff0c2c3192d738440cdb2fcfc4b4e11f52f5b05f5661a708a2aa9212a42ac369a3e855c0d3f8ecc4ac9319087f98f515945eafab2d65318e8386ead293b0da6aaa9c844d4e639f49d474b53865b2309b30ce18693a5e8e1a6aaa22cc9534e196acc5e91a968bd234551e52d6188da2a6293853d87454dcc72ae3a154794b62623a790f2554b53f7f8a92cc3d3e91d14e59a5b0d205c315) (br 78 (k 4 9 0xa688a70c352d186499571d17e3696675514b5) (br 94 (k 7 14 0x1a3234fcb306ba3abb29ca95d6464b8bb40cdb31e7e3259e651364797e4e444a6c551373d4b566b5093c8cb333d3fa4921aa8b3225099e81ec369a22cdb15e45ace5a9505dacc5da9cd14d91a9395315) (br 74 (k 6 13 0x84a4249e62aa8cf4fe8a24ec6a876524e98ad5552be98dd447d9e49d6745ac8c91766395e5994343624a2a355f28aa9a6c341163caccbb2acb54d8a1469411f5315494f4cc68c4e4f15) (k 6 15 0x22c619b6af136a711639aa421c5b1cc4f36cca268db44aec409524692b40c9b2a4ab35e3a2fcc322b2710993db51d1375f50c8d2a44f54559b261a2cd3f4365ab51b6549f4d1)))))))
(br 166
(k 7 13 0x52c9b0c790a2e4e5fe20a5eb0e1e8acac325867fcec4550f95a76ab03995ec52350f61ccc465175ea8218a8aaf63a6491a95a3e56c8d4ae1edb11a30ca0c257a515151d63a315c30325a6e94b4b57a2bd16818bd41666fb)
(br 176
(k 7 13 0x272bd235271134651f5ecb4c525a70ab29aa730d17a9acf44b98e87c144b57a2366a25abd4e875234e18690f82a24828b36f57acf14b15e87ced861ae264d9337d8bd184c52d4a91fd56234bd81b7470a1217f0349d0f31e26a5855952bd1d48d99a56505b715)
(br 156
(br 152 (k 0 0 0x0) (k 6 15 0x63c14c50fb9aa0b0d17e5e83aaf4c73e8bd449a25c9522f4db24d3a103053858a4349dd0acc0ea8b5e94216d37267635a91a2a82aaf4a1ba863c4cdb96c5447d6a5e98ecf0a95e91a1f67d5160add))
(br 206
(k 7 13 0xbd41482a3a3150547666434c5879355950d476135b16655a967da06dd2da5c6aa90a829e8aa9689584c543e92a4e85582935555055e889a3e8ecb50f426b62f49d448ab26d133ec8e97b036e870c0d9e152bd324c5284958aa6375)
(br 216 (k 7 12 0x1334b50f17ad093a70a2461a267d91d81b7481b3c5e9426e92a84a5b151c3310b92565a4e98a2f4c93861a8290d4754b21a8ec9c8eccd0f21a89ad895206b54159e2969db0c89acc89aac96a12fb40dba0e15a9924a98a8b2dab2a83091664d8bd255565acb62b89) (br 196 (br 110 (k 5 7 0x2969db0c26d3b89acc57aac4855193a1296bec2aaa28493b03) (br 103 (k 4 6 0x52d2708d5a92a5ec0cc7) (br 138 (k 6 11 0xb32ac5a992548fa628754aa2c54d3d5e92b7511a6295499a6a63a1a6dcb45e936558ea3e89b5a91b09) (br 89 (br 208 (k 2 2 0x1351c305) (k 6 15 0x1354349aa1b0909aa044d554692e4895e8752d4fa1278caf52b4a86daf4e124d3a13b353858a25aaaab2a4a42bd324e18693524e0b93)) (k 4 8 0x6ba5c5be6aaf31c7dc9d4b23a86c250f))))) (k 7 15 0x11d0bc5b3244d4c93856a5c8b52a60a4a8709f49512e8140d7ab31025484b9535b5ea2426cab2a57a508b32aca12a52b15070c0d6acf1c264a1216a753847d628c94acc436d2e878acaf4e159a74a5a264da067d89b3ed66112972a47f2bd56dd))))))))
(br 76
(br 109
(k 7 12 0x294b3176969669512396d545292b4d27a3eada548bf29cb32a57a26d6d46c548ba564c63e8982a9169faf49f8f56d0ee9f9f48d8a8b347d1543c59c4d2396b145393659a8611357a4681afcd12ed1a11a6525459c557a5153a13a59b0c9b18f1313a96bfd8b0d)
(br 93
(br 98 (k 7 15 0x35c6b29cfb14335e7e52927599174354dada4640e2b6112d91896a632361ea693896c8e864685f61a0625b232cdf69b0fb27a2e29e0635d1622d2740d3663d3c1e5514fd4e63a3e1848d14e434d91d0de9b599237dcac24791454598fca78687a2ce5a8e91abf) (br 94 (k 6 15 0x4b50d414989231b48d21c8925c86cc4ca5295f8a93f82a9c8284496c449948d53a5449d239ea9a8e9272a61a82b5c54c57475369b82f8de43a6d6d8683ee1a7354e4eb3) (br 82 (k 5 9 0x3e8a9a6a5a49e7b0524e1b44d9527343d275989b2cce153c5431d034d8fe2cd531d) (br 90 (k 6 8 0x4fd2d4142a46f4db5c469c215cff4d88d3f89b49afc26d0586a8425489408a1a6c3192f272a61ab3) (br 130 (k 4 5 0x8b2a48a9125982d9f50295) (k 6 15 0x91aa8f26d5144d8709546113d426ba2ca9136b091a55952938b305f694f2c499132aaa9b17b4db241b5368d192a92aeaaa8a8a8b364c9e1a950bf29cc986cb51d))))))
(br 85
(k 8 15 0x45a544ab74b5116a69bac527e4362a4b43ac25ba37475414c52253a112b3374619ae70b156a4250d4b4dd4aa046e96a6290d5b4b50eedd316b2374c5a68c52d5c28289fa5ac527e9d0bf619366bb746ea55022d5153144e91ae112b40c1462d342b4706e9fc4a9aea926d8624e7da272d27e99a4f1d0d232a745992add6291d4b4dd678a93855e26d6a1527098a7722681a6d8ea50fb40d271fd9e284952cc9d638a75f96a12a3a92d274953ca943ca6c89b5d8a9309d3161a5492a4592743d3f22da23ed5e4ad3f5a93349d7e44c89afd8eff)
(br 97
(br 99 (k 5 10 0x61244a93b8fe3197a9b077598b32a4bd4d96c4e97a8b) (br 129 (k 6 9 0xbd17b4d24e62aa23cb745e96a2347f6ecf433c84b75755368b1d03b16c48a6ec63861231475244e145c3448e3aa6a8a48e7a235ba9d) (br 153 (k 5 11 0x6323c7329e5fd2c2dd6c485173995ead9ac5992a1672d2f51d2758a31a122751a45dc28b) (k 7 15 0x24284bec8b22a6ecac274794b5097d8b621b1f56d4f23a828638acac64ad625d4a40ced174b11635a56a38fb2428acad47a58fb1a25fedc9ca2aa4dfd47b7867a42a1c5d23b1abc5f95e3986924c2b18c87166731fcaf7d84bbed6b58c731d8b32fcb616c6b0d67d9cc7f9d88f20537270a7242689ac6494ab344cd79d93b2d88291f4335e962cd1622c459fd3629a98a3c8127498a7a9cc3482bfe570f))))
(br 89 (br 98 (k 6 12 0x3eeae43561c3adf034fc26c8f21c7739c9c8990d98c3c87a564f0bd40a1a4e86f4cc871dce687a2cb08ee95a5c49c399171340d3648656c7) (br 112 (k 5 11 0x14d1165792b63c34268da3e94ea54b495a9699c151d23a82a5ab52748296abf) (br 147 (k 6 13 0xb64349d23d5e4ba6650d8f5b089345152fe474b153398bf638b5c34284e687d4d4918f5b89a6d032673b19224621a8e99af4e6fb) (k 7 15 0x95af4c724645484a2b130e6fb57a7e1bc8b0ec86abc86aa6959cc959a28f878b52448b1ce0628add4b5154349697b8aa550563a6c8ea2a2a8da3aa1a116c94a89b5a9ae8293a0fa2aa3d0d275a2137134cd2b6389d2d57ea9)))) (br 129 (br 69 (k 3 4 0x1363a922bf) (k 5 15 0x1f643c43cf2a88aa732a47f4d93ac5344bd021ad4912a48f2047f4dafc93b3c5f8bf28536c7)) (k 7 13 0x18b2b1ac1530f2457a6898a5a97e154794246ea12bd2fca16395b17b8696a6898c19edd2561aa4b1ca2a2b2b57a6c2bc934cd7e6ba2c344c59c952b785f98a9354e9624e4e998c649cc54cce629cb52bd2e0d15792ebd324c50c52767230952bf24649b3d16fb)))))))
(br 156
(br 109 (k 6 10 0x8ca3ebda69133ed1fadcd42a519528cb3d23f2d1554f44d5e8bd4b4ea1a481628c546c54628c5a685ed35152ce6b0d) (k 8 15 0x9322e93a1e23e7fa2d510bfb1a42af55c5d62a98c3cc795b0c8790f47e56b32b659d66166adb0d164986b43cb355ccc2fe7631ccf9585290eb51bd3614ab32d4bf1335994e6baf5161694ea6e8b08b63a6d1721b3b21eabcad861ac63a6d2b4982dc3d634cc61abc8796699a2d57131367095229a9ea1a41086bf30eaba4e488e663a1ec6454c522aa6a7a48af50d458869c34d11add4e8dda8c0c5360a9ea5a2748d5654d8682cd4ac32a4cf2d5bafb))
(br 166 (br 26 (k 7 14 0x344772fe964cd0f55887b1463458869166397b0f51455943159588ca94c99db0c1870f95a7607362c7ca950d0f99acca1a6629709455338ba5622c7f18631b1e3e87b6c8e850b0c7d4692b11b1d43d4a314cf31cb370c0caba969691681846a86bd41666fb) (br 6 (k 7 15 0x16f4844d8d6a5c3cc721e37cec4ba765798e358b60ee6897ec52a516498578f2c511c89234a955a9f3315e278b63f91650cbf22d4f9998e30c638b7332ce3e56cc387b6c638af31e2e1618aa96c3b0d79276aca63175061ea8a8a3fd0f90cac9091699bec4d4c52a57a14e5f95650b0c7d26d1a23a8ab452b1164ea134f11a54a254a455094d50f475c303) (k 7 13 0x2bd0f26cc721f3b15e638e6358b6314632a51631d0f2cd26116578f2c5234a955ccc5792e45666455212865f8e7338b88b1fcc78fa1edb1fe1870d1670587a8a15659abcc72c29dab30f38463c7e2b2b07f4d51511da7a56b2b154a2acd133cbf2a51a3151d709b5275355f54736ca95ec0c848b7c855e3f94b47e5a52caf45a0611abd41666fb))) (br 176 (br 6 (br 16 (k 6 12 0x414c518a4e97a82905b4b42b308d5a97a890bd96a0ab4a94898459571359a9624cb3958c56d8bd44d0981c545e94a46b3c2bd8649879599567da06dd) (br 138 (k 3 6 0x6dd9da943c8b17a75) (k 6 15 0x31eab4ac5b1acfb22cdb40c6284f1545b244b522d035e93a27742b3059ad57a9aa244165ab2aaaa2a6aa518e81b3c61a26819f6499032bd56dd))) (k 8 15 0x1054344b57a49e6a8698a82d6c49e0a2cabd31493cd505ada941664e96a7a86a0a24f05436d2b325a82ad286e8436e5a2698a0f4551d4b50aa5aa12811c2892a57a152bd564e1868c535cbf46c543ee5a868b35e90346b3c2874b17b3b2d5864d889cec5b26d6630d132d4a955854abd337d854af606dd1c23168282893a5abd31462c3493cd505ad8c32ad0336cbe31595414e117a62a6a82d6c82a6ba1528b2cb470c3493cd50532a4b545a09275d50f82da496a1a4ee856649d036789db0d1340c17d86fb29681a4c16e4e9995e81aadba6fc6dd9c70c3c244d75ea0a8b0db40cab5e9d62a35)) (k 7 12 0x43cbfa5b0c59a3254a2c10f62a333361aac4b966498a4ccd0f55c4c9e8c58aa8a476432b26657a1e4b50fad8a9b4a622f4c92a4c58ab6c426aebd92da59134851999beca0aa228259af4a13749d9a8dd4d54a2e4a5629522cdc303))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, true), (145, false), (147, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, true), (96, false), (105, false), (108, true), (106, false), (131, false), (136, false), (146, false), (111, false), (91, false), (151, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 97 = 1 := hmem (97, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 0 := hmem (152, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
