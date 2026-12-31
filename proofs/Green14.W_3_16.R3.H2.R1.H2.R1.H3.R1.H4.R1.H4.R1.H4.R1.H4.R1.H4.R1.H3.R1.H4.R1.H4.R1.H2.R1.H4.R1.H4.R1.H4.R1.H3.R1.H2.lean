import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` into 3 balanced sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 1), (112, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 0), (107, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 0), (107, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have hb10 : c 130 = 0 := hmem (130, 0) (by decide)
  have hb11 : c 98 = 1 := hmem (98, 1) (by decide)
  have hb12 : c 110 = 1 := hmem (110, 1) (by decide)
  have hb13 : c 104 = 1 := hmem (104, 1) (by decide)
  rcases two (c 108) with hw108_0 | hw108_0
  ·
    rcases two (c 107) with hw107_1 | hw107_1
    ·
      exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 0), (107, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw108_0, hw107_1]⟩ hp hq hsym hr hb
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 0), (107, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw108_0, hw107_1]⟩ hp hq hsym hr hb
  ·
    rcases two (c 112) with hw112_1 | hw112_1
    ·
      exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 1), (112, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw108_0, hw112_1]⟩ hp hq hsym hr hb
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1), (108, 1), (112, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hw108_0, hw112_1]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 115 238 (0x200040000000000000000000000000000, 0xfffba882000000000000000000000000) := by
  exact (br 101
(br 106
(br 131
(br 108
(br 137 (k 4 9 0x1094051597a3a8718c7b1763d95317) (br 139 (k 5 9 0x2e45cc651145440537584b95ba33091419e85fadca992850cf46b27abf4963284a5f1d) (br 145 (k 6 13 0x424b926c17e1252a3a4dd3d2553627c57a7a4f5f14f49ebe5124e8485f27a9b49ebe6306357e1213e638ea9f831412d57e3594184a4e52d345292a99) (br 136 (k 5 8 0x874251d25ea9a7c7b0bf56499cbe4e15a2cc96128eadd47) (br 151 (k 6 11 0x10145492a8286a568ac24456134f12b84d144cd6e319514cc5f96b014f50e5ca1a324d384c9c8aa12a514b0b792adac943ea22ed47aca131d) (k 6 14 0xb560c14b3a8c76b5dd6ebf16b46cafc7c2f1925a9164893a7f2ed6ec1aee870b74387f27d7f531ac282879ea5747))))))
(br 128
(br 139 (k 6 12 0x143192249959d3d4bc2fd3d8c92f4cabcb3a7a97ae48ca8e9e850aef1999a4697b342be6a5551b5fa829f8b534e3e4ce46b399a97c244f632176af1bc7727c2b976bf9aa5f13) (br 145 (k 6 11 0x9ea5e6b0f29797eb9166264f23595eb389f2dcaf2e65e27cab5fc9ca592717a55d052b5f93597c24958a11e4b92267a4955d53d336269aa4a1288a32cd) (br 136 (k 5 9 0xaf4ac2aea65b8b71acab5f8b7b38791a5492265f2727ea3a6695a5f13159a28d35e4f2a4a32cd) (br 151 (k 6 15 0x11f15e59cb32d4a15ca9284a568aa3f412276904cc9caf47e825aa92b4d5446a6b4b14a5789ea7e2666ad22ad730f) (k 5 8 0x49d1f13e5797e15c7fafaac1fc972fd57530a5ccd0f27e262bf194ad1fa2d1c5f90e5da7ab7)))))
(br 93 (br 136 (k 4 7 0x27c8497e89b248122ad1166a9) (br 104 (k 4 7 0x49c8d97a1c2a63ab72325fa271717f23) (k 6 13 0x5442fd7341283254550d44c5453347c435929997e9f18e5e3d96e505615562e28a99d44ac97f4191c244b466cd68e19a5f9ac4716427caf2a67a849095f99b1f8b96e4346697f5127a5fd064719))) (br 143 (br 132 (k 5 8 0x282a5add5f224504bf3f9a644cbc334fec8b02689132325ea0a2b17) (k 6 10 0xa12553a8a9131d58d27266474cda396e2e4af33646264a517e893362f1907f2a45d52f3fadd198e91d48d19b18afcbd1945d23a7a4ed1)) (br 158 (k 4 8 0x5045985a9167343d42504b34ca750d) (br 138 (k 6 10 0x15197a828e8b9275419ac245ba8f4919a5694a448d3504c984a3b1122e5496ed114229ea152e8e5ba8319) (k 6 11 0x15a449a3234ad1345c2dcad5e54268c453511388a1248da32505aaad832f6221a2ab2f499918af44ccd2862f19)))))))
(br 95
(br 139
(br 137 (k 5 7 0x1332ec97c048fa673f13f998ae5f2025d8bf4d10199a3e5cd5d4e976a5) (br 128 (br 147 (k 5 7 0x4cd972eca2a6a9ed6cada5c4ccbb4e8e3231773f) (br 132 (k 5 11 0x12f15b504d64795d536ab3527e66a8a5566ab2c64449769b34d672ce8f9b2b7) (k 6 11 0x4e4d124444925bc9258ca52cd2465b89b34c875e69eb91195a53915a8913a5192ed128491528a525d5e224a512e52de57345))) (br 140 (k 6 12 0x123294475a25099a544c928455d4238972cd448eb1f123284894ecf48e99a3c91329097102894d4a548d72888a8a95236489711b2368aec5a63a0bb43c767ea2a4e274ad84a46d9) (k 6 11 0x8ea9e93b6466ca51511d516722a29c96f1d6891d336522245513a9b34cb784892a531d173096cc7c68a829484563f1d515276ccf42e4d18499a1766ca2ab9445293364b37))))
(br 91
(br 82 (k 4 8 0x479091223c9732948c66c44c301) (br 138 (k 5 12 0x4fc60d234b9164795628291325b28093b093349e9a31d) (br 54 (k 3 7 0x2ad724696a56b649d) (br 47 (k 5 8 0x25c4364727091c9e028ca7442493c953d0fe99c352b6c83fc243fb340dcff2756e033f) (br 40 (k 5 8 0x9109d8f9b280c241b8911f64f23094c25014bae4cd) (br 75 (k 6 12 0x68ae443b646ca3268cf45e89f0ec8b6cca484936571195cab248882a7e91c7cd14ad1984984475b2750d94393684a7497a3e4be1247e4f01) (k 5 11 0x13b09202b933480a6c2aaada46026ca7a9b942869a327)))))))
(br 85
(k 6 13 0x2444ae4636912a694ab28d11a319a8a744ecf42350fb386b2c72313548cff3f93c0497a1e1846f0ee8923a6d9fa9a26e97c252791b6433519235359ba1e50d352365e4fd674dea715)
(br 145 (br 55 (k 5 9 0x4311a69852a6c231364b19b4fab99c9face771a2509b337) (br 179 (k 0 0 0x0) (br 43 (k 5 13 0x129448da9b34c7f13e431763e87d5c206124f69e334a14fcdc97) (k 6 12 0x4dc7c4163f4f43cbb88d97a1e7713623d4a0dd5e26c4e294ef370a526ca1809766ca7a9b8d986c9c26a99dbd5326e3e878a54b90f3b8b92442ee129b29450b366e0e3012028f4f4a14dc7d4364e9f)))) (br 67 (br 151 (k 6 14 0x95109474fe469a6c2a4e971b268992205594d4c9448c91a8ad284af13880a057d4d4c9288be49d2f4d17649d124e9a6a510d44cfe2a269e1c86dac6f5d90d54e673f11a4066a365a715) (k 5 9 0x15b4cca9cdc4b87d14c61a9c7c4ba9a1f5099f896d9905cd9254cd0922eef2721aa7a264a63f6b)) (br 169 (k 5 8 0x8fa261f53f534a59392744e6e0aa38ae4912952e9f) (k 6 11 0x35ace770cd8a91252cdc2b72747f3649d3f3193729e7723e97c18468e27711c53d138aa9a52cdc5ca5c52a9a35a672797847eb6a6c9d3f11f4bcbed69f)))))))
(br 91
(br 128
(br 102 (k 5 11 0x4bcf25790aab22c3c8fa9f26c2468a94b2f45d56419152961e1eda69121e469a681) (br 132 (k 5 8 0x48cd3acc9d1f09d568ee958979189729486a729aa4b235acbd19) (br 87 (k 3 5 0x12747ca2a472f5650f) (br 147 (k 6 14 0x86c8d414d50b4a49f9665ad39919355289f4d8b34fd2327cf425cf25288b5cdd4215619ed9c1775f62d5b5bcbe278fed78b347941b3a3e87097bb8b3d067e599772ce1e2ac631d4b92f6472f) (k 5 8 0x1a35552a1f2f22e97cf40f3235c84b94291ae65e43d649b)))))
(br 108
(br 130 (k 5 9 0x10d1424693a8ca1a8712393a6e9b0fa999168ba3286ae43ea9b09) (br 60 (k 5 8 0x4a50d23288d148ca22ac929444a597c9c45e962b52b16a5c903251030d97ab309) (k 6 13 0x928fa99a2eb929492a1a1dd3d47d2b8eac64f51f2e511a2856c95491c4b94dc5696a40c351f8494a29b254f64f2f212648a11924899493a6cad42450ae64a26697a7b274748ec261a23aa2cf63287)))
(br 93
(k 5 10 0x10912eaf0834ac744752e4e93e10a972749f8489717d154d95ec91052555e52aa4cd)
(br 78
(k 5 9 0x47d3d084916718c95a334af4aaa421c9b4751f4aa32c922a47515888af24e9b47632a1)
(br 133
(br 48 (k 5 9 0x50c84cdd3d47c84c64cd15e8e99a93a1e2e4a1324d18fa7a47509336327f) (br 43 (k 4 7 0x4244f174951e4cd1728499a7f) (br 38 (k 4 4 0x2e5093345c9198499a7f) (br 33 (k 5 7 0x3344a67a9799b25212aca0a66c6493a3a6696b0d) (br 28 (k 5 11 0x204a1444d13aa5497ab25d2333d14246937051e4cd) (br 23 (k 5 9 0x21e93c9468c7d190b94260ac190fac8d19e9279799a75) (k 6 12 0x34468891444d192a332923e8799b7959468cf48ec543e911a2939345291a292a5f11938912a5118e8d12e425e5eaca3e93c951984909669d4298de6896a84888c9d454744ac2484b34ea25)))))))
(br 138 (k 5 15 0x14309657cde5e43a5682a329f854937058fa2f0929443d1f8c8288e27f84a2248b343263f1d) (k 6 12 0x8292aaf064a5e3a871929107d4f63a415638c92f0651f52f1d1b53f2cda2b9096c76ce9e81f572972cd4d82a6b272eea6a7e254872455a4bc4b91f052cd3f68a330906f8ca1240922cd)))))))
(br 135
(br 87
(br 128 (k 6 11 0x49d175148b9560b98b92eb3d3e474b29ea2ace265194a4b98ba8ca29232ce4f2f2325c8e240b3497a4f13) (k 6 13 0x435134646885192a66c5cab4563295a269d22a97a467f2471f25624f254ada247d9214725336220a51ee6ea392f592eb3d14288b36330b))
(br 75 (k 6 11 0x9521b2f0d9929a29ea1a8cc7424b293452b44893c95194adb248d2f45c2ff2f28cfeab80880a7e3e1464ac645e89945d563dc04d985ae41178583ab98091d2a48d6c8712a53aa5) (br 63 (k 6 10 0x1133b8ceaba6e93aac3360288c8c51d3749d728ec2c4a51f465015c8b92848140511668ab2f52224f01466269f) (br 59 (k 5 10 0x2c6a7ae49121b1d334a6a47271cd13129445122453a2e491809b29f) (br 55 (k 4 5 0x22f1d11944a16cd13f13) (br 51 (k 5 8 0xb32ac455015c89d4050d52894c05116690189a7d0b) (br 47 (k 5 8 0x216570ae9f14d2ad3e97a1625e66c06472724e4459a8e9a23363317) (k 6 10 0x97a464bd234fc9c27c47aad0b93d1c49d3e91a164723a9388e294cd4751e9b8cd11cc5a9e8f49e33171725284dec648e9e93ae42ae7a9792a51a94cd44d1e57))))))))
(br 87
(br 139
(br 93 (k 5 11 0x4aa6a5d5b4fc66c8ca514591af6529251504ba6632889a25c9926d0c94163289a0333) (br 128 (k 6 12 0xb4a7225ca5a2d2cb90559a68c9ae970949c48ada24ad299a8b3d0a55a53f5acbca3a66858ae42cd65ca8aa30a54fd2328c9d8c97240b344654b1d67eb4a9b13) (k 6 12 0x9e9468299b1913d3252ea6c9484a6a828a296b3d23a84a8c56d2d0533632325194441ee8a66ca64a465114f529296269d2122229cd3e4b15)))
(br 143 (br 145 (k 5 10 0x145464ae378574f8f623d1c2b4d146612b199b3728a5a92297) (br 151 (k 5 10 0xa521c5f0fea5a8eb389aa1d0b9bacc42c9d4068a4044a406f65a9229721268a0315) (k 6 11 0x274751fd010fa9b89d2ec7f4050e1a254acc68c5468aed013783fa1cf74726a94b12ba9294fd4c5194d9e909668509a2b35360b0b))) (br 155 (k 6 14 0x12321a3353d92c2c1a30b534979290b4eacaa3a7a424cd296520d32a64b0958ccd8a90986852aa6bb456272f) (br 147 (k 6 9 0xab99c642d6333d4952b1a24bd4d3364a4a67a416570b2461a70b43ace5042d49735c8e5e34d9a4fd2f89c044051a42d23648a0a4a6d698ada16809b52ebb) (k 6 12 0x5349185c952921b154ac5591b0110b48e02414d389d1c80846aacef671134362a42d66528ab80a1c253258586d4e9768690b2360297)))))
(br 139
(br 71 (k 6 12 0x82906b92a4a52026ca2aab1231be3246aec809010ae9b294bd20a992ac7b5c93746612089548e24dae4d11ecab4963a20b194964e97) (br 67 (k 6 11 0x3891f4044728536b926e4dd358cc2492a7a6885ec7cbba86331d2028cc9c8ca26808bb4dd3d27525406aa404fa1a701455424044dae44eab484af63e9f) (br 59 (k 5 9 0x4053708e35c6466936489272449b44c8e4052744cd63ea7c59) (br 55 (k 5 11 0x1011125db35094748f8d3284ab80c4c41501254d184a7a9b8bd176a526e32928d11365dc663a97) (br 79 (k 6 10 0x64a0ab95545c99a4dc64276333d21266909336324da9f370c95c93666a4f250ab669224d8cd4be4e14666ab54a5cc04809764f529406d2a69012854b13) (k 6 13 0x84c7c5191f9ea0b1923269c0448c8297e329b89b17d27928b94065e26d092f4264bd4494a91a2a809b2b98f95c40537464d6a3aac47eee4da4e7b))))))
(br 145 (k 6 9 0x60d0520a9b20b4f1665711c2647d5c8b98492252a5c66ac6a7d1c2948cd049126e1228309244a14659b37) (br 151 (k 5 11 0xb32f4b919a89cdc4711a870895ac81326125492252a02142599fc712a57297) (k 6 10 0x13d49d13334438a361d774ba4f1d14a44d929aca44dc97378b32a59225d4d40c1447632a59929691994dac8999a406bac3899b589b20b773345994a9fc9e82465014169f47)))))))))
(br 100
(br 91
(br 132
(br 130
(k 5 9 0xbf26e622fd721731d4c54d68c7c98850a474516da2cc63e3466e93cac98a6eaf93193a2f19)
(br 95 (k 6 10 0x1071cc9b0fe25c7f91a5e21c9b8bc7c4ba4617c3fa5d3b2909b91a228ea2f1525247e2ea71313e91d868e245d42d9) (br 151 (br 104 (k 4 5 0x3fc5457942bb24b0b0bea7) (br 131 (k 5 10 0x14152e1b1f1569ba1ac52ecd91424a97262c5c8fa2b1d24a9898b11) (br 143 (k 5 7 0x5cda443acc57d34574bd5954d94cc48698ab0a632b) (br 149 (k 6 11 0x599fd0b2ec94a365590d3482f42d72370fecb929b7a164b0bb4561a509725f151454fe13f2eb784f5385d8584b94f2942cf2732a25da168aabc5397687) (k 6 10 0x17303bc44a1b9c949fa9a598598bb4bca61b6121a42ee6b0cdc12b2986d0c26ec5b4ab4ca6c2918a0a6f29868a6ca5230bb94c36e731))))) (br 74 (k 6 11 0x13f295051142c3fa164fc9c8ea470720e93a868cc5ca68cbd943354e52a092958d158ea168b894a3a6294e9b21e971f) (k 6 12 0x435413448aa528b9152ed330f6a0ca42e4d18f91f364bb83c744e9b253c4517b383dacaa0ca5074d5112cf17c18afbaa1c83891a6d418fa2e1294753b1f4cc8fa2e7529d0f4b)))))
(br 142
(br 95 (k 6 10 0x11722d3a1f49d26caf1f4cd15125435313e8de1fd168ba66d927e97a2e47c7d3681cd0e8bb660e47e2aa7) (br 130 (k 5 9 0xa1344615692ce526cc7c86cc4b0ad2aca626ca4f2b12e36b0a9196698a2f19) (br 74 (k 6 13 0x41d1722b0f0a72745ca654d4a4439375f8f95f47e4e8bd9c5589d2ec964a55f264abb1a4e348a72750e275732f1769488753a168a8d24d9737523e5c8974da2a4e88b2750f4b) (br 67 (k 6 12 0x4b6cea9abf0745caf1766ca2a99cbc264973f85e244af26c9a1fcc28a89b2bc40a5d7619d1725f5f48d194e94f1f1b208b329329d4b63e99a2a2b68ac1d1747d4f4b) (k 6 13 0x99a3e4b0ab5366227d8c8a891344ba8b97c83c9c8b97a690ee98a0e959cc4c4d12eabc62a8e99a3e8aae42f8d225a4e3995e5c8cc13ec647c96938be349333997241)))))
(br 147 (br 130 (k 5 8 0x7b27d0b17694a3e85abcb31318f95e97a1c8fa16b9) (k 6 13 0x31533254bf15d5aeb2439a229d7f2951c1a25cacd4d4c6532f1239792b0b0976c9764be172509f4a892cfd2350d3141cd12be5e21a92b6429e1b295fc442ec48ca52a8ba2248d2922ed947d7f19)) (br 92 (k 6 12 0x4f8f65ea33051b492a330b2170d25286a0a9d2524bd07415178a8b6a5b25415191a30d85d6445d2a2e9153cb144162a4151720a7d02c9450e399368b4e92f45d8b31) (br 87 (k 5 8 0x4ad294c45da2a871314b515979748a91543d649898b4b1763f93ab4a9a2ed29454b52766305) (br 67 (k 5 9 0x94a2f150421991aa71071ec6d4a9429d364468d23da6d05) (br 130 (k 2 3 0x7b27d17) (br 62 (k 5 8 0x505354bc9797f11055d749d2f64a4dca494a5e919770d) (k 6 12 0x14b5641c652bf04ea547124ac5346532f4d44e8bf2325e5f92b1720e8ba4645d3548eb24fece43d0747d3548e9626645a745713a45a9cd95fa6c94a6a5f853afe2e1c4a145e5e73)))))))))
(br 95
(br 85
(br 108 (k 6 9 0x8ca9d372671707f53a2f2722e122892554f130dd4894249d194ac24398ce14e309cc67938fe872228ea0a91a1e9b) (br 138 (k 5 12 0x26337505355654f4451d41c5ca3a1fd529acbc84a3b230a74cd512a535988a783a4b17) (br 83 (k 6 9 0x93a6b535dd050c193a6e87ca42a8ff2f24e9aa3226e663c983171198b9175ae529789b4a5824bcff51) (br 168 (k 5 9 0x631fc1fca926d1999a2e415194a4c24748eca5a29d) (br 78 (k 6 11 0x87a5f8326a6b49cd1a62a6a46449fc82891995352383babd1d44c42a9552474d124e39c24873f891d055347537332829aa5e43d274665282dbc49da230a8284854c451d4650511424867091866765) (k 3 4 0x4d47f49d19))))))
(br 145
(br 79 (k 6 10 0x12721c4d907ad95bb2aec43925465075dd45292128ea0a978a94ec7c2e53a8ec545c91998a3a93a244d6124351b8e8814364ed9) (br 49 (br 108 (k 4 7 0x12745d091955092a22d3a2e8ee87) (k 6 14 0x45e3292a7e95d1482a2222a8246cdcada6e9fd4c5de6e83a7f6f26f65434bba9e2b89d1fc894390d4260e4c52d415098b90d415099bc7c45e8a5451998a124650d93ca44dd1784a3b15)) (br 67 (k 6 13 0xa126c22c7d3f93614a1aa6c7f22e663ba74475198fa24117570dc7f4cd362747f578368623b9854abb086c9d1a1991f45caf2914f5c92f4d6128ec54ca84091a86e54915088b2453ad9) (k 5 8 0x252999766ccc499a3e8aabc4a5054ea2ab92668fa528a9b309))))
(br 139
(br 108 (k 5 10 0x2744f93a465253750e494fb1d0c6379462f8d2488a725cbb43c4c8ca272711d8c9bb09) (br 138 (k 6 10 0x968731229d10f1b6ecc48d8a0cc66e5cc1c505095ca62a99319bc7c1cc9d46d2927d36439374a55e2f57325) (br 153 (k 6 13 0x56e326e9198fa6e83d4c1b0e63b90647c4ec4d074c50f6b0a72e4a12750e3330651529b58fc1dd76948d64dd29539274ea7c55caf5388119576466526f) (br 143 (br 78 (k 5 11 0x294dd08d27d2e529ba24d14438a541c83ded365b2329a91a6d14e1f88e4fa8c91) (k 6 10 0x13461146464dab951537212654a428caf409199491d415195c8ca8926289a524660a750335ac6362d7d40905466a64150944e6e50d3546652a7)) (br 148 (k 6 11 0xc185756e622b731359273a8aaa3a4acc5435391d4b577194dc50e3a22497a28a8a6da52a54315e5ccd663250ae4c53a153aaad29bcc49753b56cb82d946970fca1a329bcc57713) (k 6 9 0x26e96c652541c213b14e8ea3ccc484a22929553063255cb94de0e6c5452e53754c8ecbe63511274464a8394554d378c8a29539b97236ec483e5c88a3283df6a379))))))
(br 151
(br 55 (k 6 10 0x365150a21f886c7cbb3650e5ea2b1d1523887329c5194eaf21cff050a5a888ea18aba6ebb15ea73655245487224ff29) (br 43 (k 5 9 0xfb13424b90d929c5f41d5f388af468a12e4bb2bcfe87) (br 37 (k 4 6 0x952948aa849489d8fa2a4491d425b29f) (br 31 (k 5 7 0x5db663311a54e0d6b055a8af6afa6a365294ce4e87) (br 25 (k 5 8 0x49d1317ca52e4459124b97646909494374571d11c8d9a9332ee4e87) (k 6 11 0x11f23e93ade94a1ca7a664553347c93a670524a99ca50f5320a38a52468d90e23f899da54b4b6a22eebf1d12ba88febdca50f83127948d90fe3891b1f2a2224fe93ca50f6b))))))
(br 135 (k 0 0 0x0) (br 130 (k 5 7 0x26ea761d332675f53c1b58753a9e84886d4e6727) (br 136 (k 5 9 0x29f314751357d071b294a1a998cb27089d4d3a868ca4dcaf772bea7a0f6b) (br 154 (k 4 7 0x8fa1cbd1138fd7d0749c8fa4f29) (k 6 11 0x14f3f27e9755d4f49d0713a49db299d7ca8a6e89937af84b98298c955d4263e29d094ce4e47d5f49ed72920e93951c194349e9a5e9514ccd9af91f57d3749e5341)))))))))
(br 131
(br 145
(br 87 (k 5 8 0x8721b2f14b4bea65ca1b1f0ab535559786355546c512f869024e9722e6cebb) (br 67 (k 5 8 0x53c5c92f9bd443fb1e4fa5f3323b4713149d6a6090d59b644d5195c92fa9a1b1f) (k 6 13 0x4363e879ecab0559f4532652a2e5279789ba58629530945c53265469f097b14d92ed3e5f0a34fa3ea599c146c53649794686aed3e7713655884a3a939732f1669528d3e7f)))
(br 139
(br 87 (k 6 10 0x316134b2e51d4c44553343d642768e35a668f8814dc9d53a8c35ade539768fa672f0de519565351da388d4be664cd7713) (br 83 (k 5 8 0x4bc2f8d3438e7090a398a6c97a9427d2a53e961bd462763e97c7429f1da3976999b313) (br 75 (k 6 11 0x23a46aeca8aa68a9b22f95c8d93a5c8b9276269f0b98a98a544d95dcbc629bc4da12464c52ed7227d3b1f28eab) (k 6 16 0x4ec7cd90694749e4553397a3ebb09ea3a668f8be9b03eaeca917e124890e4d94a2049d46e622ed724ce269f051b153eab18a6f12f5d9564dcb92ad3e77))))
(br 151 (br 142 (k 6 15 0x9944d27534bd0fe468a89358fa62b9435764e9b28aa1c43a9c47d154390da6abc4e909525315ca1a9f2be54461224c53650247d47869bc3fa1a172972bca751d8a2e4c54c62aab) (k 6 11 0x13727c9d2ac9badea3a665d9b3130a73454fa39762be2a21db33105eb155624a98a728ab15352a53a544bb3666f0913e8695727)) (br 85 (k 6 8 0x4fb14a70a384c5429cc598869a9cc589d1d5f1463595e3f8af4368e14f4394f43e27475391b62c9fd4e2b1d) (br 154 (k 4 6 0x89a9f4714789ab251d4644ebf1d) (br 163 (br 142 (k 6 14 0xb94351b5ac47d7229d2b47c335aec21fc9b57e1a0375f34c338da1c47d0e5ed4c8fa9e4c52d4f95c578be8f8a5ce5314b53e6308713461224c53650286a366f0b9585534350e7b) (k 3 4 0xd343cc44faa713)) (k 5 8 0x1950d08754eb24fd3946d5fa592d4fc8fd4d4657e271d)))))))
(br 87
(br 151
(br 133
(k 6 14 0x5254305455594a462c24b9095a5cb348e8ab6ac650549a78919f49d84c94a391792a5ad125ab1a72948654acd184c7c1dc654ae8b0d1a292a9f27)
(br 143
(br 67 (k 5 7 0x252bb45411ebe9b947919fc94a2a86a3492a72a0a2b35) (br 79 (k 5 8 0x628d65d931448b92ec6f17282a7d1c1b5121b92297) (br 139 (k 5 6 0x252b59943291268a0428f6eb5b36570814a4de4b) (k 6 15 0x86902518d645d2d8727437a5cc39a64bd1c47262b1a2650d352a43382cdc869311a295c260aa78a3b6ebbb0e6f59d5f25e3a5720a4b88e4b12f23))))
(br 153 (k 6 14 0xc52e6a7acecbb0e235874d50e43d4e93c941ec8749e4ad1226dd24621289aa54327c472352721d3a2127749d8a8a86f21d4f0d) (br 138 (k 6 11 0x2a5a3310ab21cfe2e4ab489474dca751a1f2b1315654f48cfe4c50951a1e5cc94426531308994743316530d) (br 148 (br 134 (k 5 7 0x2949728669a4e34d0ea714e1dc534ae4a84b144f90e3fa4ebb) (k 6 14 0x11d22e212d32a2c557ece3072e2a4a6b148dc591729e87250a1cc64a4961282cdc6294d68898a871d8b8d350ca93164a53613130249721b34483274ba8289e51896694394255634d0f2b)) (br 98 (k 5 11 0x12b43410f06cb9769716588a1b3749c8ea9d1712788a1a53a2f6f23a96a1b47) (k 6 10 0x20b134acdd49ca4a230f4b4989bb1d152a1a4e43c341d58d2249d888652e4329a2959246ea569ba226d1fea24752d49d134244ec44a0c36cabb)))))))
(br 147
(k 6 10 0x51d2321b2932e48d175d931949171ed4e27e3e3450d3052385c1455a2f670c6b5aa6948c513f294ce2e3155713)
(br 135 (br 137 (k 4 6 0x12913353d05a3a7c4fa0b5f) (br 130 (k 4 6 0x21b232ad1729ca4a530b) (k 6 12 0x14757ca294e8ea8f0b28f2310b6464a316331728eafa46474dd8bd2c8ba463dd9c94a2a5391751d374ae175928e8ba4651d2948ca3a3f0b11c6759d3710b92a331729d465d))) (br 139 (br 137 (k 6 10 0x11d2628e892a3b3f4c6a2c51534fd37988b4c752d4de7284c7ca6a62358ea4e98b290920986e445971151f36aec447065cc6f27d89b595733) (br 130 (k 5 6 0xdd42c4cd4e5d8a530617191238488e93b61536631f) (br 81 (k 6 12 0x1135b15d8a539822229ca834f11b318aa17252128e92945462c269626c6f21ecf1f0c54889ea093753ada92ad64a4a2a66a742c84a62c5ba8c5c893f294c148e9719) (k 5 10 0x2d650c6531495151a7670878f929544c54564a1434b68a46a3b2929e8eb142d523358ae334b)))) (k 6 10 0xa308ed1e968707f8ed9c4fc4c89cd49495f4d6c2a68a6cdd8725d474fc14a38a791aafa1ece51e96252b3a1c9729286d360b2314553d096257f5ae0b0b)))))
(br 83
(br 139
(br 137 (k 6 13 0x234a3d4c475b262ade22a8e9989d4cd1b3f09b9887d21c9144982528c54ce7e9f1256c98a4668f4f125949b262a672f0d134e62126523293a9b89d194d9828c5346131f) (br 146 (k 5 9 0x632ac5465e4a9471d3168e9cc46a3a8710facace439468ea6c9790f27) (br 143 (k 5 7 0x51a62912948ea629b14b8ea12871224d93a438ae26c5b34ccb4f) (k 6 13 0x13643c244552a456b24ce0a9785dd3d3f43d2f68cc4b589f43d910e64d8b2aa98b8324f7d21f974a88ea6c8742546426962174f27e0b19))))
(br 135 (br 133 (k 2 3 0x8fa0b1d) (br 151 (k 5 11 0x10d16b1ece6304ae2f9564fc4d270d14348b27da646a9411351cbe399be5288a4e49d5691) (k 6 13 0xfb6b2d71d28213389a32a5d1ca59ae3aab0ab8e9473528eb3947110a54fad7052269aa2215747829ec51c9f8992383))) (br 151 (k 6 13 0x8953c32912a7c4ca514a9f1028693a1826f94a441024e88f514dcfe25b1d4de6a871230b15526268c152d4a50989a3a445ba19499b461a47533928914361727) (br 143 (k 6 11 0xb3c751349c4753751d4fa5ad6a0a7c89cd4449314353652837a969bd1d895351b4385b1bd4bb5c144894a49d09829470b) (k 6 11 0x167565134d51d08ca1ab7a269f53ea70504360a89adf534fafe9fddc43479ac94f0a58ca1a9f8282aeaa4fc45194154f89d1c95a1a27e4ab3a0b0b)))))
(br 135
(br 63 (k 6 14 0x4c53f2f25492a3e8c88cc750b454c55591f12d273d84dd279792b2528d0d4151f4fae442d727312a51a6c42c4fa56b21bd0b0ee9ba7e5e91) (br 59 (k 5 11 0x314449b262d1c6ea330b1b2494dd466167b2166f1222552f1e50528d0d5c94a4d89d456269f) (br 55 (k 5 8 0x4f98a4dcc4929a26e8d9586628fa1b1d18a8f9574dd2f4153f13) (br 51 (k 5 10 0xd90d6c1aad4748d1f1ec4163a93c2c3c87d4a8b94360a22ca551a7c57d474153f13) (br 47 (k 5 9 0x9b62aad1f20a97c2c3589748a4e49531435195c94a4d897a4f2553e269f) (br 43 (k 6 9 0x47d0d3441c5124653a62ae46ca9455a2e29505859469b12534557130891f4792748b5c94a255369f) (k 6 10 0x12f12541451c65724163a52c2d170a9154c53582f16c431ec6ba391985aac45e3a93a2612e93a2e890d64588b51b14858691f58a9d5c90d528d942d2345c47315369f)))))))
(br 139
(br 67 (k 6 11 0x2b64f0bb27d45471bc5f0be9fca5151766ca2b2f09b11d0226d194e89b5cc7c0c26b1f5315da662ee3e8a845aec47d318ca4eb92ad3a2adb29f) (br 59 (k 6 12 0x51c8cc2c559bc17e625f50552c2fa8c6b8c897a9693ae49b9281b45b05c6b28ea299a8e0daee269f) (br 55 (k 6 10 0x364c545462a2b47136a3a2a94a36bb1058ca4b0b22626d0294c7c8f9224c519849361029494655b151f0893e936bb8988946d4a9f) (br 79 (br 137 (k 6 11 0xb9305132920a84c7c4e8dd25d525094626d565cb1410244a5cfa5c94a34d360cd53458b63073716cd6bb) (k 6 11 0x13709122529373129e5d57d2849952d2a274d9828a7ae4a52677751c64ada3a938792ee9aa8d2f52d721e54b4dc94455728ea125285cd844b63a891734f9792f4a8a5262b9828a513ab9a59371f)) (k 6 12 0x97a0b1f0be47e0b19042e0a4aa97191372528f13a785c94aa31e45cc1484a9f4b1b3138f88fa174f23e5317293a24d19795c9fabe85a5eab)))))
(br 147 (k 4 8 0x23284a5298933426ee53d31a3a1705) (br 137 (k 4 7 0x112a7a5caf92997d5cb5a2aa7d1d3726705) (br 151 (k 6 10 0x42425d4d8490e476625cd8424ab9244878ea6252a6689172216968faa1ae51b4ba8e0b67f2350f4f) (k 6 9 0x11d23ab929454c248ea132942c48d338e91d1f5334a5724dd334a61253d6151e6305136a788955d4f4b89d69d0ec3931a3a6f4b)))))))))))
(br 94
(br 133
(br 91
(br 128 (k 5 9 0x1234fd0913f9e95ab0a132f1425596a69a3259e4e9ea1c43d1f9294a538a548e4eb6a12cd) (br 140 (k 5 8 0x1359fa6f094744ca125cb3466a1c4da3a66972a3a2f05) (k 6 15 0x5698a9b91d92ca422b2f49d3f1375096a335a682c7e7a123b190ebbcbd3f49c9ba0a918824dc7c9d5c843a0a7f29d5a6289799b3749d1f2d52392c2424f2f92aaa5698b11)))
(br 135 (k 5 10 0x2032751453c9f5c9294463a53a8c2e63288a4e7913d3764f2f414809114054e404a7204fecd) (br 139 (br 83 (k 5 7 0x2331d11f8cb352949c28ccd8ca3f0927a2965e5199b01) (br 71 (k 6 11 0x1058ca5280ae4294816e8dd8096b4e5051e48728c818cc24415154b9ba92c748494159c8780a4b27) (br 67 (k 5 10 0x8296b094b5293044749f8291d515094e67a66c65252128cb748493f4bd679399b01) (br 51 (k 4 8 0x146baacf094752741466a3a51a0a4da4e9f) (br 79 (k 5 10 0x17e125aca55ca0a17d9a4163b8b16b849055ca3a66d3c82a6d27) (k 6 15 0x11f17c2b660c64dda794f0bc7e28c8e9b9395ac7b0fcdd4067e26c586138b5b45c9834f4951d8fcf480dd414ab5c7e1280a9f6708ed3d378ca3f0528a488dd528f64964f2f)))))) (k 6 10 0x2128ea5a80a533d0dd80a1292cbc55b344761295a53052522449b33632808b94049112280a948c9bb6b19a82c8e1208129612949833721252a5d4f1f))))
(br 130
(br 96
(k 6 12 0xa13748911e4fa5e4be3ea711117f4791da793f193751f53a2a10e4da3d6114a66cdd1b5dc5c8f9bb0f)
(br 92
(br 68 (k 4 5 0x2ac98a7c4c63e8ac5d0f) (br 53 (k 3 4 0x7f8fa7c4653abf) (k 6 12 0x1428b9175fc650f1671327a12354cff094cd17988972cca509d5ba8e97a2f31a08388524ca76331f21e12e59a465f9fca32470f8fca42de5e89a1e8b9411473f93669a6b318f91f2fe3315)))
(br 132 (br 91 (k 5 7 0xb350d84408b350cf42863f3114f1911f509329d) (br 95 (k 5 10 0x9bc8c12797a468998a7b2925e8bc544c5114494232a7440952a7) (k 6 11 0x26e6eab9bc4493aa52624ea532308911eb49468da7d762ecab99a2a465312853b172522a49c976b0c65138b9274ae5e45c52cbe3ea7))) (br 148 (k 4 7 0x71266899895a8caa44ca1f11) (br 76 (k 4 8 0x8fa1d6b53a461baa725e2e3356f19) (k 6 10 0x652b44e94ea117e6913a2a54e8a9c42859a28515899e426cab5393a5d90e8111f4f9562ad7e13ea5334a18ba244ad1933459a5e5fc4d512a54e284b75da2b11))))))
(br 136
(br 95
(br 128 (k 6 12 0x2ad4d54912948b74bc8d93a9f2ae4ea7a444a62e5596e9188d27e4e9b1175496eb6a6a4d64ea50a74f93197c4c2951553552bc92341d2d4963229652cd) (k 6 13 0x299165ac6448cab508ab448e3310ab509132508ea1244aac9d83aaa568912470913a84b364a6ec5421307224a5455422dc4dc5552a710f4de629399a53a4a959371fca789897c961329))
(br 91
(k 6 11 0x41d012324cd15509221555b525acaea4a65f2780a1c50a2a5481c6629d49d2229cbb2b529849e4388fa8a883aa471466028483f8c3012752249532cd)
(br 135 (k 5 10 0x25e3f92f4f94f312523cc9c98a6c47a2a23d0780823543194a5013049953b351d) (br 131 (br 138 (k 4 7 0x9b294cd19a53b1643936ab1a69d) (br 128 (k 6 9 0x4650eab10e9d26c27d2f558ab45d2fa98914ec4c4e93ea50572c9524bc81448a94eadf3123254902cd) (k 6 13 0x1fd3f4bc9f112409562853a2af422af1a45ca3cbf061c47f26d6d49ef24dd2f274abb7ab6a725e408a14eaec4da12ad922c5))) (br 139 (br 83 (k 5 10 0x5d5670f62b9562a2c149d0e2d4fb1322651a6c38936a504ea86328087955b3509) (br 71 (k 5 9 0x3149d454bb06b22698a260226ccd5da2a244a36293a9f) (k 6 10 0x12f15cab1372ba3631556424cd328cd4ea7c4da126699c80a2aa389b5d898a3701454c52ed3e6f15f4be024e86f4bd768a855a3701454bb2753e87))) (k 5 6 0x1132326ea7c608f244e8e1e5093059aab202aa9ba9892d4ce272f))))))
(br 145
(br 142 (k 6 12 0x28e3e62c1c374c58f96e938a09bb1f3160e95c2453d4149461274898fa6662cc447cbb3160e938bb3156e2731f5fc64c1) (br 138 (k 4 7 0x43a9e66c04c14a48098a9b9bb09) (br 146 (k 5 10 0x10e5fc04c10431ad318093194a3e448b762ae494a3e1a7013590147d122dd76cd) (br 128 (k 6 11 0x674994e54f136548bf6982757f6d5b98aa8a6b3111e34cb759d0e27d461a66b2249d5fc244cd3955d67438d627b5b65d335fc9c5349d2e53e2fd0e2ad19478bf87931838712a4b92ed6ecd) (k 5 11 0x4f51f4e8cd5dc64c509d2ecc584cc423e9d8c85bc658ab9176c14b4264ad675932637f3063329)))))
(br 148
(br 139
(br 128 (br 132 (k 4 5 0x1956914355d04a5a6ab512ed3) (br 137 (k 4 6 0x9892eb512e52a62bf34d19) (k 6 12 0x43da434d419eace8793f5f93f97c9c8c9a6938c15d70229eeecd1752de9a93a7a9a9a6267555aad214697d55912d569878a1e3c43a5e66952b710e669ecb92caba95aa6a86a551e8331))) (br 132 (k 3 4 0x224b94c4c5) (br 138 (k 2 2 0x4c4c1) (br 96 (k 5 8 0x4399a50d4e19a89194eb192263ac951f113294cd8ca5abb) (br 92 (k 5 11 0x224388914ec641a671334872c2458e29d8ccc492cdc9894b1311952cd35149144c7c4f96ec5) (k 6 13 0xa76693189c9444d02b08a929527336820e22157e51ac256a6c2fc7944cbb274b7388712ea94cd9882ad3e4ba24b72652319))))))
(k 5 7 0x23269a7cb7156848b94b50997afc98a3e2dcab4963260c3c4667a62a5f27))
(br 151
(br 142 (k 4 9 0x113125314b5a58c569881295bb0929687cc4c1) (br 146 (k 4 8 0xb721d729399b0144cc1) (br 150 (k 0 0 0x0) (br 138 (k 5 10 0x8f98b09564cd17287cc41c48da08a9235594d4b75fa1f013045ad5934d43316129a982dd) (k 6 16 0x6ec4d69334acaca2ee9ac0aa23756980a6b090b4cf5434dd07176dd4d4d38499a4064f410c526a62c045498add849018990193ce4a898a1bb555a4b4ab34143e033109d16ea5a1e02b921ec1)))))
(br 154
(br 139 (br 128 (k 6 10 0x65c87a9c93ccc2ad3e44d1e87a0e5bdbc5593a2829d2ae1293df41789f4e96e1a7574cca343ae42fc8f27c9d8997361) (k 6 12 0x47cc54cd2d2625863a285614c62613a44a4aa16689d488b0a249d3153227a98a3e9d16ec55cc65150bb8ca5a99a3e1776146e3a8ab0462ada6063241e6e2e72248919a0aa24dd19989514ce2709)) (k 5 9 0x47c2fd0f4f96e55c642dcab49573311152ee0e8fa1ec124f09))
(br 139
(br 128
(br 137 (k 5 10 0x5ad1d434fc2fd652d632acce54d1899ea9b3347c5cade699bb31) (br 147 (k 6 11 0xb729c9f1c498a829d0a7b9a66c5ab68710e87dd447a1f6713e4794ebaace6b15650a1e69b345a8ab53b2e4c6b650666bf) (br 152 (k 6 11 0x159544566aad32d434cb543af3690b7334a5548b22dd4334e12ac9252b5734111b34d7e43b7428ede505730f) (br 132 (k 4 8 0x54ca1d067a2845550cb7a6ccd1b266536731f) (br 167 (k 4 6 0x282505434fd732510f39) (k 5 16 0x1535dd15504a1c951b1a73919d306b210fc4982a9d667aa8a9aa0a2a5064ac0aee8da3ecd))))))
(br 96
(k 5 12 0xa7098a6f3d50565266b0c751f53c644dc9ba0ecd29632bb27a8fc942a54398a3aa88a51e67315)
(br 132
(br 98 (k 4 7 0x23e4b2625d26e989226f1ba2ea628f29cb7) (br 138 (k 4 7 0x2dc13ab9a0c7cd34c4dd) (br 93 (k 4 8 0x24e899364399b1934c8990edd) (k 6 11 0x9727c875356b47449cb750a82988a9266ca465274c6b627b194c6a226f1929a9baa4b78fa9c244a18c8b2aa319988a157ca92de0e464b5194892845f96a50adc12aa63e9d))))
(br 140 (br 92 (k 5 11 0x87334a08712153998ac222d42266a228533a38b0914292663e9d05d4f96ec5) (br 98 (k 3 3 0xa128c4f96e91) (br 72 (k 3 4 0x16e4ca74a9) (k 6 11 0x4e536a5a8466887334a550a9c5084ea84e23486694aa13c88740ccc8e99b1f19a43aecb0952286b2584ab56712b2a242eea25454154d379e8814dd611c8cd35a3e19abb47d12334891c4815853a99)))) (k 5 7 0x13e5bb149d13798a3e12d98d664b151318fa5a4c551174814f64b41)))))
(k 6 11 0x8f2751b0bf43c9652ae4c112d27cb0c1e3227e62464d35ca4e87d1c315158390929d155f85cc64c187aac5c91529d7e2e59a16b1f07f8fa668a94ebf33612b7)))))))))
(br 91
(br 130
(br 140
(br 139 (k 5 11 0x9d2e451559529728ea4f5b11d49eb69714a4ba73691525c94e8f977310af5da7a8f9b323) (br 147 (k 6 11 0x25cb31163995e4c93d849411fc99424a0ccd72424b550a74a391f27d4a4ceb64256642646d90af5287f27caf918d12a662bb14a2a662599312cf1e2cc73296d6a7) (br 163 (k 5 13 0x57d14b0b3468973312eeb6ac64d97266a624c6d62e56bbf84cae5852d4d9b09458da871f) (br 171 (k 6 13 0x1155155b10f2357c47646b5a1623ab1a949b2e48a972cd5145ccc4ba247094745ccc4524753142484a8a98ac64b23a989238497c84a629b218cd57ec31f) (k 6 12 0x2175b52c99ab619cafa5ac652f2f6b0cd426ee1ecb325e1743212a5c6c21d664ba2aad86695e7f27288ccc53a17452d4d9bb85c99a4dddf06446473727a4cc579fe3e2d291c251d6c9775f)))))
(br 134
(br 108 (k 5 9 0x1816544e54268c756d56449c7b2cd0f452b24c937a2a6c509a2b9) (k 6 12 0x504a094ecd2bc9894a294cd4c652b4ab23cb442eca71fda29ca64ac8f254a84344a95da5249d835397e2752997c444c48b2653ab9))
(br 143 (br 108 (k 6 13 0x29a5987d8aa46a11099ea94081978f6a526d0b2861246b448494d425a25367b2714d6884b966d194adb1d2da2951548e7a4e9292eb418e8a556e4eb9) (br 92 (k 6 11 0x8b9a3310b699c244ca921f4ad84ab6344a15984f65f09213418aa464cc8b0aa7d117612fcd12b6627f0a548e12a09a28bc2c2937756d09a0ac2455235085b43d275148b0767d15ea4c25174ce629d) (br 104 (k 6 10 0x3351d09521e1221e3a2cc5f2b4996695e7f13784a628ea371508d214ad2659a2d493c256952499529292048f4391b20536a70872bc9b3351e2bc9b5a4cd1e491a65022531d49ccd32a36bb) (k 6 11 0x103099eaa44ad242742d5511853a991248184ab429a59cf4bf4e8fa2c25f9374d48d6a16691a7499246815691529cbb52a841f6525167a4a9095684ead4a509d2ed0252ab54331)))) (br 149 (br 135 (k 4 10 0x1311335c9024c94288a7493c2ca713d49d72d9) (br 147 (k 4 8 0x14a5cac2d94e45dcd15288f59c246cc4531) (k 6 13 0x8ac24cd5152313194898ca576263295390947531284b92138d8a8b0c24b0942a0ae4d1336161cc9eae51d6ccbc48e1266a3b5f0b918d50aaa98ddd6397d5ca2a524a5113665f47))) (k 6 12 0x4dc9bd1c284ad2e4ff2f45c15694a34852b59a8e88eca54952a124da9c4d866a9b2f84a3a2a509939094bcaf2a62ebb)))))
(br 133
(br 102
(br 140 (k 6 13 0x992e428b1b5767e3f93e57d656d4242ad71a198a316d99cd7759c3ca2ada5165221d298e8b99ac7c50d6b9f94347d4b17) (br 132 (k 4 4 0x4dc93a3f2323e92a02d3) (br 128 (k 6 8 0x4b427d670f48c879295654d91a045165248d41ac923535528d24650c68acd238792397c44558b350d1f87a46a5) (k 6 10 0x53c951d4348f88eacd2392a2a2acd386b444951f43652b912f4dca1ca5a2b691548cb359d2f49e4a6289baac91c9c68b4e1b11))))
(br 142
(k 6 12 0x23e8bc6487d0d254ad0d15b8c859c64a8d063e93a46344a8aae92c661f3d08ccf61e15b314a18ccf62e4f04ac662e1294ac64d1444d987d648fa5b6717386a4a8b891cf5674b63e87)
(br 132
(br 140 (k 5 6 0x9bd64a0a2f3d26e26eb1cd67b3f0a52cd3f9eae31f) (br 143 (k 5 7 0x48ca10b59493252a542b52ba0a472f0a6a5e6e4dd42294abac74d2cda73d) (k 6 12 0x8734d2327ab0a8691cbc9e894cdcb50afb49674128aa4c8e5e4a537ab94115e9ecde7e5dd3f93cac27caf21eb244535535292d4d3978a9cde7a16a91cbece10e4dcdeae27b375564f25)))
(br 147 (br 151 (k 6 11 0x2824b85585f5591dccaadfcaad9c9fd843454a59a7ea69a6524b9364d1536470d0a525e029fa46a6cf425ad12be9b25) (br 158 (k 4 10 0x1a3290972cd3f9494a9a923a090f0126b25) (br 74 (k 4 9 0xa697726e564fecf1147cb92230d0a92e61b29) (k 6 11 0x13f27f011fd372025ccad2547c5c8af43868a1ca9364b9958bfacf2322f4143e02534b921e4b590d36c8b5aae3fa3e878094d9297452911344af47d0f75)))) (br 87 (k 5 6 0x12a9ec644de5f1110f0109943886d652f2e92ab9) (br 92 (br 177 (k 4 5 0x404d14644be529ac951f) (k 6 16 0x3ccf561949a696a2a9283ca5b8b67c4ea5a9b879254344ba6e6f591379fa3e872529a8a54d5294552d282c6c36b32f1024c94a9503cc3eb252a6b7725e9e92a21b595288cd666b6d)) (k 5 11 0x12f5653d11f9ec653925a87ab29ea324a93d4655925553293650d25e80a3311)))))))
(br 142
(br 139 (br 140 (br 95 (k 4 7 0x28493b641d52e529371f14b3310e4da4ea7) (k 6 15 0x286ada6250a5210e4e9763e2e4a13a95b28529278875397662cf44e84eac31f56d334389e5398b4b09d316fac8b2e1a24c94a54aec9dbaa969507b5a55b41d3153a3e62976cd)) (br 146 (k 4 8 0x21c39b66bf8fb6494887265b2a7314bb) (k 6 11 0xd929c43d4ed34b4bb0d929c53da44b94b5f5f9315a55f5a857d7e9799a731a26697caf69833576d12e4c596c7c314bb84a622eda21749e9a2d34c52f23eadafdb307))) (k 6 10 0x455330912658a4e9074bd768aa5434d0f5398a8a976cd12f538d15d9254c5196ca2a8721e97848c94a9345b241e2abf))
(br 136
(br 102
(br 104 (k 6 15 0x9529662752321956d4354d3a89a1528d294ad2644dc6af20ab46cc507436ca12787d1eb61168d254ad29499948998aa9c50cb323c7f166a6a0ea726d1a40846984a75295b012324a91abb) (br 84 (k 6 14 0x49509434295235fa1e5591b3311b5151c1fe4a3ac5421ac25056d5dd3149c459990f41c7f3790f4b5413e9161143ea364a10c591bc758bc041457e69a1e4a51746932a7) (br 128 (br 60 (k 5 7 0x9d28a87a948d1171f53a156a513a55a354e4344d9665593483994ea91) (k 6 14 0x2344694a969643147d1949994e8b9251a168721ecea52ca43a91a52c64879a64c47b2965224b291c92924a828106290c4e98a591bd77489a4a4a3271)) (br 132 (k 2 3 0xab504d3) (br 64 (k 3 4 0x992344cb14bb) (br 60 (k 5 14 0x11706c451f49999a744e8fe4cd944d184538ca4c9d43e92f27c8d53933292622664b1521abb) (k 6 14 0x27d4e46c6454d4e978a23d91a3f964529311f51b291174951a41b15151076292341c6d45575928592b4c58c8ab86a6422e66a39564c91a11a916296d8a976690c5a4932132a72ee3271)))))))
(br 132
(br 131 (k 5 8 0x2b43ca7e52a745595a25d3b1524a688992955ad913abb13a39956c5) (k 6 11 0x52cbf12aa590e27d7e1f4772745a92abf574d10bb0688a40ab65e364c54ce4f25068b64c54a65e10e4a97f772a29cab2a4cbd419ba4f2b))
(br 147
(br 95 (k 6 11 0x2dea526c5e21c0415980a94ad284a94eccc50aa23ea52549a27f1568b89bd4cab9992f94a9c4cd3a5591e2048d4cd075392e4c54d41d2325c34956ad488a734536d9) (br 151 (k 6 13 0x94ad497284949b27908bc04a1aaa86436624055a54d0d2ae0e68a949509eaf0b9c04d168d35aa897b0a924054148e624ce4a48ca74cece29cbb4ce0e87) (k 6 14 0x7d2343ead459284d12a450a9429c7f488a5508bb6887f23db209736537bba46949fc6cccca7b3a1c80887508bb405a25498b7508f5daa2948bb3a887244fe4e8a12658a4a4a7b3a5535)))
(br 87 (k 5 9 0xa2c04c5454a2aed330a120c975d89d8a851234712058a950958a98b4b14528b2f1fe028a97687) (br 77 (k 6 12 0x284a3a7e83a2e364a1c888fc18d1bacc56713f9babe47a1c3449f989329509d808a15a9a2345b2bf) (br 67 (br 82 (k 6 16 0x1f417e5691e369cd22279315452969916a70a1539343da02949d5152020b301434f23e9329d1a256a028cb64bb) (k 4 6 0x1010794a51953ab44fd2f5691ed9)) (br 74 (k 2 3 0x2594b31) (br 95 (k 6 13 0x4ec0446602a74a40fe730fe692ac538fe81569423a8ad12ca14e9015a82b4c30111aa7039c05192c8e2259529d52929364fb31) (k 6 13 0xd94a44e94227481569e448a023e9423454950d3713a5dc344e8d12b9014552953976a3cc4959a35926268d8c48e0268a56869065ea521a4a44fca3cbce62532f2f9e6634b)))))))))
(br 132
(br 148 (k 5 8 0x5542b56a9199a698a75fc7c5a9a69193329d7f01) (br 154 (k 5 11 0x29cbb3160f3d18b3750c5552380cc42665de2dc79ea965f99a4395f19) (br 76 (k 5 12 0xd32acb50bb29e7aac8faa114ead13b552e4c5053aae8269a470114ab8acb19) (br 166 (k 5 8 0xbb5699b01364539016c9764ea9480a3e8a9b25d9a44054a75) (br 172 (k 4 5 0x2d4a93345092a68a32a5) (br 82 (k 6 15 0x1773d6349d33454555428bb2a4d9ba8bb4555556b1a46575ae89eec53a66a7341232405194e683a118da099a4ee548c86695b01466837d232b299b71) (k 5 10 0x8da74a72ec4f51b4e94e5dab43ca7aa92e441d279eb64cd)))))))
(br 138 (k 4 8 0x265294957359087c04d91b253b454a46a5331) (br 128 (br 102 (k 6 13 0x16907b144752ed03410a0aca9fa7b2791a9a464d349cf6c093f5368a34cbf1d45fa36632909d29d7e469692a64616498ca4a987a32a5) (br 147 (k 6 12 0x17d57427c699493227d4a48e833d0a59e95f7559c5393dadb1656ca7b3a1c4a4aacd6b62953f53afc29c5597e432ee624ba7f2f) (br 87 (k 3 4 0xd3a2a6287) (br 152 (k 6 10 0xbe39cf42956a55a1f2f23e29d3356cbe47c52a9ce6bf1415a6daa8a6a296aa69a1c948ad528c59aae4a68b59e88227b061e6ea438a52e57e9b) (k 6 9 0x15b50c5fd550f4653d2b2568879e9352957e978a54d702b9043d64c5274ad5c89d13ab95fa6c408534ad5fa5e9ed154b6d))))) (br 148 (k 6 14 0x5f21c9b18ab950d4b262cd27aa197f2713359262629a26cdd493a622146f52ea62bd3e4c7136b2636102f10cc55c99a366632513657898b64c55c898c659b1f) (k 6 15 0x4f5768fb4493972d9141364bb275715295e1656ca94c55c8bf9399a294b9234bb316b213aa52e4316b2cd14e52a83274c85fd1462976438a121cbf4dcc4af172cd9ac642951f315358c9732d)))))))))
(br 131
(k 0 0 0x0)
(br 130
(br 79
(br 85 (k 6 10 0xa1266859116690ec13644ea2a85abc6c93a53a5ebf08184a226c8d929c9d8c8a7454b9988a789c5c89a230f) (br 108 (k 4 5 0x5c93b17172599831f176dd) (br 96 (k 4 8 0x11f308de45a2ebb21b0b142204f2a7) (br 92 (k 4 9 0x10d09d84a663e91656c7c8ca7256c5d0f) (k 6 12 0x23c9d4a424a3647a52712a2612723895a57a044ea52a9a468ccc511098902891f6128885fa2294a251542cbb8ca1a2750942c40a25baa92ae40a8a8c88caed1542c922ed1588919446368691ea1)))))
(br 76
(br 85 (k 6 11 0x42c4f0f64487ebb92e7f129668fa8f21b2f086cdd19859194453a4dc978aabc26e7a47847a9c9d89847a9c9d8c885c651357c5c94a226ca1a344c129c9d366270f) (br 135 (k 3 5 0xdd434689bb0b48d17) (k 6 11 0x4ea1c868c1a3aeeb38ee4bcbc28cb597cdc91a17270972b6125c9a26c85795a5cc2c9d2ee32899bb170849a27134e5e4be4e29e4a52da2c7d278585a63209a66af232bb37468a228dab62ea7)))
(br 70
(k 6 12 0x1154645da16a910e8b92f45d4e85b442fd175db0453b646c848e4e97b65a23e9134347f87a2e42d0f4b9192245a8ce3350b3c8948f2cd2d4fe4bb4443d4a4db654e42d2921686b055eab)
(br 67
(br 85 (k 6 11 0x42c8ba2a4eabc16d0b34d1e34cbe378fe09e398ff274dede14789a9e98a1b274ae5ea709b1fd514d6a666c535b37748e4e4649b2be2e49c6c9a25c9fe5ebf) (br 95 (k 5 7 0x11d1768a9a62768223cb92751b8ec5c5c8e2939a72f) (k 6 10 0x1a66ea1b2f232939371be1697c7c5da364e85b34c572df3746c9d53c5c5a9668f0a71a6891134d68a3234622424891254247d152ec8fa4e979768892582af)))
(br 85 (br 95 (k 6 15 0x375138a93a539b35313a26295c54549429d36535abb0e36551b38334ad2e4ff15274d99b87f53cbc29e5e91c3c24694c2519444a14e9096c92f53c9c508a13454e2e5b23762b17) (br 87 (k 6 15 0x4c52b4642623392e9bb452b878da518cd2e4fe3762e8cc549b92ea3a4e0db395863286c2c222491fd0f54909465429d) (br 139 (k 6 14 0x1423b90b1b2aa8d650a9e329b8a396aa7988a78986898250aa28aa9cd91a30b37d3c1b3134dd4e29e632f04de3285a947d53a3c3354f0f) (k 6 10 0xea4b8ff154cc3657298a4e66cac4b9b24ec4d0d08ed1cbe858d93f8c7a16a51f51e294cd304a1444d942e1e23b27424cd1f65ea7)))) (br 95 (k 6 13 0x11f454bb4bc774dd2726e224bb09c44976771a6a7979bc98a128e95a9787e0af372e51b5d82ba5f3723e9b9cd1b539094448fae53a1731f8a8b9212889729d1ba8faed15258a72ec9bc548f46cdf17) (br 83 (br 133 (k 4 7 0x143094a426c895a8895995ad1232c1) (k 6 12 0x509826cd0d351a2888f26cb4c609b286c9c6896a509b223d1b609762a657a08d1364c123c9d46e3a24f535ae5e16a3c9ba2d9a68795c359a64ea371d318af43d6f26a8c9373715e8f274f717)) (k 6 12 0x6eb64bb45423e330b1b2364634ea2e12e378ef2b85c3c6c9764e89718294c2e1f1f22e284c14348bc661616a69a4e91ca515069c25314663f171428cc2d1226e4bcbd2742c40983175d899aa53aaf))))))))
(br 135
(br 142 (k 5 10 0x495292febbb16aba4aa315751aff8359c4653e94b34948b4d3ca7cfd3316653b0b4351e333d) (br 140 (k 6 13 0xa71469eabc169c5af75726743acac6a2ada9695ab9111a7936b197b55c8ad3cd3a8e94d8c9b5384d966a75dcfe50d4745d5ecd) (br 128 (k 6 12 0x29429e4e4fcbca31460d6a7946393152e25cfe45d4753d274a53eb90479433d5ca6cbfa4ea7946af1275e5594a4b9578a54a54ecd) (k 5 12 0x33488aee579366892f6ca52a28d92c61eb1a56ca572304d1182a766c94345294ad9b15))))
(br 139 (br 140 (k 6 10 0x4944b9ba5295a951e42955e64d2ea31ba4767e1834f4788f53ca1a733f4b84893643c75454253e14f9fad3434e55f3d053c9e33d0e7e929433047b375254f860d0d5ecd) (k 6 12 0x12942460a9a8a8c2b26a519b4d4fe0268d0457ace6691592b4d2d26a5657266a8b3709723c8727e126084394a9ac9ca686b5290f093360214b094d52d9ba4add)) (br 147 (br 79 (k 5 7 0x91983014dd2524a9ca1a948cd2ce0221aab93d82a7) (br 87 (k 5 11 0xb54cdaf65d7314165d7353e5e438c166c053729e4252a9e99b2b18325) (k 6 13 0xdd0c5a57bfb3aa6bfb1e43509406eea3cfc4fe023064a9592b4966f4f0ae1fa8e4fcc143a3c292bea12dd099525096e9669fd04c3cb602404d14264a4b4d33761b2f))) (k 5 13 0x10911548d2b84ab22bb25a7a8b3724b77109549825ca5d4712dbb98765c874ba8f011722e68b0d))))))))))
(br 106
(br 95
(br 128
(br 139 (k 6 13 0x1150af25cfe21b56227065dd55670ae27d76472364f96e14d0746caea11374a59a26c9784a4e6b135ab9358396f1f) (br 145 (k 6 9 0xad8d61bc5956a934dc9ca09074dcb7929371fd0745b3437abc928a64596a2b88b5bae4a0a7227c8dade6e4e52b4dcb78f89baf49bd360f09) (k 6 11 0x4dd351079399b531728499ab721e9b889a2b3749d0f9acec4faeeb5a26579251365995eb522cad8c72743c87a4e7641c972cccd4556f11)))
(br 140 (br 80 (k 5 7 0x5b89b91b644752744db3170bd9196e8bc7c45a4b15) (k 6 11 0x45d1f22e254ad848bb0e24ea7cb3424839662c91e49ad63a49d091273b4da26d913b498a520e9315e4621d290c71f3662e45412c8b4b91ed91d56eb9)) (br 131 (br 136 (k 4 7 0x109505171368995a86b64bb23b15) (k 6 16 0x49c9b0d397ab7174fa5a8de4f50e1224dc94b9919252d55997c748ec5c8bc4c89c54284b12d63b0d22a29695b6583594bb2f7152565dc7e5e9a95f5348929ab10b131aecbd9191547d615562f09)) (br 137 (k 5 11 0x11f0dc4749c4bd05475156ca52848a556ca188a1c246129ca2250a7c889b317) (br 143 (k 6 10 0x1150b98e99a93ca455c49d9d774de4625d379792b46c7f5ba2f0917a2dd17848d2425222dd1753d724dd5325cb94da4ed9) (k 6 13 0x15108b2d5724d95e668b12ed0f8e96b93ca4a11252d54f5c8b54964e116a12e4b58eb6427e46438d95b82c54a59ad2a6ca4a0ac315978bb4a64f0912733652475b311))))))
(br 92
(br 131 (br 128 (k 6 12 0x205472dc5bc951f24e156871044f2dc2dcfa369e6b22be962b56251caf45e273515953e7aa595e464266b2939133d4a96229e8bcf5094659b23) (br 108 (k 6 12 0x58a4c588bd9eadc4b897a591e498762daf616647a26875da572f07b4b88b46d6f1716284a1a8c92b23) (k 6 11 0x1851758c751f4548ac34a192f48cb759a1a48d1724697d1d76ad9233352f45e3e282226a292cbd3545e2b0916e8b91748d765062b19))) (br 137 (k 5 10 0x1358094aab4bc27e8296255d1e4e97abd1f27264a5f17) (br 134 (k 6 11 0x123454b307f9495e47a1623d432ce5e9fadc57c9c97895a968dc25274956f1f2469795e504535ac93c956f0f) (br 151 (k 0 0 0x0) (br 143 (k 5 7 0x91a6b0142c3da165d9371716691c3c8b9272468a94b0945e32b7) (k 6 11 0x246bb2d42ce168ca470115e3643f90642c874795f019b9374acafa39259fadc4648cd3d1ea188f9b88f48e5654d23929251668aa47015bc3c57ca5cfc92abd0f9b880a6c83496864dd6f17))))))
(br 89 (br 131 (k 6 14 0x80cd44ac7484a4e4451e57c8cc190949d2e3f95e4255d51d154f414b6b5d896bdb3622286dad9b458a5a5b650e1fcaf91cbc8491d8aa7a21d238093a202892a51eab08aa1e3a5299a2c4c92a612b7) (k 6 9 0x12f2128fa4e22d096cadc64a326cc3c50952af2469a9093356e3361e2d43599b0f47d5f0113e20297a7e3e888649429f5ad3b4bd5f13)) (br 128 (br 77 (k 5 10 0x5090e4bc5c4bc7c44ca12555e5892e43c1c1128cc5cad4f91e57b34bb) (br 74 (k 4 7 0x7f1852250adcb115ebb) (k 6 11 0xb725caf19aa10a166c7c5790e6b10e16ea157a1224645a859b0721e8f89d9573f8ba0e45d771314241d9a2c4cd848bb89a0c2f53e4b96a5da245795a2b52966a122ac9f4a6268f))) (k 6 10 0x2c6122ed4a6692f4ad3f49e76b72bd0f19a93899244894561222eb7589158885b91f092949b6cc1d13)))))
(br 100
(br 131
(br 136
(k 6 11 0x92a9c29d499b9c42ed1353c650d22453a6c8a9761cc895393a86a84425132ee8e4b51d4262ad125e8ea4e26d0945ca75889756e26c5)
(br 139
(br 108 (k 4 8 0x11d454a5426365da26a7) (br 143 (k 3 4 0x26c539ac5b16ebb) (br 138 (k 6 14 0x12f2dc6f34450a4a262cda1c93132ab5acbb46d722acbb46da22bd8a7f131425a24a912508995c98a6d24a6898a5b) (k 6 10 0x1567f16c8eda5570bcce5318ea5a15ea724e13471692d5314be3a9a9479684d9fd572464ab1091a88e2578911b52ec5))))
(br 151 (k 6 13 0x84dbc629b33754d2d23f0d1662ac995954e29d264e843abeb92ac9d5d8a712297628a9ce5318a9615f4b954e3e869b31d) (br 154 (k 5 7 0x21c58aac5590ea719a58942b716e45556b33142e6a262a3f23) (br 145 (k 5 11 0x43cd115e29eafa1caf5caec8ea5a8cd1c10e7f2bd1b43576b315e5999b1f21a9bb648f95ec5) (br 91 (k 5 7 0xbb3651522a5da3e9522a6cd2c424d15c94eb111f4354e4a966cd) (k 6 14 0x2ecd914298a9c19abb43cb129d726cacc3c90e29d2a2a74d1ec8558a4c0bb59d1cd943d7c3ba1a2c8be358fa4a9362c542264978a84bac5666290f21e3fa654eab)))))))
(br 91 (br 104 (k 6 10 0x8acbd271628a9773717c4a51542e5e93cac82893978578f29342c53a59631f0b958acc4745f2cd1526f0943a3e4fd0909541652a3cc4828f243acd220b159a2b1d1326d1d572a7) (k 6 12 0x4dd272bc8da2ea1a72a594345e0b1f22e4ac3c4265285a3e2e53f475270de84ac51f454328fa54b656621d095091947d1509f42e6e4dd1542c8aa172b97a1e8facd4f0d)) (br 83 (k 6 11 0x226d1226c518b0d15e87a3e46c55a2f135c92542d3744c92a2b172262795e97c9d0f0de3192685c7da212239a5c954558a99) (br 79 (k 5 11 0x2c5110448ee4da272542a324bd324bd0f88b150d) (k 6 12 0x588ee914dd271fc11250c4cb397a6492a2644d7247c5cc4e5f1708994259cbd324be2e8709b2cd1f434c544e4b0f089cbda242e1a26e89a572f628a3b451918b138b91987c451b)))))
(br 130
(br 91
(br 134
(br 143 (k 4 7 0x2e56125f2923a91c656d14e5ab648da9b27) (br 135 (k 4 7 0xb5162d10abcc55995ab729172d9) (br 151 (k 5 12 0xd1098cad4e50d664c54368d2765d7e2aea4cc527b3ae7292ec8e90e5cb64689b30b) (k 6 13 0x1295fc29e52b7a7b2b46c42c776892a5c82448768cfca54c4b91a25c94a85a3c9f53858b449f92b46cab2350b4793ea722d6608653b65514a57f27))))
(br 140 (k 6 12 0xb92b45ca62a71b268accaf135bb868ddeae46d7fa3a462bb57b090949d6611b688963ddde871f27c262b98fc5c53859a47276ca2a12bcdd0d5b48d1b8fa2ebf) (br 156 (k 0 0 0x0) (br 143 (br 104 (br 141 (k 4 6 0x149316bbc24bbae4cd0e66cac25aa1327) (k 6 14 0x2565d9778597cb085f5cd8c4bc9c4ad27424b95055fcd8f64992b2ee8e8bd0c2da165d90bbb85f14cbf25884e457f09395916a5a16b9b18bb42d5f2f15e939094c6c2be9314268b4d)) (k 5 10 0x10950656a1ae495a872924ed92c648eaea1dec5c9b35b2bf1b)) (br 149 (k 6 15 0x1154451b48c1671d538b35897688a369191d4edb229b7b3662a4ed6323d0985cbc216af4788753d1c53ab627ea72be8e4c5265897685c9c598b2cbd2753a2a859b30f) (k 4 7 0x24e8ba8ea72b65997eb122e5fcbf97c54bb))))))
(br 94 (k 6 9 0x91444dd4644bdba8dc7c89a3f1743c97a7247e2e87a36b92566e84fc4d1947e36454b924c6ea26b15688bc6622bf) (br 85 (k 6 14 0x10d4765eba90aa6a728f16a68963111625cab45d9726e8b92ee329910d132a18f689b465e88abc5d8ad2e6628c8a72b4b989c5c5ca62688d156a22a6a1b0f) (br 79 (k 5 9 0x58a1b1b11789a1b11052ac57e86a3254ab42c4a956b7447d6699) (br 76 (k 5 9 0x58abc1632f57a77134645890b1a284a329353c7c89a328fc5c94a230f) (br 141 (k 5 9 0x58a5e9d9bc5691e63097b463e8c8b16ea4c47a1c49a46434939792f8fafd17) (br 136 (k 6 10 0x4bda24dac497a9c53a326ea4c2c48f49a4615a86927293651597afc5f8d92fd5189a331724e989bb0f) (br 156 (k 3 4 0xb10b156afc44d6317) (k 6 12 0x5251e869495c91310b47b46522fd522bd1f25d171729491ebf849b32f1a24e9722e54e24f292e51312f8fc257eb110d425134657e126a78fa1e2050d4655e226b18b8f629645cbc4b9ed1f43)))))))))
(br 133
(br 91
(br 128 (br 83 (k 4 6 0xcd2e44793e2e525878cd8facc2cd9b4d) (k 6 9 0x13748c4fe6e4ba0c254879ba8a578566464bcde128f21e254b111e9fa1e4e27d270de68a4b0f6689f2fec793e47cde12b3132a0a4e13268a2eb94256257894a4aa697ab348d9b1f)) (br 134 (k 6 13 0xb9514cd23c21c9547c9c9f0d19b972af09c8faa0ae4af536b2a296a2454536468ad64f3f1a2598ad5cc4965258a832b5ca8a2b4b916729668b9578b393cbc172b12564e2553d5363a4a59b1f) (br 143 (k 5 11 0x9533517094d34b30a74a92f46d9aa5166b184a324f54b14b4f652a4adf4d14ba6d85254e63ad1) (k 6 12 0x24e87acd5b12f66aae48e129fa8e8e93f5364f2b0cd88a122b257b34bfa5e57c249795f3b49e4b3724a2bd09282c3a121b2b325d1548e4a28b3f8da72b99ba2f19))))
(br 94 (k 5 15 0x16397c251d43d112c5ba8ca029f11e97a1c97092cbcb162abc13ead2be3f17) (br 88 (br 87 (k 4 6 0x1326724b6b1ec92cbc29e6e19d6b95a5f11) (k 6 12 0x6ea7c2032d5053788a369ccfc86cbc6694a2ce1214a6eab45ca654e10ab94bc7c27f013754e4f92527e3f172028f85692933c943990e8e94b114bd4f0f)) (k 5 10 0x2548753c9ca373f27c86cbc23a93a3e4a564c5336229793f0f10d97abc27f1b4bd4e4f95f17))))
(br 136
(br 91
(br 128 (br 87 (k 3 3 0x33450906b1) (br 102 (k 6 10 0x10724ab30ea49aa5170b341d2227c7146a9c1bd1734952ad0de45a0e8b94eb10fa8ba043b91e2348f5492653902428935888f29cb124d5ad1) (k 6 12 0x29e3645a5622e87cc54d48c972ce76bf1065994eb117e4191e5396623ca3acca709645a56bf938bf24eb3a28a72cc5994f279da1c2850e7d))) (br 134 (k 6 9 0xa71a256aed2f14e59853a948b14e9290268b357e29cb32fe4f2917e4dd0e4794e5995a20e43962a72a458ab522d9) (br 131 (k 6 15 0x14b2acbbcac29c9594ea1256ada3ac42659aac89bcac8b52cab8495e2a655b463b1508f2443b6ed9b5ec5b1ed2b9883da56ad849314663a4ad2f1ee4ed91a2132d166962508cd2c55abb) (br 104 (br 140 (k 3 4 0x252a7364bb) (k 6 11 0x53d9cbf25ea38d993a1f2b21f5b0bf52a1257d544c4af949768ad248b8fa2fd4a253316695f4312f23e62579315552d948b15d83ea5a66cc62a10f58a5ea56ccdc3350994847adacd4c5098a9b325)) (k 4 6 0x33462c834890f8eb64a1)))))
(br 85
(br 88 (br 87 (k 6 10 0x28693a1e77050c05138ba1e9b112405422395324a6ee05134fd37071a249477344f6225ba5d09b285a222ad1244b56ea644258a85) (k 6 11 0x26c4d95a24a9b49d134258a9f21c9f93e50d3744e2e9787f4bcce3150aa709b3f88985e599bc84a264d9fd4e29d279795f4fc59cbc6f29c8543c1c41cb366a3a2d52243859c053f0f)) (k 5 9 0x113336028a98b070ad4da7d0f04dc2f44c25012058aaf))
(br 82
(k 6 13 0x15b0722abf374226a1a6f1743caf6897e2ccad9588926ea12b498a934514256a049d8386c95b371cc9d46dba17e57ca61ab1)
(br 79
(br 88 (k 6 12 0x1154a42ccbf4d92213653c5d9a57c043162e598892ccad5f83db155f1314e5f8a713253994329665397e389244c95e6e2b5024eb745f95f0d) (k 6 14 0x4bc62c3c13b136295a6ec5c4ed1b93aae9b8898b67113b54e6e87a2e9b23d1b2b89b46c8649c9713baba373743c9399c45a3eb64048f4995abf))
(br 76
(k 6 9 0x24e899364399b0743c44e026eabc4e8932271725e9ba57075390926e4ec1ca74b8509373b936d11a280a9c3366e4eb755eb1)
(br 88
(br 61 (k 6 11 0x86accbb129284892a49322e9b68892a27172464de2f0726e41cbd8a10e46923374349ca75baaf0de34513374c51ac9fc1cfe1cc91978c506db4b44dd09462a455e97) (br 86 (k 4 6 0x41cdf1724c3362e49a9c91a2e84a26bf) (br 66 (k 6 14 0xb343c2be522cd07c1aa6af97a3450d28483d4d0e2588731cbc21d7e87cec25c915f9125098a21ccd12d0f59c8c2451233507538873354216c8b46d8b1711743d07418d13354e2451d4257e93) (br 46 (k 6 14 0x20e20e4ba8a9b28a83abd093362e15e933365e9189626c230dd131051d15469424cd378af334c671) (br 41 (k 5 11 0x2fc22d2b51d0f070a2a1a4ea1cbd18e0f2308394e9b07f2b84e1fabd09334631368da1ce317) (br 56 (k 6 11 0x2bd0f15e668dd284a743cbc1ba875fa1f3b25e5fa1e2bc9b4260e931095f89b4b8873349d87835846ada565dc1c7726d5f230cd5392e26caf41c50c4d095f84bc4d076885fc4caf335ba3358b17) (k 5 7 0x3343290e59d144988a43a043450e53a2f370d991a5f0d)))))))
(br 95 (br 139 (k 5 13 0x15d529b22c7f25caf044c05525093a629b28a9c4549366f2026ea4c80a2b07126ad) (k 6 11 0x4a49d4544ba1e405152be0e9326e838b5a990743d37df8498fd8f1bf36bb866c65694e4838dea936515a09514563b230569bb6f6ca2a44e532f)) (k 6 10 0xcd093c958a6ecbc2cd0e1e526274c515e66c565f07057b1456a6c3da5ea1376264bc979baaf3360e43c5c3750e3c99b0f))))))))
(br 139
(br 91
(br 95 (br 143 (k 5 9 0x1a25cc74a533439c240dd571723ea5f1667c5c8d91849384a5ce68b16d7b) (k 6 10 0x11d1b253c65251070123a929b28aa6e34641d9c98a9a4bdce02101259cc8324ca9a869ba9e0f1b12e4c493454978084386e259fca191d4247643a4e0e8b0a2a129329e0e29e334b)) (br 131 (br 83 (k 6 11 0x7f4bd568da3e459cc41976a595646cab63cde08619aac5b22cbb14cfe97a1c4550155880cfe365f) (br 86 (k 4 7 0x12f25484ac45e93258ae48f9625da9452b34af) (br 104 (k 5 13 0xbe258e6455013355e438b90be57a07367b62c6ca8e8aa036b16c66a6ebb176ab0bf1b) (k 6 12 0x58a3f092bc398be1fd0e42501579152751925e5890ed9a5915367160af4bd432988e419eed608339c7d161fcc5cfe3640556b9)))) (k 6 11 0x2ee4a84cdc5f46498887cc686173254266e50cb92873159e32a7017d2a3c9627b0be5b29c53aeda31f0af56891508992c572424af50cbb21d0617266c5498d9cba97d4e2ee3f01)))
(br 95 (k 6 13 0x406d66b22d3b2869b15348c8ca02714d85c9b280a627149871358b621c388ba84a4d1640583b5c1c2749726ca927e026e89b2027183c6c579063745c95f0141d1949897aae45a4d7b8f93ead) (br 79 (k 5 7 0x6ea64c54bc80962949133989b55ab42c487336031b) (br 67 (k 6 14 0x2ac8324d73071565dc4c08b98aceb983a6c0fe278f701202b10fe26d730bc6b3dd1c126d24c6f71522a8094e0e404e2454934bd32a143c83906af) (br 135 (k 0 0 0x0) (br 131 (k 6 10 0x2ec4dc7d2f53c5f0d62fa4cab13a29647ef6b59ec4b5c8b1314b955abc578c51c4994d9062bd5a6f0b926cf64c8b946d5a2b455ae55e7f) (k 6 10 0x11f44c44d7254a6cdd1721be26418b91729b57a64265bb2f27a40565236269789bc052913641ae52e1acb126d2616235aae33a6d56ad09b52d674de031b)))))))
(br 91 (k 6 12 0xc8aeab9173594bdb22824cae5098ac1c5c99a97c7c9893a8ca848784bb65158384990925d2d5b2132b8fafcbb) (br 141 (k 4 10 0x1130bb2c4c584a82989236c923315155fc1c9f) (br 131 (br 85 (k 4 6 0x4896309504314b1495733117719) (k 6 11 0x12eb921e4793a8ca843657247acc11695a1cb15c8b16296523cb55fa4c5f8599b287a3d7c4093a3153147825936bf3346ca1d73230b8ae421d428f206124e5b2364aea9e92ae6632f)) (k 4 6 0x92c7c2655f2f12792c3c21c6725c97c9e4abf)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, false), (111, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 115 238 (0x200040800000000000000000000000000, 0xfffb2482000000000000000000000000) := by
  exact (br 94
(br 133
(br 130
(br 140 (br 96 (k 5 9 0x91272abd4d6f27295a46b7a3c366a2a0aaea1a733729e9ba76918df9aa731b19653a6f29) (k 6 13 0x810dd05f59e466ee0502246df4e6a237682991be2dc93275329113a5292646d66584afaaf392b62a46d3937e46a114248d6e5689923e48e9e8362e365051765ae4b5ac25054f424b58d8b757e72d9)) (br 108 (k 3 4 0x4ad1f25c8da56dd) (k 6 11 0xa1a36505969b94f0fea2aaf379cae411337b08516c29aadb375c939455852ccb4c7e7a27b3910248d42a0b2c91ade5709252c1095a6ebea46cb26e93a8691a3f1b37e1258972dd)))
(br 102
(br 140 (k 6 12 0x659296f9012ec579366b5764a4dd29888a3a7cdf8dc8c5de022dd1b32cd35c91124d4244acc4ea36a51522a5a646a1250c54919061e44d2eca59b88319444a353b4765253d1f37e36c1) (k 6 11 0x143254749291234d2d24b0f5cca43054d46c94c964617254adccb3061e152cb46da630543010a114325405a653515a090191c244dc54d1529928a6ac269ca60311))
(br 88
(br 128 (k 6 11 0x124a14ec9b849a5d232cd32408a7c8c51246a58f65da5d1f2509951e3eb78994fa9e4286ea6c9729cbb47c6c2d50fc085a25cd223d22b6b04497021696748adb11) (br 136 (k 6 14 0x4fa1ead1a6c513e2529b994a1c289b994c5d493bcb92d286c2425292048f27d5b250a2c8d6f1533792912bc98ab0d3c4796d59d759bb744b64ab098a879bb430bb2be6e47a532b) (br 132 (k 6 13 0x509329b2cc7920c8d15a8d9be12edf9589320cc5284ad535152ce4ad31321369f2bc33a365690b4f37e4a1729924a94a6e5cab4df8f92537e57231be9ed04479254c912b5) (br 108 (k 5 11 0x1954f4ac9ba3647ab447ae6821452e5ba69d06c22d673251452464a5cca42a34f26e4a959731d) (k 6 12 0x1a691c95354b492c741e4a9265952d36d2445ace64a4952b4f4898eb042ce2e61e97234568ad1673d4ae8ad34dc87a969bddd3b136a2922b59289ea86934ae3b29)))))
(br 158
(br 60
(br 132 (k 6 12 0xb2a44611024b8c251d4d4a66f6123a9295a408d24c83a5c8d310249b7519c48dd074d34de9aa122a2452e5aa3341) (k 6 12 0x4b5654745864a9ca5a8ab0456a3630523a9a8a9b8a164451245412829ba3ac18f89bafac12a4b22448eb05ba133412da52a3ac142c64b09226088123ac11663329))
(br 46
(br 96 (k 4 8 0x9bc6561505390b1e0633292731512ea5) (br 128 (k 6 12 0x3755712e91967251bb61535434e425c8334c8befc2ef1ea3a2faf1379f4782590e2bd3cfe53cd3bf82b5f53f1b166b7) (k 6 10 0xca5aca515089488ca456821737d534a6abe816045ca366fd05ba5ac2446ccb4ba468a8972cca526add24a52c8d154889b8a381092a471e2bae6e2294b94268319)))
(br 39 (k 6 10 0x48912a8903194e4a3903090cb478dd2d53e2d4d3a7891c955f0116a238a22d8ca0ed2e6eb0424aa121e81246322ec895853960a5251d1f37cb7848d7a8f4f43e0287) (br 32 (k 6 12 0x4954d50ca7c6cb710e328d319682418816e9425a96f092366f827d32cec6cdf3585069eafc8d1592c648c8bec6636b0b048ca1e2bcdf45c87a1da729) (br 25 (k 6 12 0x2ba2ed316c405a66596613c8c5799653ad460a02dd11e3d8c6169264e87b37d1f13a5c608f665a468b8fe3046eae5558f91e4e4ad32e9e14319305be3061e87) (br 18 (k 6 11 0x42456a73192132940450a021d3042734f808394d6129f21e6fcec80a52a0a5a848b32bc60a5e3215148a8240c650915f016987d2251911ea793e57c05095a89bb04b94248dc05ba6b) (br 11 (k 6 11 0x26e4096b09505291965c57da8881a0c64204b59289f8d94f65c044b96a6eb043746ea6ea12d6122d6822859135245dc551506329488ccdd1b585394a5824ec21a8f4f43e0287) (br 67 (k 6 12 0x9ca5a8ab048793547487dc5425f6a2a092537c59ad35725b1b489574953946d3760c642463260ca45a93524d425b8dd308852b4b70ce8f47d030913baf8c10ce48aae8fa7a1f01) (k 6 11 0x29f0118252966c284cd3d1f59e4627e2b190963d92613901244c14fa5c8490248a8294891a44818c8af80b4c1f582489125492532e0220612b51022061227cdfa097251d3746d616093746e02dd)))))))))
(br 60
(br 165 (k 6 11 0xa0982ad585b253c99284c19ca132524add24a969826ca533714260923584b0a4446e5a9cb06ca123c0a45a158496a2aaeacac1948aeca51d4b539b890f2949cabac12cf232c6aec568319) (k 5 8 0x37ca3dbd0f24aa3a669dd3cdd14784a232b19688abe47a1f37))
(br 161
(k 0 0 0x0)
(br 186
(k 6 14 0x12345e8299a7725224ad276dd22287cdca7a36a3a67012520ad6cd055158529141545616ca52a92c2c14246c972b0a125d929099b8a790b25534b6b0494c6e034b)
(br 165
(br 46
(k 6 12 0x10e2d8cb1924a972330f1526cab6a7a124e6aab524ab0a5a8aa12dd2329485118613371728c94184a9f1f06543cb58c9bac1123534b39289f47e362444d2958301)
(br 39
(k 6 14 0x2dcdf46d2513eb79bf5728f7f59d0f56c45d0f8c9bb5510992a726f9834f119375829296f3725a94a3a2e64a609bf1f29e4784ba3c85929376091f53e3701)
(br 32 (k 5 7 0xa0c94c14a48498296a53370dd48dbe48cdd4564a237354743292f2960c6429f239294f47e3701) (br 25 (k 5 9 0x5dd172bcafa1eaaab68715e465be8dd3c84a5292a5b1f11b9a94a5bcdca7a4a60a3701) (br 18 (br 128 (k 4 5 0x9747c9447a9e8fc6c8d966c1) (br 155 (k 3 4 0x23d8129529) (k 6 16 0x1972b423eae57a6d7f22e5857759d1b4a5176f85fb7afeaf95f1943c8ba1f5b08f19e4a56a36465be609bb4f24a9694a306531f))) (br 200 (k 6 14 0xdf27d7343cb6982b9ac2bf91ba38df5fd6f17ece6b0df46e325851b609bb4f56d552365b9099291b60c7c8ca5284cdca694d9298227e3701) (br 214 (k 6 13 0xa0db4479196fa1f675fd732d2a693b4b5bb612529cd6c94a735524620523929bb4f2129294594a5b1f119a396e52cdc6094f47e3701) (k 5 14 0x37d3946d255fd6757d0f56d551b260a369cd3ca0c7c8ca72aaa533724a4dd8247e3701))))))))
(k 6 11 0x5dcdc8334c6586747d7c284dd2d66e6993745ebe7f2468da8e9991b9d91195d3c4792328b11c9b124ced64deae4ae9a23d6b55d4d5693760c3c4ce32a78971eca723c84b2e56df)))))))))
(br 130
(br 108
(br 92 (k 4 9 0x9f0711456648a4648d3a1e4834f94ab7) (br 110 (k 5 8 0x4092744d1e48d179bb049da7249d179ba4689a571109b4ed0e91a2f1b) (k 6 12 0x4fa2e91c6c9ba72b7304ceb12b09354ed374ad232d62056b29888a3a6ea2c46722d471224656087b2fc5391e4893a52adc389129f54c529652354127f434748e3719)))
(br 136
(br 140 (k 6 9 0x54d410bba895f269a1264a9aed122258249d1c910fe305765147d29498b051220c49c4c7f4dd2329) (br 148 (k 4 7 0x16b4254544c32d3e2d6769196e6855b31) (k 6 11 0x11375113a12bcc12641428fbc884872a1c69321a6479ed1b12512bb069a865099a9dcc49cb768eb10bbb0939aa9bb511091e539142c0923559b88f27cb76653b0b755e129ccde6315)))
(br 132
(br 91 (k 5 9 0x2b4b327c8ba9c98a74455232477b5d9614e53a2751f48d6aa10b94a5265845d4ea4499) (br 101 (k 4 5 0x47d5f1768ac5c5ae3e8aa5323) (k 6 15 0x5d2f35326e5cc5c9a97ba3a7c50d7f3f8b64a68a276ae2e88ac5cce0bf5f13a9f2bd3f3d90a5151e5ace44d4d32da8ca7e8eb585db762e91c6c48e2a2471f49889194a12353a4c6525393128562df)))
(br 140 (br 92 (k 5 9 0x9f45ca72824c93a8b95753adc4494f1b22b391128aa2ecb) (br 96 (br 93 (k 4 7 0x4594f571655ad32539378b9b45b) (k 6 14 0x9f48c224a9a3b3d594da1133d2056a23b472d96916ea20f2419b45b2d652a72764fa466b24616ab754c9f45d4e35c7c4594f150b0c7d029ea2a4551e1be4cc4ca72b65293)) (br 72 (k 3 4 0x9d16e8d93a99) (br 80 (k 6 11 0x2721349d389329e939a8a9cad11eafa7eb7939a8aec48d965b9454ddbe4ea371f27227f3ab095b15) (k 6 11 0x2ed2924cdf274a182c9029d4a5be9c84eb7d4312483511264e8818fa536127e599ba2096b4113a5a86f86f511e4b55063e71))))) (br 92 (k 6 10 0xa7226a7a2e9ba56b122f1516120491459612453250c40add4f2908d9971f4de534113e8b841d5c22eae50906a745d6e9c99731) (k 6 11 0x139272349a652e869ab7c6e8e25691b103575a4b59c89c8f2476765b89f2dd1f6128e9e8891e63e5dd4c48d129cab33798b04b0853ab4475125bb067a0a72d4df448ca48d5ac1988fb29))))))
(br 136
(br 102
(br 128 (k 6 11 0x46d372a640a6eb0a3646f12a9040a9aa9a9afa136a99bac3695e42364aaea5ab097f2931296ac23058d94afa586da8d8915851b4a6bb19) (k 6 11 0x2ed15091a6f335894e205768a8d32fe53250bb4cd152668ac24a95085da2b792444dd1b8a962a938cc426f792449a3a85998254a9ea21f459949512651b4a57719))
(br 137
(br 139 (br 95 (k 3 3 0x34c24d3e8b) (k 6 11 0x162ad5cc9997694cb445a765386b578796584789637e6ca2a538954d77191374a5761ec6f5395e404b14fad42bccb478bb408bb27d3b32e6edd0f69d8509ed772c5374a576659010f7291cd3ed3)) (br 73 (k 5 9 0x57d074fe324fe5a5fd4ca2a533b08f4a54554e3347) (br 79 (k 6 10 0x53adeada2cabc6ccb1a625cd366d1b8c9ba9bd1ccb8c5ada8e999534de0258d7c58947948ae9ba373b) (k 6 12 0x16f0978c9ba69cfd5f14794a6e12e6f95e539ed0237e36236bb2ccbf258df29caf2fcae34c6b22c7b29cc637c5d92e539ecdf3b))))
(br 95
(br 91 (k 6 13 0x8d54cb52943ea7e523163291424790432cd361229b22d3b46d3e23c8d27d5ad920262a842d8e68da5641d16a9) (br 79 (k 6 12 0x2448b2d6458a6a19cc4599448d434deb6b7c6c246914d844a02dd45516699268f08b24d1f0711e11293a2e8f458ca48e6e4dcb69da368508f45a768d8caad) (br 139 (k 6 13 0x9daa454ad46f112a52bc8d85709d234795348c7e5160e2588f439412350a9b0838d8872bc839d91b50d074db4ca091a43a2c6f84dac502478b1495513668a2965293) (br 145 (k 6 14 0x15140458ca4236025898a6caa221e6e3668a94a6c21c8541d36699664a5275b26e2b6533b10e59926a0a3b2b2029ba331b) (k 5 11 0x52a6cdf22c5885aa6c830568db4c8b3888b5160e6f95a284ad5146fca5273b)))))
(br 88
(br 79
(br 200 (k 4 7 0xc52b450c04dd08f50cc5070a14d929c5ad725) (br 207 (k 4 8 0x20eacd1456536358f7374a44da3d1b) (br 214 (k 5 9 0xa89429b1361992c6b09b3991e4def67b11f6b26e94ced1b) (k 6 13 0x21c9b8b5949593991e43a6d7b0dd4d9ac56cca3991e1cd37bd9ec1cc8f3d8dd2ccd76b1591e4499b959126533b18ab695a80c6c48d0723d360d856358b334ed616b2926ea39cc8f3d9299da37bb))))
(br 139 (br 131 (k 3 4 0x69d15531235d9368f) (br 155 (k 5 12 0xa910ead2a69d83648c4e1f90e3da6c438f65d91e831364190e1fa1e6fb4c5d8832ecf6af136a7) (k 6 12 0x87dfc91db4a71294d92956c9469dcc4b662a0d845aa4687d6cdd2c2a2a374f1a65a9ba87d0c496a6b08d343e5248cd329e3701))) (br 145 (k 6 16 0xcda6d5b24a839ecbb24a95a63290a39bc1b09c4b4d9a65988f5d8a8c95471e4ad3d90e2ed474ceda4262b370c89438525262ea487e5c87ab64a3169e2b6c54960e4ccbb365474a663452031b) (k 6 10 0x107143312b4adc045092e94925405074ada654dba50cad2254f41e1e931a68784499c531127b9ba8a2d50f4b652405438d9454a5273b))))
(br 53
(br 67 (br 186 (k 4 5 0x1a7252249192e4fc044deb2dd) (br 193 (k 5 12 0x9bacf3f6bc9fe7c5f25c7f1bc69ad6a99269ddbc4bd3cdf) (br 200 (k 4 6 0x1a71724c6fc8c45d1cb5926a9a4767) (k 6 12 0x4bd3d3f37c17d3bb78fe1076f4f89492280c64a95467e2d4974de9e6fd649f8c1204918c96f699be5484bd3d3f37ecfad28e91a2e10248c64479bed32a6b39f)))) (k 3 5 0x8937428f7754e5319))
(br 46
(k 6 10 0x6cd049daa6571ec365156e84faa63dca4a2cce320f64553ed313e449ba3fd7c94875244899992580c64a94398b59)
(br 186
(k 6 10 0x1b28ac948926646e2aa12666ca2add0811964a449155089ba62d92ed156e92923747655618089bac28dc5491a369b91d98b644de63334a43daa6a0c06ce87)
(br 193
(br 39 (k 5 10 0x2dd190a7a6c972cdb28a8cb5390f53e02404dd4944cc653124687ccd07476b287) (br 32 (k 5 10 0x22a6cadc8a8b76ca025385b9a64dd0457176539128d17baaa8b53476b287) (br 67 (br 172 (k 6 13 0x57d0f2c25556d4ce6e8da8b411365ba0e7b0e6a2a36516828d0d343e2eaf926b5a77bf236a2e2492a6283a66b69074cebaa2d4c91a371d) (k 5 10 0x14e599364ef7e8d10fbb9ec43e5240a378912bb09339b933a2d049da375328e9da471d)) (k 4 5 0x12522499a2aa11a68ab74bca5319))))
(br 67
(br 200 (k 6 11 0x2528ac948922aa1252a3b2ab0c04a9b744492594a031909bd1cf6af86651ed6a98a73656e4a5339197b5ac8b4ad2767) (br 207 (k 6 11 0x9729cf6b5d1d530f6a9adc8aa5299c8c4da4c365294564a34d12508c5a0ecbb4d8926f5f2736d809534ddba2ed294063359) (br 214 (k 6 10 0x948bb8ca12891f4195b25da2b251376c9768ab745853799a2aa109dc5ede9ba0e3128cd555d4567ea7a1f0108f225379989bcfd4f26f6f43db23648924e524a51b8a89bcfc9ddbd4f43e0367) (br 221 (br 172 (k 5 9 0xada4a53ccc54632929babb24ad92369bac292a9b0123692c542bb538c901495a64f9194aea329) (k 6 10 0x28b4129e6fd4c8ac749da1e69a0e5168234ea64563a251376c8b332e664de2a949e48c91965d3637d6ebd9a641)) (br 228 (k 6 10 0x26ea2d05230df43eee7b0d929c79bba34465b2635515352580d4ca9a37892666ca2b1d14e17719448a74dcfa9288caa2a7455424a53929e98d757d253254554d809bb59) (br 172 (k 6 11 0x5853798a4b330998ca62449ba8daec92a6e44a62d92369bac25864a5de9b011894751e8dc545555b4dd2b49531bb89da3719546a729) (k 6 9 0x34d0726ea2d04539275322b1d08cde55b5388b46db24de2a23553949e48a8b325db28089b2dd4e41)))))))
(k 6 11 0x2de9989ad92ed294544552944cc45d8bb2266623d1b8aa844ddb223d7699a2add2664cef25e48946d762ee89194595865319))))))))))
(br 145
(br 142
(br 141 (k 3 3 0x6fcc45067b25) (br 162 (k 5 9 0x14218a99c95630954541302a0aa31924a5c4b1272718396ed9) (br 197 (k 5 7 0x6ca128ca6c23e4a839826b32c839079c849ccc83c7cc58c9b2b9) (k 6 13 0x4e52521e6ca662dd2c6f94f929ac929333b19acb0838face398ad99a933d8ada327b698698f647af6adc9447c1cc13592504d2953a47c1cb711ec14d9252dc24b05764f4cd4c4b93059753))))
(br 140 (k 6 13 0xb747cbb1969d97e4f51fb5b7c1c4812a4a14e97662849d2e02a88bb6cc944c541a294132ea61ed3b32d730709b4ed7e4d6961836554e7b39) (br 132 (k 5 9 0x17d4d4b9314dd53c659414a6369cc0459e721736d34e829ac1c46d3937d625f90746d9b31) (br 138 (k 5 9 0x13d0d3316365b8b965c04c12369bb642fe4ac0ab329) (br 150 (k 0 0 0x0) (br 148 (k 5 10 0x32cb727b391a69fc6cbf16211e62ac4a93053609f58b4d5a26c5f5f9455067b25) (br 128 (k 6 13 0x9ece4d914b4fe4a2fe725054d9e9254e53d249314f492a0f41534ca4f531273411b34d4e925304b739d4c3d8d665ae426e4a60a733709f9e88f27d625ed9a23cb6cfc6591f974396e21cb734d7f1b) (k 5 6 0x1628fcc53d1768db044f8b75f9414c55149976d9))))))))
(br 148
(br 139 (br 140 (k 6 10 0x52c5dc4ca88712b54a988a72ed8252d69b0b2ca5ace52d699e89eb06263059a5fd0c368f6225525ae6227c992d4ad2bc9360b7c66a7a5f94b2f9594f5133358325) (br 150 (k 0 0 0x0) (br 135 (k 4 7 0x405312b4a5b166f4b5adc956b32cdf) (k 6 12 0x16492982aa8c180a626518258a6c2c53780a3a891963898a568b72c7254767e37ccb989312f9014494a365258ab4c1726d17ca526d6e494d38d8b92a4a524cb16f845927152955abf)))) (br 91 (k 6 12 0x296329898b4b13c87dd5591a65aa333d262a8a824097252a1254afc0d50f4b5724ca32cd2329e88ca4a17a5679105753899ac1) (k 6 13 0x11e9cc94c137c938d34b4bfb58659836b139313047249f4249eb2498c152a7c98838a264bb0443b2e325a91996d1c2c44fae5be496728d89e99a89c6531495833b)))
(br 139
(br 132
(br 95
(k 5 10 0x13a5092658b7c839168f11669ab441d4d4c516b715b459071b16e9b)
(br 110 (br 137 (k 3 4 0x5354514280ce531) (br 67 (k 3 5 0x465014dd1f1bf31) (br 60 (k 4 8 0x1370de49a845114e65926c0a04914c45092359) (br 172 (k 3 6 0x475374e54341cdf) (k 6 14 0x1334dc258724dcde40926405312048fa626fe2498d349b9bf412e89b9bc53a049320298a9a604bba09742e2449bc0531129422fa5d0e4489426f17653a046f9769319cf41bd6b2067a410d64f8de4f))))) (br 140 (k 5 8 0x9fb2d612b4df4e4b2a82514a0d96663363e8e889dbcb9514cd9ac1c273659ea269a99b31) (br 90 (k 5 8 0x20e898ea58a84659328920e9c96f4de6b01101a0ad244a6f31) (k 6 12 0x65e3d7d29a6fd1d59236659bf352dc6042ed6e54a4e799eab25899b412022de6f4b13546e0e8094d8f8589b280d349a93d4069b159b94d20f459ca4e5345cd045bcde62d3)))))
(br 128
(br 141
(k 6 14 0xd329626ccb2dc9f69a6f3d09daa627a6cbb29c7b9eb74a11ba9b837a6cacafaa3a7da65ba1c2047f1bd3626d1e5393eb13346991620c8b26c9f1bca5428438de9b22d1e20c9b2956ebf)
(br 92
(k 4 8 0x1131325b996d31a73743c32d0e66962a116ebf)
(br 155
(k 5 7 0x26cbb1ed7b22a3d93325276578874d976c127a5f99ab7)
(br 78 (k 6 12 0x41d3d4c539263252824694287d341b2999a46c9536d564cd838bf5293343c918adf4879314564a5b8b7a687b1226cb4c8d2846cad60f6f0415b49169a96a0889215392dd7e5663361) (br 169 (br 57 (k 3 5 0x49543304b729acb) (br 50 (k 4 6 0x1254c53d159839ba98d049ca634d) (br 43 (k 4 6 0x16acb106afa968797e8f) (br 36 (k 4 6 0x505514e460c954d2733d) (br 29 (k 4 8 0x13147a1c2f24a98914a0aca71183632634d) (k 6 10 0x29b254cc92c9d3124a12643afe0e5b8b565a042dc663491a58860c953324b274c51e1111e359255d8b56587c5f8692c498a3d0e32c5e4953122965389072dd25306c62d)))))) (k 6 12 0x13143c87a332509b99a63071bb4d2964fe821599ea7293a3dba56460c4e3232cb7698712728f2dd7e564c11058129a364b7b6b02551f4ca182b5374d32fce761))))))
(br 140
(br 96 (k 5 9 0x11f13ed91766ca3c24a8744d631c6a6811b2a58d9898bbacd844e4df9ea664d5128f9b337) (br 108 (k 5 11 0x504911399894ab713d5ba264ec911acd324cad5f94b4f53e5dc1c488bfa09419eaa325) (br 92 (k 5 10 0x2dd4327a9894ab2aa22868e9d10e6689da58d63d9971f0d332e2632cd63cb1456a4aa7) (br 80 (k 5 11 0xcd4d4b7c755950427cc565a765f1966f95a895dcaccc45d9131c5254e91f0711ea5) (br 72 (k 4 8 0x9f358825f932c5132b0a6f1f14a9d) (k 6 12 0x4ec1ca5374b0b22539768f9c4a094b5113b32cbb4f469b2a3aa0937586b3310ad9889d12699b160e4953d6e94a4747b5dd69374a5505514ca042ecc547ec2566a2475355666289))))))
(br 108 (br 138 (k 5 11 0x22cb91cc8146cbb172d3235370735b9a65895a49afc2e64a98a6f0f) (k 6 15 0xc111b6ed05512e4c5191488dd1ed075882a53550d2747b746996a7b17e6e9a707a09824dcc120ea68f64d52734dba60d06c216240de4589033d3067234cbfa8c94565359b8bfa0a1e1734143e3b31)) (br 92 (k 6 12 0x162dd28ad34dd2d0ddaca1e2866a23665b4cbf4ccdd43e3b312735123e9ba5a32d0746e634113a6287f1b62aa8841eb3153166325) (k 6 10 0xa724cbba0cf51f54450922a8a1f1528240a364f51f92aa31d11f315514e562163611414b5631b13958cdc9d8a90737c96c6c5aa5a87b063b31))))))
(br 91
(br 102 (k 4 8 0x38a0e0c662b92049930509) (br 95 (k 5 8 0x45ae4c52a42a4592e66210c29314e217d1540b645098b09) (br 158 (k 5 8 0x424a130460ad4a0aa250a6260c643094260a630f0f25a8d969a1e4f) (br 179 (k 4 6 0x494b28bb43ab3191b2afa96b51832d) (br 186 (k 3 4 0xd34c46989eb92630f) (br 39 (k 4 6 0x22a62a2cd32ec83a4a87) (br 67 (k 5 7 0x21eb924a5cb650917627492b6697192628f94b4ce4a8ce7c6ca12989723054391) (k 6 11 0xb54b50f28f19266ad8758f9334eaca1c5312e5b28a98b4b1826ca1218b4b16ca59ecbb8ce7c52e32464c54c9422051b60a1391))))))))
(br 157
(k 6 11 0x1b298c944f6328aa825885cd04b8c65b214745a4ab954e630714127d7220462ae632df262a09416cc6c1e53d8c96a87a36c1)
(br 163
(br 73 (k 5 11 0x44c84a32989b24c44a898d658c1c8c98a9ea6258b7c57c1e4bb8cd85991bf5347902c1) (br 61 (k 5 9 0x4dc1cdf32cc146c2ec9b1729716c6fb4c9637ccb3051b1394a87) (br 55 (k 4 7 0x43a3c3ca049d20f6f1be849626cd151b) (br 49 (k 4 7 0xc145a7c4fa6cbb10e5cb2c6ea5b1b) (br 43 (k 5 12 0xb53646f91e4d95e3996665d2d9b2364e972a2b365b236659be46d3ed32de47e8b5f) (br 37 (k 5 8 0x236bb1ccd311e60a369b32cb30e64291e6f99660a369f) (k 6 13 0xc146cdf11f37c8f27ec2232cba2ade5063783237b309f83a866f996609138ddac4d8561da36358e6182872e5965d88769d4c478e64e93e27d092c4d9a29728d84ba6ccb2eea63f)))))))
(br 169 (br 67 (k 5 8 0x32cd31b3591333672e158bf3529455e4a4798244d1f839be93) (br 61 (k 5 8 0xb118313334629b3590cdcb8bf3529443d1992887ac46b44e0e609be93) (k 6 12 0xbf52d5b0c1259ad1b34ccb26c1accb26f2e158c12fcd46ca946ea9a4ba6233919389193653247cbf2c55b2d2a5ab66b26e0e23d0f205826fa4c89a96698d64d9968d84eac4bf1ac8b2ed266f))) (k 4 7 0x12d2fc83a3f0923e62c6423c9d92a0e5cb64c1)))))))))))
(br 91
(br 130
(br 134
(br 108 (br 96 (k 5 9 0x27d4e46529689114ca4494a739516a689331d29a8ca3a5adb4b9) (br 145 (k 5 8 0x58a22992224c92958ad4588bf565692d69a88a36d1) (k 6 12 0x9f276afa8c6320c932ecb58fa245a224cb54c8b134499a69b4a8a2248972589a22c488ad48db467e28f295153b4e53fbb8b52e6d222c95a3ed1a69ec42c9f475322453a345624e572b3))) (br 92 (k 6 13 0xa3c6559524adb0ab4ab2a4a3250499344b19f8d191868ca48b4f6635708353957858aec109f20d4e3e9325fce4cb) (br 96 (k 6 12 0x9509ba1f3b94aa2bb91d5d499a3a9c4c8a78c88ea4e531f1194a63e479be5b5234ad474ed2749c2c264d1248d1264da2d89951aec8883292aa7222b59485fad5419c932b1) (br 88 (k 6 10 0x29c9ead4a3aa3112a298ce42629f94b574e54e5bcbf4448e92b395aca488a6498a224c82fea2d8d5e52d1) (k 6 15 0xa527e9ba468f8fe8585de528fcfc5dc8d311592661620d1d2654ea5ab87b0f26fcc4b3b08475a910491296a2b0a656956531a690b2ed1f8db4417568d1c9928f51538ad28246a657711)))))
(br 140
(br 92
(br 101 (k 4 8 0x2944ea2d5d0b32b4f2699430926517) (br 141 (k 5 10 0x7f0c2459329d0f68f91e4553d5bc8f22aca4fa9c9eb1a4eb6455d6f51d3e3063f0b) (br 156 (k 4 7 0x277472fac4a8256c553d2febba6e8b95f0b) (k 6 13 0x11d19134c8311cf647cbfb293f4dd17a589d24d175af164fd272d347959279d91585d0c2793748e96c59231329f9d8509ecd3958a534e162824caba84a7c9889e5f91d1757))))
(br 96 (br 148 (k 5 8 0x65104499345dcdc5a89932a9c48a625294e36afa2d63a71) (k 6 14 0x164336c28f27a8f8479375758539858a55f46d1056d4f5b2595773705dd239ba0cb351ca737e1624ea78f8a38a91f4fc495a4a35d8aaa836d14a8d105b31b)) (br 108 (br 90 (k 5 11 0xa14441eebac68dab6a3a9ecfc6986a219363689d52ddc5193652da440ae294a3668a2323) (k 6 11 0x2cc9c87332d398aa461f55d4f51d59a841f539a0ae2a8a224888f46d422365d445a2a514e9b9969c89f2828ece67e2370945e462454a9d)) (br 104 (br 136 (k 3 5 0x4ee52b2a9cbb) (br 141 (k 4 7 0xa10f6a08a546a9d0b0f6309fcbb) (k 6 12 0x10b08ad5e924190b5398b2ed0bbfca44994e5dd14539764c95a2b6ff370b555e6e2d49929652a2dd420d49594b513f53a935794923a2dac2cc5f1ed3148c7f4550b94a6edf))) (k 6 10 0x13a4994ead109334919196a504a8c747d2b54a59a64264a52d54e5dc44499155d89d29d7742c4e95a8ea7b315a83f96a811231b23d4aa1)))))
(br 152
(br 92 (br 101 (k 3 5 0x1154a51f42517) (k 6 14 0x11d22a8ed1d3749c8aab622ed70f45c3390a69a92b693a5190f5949da129f45a7a29ca314652b444f94a8b48e3a1753d41d5c43d1f45a2e19a835d4174f25290a50c754ec114e93a4684a2f39)) (br 96 (k 5 9 0x8f177592b33711a50d3d16a439671d4a8ca1be5ac74e32926f39) (br 104 (br 148 (k 5 10 0x475474dd2723a474b10c74e5a8adb2d5d231224094a5aa3a56b7c6695b11) (k 6 10 0x8f07b15c8d1cec3092f22ed1f4f6134522a8f91f28ebbc548b16a91aed4b84cdc5348b52ca1a5aa695c8f9ba8b4913db0a6f59)) (br 80 (k 5 8 0x11d2ed3d28b494e45d91a27b452965fcdd624f56b0928ab7ac25d92651d2b53a2b11) (k 6 12 0x4a447a8a514a8a2a5da97379c96f4dcf26751109dcea3a719484768ec4a2a29e527128a9bce4ca0939d8964db7c1ca9c9cc5d5ab109523d3d3349d27a66ca53711e26d4b2ee6e5acbb94ab56309)))))
(br 143
(br 132 (br 145 (k 4 7 0x2765632e6e346535737d4d) (br 138 (k 5 9 0x9d2e51b0afa3a2eafcdc5c91b55d3751d5f9ed042e4b641a6e5fcfcafacab5a8eab93a65a372b) (k 6 10 0x11b50d5d1625696568cf51d5154115a68c9c499064d97620d172fcfc506565de16a39474fca0dde364a4a5906b9276d62b5be15a735149d5969a2b596b3))) (br 148 (br 96 (k 5 8 0x52a5a668bb24e4e8eb4432cf46cac6366ee3463ab9) (k 6 11 0x56d253d2d6a38afd151d3d891264ad2c51b598124fe53974b5529575ae46d10fa20d4e6890b2d34332d661e49d27c8b32d4a50e7e91ae450d6146da258572d9)) (br 96 (k 5 8 0x27a5093d5b66eb49b21b29fc9c53db4184a7346c2abc757341) (k 6 12 0x5e5895a49f91b5994ab929aa2aae50cbf5c9458dd249ea3ab6a8a26e8da8aa11c69246da23453d2b68aa7f4146ccb5c8a0ae6d25142ceda9ea9a8ad06c2d90a1b0a92247451b337525a351))))
(br 158
(br 155 (br 132 (k 5 11 0x11742d3549c588a3ded6355d514d68285c5495a5285acd3f) (k 6 10 0x26682d105db0460d5e835912342e9aabd2455d82bf996b91175cce43e9724e4b958aca46d1555cb6d3682d90add5e1665a72a3abe6fa4729)) (k 6 11 0x5951d10baba9a8dd24c107d345798ea1e91a172916187a9a2df472fe37414e4a38abd7d8351e7e8593f4e4bf42d6709))
(br 161
(br 149 (k 6 11 0x2829aa9b0f49d3f5942e49dafad69da1f150f69db26b49820e253972d15267f2905994a47b4d73b78b957894ab3155a567536bf4721f0b) (br 104 (k 5 9 0x5bcdf2de6fd1cb79bf3b42c2c4ad8a88f85a132910fa4a224ed0b94cb484a22a2c5d27) (k 6 14 0x13f295b25898287a228aa4e96a842fe3694a5b4922a46c9fc5d2784a52ad19a305154fca6365293295a22d7eb9)))
(br 164 (br 155 (k 6 13 0x272aba6b1543c29d358aaa31110b32d5155e126c9a2456226fc8c2ee4626b6f37e8e1a256dbe171b223292732d) (k 6 10 0x4549311585dbc44515c4b4acbadb3f0b94a6af5f2de4eafa4465227f575c869cfdaf8dd1c17329366aea6a230f)) (br 170 (br 149 (k 5 11 0x849734727433612b4982ac9729cc546897260a83292730b2124c8a0a8a8d5754d6896d3e972d9) (k 6 12 0xd133612609729cc5449d4f29172535a30b15a9499a4a5a260aec2fd7250a7485a1e8aa465355d1f5a234572d9)) (br 104 (br 173 (k 5 10 0x2372950494c448aa8a42d15a0aa242eb24451542d41575516c9724465337) (k 6 13 0x13f49c94d5c94c454d06ca2b4d37d57a0a5a0faa2b646ca5b158885def3156146cabf45849093657555ea232357446533723685aae4752d60a2aa695136485acc94aa2a6a5ac125284c54afcfe6f61)) (k 6 12 0x2a28ac24589329ca121398da1e8ba2ad92c5111b25ac2543611b24ae46b492b59a2a6095f43c9bc55692573f272c113a60b66c22ae9bca4aea3b392fa8eb66b63648ac26dab9))))))))))
(br 133
(br 88
(br 105
(br 82
(k 3 4 0x8fc745cc3456a1b11)
(br 138 (k 5 10 0x9d895276de4f95e87cdc9b9be87cf487ace9bcad0d) (br 89 (k 6 11 0x4dd2351c4052b51cdf6f2aebf909b787b9ba8e9f282b4929a58b94a57791a4e958d1ad87f27e6ea3c7c49e4a8e8a29ce230f) (br 145 (k 5 10 0x4950d4dc8f9be87b4486a033d17f43d6792a7a9ba2286ab48795f2b) (br 180 (k 4 6 0x849c4d924a9e8df34511476b67b) (br 187 (k 3 4 0x1a3014352b) (br 40 (k 4 10 0xd14b4688d1ad86c95b5b68c8314e4a869ed09) (br 166 (k 6 11 0x129544d921b1129292c241ce9256a7a1964a2d4d19b927869ec4b47b8fade279be445018795e2710d949b288a121a256ca468d24d9424f6350652764aa4a7a51d373460249e1a43) (k 3 5 0x2d4d137c6fcec87)))))))))
(br 90
(br 93 (k 3 4 0x1b52d2949ba3f23) (br 61 (k 6 14 0x23d0f22e3ba7c32abc4fa3e5b1b247c4364641c9c8fa570f09e2195e23f4737948af37d0f9d89b9069190c3749d0f47c1babcdf3a925405098b90e9b) (br 40 (k 0 0 0x0) (br 57 (k 5 9 0x1363fcdd0f37c6d21a2356d4352d8083691a9b9290d9ea56c1) (k 6 11 0x1062bc7fb7a77374ad2d43c4184a6ae9f51caf37c9ec3c872309b86a7a50840a0e02a50693288216ca620292ca421c6c57c344c90e37a3d36c1)))))
(br 135 (br 73 (k 5 11 0x2969ddfc5164a96a4e9dd6ccb85e56d2543202609433d24659a0260c7c4394e4c9432b) (br 89 (k 5 11 0xd3b2291ca44a52792a2a8ea22a19cc80d146ca74b9) (br 57 (k 4 6 0x6d14426e4a9ea57150651e6523aa2e7b) (k 6 12 0x5d1b443304a50461953d21c8c2048f608b94dd3d8a94a172a2c95735253d47e468308e2e9064b14a60a4613a6d304a52026097468c8d365b0792872237a8d2ea463648bade9da04b923d067b)))) (br 80 (k 6 15 0x4fa3eb34541365dc269a88a022ee2a5289f47c9d59cdc36ab652a228edcc8a836d349e91b1529447d0ab39bda4929159bd2c9293e26c8349d5e425018f9bf2310a579772d) (br 70 (k 6 12 0x8f2bcdf129c8c7d1724a18325253093463e4795e6fc8c8fa2e32ea3c7cdf59d2791d0491a9286a874b15e4a50db790a9d91f23c9b2be4737) (k 5 8 0x49c3fb5ec384de7d4bab99f93a7c3b9369ec7c9ba4eaf))))))
(br 102
(br 105 (k 6 10 0x86a4ad124a91264496524cae494a3a52838c8d33191a2b6a322664a2b4a986c44549330913e88868a351159a4701) (br 135 (k 6 10 0x11529494b048eae4d10b348cc146a8245d2748d0252c042b4c59ba86535292664a95c44809a25ca2a4c9732e5916094b19) (br 140 (br 65 (k 5 8 0x2956f11d5c9329f2bd6722adf0c1684a550523948c1295331f) (k 6 13 0x5d926c11ec4facd1523e6f95f4b23e6fc8c235823da2a5991c8897346d1a510ad235474fa2e6f85da95238f96c608c1468b388a3a650f622d828a8a947cc127d666f)) (k 5 10 0xd14043466e6fa2e8fca440416eae8349d474f901212838f92751d5e47d2b51dbf23))))
(br 74
(br 136 (k 6 12 0xbf9bf2325a182b5b78b5c79bf5911eae8aa475030f2dab0868adb37a4a8626d6155d2792a1b9f15937d0fa6b4e2972a4392d94e4460a46508b387e0cad137525434050dbf8b5b79bf67) (br 128 (k 5 11 0x5aa1f291d45d9362fa648d1ed4d2cc5651ac1142a5) (k 6 10 0xa689b4ae3a8aa1ac1115a0949a8ac223e93c8d0f2d5821070f132d35cca415c6548cb98f87b16ac121f23929414a51d8ab4469a825991f4ae461b56b09)))
(br 67
(br 143 (k 6 13 0x4e454e329196a87c754558d0909ec3c55e73192b7234b4b58e86cc754db6919b1894c8e134b21268549266978326e37d6a87860c64b543e7b75) (br 135 (k 5 9 0x555494955b1663d94aa6cdcaecacb1a669da32aba56455255366f3d282a29299ba7a8cae74b) (br 71 (k 4 6 0x177371bc5da0ca3b4c4d9274b) (br 111 (k 5 11 0x4ad23203472528ea12a3b46b9a334b2324668f3d256998d3a3d9d17) (br 165 (k 3 4 0x4dd251849d) (br 186 (k 4 6 0xb39bc8345cd314a3d982b5) (k 6 11 0x26e49a8452ad49da8e8bb4c5aaaa6991920c65936a1182b59b82ceb3372ceb1c6d53cf8b3294c1c8919284b534e8e8b9bc17c598f64da866e2947b3056a4ed5369a2f83)))))))
(br 158
(br 39 (k 5 8 0x60a12b5194b914ad3129bf8de528c1424b94f90122b193461e34dbe79) (br 32 (k 6 8 0xc12cd1548c294c141c3c40a3a4c8d12e4a92454ad304ea960260a12b50759493b4a4818e8b321a3eb05323046fc054a79) (br 25 (k 5 9 0x1232cd328e94ad31826294a8314a60ad48e845b04b34c9015354a79) (br 60 (k 6 11 0x48d0f47c1d57280952464b5608c12a50142503292024347d608be369664369a84a642531943d8243d668aa471d182489192e54237e02a5) (k 6 12 0x94ace9ba2e9db04b3455231a2608c13145ca950620ccb0f1664f8b34c8b34e95256a2a272d12454ad31a28e8f636847b4451404912654aa69194dd0160a12b5)))))
(br 179
(k 6 11 0x5766e8ba8ea1dfd4b1828a8c11a74d454de277574dd47a58b31a68f17859a9a8a9bcd31a659d2c9e1a68f2fdbc48efe4555bb79fc69a96df)
(br 186
(k 6 13 0x4e4b090d4758329182b4a468ad054d1198ea9469a96a0a6e22a9f5dd6f5fcdf45e320fb372e45766ea6a969cdfd7751d2737e465b51d5361f59)
(br 193
(k 6 11 0x2ba86ca4992944a66e87d345991a3688d3e8a9286225297f24f494aebab689f49cdf43c87c052ba689f5fd775bcdf49e1b59)
(br 200
(k 6 11 0x22aadc5ca525a86ca44de534d0b31b48eb04a54c90127cdf43e9a27c4b66f7f5dd6f37d0f49e52202c156ca54562f59)
(br 207
(br 172 (k 6 12 0xba28b0f4b6c24a511425365351768c949bd243464a94d0c918a15352343d825994b012466f92d93a8f0d09f9bafeb79be87ae2295155dd6f37d0f94896b062f19) (k 5 9 0x4b448d1543e528bc644753248d0f9490943e9a535158bc9448e3aa2aeea3c3452a5337))
(br 214 (br 165 (k 5 11 0x4956d2d2a6d8573157a0a5a9cd6d5550c94a1248e331f2de6f9458fc344ccdca5) (br 25 (k 3 4 0x21f4d0b987ca517) (k 6 10 0x17f5bd774ad0d21f3721f2706f17c8aa3ede49ca3a6f6f4f9434ad195dd37878b4a5b3b26f47bf9014ad0d6feec1fefe379191949b4f9370de2f91c52b4ede304a5344b94761e34dbe4f))) (br 221 (k 6 12 0x3793ebf9be8bc95431618ec7d3712d5b5825b68291a2a52c6492a6f091828a93726e6f0fe5f22a8fb793751d2726e8cdbd3e2466094b372333b4b6fe5756d4b54d2871d87880c3d4745dbf59) (br 165 (k 6 12 0x4b4b78de535298f9be284b9304d1879398bc9447c9db04a548e3a8b95a5c517b6a5b19232919394b5458f941a3c345dd099494b37) (br 25 (k 5 7 0x479be87a646fa1f4d2fe93a1e6fca480a3260a2b17) (k 6 11 0x43d8f2e76f4ad77434b796f4fafe87cdcc7c9c24f2334c699fefe3786526d3e233372528ba9b7312d464de2fe1c378be4714ad3b78a55756d4b54d4761e43d2334dbe4f)))))))))))))))
(br 142
(br 139
(br 140 (br 96 (k 4 6 0xe3531768f24a53977290f23da765097eb9) (br 82 (k 4 6 0x4fd934c45dce4cb08f6c97707) (k 6 16 0xcd2e44f53a4985b4eccb6c97662c1c1a74b258b66597c4fd6552cf2286eab3ab2314d12e5462850e344d9d0b26284c53470a669ec9c9be142d924cbb838b5334f7690f68396f9d9365d99731))) (br 135 (k 5 7 0x172535b27b0f6d12525cb042a53bb0ade9fa5331) (br 150 (k 4 8 0x1392c24ed5b32d728dcc5292529ca631f) (br 152 (k 6 10 0x304d90bacf5158dac25ca849f97b1be9fc6c8b32ee6d311ba0afcbaac25ad7b46d534eda6304a1364589b2d35a91b34d7f69) (br 146 (k 6 13 0x9f983294e4285b29c9a25ca7e08d9967364542d92e60e172d92d5834116a8d0a5abed93460e13cda5044f60afc9fad25a4da282d93460ed3) (k 6 11 0x4fc9b4ec7f56c30515a5c7d6905fc7da217f1f5c8bf0b932d4260c1e7b4118a8d14b505079eada688c12fd0762ad49e858cf6dab09a29a884a533d196b93463ed3))))))
(br 141 (k 3 7 0x14959d2751d434b52b) (br 134 (k 5 10 0x18a6c976378bb3c96b23079b3ab266c642d5b24ecd162962bf0a92fdb2d3) (k 6 14 0x1314642fd679989ba893b32cbb8cac2ada86a4a6223298b64c551e0f531a650d2b466be26cd12fc5fc653141ea631533455194c547b0a3c17662d6da2b0891b64c554453cce4aa1a92564cd2fe3345))))
(br 145
(br 136
(br 95
(br 149 (k 3 5 0xa32cc9b2ae87a4d0d) (br 141 (k 5 12 0x26ea9efd97418e642546698b12cc431cc567f22e9b9bf5b2ceadaa657) (br 77 (br 73 (k 3 3 0x3048699a43) (k 6 11 0xa6a2e43507c597359d57ddccc1667328e677b28a9bcec998bcbda762c480b6460b161a47a8a4dd3b15e524ec5f830d99ba8a948b13659786a5a1d4c56690c80a8a2bf3762891589b35b)) (k 3 5 0x4696329252a8c3537))))
(br 102
(br 135 (k 4 7 0x3144ee62a4a4a95ca456c934da0f53) (br 105 (k 4 9 0x15ab1119495324694a58aec83c0515) (br 65 (k 5 11 0x2ee4eaba3c6f1767f24e9f2bc1f93ecb9963d9769da373f41cdf) (k 6 16 0x1365494b0123226d2b3451994876197293293f4a4e64ad3119737409254652b19737479194ad37c5868cdd494ad07466fa18a49a6cbb32ea624ca92c68a4649f56cdf4c6368d))))
(br 88
(br 141 (k 2 2 0x4fcdf) (br 134 (k 5 11 0x11f5f2763f8f69597647cfc4c96aaf1594cd369f0d12d8f64d9768327e5793ed3) (br 169 (k 4 10 0x41cad66c5053f92a92a3a0298a6e9b15abb) (k 6 13 0x4956d5cd4930651cd93d9773104ecf660a346d2b64a2b6924ee622765994a8d80a5b2904fa84da3c93b5a9a629a8ab45013147a366fa20cb32146fcecd3468d327d5b37))))
(br 81 (k 6 12 0x37d0f27c628fe499b28aa527b26e504b259d37bb90b3b17362a526ca1b2b28e3a83ab155e87a6c1fd479fc6c4ae7ebb) (br 74 (br 179 (k 3 4 0x20c8d2bc3d936b5) (br 193 (k 4 7 0x60936579be8d13680ad50f) (k 6 12 0x2d4a1176c58bb95a36658cc5987f2bd764f08d5d8fe49a1e6fa1c43537bfa7e879bfbb0a9499294258a2bd77ad20e5dd091bc5d95e9b4689b4056a87e7c5d8a9204ad3f8996294550a1f91))) (k 6 13 0x15328e3fa6649cfc8f13f57caf5d95d5b54d09b2ec995a9a30d8093f27d0f6ca2a2be57aec7f09f294faa6a1ad9454821d4875350d27e57aec7f13e87b65152798b59))))))
(br 140
(k 5 10 0x8f528bfa093b52e6b073044e97247a829ace43668246a6b250bb32d5992ca4df)
(br 132 (k 6 9 0x46ccb176659472ee373737c27e9a9ca365f9bf312963349d5dad66f9971f0bfa08b946d624ca6b07) (br 138 (k 5 9 0x56d554f51f237015448d972a8a6e172b168db55904da365dc96c729) (br 150 (k 3 4 0x3047346cb9) (br 148 (br 146 (br 152 (k 4 8 0x2eaacace5fd6d6b46ccb) (k 6 13 0xd310fada6d6b2ed1b0bce5ec6af95f4ff46b5ab656c9b2eeff452d6bf88334cbfb1e5449ad6282b1404c14d9a68d9978b141c28576c68dac5014d97e9ee0446d6246f5a52ea759)) (k 4 7 0xbf244d3acd345d9973927f1b)) (br 152 (k 5 11 0x282a6a6b1f54446d62d90a3a3e9b5ad5b2eccba98bf4e66e2fe3701) (k 6 11 0xa8a3e62b44adace9e89ba76a6ac535506b2a8b64a8a7b3911fa0a7a92a6a162aca73250a5aca82a6cf6a61a74d4ee6e14a7b32d7228e5da6f3f2fe3701))))))))
(br 148
(br 139
(br 138 (k 5 10 0x5049f2fd3946c2fec73724b8124a5fd0d5927e9b841d6d6b878aad6d7f31) (br 132 (k 4 7 0x4f5010cb69a829bcc4bf2833f) (br 140 (k 5 9 0xbb176a59ed412965f159a5ad693976c11822f8f6a2da4b2982a0a22a51764d99731) (br 136 (k 5 8 0xd324aaa9970f4b4ad97665cdc32c8b2eda69b97e24ec4d6e1f31) (br 150 (k 0 0 0x0) (br 128 (k 5 9 0x98d04ad9164db1665c3c5a97698cdc29536b58c1459418dafc658bb32e624c4bed3) (k 6 12 0x8dac4d90aca8ab1244d15a959469a67b0bb514da2c6d319aa2b44b93dcfc2fe829b9a687cc46c962a088d1f5595aa622d61ec1)))))))
(br 163
(k 5 8 0x4dd5f2c486879ac99b2d0aeabe79ac95f519452ba8d66c64345016687b4393140562d3)
(br 157
(k 6 9 0xbf35aa9d645893fbe931ae9379695ab52b2565498caaa59d59969519bc345f91934eea26ecaeb49b9bf53aca7c69a5b39)
(br 175
(k 6 15 0xd346430515b78ae3f8b73743c49cfd4309cade96aa3779ba669fa8a4dd3393a1f5b26e69a3296aec34b3f55d7e177912c59a2aeaeddd89baace125bba04d921a69a335daca132b1013159a4392acb)
(br 193
(k 5 9 0x32d9a37d471926e93ab695a36bf17665a3693b4ca8aae8dd5465aa70f)
(br 199 (k 6 14 0x15b58c96aaa69a325fd0c9fcad1b59cdf2ab5727f0f25a8c97e4e545465554b686b7ace6faae232bb32e4e8da1f53) (br 211 (k 5 8 0x2ed5b4cd2b196579bebf97f3725a8cc9c565574de5665aa70f) (br 217 (k 5 10 0x13687ccd43425270d39fb5e5793387caccb2ec5fa5b1b) (br 223 (k 5 8 0x8ccdd0f55cada868da56aba1e7b17f2fe6e6f858b4e7eaba1f53) (br 229 (k 6 10 0x4652d2fc69a6a8c97f3737caad5c24e564592b55d4d4deb665c3c9ba869997e6fa3634d192fe4eaba1f53) (br 235 (k 5 8 0x2326997f3737c959970f25a8c97f2fe6e6f91b9fa1f5321e93) (br 169 (k 6 11 0x464335598c97e56d4396cfc8cd9cdf14e3f9af4d4df546b634d555fd7665cdc5da3757127546b70f) (k 6 9 0x58cdc4399ad32b6bf37c8cd5cd59164deb665c3c65ab6a1a3695aae879ec1a6d7cae32aaa5a4ae1e93)))))))))))))
(br 136
(br 95
(br 141
(k 4 5 0x364b1314454fe37caf3b1626c88d3360317)
(br 149
(k 5 7 0x5f18252a3c56962534ad6c8c162cdc6c98b0d21b3b)
(br 157
(k 6 10 0x2c4b30b18394a3649b22ea611a6686b0717ec2812de5a93f3709bb64ae404fe4996262aa24652d57e670d)
(br 69 (k 5 10 0x404d918a3a92545db249b04868d2431444b4adadcc46ca02b309f9b91f15) (br 77 (br 139 (k 2 3 0xc1454a5) (br 169 (k 4 7 0x2c431ae24b69a43b0443a0f31162a5) (br 193 (k 5 8 0x1828ac95194c50718b4566ed5af6afccc10d825994b27) (br 199 (k 0 0 0x0) (br 205 (k 3 5 0x10d53460a0e52a2b5f) (k 5 16 0x6927d8a6c962178afccd432bb76d5b2e1f4cd0deb6e5b4e632f7b321a93)))))) (k 3 4 0x11724d830ad4b66f77))))))
(br 102
(br 135 (k 5 11 0x8d15c934d9969dc04a7159524994d8f69da56b1292c513b2a5499b91f15) (br 140 (k 6 10 0x3422ccc1c68d32949920ef2a75448395246d8252c044072265a1abb0c1468d26895a20c6f41d32c5) (k 6 13 0x39b128d9e447a36690e647a36a92644dd6150d491f53141c93a3852a6576244d120eb120ea98088f46e2ad3)))
(br 88
(br 135 (k 5 11 0x4dc2ce4aa1a9283a629ba6c2352d80aa26c9ed2b28b3b) (br 105 (k 6 12 0x14356c1ee6293a04194d12b6ad3dcdc4b62c27cad9b9033b102bb1252b66f2b22a6c8ada3a0295c6c29db2a8a030d) (br 150 (br 200 (k 5 10 0x14d2848323459a655315b2ed1b9895a68ac283a4b17) (k 6 12 0x11c9f4e499176434b29c9328d1bc4c9424950dac9e421a59ac9524c87350eec9c8bb26539468f3ad047965392651a8da0caca724ca664349c95331a3a025dad426e8d4d8f68d9071ed6b9f)) (br 90 (k 5 14 0x60d757d20299c34106ad9766d3047bb7a7628d3e1e8c12951a234c1be8c1294a49ed2b2ee1b37) (k 6 12 0x1093d96652a343d0854ec9f3684293e4ca766dd683ca124c9b73a11c7327f1a2c2815cd1bbe87b454b32953b46cdcad)))))
(br 74
(br 135 (k 3 5 0x96c0493454c5) (k 6 13 0x5b47d256329a2be8d1194da3ecdc5957610923d3f9baed5f9984693247d34811f50d62898c3602b510124cbb5498a6898246d424dd0d46d462359521d17c88c1264a164506314991a56b2d))
(br 81
(br 135 (k 3 6 0x53a770124d150e6c5) (br 150 (k 5 13 0x1474c59f6458a9995380a2a5dcdc56cf629d36959cca39599dabf0d13f1b) (br 140 (k 5 12 0xbb46c17737468e640ac28de3440a377d2568dd745dada6d1766295f4196b0d) (k 6 12 0x8e399020cac51d49da9cbb368fb3727f1b102a289f8d92b5061a4c47b304a50f57d1766d1f50d9b92545d332eebeb5))))
(br 172 (br 39 (k 5 10 0x9b2baa6a1b015443694a68ccc294c13caec2349b2949f2656a54e1ed9454c5) (br 32 (k 4 7 0x5a8db7d2a6a29158dd754d2026cc34c5) (br 25 (k 5 8 0x266a8a9c436caa8aec5a94aa6a1b012829ba1ed9454c5) (br 18 (k 5 9 0x27649ccd5121a99942bb2faaea9a86c04a0a1ed9454c5) (br 11 (k 5 7 0x86d0450d4c8a9a47b14e595335d8b52950d8087d5350d6ca2a79) (k 6 11 0x9a30a9c3ea1b652f225b799990db2aec50ada52a9a86c049ba825361ed911e8dc544c95d1354d4360229e662a5260df6f1fc9bcfd5f5d898b4c98c3db246e2a87)))))) (k 5 8 0x4dc9d907ad9970119637d4f330fe9fabe8cb6469c54419a693)))))))
(br 140
(br 82 (k 5 8 0x9f5d4a1b0b6528735504c10b923e0228db25dc1ca58832e5465fa6b39) (br 76 (k 5 9 0x18334e0f595a56517c28d3b52e0e66d0408b53ac93e46a82c1) (k 6 11 0x15a4e6ba4967b071ed3127ac1131d0ae2ac9313071209b5f9469f409075a4c1b2865976a5c1c7b30531a08b94dd694c4d3350c151a964c57e668bb32d3b2765f296669ed31306828d)))
(br 132
(br 95 (k 4 7 0x46c4daf6a5a37414d4b1) (br 105 (k 5 8 0x4f5151633149d350f62fa2a32e633713751cfe4c53ec79316fc6c4c962b9) (k 6 15 0x1351312b443946269363e95aa1172834088395aa1589074c9151445f46d042e483a2a8dcf6829a91b4b0a695ab11d5353d91a2f94d4d4cd9888d101a6ac456cd62b37)))
(br 128 (br 105 (k 6 11 0x5fcfd1517f3141c4a99a5fa349e97f352725c91bb487b0ad6b16d1b2ee625a50f8a8a3c6cbb83ac499) (br 135 (k 5 10 0x2767b26d350f6454694dac43da3499172c10625a93a47972a519acb) (br 95 (k 5 7 0x8b46c9b1168d9368d11a9d937351073053649ac4275361fd46a5) (k 6 13 0xa54d42e67a3e8b14e883a7e98a04b12649ea956a4f58d5b55d2c44d1754d418b116783a6252ad51a66d044d9459e8a526ac14c56b37)))) (br 150 (k 5 7 0x505390b9a88b1334b98fa833118246d372e6622725cac5a315) (br 152 (k 6 10 0xc52ec54e6eaaa9b1f504aca9a878ba98283906b1a0b6446da65057e11b650b9ae93a66d05359baaa2f26ccdc58ae61f15) (br 154 (k 3 5 0x1413064ad924b39) (k 6 12 0x159a0cccd3152bc9722c54d9c9555846c9733ba0cdd1f11f4f51522a8f976c1a097205dbeb1a1d6daa693a41cc14cd0443d37ac89d2b51530682b16c89ba96b113258aa28a91a60d067325)))))))))))))
(br 130
(br 79
(br 88 (br 92 (k 4 6 0x84a2ea329c51a2e53932ad1471b) (br 95 (k 4 7 0x1824295b3b1ad1b117225829b) (k 6 13 0x1495a48928ca48d2a8b12b49328ac4498a1b29226a486f91e94a6d4b98c2488ad211e86cc5124453228331436524c50d55e721c50d6c946c10e251a6ab523e48e6286911223313750d6696ad3))) (k 6 13 0x129139519974120465cc456a8491534df2324648b16a6b85845c348f11651a2eb9498569431921a569027910645ae54ec11378ac4428d7228ca1535115a93d46485ae582d9))
(br 76
(br 88 (br 96 (k 4 6 0xa0a229cb746ea545a90a3663a4899b0d) (br 92 (k 5 9 0x4251742c434b33752621cd342c969aa47392168ba471b) (br 132 (k 3 5 0x5693abb2d4cd) (br 102 (k 4 9 0x434a495a919ba86aa31150456a1b29) (k 6 14 0x272a1a5288acc12a91c6d392b50d94a22bb0df50d1b505494450d10e8b9068a21c9342f2a2b4949b53d434d233ac2cb41d1b53d2a844ce6df4a52b23d1b4363ad1))))) (br 133 (k 5 12 0xa89519c8b5ab95a5a6865063648c64273415c9bf290b58c92a508a12d50f5cb0459972d1182d9) (br 139 (k 4 9 0xc12e44de3260a365caec9d47cd9) (k 6 13 0x2225c982bb16a60b649d14e10d15cf711284c12e5764e8b56ccec5d9724e9b225c88d046fc768e2ec9d2e6a6932226c8d1367122ed1f274d9a986897289182bb27460b66ee3663b23))))
(br 73
(br 88 (br 111 (k 6 11 0x27656e2e84a228795391a2a4ed2394cc4a2902514818493a24685b46525989b5f9831f1825f850d129aa732927676344c12fe2f13) (br 96 (k 5 9 0x2730d23c6c89594d0486aa61066ed4d3609ba8ada93c367685a9c2728123e62b7a3f17) (k 6 11 0x45c4ec8e4b8b6a5b443f91ebb13548d3184893a570922729117baa9331a1ab4a094e51ce49498766c5b1a29734e8e34541426be4354f50d4937494cc6a62b6a7a9295b4509918a3a2b313762f11))) (k 6 14 0x2cda2df2b4deb05393644a56f6097e8f042d275e531abad7292aeb49473960822ca7abb06321362c8e23c91248ca4bb88c34389a24c4d15694224e85b44688c6a745c8b1173960ae49d))
(br 70
(br 88 (br 133 (k 4 15 0x26e9dd25a2a0ac2b49b2949ba86c6d39304df) (br 139 (k 4 7 0xd13751f1112b4c1b49112b612277475467331) (k 6 13 0x5aaecc1344d337c2227b214ad46da234d4e444a35a8a3ad5822927b50dbe0d13dc44852b4c137cdf3b0949b2d125a5f91e51ad495c262260a723750d8d9bf23))) (k 6 11 0x11e2ec8f2631588a844796651a226697e56b4443d364b88b45d76c108528ccb4a57612ed14645d91ea160b649d))
(br 67
(br 88 (k 6 12 0xbb20cb31464794e5f8d1599c49c8d12d4bf2ee228d9be7f16a849a26152d46c672825a9a2bf37e760df9de146b17668cb68e4c53747e2e9b1829c9bf0b06745e2243cf61364b94f3144dbed3) (br 133 (k 5 12 0x1392849111b8c8b543d72466d2466b2466a246e529cb0442a9a9c91e60b64d1182df) (br 142 (k 4 8 0x11f2e4df344c103791ea7d1d1765a7319) (br 160 (k 6 12 0xad1be88d249c95c3666aa89a7750ad445398cadaa89a66fcec4ea3f5f236a3d4c479be4e9729ca3717) (br 61 (br 196 (k 2 3 0x12337d1f) (k 6 16 0x68a468bcfd5f22f1f43cdf19666982569775311f43d5f54d6a308a64594e689be4451b8bf449fa3e879beaf86fceea646e2fbf119b88d136571d0a23ad29a8d9bf9b)) (k 6 13 0xbb1a73b292bad1c888bb608c145e3617c8f659be51d5f28f530c15a8a63e9be68c8fa21466fced5f1bea3a3f532228dc5f7e5351b37c6c97e5da2b11d695ca6a366fe6c6fa1ea7a3e1b25dceea789))))))
(br 133
(br 88 (k 5 9 0x2ae95c24b94a46c96f0ad9ec7e1294c6d391393661a4495a504a76eb04345365392e609badf) (br 111 (k 2 2 0x21ac1) (br 104 (k 4 7 0x1bd0ab3334b9172ad0a74d95ec1) (k 6 15 0x23256b22a10ad8cd05511968dca4910a726ab527aba9b57b246323482ba9ccb2ed7226b19b484de9eaf95e1651f19254b9ac8a1c6559a88b54365223d7f57caf2ee72c10bb2e4b35459647982d9))))
(br 139
(br 88 (br 55 (k 5 12 0x13d84a726ccdc304a38d6df4d91e41856cdcdd26c9d23c83305773115a479bf131be6c9831f) (br 61 (k 5 13 0x2bca7a9976b78df4e68a4793a5ccc45791e6fc4c2ed3d3c8a2aa2d14f6129c9733715a6f9831f) (br 31 (k 5 9 0x344cd4e4b92b4df09b4091e9bb051b28a8da6f11) (br 25 (k 4 7 0x16d1b1ac1fcaf20cc693aecd3) (br 19 (k 4 9 0xc669aec23d61276628fa6e9b52d1b) (br 13 (k 5 10 0x2da9635a36a32fcaf15ed315a60946bb0b0b04ae9b) (k 6 15 0x1466f8dfa28e64793a1365da25894e6c2b7973310d615a7f2fcaf23d76425394dcdc5797e69977130d326d5a6f9831f13747d3626da61a3515180c15a8d9fc9d23d765794e4c51f519a6425360f))))))) (k 5 12 0x1768fa2ac10a15da2b1122ad114660b64689b34522a6ca3c3666f1b1159ca36b9172379229d))
(br 61 (br 163 (k 6 10 0x1a2b79fc699a33f2bd5f474df1a621b112b51b6893f5bc6f2bd4e4f5beb11726096246da234d196fa1323) (br 169 (k 5 10 0x94aa26cc45350a32bd625393a5d8df46e7a6ca94609a26f8d137d6323) (br 175 (k 5 7 0xc11768ac45392529ea32df1115a982689be4e4c137d6323) (br 181 (k 4 6 0x1a70f59c87c9c95cfc5a982689be49d6323) (br 187 (k 5 9 0x16f15152a6b3f129b78b5bfcdcdf1b30f0b54267e57a1e6fc8d1f) (br 193 (k 5 8 0x2bd0f0af3f37c6ca3e3e8de689bf2330a43cdf2b90f37f4e37cde23f09344df1be46b1) (k 6 12 0x13f2bcdf43d371a26fc8c7310f37d4a37cb191e9c9b9a657888a728db0e69efe7e53511879be1b28fad4d137c87a3e6fac6465706fc7d623446991659dbc56abc2c5830f0feb7b7e766f))))))) (k 6 10 0x10d2748aa3e6c9764eddcbb9a26fe6c6c9764ed4c8a93b1d2228d8c15a91146d2b47e1223c69c44a30d3889475746da2236b328dbeb1)))))))))
(br 139
(br 133
(k 6 12 0x46cad0b534dbe504d38d90f60c052d14227caf69a1e60c551d052b4dbe569831f2526c9291a6ada1f01504d9a69298a84d92694c3cd926a40ad5832523696a3e9ba2a306025c85dc951d47db2dd)
(br 141
(br 128 (k 5 8 0xb4a82d32fcb514d98ab723143a699b3717b2d67244932dd) (k 6 15 0x534a548e8e8ab445a9b28aa533109f6996a96a825fd8427cdf91b0e5fae6b4a6a9fa82315359bd6c5d8c598b74628c56cd7b9bd3c2fe6eb9a822fdbb43))
(br 157
(br 64 (k 5 10 0x14528a2ea9ab07693662aa8cdc98aeb0f1519babb23) (k 6 14 0x10f48c8098a58e8ea89998a9b2568339be56a6ca320c6b28651aec2228cd32ec3e2ec60a8c830cc3f21c7b169592b479264d91d8c52b296ac74754454913153649337))
(br 93
(k 6 11 0xbf2d498b4cdd1314968b230a89a7933387f2fc299bc83bfa86254892b4f6284b551cdc9187e272dd28a91c1cc1a089b545432792d4dd233d92d0f7378aa3c4955d334ad699314de465aa5b29)
(br 181
(k 6 9 0x80afd0f18a66adedd14e43d267b21eaf94591a8c498fe4190e495135397e54c9320c87226408e69f3db4c496524a4d3c5892c3d2d48e8a5b)
(br 61
(br 189 (k 6 13 0x286a3a7296d4ca1a5aa08d95452591d156128e0ca399fc39a7c6715d364396f37c7f43d1e5790637c9f2bd4737) (k 6 11 0x5868e80a2a94cc54328ab098a8aa532525284cdc47c1c5194e4db12a1896c8ca12d4dd629232847943cdd66856cdd835b))
(br 53 (k 6 11 0x1ba80a4a8f262a7a4a9b94c670c649a6292b7ca3247070639b92634d0f98a4a83eac18d0921d1e339be838bf43cdd49868a3d9341c67418832d5475b) (br 77 (br 205 (k 6 11 0x2863764a83a6f530a32ba0e1b262a2ab651a0283a6f230a61ca123f14524729989bab096f56ca792a862d4c12fe6e2fe0e6318226edd6697e9f) (br 197 (k 5 14 0x69cdf04fa05732b51e339bf3759d610aea3c6780d3c49d0c40a46609434a62a6ec9496a4707) (br 213 (k 4 7 0x1a687a5b5325a87d14a98bf27cc73712729) (br 221 (k 6 12 0x51d15306b7cdd610c648d0f47afe6fd6cb0a729bb742463fcdd1e158a651d3d431a687ae64de4694c0494c9507) (k 6 12 0x98a0ea1a4b5311f612474528e31b06b7cdc4051e33923519be6e96f51529928df9b89f3356724e8648e0f5b137a392541ca3b7b064392553d43498bf1068797e9321eb7cb))))) (k 4 8 0x969a39b93ea2ac2a32fc4b65293)))))))))
(br 142
(br 133
(br 143 (k 6 11 0xb9c9aa25085cc8d353764a48d47a68dda1a64a50b94b94e34526294974d9badf21ab09029ca52c1) (br 134 (k 5 9 0x1412ec25cb5889726c9a32329252559889726cb7457caf88a52d3) (br 149 (k 4 6 0xd348cdd0d384a52df30511) (br 150 (k 0 0 0x0) (br 146 (br 135 (k 4 7 0x334d3364b9166d12a69eac2c12665998329) (k 6 16 0x14b4ed8b060d2d3348d3f9750c21c60dc54d60e465a9116e91b69d3c919a66edfca79bb7714f698d92e5116edbc6ea47671ba69a4627b2334e9f5f14f5bd4d375a64db7c445bb27)) (k 1 1 0x11b))))))
(br 145 (k 6 11 0x14715f2ee669fc95494c498927a398aad8d1b2832a6525506a22a45fb66670d21aa49513653392d14adaca98c6d15) (br 157 (k 5 9 0x13ebf2d4d31126cb750f28692a934514957dba1b35f545a6a0c351b) (k 6 9 0x21f4d21d832629b11e86aec96a1e7b15346dba2a56a46da696d1c534874d95b21cd93da362f6dd4b4d3a384091ed5af67b26ebe9f))))
(br 145
(br 136
(br 148
(br 150 (k 3 4 0x2caa8c34df) (br 134 (k 6 8 0x3349d976bf08dabaa2535519fc9448ab23c97666a64be91ad12baba898dd692314d32ec9928eb223d7eb5) (br 128 (k 4 7 0x1252b6c0a635d334566be69b16c0a634d) (k 6 11 0x34453575575519f9776457f4fd57a28ad334afd75599dc945a866a347992d24a6a2a5464aa485e549a6acb594258a4ec9f34cbf568d1524ad66cdc92b3a568848bf5a9a3276969a2ce66c9ebb31))))
(br 141
(k 6 11 0xb2a8f49314d10d13169a56de4a793e9fa76a093b9697f0d25add0b334cbb4c88f4fcbf689654e52d5ac043150137e9ac1a7731)
(br 169
(br 175 (k 5 7 0x25b5b107ad933bda6ca7a6e4e722545454e6eab3c2c34e6ebb) (br 166 (k 6 11 0x133544bd8b6e2d575fc83a1f7b99a6cb689f93d6c809ec1bd36579a6439274fc2c425319ba4ea7a7ebb) (k 6 10 0x9fc954941d014dc49eb65d9745ed5b2ecdf4994785885d3cbf43cdf4393756d0b2ec5da1cc7a728aaea5a1bcbb42f4e75)))
(br 134
(br 76 (k 5 11 0x2d1045669ec7a7e57aec4795ed1304628f2689a44788d60d8a5a966911063c95acd) (br 157 (k 6 12 0x29254abc629b36715fbb27e57eb4aba0eb398a569b2a8afc9f181a6aba92a92a8a8b7510641cada4b34a096b59) (br 67 (k 6 12 0x2d7074f1fc306bba89a64da56bf2a269cfc9f17e4fa7fb90d12d69e5457b378fe699015fe9c5a9a66897f5f) (br 58 (k 5 9 0x2a2344bfafd642d69b753343d947672ceafa17a707f3890a1cd1e3d94783) (k 6 14 0x1ed4763cb542c6c97534468e455915e20e495fe0f265352dbe9575dd3753d3f9286e9a6a0e0d59a899a494bea4ab53477209328f074f5fc5497685abc80aff4e6316a17f251a6b525ad14ccc75f)))))
(br 155 (br 157 (k 4 7 0x345412a34d1026ca2b25514ad22a65) (br 76 (br 178 (k 3 7 0x9b1ad8b56d2b2ec8f) (k 5 16 0x2d480a4a8d0b4808f6b22ab0248a134d14d689b424f4d6098add24acd2b4a49a345)) (br 67 (k 4 8 0x1a69f99c32d5c3590a4f8e641a3c4f9eca3) (br 49 (k 6 15 0x4b96a5f9ac9f21485a0c4fb4cab946bb06b214d346b3a564ba236fa236da1ccda34dba7515719d3669977cb1272e9256e95bb90532eca337cd6429a7a71be4293e37da75f) (k 5 8 0xdfa3aee1fcdf23ebe7b27e6fabe571366f2163d9369f))))) (k 5 11 0x276d120e4ce1eaba7ebfc944ee0f6d5cc544d992d3ca8a0e9dd24aeada34d0e4e5093669b31))))))
(br 111 (k 5 13 0x56ebe87aaeacb4e52608d368c9468a9e8fc244b8fe43cacdd) (br 141 (k 5 9 0x994a49b28ec7a3c4f4ad5cd7f9b90d93a8e9f1b28aa124f55d425414954d80b4f4f) (br 96 (k 6 12 0x139056877812ee6e4e5025253947c952d0ad3357711a66a7b5992ca49bc5455d4d4f652a885ad3d6da09b30d) (br 86 (k 5 8 0xbb23f455de4b293449a98519e6e11b295063e95c2492a9a9aa5296a2b39) (k 6 10 0x12d285510b9334dd4c89f2bc4f9c45625c8324c9b2984eaeccd159605a266a64ce4dd0f1098fabeb3a1e9ba64f6424419bab92d45a95243c9357b44a78de43aed1f25))))))
(br 148
(br 133 (br 135 (k 5 10 0x4ccb51594ed334d94e69b7ca692e59983252669da6f152c2569a2a48d1959335164b11) (br 105 (k 6 10 0x21a8aab48fa6e8ac945bcaf9b90193c44b78814d4a58fc6cada76b3a4aa4a7a95a3625c892963edf) (k 6 12 0x264b323e9d95ebb2124cb14b90d125e6e3350d8f9bf2d1826f9098f89ac452515d4f60286a4ac19b90d96a8226f1146cdf6888929576b5))) (br 163 (k 5 12 0x8098a56a86a4a56334712b66227ee69bb4ca6a1aaead42ee6ea1a1b2d) (br 79 (k 5 8 0x27644d0dafae6d310d295a6b528689cb45f9a656d332d8d625cf634cb52fe7737) (k 6 10 0x57c59ebf3f10d69ad52716a5fcdc434ad9ba4e59e7f2d1124dc96ad50f0f25649d0d44cba98d5f50d2b57f3baf93b87899c354344e5a93))))
(br 133
(br 136
(br 134 (k 6 9 0x2ecc528aa494160941688a55dad4a08bb4966e4966657e5650636dd1374c86ed65679d90e59ebf2d26e9589da7d5f9395ed3) (br 149 (k 5 10 0xbb34c2047b34e1eb7a9e578e7370f63590a2d4bb2bedeb09268f) (br 146 (k 6 15 0x10f34c419811e54f2b5825a98a2b5a668879364d1249773712e34d665dd1415ac1314d18789b9e561365ba5aa046e89bb750f4b4ad608c15a843b752d5d9a28f) (br 161 (k 4 6 0x4ee6ea291f2d2de4fa9f1b) (k 6 13 0x1274ed3346ca082edbab08b5629a34d939152a5019a88795e4fdfcc8ab2671a25a9ec5da3e5a5bc5aa7d7f8dcdc0cd3469aa297659c9e6e2d4dd8dd3c0d12ed4593a3e6e2fe4f95b373763749)))))
(br 132 (k 6 13 0x4542ed0a479254c89756cdc2e64a24a37d3d6f2831f27c7112e4f9ee364552b46d5a4adbed313d8da6a99a4e9589925e4a2754d2251eb5) (br 128 (br 111 (k 5 11 0x816293a6097296a731f4cc3d8b54b983250dda7adeb3a3f1b) (k 6 11 0x49d334b45a94e6894d283594c93925ca14b50a47c6ca687b13569a1e50acc5c8f2974294d25c49acd3224cbb5351f2511b47d2d16d2e49d1f46dba24a6ed65355a896a3e1ec1)) (br 134 (k 5 8 0xd34b4245335b5ba283495ab04609725a9a6d90ad6996ad1) (br 150 (k 4 5 0x2d32529a599418ab4423d1b92a72c1) (br 104 (k 5 7 0x34cb543c52e365c8a19b8336b29d2e61eb31a687a5715) (k 6 13 0x2b2a0a5cad2064b3713a56a2ad30237571269116dba23e1e5ac9682c113711eacb7413a8dd06d69a899216b25db4c69ad450447d65ba2ce1e5ab0456ae64ad9)))))))
(br 157
(br 73 (k 5 8 0xbf1254c6a6dd34d0f24a89d14569ba69869d9cbf56513969514ce830d) (br 79 (k 5 10 0x264a9137628409ec9937da660d6460afc49e6ea9a8a4c61a506377525a9ba3713) (br 55 (k 6 10 0xb7abf0d0cf3746c608e256a0421a0ca3a1ed326e40a36bb0b534d0f515022ed491e4892d66e5bd473661a5be3646d327b) (br 49 (k 5 9 0xce44cb5174893dcdc9b96a44a72374ad3350e810ad5f89e28eaf57d3f3dc3443a7ea79bf1b) (br 43 (k 6 14 0x34c47194b54d966519fc2f27e4f14edf26e40abd0f11b69ade2d66eaf8b5166d33f83f9c4c12157e879be87) (br 37 (k 5 8 0x1a6872274517e3dcdc374d39f8d33f8a341d5e5fc34439069fa9e51d4f6f97f1b) (br 31 (k 5 7 0x43cd31ec92a4f4521e5f8893dcdcaf9a65f8a3d7c96cfcf70d27e51dbea797f1b) (k 6 10 0x15a870a3cb50f43d14afd4cafa1e5f84ca24b5112813dcdc57a7ea38599fc2faf8699fc2a58256afd0f0d27e6f8df43896a9e7f4fcdfa3c6c34d0ea28891ee6e51d5f0d33f97e87868df21e3633))))))))
(br 79 (br 175 (k 5 10 0x69cdd0d33e5a9a63750d5f90e23e2a2a486d64bf96a6c86dac93a269ba2a26f5944e5a7b) (br 181 (k 5 9 0xb5504d346c21cd61591b2591b4c92669896d34f753) (k 6 14 0x12d0d634d36752648707b9badf7b0ad69c6c0a62e8e2bf34ccd5d53634d0e14d1c57e629be66ab29b3a89694220d9a9b28cd34c86cab74d21cf62fe3753))) (br 73 (k 6 10 0x6e9a76116d5665a98a27451ba2a32d5052f0d113a690e1596ec9486cb4a6cc53624e87a274d21a99b58d34352d23d764b4dd43d8310f3991e86a64f753) (k 6 11 0x1a25d99b2d19a5194e4b966a12be54a6a5dad495a36358f65392e5a9662d576dd2a68dade37abe25dbed3))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, true), (106, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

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
    ClosedState 115 238 (0x200040c00000000000000000000000000, 0xfffb2082000000000000000000000000) ∧
    ClosedState 115 238 (0x200048000000000000000000000000000, 0xfffb2882000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 133
(br 90
(br 88
(br 93 (k 4 8 0xa52fea7a3f231a3692475f4b505) (br 91 (k 5 9 0x48c84d3488a02a514447c83495363f9024e9b438a02c1) (br 87 (k 5 7 0x244508ac3f23c84ab64a69a25cdf368716088fa4eb19ee469b) (k 6 12 0x43c278a6a1abe1befe0a14949e969bd5fb78a69124b94b37125bfa9e25c8d053f82492d928ea6b6f484dbe3e13b01445056fa6c2730d4043d8716092f25285368f))))
(br 130
(k 5 12 0x264911232253623e9b59889488b357b44273231d4895c4b38ca9a959a2a123a26cb794a72c1)
(br 158
(br 128 (k 5 10 0x4ba44c12e4810c129536418834b86f4d5961fd666b29e479be87a1c294c12cd234db72a593279) (k 6 10 0x86b449ca5a92ab23ab0535125475a23c84c9ac794351d1848960ca42cd6948da225cb30d69b2dd8247cb921d4319))
(br 165
(br 60 (k 5 11 0x1bc52a9e4f43c27473284891d4de3ba6c35abe87a2ca698291a3cb7) (k 6 13 0x8f94a870f64b8de2b91f1bc974384ba1c8223ea791e6f9ac9e9b0de4b90e8b29ebf87e15c878fabe2028787acc1827b37c8f4d96645abcb706b6890248826cd719608c226e022453a5d))
(br 172 (br 53 (k 4 10 0x53c8b20c8743cdf10e8f32c87a5caf) (br 46 (k 3 4 0x2e468aecaec049d) (br 39 (k 5 11 0x1366596e599fc5296660e3c4dd3c8f37d0f26ea3a9e879be87) (br 32 (k 4 5 0xc12dcbb2ccb791e6fa1e87) (br 25 (k 4 6 0x4caec8b2ccb725a6fa1e87) (k 6 13 0x2cc7b20ccb06d3d94a4c875264de3ba6c4d9063f07eb709953e46a68da449828f1670f37c26c832ecb332e6eab95714a9daae7b5aebe55d6ba785b1ccbb479be2ce1e87)))))) (k 5 9 0x21259cdc60a9a6f0f6b5d7c8f53c464c14db7d0f))))))
(br 130
(br 140 (k 6 10 0x2f4cd2ec91abc1c532b32dc26502b8a2eb90fa45aae2d96e6fa2ea1246b497259b44ab8b3264da284bb5ecb925cb6c1) (br 132 (k 6 10 0xad44922589154e5733726ed11572451b4566f490b394a2e8aa3a9cad34315aa485b5c922589a32b) (k 6 12 0x9ea6e99625595a4b5ae21bd2358982ae9371239b9bc5116c8d1239ba0da26fca457caf53c59cdc59c7da349086d3d175c9be1b58339)))
(br 135
(br 104 (k 5 8 0x1321fd52234794e8a160acc1d50e5ba2c8f12a4e96250966af) (br 136 (k 5 9 0xa95b95f5916e60a557515256942284a9598b765b3425cb3254a19295a809beb1) (br 128 (k 6 11 0x1231ccca3ba32831339194ab722c57962ae8b15ea5c64d7f5354399aba03b3d1dca1c664ab30b93c95e3599acb) (k 6 12 0x5cae2a88e214479589832527a96c742b4bd2dcaa94ab3438a9274a52ccad1426089359af450adcf22bc3daccd6658a126450e66b3132cb18252add9b19))))
(br 140
(br 102 (br 80 (k 4 8 0x304a52b41ecfe378be8facc59b2c3f93aaf) (k 6 16 0x3fa9e8fcdd2352c5493a529328308360a02a8a2229132608cc60a12809724c8f44e93247144224a5404b93f89e8f9be5b1265699416e8354a02295824c9bc23e6fa6caf29582444a530489549328d)) (br 158 (k 6 12 0x609748f9be4ea1c68a024cd827922eafa3e6f96c60ae2a8a02650a9294ad2bcb716da28092945c8bccc5b609bc808df16d82970fe266c143860a1c4a2cccb198b3304822dcc12795ea1) (br 165 (k 5 9 0x2a4a5344ad2e41e51f4993ab70d12dcde1fabe8faccaf12e1bd1f598971bd5e6b) (br 53 (k 2 3 0x59d64af) (br 172 (k 6 13 0x1ec41dbc7f23c3f91f4f37c25c659bebebf87e5fcfe2dcb9478c12e48fa79be790fe47a9e6f8a2c750d4b4f2410bb3048f51edebf8b93069e6f95e4f0a53056e5c95e5d) (k 4 7 0x8b9bca3a2eb5d7cafa3c99a2ea3a569dd3cdf))))))
(br 150 (k 5 8 0x8ea850d2a28d13d26f593fad3395149388d8fa3a8bca4344979b8bcab337929bf11) (br 80 (k 5 14 0x17a4ccf5494e6469aa970113580b05154749ba4a8eb4455e4a808cd9baab11) (br 70 (k 5 15 0x32c94860d7c5f1fd4f37c92a0286a546f93c4a8c65d1aeb218295ba90143696494894059b23) (br 145 (br 60 (k 5 7 0x23d4f162a599a9ec7cdf12b8495f9293d8f8b930501a79be97) (br 55 (k 5 9 0x2bc55c8f32e6f5f37c809a288932cad3c58a9666afaaaa7b1f092ac57697) (br 50 (k 5 10 0x163014452952c8fce458cd53d05cc24531849937d629e92a97) (k 6 9 0xc75f534972f45793d5169e6f87d264df4bda43f9254ba3e6f96c264974aa7a66d5458a963194b59d3d15e25caf258f65bac429b350651)))) (k 5 10 0x80c6d2b47d350b32f60254983254545653547e4aaeca42e56228f5fb394fa5ab30916311)))))))))
(br 139
(br 93
(br 130
(k 5 15 0x246ad5554d45612a09824ca73372e53d44c264b92267e889512e4d144646335132e58319)
(br 95
(br 67
(k 4 6 0x3f8ad9fc1c3f46c2b67e8f)
(br 55
(k 4 9 0x23d1b2c5825aa6c9d16b46e0258a94ad)
(br 37 (k 4 10 0xc12e4235463b9164d95e5698c609d444972a5) (br 31 (k 5 11 0x13a1992a8314a50c5341d365698c5893a569ac7704f318ea46a8caf2468f) (br 25 (k 3 4 0x28c7f1ac63) (br 19 (k 4 6 0x20c8f2bc58a6c50d074d95a0ea4693d4663) (br 13 (k 5 9 0x8915a38a34469dc51a0caf27451a0e579063fa6c8b) (br 49 (br 88 (k 2 2 0x2549b) (k 5 16 0x794d9124288e419163bb04b52e4af25422d12288daad1295ca2219a8180a9475)) (k 5 10 0x2c4578fe56c9b1ad4615a0e8dc8c3ca325ccec4692a58a0e4e91950d3d41d4b6b)))))))))
(br 90 (k 6 14 0x4445bc0423e0256c7b92e0c4790eb7abea78df6709980a825c95268a6a94a5a5350792a3b3d2024067a1b50792ac49693f296321fd1f23e6e1fc8f258df13) (br 140 (k 6 10 0x5718c838cc9f983371379fa3e3f91c4699ab3a7b2311e278fe3363e5b2528091244ccd469949e93d6090e899bc266870f683886969ae7a21cb71ed461be2683) (k 5 10 0x454cd089344b9589461624ac0507ba93b515299e8a31472541d1f3357546c8d1d)))))
(br 101
(k 6 11 0x14719424a892288a132914283a4a9ec542bcad2a6324fd7748d424891954529456129d226264d64f45d21d6727e83c4c43a8d6a2d52343d7a15e4f9157921d7229a43cf48cb356f01)
(br 69
(br 78 (k 5 11 0x252879465296a5b933010b5334bd2de0256c25050bf2de0f19) (k 6 11 0x18252c64136a50d707304895a85ba945796f070eac18c8b78784ccc23f8d70710737a24c15fc042fd055c91130542444b94a53992a7a26eafa96bf43e0315))
(br 81
(br 88 (k 5 8 0xd12e492a030f24a1e45d1b49d80ad45697289c148a9125ca22a1) (br 78 (k 6 13 0x8980880a3b3942529465a22253246542b513ead0894951a5086d2845f22632348688d23c913192454a3a93ebf0b580a3246542b7) (br 128 (k 6 15 0xda3f88d4f45d44a949111aa108d574209f46d448893c93250ad44dd1a8c86b5ab442856aaf09b5449f4657ecd26aa18df21e32b90f64c93e43a323ab04999821ecfeb7) (k 6 10 0xad9ec9b07b1ac9b8c9a284ab64649b46e52891a25cac2344b92b8d63a939504753067a1527f1ae4b15))))
(br 61
(br 77 (k 6 14 0x1748780a22b520288a84a52bcad1292ba4ec0489145296028ecf56a50a0ab106f5f5234456a5290a5688357b44224994654246a0acd1152365284a32809194eadc202b541562c1) (k 5 12 0x2c5133890e2acd431d0c8fc648d0d68f1072535b589018fadc57))
(br 57
(br 77 (br 49 (k 3 4 0x2c5191830116a89) (br 91 (k 4 7 0xb14f4c141d190bd334868a9830106a8a8da9d) (k 6 14 0x4a98236ac44f51947e468aa0e1a9d47f107454da25512609bc48c60c1cde1b080c8c8321a2a5884aa24de608fc80a4a272861f8ce1630719d1bc18670b53052780c6c60c1e4657))) (k 5 8 0x274890b11fd3e4796e5b13a2fd3e579ac8096f1b))
(br 53 (k 6 12 0x4cad4a52a4b12e42454a4d5195a9725889d4fafc4892a4f96b37abc15e4f8b152c053d344809a3195f8a51b51b37c809528ca23075a8a511233af4ad46a0a9b) (br 49 (k 5 9 0x3b11f5b91e2d48f27d7e5b0d1284ad58a322d45a94266ac60210abf11eb544a6c3f8ae15d371b) (br 45 (k 6 12 0x294a92c452b042a89f8cafc5fa1c3fa3c3f93358a3eb70b5448bf4162a4f60e608a1424d12a48093ab52b4b730496334ad2c457304335622853ab7918369123fc045a5794e60292ac45ba76769b) (br 141 (k 5 9 0x16f0b1809a2669829b0fe24f015955b2833d4a536bf2024e9094a4b7c0506b7) (br 77 (br 88 (k 5 8 0x3444893a578839bc873fafc2de0214b014b67a1543f5764ab50cd2760268a8505) (k 6 10 0xad2a54a3462a7f0bf2d4868a8da5298301122508af2b5a254a74445422859a688cd2748552952284a96083a9bc6f91e874156a89)) (k 4 9 0xb712a10cdf2753e3f91e5796e4b))))))))))))
(br 145
(br 73
(br 140
(br 130 (k 4 8 0x1be4ca84c12e50911fb592928515abb4511) (br 81 (k 5 11 0x1f91f3f27d1f27694933a50c12a479286da4ca4a80de4689424ca7457932df) (br 102 (k 6 11 0x282712e46fa2499444a10e250a02264a1c4a22550a52bd828488d549724c9ac1bf7f4aeae88d1c26542ad) (br 95 (k 6 10 0x568812b5764b9bf5727b450af1ccd62bd36274b9204ad5dccc3132968a124ad29609014a4795297a569b4509725d9367f) (k 6 14 0x97266276029490d4749d2f497a585c9764ca0497ba9014a54725ece37d691fc40ccd459e9e429419c9760a02b32b4af15ed12e69652eeab38b49e54525e7a6b)))))
(br 128
(br 77 (k 6 10 0x3343f902b116e40a543f9e4578b724af6ab8813693f20eaf55d223fafc52889668ba3592aa595e2bd7e8d17e5899a1d4de3e932a1) (br 165 (k 4 5 0x9917e51cd4669665797a8d) (br 93 (k 5 11 0xcd282b48febf16c651bc3f96e4c9e45f92a66a342da5ca3) (k 6 11 0x611f4991629716ea310c6888941cd1ad95bc5889346f61fd0f4eed65b20e6882c90a8d17f274d6764b12e5091a2dc8d3c92a669467b0bf25e4e195419a89d2549f334b32f51a6b))))
(br 131
(k 5 9 0x8fc94a88c186d053d1a32d4d447da31d2662fd762f563091762ed7e2a33b57d472f56311)
(br 134
(br 136 (k 4 5 0x51c929bf292ce2ccdf5f91b33) (k 6 12 0xa325471a6a764c88d26ca92dd2794b044c8a92dd2794ac42a52794ae454972297574cca394b0220b51bcad224f292c6b225c8da0b444da9e688bb4b91a4ad2957d7f09))
(br 147 (k 0 0 0x0) (br 143 (k 6 13 0xbd26492a725263ac10a8d153f92a7a4f6829ca5a2fca18ab444d91b050972fc91416a21e50558858ce702415a2a0c2468aa260c68963632bea8d164a554d14961329) (br 158 (k 4 8 0x4e44fe4ad116230b22609a2a0ca505) (br 146 (br 135 (k 4 7 0x13558932549832926711) (br 167 (k 4 7 0x2fca3a8aec9d2da5462284ccc88a12a8a8315) (k 6 14 0x4a5154ec7b212292aaad65dd7c58cd652a8a2a67c54692d0a3a4ce0d4bad8a4c552956e57570b75faff67256234bf25c4b97f5f2d695d4535948b3d457629b5f5456d8a8bb5aca4cee673f))) (k 5 11 0x1454e557445354b45c9431d41469e234713f84a0a87ca45097226cb72a5a315)))))))))
(br 91
(br 93 (k 6 12 0x588f22555217c7f518af47d3652a0c478cd13e326f0c13451f5d52a3447d47c7f518814259a8d15234446aa54627562b509b2c4832148d254a31371f2bda22548f2bd8305) (br 78 (k 6 10 0x24a3e96a9b28c66b2c80ca44aa825699616a9b2cccb80963090bf28d0550a1294c644694239962a9) (br 88 (k 6 11 0x2841a35b4ecb615c6f20b1f3d95b8da0c2fd05428a5285062a52ab324a9e88f4251b8693d809014893356c83abc31a531f1bd0609e36ad4328b24a8da915f8b51e4a350894b45394260a9b) (br 128 (k 6 10 0x147472764dccc519966697f1f2363d946659fc2e99a4a84a90a9b1fd7e430f69d8814d8bf8d996284b93f9344ed06399663da36285366595c20cb639a363d8792859661) (k 6 12 0x82b2d7b56c20aa1304a98ca52606128889b2a5a221218d04712049123254a85113f88ca3e834ac82b2cc315)))))
(br 49
(br 93
(br 55 (k 5 12 0x2c4a914f6696282abe624375546896a408fd7e35a6c77132549fc3387e65abc33a3697) (br 175 (k 6 12 0xa8a2258899809fc4b9465f11a4babca88c23896268a031f25649d194defe01867c992bb58d12d6ae158a5838c111a8cb4546bf) (br 187 (k 6 11 0x47caf1a24dd072bd3f47d376d1fc132a33451a2bd1f4b89ba0f834a53b5f91f82d44184b55893b5f99b350be8f95ea9) (br 43 (k 5 10 0x51b26bfac6bf2bc26f2a968874f0994197f58d3695cfc3f93657c9d07) (br 199 (k 6 14 0x4695309182849727d17e178be8f95ed10beb52ae20268b2f1f76d8753d2755ea622a88a9a83d3d8717e3fd5d2747f4e8d8fc8f85e2f9374fd075f95e27) (k 6 12 0x8fa0ebf2bc99a22335054f63e9389ea3e971dc17a9a7fa788d1150911ab52b4a508a8fa8d7e58c4b97f4f49d5e14699114612d5059f88c9259aaa34f61ca7ac71f49c9288a3096a82cffae3f))))))
(br 101
(k 5 8 0x1424259a4aa0b1f1298fcf45c94244c545793d28d6a27a9f2d49926d7b01)
(br 77
(br 88 (k 6 12 0x99202b2a7aa7ad4d11015a9424197e572362b8bc405295a97e6b1468386b41d1e16caf4f8b55fd6c2d4a1478a6339468395b3312e344f6ab8b53354625c832fcbd33a0f1f) (k 6 14 0x5f92a5195e6697a27ccd2f4af1a240afc5195f3347cd61acaf0109e378508ea42b44454246f5f8bf2445b4f8d11bccd529522a57a29e6b56d3347d6a89))
(br 61 (k 4 6 0x15e6b47c5710f4fe02285013463e4d562a3) (br 57 (k 3 6 0x23e2b9632b1fd1b) (br 141 (k 3 4 0x1010fea7a7ea3) (br 149 (k 3 4 0x1ad3d0b544c7cb1) (br 45 (k 3 4 0xddd6c8f2b6a3) (br 29 (k 4 5 0x8096237d37bda8c2c5462c46b10d2f3b) (br 53 (k 6 11 0x27c972bc41d2e23d5f5b11e8f8df43ed7ab0c1468b14dd5229b012031f43c5fcde6a8ca8c479be1158f534df1bf0f4dd478b12e6f95e47d77534df4dd477b1375792e1154d37c809633743d473b) (k 3 3 0x21f5b26683)))))))))))
(br 79
(br 101
(k 6 11 0x54972408e2a0922465431f075548f2389124894288c54549229d132579225094a2323ea4e792857202aa8e7f50b357b01)
(br 77
(br 68 (k 4 5 0x2a4a50a166accc10debf) (br 63 (k 3 4 0x2f4b323e9ea0ab5) (br 88 (k 5 16 0x5aa7a651c40ea4cc04a9425110e3295a96666c348690219522bf414952b4a1) (k 4 7 0x388f227ab52bd32408bf2f4eb01))))
(br 81 (k 5 9 0xc1445121d529266024ec6426602448894ea341ac5a9ed1b5c87b669fc5c9825a962a9) (br 61 (k 4 5 0xf31923f052d447e3283) (br 57 (k 6 13 0x12723eaf9675b0a795e6f97e93dad0723cd62b12cb582e8391e41c564fc8f29b0725d2c93a6a8c9071b) (br 53 (k 6 10 0x11a4a9325cc044ba247f0fa4ca745fac48d91905d1bab84f479be1be47d6d1b9b8468ff012c60e52d8b64d7f2d7570fd3715e3e83) (k 6 8 0x37c418ef5723c8f90737eb647d5b5993f47d5bb596c41cb614d5705c58c1d064dc573b26aad8809fc3f95d071b)))))))
(br 43
(br 61 (br 93 (k 5 13 0x95232bfa6aa34f52b0a30de32938e25f0bc28e32a8a6a4f1bc8f1fcaf) (br 101 (k 2 3 0x5cabc9b) (br 71 (k 4 10 0x2c8feb14146b13d6a669829b) (k 6 12 0x142b50892d51a3a93a58a8c2e5667f0891d5460e2b53353a58a0c0da7f0bc3f93c6f16235a0b1f5a83fad5666682d49e892c46f60a6c13a4f44f80ad465334a14d8b543ca15191aaf)))) (k 6 14 0x11b1625aa6c599dc1229999d9f13d363bafc4d89b5ad7e7f03f99d930ad36af23c41d1b4d91e8313647b2c8d996478995369e2f6b5a566723ccbafa8e4164ebb))
(br 37
(br 55 (br 93 (k 4 7 0x13759d1d2bc82c7c4d91ebf20299a7a5897f4f) (br 101 (k 3 4 0x2131f45501) (k 6 13 0xaf1574def71f51d330972bcd616cbf178bd60c94afcaf3f8a5a5615d5da714c5ec1e3e47c8f2974f99a6c4cd775cd4f8fa8e939cc8f91f4d92e479ec83aae6f8af13cd6218f63fa365f9334d91e83))) (br 163 (k 6 11 0x13aaf15e7f4551f08d578be9fa3e26cff6d296454bb9f8fe20b394455e8fc648f8d150a0b5137d27) (k 6 11 0x10f37c9387f2ee7e1fe1e0ee41e9e3e6f8fc93a9a2ee76465279487f47cbb5e82ecf33d1363fa8ccd0fe4da55271f84dd6c23aed1f13e3c47d1a38a3228cfe20b1f4d88d1c4b54d57777)))
(br 31
(br 61 (br 93 (k 5 10 0x27b1f57caf37ec39973f49c3f89e4f63e57e9c57f0c38901444fe8f1359f8df1b) (k 6 10 0x519066593647a24489327f1125192e28cff1f1366692e2d4b93c92a47c6b1fd47011123c902488bd2ce0223479255a29d)) (k 6 14 0x11f0bd3344a021531f0bd334e8fe9b04f4d95e3f91ed59ad2b17f1b0fe1ae968da0c8aa02cb11e4b8feaf89720c4f1767a2051115e47b0499668c12bcad2957e3060abb))
(br 25
(br 55 (k 6 13 0x51d1f2367f0712a51e598993faecaf23e358fe2575f47d764795e1c52e7b13755c1723d76cdb162ecf6a5a36831761e53d1c53580b2c73) (k 6 9 0x1fc9ca13354652709a91a8f2bd76235358f89c49c43ad88d17caf5d85da35351c63e2cc4c96a05ae659aecff5f0bb4695f544fe2bc97256a332e324664f47))
(br 19
(br 55 (br 93 (k 5 9 0x8d2a49b27a469195b49b8299b1f24eaf2566597b32d6bb3d7c9ba3ebf) (br 153 (k 4 8 0x11e94aaa35a6d6b16ccb) (k 6 16 0x10767c13c73cf94c5899d363b89b3d94b4ac9b1ed2e20e808ea9b57883a6c775f894aaa9b1ad0665c7c2bc8323d964325647d2753d3637d1b1ed2e4789b5799747))) (br 93 (k 4 8 0x15e4b93a51c644785e57c9c4795e8d0be47) (k 6 11 0xbc9b2bcdf23c4d8a380829abc8f37d3a32cb344817a6d2737d63470245624493a8f16251ccd8093aaf4d9064315b4d99628e1e6f9ac57a7a1a29b2cd631f)))
(br 13
(br 55 (br 93 (k 5 8 0x8d96ab12341334f57d1f41b344f527af87f26e3f05136bf) (br 101 (k 4 7 0x28319285094451519b01) (br 65 (k 4 7 0x839beaf2cc838ea4e855414fe9b1ed1b) (k 6 11 0x14f55cdfb59ac730ec3fa8f1b2661b894af67f29f3320a33c7d47bf87f0fe9999c2bab85f99a4c97b8113b552960e9b2f6358fecda568d88299a7f57d360fe95a6d5e2c49d1fd2e7b)))) (br 163 (k 5 10 0x469425aa827f0fe8f93c8fabe7712e5dabc1fd665d97c5792edf) (k 6 11 0x80a7f51147354649fa6c5892a4de0b1f26a2bea2bb1664d95e2f8b32bc9726ccb3f8862c49552c3fa8e3e1fc5f47d535dd7c4163e6fa1e4dc5d9467f47d0f37ebfa7)))
(br 55
(br 93 (k 6 12 0x5ed3c809a35f28a3f92e3456a1fd06278bb3d24e368fe4d886aa5351fc9b418f2086755aac43fa6a266322651acd182288af304eabf1094a55da8899214892d48d49da28889b49d622658305) (br 101 (k 4 6 0x1054a48fc25114542bcd6668f301) (br 65 (k 5 8 0x839beaf11a52afc8f1123a9053fa6c8f88622536479ec3f9671b) (br 61 (k 5 10 0x1624dc7c43d66159ac4310150a1258a362d59b335367f06b4d8fe21abc3fa5c8f) (br 53 (k 6 12 0x4048fa9e93a1e972bc7f29eb3a4ebda56ab82e0972988e1bdec93a3e23e2efe302bd1d49983a369b1221b8b68f) (br 77 (k 6 11 0xc9aaf2b46d4f0752949980a7a414bd6262a5fd5746e5241d1ba39fc14c73c486e183895572662437556fe0dd5516c368aeae1d4c1264bd83c7c4a48f3a9825557a2253333) (k 4 8 0x82deca5d7e3e9996c7f0ff1b)))))))
(br 187 (k 6 13 0xb32ec579768d11f2ed1a6fd7c16a4c88ebb2bcb328ebe6f9fc6f962baab2a599b350a3808cb8fc649fabe255058f8b5264fe9b) (br 163 (br 111 (k 3 5 0x589fcaf23c97) (br 147 (k 3 5 0x42484a83014f519) (k 6 12 0x5da0a972842f91e57a34659762792e4455e47c648c8b12771e5b5199f951178b12249daf83aa5e3e2d4a11948d57a6c23e5dc6529405112c56a40529446ba26529a095126d1941e127f))) (br 175 (k 6 11 0x26c2d5664d901659fc274894fcade5c7f4d9016590c2bf06274b11fd462cc58abd0fa5c7c1b85e1591a11c3760cfe2d4832f95e1fc672bc5fb3a3e17c5a9fd46bb) (k 5 10 0x15e2fa1e6fb2e6b21f5b0c26f9fc6896a51aed1f)))))))))))))))
(br 91
(br 130
(br 78 (k 3 4 0x424bb4a4b1) (br 93 (k 5 12 0x3cab2b4a9ad11a3150f2814e468a2b1146468c242bda237916c1) (br 88 (k 5 10 0x12a9bb44ad284b91a294cf4a48ad849722b53d2e4512ce531f16aa6c34c1) (k 6 12 0x5eccb56d4d1726893634522469424653d47cfe2e519344a12b44f942cb30c549495f5ac8f2d6a0a133f49d0f0a12fade4795f479591949d0f9e8c137e1a23aa2a8ed11428c9f4df4263e93))))
(br 136
(br 93 (k 4 5 0x66947192c42a54683962b5) (br 88 (k 5 12 0x2b44dafc5061aa1a569bac2a4a4a50a02b52569da030f) (br 138 (k 5 9 0x4954934468a92839fc4ad3f5f83ca12bf83a5a87a4c5fa6e87c0547) (k 6 11 0x25683afc83cb4609525095b192770f17e87a33290798c9434711bad8c199a8e2cca53f8862f4cd3049a254bd3344da36bf2b95d2f4bf334953089fa4e94afd0f4652701))))
(br 142 (k 6 16 0x334bf0a93c90209b28d03194a5092f43054683ae57e4648ca0ea98793325ad14654293182428849c465344a35aa5a146d1508d124a9ea772987ac447d4295a5a87c542cd429d109346329692abb) (br 157 (k 6 12 0x3062a4e9771921e9293d51e33010d10b3498fe58c34ad46d7e2e4d12fc838c85dc35193056a4ac5522b5d2b61f29) (br 148 (br 163 (k 4 7 0x182808934057268c645652786a368ca12b5) (br 140 (k 4 7 0xad126d11c47940480926b9126c1) (br 150 (k 3 5 0x5fa96aca4f0d) (br 90 (k 5 8 0x404a6a1a4eac4a9093ac4bb86a944349d589b424f0d588c2c1) (k 6 12 0x1623fc348fad645c051b0da59c243455d2b48dafad2a08afcae1b15086acc6d499826895b435624e8cb808b91f4ad3450d8ac3cc195aa9a1f37))))) (k 5 9 0x142234a149851a853a5dc648fa4e8aa6e5a8cb878a3cf4a32fe33010b92c5015f96b09))))))
(br 157
(br 79
(br 128 (k 6 11 0x99a8a5295751d37b4aee9fc6489a529b9575144b916bf17a5fcfc5aa669fb042f6962f6265fdde32464bf8aa4f351412a337466b24de2711) (br 78 (k 3 4 0x334b12a491) (br 88 (k 4 5 0x17e5aa0b2917e8296b11) (k 6 14 0x2858319232a0c743063244e5aa0c4460a224891925d520df609724c9071925caecdd05266bf4488ca0ab92a482a22892d4ff290a10fe812a4c18c88cae60a8e892b04911518ca5aa994a2315))))
(br 61
(br 93 (k 6 11 0x46a0b370e24aa5c46919828954b851a22b520c93c14be12e7f1784174ea99fc7f5f0b15a8b5af8b52d9194b50517d064bcfc468feaf) (br 128 (k 5 8 0x4650f26e93a82a58df2bd3f8c89ec652787ca460cb5c4d3d8c96b37e1f35) (br 78 (k 4 7 0x8ac6494a4a5795a8a962d1) (br 88 (k 5 13 0x1371a24c9bf0504dd2ed1184993f89e6f9e4831a25ca8494a4e9aa230f086ca53d4d906b5) (k 6 12 0x22223292b7c88c3e5211aaf37e8e4652726e7a93049ae6528889b2bda25a9fc1a248ad48d1e65216b2945a7a419262d4bd1fd3689)))))
(br 49
(br 73 (br 130 (k 4 8 0x95a932950d3d4548ac6487a7f13) (br 135 (k 4 6 0x13d9aa53190b12f66b0116266aeb11) (k 6 13 0x9b28cf2469015089c99abac4529a08a15070e22b114d6fa44529476d224f29aaafc142c1999769e93d808689833319b0188852cce3a37caccfd2794c6422b5988a3a949194e52989a7b2d))) (k 6 10 0x5b4cd1280962a32fc8317e6f8d69b16a82ade46d072f882d6c6b3f8a5254466ae171166741d7ebb))
(br 43
(br 73 (k 6 13 0x146238b6a5a342fa0c282b3294833f8bea107d37e3222a449674f59c6f9473f41e223445dc663a28cdf1ae52bf11a2c4a35f95f0f1158c93f43e2643e1b05) (k 6 13 0x7908659976b54144d89b59d07418b69b88da0d474dede4f03b598b345851d7d7626eb5285362d9fc3f84ea8ebe8397c345363590659afcdf0b930546359170f))
(br 37
(br 67 (br 135 (k 4 8 0x18258a8c5892e831ac93106bf2f6b3) (br 111 (k 4 8 0x5495a669829b17b4d52635afc3fa2c66972a3) (k 6 15 0xbb09720c5d91e32aa94244e5a82893a584f52c5e20a47545350ac8d1c4be25a82a5cff3f25a82a962ec972664ba0c9e126973fd3c3462aa893a58a7a4d60217268c65514de52bf))) (br 163 (k 3 4 0x25a9716d4b) (k 6 10 0x43c49d7e8ca1f1121e96cd4a7a4eab85999c972be1e20b4f41d2725288c3c7fa70bb456329ca6a2330f49e524d60245493ca5011fe3c52d555f8a5ccd511bf154a6329689aca5014461f77)))
(br 31
(br 73 (br 130 (k 5 12 0x2a2a7a929ea868aa268cb442ed2e3ca6459a224e9f4df) (br 135 (k 4 8 0x99a2b192e4b12666fca42e66b0125711) (k 6 10 0x15f892046b0a3609a25da342ec7f37cb98c9e49e8b92b4af2ce325da5c0fac1224b98c92b495352668095b19888d12e45cc663a2ee8aab75759e525364ebf))) (k 6 12 0x46d12809624e83b3fa8c6b09d4056a669829b1334d8a6178d6bf0b12fd361d8d6b308ca8d0755d1b9f882d7c2da5d8f3f821a5c831475fa7868d5d0719d7ebb))
(br 25
(br 67 (k 6 12 0x19a5c982a31ac8318237c7f4ba4c1c44b91c1b492159167f49906bf14b4d62a4486b46e022a562b3023c65414b5050bc7f9f851a0e5faf9351fe9e545352357ebb) (br 163 (k 4 6 0x1e4a105b3f95e6fc154b) (br 199 (k 4 6 0x1194e445632a8cd4879be9fa4f2925301) (br 175 (br 93 (k 3 3 0x5f146bf22705) (br 45 (k 4 8 0xdf05c7f0fe13afc878dc6724a5f17f33) (k 6 16 0xa53f84e1746d4b94c771468397c4652544d0d8aacab7907adaa29e93a335134a53580a668b4ac22d7e41a1e3f95e218ce2b))) (k 2 2 0x37caf)))))
(br 19
(br 73 (br 135 (k 5 8 0x50666305718ac65052aa9ea2695ab72944428e6a94a4f01) (k 6 11 0x21d052347725c8aa029987753dbe10e1b8eedf28e7e839014a53393afc4686fcfd0749d7e4197c2345f20e0a182689725320c475f946af)) (k 5 7 0x13659a244cd12a30bf599351ad3651c0434536519529d2324195225c9e41d7ebb))
(br 13
(br 67
(br 111 (k 4 6 0xc125c2fcfe54a4c2392e2d4a55fa6c66972a3) (br 135 (k 4 5 0x17e931822d916a3146b3) (br 39 (k 5 7 0x4dd4b4142da973f17c60e6ecd8b67f0b59ba976f) (k 6 12 0xb92d48d2ec458d64d97737076218d6afa5c5b1162d9061d85e1588b338a62be8cc45354fe0e22c832ee36bf0b785d7ea3a7eaf8562ec93338a624c6b2ec834fe0e5f))))
(br 163 (k 3 5 0x5b25cdf52caf) (br 211 (k 5 8 0x83aef1943d2d1275f93396a3287c446fa1e93ca4b4ab705) (br 223 (k 5 11 0x23287c44aaa5b3525a8c8bf28d193357544e22222bf44d2d9aa1e2ee0b5f) (br 175 (k 6 12 0xee2cd07298be15a409fcb6bf17e8308b16d7e51a5c3049d2e4ad5fa266694719232808cd5d51388a3aa143c4563295a1b05) (k 5 9 0xa0ccd152ec96a1e44ca325d6f267518cc4419a89a97338c9132c6033525a4d5514461f29))))))
(br 7
(br 73 (br 163 (k 4 6 0xaf8ca5ca10df4b88e2dc154b) (br 187 (k 6 9 0x2850f4644ad7eaa9155465a879518cc4480aaa87a5a4cc9940633352aab3abea0a5a69d654361f29) (br 199 (k 5 7 0x8ac648ace48caa3351252e92743d25869054b5279cca44665301) (br 211 (k 5 10 0x2fcdf41c83c3c87857b7d66ad8af218da37c6722cbb4b8bf43caf609012ce89c460f5f) (br 223 (k 5 11 0x272bf5a52d2671943c20e2fd7d7e4b9428ca1f112d253d3f8c91187a5b351198aa7b05) (k 6 12 0x20c83afc5f9fd4f17e4bb7d6f0298ec5b9fb0eb7c3c2c4a322cbb4b85f11588a6a37e523b0fa68916a79bf8b20f535f94f4e5424a51187894c653d44c2ce529ec360b5f)))))) (k 5 10 0x2750109b2e4b328cbb176033509b809198e91982a04808c217e9b28cb3588d1304b12a57711))
(br 67
(br 136 (k 6 12 0x2cc612542257e41a1e37d0f94933a8a8e9316633359254cd4d9470126e808bf92c545195f1822cd05054dca3ded36a892d9a952b106720a5faf87f9f89719e9e304b13457e3074f4fc9ebb) (br 130 (k 4 6 0x4649b1c4306324da4c8d1725d) (br 148 (k 6 10 0x2cca92ec87a7eada2b352ba8dd648ca9696a6f475444debe9f86714d1b4dd7e6f8b387a9437e32879061fd0f14cdf26d7e93) (k 6 11 0xfe4d94a2ed05494e414a9351e665dc642041a4451462aa1305618caa211a60aef1927ea6c3d370df8ca9653e1e9bc549bc960335))))
(br 163 (k 5 7 0x8f051e4afa841fca38c93d96a5c6f96c578ef4b) (br 199 (k 5 10 0x1194e5350c15fb264967e6fa4e87ca5010bf4b56743e5377) (br 211 (k 6 10 0x4048ca1f114a48294620e7f20e5991247146775f8971293f8eebf415be445050160f92e33b7d27578af1fe1f5f) (br 223 (k 6 16 0x2fd694b4999771943c133ac99a89aeb5f24f87257695faaa4565a4063287c444f4cd2c4a3afa1e969333527b05) (br 175 (k 6 12 0x1e451a5c28cfe2fa844045a45499a2a41d5944e022d888868b63a177113a8519bf5d1466fa5cad94afc8994688c3c879298c91189a1b05) (k 6 10 0x89a4b33454bb2565465aaaa1e17e89947335bd518cc448c976a8a02444bb5450116933351354461f29)))))))))))))))))
(br 163
(br 73
(br 130 (k 6 11 0x27e57a6c8d49cbca925097256d3f949831f1498fcf48896d689730d0bbaf88b2d9273792795a97130bb2cd134ac9b52e7e28d821a3294f539b492b4a62b19) (br 80 (k 4 7 0x8ed04b1344518a34f49d8ec650123311) (k 6 14 0x10d2531d4d51115f2f445ca48e57d2b1988ba586b21c6d1fca34b8872f4459be80ca4b6504bd264813449497a97404ca2ec609a2809e4de3450125e2252e6b190a08e268a03298c85ec666a8d)))
(br 61
(br 79 (k 6 12 0x80ca51109eaba86ca5118093a26d62b51826591697162808b188a8437ca144941424df8a8a35893b05) (k 6 14 0x464c12c48aa270142496a331107f1c56a9688fdcd5f52c5b4dc45a5e324da6a466a32909b5a91f968bb276331d12d474fe13b1926d6d5467e2cc4d92c4d9763e478599fc8fb79bf05))
(br 55
(k 6 15 0x105366b59ac466d6cdc6c50a0a4056a9b1825a9358093a8b2224a602cb02688938a6e80ad4cd2f4c14d91e3988fabf4b4ac9b22ca7c6d661a24d17c7120b134dd76166b4aec731fd1128494c059687)
(br 43
(br 130 (k 5 8 0x659bea6a3646cbb9b176388ff6b22a8f93a23e5b2333752c9632c66177069f) (k 6 10 0x519965dca5111624a50e10287af9292a6969ba6a1629ba1e22b5052eaa86a2b19948cd52e5a19aa5c652d9aa344493a5889ba1e023463a2c622a1))
(br 37
(br 79 (k 6 11 0x2849712e46a0a9e94252d3728666892329498284c7c8c8f25a942506230116a2f4b5809529d13639946b1) (k 6 12 0xa592f19202a1202b54b48c87f0fc5332c5f23e6f1114b22345604a5d65138ca6e9a945426a32926aa891f9688f91c6516ca123e9752e331d11fb6847a6ebb4549d8c93f4b5394dea305))
(br 31
(br 169 (k 5 8 0x11d0e25cfe39a6c46a0a6b13a80b2c47d4fb992ebb) (k 6 13 0x22268a6e8ca5c0dfcd9a286a2b294d6324d65a8d05f9493e9aa224d51127c66b51be32c9d4f89f19c144d5111294d51143a5e32223193c94b4a49bc453527d6a32e0b83))
(br 25 (br 79 (k 5 9 0x5b0ac3a95e6096a446024ea2c8da962d4b6b323e4ea02cb) (k 6 13 0x4049d2c47f11988a6a46a0abb1524148d5da3c1fc21d3d5f5da5c479ac469523f9cc5da2c47c9eaf86b46cfe46cbeb3202afade8f91ecb)) (br 19 (k 6 12 0x1098aa7d331851f0b525e5288c044fa742faec2528ed2c45966659765b8c8bb4b8df23c809629f5a8b140511508df5447182dac659012c52e5d91332d01a584d9969f53d1f37e6f53) (br 13 (k 6 13 0x8f8a38ca5c4b87b2d52c22d6a474dc40a22651466f96c9a94a88a34404b93066a52a22a11361c49b40a230505f336320971cc665288a3a9681866a88c049d5a901445422760a9f) (br 169 (k 6 13 0x25d8743a6c2b2b73709d405374b1363b09f4bb36a5c6c4b92944a229993a80b2c4e93580a2c25c94d2d378083c4ba6ebb) (br 205 (k 5 9 0x4d4a125d3726e4bca4459665d92e464b525e5282dac2d632848b5c64972d4a594a0a9f16311) (br 181 (k 6 12 0x6127542a5c648ca12a8a5c80a32b54b4a0a5a08765c7d332ee331d03c94a9f8c89eacf194b93527d6b2925a8cc4416c973f8e246aa305) (k 5 8 0x4fc64b50cd8c96a50cd42747f2ee331d2324b88f9bc444e96305)))))))))))))
(br 169
(br 67
(br 73 (k 6 10 0x5f9542b2a4712268b56c4197e23256a8d5b20d2e82aec41d2e6b1062149d1fcbb5f92d4751150a0a9b) (k 6 9 0x32c9b20a414bf94a24548b5284bf4d946b11529d2129ba2286a3e89a3614b2fe6b3719a9ec665301))
(br 61 (k 6 10 0x2244f56a50a0ab11629d0a5cd56a5063250a230123a2d251ca535446324454225319405118791927ea6ab6b5c7e0a93) (br 55 (k 6 11 0xb7a3f4b0ff1b14a449be578fe9b1367317e4e9114a6028b25257a02cb20e2f92e23250b048917ea523b07182b4c153629693a1f294cd0145888afc56c64974157693) (br 49 (k 6 12 0x414bf47cb589b28e222fc7328c9b9a997011054dad64163639946b1129252b4a5b1d2f2389bf115f8494d15faec8b4b9421e46b12e8b19a51aee3249d4f50d1327e4dc7e0a22e1e93) (br 37 (br 79 (k 5 10 0x99a3f194b499c254d10130632968b15f96b290932763296c743065258c449ea3f05) (k 6 10 0x80a5abd60d4d4245fad296a125dd338ca1f1d13f8c9199686b44d9b22d5b87ca41f9be43e531123ea7a92a1a7a89a3226c7f05)) (br 73 (br 93 (k 5 9 0x23a89a1a80a6a88afc2fca3608992b54a28d2f1925a3063e56e4f05) (k 6 9 0x11951afc8323e83a5cbb927adaf70f11d4457e508cd1e46b252bf8ca0a9b21e8388cca52d2853621e6b9aa0b4b14b43d279489f57e66446028b)) (k 6 11 0x998fa4cc65052fc266325097260a123ac7cac94a22d4b0aca326e6a658bd32e23010bd32e0254a743595214ab5285054d946b1)))))))
(br 101 (k 4 7 0x82a6b1f4f53327488a9b01) (br 69 (k 5 8 0x20a4b93349d263fca44460e8987f9bc549d083afe6aa6a8244e2301) (br 77 (k 6 10 0x465090c18c97e5aca45fa5a5ad348ca1229653412325897e5ac7421d428c96a10a48a4d7f110c14a63f05) (br 165 (k 5 11 0x4652d4544cd1f8ca5a5aca48f9ec5aa5b4d16b29653411093895247c9d8cc748c91b05) (k 6 11 0x22682c7d2718323d6f9faae89a4e8fdac47e0e479be47ed621230afd2d414df49882b7d662d5462d48ea848fc14f75b))))))))))))
  · exact (br 106
(br 104
(br 137
(k 6 11 0x15e872354341c24ceec388e406ce839832be6e2843ea8c6b2bd0f3b16657952a1cbc2350146546294ad2e4c92bcc14d88f90e488de9b20d7f17)
(br 132
(br 130 (k 4 6 0x5696e5f844cfd374d9671f) (k 6 11 0x1012dd0b222978f241cdc59a3e85a3424d6e8591b2312b50d37436522dd1748e2a555238f92f4ed2980afc2a53a3f8a548e1a49a0e1ad075888da4c7b26e3e16f2b47e16c923eac92385a2b19))
(br 142
(br 131 (k 4 7 0x143294af2cc96a57154651f) (br 143 (k 5 10 0x48d0f858fe8ca8cb70d695afc8595e4988cc5d7e20ab124d6e9b16eb3) (k 6 16 0x91cf4a8ccc5f992a0a1f2942c29ab12be9d4548a8ab835ac635592d9da5e918b15b8a396f2385cac439234e8b32fd2b948fe50c7b4ad2385c64828bf23c9b51cb353d261728f1569b2bcb74ae170d)))
(br 92
(k 6 13 0x55a5f0d46c97c0519504b148c2de56a1c2c4d9154ce4a8384dc5d298091548e321de173b1529185aa3c831dc9b10eaf85d3c17f1750602406529689ea530148e3345)
(br 87
(br 162 (k 5 9 0x83a56978a988a74a1a572925e82c7c2752d1b50792a22b10bf8ba0e8fa5e2de2301) (br 172 (k 4 5 0x4a50120283a86b129f0b) (br 177 (k 5 9 0x11926d0b2dc36b7a2c6dac08fa52da4858b142e76b52164167691) (br 182 (k 5 8 0x4bd0548ca390f0b1114553a499114156280a173b) (k 6 13 0x9ea0a8acec8589d2c50b9d8b11f483a915480901416769129454a164648cc050b9de5491a1624c9d12683a027d20a912950b9de2c549368590142e778111655936858bf50d014dcb341e7777)))))
(br 157 (br 72 (k 3 6 0x22e95a2a9b41d05) (br 67 (k 4 9 0x2da7a4b97ea7a029b1114650b4dcad07) (k 6 16 0xbf4ad070932c49745d7e04aa4cb15ba2e5b25cbfada9ea185bc667a4a5199b8b152cbf808b742e569b))) (k 3 6 0x9ca829496d88c052d)))))))
(br 95
(br 128
(br 139 (br 137 (k 4 9 0xd30cdccc8f47cde31a6c69cec8b) (k 6 14 0xab097db6d2ccb1244a3294b344668aaf16e4657d2ad6b4d4b72968ab92b62ad9a52852a6a5bdb55d335736313755cfed58d61ac57c194b5ae3e21eb7092feb396e62c632dd3645933559a73b)) (br 151 (k 6 11 0x57c8711a932ee9baac8f98c4dc6355e5c84909afb2e7112655dec558c638d448997284cd49d9722ce12b7) (k 6 13 0x4dd539aaac8499ab70b22389b2dcab598d61429320eaba1e6b253552ccaa98d3720e9baac99ade6b3b092a6707334771363992669a1c33526572aa639d8de14a57a8b07276a9cdd563356f11)))
(br 143 (br 145 (k 5 8 0x475092e441d2e8baaf4b10749d6cb70de8396f2b) (k 6 14 0x1271d4256b0c116e96166b734d358da572f2528391d5ba5f5303786cb70752750e5b92d53162634d8ada6cd6b5829536892c46ba584da2491226a1519a717)) (br 88 (k 5 11 0x47a1d3745c4951545e126088ea4a50a2b4988aca45eb617b1199a7b07) (br 78 (k 5 10 0x19315475134a53d24694a2a266adaa2cd2bd1316e91c55431920e8c92b09) (br 148 (k 5 8 0x1232dc4ed2344c6448e128ea22225118c9fc2b62f1323aaca1288857b063225e871de2693) (br 158 (k 4 9 0x13b2dc8948e2b191263fd0491232b9) (k 6 10 0x43c65131199d891a2c1c4d866b04a18cadc84a222e63a4262e0b93066b3b1723aadc6689baacb75c95f238c84d6329ca133b4be265ed1b4ac2261260cbe1b15)))))))
(br 92
(br 128
(br 133 (k 6 10 0x4b87b284975189b5b85ba6c8f4ad571914f47d2b12e9e95b1951956b52568f91f5bc3c2dd3f95aee3da3ed3) (br 151 (k 5 7 0x59844acd56439fc4ac975598c59a5650a1e3ba3eb7) (br 139 (k 6 12 0x4f4cd9bace56d3fa1937495358394b8fd145899b632324199a2dda655c241ae6ea1ace2ae0f3b1365a8cd508a1579a713) (k 6 11 0x294459373509f94d1d5312b50e8ea9ad6528b128d592d6a3cf66aab27a56962233595150994adc16e9b4acad8ca3687a2644c4da0e899fc3e9acb115b545159e934b69626d2b66b3b))))
(br 88 (k 5 9 0x97a2ed313ec9285090592855611e59aacd348ca1a4ac947e1307) (br 133 (br 143 (k 5 10 0x129129ad8da308ea26d122267e27b5119aa19198319) (k 6 11 0x10e6995ea3acf194252504fd431918d465b91705d8ca3d56224c192d0c16e810eaa13063215f19a78752264a9b0811c4a1304184712852e919826b15660a26332b)) (br 68 (k 6 12 0x26c71b88cd475594b6a260ca414643d449b27a4389b2659ac128a71949031914647936699671341c245464d9671f) (br 138 (br 53 (k 4 8 0x4bc9a8cd5653d91c651f44d17) (k 6 16 0x5053d5645052584cbc26d2b84ab32913b2dd9a9e8479a65796e59a568fb353d91850c8d3b5190e28260b348728e5319066c65093f93d8bc1c508ea8e99226a64e05b19da5f13)) (k 3 6 0x2dc8723ca32cc9b))))))
(br 86 (k 6 15 0x4ed2f22657879225090ab24da69ba1f294bd0b1668ac659a2ad0f464a15b859c4d6b011014a59a5a96e2de1289c3447d1566a26848cd2f5622d4899121431966c5e0307) (br 89 (br 137 (k 6 15 0x2029356d33afa9f672cf8711c8794269d5c84a3a88c1d3725a829119ba0e57252a7852a233b60d77223339bb2eab9114760e57ed69f2768d92b379272f) (k 6 11 0x19a4da3b192c466912609624962b114243363e18295c755994a2a84c345a89f2c58241d564996e2d54a4ed2f24cc15788da5628a84c14644ec93448ab58ca455cbd9a1624c92ad34661301)) (k 6 12 0x4f94634c5d2f42c45d4d42cf68a91783abca521658a5eab12e8389b41e7648a1a27d174be2652ad45792e498934d8cd4ed56c129a4b94a12658a6e76b7))))))
(br 100
(br 98
(br 137
(br 139 (k 6 12 0x4cd1f23e9893b5b2b78b15c6ea6224c9f4e8af6f1314ed4c516629ca328126296a324452d99a3f3702257a8e996912bc9b4b86da6a632908b32c9b41d3e34ccb41caeb9) (br 151 (k 6 9 0xa8ce44ba9a8fd24a6cc45189715d5e5552d5397e2bca7236bf4989ba253f292e224ebe4c937276a294a6711) (br 157 (k 6 12 0x524d1465312a65ca8b515bd3304ea6232d6ea6b7967a2a6e99a37110931ad0f27d2e55d4e4c66f29) (k 6 11 0x1574cc4d9168dcdd070a2c952d4c6b64b5374e6a22bc9b17aaaa5a87a9c671124da7e535314fa9a0e9ba533512e238ce83ade28caf26c4b93653a0e9f1bc26d267ba9a671d))))
(br 92
(br 133 (k 6 14 0xf6ad94291a2a47563252aa92a6aa4a52968a5d863b1f1754bd0995a3edd2728ea530d1a61323a93edd1346d2f51d4344ea1aa1518ba585152852b19) (br 139 (k 5 9 0x692c44bd964d9ba83a7c56d062624ac65966e8cb8fa0e5709b8fa32b7) (br 145 (k 6 14 0x1963da3e0f62597c4715e0e5dd5f0fd2f15ceea320c8f99645a5c4bb4c51a5e58a0eaf0488e2a34bc9565a0e9f25617e3eb7) (k 6 12 0x20ea34c4b114658ca5352564f8b194cecbbabea993e2655f8e9624a84ba6c5fa3a762c66ab7132afa762572543498c7e5224b293753e47d6f2f))))
(br 132
(br 134 (k 5 9 0xb727c2a547232466b25491afc05a9fa2a98a447394cbc5a6531d) (br 148 (k 6 13 0x25eaf93f52e564bd7f2548c2fe4b5517b430790e60f85a24a347d12e9d2f64b3724648e56cb0af26c9d4b9694de7e91c7c4e97b31) (br 155 (k 5 9 0x27cb71592a5464a97e58c8c26b023c9a2134796ea8e8fcbc4ec9b32cd3839358c9ba26e3f17) (br 141 (k 4 7 0x32cdd4948cc2d2344517) (k 6 13 0x42d354bd234c448cbf4be3e9597559c5d8c891c94cb37543247194c4e74514557952538772dca722f4b23e98a879151917b391d48d17176b23c8a74a898c5c4ba0e8b96f235f8a1d7e5e9d)))))
(br 87
(br 95 (k 5 10 0x3691651c5c476328f86e4b93b5390d83a4c4ce2e9d917499bc45d373591754eb639a5657) (br 88 (k 5 9 0x24c94a7123928d653cdc2dd0b48e4b2b26ea2b744a63a8ac7c48e6f07) (br 151 (k 5 11 0x1314b5494e498ca49ba57112531522b5923e25cb7958519ed4f1d13e49d3d3b) (br 172 (k 5 10 0x45d1d4350b24a96a528aa1a51e168b8d18ea8c8ba16345465d) (br 179 (k 5 6 0x28f4b57c24d468ecec94a768eadc20e6f24d4717) (br 186 (k 5 10 0x45d0b28e8b9475ac83927230af1798883a5649c450b45d299d89f24d4342e9ea3) (k 6 10 0x1294448b94f1d24649a174f26f3b21a889292566b8eada51537b19474d51d48e6248d5fa79079d92345d0b29ea2a6e86a8cbb4b)))))))
(br 77
(br 152 (k 5 8 0x4a45bcd494d1c4ea3694cec9f14d5ba8e4f83dd9e771d26e8d9254a515a9a3a46d295893f17) (br 167 (k 4 8 0x474bf095ced4ea289665c2c9f) (br 162 (k 5 6 0x10b4b5354a45fa6f11112959174b8a6d5c533d9bb1d) (k 6 11 0x4ad191ce6e1ed534ea37112b6a1a570b2ba96ca449a2e4f895549155b892a57293c90b12e8aadd175192958849c5cb75fc7485a52465153750d2172b41e3b59))))
(br 157 (k 4 9 0x7b17e838f653d5b50cd14650749a44d3) (br 142 (br 57 (k 4 7 0x4bc952fc959968397e27d4f29a4691) (br 52 (k 4 8 0x1964f96f4d57d172f47d) (br 47 (k 5 7 0x2525ea8c24616978f6a723e53adc8ba465ba36bf) (br 167 (k 4 4 0x4bc45a36932be5e9630b) (k 6 13 0x29cb12dcbf0bf28cb7868cb5dc248e65248cbf40a3634ccb28f1624c9f2dcbf3e89f2dca3208dc5b97e24c9f2dcbf14e5b8f64f9a665946911b95428c6b46d7e146bf8f8b7958d3839964b))))) (k 6 11 0x58c95191235f962b3c4488cbc4bd26318f6a39534bc8b1ed6e9193e58ca42fd1f20d63ad9168d99717))))))))
(br 95
(br 143
(br 145 (br 91 (k 4 7 0xfe24a9d2a49743a2ca3) (k 6 11 0x31a74af09daba2f4b046a7489142299fd0e234952bca91fcc6cb02a50e831aeaf2b09513aa928487a5d174395e8b15b22eee57a9ea30af46ab64a6329a8fe4651755c7725d1693)) (br 91 (k 6 13 0x7f11abba9c2566d98ab68a982274611d52e2a68756eee454c125cb125a2c8499a2c74b8ea4c5dc5125c96a323a2752e2c5829b) (br 151 (k 6 14 0xcb1fc44caf45a568d8a62d8d6659466f0a293b511fc4baa53545a568d8b65ac46a0cd61fd3565a1c46b363fa6abd943a5a3693) (br 149 (k 0 0 0x0) (br 139 (br 101 (k 4 7 0x105464318832ba74849844e9ac899d515) (k 6 10 0xb91514652612650c64774b0d75b16c2e55b35a96a31454a494906870d8872588a89d8ecc5414a6a612eb119a8931865275269b2265793626caf3193943894ce5268b)) (k 4 6 0x287294d54141c4da6ab5a971d))))))
(br 138
(br 134 (k 5 9 0x2beab21c9b4648d256b711a5bc8c50c8d2de532f) (br 137 (k 5 10 0x11d1cc94aaa2ae9aa0f5346d299889b50a4c49a6aa191b2f) (br 140 (k 4 7 0x2345e682c48afb291b230af05) (br 131 (br 136 (k 4 7 0x126ad997535bc4da6aab27737) (k 5 16 0xab04c4fe35926d5a6743545562ae366591d4d91b1730653946499435b5518bced35)) (k 6 13 0x12323a9194323a9b25ab7988aecc66ed10fe4d91a4a5231369d5352d68c948b8931363fa6aab157110b946d37a18b94deda9ac5c8dcbe62565392355f4452f5464a4be564d646dd)))))
(br 148
(br 88 (k 3 4 0x1254dc8ecc49792713) (br 83 (k 6 10 0x4353508ca4eaeb3a7f3b4dc8ca6aa1a762ee2bd0d514d6a6ab1314352655886aacfe54cbc0be21cc61a8cab62630d3448d36a9a43582b7) (br 73 (k 5 10 0x13b5784895d419899a20d498ec6468c944da9226e4a334a52beff0d0975194a5793713) (br 63 (k 5 7 0xa1cc52b2dc2de62ada471910e5b9370d10e4ba46cb) (k 6 12 0x55a5e8b96e432469ba2e5bccc4696f5b0834e95257a5e45d2f1bd46465352a5565b95c8c92f89a1a6114123646494894748d8b8ab9d871979aca08ae23aa69a9524d96e9791a2351275)))))
(br 83 (k 5 9 0x878eccc2ad3599d4c99c1455a12888ab4148799cec55cbc21a95a76c123295a766d99add5b) (br 88 (k 6 12 0x4cc99c5d6f2dc50c5b2349b899235bc92d4e0e8da4c21d2b2cea1c1e3a8b907285318893182a12ab1ba89a2c4753348d056ea869b9354453383a2765109415264d96f5b) (br 68 (k 5 8 0x4753b20aa991a8ec5d234bc438ab54e2e838ee93) (br 63 (k 5 12 0x3990e8e94aab4ed5b20d2b32c9b11741d4f21d562967641d3693) (br 58 (k 5 7 0x222ab2233b2dd2f0769d99723226a2a329aa5a275534be0b17) (br 53 (k 5 9 0x10720e9bc8d3b2622351d555ba4c6869b8cd83c5d2f) (k 6 12 0x4c632929ba83aad530dda8d145b91a4dc3423b194d43790ea92dd56375072dd362a59695a7445d072dd56ad8a90c65496eab4ea565713b2955665936445054352661))))))))))
(br 110
(br 133
(br 101 (k 4 6 0xd682c742acbd958a78fa4b09) (br 143 (k 5 10 0x414aec5ac6831ec50d725e8eeb385fa387b53a8c9314697) (br 149 (br 85 (k 6 11 0x424ab95c66a8a84a774714a53c53cbe9dd1d3f669114254997962a70911ec735383f8e6a7668a71bca1589452c52e9b0a7d5cae83) (k 5 10 0x1dc1ef0e87ae615c7b41a9d47018cd650ae4a54354645a5c5489960d4e9b)) (br 161 (k 6 11 0x25c5745c335566097a5cc64424a52b936a3a8c335674be82a4961664cd27509146b927eb5aa2c0d151b8ca9ca0ab268a330d) (k 6 9 0x1454ed2d46c99a5e87c9429cfa2c8b3942a70bd53a0c7792d3c92d6c232cd2951d53afeb992d48eb70d)))))
(br 143
(k 6 12 0x4149712d2a63aa332c51d058693a8da4c5c851996a91fd431968dcd60b2f03d8d76f6152d2a54645883abd26274891fd97231963f92717)
(br 138
(br 145 (k 3 4 0x57cac8323acb) (br 139 (k 5 10 0x2bf074d42e4cd8390684d0c136ab3451ba1a6a3bcc42c4b9424af4d899a6d573723acb) (br 136 (k 5 11 0x8d66a763895e8ed455f11d414cd5590e50aaa2ad1b35a6c66a3b35137a395346e6b31) (k 6 9 0x2869aaaccb26c9d9514ed3555a5f3713b55a6e8dc651313b24ece4ec93a18ab3594f1734346ccb98896b454925e9dcc51b95a271d))))
(br 88 (br 163 (k 5 8 0x14f4ac4d94f310b23592d4ed1b4ae862ac95ae55398c7426e6e3591d46e8705) (k 6 12 0x4ac89a5654d450ba52916b91124a95257d36aba8c75172be9a891cdc9d136aba8a631111ba192f4ce27050a18ab98d463a8da4688d9491a2f5b)) (br 83 (br 173 (k 3 4 0x28e9daa311) (br 130 (k 5 9 0xa998c751146d3511d1ecaf21c9fa394f50d339dc648ca129ba5e87a2351) (k 6 16 0x28e22cac8d131a3a77191310cc4761d7343cb3a633b20e9327d43a381fc9b43d1d433349555c7466a6651a3b3527684859d434c5565ca8b4728f3b54e3a9aa4b51098c768f2f))) (k 5 9 0xcd26d3b2762362e91a5eaf2945593686a4aa92e450e2e2b8af28e263ba0e93))))))
(br 101
(br 133
(br 130 (k 4 6 0x1455788bce53584c650d) (br 60 (k 3 4 0x3461b5917a2f63f09) (br 151 (k 4 6 0x172a2c9492c251f14a1657747d730d) (k 6 11 0x11943445e128e89b2951d426ea55583958a78fa1aa323a28d72a7a1367123304af92a528aa1225ab94251d8c826d46b92be1a12d51a4a68ae47d424af434d759))))
(br 83
(k 6 11 0x2dc754b2337334d3541469ca43f9312bd09548d343cbc60952a3a7c26a8ccc652828a0a6a2da9a9ec9f88cc53651c6b4152f28ea9a0a97b175124a95a332920f158ea12ab)
(br 143 (k 6 9 0x59c9d1fd054d4a5ca44e9123f87f378a89fd3543cbc4144bcbd5e2747f235354394b4144eabcc7231318ea0a4c63228c8b23260d368720a634ea2b17) (br 138 (br 63 (k 4 6 0x10555c249b47450e5e4ad0d91a3ab9) (k 6 13 0x9aa2282a5f3153cadc2513129989728ea26892625c8b92f6128ea26572128ea0a89984989825e9175ca264491a6b11934c9b5c86326cd32951d5584da8c8c9a66d4cd5e9d)) (br 63 (k 5 11 0x1a31d2e49b1234650d5c93625f3153410e3ed7d4392a568ca263a48e1329) (br 148 (br 58 (k 4 7 0x119295312e50944c8c91a89) (br 53 (k 5 11 0x5c97d631f47321c1529d98abc2be32a1a634523292a1b1d424438c6378f64f98313) (k 6 10 0x4bc3b8cf6f21c91ccd5b0fb47232829725292f98925465318e8874bd5389a243b8ca5c83caa4fa50c59233311f5125710e3ca0aa28c189a1261))) (k 4 7 0x11d2e4af44c45d5e5ea3489aa45595e3ba2e9b)))))))
(br 104
(br 137
(k 6 12 0x4a48a9372bd5f1bc939495f24caf99cec53a2a998de29c8ca8d6b57d27050afa6f3b94c442755224d4e14e93a191a252a74551f1bda72f126252a326d6226e3e47da717)
(br 83
(br 133 (k 5 9 0x237191730d47c5123ead9ec9da3a8925a8ea3286c54a5) (br 136 (k 5 12 0x34d19559265bcc4a3a7634d569796e588e68ac744dacaada530910d49a5eaf10d6991aa5) (br 130 (k 5 10 0x1369321cb719d624a8d863ab691fa6cc5371612c33194c34a3a7719) (br 151 (k 5 7 0x13116f0d4dc69c7c5596f4311f53d43a594387a5b1d) (br 157 (k 4 5 0x10e9d11aa8d752d232b3b0641e971d) (k 6 11 0x1291a643d162353623ad30cd8725d274709b11d0f8e851ca5267b11943498a7e83cae8e2334799a2a2328794883acea1a571d43519b5aac2a4b19891f1ec4ad0e399224dcc45f4563ab7))))))
(br 131 (k 6 12 0x126578892bc4aae5571d4948ea6287a5b654455b23a2871d5c8e28c91d6995e88c5486a2e88ccc28e4669a2f1f) (br 143 (br 91 (k 4 8 0x43972b142c7f24c25487499465f162859269b) (k 6 14 0x8c91aa1a16548fe588a61dd1735a8c970359c48957a4c28e2e3da1649a6c2bd9b3da369589791a2e8591742cee3f91620aaf2c47749840973171ed36d3)) (br 149 (k 6 16 0x34d192a50e21cde2b92eab2bc8b28c25e5e91a0c4197c2e48b2bd3ba3acf0b2dc94a824563a4a51d9d96e2de169b) (br 155 (k 5 7 0x1464da0b291562bd6e4dc54459a6253312dd1741536b1) (k 6 12 0x45425cd39d97284c94a2a0b491268b96f312170d097cc62a4993a45d25998ab28e6f24cb74da16275474550b8689726d158cd0c454a3a0ab142d374f)))))))
(br 92 (br 137 (k 6 13 0x2631507b476324d95e25ca76989631ca4af95f3309b949624e929a98af9298ca2c9b9d9299aa7c1164b95e4fd455f4d4e229d1f69cbc26ca51d6528f8d34256317) (br 131 (k 6 16 0x26cd328c156dc93ecad1d3b98ace08e4daad3ba1ac49d0a9cc43f963675598329e764fc5459e3a96a4aad91b1464a9255899aab8ac5d33020d4669a6e2f1f1092856234e3f23) (br 143 (k 6 8 0x53e829cc2d29143a0c746693f28f318ea6a3356752e2e52c26e7ecd8587745c6996f4b1175196e69b364719) (br 140 (br 83 (k 6 10 0x42d3b0f62f8a18a93b44a62cd0f64ba2a98cd44ad4f50c4b96ea143616a3141596ce95a1c44aa2a096f435299892f1d) (k 6 10 0x1314ed4b9b844a8ca0b36862265729253471369ba56438cd4ae471513e5b84aa5c5b8ef3f4568626e9e2af5959d472dc5bb36570b)) (k 6 11 0x1414b5332962563699a5b394ac2acb72be5ba7d362dcee958b8d6617292562632b226532f2564a6822572998c7523))))) (k 6 14 0x2ac232ab99cec0be4dcc54f4253b558464f73b27e6ea98cd5dd6353e1b4714658b3ec8c544648cde42c53b33556a9cc49ca570da38952262b1d1271f)))))))
(br 130
(br 88
(br 110
(br 136 (k 4 7 0xa4af2cd2933b4e41e68ea4a669ccc513) (br 96 (k 4 8 0x13715255a6f315844cd44892268da6f39) (k 6 12 0x9ba47796256927aa915aba8bcb3469b44bd3c85993655afca6b12cd344bd54cc447d234759a4557e294af47d4328b3115691cdda34919a2c31d47d314dda25ed0445d23475155f97b39)))
(br 137
(br 89 (k 5 9 0x4dc7725c1823bcbece4ed352f4c19b8a5539ec4e97a6092e2454e47a4c5694e6997a9e9829f) (br 79 (k 0 0 0x0) (br 86 (k 3 5 0x45c29d268bafcd3) (br 83 (k 4 7 0x1168d91a9334c9b0a92349b49a5ed1) (k 6 13 0x22c21d168dcbc9b13b438ee4ba4c49953445364593a9b82f51331446c3170d65797e55d6757d261acd32fd1b9785aca5a8a6288d158b5bd534de2ed1046a4c9b5f8af6697aa1)))))
(br 156 (k 0 0 0x0) (br 104 (br 155 (k 5 8 0x5dc730ad84d8caf3349b109164795b8ab45cb74d8cd9495331) (br 158 (k 5 6 0x4254523a84ca484a9f1b2c2426a64788f2cca755a5331) (br 152 (k 6 10 0x12a53a9226cbfa99cc4451284aa6811368f17e5989a2b54d4751153aac33479bc8afb4d84194ab5395a36a925263b29) (k 5 9 0x9646ce6439494dd14af25e91a174f2a254a922953f2ce531d25e27f1d574ad6165309)))) (k 5 13 0x45c16f4539922a790e8e95e8b5ed5b0b0a6f314262e5ba6c849831b)))))
(br 91
(br 134
(br 96 (k 5 12 0x264792a54e4a536b9a3e2a5295fc7453accaf13d4bc1cca4a9122b35397f31) (k 6 13 0x4a59aa926257ab488afc5f88ec64792a54e12f1ed4e4dcc4af0b3538ff1d94853aff1d8f853a871d11d53a87592be16d10aca46cd2bc4fca553c75a2889669914a8595ea1))
(br 104 (br 143 (k 6 11 0x26429c7f8e95e5247f56e625fca784ca429d4d3d916194b329e964d8ea3fd14538ff370b324c9b84897d159b1b) (br 155 (k 4 7 0x1310cd2b663094bc66a125947b4ec9b4be62a7) (br 133 (k 2 3 0x94a9d5b) (br 138 (k 5 9 0x9b2bd0916129485304ad9488ca12a717c9b14eb32fd5731) (br 148 (k 6 11 0x2bd1d0b38ea9c15a97a9d7f526ce0e64da9c53dfd49a18adadcc42cf315388ca9d7f1c686ad9d456e627f) (k 5 12 0x26e3254afc29e335b5547f52453d0c50d4e4dd1c2cd561569f8af1943d2d4bd4eb0cf51b)))))) (k 5 8 0x46c9b284c109d29d524da224cd2947d152558221c8d26d4319)))
(br 94
(br 110 (k 6 15 0xa72ad6114e55abd1308997a2e9189118479204892862a2371f48d264654e23ccb4bc46e7a9fc7d2385c2445613390ab549433112224ca757a26c103f94f094d62a99a628ca2711) (br 95 (k 5 10 0x2530911529d3d44e3284a84948a39994ea9226cb2464c4a948e1248d4232d2346e331f) (k 6 12 0x14e4b926c134c2b541204a148d31849821610d49950a222255242ca760b348f92385a2a53c26320812865f09305114655f45e26cb)))
(br 79
(k 6 14 0x374a904654e448a74ee16dd6095e30566ab22219a57a1315274a728f0b45e323061a3054acb0cb2b5564249959b4cb5)
(br 76
(br 85 (k 6 13 0x53a9e9b4dcaf18252b2cb32b4b534c4ea2a10b24d8257c65ba0696e943194a55acd182578cd51453c7448d1766b2cb32be3219a52a9c7f2266ed115e5a85393acb2b59a23aa7225830d) (k 4 8 0xd344c42d5ed1444a90a7689a6b32d4c1))
(br 73
(br 85 (br 134 (k 5 10 0x4d8a53354e56b04d32bc50da269ad46094e4bacc2b90ebf) (k 6 9 0x830c12d632a711766d0c4d8fe15c8748c48c8930667178cafc5facc4ed311374323234b3582578a73356659c8745c8ca22a7911b392f53ccd7edd)) (k 6 10 0xb51a286acc68ab45994657a22dd0b52a4af689bad32624ed1b4349b6891b4352250a22bf0d11e54e46d1f4357ec1))
(br 85 (br 134 (k 6 10 0x26ebf2ccad26ec134c252a514b1d688ad4659a508cd1362063b1960a9c2ccdd334d3549429d2520dd2954e65c7453b35830b) (br 110 (k 6 11 0x408fa3ab4468a84c1109489021222b59a8ec653960942a722a9c95288a3260a24489a6549429d119658a38d33d48d3b335830b) (br 101 (k 5 10 0x11d4dc3fc5451c8763d774da9c4392e5388a93aaf1315098254b351da394726d099ba2f19) (k 6 12 0x2a4ad1832918284942a74542f23ca931d0c18e99a56ca50944453ed64084890250b068e56a2319538b313726d664457e7f34c5692b198a85aa9e16d1)))) (br 96 (k 2 2 0x216a7) (br 104 (k 6 13 0x21a31cbc8748c1dc6322ca31fc8797a4617e5aa262f1f11748d7e569671504dced0ea719a569bb0b) (k 6 16 0x2bcd3334b30519c46142d964094e56a625489e9ba4092f98a257e0f7133756648c24a114e94a2b11))))))))))
(br 133
(br 94
(br 110 (br 136 (k 4 7 0x12b0ab29e573b297192951b) (br 140 (k 6 11 0x52cab4f49e847a565725c8729d46b90a334ca7b391fa5a7b4512534ecea59514967b091413054f3b) (k 6 12 0x8ea5e8b996ad93f28aa6aa2b79732f142a0aa33d8f88fa2a8ba373d4bd3ba188124d239284b8beb0a8e43a8cc5881b0a9cb0adecb0fa5090e51aae5709))) (br 98 (k 5 8 0x47c4ae4709091c24af92c4453a768ea2250c57a9d1fa58b9426ce5153b1968fa467b19) (k 6 12 0x12e5bc7d2b1152254e2263ecd24a8ea7234c69c7d2519a97a5723849822132555622054a869755c87a7cf49ec2448d359ec74a3a2e21d174f9464a4ab53b3632cb)))
(br 88
(br 110 (k 6 13 0x95a3f1d454cd2b250e766689ed3d490ce5194ea4d0c5ccad1f8e91d9691d4ae2ad114166a3e5291f0119a52a3a47859d366999a50aac9d3165711) (br 128 (k 6 9 0x2e509089508a71eca5878539ec9b55b3412eaf2e4cd96a1ec504daad9ac112e44853d729714cb78f93f25d4ed3) (k 6 16 0x2bccd4e50914eada2a3d91e91859ca143a1266aac8494a8f08f5868e4dabc23d565799c87a9c94ade56d119a849a2ad0d368ae41a71d9485057352d6a69a1e91c754f68868972d3506131f)))
(br 91
(br 98 (br 145 (k 3 4 0x21f8b2bc66a131f) (k 6 15 0xaf4742da3ea58de4989155d061075b5cd2b47cf6444da2522048d86c75592bc3cae495a973b609298ac641464ad0e324263e466569717284a8412ea5a6e76304978ead49da8a5c8c14563b0f)) (br 104 (br 143 (k 4 6 0x123594a51a68ca1e91c7414d4a91a3309) (br 149 (k 6 10 0xaba7a47509b3a5e879d47f099465294359a2b30d5c94d68d614563a84a9c21b194b4b543d4e284b543cea9b) (k 6 11 0x13b109496ce13b9fca51b4555b8c9425648cc761aa711d8caaa96a9a4362a1ccaf2e53b12653a6d824354b43))) (k 6 11 0x2572910691a651d8ca3e465734ad2519a84c7da6b904894aa71ecb966c0420499b3883a1a5650a3e4d853b3453cee020ab8eae61ac1)))
(br 101
(br 132 (k 6 10 0x4950130e4f67e97a5c43ddc9fb4ebb92534e5ea70aa942a7c8c8eaaadd9591d4d6324752992d5c6ea3317) (br 142 (br 140 (k 6 11 0x62d0d5e448d726e93a5492368a5435a1b8310e8ba8c9fa1aa1941a394737a6a91cf49aa22a388d214992a5ba27ad12e4dab48f64358243646cd) (k 5 10 0x345294e5110b94a4c1a0929445a70d0691239ea1a992254968952132a4c348949622dd)) (br 92 (k 5 8 0x12345c971012b92e4b5158ba648ca4a80cd459c9719a3ea5b17ac93548e8b2920244a1aa5) (k 6 11 0x2e94643c051114fa3b0e2552e8babc15b415b4c186a4a94941152a54a6022ae2b9598b8de51d7791a643acd44d50f53a2f298c860a470d37467cb0d1ca7acac72b2474f12953c94a3c6622cd))))
(br 105 (k 6 13 0x4c94a0e6c581e9da9c4fd4e11b5eb3a1c4bace5f9588ea6a52a9e9eb92bc2954eb523a29d472e6872554b5c8b9b395e8f) (br 102 (br 83 (k 6 9 0x12913268943194948e94a94c345094b0110952a6aad0ba141489746ea163a4248ca525d4c813c83a1aab194966ab9) (k 6 12 0xad2e501086d1d36508585a34726d5e569721acad2e467b38ad26ab915eaf2b0dd2e50912a5cb4501a3aeeab9254662f430ad2e656b992b2e6cebb8ada18b9ab8ae83)) (br 92 (br 110 (k 5 11 0x1ad2f23a47a6a875244f4ba4394634a4610e97a9d024f52f28d3252b4509) (k 6 12 0x4cd9c8f2854e285361333da1c648ccac12943a863ca06332509597481295238ec348e932528ae474992954e0a79fd645751ca5a19472528e94a871328ea9e56d1)) (br 87 (k 2 2 0x256d1) (k 6 14 0x1114a44aca743a969eb04a1c0429d6a6ea9448d1ea3a861bb6751e5624a6ea3c6ea4a9b27b0d0185416ed9c7543a7a86cad82256874f4959ba399224352b1cc48cf48ca1a95a1d8252b454f1d51509)))))))))
(br 136
(br 91
(br 128
(br 87 (k 3 3 0x2845199a9b) (br 102 (br 140 (k 4 8 0x304505774895260e9c60e44609529f) (br 105 (k 4 9 0x13b3b8a651e5622d4754acc832fcd1) (k 6 14 0x68acc9b29c4d92946cb44c6a697a8abba762bb691944bd1b59a34432044ed6651276a5456be102689e4692a6824a65abf262688fa257294dc54a74ab599295258b0f))) (k 6 9 0x162c53044ba9ab6aba4ea5abf17e2747d4b58a69cc496a1a5356d2742d5339dcb50d5f8354352d98982a5)))
(br 134 (k 6 10 0x136bf28a8ea5e344cda3aa2a712b5f93269a74a68bf8e92f578751c4813449966b142478b98931cf8bfbb90e1a3314d834e62a75295f29) (br 140 (k 6 15 0x9d4a4a71660e6cd538fe29e3a57b442fd5952cb54e51a3d88d1ec824fa624a89d8e95e235252551d0f69193e92a3a9124a8da3ac12659ac5) (br 146 (k 5 9 0x9b2bd2924c57d6c9699b151372a22bd14d24ea924c4af21e5fb36520b1a8cdd451632927612c5) (k 6 9 0x43cb546d2925a8499a8ea9c94acc589098aa52bf0b2b354d94a360b5a3a5299a9d572b25a3e9634ed9a57a122958d424af16262b348a98b2d1f66337)))))
(br 134
(k 0 0 0x0)
(br 85
(br 88
(br 128 (br 102 (k 6 12 0x68d2517136318fea0a5b6d1175b536791a52916616679525294d8c75f12b4c69226cd124ab33c8d134a52d3166a9) (k 5 13 0x22ebf9891e5085fced669b5148704eaa4dd26c8d5f942af2d44c56657b4c34d5ed1)) (br 110 (k 6 12 0x26ca10b32853625a9ba8a673b20e92aca999791946b344b323cb21aca123d3234cd2cd28e0d24cace569995192c748ba665f860d1e929c8a72cda62fe6b31) (br 95 (k 4 5 0x4c4b3454afa6a286a24c66707) (br 96 (k 0 0 0x0) (br 94 (k 0 0 0x0) (br 102 (k 5 13 0x14ea108759e9292820536519173113499a846515246a3e6e5951583892a0eb2a52d326d4ed1) (k 6 14 0x5392b4dc285694b68e9d9338ba2a94cc53624715595298489b89795a6c4d9ad0734d5ed113114f1d2bda2b5)))))))
(k 6 13 0xbf2cd07112598cd50a7409d50a765fc659a52a12a705fc6525999bb511ba050cae129d95edd55457c96a23766a375a71510992a3329))
(br 82
(k 6 11 0x11341cdd2021a5ba16653a345196650a6c46aa5a25a831c5c83a6293246b35f93741d1326ea9a36dd69982b1)
(br 79
(br 94 (k 6 11 0x464998a9244af1cd8a5094f1319a8ea32314a74ce26cb0cd42513539622c5134ccaf62a2b070b14cc73454a79b899c4d1edd) (br 105 (k 5 9 0x4c515226029b29c53c4c26e6e8994ea993add0a3a6e02275bab3) (k 6 14 0x11e9b98b74b32a42d50f102479494e662dd4da3a29244932dd1b522136a13755e84b1410e34c04995098a9181cd5310e25a3d36499662ccfe4e8c6791a44ea65bacd)))
(br 88
(br 89 (k 6 9 0x1ecbf425470e6216f6374a197b346991a6ea44314dd66923230c52f4c14892366a4c4dc671dd0724e769b) (br 95 (br 77 (k 6 11 0x10728a8da0e37ced2957c275454a51b9d93bafa1c4ee66178d644d0943d2610f99aae49cc53b44d093190943d0f17) (k 6 11 0x48d171132be02a8a528721247509839a26e84b6528db14a123e2623c87244af80884b1662930dd41c898097a9493b4ad5e84a3a45e26d3)) (br 83 (k 6 11 0x2d4af42460a1e9b3344cd0f9294f68a0226c8f83a26931828e8e68499a41d274719a49cbc6688f83a2625ea9b4c9b2a5a25e98287) (br 105 (br 73 (k 3 4 0x375251ba5093707) (k 6 15 0x45e2644d2b57b141ac5ae2f074ad5ed108bc1d134ad5ea12266e8ee1de0e8710e8b14d54e6257ab2a5a8a848c53760e2967b66e261ba8095b899ee7620f171f89612b4068e8bb450e9b)) (br 77 (k 6 12 0x9b8a12d43f8b851d2f172d4c687b148bb74234971be2ec108e3b8a34950144c638bb4468a0e6ea1c93) (k 6 13 0x49284dd23c68d149108f265ba21250a347123c6b1dca96883bcdc4de46a9c1d132271722e8f62889a0e47b14a13357aa30c5424bd3060e33447abe2693))))))
(br 98 (k 6 12 0x8b9261a644997174bc8ba0e44a4d231325e89c74538c254847c950744cdd48c2434c9348cbf84893899cc15c46a748f488e2409234bc5d2fd52af) (k 6 11 0x11257afcb3089284a944d2b5f83fa1d969d066b2c93a3a5ea7084a9f376eaaa212dd92a6283c5453898967135f82352291afe3329))))))))
(br 94
(br 145
(br 142 (br 96 (k 2 3 0xdd464cb) (k 6 16 0x10e5fb165bc7d071ba628d32a44d57e6996e3dc7d254cc21e3e99b2c99b745bb15728dcc42dcc58fa0e41dba1971f3164b0917e6753962c4eb3a4cdbca8d163e9992631e5fa44814c58b19)) (k 6 13 0x32d3a16eb92bccd8f89896eb92bd8b192c4c14b48c95a6291947cc565ca4628bf2e4c58f99659498b16326ec2515))
(br 148
(br 142 (br 96 (k 3 5 0x156898ca2acb) (k 6 16 0x2fd0f25a87a56116b91ad2b5fc7c988b992a12cb0b14c57e69a1e4c9725e56196c4c4b98a538816589116957522a8882a08c540d85b167448a8240e24712b3255c8cb2cd3319)) (k 6 14 0xbf1120bf5593e8912e9d5c933192b412240c652d43cd35c8912253f4c962c53044491a262acae4cd44e322a4cd6098acb27a98a266593162c2515))
(br 151
(br 96 (k 2 2 0x2631d) (k 6 16 0x3514e851c4a55ca72dd2d54b43c6e9965aaa6631d495410cb5ae3e3762632d5f2ac5467a40a4a8fb763b09))
(br 142
(br 96 (k 5 9 0x29cab9ca36dd0ab27ca76ed0441d4e8fc64b322acb) (br 140 (k 6 10 0x1322dd7265a8e9d1969d93e4995617eb92656ea715227522b8ac245d725b8bf4085b93eb90d53998b142fc1ed3a62b2e2e51d262fd6f1f) (br 132 (k 5 10 0x23ed34ad2557cab08d4889f45d8a498c2539028fb748f93d4e52b47dbb41) (br 160 (k 4 9 0x11724b3534ca94e5ba4e49f83996b9) (br 152 (k 6 12 0x156bf41ca72ccc51969d84eb4cdd43e2e3750f4f8dd4950724b3534d565bae45f99662a245c8b93c862a3e58ae4696e96a910b96e95669a1e272b99696aa9) (k 5 13 0x16957cab1624ece2a8859d630729cb350d1f5468e2c6b252b748fad32d))))))
(br 140 (br 98 (k 6 9 0x57a3cb924b812ee27d77acacb511463c97f611135c9525845d626b33116e5797e8113a23d2225cd30729f2dd72a1) (k 5 9 0x374a1334bf1314cd47659a63133d508b92caa8a833d5fa74225724f565848bf2833d9899b1f)) (k 6 13 0x6999ab9262dd314cb2631f09d47d722829bc1e6217f1f568becdd1f4c58a2249d3159618a58a3f3757c62a3ed389865c7c8fa62c56ec2498a7666cb4c12a25ba6a8f85bc5662a098325))))))
(br 143 (br 104 (k 4 10 0x1ec23abf4b519285022c493399729b0f6d3) (k 6 16 0x4663a84b1480b34d30963990e14b01314c1109a0a6eb124d3612c8726e9be588e9294dd62e5a6cb62525c9269bdd88eaa669e2f5651509bd923b584dcc54558eb624709494c146696bf)) (br 95 (k 6 12 0x94ab6849153164a9bb44107314555645a763369da6c4d8fe7320ca3ad862a6c631ccd328f064c4cd42526163315145b5ac564934dd6d3b99c0462931564cd236520b5336524ea4c7f3163b19) (k 6 11 0x8cb4c3fa32609262673756d8a832724551d15b50cb958c94c5286936884ca3ac5276322c4930b59babe8ca1ec526258b042961e8cb36029b)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, true), (106, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, false), (103, false), (107, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
