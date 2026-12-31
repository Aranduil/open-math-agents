import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1` into 4 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 4 for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 1), (108, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 1), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 1), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 1), (108, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 1), (108, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 1), (108, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x80000042000000000000000000000000000, 0x26fffb0000000000000000000000000000) := by
  exact (br 110
(br 88
(br 76
(k 7 11 0xa1a4626d825b9a64ec915eabc9d09b1dc5b47d6e05a0c9228f579434dc8f4b87f46c9711e9153b0c2a4c18d90d5151b3fa1e508a2922c133ca2add5e4eb5c698d3a2aae244ab4dd57275459f8b69a648abcc33166713)
(br 131
(k 6 11 0x14528b3d50a768fa22cd24c24cbfa291f66a949f8ce3997e458a55d9456999f13156b7ac691a9637a36d7)
(br 91
(k 7 15 0x26690cdd8b5150d0c198a7a90a8a55e8246d37556222b511306b2c4af269276268d2454cd8f94223f31456ca9a89b35d0f4fd155553588911cc89ba1ab09833b1a44dd6199a2b11286b279256a18d75153a4788fa23334866e2629da2333868d72bec229d11286373909ca66acb0ca694ec6aca86b34d78888f4acd70ea4aa6d5e4c63f2919a1fc8b23d5ea9)
(br 86
(k 6 9 0xbd4d92252a5c4894a256972ac8f668972447343d36cf044b4c9b669865ea9c27586235222454abf)
(br 96
(k 7 13 0x113619764ed0f4da5c47d0d44889388891c44c4e3351128d29e44ac2a9478712548d3b89c8d33111a66a1e45a3d0d4dabc578e24682a8d2af5498a4ed361e46962446da48948afc2a48330c9326c9594ac25951f4ee8a1529aa86af30d0f2ee6e4a4c586a36d7)
(br 136
(br 56
(k 5 10 0xbd262af4ec5f91e57a9699a1ec3129435379ca67131763cb5c9b9579c850e73372049db48d2cd)
(br 51 (k 3 4 0xd744c4496dc2ac28f) (br 46 (k 4 6 0xcd35d13186899ae1a479669228f) (br 41 (k 4 7 0xc33351335c9c8732ee7ea593199a368f) (br 36 (k 5 11 0xa7334d744c899130af6697b3330d3646961a1a6a2458a8f) (br 31 (k 4 5 0xd744c9d28655ca14d98a8f) (br 26 (k 3 7 0x53d1f4315535314d3) (br 21 (k 5 9 0x4a56f5851b27450cc54d4d22fcf250cb2449768f) (k 6 15 0x30ca72bc53b3487b5c4de731327426d35314d21ae67986b6a6d434d48d3c88d4d5432c8551a49144a3c9ca52448345f9ae5385f9a4a78ee5f9645da251e1709b4d4d33c8321e4521c91221)))))))))
(k 5 11 0x152a18ee4994262e3cada9687d9489d5ca1a9699c7c2fca7619ae334a5508a735c915ea771b)))))))
(br 97
(br 96 (k 6 12 0x8630a644d05f1c49589846cd5294451e2648d1d4ee2244d15c7565abc1fd1e3baf41128f24c95579066baec9b08d57a3626d8ead) (br 72 (k 5 10 0x8f14e6391e8da949b2fcbd22265abc899198face8d8672be86566624649b46d1ead) (br 76 (br 86 (k 5 12 0xa191e46abc578ce398f287a36698724eadc8d94aa717a579454cd134563ec7) (k 7 15 0xaf06b1fd5e8f9268f08f5b89723d1a6e66acb08f21d968fb5c8323e8889c9fcd34455e65a9cc091b23eb7af8b7bd831d6f395c57956541b682d90691a6f3925d4ba18670e79f4de6a18f398c936a512e3f847e668b19c7f22a3fc3c975bb1413638ce51b6392e2667f539a64a47331c7d0e28f43d5ebd)) (br 60 (k 5 11 0x9b5b94f114ea044e9132908aa33114088ca9a8194ab53515a658ad40a94c5) (br 56 (k 6 15 0x234a5334bd2b54b43ed2909a44e95a4914a594641ae9d65c246692e4e8cd2f5968d89d8891f50d5a89) (k 7 13 0x2228fadcbb4e97a2dc7f0e49b5295b292231913a5b89d334bd65c245e94a4e82355ea50a5468c69d2f596274d38d846a749588852cd4bd34c0ce3b8928f50d5e8d56a2411b45622baadd3a1764eadcc72fd5a5e8ad5282a8c6ab9a646a86ad32d1b1365d08d5692a4dc451269))))))
(br 160
(br 76
(br 107 (k 6 12 0x9d57a36458a92849d29d6e23c9329d7b3308b99a7ec518b450a78d9112f48f24c9b9991133d5e7f01cc7d3f8c2a15e8a118d4e5588dade7f2454a18450a9cab6293ac7) (br 132 (k 7 15 0x5591e3999ea918d1926d5ecb11622d3a4b94e67adc5bb4c43a9a4a88cce56f25d4a4eb1c4388fb1c972156e11a43add3a0fec729c8526d42548a132d3b17c9b55b1415f234cd1e46e7e4654a2874d574a1cf652bd) (k 5 11 0x4e426d196393320d6e679a745314246cb55d43579a62bd6e5e98a4cc912f54b3b)))
(br 72 (k 6 11 0xaf50d331434b9166386957b2c54a32ad1ae9dc1c32cc5335525285498e55b5ca55e8bf35ca734c52b3cc70a5548e2cb316131b13b284d7334c534a3311) (br 84 (br 82 (k 5 11 0x266a2aaeb71335ea7649c6c0faab1ec8b26c8f24e6627e6bccc93a2b2d07) (br 94 (k 5 8 0x27e8d8fe47e66d723665a66a69373115aaf0b711f1b32ef641ccbc691b4feae2c34d4f66709) (br 148 (k 5 9 0x92cb47c8514f515659c93dc495a4250a691964d9ae5d) (k 7 15 0xd71f48715acd26c2b68a438fa2b6624e5612bcbf10e2da16125353966a348499abe9451f45797f093351a21196568cb2b51a2d19a4c4871f442c24cd468e42a8d335e8a43a623e8d32bcbf8499a1cc7d06e248fea2b5c9b33502450cb24dae3e91f24d0e669365d20e125964297d0ff1bc495a1455b8cf3946d07272cb174852b51a691076ba6335)))) (br 64 (k 7 14 0x13351453d3b4c49b21aa5516d2309a49d92966924b48c22496452933514d35913b4ad5725286d0c4ed856e1ae8513a4914c5d19c6b98e5f9c45f9eca1aae8f8d891af495274a58382dce29d334a5286b6af597091ae52a1319) (k 7 13 0xaab699a8d1454c51a592f418eb71fc9b0ff5f277434d672a52668d8276dad72953b15a52b367219b3946f125944918535bc8a5a28669ae9dce49bccd45ac9a457d6e2ae864d869adccd20e4ce76bb09b33d6eaf46847dd463acb395357b09)))))
(br 151
(br 137 (k 6 14 0xacded6929eaa98a8cb1cb498d5ed69b7b4e4093a4658e6a53bb0cfc21b6d9c98e62abf570a99cab2629323165247e6b4528aab9575798e2f48f5dc2461c56d7d730d6ab578af5ccab11d8e2b57f33) (br 153 (k 6 13 0x2bd1f13231d96579351835916e8d9836323660ddee65163e88b5d5716e4ca725498a8ccec09d5b9528cb2cc7315325354a535155e94594c245169a5554594a22cd) (br 161 (k 6 8 0x232a2a2a2bd3b47e42bb0a1b18bba2a428ab1c32d1fa2a2a84d2c32d73447162cb09b09651af3d94a8b3f) (br 177 (k 7 13 0x4ca6aa12524cabc669af111773b0ee478af31d4e838c72edae9327623ca741cd74984c4d542578cd88a762bcc54d5194988c6b93b579292de124a511668cc35e229d8bf41d264319a6b8d75e8d741d4229f65578d74dd2b41ee635e222a5199d9cc262b0a42bd534abca6122dc53afccf528c746dae83) (br 65 (k 4 8 0xbd4a54d849099d94b53d3b529af73) (br 185 (br 49 (k 3 3 0x7f47c95a3693) (k 6 15 0x2dcee2f9ae8397ecf18e5f8bc9590935e366b47c8d9fc9f89731cafa5a569da369316e315194d52623236ada9ea5a76669ae4ed5e3327695a968d8d72bd2653)) (k 4 8 0x53d1941d1f1af5b0bf2b21b3b2771b)))))))
(br 70
(br 136 (k 6 13 0x2ad1b9ca9a9aa32c49233b2724653566e6687a36d7099a2b69348f2304711e673310b729cf2348cb0d2c11c4799ca32cd2deb19a62d2ab2749acdd619f93fab94d435355de6713) (br 154 (k 7 12 0x1311222264299aac98e6444cd753d577d2265295e6b9132951f6113912596388f64793221e50b5c9b2956e98a749d996839322be8cc7d57cd9576053bdf887de469a1d63b2d14296c1a196e8790fa6a0f37) (k 7 15 0x26f394351945456856cc55546444ad2ab8feacce6caa513743434ccd44982512663c9835919aace24abab2999c82891335d32acacb39a28a2a3646c72a9624dc957c4ce559988c4a247913a44afa8da8a388f260ce64207726d423c952b741c9984d344c4acce5563293939902a689ca12abbe939b088aacb3941d4d9b9395353148636bd)))
(br 61
(br 196 (k 6 10 0x31cd3244a5a3687b5c609324893a50a62af1394c57a27495196a918a8da66530910994b34213291cd0d9c856ca64313) (br 187 (k 6 8 0x5f976a51094cd349b91b84881535599893389af42ed075290f6ba262a54598cd49ca3243d1b5a539989ae4ce2711) (br 214 (k 6 10 0x12926a94cc4cd24226b39b19a6ae8c12651199c4ca6b2ab8a530922a98a362959a46498af5715654d26529848b49a7394362765) (br 223 (k 6 12 0xd74c4568abac2af2151f6090944d968dca444d319aaf44e6626ba27111395bdae87a968d91166863ce5554f53128729848a1a94d34d529a29395162765) (k 7 13 0x1792a539113658ad1d5828dca432cc158d5e899ae58d1335d4a990909329cd359584865c265234c57cce264a662bd1634cc99a94d7a28bb58cd34ce2698cd44a539989ae13756d5f3389c444e4a1d154a21e69cc53613224d4b454555e5156f28ea2d2d0f4545bc6dae2528aa049cc459a17b3114254873395649ea734d18e62a64315968d96f29848d355c5293265d1465c262765)))))
(br 52
(br 187
(k 7 15 0xa1314c12b42668a86919ac955ca8abce50f4250d5151923359beae2a515a8115d55eca4267a8aa3214a57a77394f6aa90939306622f284cc5194872a2273d57555c493941ca1b0463a668ca2a9920f37acaf444c99ce545658a2ce582304ad28acba1945ab8d383cd44d58262943465355697e1fcc54d57711)
(br 205
(k 7 14 0x11927aaaa1b29226992baaa9134c55594af443d214e69e35ec6352c75ecb7cfcadc862698cd48a84490b099c89cc6d3798884a27394653116e56d150d5288d9569bcc50d45519515024e54544cd705295ec71247346d379caf53220f454550f55c5558ebda8b399a8abb2ca2ce4669aec114a669af1b948d73349cc4e2365)
(br 214
(k 7 14 0x913149d36a4e93952d0fbe935b7a1a8dc44a913b44e6a86a36b8a6498a7247955be93db7a36bd181335099c9313363688ca423e95ce5192473d2268acd49a94b316384ad8eb7ce54b133094fd5622666a62acce54b4550f9b9394249ca9499446368689fd0d4b4257f43d1146e5365)
(br 223
(br 178 (br 136 (k 4 6 0x1233121e8da2ad733455e7313) (k 7 15 0x9fb1d15435454dd1907f55e724de8a2b491988a2ce54343e3286a948ca8a81063957134dd3b9ca1e8d84aca52258eabce6128a8c48a7a7b7584c6c8dd5c304ad16ce66218e9bce50f8caf49caaea1a969fa1ea2a6f350a29ae992de7260996334d742489ce54b5168611e65c24cd5145eb5e3729)) (k 6 10 0x1394c5191954c6aa1d67a86ca4bea335922a86a3235d1394a645593941d8e8d91b50d3155652bd2de0a12ecad9ca23134c58e35d134c65335))
(br 178
(br 136
(k 5 9 0x1426292a408ad48cc49fa1e8da2ad727248a2acd2622667313)
(br 148 (k 6 10 0xaba26cb304669ae264c1a2a96294a9296b1a648984d0c5692b44d4535d3215669a6495334ad449833915734cb1af4c5848a52b4c19890e669af1b) (br 154 (k 5 14 0x5297e5da0e56c4e728aa1ec7272839cc31c7f9ca7eab16352d1537) (br 94 (br 140 (k 3 4 0x18eb4ce50f) (br 152 (k 5 6 0x50d372d2dcb131b0a95b8a1dd597090c12b45b39) (br 138 (k 0 0 0x0) (br 132 (k 4 9 0x2569ea84752948963aaf39) (k 5 15 0x4ad8f7d1234d95a2d2b24915ca91ccab4de269dce50f2731b))))) (k 6 13 0xab4dd0d514c10ab2de7286b15192b4acaaa1365bb1d691fc95d14a2d5e722a48f174712b4919883f8a9a2ce50f8ca1aa50719895a86a322b68a81)))))
(k 7 13 0x448bb394c5191ae84a265f4759e9316557daaa1b2910d98a728cd649eaaa8aa1a8c95d58cd744d794355594ae22ea6498a329093d57555be85f626c1cf55db7a36286d4cf5134c57955652bd21eb796f4a495ce52143e9e5cd1155ec613ad75beb22f4a94a5119896f9d9555652158d5d092da91eb7cfe2735))))))
(br 178 (br 25 (k 6 13 0x4163a1ed7253450e63ecc4559525da7e6b8faaba8b1308da657aac8ea408bf31cc52ee530913747d329aa52888eaaf0eacd0ea445024249b2bc831ccd344d7a57) (br 16 (k 6 12 0x81212988e669a26bd152a5062d654d2b5320d71f54260a64ea2e854943091f56d4c57a226a2ada991766a5144da6a5ba32c71235ba6a4e6325b2330f52a2245) (br 34 (br 136 (k 3 4 0x35caf26513) (br 64 (k 4 8 0x48e7a868ad98a32a518a4c8cd56ca515) (br 82 (k 6 15 0x28b395e49cad256a32892a455d0f5b95a43d9607da18e6b1d154f44c4dc2519638abce5195ea642329aa66c646d0fb990989e8426d351e4712251965a3656ca4164794c8994495b59) (k 6 11 0x1ae3690a3e95235d0944d8a515825655a992125d1591047d6b9395784648f5ba6447956a9286121594c8b4a9054a33394c997094fe261c4ad1b47528662bd)))) (k 6 12 0x11bc18e64ed314dd594a6866993f89af465a0e81057d150f659a1566724e60e1523fd0d6d8da94304ea1c90311)))) (k 6 10 0x177432a5191099ea72aeaaa425314e69a306b2bd0ab1ccc74dd7a41d4b352724e4d34d5123ca3311)))))))))
(br 105
(br 95
(br 137
(br 131 (k 5 10 0xb2ac5356046faba37d2ba2b549ca12bd17b572329ca12851aad9137355619fa8b11) (k 7 14 0x1394cd3f1624697b935d57f5aca2d5d612ae9da6e1ed319993726e7b9f93f69d934ed6b55e8b11112918da2e69baab3117d231f8ad14755d4d30916a13d8a12d2d3aab311b488a73230bb47e7eb9a6e15b93a3a667b298891b4ae8e69ccc6d6d52124351f615932437744886a24be4cd57007d37b9b1f33a6aaea2c7cf6624aad949baab4d565354a5119884e92a731ec9b20c5cb16b0a1e7e1fd2edf))
(br 97 (k 7 15 0x9889726caf3dc444ccf6bf92948eae4c50d8dab4204915397220ca75695ed51122244e09f0ad7b262e4a9218ad2bca22a4bebb8af46cf62233358d3b46e6223695ac4d52a52e2e62adf0fe5892a3b89d254ad29ca22f8953d9118a92eb7) (br 132 (k 7 15 0x8a49ae47321c69235292f47b1c4509b22145d5c81ee36a15eadc4f5623491b5851a9a8b946cc75ec1c4ac9dc6d629aa52df14e5b95e2bcb74a88f9374d634a6a569ca2a98a830d12a4d10a8f8dac6975622248d2457ad5) (br 87 (k 6 11 0x13148d112b42355a25dab57095a66d52b66244dac445259894ba29ec2256b4fe8ab192e95a2a2228925d3f456762226accca0cae62df) (br 92 (br 106 (k 5 8 0x17a42a6c47d62952dc4aab46c9228f8894550742a9c1fc8b26e462f50d9892309b3f9da8aa1) (br 94 (k 4 6 0x2a6368541c4893ab7122ad) (br 148 (k 3 4 0x27e8524d1f) (k 6 15 0x2b46d16e09daa87986ced0a37d072de3e18cb7509074989b3dac447ca109156a4d62511360f67724c9da15625d0ad43562691428390a3d9d4455316f96e8395b35)))) (k 6 14 0xd52569ba3e25d1562952df08d9cd8116e5093a86b7c2f636a8a42972a4d264ca125c6116262942df3f9294a8d955d2b58d33a2829ad6d51ed0727654b7d362dca72a46fa6d0f31))))))
(br 98
(br 75 (k 6 12 0x2543c8a319cdf9da6c98a3255d3b2c48d3668a90842a6e73130878d8ab839bf091024a4a9466221de761e50a29c814981fcf284ac49d20542cd146338f62c49d2a54724dbec3) (br 103 (k 6 12 0x5cd41a1a46205372ad0d9da6c4ed367d0ab408ea236791a44dce4a9588ad2aca329e52103391a47946b3466a0e17c7729e366fc244845b18c7b20e6e3fa52868a72c58e4455713) (br 111 (br 131 (k 4 7 0x4c50926eb08995c93a9b2ec93) (k 6 15 0x5890e40ae494a6a2a4bb8882865f1bc77408869b28c93588a331262b5ac65f55f4dcbb466268d9ec141408f64697d364997643cfc4263e49a2315)) (k 7 13 0xb92a43f8dea308a848ae932ecab1b25c83895acd102b9272abc4e7e06d5886d468a2a311a36ab6624c88d4d446c44570a966a268492228572b10b15ca13418385195a42ac4811729918666c462aa743c9f90720e99a78b924662132b92468a2b4992c62626612c7))))
(br 92
(br 131
(k 7 12 0x47c3a9424ca6c53e3ea329e3987f4da4c2c86a3ea6228c36a6542499b22ec8cd2d2b8fa9c1a57a9aa9a285314d49faf6822b89b2ecf614e39a84952649b14e4a956bb6aa1c1f49d5085f53d3f5e84eaf4d56c9434ae3eb709b5089b216aeb98cd4c5734ae3e2151f51956df)
(br 111
(br 138 (k 5 7 0x2bd371434cd3626e573b20c2b4aaa6e76999335a6571f) (br 159 (k 5 8 0xa1a6d3b14d50e8a98a9626e771f23e4290e2b94214d5f13) (br 152 (k 6 13 0xad11fa691fce86a535659ca4a56ac458974589a43b8a326d5e44d424cd134ae3ed526ea2a1ea0cd529) (k 6 15 0x57ac4d52ae9d89b20c8b106a303a9b42710cee1fb0cb78f88720458a255e50861b16bba271f0ef3b112af284a24eca114b4ccda84c7cbf4d2ae5366e5350951ca6d2e3e7b))))
(br 91 (k 6 12 0x50a9cb28ad4667699c7c2f8d917e561fd06284d95392b8f850a9c6a4dca747c8731256539614ae3f150359445f95a7e22a771464897e3f2313148e3e7b) (br 99 (k 6 11 0x14d48d151ec8f836ac4c353906a317a58932bfad6456c2ab84d214af364bd2669aad0a7a1a6e8fa5691c943654f1b) (br 135 (k 2 3 0x6acac9b) (br 67 (k 5 8 0x1156acad4f06d4fdab13048b64af0fa3aa85aa354811b51542932a7) (br 63 (k 6 12 0x1dc44d3c485aa4c8774845f51c7c53546455332b13f6ac4c589861128a9dcd92bca16a850b564a2849d8d88d9b43ac54892750a22442c5532a7) (br 83 (k 6 13 0x853543669e366be5095e0995055a6ad142715a92dc63e4951b18637926a312640a14bf4d2365689b285aa4c88f95eb1355133f049ab562204891bcc32adab310d526535ce95715) (k 7 13 0x6ad9d4f4dc929154c489959332ec98a7291b5eafcde86a79dc15c2f4ccee5f2662b52536a7e9892b8a824686d52b4a32f9122846f195195ccf69b2864c5152253627f454c4f61cc2e118d51ec5e355251d87b2429b8faa32f848b5499494d71f0489b4489ec9ca43234fdaa594d526d5b13)))))))))
(br 86
(br 97 (k 6 12 0x4c91298a264548924d4e4c5153bc7c2794f4f23e29cbeb7046aecee47d2b358894554e10d3dd353148e26af43c2271f4ec6724c4cabd1235451226622bc98c7e2adf) (br 102 (k 7 15 0x1dc3ca6c37ca9a096e2dcf644d1f48d3f34ca424c4e5193da829b678694a5192a55e5b94f1110a24941435252db451024eade444a15b68b696a498e6449545a682a14f114ed0d2872a516cb590f64293a5d9165b94e4bce4f211183a5689a5c932dcd21133bd5c6924c3c8d31128b1f9482b92634a8a3990369644a144ac4162a14ed2e5b8894654e1a5194a55ed5) (br 137 (k 7 13 0x204993124c9a486a3434aee595774088f94f655dd322adaac711f434a14d94e1cd8eb11024c8a7469aa44535354fa2086f47ccf37c9643529354aa5883b92eaf349071ecdf0d537ca63babce6bb27a98a329081ad324292e4d91a8fa62af9ca66bd) (br 87 (k 7 15 0x5153721f4f0a28e76b6789a31a521b47b224974ed765e8449bd350df4398887cad43a79dc31c95b3d3fa292b48e6218d3f2ee761f5952458b5b5454c47b298a1a67452474f35c7c988b5a04734a50d678a29ec9963a6c409264c91a6a98ea7) (k 5 11 0x1452851f434bd11f29d6e25c73638ab5e94526e91ce529156c72a494952bd4d8913e97731)))))
(br 77
(br 80 (k 7 15 0x578ee1ec894252e25c8a4e489424aeb109d1ae7244a0e3ba128d24c132650923d8e28143562cf04695edf2159aab03893b1121502928d2a921c132cf9b92e6a956bd1316a89ca226aaf53242946a29418495ec7) (k 5 12 0x57a223ba0e4cac4ab046abd1141d62549564990acd22249b0cc7))
(br 74 (k 6 12 0x2641ac7725d5e5bb54214d52655eb10bb0be448af4bb0cb76a830d1257b55411e4a11125b8f28d6695230d62a7) (br 68 (k 7 13 0x354994248991a6a8f6bd334a309366ac4a92ec0f655ac5116f90a4c946af0bb6a81ea1a46abd62077578fea326491274d52a58608fca50d518e22163647ca16a88547e0eb108d8fa525090abb16246abd9aa7) (br 65 (k 5 9 0x2a4a70b72ecb12a48daf5430918e679765494e6fc4cc3) (br 62 (k 5 9 0x2bccf2dcc327457aa4cd16e354a95797a12363b54df8991b28cdf26471216122f59aa1) (br 59 (k 6 14 0x30cb7244873649d2ec22c93245623c8713551a4eb3437d5e0f69721c8b0f643a8c9329cab6682160e3d94ecd1cc88abcdf5d92233d7a0f643662af2f45ec256ea1) (br 83 (k 6 11 0x13ac72dc8a888ac4992a59e22a99284a95dabc871aa1171111b1f212948f2851aaa124d622c48d274a957976cd0cd368b12a4be1fd2e1b27f5c62ac3) (k 7 15 0x266af1becd0bd67ad298a470900a65f6a90a4c9fca31ed19578bd848af33c8b24ca92f4bb66c7c959323347f2a48722cbb6f8af2f48b2adab13058952738492243851ac42147b4256251952972ed9b07))))))))))))
(br 135
(br 155
(br 153 (k 5 9 0x88b5c5e94d579b262a22a8cc4a0aa28cd64464c55462345) (br 97 (k 4 8 0x5bc431ac218d65b51ccbadea3af4d917eaf) (br 81 (k 6 12 0x13b10662952224c5a8a335b2329a8af37f2e5713b2bccd4c5366bb3c4ed3647d1c5bd3bb1b7ed595131519ad89b35d9e8decc6290651d1e46daf8315e6b898a6c6296257b5d9e4ee8f73) (k 7 14 0x294a5a36d70b15b98eb916e639ae53d7b52ca8a3273ad92b6ad1b3584d95e669ae736788caf75b1adab0e6cf1993b52e8e15e8d66c7b4bc5f9ae67a0ca635c679ae8331dcc28702b99b2978c733cd78893b445be8d8a2a775b172a2a779760cd707356cdf5f92e4d95cc1ade6b14a6bb3d0626cd733c5799a5c9ae73198b92766ca2283219454ec4bc879d9b24bd5ebf262c52b68db5cc763))))
(br 107
(br 157 (br 140 (k 3 3 0x4bd112fb61) (br 154 (k 4 6 0x53561304a6ac2d544545) (br 98 (k 4 6 0xb124660a6589182a917ab9) (k 7 15 0x2247926460860d65115ad793492345450a94c15c8cbb165fd557353d5b5856d3c84ce7a88a42851855d4cadc6a97a6094d5852f5cd44529625e8ca5085fa9ea548ccfa093da294d516224f62a0de58c6c9d2e662a90ab43545a6ac260961516229b)))) (br 141 (k 6 12 0xbf30c6192f65b7eb7a663599ea91864bd3f2e74f54dec29499aa57e519867f2c64fe462f5116ad73252a0dbc6ba789f94a60dce66b714123596508cf5ea22c5) (br 153 (k 7 15 0xb7c4b3e61cbca694597986455194353d2329edfcbdafe9ff1c9faf6b5eec466daacaee98ebda311b5b22a9ed9f3acb182234c365886a534d212bbd2c84aef3d4fe5e11a5fabcbd232a16adcc9fa8a4fd5153529516b6546dab9aceb0a3311) (br 145 (k 6 9 0x57b567f15c6b56c32caf94941bea1b4d08d18ea1c090a3567f56ccf5e9674c55f4fcd5d3d97250d5a098ea6a524a67f11) (k 7 15 0xa2a1b315053f4f52108328d6e62973afca4c98a8afd85586c618eb7d345bcf6e72f2b6a79414f5214bf262f56505741b16d5ab6d516dadcbec60c16599e57ac651c95755af0615290a332f4a53d25f3525e2f60cd55bccfb9846b2d7325e6ab5646886bd60c46dbd874b)))))
(br 101
(br 97 (k 7 13 0x15e9695a0c549468d182224815193228c993c8ca236a52e5068f2324d86b26635a2c9b54afc8a92b3d91e4d906b72324cd1aaf0d95296e5555223535464c52dc5bdbc8da47ab218a8af6a927695a473527695a6cc5465d327691a37bf2b94b4d4b9b16abceca7c6e8e252a9304bd1524698a3ea74bf17e8ca952697) (br 153 (k 7 12 0x4bd4159c23536cd13d66ddc88951316ee5351b36511a091a15eb7545ab3108f31cbfbb911399514d5192dd5e5dc4c69abaa22b0d05374503898a8fbb8ee2a45f5fb3e5b8b0aa4b75787b2c3414dc243b9265fd3626d1621aa54fd312b68dc8d735b9465dd6f0f2aa94b7f68d736f8d9a349b2c2a9464b725e65cb76adcd5f3b) (br 145 (k 7 13 0x2826a86b56d4757d3c545352969ec58a331cbfbb85ba5d5d2a55e15ea95c95733ca091a8b19ea3a8d373129ead89733ede2df5b4aeae2acb926ca3bf89b2bcd5888a5314b98dcec2db4b28d36252afabd5211f4f4ec9b5b834ca48d62b3460d6f56ccfab8a8d04574d4d51ee9a3155f2de3709) (br 185 (k 7 15 0x4ecbba775b1accf09b236b64c54f2c33b52e8e09e3292eb72df1b3590d2131b679cc2fcb7ad8d66795b1ad4733ce63315e378ee6f97e4dade5b8af46cd66785f8bccf4194cadade5b99e4ed0663136a7a124359a6397293034a5d26b798e5799ea389d469aaa3) (br 81 (k 6 12 0x5bccf24d4729e53e9783256a7dac4ad2fbb95e23c5f1dc972be9f5b086e8d9e3b93a579be65f873b18a54c6c2beb6bfa9e55d7f59f06b5a768decca796f24ccf95ad618f4f2beb637ccf2be7793) (k 7 15 0x67ca5ad6afa7eabddc335092952e4798f4f12e5f9bf3b2762de12314b75c97714a5c91e63ad695d3c5cced262944eafcb929eb721849afcc733cb72994f4ed09334c6237314ec5bc245bae4cd3995f83))))))
(br 95
(br 97 (k 6 13 0x14b4cc2de6697aae55e464ce977362c16f339da4a978df496c6b3aae55e468ddfc6ad9751e46b1a36a5d3c57a763591b37cfe2b51b498d92be672b) (br 132 (k 6 13 0x297634cc48d63a6aeab5ac2958a999a5eb70833d92332e41dcd334ad6e2a4b92f6da2f58b1b1333f8aa574e22bd1a2bcab2e6da29abaaaf231574ee477f4ad335ba32d50a3b073b398a641926df) (br 92 (br 73 (k 3 5 0x2332521ac12b51b) (k 7 15 0xb9d6d2b16f3b37d1b0df3f85e2becda307b5ba326fe4c6fa37830bd2bcd93988d96e4d9cd5b9da8b331b257aae430d599a968d97f5ce76a2a9e5313123eb6359733648fcbb068307b2de4aa695a6089daae98a4ab76aa3723)) (k 7 15 0xb73050d16ea88a6ab351314a9bb8c52a5624ed239a98e4448896ebd4d951153774d4c726d0f310a6a366f95a60ceeb22dc9b54535349124c55294a322848ca4d33a2a94b9893a595b1cd5952ec63051135646998ab232d5436764bcd530460a4c88a7695cce8aaf))))
(br 77
(br 167 (k 6 12 0x5cd572953b25c2c6619268f2beaec15ad612aed9a4661ae7250399273148cc34798e2f55f1105ea38d624aabc8c86618c3528b130d82b7) (br 185 (k 5 8 0x98d342869b3355d3d2134b4ec988c741909629725091b5b) (br 191 (k 6 14 0x304c537c431cc678aea311e63a4cc3276b7aaf234ccab88645a766393b39898b16bbab3412e53d4253b9194510c7331cdf4ed26314b928523519452f5094ee675b) (br 197 (k 4 6 0x4ad4b1be7330d3b2b723) (br 203 (k 5 12 0xb297a8892b2191156cc7630a12f52544656a5a0cb59be934ec5156188a773327688aea92c8cc3) (br 209 (k 6 12 0xae919269998684ebc5bad6398575192699a467721258d4731af6a5879298e64a52b52d266185be62e1aef5b52d0991a668f) (k 7 15 0x7371c6298e39a3c5f19e276848f67724a88a3c5fadc8c5b9bee38be832aeb59be930c3d8eb60f24bd6ceed995b1fd474795be3a8c4c6229dcccc3126479574ed119187999eec4eeb62775b5b93b60a22444df99987af)))))))
(br 65 (k 7 12 0x61926abc6c5eb8eabc8d110c70becf988cf9da12618a919e91c24871be8db0d8a0c33fb0635adcdf31d732b2de3f92667dcc848fe6f8c537d864992e5599f671635dc63d3c8798a762a58a06728d6e6f98f2b5ca135b) (br 71 (br 173 (k 5 9 0xc12f4c714246a9463d145591931d42cd4242a51966a12c5181a7b3aab8f2b9) (br 179 (k 4 6 0x56b34bd156b912ec5172c3) (br 191 (k 5 8 0xb731c5ca367312b55a4c60d6f1fe56a312e5cb0c62a125c94661c8c88a8b33) (k 7 15 0x91dbd7724673062d955791e4ca324c62973835ec358619ae46d1d8d6b346b7d2c31e621433152a8a4659a84986334c34258a2aea11bcab5ccacc1986b19654464648d6bdd857cc4a5514cd424c3186c512fc0b56b995e5c95a961998a5c91b2626395f11919878b)))) (k 6 12 0x2c423926c7334c31b25897a8499a24d9e7719e3598e61a248c8d6951196692384986c5232548c31823d9dd6e6f98eb90c12c4bd33cee4a9725f))))))))
(br 140
(br 153
(br 145 (k 4 7 0xb6b5c9c9b3632725ec242feaab7ced5925311) (br 96 (k 6 11 0x5645e99a9dab3555d46196e364c3be99a15e6398711564a54a55b4511a61aee8fd745ea6a9da8aac9873d) (br 82 (k 6 12 0x2de54d5559272cd1f4b0a82aca52ad142bd06ca3eada28ab66dd45a65eb5a724e56b5868b6d161566dabe879234bfad97a24297db4bd9fcd456545a185b95e6baad8757c7116e5e556724e57f3d) (br 159 (k 6 11 0x58444cb9569295059b4514766e1466dd45856ba2db4565435eada2f59b551be44ec244d4556622a1d74d4ada84a8a4beb33d) (br 68 (k 6 15 0x129222aca534517b5d4f4509366597a5c9563c98e59d1f5557f5b2229493b5667a9aebca2a7a9ae844449956529a2a7a21d434866b9313d6a932b8ab294a2385063c44995668a9ea6b77) (k 4 7 0x9ba345d95e5ba842bcb9a2ac689a12bf))))))
(br 132
(br 106 (k 5 9 0x11b7d1235c8b93e85a2691b6d15150539b2935b6af4cd) (k 7 15 0x10ac52e4d92ed756d1b53d27a2e4c54ccd44c9122458a6ca3415647a64852451b593345cac218eb7d949cdf5415667a4699aa520e9c96e659234bccb4e6de2ecafbe8994e4a34fcaf5c89ecbc5953343147b2a862e4892966a9ece58e25741139a598eb7aa290d96c2bd))
(br 144
(br 106 (br 102 (k 4 9 0x57db95467abe83f9a571aaa8aa12e2b9) (br 94 (k 4 7 0x12e509b3816a4284c1aaafa92e549fa0eb9) (br 86 (k 5 8 0x2fe76b1a94b930cbaad29cac22ecdfb2c4cada7f45) (k 6 15 0x15eb923c9b2ded729c6b9862ecdf89a766868b3d0b923cd726c4ca9cfbad14a3e8b42845cb04fa42e742fd425c9824d634609746d0bb37efa8d)))) (br 94 (k 6 12 0x4bc58e6eb0c94a1a478d24b6d2b249507348f6468d7978c72e587352c25656d66497a736f2da9dd866b894f425cc133d5b9799635d13839134ee73650afb19375bd7648d135bd8f7d) (k 7 12 0x1233edf4b2a4aad2769fdb466ada13b58e5e9cab4bea349da8a9183491b4b556736d1138394544e733db2a9425e3edb54a277590f69798699569656247b30e7a288a52e8c32e42e55ade8ad556fa2e8b93ea7aa53486cdb460cf4ea2449b15abea26c1364c52faa530d1b35)))
(br 159
(br 157 (k 6 10 0x6a99b55282ac95ab9226b1a4ace95b612d2c5b4eacac36d5bc5bf12bb96d2f4ad6a8d5b08ad1aabd5ccd4d6a3eb6b4252963a0ab2565635de6b45) (br 137 (k 6 13 0xbd5b5513353915f53d5b554a15657a64da928475b68ace4da9c6cd45c5aa5566a17a4094ac72d2ab08a439bf6f48d37accf43666a9c9724e58e18f35b0a6f5d0ad5b66aa3ab26aa7b45) (k 7 12 0x48c949aa55682252889a4b0ade9ba34a1a46d52daaad055f4f0ad2f53da7a94ac91150529ae91150529929295667a50559b6b346395e4dd1f5196d5dee62f4cd4f55d25359a18c72bca31255e99aaed0ec62e4a0adabaa6a9eb86d527b374a646d730657929499114d5594a686366c745)))
(br 165
(br 162 (k 7 15 0x30cd7326c181b8a2af2e686294c16186097eaf182b930f1aad2b214a94ab288da49725288b044a54a57b3d0756e749aa2294a835d11a2c7394ad4a505aa33cdf56d0758e6a30e236d08d30e226a8c394a82cd1079ba76286619becb2be533d) (k 6 13 0x9aaf6d74edad53c584b9365699d9793554131ca35a5ae61db4348d55bd61b6a342e56d4d676a7ab4a094a88b346ba9f3d))
(br 168
(k 7 13 0x13b26eb097313bdaec89986d928c83911505650dd5e24911594da6c90748d4763123b1adaa7a56594156a5b2a5e61a6466c4626c737cb78cdaee61c4488d94a53566ea09655654195a7a58d6b57d474ad595064b45)
(br 174
(k 5 11 0x177173350b95ea7abbd94a1c44b1a874104cb04cf56d079a90256cdf47e2294a8345)
(br 177 (br 162 (br 102 (k 2 2 0x1112833b) (br 182 (k 2 2 0x61569) (br 198 (k 3 5 0x177684b2a235b61507) (br 70 (k 4 12 0x1114d42726f92365a1ab6a0a769294195a6b7d) (k 6 15 0xd5565114d42bd8e30536304de3066a0f75b222aca53691aac12949dc1cfa15ec74d46f0d56094a839f43a168972249ca9492c1c7b7d1824d2229d9be5d15e2736550542506762b4d5306226d))))) (k 6 11 0x195604a5286a7863976aa92af45e965a1a8ebaa4a50d479aa239d282baa9e92ab4a3abe17b234beaaa7ad36d14f4ec8d296aaa1a8ea0a22cd)) (br 111 (k 5 12 0x1ab3b60d935190625d86b584b99ea32b6c39586aced5f26a88cde26187353546aca68745) (k 7 15 0x28ebbc4d5528689a57452da15e91ae6b5acf55898d5584b99d8aca522daf29bd0c9bc4d6b26f3b0b6b5a76a328663abe8b7b2aab2a221873763d6125288b1e8b690bbd3d234dc0f24bb1eca9ad1e2653e5659676111364a79bab695a765792e5952951d5b63c4c95a76c1a8e8b6f))))))))))
(br 95
(br 145
(br 141 (br 98 (k 4 6 0x1625ea530913a509565db5cc3) (br 91 (br 75 (k 3 5 0x3f92290c24c3) (k 6 15 0xcf0dca3a673f05493a52dcda314a6b399ab55c860677355cf610d561539755d06619fc35d3b29f09212a557ce66193c9d8e64387f5c9868b)) (k 6 12 0x2ed394cd470d5306634f106ab9b2c34fc4e53f84986284bb25cb130c4291e65a94adb6a34294c3af9c49f92e11ebd19f429833b285113f89d9867fab8ab9975559d3d4de664c4b9249b2a9))) (br 153 (k 7 14 0x2533130d3b262639765343fc98c9af4a14e51f478286e67f63d3b2ecd9bf8a5c25314eeaed5129989ae9db045cce65346e3653b27a7e47d3b3f8b3a52372766c93c9da3e949fe7226d3babadc4782f51d5e63b2caca624367711) (br 159 (k 7 14 0x23ed5a8e65d1f6ada73f85c91284b4e7f3990944d8e4b93b5d91f44d7f4953de1b5464daa3551e27a8f9fd6e6586ca767fbf913baa238b1352dcc5a7ab284ca49ca22928a6ab2b1c4d4fd38a6bf96f37) (k 7 12 0x28eb486e3f9b339273210b1c4d3b64e724ee2a41d3984aec14d98ab35f2b3479c9478493941d09b1b1ccca8ebea7694861a26d5176b94a4354b189a62c79ca1a14ad54a50d26a6a996c71934e5aaaf8489db54b9434bb31e2b572122a5865c8d94e49cc25215799323d0739850b5529434cf4b93b4257653d8f4b))))
(br 165
(br 97 (k 7 14 0x1266d10c5117cabb3e891527b1454a50d659aa2951e971066592e5b0b12a52e730d532c9b458b7330d532cad1128f22297a4b9762447ded1a2f2b38b286a36be505559a8cb1ecad54abc578af3d894aa512224b91e49115ea95289b4349d354c52ce62aa52edf14e35d522a6be25d8b1b) (br 153 (k 6 12 0x585554dc296da23eb3e8ebe5c91f445369ad14c516b4bd5737c5eb3a8e14d773b044a353526daa136549ccaf65c249791ed7) (br 177 (k 7 13 0x15e6ba3497ad7352e6a911e83a6d5f26a2bd3b35d1a35d8a37d36930d72e5265e9b29d84c9aaa2af91b5ad075493615e6ba34c526d262313f25ecac797a6c8d55ad5e6f90c2e477b29095e91b9d9b28329e6c8d9a28df84a7663) (br 185 (k 6 14 0x314a747d3b35ccf11b84936578af22d1b5c8af6ba4c37c4f84a766ba9e2da7e8d98e26d5e531726394f5798c424d74690953d3b35c6be0d4733e6a35d09548d544467b2d3673) (br 57 (k 5 7 0x116579ae8d11eb3cd4849ae5c93628a6bcd48d18e4ea6d2783) (k 7 15 0x47d254ad5e6ba3438cd46bb145153b424d74698a182af37d36276a53148fa1a62c248db5c4dae5064d425d069b3145e95aa90193b2370935c54ae426424b935c35d1a6293693118a920e8da3f0953c54ae46fabcd72188d3144edbe9b0a52e4c535d764d9092e5be4598e8329e0c4698a1be63a949f9766f952b911e6fabc83c270663))))))
(br 160
(br 153 (k 7 15 0x1452730915ba293d5851f56e12ac9ec9dab215e8dcecd76dd0a1fcc726c398feb721aaad467251447d5b5b955a8cedbe47c8dced575d84ad34a6d553d54a6aa505498ab6abb3b564a6adb09b091f56e8a5ce3694a6f3f0d52dd1b1529ab2e12bb9ae35d1bac855a1ab746c55636a931677150cb47d3b6f86ccdd0d4a69a14249dccd932cbfcee364dd6d5154d4362257eaf31) (br 149 (k 5 8 0x26b45145b1b1c4c49da9509b1aecb189d9076330e8a58d739cb7c5cc8d3152651d871b) (br 141 (k 7 12 0x25f973fb0621d4e6ac9da5eafe5d8313b65d4a6baf29bb3ce7730d66ca761aecfb997320e9bced57365062eccf51c662a55f20cd963d5721d8c55d4f2b94e20cd73fa8ec317252b2661850a94c346861d7ce210f0930d8a93) (k 7 13 0x84abd4f17cd718b3b1be8493762e7e9de0c5d92e579be24d8e7315e2f9ae9d8bb37d3f4ef064ece7b318fa32ae9f8496c25c8736acfe7773109456b6b98abb269dd15396f95b4553957b0c94a6e59557a2aa24c5378a94d37d078496113f9ca2b25435314de7763))))
(br 155
(br 153 (k 6 14 0x5ac57a7e279768f5fd1b37c2f51f2bdaa47dbe88a6c4e53661aee6bac67125288aa4a697ab09aa1774588911bf9116fd4426c8798972619aeb1ab2b71226b986c5) (k 7 13 0x5cd3b4ac5eee6af98b1b2764fd454ed2b46ce618b1b2bd3f118b935caf198a12bcd92192b4ecc76317b5d9beb186ccd483aa453d7cc59f86f8bd3053dc1a0f3f58ea2354df908cf314514d9bdaa46c98f519cc4c4ed5b4ad636f85729e36c3))
(br 180
(br 175 (k 7 13 0xa7aa284d8c6fb0c498a7a0d2bb1898af557364cb262712dca961c6c6fa7e61d6cad9892f5114a66251586455292ee124c567acac62dca6c451f6bccc8fa52959332a67a2633325d3da3a9ea88548d54bd76aeccc9758c99b7e8a4f53190945484a6a438b5867f13) (k 7 15 0x56d3b2ba8a9bf3311b45586b1ab689a664ce52a2aa44cd5397050b551a2cf4d529395357a236b246cbd8888dd35536d27eab96d65d3b60ccf14e830cd4710e364ec63b18a3c6d575cd6356d8632cd768d6756d1f17a8f997975b666b71aab2a2351))
(br 185
(br 170 (k 7 14 0x84a27575455d29e97d8c546ae97ce5152a2adcfc545396f884d84b9135445395b9966fa5f8b9fcecada7e1296ad34b7305319c9314feba305528a93b27290e54a6a2b635b5594c489c35bf331ae12fd5b2ec187b9999eb7122c18d6cfa6645aa484a9ec1d7ce60d799aaea957cc5298ab92fcb9fd8329d061735f315271b) (br 141 (k 5 10 0x32f4d2b2a53987f2a5732f0a521cc7988b0d3613332675716598a4b3f262d594f4f) (br 173 (k 4 9 0xbaafac6af6cca52a8ccc949433f) (br 167 (k 0 0 0x0) (k 7 15 0x4c53d5771635ec33f06a953132db1f4f4acd8529a688f9516c59fb0d36ee129a6a8e9ec4d5958d8258e2a0b76b98b614a67e2c48d2f5112230d09c96e6cc354246b552998ccc30d6d1bf135dd099985b0d2608febb98f33ab899a2b4d546c72b)))))
(br 190
(br 175 (k 6 15 0x18337cc32528888ab55574e454b2cb784888d6eb24451f6bccc99a9f6b58c58e1226757272c2a9b6361a9f2b2ae6f8df908aba22bb222df576671312b84a9e29f4d455871b) (k 6 14 0x4d676a7d8c5153bab8d557ac6c313b2af2f9ca8a5453551e4313126455871b17626abd98a5dc4d9735d1fa6aba252df2ed5dad98233b4d2f62b33))
(br 195 (k 7 14 0x15489a568da66b19867f2dcc528a6bac6516264555b6199435e6661a36b1a568990935d13d29e4619094354599ac647d2f28a90ccd0d89a562570930e368d054a734599a126bac6544b6a3f4543626a1276b5a5235e3623697a6b3b56ec64ed6329a8ac6d864bca8ac29cac735273214a62627fa5236abaed3917aacc566755) (br 200 (k 7 14 0x27a94a43570bb60eaedf28ac1b16bcadab0cfc44d09b098e47cd94468a4461a94ccc536669fdac4fd334852989a9e92d8c6f98e515834a67e213615152999d6c25339456c64352999cacc1a6660d332a57225ca9455871b15756ec658c9c94f98b0a8ac6d86236bd32d5747e6618e5c9aaa2a1aa115fabaf6b1a668b5462755) (br 205 (k 7 14 0x11f56e6284ccd6327f130d79995b61ac6899e428a90b0e36b5ab656cd723ebfab74599897d3d254cec61b284d146fe2d0d89a349f8c74249cd150d99a364cd25b1a845155bb188ad5c4e57a65a231b6188dc2563516664cc26a62b1e7e90a1286a8a99a849988d314a92f5115092488d462755) (br 210 (br 170 (k 6 11 0x4ed6b15142515436776312f31d57b18c549c6c4c515294b92a6364eec6adb0c55d2f4ee72a88b6d5d51908c72e4d5585519fc4c4c515cca9a61539456c2536362953194a1b33) (k 7 14 0xe74d2f73d2668dce4cb53c8aa370d236295154e8659b34d6356d368c344d5a44e1a791574469a23f4d4d57a4cd3fae911b6a7a2c4c13661a1b29d1b4ad2270d3c8f44fd3d4e54f434fe44481319093896e628d94447121335314f25115bc5b3244ec22233344e1a262c3426368d133cc89fc4d5bc5852ccd09869834ce36a1)) (br 170 (br 137 (k 6 14 0x51c21299cd49b639724e4b96a911a2a1aa109cb664c7129b314a95092498a7a9aac6978d52352f5b68a3156d47d354be724bcabb055b99a2c4c533bd8d52730d2a545b698a4e5339aced51) (k 7 14 0x1570bb2beae6fced6b22a9fa8a14d84a72d55850d51677632ae53d5751441ceec6234c549c6ca28aba9f31535158d91b37cafb186ad5d6351521456b6c31594d54d9d8a6cc53b5657a2129fa777f2ffaf6f50d68eae29a9da12a2dfd964ecaf6b9091716aa9b315163e56529516b733)) (k 7 13 0x1111b2659b4a6e349a94a889749d18689ab451e6689c34365095668a5592f35d1fb0a1a4c488b5ca2c7d67998c1cfca2cceb658d574ce5630699c24a52628ab0e368d236958b6b542e4cb98ab69ed145c66288a130d46e6653d092571b262cba8a6bccec61973f242ccae458a229ed149ea9a908d9a2b546cab284c3626a1)))))))))))))
(br 145
(br 80
(br 132
(k 7 11 0x4dc7cd711a5ba573909b4ad6f570c79ca9aa30a0b1c9d2e6ae2a341187b7d969acb056eaec3e658ec5d0ca5aae2ed2e51890a6abd15c9093a9aac54d29b4163c1caa996b6a8653ccb41c55e9ebfd0e82908a7ac469294a6a72bd6845b563893134198c6ca199629e8f32e370d)
(br 153
(k 6 12 0x8f9366589b47c5ccdcbb5791f23d5b32cbb63cc49bacf6314d55d11adafeb3a6e26c4497254abd778fb34272b78f8a6aae88abd973b0b728d7f4fee68fa76658b1b557d4de9a88a36d7)
(br 141 (k 7 13 0x2ba4b95229b435ed5f5b54a398fa43cc45b87f2ed8eb908f6792e438c563996cd0c718e7f4796e1533d225739f851aba639fdab1469098ebb18f47a78314c12a459298faa31dc1ba3c519fc11aed9ed7) (br 159 (k 7 15 0x69226b111323ea7a3ca7b2d5e27b3926488a24b96b89cb5d6e4b9134ed63e1b545a4993655e2d9964e4793654f5b87f558b71139eb0a4da9eb1abd720feb72ace611160d1ed75cd1f44c8fb074328ecb29eb76392f8b143acac62bcbb286c789951a7cdc29b4f4d8a6d3d1e89a3e10d4b25ca35fd962a2c4a6a6ac4d3758c9bd648fcee7244ca7abacd4ee236f) (br 165 (k 4 7 0x13551d3d4ec50c8fdb59ab19074f5ae41e7739) (br 168 (k 6 11 0x13b58d46bd9136cabc9ea0e3f89b9577b2d9466caec4c495db6ca59563cd943bb8ae35e822573158cd76ab1c44d3a5c8a1d959b5dd416393b6ad5c31cd5a685c9ab3151d3baba8721) (br 171 (k 6 10 0x2de6ad34a7aab3551d3b50c898cd4c5134e8af2dd723336566c57ddcb15058e15b312e53b58d136ace50d) (br 174 (k 5 8 0x13751d8cd91419b8feb49466caeca3ab2bbac626ea3d0e2651cbb47dae3156d50e62c7) (br 177 (k 5 9 0x41c63d7fbd9525bcbb629134aeda5566a4dd7f41cbb4aebf39) (k 6 15 0xab15eb9434a6867d69b6a2747555595dcbdd7d2b13144ef7379ca9ec715f51d354ecbba6afe4f53726b4f51e0e2569bb34a32ed7728e9e883d7d6d59eaa5dcc5130bba6a82a3cee736f))))))))))
(br 75
(br 101 (k 7 15 0x2bcc72f48dadcad31571304ab1aa63a7e8dae26094f1bcaf4fede2bd3fd590c8d8de2ad1e1b36f5795c44d1e52d5e9f91b0fd512be9f470b8d3eae4a67e2a6366b136868bd84a6257a26cf12145b0e2bf565198e28709a58889476f55cc75fe2b5b) (k 6 9 0x41d2243c245496248c4c47b0c89a0e41e229db345788895e8f41d9a55cc713b3f89ab4488790a48b5895210248af43c9828515294c458a9b))
(br 70
(br 107 (k 6 10 0x3f9473941cc29379caec5d95f090a35da1b4b084c3537a68b99ab1f23eb9cde733311247c6b2ed339b87fc5cfc1dccb2f59e41d1e16f73615374967e276b999741445314969f1b) (br 98 (k 5 9 0x28d869f99a50d0d46e124fd36b723c8499a4da26cf) (br 77 (k 3 4 0x33cc314699916cb) (k 6 15 0xa533c8f0a68691eaf0bb57b0c5799e2bcd52ae7f131162a4449224c9b254b169d266ab1b29c932d527698a270d579312bd1367a0ecb15e61a2695))))
(br 60
(k 6 13 0xc710963a2aa5c7c47d1363cfc4f1fc65a3c4d997070be3fabe1fcc74fe3e47b5c6295a35cad58b3c4858a5493629eb74fccf19e99a7ed79d89b1fe220dec74cc23d526aa8d963147f33db2ab)
(br 55
(k 6 14 0x7f47d6e15c7f63976b921d3b33c6399e65c2443a6c6399e4dc4c5d99663936d71aa22962172659a45dd94451b23597660b556e35c51b2d524cc99a2cbb6293626cfeab)
(br 50
(k 7 14 0xa32c4be3145e27b1c771fc61a3c47d7261936b70a39fa9623c7f26d8e47d3b5d87f1ad832ee36d7212cf1b24c9114a46ccd4478fe67d0488ab2a0a6a3a97bad349352052915e6ca525ed048a2bc2b4d228c45351d4ae15f4111e990d207cd457bb89b2b53b2e4af5888f1b260adc9b1fdaaab)
(br 45
(k 6 12 0xc730cab17623ccfa5a7e3f9838d98e11e83912a913a489aab755b5c95226618cd44d5657ab414d2b1dccf84a26619ae364cd2c4d744d56c5)
(br 40 (k 6 11 0x639471f10e5f13c2e4cb63a3c5b9fc2dd7265c1c4fcfe2f94b8fabe47b5c62996cf15e4792a56972173410d7a091460b556e31d772c58a2e4feab) (br 30 (k 7 13 0x5f23eaf9139f89ec70be5ba1c7716e4d9fc32d8e8f1724d9970714b8f91ea793762d295067e0ff4f8db5c94a6e8698ecf0a92e47f316cabb8ae589aa17a88a2accd94575dcb10bd1772b5c9b260b56d24d52917a6c99657a23651215e8af9addcbb95c5e9b260b56fa19e57a8d7b18a6d15e9fcccc71727f15a62b6682ab) (br 160 (k 7 15 0x31c569226c972b71b33514f6ba5683996a919e63b1450ccb5782963a6c479367f18e5b8d99a95231d8a23cfe1f1ae08f30a7239b1cbb848d731e9628cbb31e2a53c6169e7f5be364dccb29ed70fe9b2b67e19f39176a5ade67c24b7a529b95b3f07fa7ade9fc6c2a830d78f8d752e9e26d3b2b67e2b4d9678cc55e3e46e9e26cad9f8c7678629964db3c65a668f1fd5647) (br 35 (k 5 12 0x13a54956d72b467b2c4fd1b6b91b8390e5b91e1dd8a65886b5ccb678bd35cb932d5755) (br 25 (k 4 8 0xcb35ccf1723b99647a0e46d4b47d5b6b99f55) (br 20 (br 190 (k 5 8 0x31c772dc47a9e8db5ccf09b44488d56ca2b8bd2653515eee2dd3526daaab) (k 7 15 0xb727e8da96d726c67b2c29936c50c552ecabb8ae2e5622ddaaab1ae6188b2448f2a4b15b98e4d996568cb678304cb5798e9b0adb28c16aadca91fd57692262dd062a48da4263a0dae2bc7f31c834d99653c9b06d5749d299368341d8a30cb731ccf26c54b2cad16e549ae182af1fcc74d8a96595aabb4e94445ae659976158a243655dc572c45bb5556156b72a42bc7f31d569b152cb2b6d391)) (k 5 10 0x14328cb71228aa225eb5c9994663b2c4e97ac518e33ebb31c67d2d3f46dae2f49d6299683))))))))))))))
(br 85
(br 155
(br 137 (k 5 10 0xa2a86c388e54aed3928ab1a72a8a864db1cafae662e8650d395fec73f2ee50dab33) (br 153 (k 5 8 0xd55dd5907729e624f6b37315e398a9299462bca35df1ebd046a834d989396668a506b31115ed9) (br 161 (k 6 12 0x244284bd48cc498a9c2ed4a8d9bf3b3145b9beb913b838ee56b343babc468af4ed5db0a8e27ecf51ee6d715e33965355416393b18c2b20c436f8d729e969b) (k 7 13 0x2e4a926cd708f508ee57a222ecc71ccc52e4af6c8df9d98c6b94e430b935d4231d7a889b23ba76831ae2b51a346d7548b95b8a92853b2e48335d8a18a5710c62b3f66a32366f89b16e45a366fa0eb935ce65652b4ed4b35d1b298c737d060af6ba5683b3d4773))))
(br 137
(k 0 0 0x0)
(br 170
(k 7 14 0x11b27e84abaa885496ecb41c28d9e53b5e377356c6b9364469f632728a8cf41d65446374313ba69731dd3d98a2ab392fad8356628adcdaea1ccca7ab66b9512a483254c52e446d5262b5c6fa6c8d98e4da9ee64252917a455294e6ca8144453dcc8495e9719e6fb0f1b57686314775cd6756c54aa29a91562b5c31a9c6fa6ec61af59425451aeb39be53cee674b)
(br 175
(br 165 (k 7 15 0x63b5caf09b2e4af2ba65b5d2635c472a57635c9b5386395e6ba4ca7198a726cdf2bcd721d0c25cdf31caf18f5b2ee86632120debb31dae831cc5390621976cb9099584bda4c1a794f6bd8c50d61acaee50d5ba2a1232daf33) (k 6 11 0xaf37d732e683c6da3236a8adf2b08dcc6566bd8c456c6aea7229453a0e6fae4cd8dd0c4ad430a99491ecb988a2cc6b632d7311ed90a965abd4a9f88695f4356c9b8a915295af33))
(br 180
(br 165 (k 7 15 0x53996cd424b909347996af15e66a768492a3354e2872f4ed254cdae5691b4fd334972e33509c49214946fccef68d2ca8890d4951b511be2b6b9abb43578e64b8df23ec656cd750e669b1452665092647b35969d9722732f495294cdaea9) (k 7 14 0x99b5ca72669fb2cad27229ec65353f4566651adc849b228d335be2419eb76b89993a67906b76594f7b14e5699658ca34cd6e632675132646d5b4aee6b191523d2b99aa423e5683933539fc9592b56cd799a6c6f9966ca762bcdf4f4b29973b21b258aabaa89299c85d9529c92f4f23c529aecf37e361bf734466743))
(br 185
(br 160 (k 7 13 0x28694ce4ada775d10995a4b512f66c8a31aec7366734b125a58fe5798e32dbf150cf172dfa192b41ca750c8328d6e24c83254a12e458a8cd95492f1aecf62843b14a73fc6c94a4a988b2d3d254c636b193149529adcfc848a71fc2dd3550ca928d96af37d4a1fca1abc65b7e6235c8731c9b1fcaf37e2a1156baf3614c67f33) (k 6 12 0x27eadcd4bd17d9a9025ea2294e24639b29089b2a542314a93cd942e58a2853654ac44ce86142d7334b9628913653354cbc37d36a1b546690d3354a848a7b2c955790d4e51b4cdae8d))
(br 190
(br 160 (k 7 14 0x25c7f2bcc746cdf1aea7af69d93b37d099590735e3652d3b46f66a3146639be8da0c47909314b94194e4d9aeb389acad67bb888d16b68ad8c838d7444cd58d3b4e5358a96319ea6a2acd35e37432b629cd79d9b2d5a224f56150e2b33) (k 6 13 0x14f20c519ae35ce641a344ad2146d44839ae41aa4439ae5c906c526c31656538c56b937631964795229ccf669be2a52237d3632d5e37ca75c8af4bdae5dccf41e9f4312fa288d4beb28492f6ba7733))
(br 195
(k 7 11 0x41d5b59c46a6ad74ac6ba57b326c3149b95ace46daf6315e4d4d5658bb4bcaf5e8af24509314b96ca23430cb26d5e6bccc6b92b41c9da36d75192bd98d73653b4468629a84ab64bcac4db5ec656cd71af154fe6741)
(br 200
(br 165 (br 153 (k 3 6 0xb909ba2abccd424d7) (k 7 15 0xaf2126b866b2d072b4a735eda41a3446d445ca0e28dae41aa46b867e4d9a5c8c641b149b1524e5214a4a9668a948936136a737e1237d7226cad99ecb578bd32d656055d2cf1b6bd0c569065c94e6baa235d8a35d5237d3763)) (k 6 11 0x20f93111c9d6c49b672b2521b345625514e51195854cad7f35e376311b6c8c7abb1b64d96129b1c6d5d45551b293988d0c988a6a2b4356d6729b2bc786ccc5154fe2225f5b59f5733))
(br 205 (k 7 14 0x4fd7b152629af4b13957636425316f9095b5453354f6fc6f95ebb29e6b936a70af669aecfa5d0c53d4750e36bd8a79ae57a8c53e86631cc519be63a0e97a310620c734d89b59d4e2f4af26dae27284d0c83222b3a9cb2b5c9ba0d8c6f936bf9119594e505af33) (br 210 (br 160 (k 7 15 0x2534b4ed2b2f71b2de35e9635ef641e768d91b95a8c8d9365dd4d4c656adace28c9131c9b6bd8c9d97b6bd9f19a6bb3cdf5fe3614db297adc9b31bba91bae90944696a89114ecdf263652a2cb4362a41e734314d43535529112b74d4f488c366250cd78aa7f33) (k 6 10 0x92a6a8d16f4351b510b9519226caa49d9ae5c906c526c4852966891484d9848b2a051b575af4307753cd75191bc69b263d8c6ba7733)) (br 160 (br 153 (k 6 9 0x1430cb578cb6f865abcdf218db310bd2bf1ed59ae2a2d729c9b9da9454a6a4d94ea19af1509b6b8d74beb73f) (k 7 13 0xbb1fcc72bcdf296579bf3b4ac6289ddb6febdc6c4a52f9f9be41cd7a5888b5ef632da341e768d90937c5bc6e56a315a498ee4a97262856a8cad95e889b2634785decac7a229dcad0637d7f53c8f4d91b4ed67539612234f26daf631b29d9672c3638a9094ed2baeaa22f66cc2511a58a5455074a67229a98a0f4f2229debd9f14a23c7729d3b669aecf37cb2b5ebb965baa72aedfe3743)) (k 7 12 0x62cd49b222a928aaca76669351032f46d336b9331cc9758d364a8cb2ed33538d721ccd26d8a2955a8d1b292a4231caf24a90a368624343bdaa22bca731c6b94a56a366a28707304cf31d8a23469205112f55250ca1abc734d895d34a530666a1)))))))))))))
(br 80
(br 165
(br 155
(br 153 (k 3 3 0x18b4518b59) (br 161 (k 5 9 0x4bcaca42cd054abccd448cf31c974d863976af3355a83d14d7) (br 177 (k 3 3 0x19727f3527351) (k 6 15 0xcd0f6b926aaf35c334d74ed594d8e22f511629524ed459a951314a94d4878326a5494f4eea2531455794a9d98c4d8af4695260e6a730b935d8a4d952cb93b9aaf6298c647ce773))))
(br 153 (k 4 7 0x5150927b3b11a4da9456ca5a2a12ac94e7b) (br 161 (k 3 3 0x35c83ce486a3709) (br 177 (k 5 9 0xa2cad3f1b26bc9456cd7b6b12afaa32f2126bcd53b) (br 185 (k 3 3 0x4e4b7cfc629531b) (k 6 15 0xa531cb935c83936e184ddb535a28a6d150d8496d8d90725f669fa8c849729d9ae4d8df31d1b4190946c0655d0746c264ad1b1195741d1b21863c1ca641d1b3190746ce633c9741d1b4fd4783))))))
(br 170
(k 7 15 0x6bc6c41e4a98a37830a7a8c7320d3d1dd0725e39b5e3773131a7a0e41e77631075361244507a2d6c2bb3b8daa229f7741e734328aac90958d3b35e9a1eca5ad9092a559989092377326e7f3313fc18838d90757551514b2b3a88c6ec63155d4d5519d93d5155120eba9826ac8429a5e98f7b4d952a8ce6265653b2429ca6c4e5453554d66a7707a1889e3ca6a26cbc7e6737)
(br 175
(br 160 (k 7 12 0x213635cc93137c192b1dd7f29d074dec64254f336e71b1beb7a7eb9d6caba1a5355d4dd258da734311b4353758c4d94eb6996add169a6b88d1be8d9cc31354a6ae69edec26d2b478f2cb436624c4b9425594d54535d4a56e7f33) (k 6 14 0x20ea7a2d8d21176c1cfc4199a334b9a18a7b9c6cb9a875b29f2b0549b34d5c6622c6b2b1a8a179cdd34d55f6229086ccc54586a7b3317241d435d96941ec650e7e2edbe1626aabcd729e6650e4313))
(br 180
(br 155 (br 161 (k 6 12 0x4851b0b14697a54a244967e9ca4299a6c5793952a262a59a595c56673a5e9b2444b1295138fa76ad266a8a7e8d9ae9da43731be4791b67a5f07) (k 6 15 0x14558d4f276c1ac699941575212c7330579ec91a6ac6aea9f132bb3b4d95d4e479364e37b1825e9975ba344ce82348ea19b4553525889335eaa4b1a26909139f9413566751)) (k 7 11 0x1394fcade0c4fd519da1a9cdcd6309b2a4cddb68a5b6732b0cbaaf7308639d8c83a56a35b8b954c6c92a1a29ed78d94d27aaea9b1b29a3491b0d84aa3431ae27f5d5345b436e617c6d1ed3f378af136a54ff0f33))
(br 185
(br 155 (k 6 15 0x131495415353d44cbd9b24fe8695ce41a5b79bf4d5c662aca8288a1a9eccc53d634cef633563cba871b2fa546ca9ec846f9631b31350e7f35) (k 6 11 0x135434a792bb7892d3eeb1b29a4f52b8dd748d94b5726b5132ed6a1a3c8da21b313d86dad8cd5bd4b3312e67a0e4ccb2ded434d54b3924a99ab6c5a373f))
(br 190
(k 7 13 0x17b20f831874265763256839ae52c6c25f264d509b1b075b0d7295079cd0ca1b0ead94b332b292a7a56d7b60d6b4ac95a6b630bb83a9b130dfbdb0eb1d0e8a29e62965366a3132ee83d0e720e6cd29636222af37c89c7e6737)
(br 195
(k 7 13 0x16320ea6cad5b17741cd7b192b4d49ad8d83add146ba0e97a571b16fc1a373f0b652a7f3317b60d6b6ce8a8d8506a29fd6eb25bd1b9d8b928aaf2eecd4ecd7a1841e76ada874546c9ac86c650d4515f212f73f8989cd150d4f66737)
(br 155
(br 153 (k 5 11 0x6ceb59d139696d6ad9772c56f4e6b34d13935d453669ab8ab2a0d745067247d726cc353d) (br 141 (k 5 8 0x58cb760c669ae41b1414d9a9d8cd2f50d5354a5c9af43) (br 159 (k 6 15 0x595715dd3da8a9aa793dacabac5c4c83a8c8893589d8d6b2422b68fa8ddb5ed634d85b9be63a6f2e2bca5273133355a33575274bd4d55d5360f43) (k 7 11 0xadd155d2de9dd4428345ad888d1706b5dec2a55125f3536511a2d8c25e589aac7159b7ad6b396f59f3edf1b283d8e8b132b241c32b06df0d9bdb1c53a0eadd8e8b43041e9aa7a7b7b222639b3518981bf6551d1198aef7b58caec1e8739))))
(br 153 (k 4 8 0xabe6c50d2bcd9b4cd9eca54fd5b) (br 215 (k 4 8 0x55d6f4ad5b0d741d2b51a8651f071b2b73f) (br 205 (k 5 10 0x1834fcaba8ec1b2653d07b1c6c8dcacab8ccaeaababb314ae36a8a7343) (br 55 (k 4 5 0x1c34ec9de8c4bc6c8daaea8a7343) (k 7 15 0x2768327e4252ea304dd6d6729d074ba129cd8c2bcc74b883d8e1220dbf2b2769f8c52a52f1b10d55d2e19a55e12978daa29cd0c25d4695a3635d071078493b4d99a57a5ec646d514e68633097c9a568d92b09acaca741e8adab1686a3697b184bc6d5754539a191c4bac621270e369737e5646d514e6865b)))))))))))))
(k 7 14 0xb72868da23310cf28c7352cec870ee19a86af334388c62ed1a54c4c4bce2af84f19a9d6cc4edec89d7d1a9a91330caf364915493b52ca94551bb89132c283d0c46d446798f3519aa9a2a9c2b686af8ad468ad5496e9517a578b14e5291e4a956a6c36487989454e46ccfe26236af97c3f23c3ba8edf6189c95294c44774ed9ac5)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x400042000000000000000000000000000, 0xafffb8000000000000000000000000000) ∧
    ClosedState 115 238 (0x800042000000000000000000000000000, 0x826fffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 137
(br 136
(br 107
(br 128 (k 5 10 0x14546ca1a72a8d5d5f2371f2deb198f1732a608c14c8bf31cbb24c95264a72ae2f3f) (k 7 15 0x151465029ba364651e374a64295aa116a4657a56a64a892e569664c986c11355daae639499f937293358d8892664e1bb3f49c5d98e9fa4f3184c7c5148699b3193a369ca5a132af30cb32b4b560a1329047a84ab8b8409ed771a48f902a15a94e4f8b52f61223250ad582cf))
(br 103
(br 79
(br 132 (k 2 3 0x8932cdd) (br 90 (k 2 3 0x60afcb3) (k 6 15 0x17639a4e4dcae338ee4dd0e14ecebb98e2fc3fb2cc33309d334c199a03790fad78bf404c248d3ca7)))
(br 61
(br 196 (k 5 8 0x5455586a3614eb316c87a2c9c5395a80cfc50d5586a8b17) (br 187 (k 5 10 0x439ccbb9ba7f332026e9971710d5992e4357e25d96b5424a7) (br 214 (k 6 10 0xa6aaa37737272a2b0a8aa694e50ed6aacdc8ca033f28a9b909a692b4b537beb0629ee2404dd32cbf2d6cb17) (k 7 14 0x65ca2a3654555afc9d3f17f68daf6ce66c3af253cdc99ac64ba3661d9f93a3f6b09fabca7809b26e9965d97e5ac5c29d332d5093764e9f8dd2fcb3196b529e6e27295c04dd32e2f9b16350e4e9f8d1b96d7b673361d7929e6e47c5ab0f375f49bd6529cd9455553f152849034d15a5ad65358bf4450d515554557c84a5696a6299a8b9b93943515358b91b2ec9729d179ba7fbf))))
(br 52 (br 187 (k 4 6 0x9d24e5dcdc69c351b16ac7) (br 205 (k 5 8 0x4ccc72d50915a65c5c1dcb331e66404bf374cb8b8b38496b65) (br 214 (k 6 9 0x9ca8a96c5d092a2a7a3f6b12d5162e4b69e8496b232125aa3f292569695b5456b99aba284cd196a93662e8496b65) (k 7 14 0x24e9fa3663d3c4c64e9f98f332d5092026e9335148f65c5c244b4cacc7a7865c9d3f2de42cdcc7998a2c04bf374cb8b8893761232d6b6511b49cc7a782ee6e9398f651966ee9c9ba4f5f26f29999314356a4c61215a9fc04bf374cb8bf44544a8ca51b5164e63a3e9f8dd32e2e2fcdd212b32d48522e5aab493a568db2ecbbf)))) (br 178 (br 25 (k 6 10 0x42aa4dd334d9152669d453a123188555b245a88f275522b4b3489b2375922b4cb196c931842aa49d2d4c9364912e8c71ba65c5d2645) (br 16 (k 7 15 0xa9374cd244d919a8118c56a1c56aac549ba669b22d11921552669d41bd9642b244055546552489b25a84b4faa693aa9374cd11248942ad2b848ab49d334dd364b52e88936491318cb64853ab4dd364b5438a92d4ea45) (k 7 15 0x24aa4dd334913644e95a6c9ba66a045f98c56a1c56aac54a126e99a4e90e6c8b432c9d21552669d447d9642b2498a32868a93660217647a85ba2744eaa5964656a0fa89244a118c930fa5a94e8756914275526696a6c92315266a04ae114c61525a9b22b8c645168a9374ad334b52e99249d1f4fd2648d560f))) (k 4 9 0xbf374848ceb3142549363197a43ab43fb2cc1)))))
(br 139
(br 108 (k 4 6 0x12316ac11565483ecfd4f0108f1f57f19232cb) (br 128 (br 153 (br 99 (k 2 2 0x30cd5) (k 6 15 0x9d1cc6b56e6c56a3c9517a9b0c1cd99aa132d8930cd5336bbb12619aa54afc54a624e4cd284a9a69453567ea7)) (k 6 14 0x26b6f34c9bb1cb79599bac26a93563cfca1a7e4798f631599cd7434ca950e73572c66998eab9375bd619fd445397e15e55ab49b29cbf34ccd468a72fd862d3314e6ca6a99745)) (k 7 13 0xc146aee56cf66aaf2b2afc424c92a4549aa6498286aec8691a3daca61a4c21a1abca757f330c7539314eb2c17e98a74812ad0d4dc5db1e66dd042aba895e4c90abd1662aaaa498c257e51498cccc76593f55d31425bb1f)))
(br 143 (br 99 (k 4 7 0xd35694f01246cb24660afc5e9425d95add) (br 83 (k 6 10 0x29a98a7e6697b012ae2d4ada6aee49d33ad9492b5019f8ad1167b69d6b98afca694d3d8a2a76a4cce62cb0a92ed856ed123b87f4fcaf2ecd3b09272be9eb3) (br 95 (k 6 11 0x86a93334fc48cc1a2a9a424bb988a19a78354e7e99d5c5bc6c992a4c34d5998bb34e7f7713f50982535335153f988a94a55a5e5295154d868c12b5bb270c9665493666629333bc933b593f46d8737) (k 7 13 0x5da7f3727e292a8ccd3f9babc19d6b0f633d7c46a7d6617a892edba224d908e9ba7d972715a2257353cad20dbb5709b2bd6646e024cd0946dba770a12ecbd6e93624e9f5984fc9d1b659fc6e9665a992659762b493a7edd2cc99a126bd8793b2d5e872ce9f90e9baae27e8755c9fcdd5e8f)))) (br 147 (br 108 (k 5 8 0x305234fc59a9c4e91a3061abf31c3796a2f48d1aa7d5f8ab28a48acd4e6399719) (br 93 (k 5 13 0x46552869424e9926a982bf099986c157b74548c15f92ead1668da9cc7) (k 7 15 0x438de356becdafc9f19760d3324d66325ba65891a62911bac9304a91824d2626e9857e374ea2fc9727cdd3fca4569314357e324bf6e9312b46991a61b742b251989666eafc8715a9f99a740ad2fdba98ccd3ac72622ceb61854ad7e57d973117f5b2be4fa9eb399a7ea7))) (k 7 13 0x1432854ebba624c6ae6eccc29d7725e32d92ae53c045395e9faa25bcabaa4b79529d27ea736666263334b65215255ea2bd87d376864c53f37633332d577371019fa3614f3799a534f09b465358094e5d9236c8bb2b4a7132539af355674c667013667ec7))))))
(br 101
(br 135
(br 128 (br 153 (k 4 8 0x1ad099a6a377730cd52376729a8d9aac7) (br 97 (k 4 9 0xb691e4daf6afaa35726291a568da5cd7) (k 7 15 0x354274b9aba366aac22a4bd2e5162a46e5b4b9312a6aa535229472ca5e97f5735cc7298a9544c255d2322cdf5d136a8a6a548a2d5cd546f2a31cd5c38c7b5a64a296146d2ea389ad9d553b9513558f4f))) (br 108 (k 6 11 0x20499284c12929ed44a8aaf8913b4ad37abdfc509729add449d3551cf6b28c16191546d8484b546798f1b) (br 132 (k 6 12 0x98c9d4f2bf2b4d51b262a2a6b295449ea8a91a9e4f6526b98e2aec2cf56b5354f93a771f24e63ccca2945a6927b0a36cf) (k 7 11 0x27b715444356138aa240b2467a841668aa47293890250ae46b89f475264f4dd3a8b5b0d4f264b54cd124ce2a67b045ac9f3551619e8f95eb564942274a3a2b6b5c88faee46a3ab5608ad354c930454ae4609726aac31519225d533d6186a945545825097264dac4dd7249d9263d366731))))
(br 147
(br 108 (k 7 15 0x11530430d614a582408e2248be1ecc3a8961544fb3d0cf2a6c15dec25f52d9ca121ec67d94d548e7aa10a72acb0ad59e21739585296089cabccf59a470d1512867ab68da6351b1918259a2a8fa2e5298eb9) (br 132 (k 7 15 0xb7decb542c42d65a78abababe577222ae5cd7d6b58d5db095da8cf46ea7b290bf57e7aa999e8ca2aa7cac94a3e4a6a24650250ae34308baacb931d4d465424a567a8ccc4cd42a8cd4aab22cdabe5395154d554d53d949292a294d7e662fe2a2669ed7c57eaeb5aa2a6ae2bf8f85e9fcb54cd9f31) (br 140 (k 6 10 0xbf31c5f95e63ca451d33bb866aa29ea84c998b0aa718e5ae67152862a440a856a2a54e515435862ecf) (br 148 (k 6 9 0x1bb51186376665acc4a7ad642d6a57d3742e6616aaf25cd761b0443582990a733cb62bccf24931a290d9990d5ab2448d314555e2adae45499cc57e4558eb9) (k 7 13 0x1575167aa1254bbd8438ac30d3744f49f53e162d53367b0428e9ead53367a2a8f853afcaf27d334545fc7c4ad6a99a2ecf6488b2747325c67a3ec1508c319e538a75fa565ab25533113a27d238584551f5f95e63ccc55e3eb517e6bb0c5fc5e62b9)))))
(br 141
(k 6 11 0xe69721ca70c12a4a15a8a19988753d1c364c167cdc29b2d50d3380852a9ccf948a91434384c7c94a0216b4729c6ed3e3284b1caba6e4685ad1e32d7)
(br 99
(br 140 (k 5 10 0x53d3335c585b25dd154c54f372628a88ba670117b0b29d1522a53b667216b394548acceff47) (br 70 (k 4 6 0x123868c148d42d94c4ad) (br 133 (k 4 6 0x1b3471334785b1bd5f1709f609b3372131f) (k 6 15 0x4054f4dd1f0695955327c471546380a528491d6cd4426529424d9a89fc8fa46969b260a6284db4a391f4dea61b3174dd1f349394253f35))))
(br 75
(k 6 12 0x1cc96a4695a171757c8b886399168ad1c6ca5a8acdcbf20284b5c2b94e42cd9247018b90ba3896c04a1425af571574ddae2d5394559f63)
(br 171
(k 7 15 0x7b13f1f51d1713351602539b261c6f858a719c871ba6f12d51533af91c9996d1561cc2a128ac8e3e28b013641b88e4397d545a715c8733917dba8f1f5f8a736523192609b294c7e6e2a2af9c45c942809830b235aeaf0989ba6f11c6096d1561ca7c8c5a9722d582d757909455335f9567f)
(br 177
(k 5 9 0x59d9707f9996b4719e266cf267152655e4f88945cdc8ca028aa5ad7)
(br 153
(br 63 (k 3 3 0x253472ce4c54f1f) (br 103 (br 51 (k 4 6 0x23caf056a6a874757d1f) (k 7 15 0x38983875356f29ea3898983375454747ed62cc6f2ae86a6abc53e722b26260a9a0c13d8ef3711cab1bd87578dc232608ee39cdc98937bf9bd5e430a14c5519b9315bce6afa3e4f0abc386e2791528f3957a9a5b)) (br 143 (br 57 (k 2 3 0xbf53537) (br 155 (k 1 1 0xd9) (k 5 15 0x80aa264a124e9b31711c870ceb3a9d5e4fd7c8bafcb5a8787))) (k 7 13 0xb490132509a6855c04d9609ba1570111a3895a9d98abc28f395788f2ad52152c94648aae551284c13666ebf53cb6a32a896b5cd375dcd5534808c1859aaa6abe2e10b3562f6b22ed3aef4daf901356ce57c3054d4c55f17a3a9e73))))
(br 138 (k 1 1 0x137) (k 6 15 0x1674dcd745c4ded63044acc227b3cdd5a48ccc6c2a193132559a6d1480a9294a335d1ae8ba6e465315ad4348e8aa6d441bd872ad232a253cee2ea38b5365439b9376b97f392ce42e2e5f99e47daf09))))))))))
(br 106
(br 107
(k 7 12 0x8aa048ab048593aa107f1c447ed68bc9d7250cc54921e5d9313064e4c4c1266862ec5796ac131e17292d661a2e5a9326093f42d43192be26f5fa2a7e8da724fcaf5853da1831e731726e5162f3f8c92947d2385c04a6aaa1c6f2b6a9219a458b51547f5da1e8917ab99889942e3309)
(br 95
(br 140 (k 6 14 0xa1c3a9cc32873342453ddc5aa1299d1cbaa36c712363d3d6b28a9fa3663977371b24494e2d4ad5dc5c5c99260942455295e894a7371584c127a46a85b327) (br 128 (k 6 8 0x4fd172664566e4ccbb8ba7f5f28a9ba3e1ce7e45d8eb6a6c4ce3e30e1e29c6f9f9395153f8b966d3) (br 132 (k 5 10 0x4e91a89a6ada06ab6a24655e9933111298d2444a468ab1a9889a29cab5ea9ab9) (k 7 15 0x12350b033d5850d246869672d47515115b8b02b09232147350d24434b9408a748c9b1554364ea1b654339044c9cd35389b49e3e49d7626f335e62b3121a22a98c9d1f6a53b1a70f5cca49e972aa844cccb545e62364bb4567225489184b594b048f8b68ba7e8d9764e47331d364ccb59768a95747e668bcc49ea2a96a7286959b0b644c5999ea5a86ca64ec9))))
(br 99 (k 5 10 0x8c8d31c4792455a4fd6956d238582fa9d234d98242d1b4654301) (br 139 (k 6 10 0x9cb34a684dc04bb989019188f26cab2d582b913f335315d9864c57a56c578df3d47d0113f6c97a8fa243f9167b5ca9c4e6029894254a32ad) (br 135 (k 6 10 0xa924e54915152935791eb915259b644c54d51533365730911a69853da6af1549f5ed7301202a10d380942ad) (br 87 (k 7 15 0x46454cc4c109b4f4ce4c4ee43915a38b348c8cb0447e66534bd246125acc64e4c484a63279f8d94553147e6eb92668ca628f93aa1084c9e62a6ad2123274e62a49d3124ea159a9c3054d48d3193c34177314e5728c942ad27e5262a98a5301) (k 7 13 0xfe54936b92922ecd398a522c3494a469cc566a7236a12370d1861fd722f4b95150d4a531539430126294ab459a6250a1227264a3284cfd4d25a9f97a3d8bd44cc48c8bd98c5494a122a66250acc98a526cc354e1195ca9d5b27)))))))
(br 141
(br 128
(br 99 (k 4 6 0xb913e679ae27cc39b94754e7f19) (br 103 (k 4 6 0x1565697aa70cd569565fd3cc1) (k 7 15 0x5c97a5d9a6a70c32ccbd2ed4e9b9bc6699c468c6699dc5c9661867b539fca2987a18eea394d5ae669fa6e8f05b1c54e3fb2eb6a1ca294e53d2951533aba8e2af3351c9710a50a3e56a9e7e186a91547111e5994e50c666ebf12e2f499afeda5b72e2a6f617266a7ebe30c9f2fda70f27e1878fa7f611dc9fe5d3da1853d1c9dcfe32d7)))
(br 96
(k 6 13 0x33c6b84d1748fa2a5dcb4cd4757219e712a55a49cd731dbb293246b97e67c644cc952d57e59932d9)
(br 86 (k 5 8 0x4cc999265d9526789998ecf2ed43190dd29515245725c55329) (br 76 (k 5 12 0x47d724890250a1aa725c50c3c4896152b1c639428fb745d9278f943948bb4a632d7) (br 66 (br 107 (k 3 5 0x9c91a9ac2519) (br 110 (k 4 6 0x1615c54d10264953294e519) (br 89 (k 5 10 0x10919294a44954344dd7f192e464a128ca1a5ce046c8a75cd841727f3249584a32a1) (k 6 15 0x8fa9c52b1c1c49d6c9923652a2a4a55a63214e915c8b9464c22e502245192e70222a9fae4d93254db086c9928c9655b46d2748d84aba99cfc972954d50afd0d)))) (br 56 (k 6 13 0x955853912b0912ad917a6cc642fe129ca326ca845fa9d0d1375f96647d4e87ae45f92edd25284a3247d42d713350ca1cf52b4d6122a4a16c8972fca733cc7949379c8a72849bafcc78c9ae8f) (k 7 13 0x549726ca325d1246bce54d1454e53d84a9222ab9163274f68194a32648b9434b36cd846ca528cb4206b0932519364c4abeb6a6a3fa328fb09191728696653b644492a539726ec24ba12a6ec2449c652924847c269a9103da6663ae6724d5755244d6934d28693ce43d97b31e73812862ef3d5364f61848bf2cdb219ebb95d9fce467a7ebb9b36107f6793e5c91e33dae490f6528cf6b94e5c94e32a1)))))))
(br 96
(br 166
(k 7 15 0x2cc4b6168aae435cb39ea84ad24e18e57ae4b335e1649d7667a770d27a67a2b551175db748f82e61e42d8f794c88b1170fb5863a669e55d454dc9bafcbba6f0f1514fa16c7998972bcc7166d7618c755c2e4ab5797f33272abcfc4af028fa76abd162f0122a5a966c92024dd272ec5b6e31f17ecf9991f21b896b48fddc18f519c952aca34a8a871d8b85c9129c953711729c885593258633cc947d6b31)
(br 156
(br 103 (k 4 8 0x1425ab5c9b25a5aab45aafd4f17b33) (br 107 (k 6 12 0x13755d2712325d37579574dd1e4053e9fa64aba4f6b24e9fb0cb7a8e9ea7e9398e4dd4349e171709f85a7eb5) (k 7 11 0x1332d46cae4ad266dd28e9f89fc2d19127274d57251d3749dba4055ac7232232bdccd4f9b933938931023491ad94dd6a9fafc2bcab30c99a7e9b26a8c857a7ea185986c78089fa6f0b3648ea16af5c847a7eabc042ef368ed1cb99569bccc4660293b1dba1ec8d2f69ba669ea8ebb0d246a3ad93126b5596251a55c7bbbc057f17)))
(br 171 (br 108 (k 5 7 0xbb458c24f51d4062e5aafc9e87a8e95594a02b9) (br 128 (k 5 12 0x514545ae63a2a9fa1e9918f6b11646aee85d3c8792e5798e6bb0c8fccc2fcc799a8b17) (k 7 15 0x31c49d72b48c3549131f26e8f977474978b986bb2b2bc97e99c54a29364dc5a94f91956af9392e08f5cb0c939529924f4f2d45ac361e42d8e43cc75684f8aa31a64b542d436b9272a49b50d3353c44ad57f2913386ac217694a2abf30cd7186dd98d44156891d4bb42dba86942c9))) (br 181 (k 6 12 0x1194c68aaeaa36f23eaeaa37b58d1519e22b5342cc394a322cdb3270c354d1d948998a99e809b30f05f99f2956551464d9938b645ec645d274b51f33e6743) (br 186 (k 6 11 0x1374c57b11d8b986bb20298cfc45e7ea7d8d5d1013658630d165aa9f0f1864cc5498894abe332710b4550116b29c79176c90149d298fa7743) (br 191 (k 6 14 0x14508ad456f5161e5d8d9938d99fb0c80a535d53c49e52b511f4c67e93c5c6192745ccf5e91733db22670149d298fa7743) (br 161 (k 6 12 0x45ccf1276b94733d0b4555e45d454549f33e0224e5fabcd794e3c49d7e2e62e67b64187294c64f2d13f4ce02187272ee531f117a2a5b3b) (k 7 13 0x31d154fc85c9c8baed0f1b2374b92d6f231cd74dd3f619274fe2e405194a6ba672b6a9937b792eb1a2a45c61ca5193664e1b3172d4c39f8b522d8712ec3878364679392e87a7eb522c93c5cc3d39ec25c7322ede47d375d94fb189930e2a2631753cc39f8c9b0e1e8f))))))))
(br 156 (br 76 (k 7 11 0x142b3142b92a250b7414b61285726e88f59c594348ccdd4f29f3f80b1c2b4d331cbd26c14ac75ea86022bc91b1d7217a30d8f01203336ec5ca4a7a4a9ba2a240aec2b542a8cf49ba2f0b8c8712857209f93a169ad85519494724694d5c4d58eabcfe02d7) (br 80 (k 5 9 0x2774555cb591eabb1e031711780ccc31ccf80d3cb5) (k 7 15 0x4dccd5146b90b2ecb598715b086bcf50d585156050214e8912799a753d2ed1598ae44086396b61152815cca41865e89d54972af5fd4f23c86afc448f2978b91753e7e1023ca3d674c50d63831d5eb99265ec5d9f01))) (br 161 (k 7 11 0x1712655128447ae24cd424cd95494ec45561b2a764fc45a7ebf35c4cd475797b174ee621af315851fa4ae429c5dafccf47d521233755e4f88b5fc9c93976d747d732928a99a7e4cd7634d6355c8fccc8f1765c99a69cfe2e4f92e12f4f5acbb23ea8c5d9f01) (k 6 15 0x117057a2d4e49a7666ccc99d150f4b4bb23e638c7878b797286a8b1f51d3743c544d34f98685b1e661330f18e5cad31fb58bf4dc54b0ccd1a6c7a794f678c4932acccd6958d572d254d449ecfe2f01))))))))
(br 135
(br 128
(br 106
(br 105 (k 6 10 0x4c9724aa3c8327c4f98f5b11227699abca330c51add731f16e4555a5788b2bd72bf1725691a4e9122bd32b3) (br 133 (k 5 11 0x95a3694a6e99d14514bd94a2e91b5c8fa7e99d35511726bcf521) (br 168 (k 5 12 0xc0adaa7a8a4889761b329926698d64988ab27d2238a24b716661922d9) (br 91 (br 108 (k 3 5 0x4f96650ae4af) (br 148 (k 4 8 0x48d3f1ec711e4b325cc1) (k 6 15 0xa123e304b33f885088c12cc3612915178a12b4951c865c5c8b30c86284ad204952688b4cd4130cae4547b12a50944c1308559436d155a507d5095b8935ae448986334ad2836d1557279))) (k 6 11 0x32cc32e49f196af11b61a66b31216a579348f230ccd44859abc87244d74c9b226466a24d9c491548d1f4dd31486f68d)))))
(br 141
(br 107 (k 5 10 0x145505234fc4fd37468ae3da82264bf59986b70cf31d4a66982305425c87330d235b9670b) (k 7 14 0xb3304c72fcafb2e2dcd323e9bc2ca398f535069e53cc727eee52d5d13e31ea685a834fb68b742ec6282b74dc59c2c59b4eb2b909f65a6e5997e34c53e82b75ccec2e49747a6e31cb716f6d4ee3e4ad376e86707d54a5d171ba4badd9615285a5d372569da6e8fadd6634ca2a3ea95fb0c599426e8b322e61a5c8723e9ba7ccf54854ab4b3152cb2e56e29f1f25b378585bc7cbd2e4a0acda6cd))
(br 136
(br 107 (k 5 9 0xa49124ca52bd254264895666ea2a5263b043ca9234a52cd) (br 102 (k 6 12 0x8f92e41a56a926661a2ed34dc34a5215a9754982cb0699064baa4409e55a9b182a4922dd266bca8237854a52b75b48f61982b30b2348f26255725d174dd52a1) (br 97 (k 6 12 0xbd05f4dcc72de3e31cb79589d2a4934d88d26cd32dd1ead08f9b8d95b92eb3115568ad5e9454a49d5489d6cafc565314eac2a289b2de52cb) (k 7 15 0xc122ebf27ca0adc2f51e5993a4d8b74d66e1e54963a5231d6f4a5373492919f371295697ac7398b334ccb3e8c74a5371a6bf374b343cc44cca152cc198d142366627c8d505614de76c0961bb961b6846a834fb1894d3eb231c99ca6622bb3352e8aaf))))
(br 101
(br 176
(k 6 13 0x12917230d4f5ae429a8b74d6528fa2f3b1219da9e8ad8c53d298fa7aa3a2f0b1636191fa793557e76294c12e4b712eaecd68a30d9b2b12b4f6daafaa34b)
(br 166
(k 7 14 0x1ae7b5949f42ca094f42c5b8fe85d657213ea0ae6764cd4145d9a45dae16e6b97eb9296b5a1699a5a8f61dbc2e4af294cd4fa1625a56ae4a7ab266a75877d0a650ae2505714c57225698a3eb3ae36d2670b2e335546f24ad2d5c6d24aeb345132b4a923c9b213ea09869b5ecc0aba1ea4642add730d)
(br 186 (k 6 10 0x53c98a6685d6c4d68a5169e4c4cfa0cad4b2622db2b52d5f5468a1af6f2e5459a8b4b0d5d94a8357) (br 89 (k 0 0 0x0) (br 191 (k 6 9 0x1aea3276a5dcc9da16a5a9f6317745e62b1a8a45e77331155b9aec30b75de9eae91fa0a2e117b7a745fae45497257d8256933295158757) (br 196 (k 6 13 0x2534b56c45e62acac733131a0a932b0ab2e5ae8b97e294beb17153756f3b27aac99a23ca535ede4c52d25b3d2df415c8c365579216216b5866575496f4f1735d26267d04999493b45d1f4ae1b57) (br 201 (k 6 11 0x851c4b1d054f3051704494b2923cb9609293890b2dcaf2fd5ac31024da64a795a14649ab6825050b263774ee6666d6542cd78b8af58d4f4ecd74c8b735d876b) (br 206 (k 5 9 0xc194a8a47972c3172a2a1b170b94da645950bb9b06b18d2ddd0b9991f52d6735d876b) (br 211 (k 6 10 0x10b4ad7311a85c8d630b9609322dcbf56b0c24ca358cc32c7779d8a39594f45d478588fddcc342e676b) (k 7 12 0x28c935cd234cc919296eab68a899a3e95b748956d15b5a645169e42d63a0a2e6189d172af2a29aa1635b1cbf33ed6ad28a30d172657230d4f94a1a216a311a85e0c95d8cb1a173311e6bb0ed6c1306b99479185ca1b2351d41b194f62e7626a85a8c5b5cd6395945504bb98658e833b14195a3e8ba8f0b186b3a568fcced7b1))))))))))
(br 96
(br 176 (k 5 10 0xb9276a2dad873341bd46a9b26b191f4acc24cd3c4a52b3092e66a2a4ae96c326a4365717) (br 181 (k 6 11 0x1374355326333145bcb22b4a43a1352bcad26cdc4511526ca64a2d6428d0b24d7358d53458d74c895a3cd72bd864362f57) (br 186 (k 5 7 0x50dcc57e04bcad31f594acb642e58643545a7a2f57) (br 191 (k 5 9 0x91a62bcb0c9aa8a9ba62266434f2a291a2b332ca4de766cc5c58d23a78b96197e4362f57) (br 196 (k 6 10 0x53d3345c6ba62c72ac3352d5c98e55df44869ebca6753434252bea1a9b61551a789b35d5315ab9618b94362f57) (br 201 (k 5 9 0xd723eb9a7ab3966c30c2d5d874f2162ad0d5b91563a8f332565f9af17) (br 206 (k 5 10 0x534b94acb88a26cab22b53d5cd6735d2babb0c3da568aaaf1715242a9666a2b33) (k 7 13 0x1172e24c8a26cab28f26e22e61dbd725598e366fa5e5695668a86adcb4af21c8a24c93baca8c5c9835cd632a32311426d519194c6cab2611b2a8a669e15ead10b56a3c8fa5647ae45cb5d8617eb94362f570d961aca6a45cde569366e248d336854f1c8a228b79545214c977ac8b9ac691d3c23d5a6b92d2b572c345eafa7))))))))
(br 91
(br 176
(k 4 6 0x244992b652a2a59ae4d9)
(br 181
(k 6 12 0x4ac9520c56ab68f47d4f11f3d99e9b152dd28452986bf216d72c6b98adb5d4635d2b47c6ec2d862fda757)
(br 186
(k 5 8 0x10a57a44a1264515318f942b9186d909bc2e9eaea2e364af61a8357)
(br 191 (k 6 9 0x4ca2f231aea334c57b0c8597742e664cd3118515a09415953b3662e42d321ae4dc7c5c934d92bd874d) (br 196 (k 5 11 0x6bdbc52a2a91ae454933294342b68f07b5c94a61afcb335ede14ab91bac72aefa266b94c61b4d) (br 201 (k 5 11 0x6ba654f5051727685b0c47cd9136cd2ccbf999ae2fcd78b8d74c88f26c6cafc8fa16b335d874d) (br 206 (k 5 10 0x1ae9915e6cb0d171592b3776b50b366663662e364a9618b935d334d) (br 211 (k 5 9 0x8b45cc31ae99186ad25a8baf630d179dac61b257b0d0b918c3959374ac50ace674d) (br 216 (k 6 12 0x35c98c8d6326f3b1332b30230f72e4885986b91c4a1bc93223e57943455bc57df5524357d13b45e8abeaa6d247c98cdcc7436924ad4f58db34d) (br 166 (k 6 15 0x334d7276a78b26ba924cab26ccdc9bb86ab23e6b90b50531a78b31ed314566eb926ec72f2aca92548d71dd326cdf4d49322a4a12643dae6f227e9dc7d174aed2acd146c90a95b02ae92f0d) (k 5 11 0x1411ae9910629a46698af618c3218c345c9a34cc32b8c34e99ead)))))))))))
(k 6 12 0x15e9b8de51e668bb34b30934788aa64a957b0c97045abd12224a96194a34d355cafc3c89d5c85098532c71372fe2ecf)))))))
(br 134
(br 108 (k 7 13 0x133a8a52b0b04475215a448d8582b3182489922d44cd0a4495ec1265662cd2a49c8d2dd715852123a5bacd42d523a9d92a50c6c91a6616691c9d174cd5e54521354a8a9290a84c93063a545614846130586cb0cb91929145aa2fa36142d532c9996b1b599124a582b9) (br 100 (k 5 9 0x46ccb13398ab255e524c91f6ac9c24c90b3d964793251a6cd3) (br 96 (br 103 (k 4 7 0xad32d21bc9e48916aa0a6729) (k 6 15 0x2352754409b4f5721fc69724e35f234b7a08614f5325053db4969b0aa31f276939332ae25ea2bd9fcabaa29b16a4c95361a9e99c9d272908b2d4c32644cd5c5fb565251d3b4dc9bca64289)) (k 5 10 0xcb07929693dad96569126accc29a4daccdd5c91267c84afa4e5b912225ab29))))
(br 110
(br 136 (k 7 15 0x333310d32dd329890260ca434e5250a24908c998931aa8c357533224c935d31a4c5499a7e9aaaa4c692cf544ac864ca4ac923514e89398e6692264a74939ae898a85bccd1767cdc42453cd366a4e84a6481284c94e893ade9d54ca4ca46bc6cfe1ae98cd46ba627f18c60a34d3498c96793b2da48c9c94b5c5ec25131f) (br 141 (k 6 12 0x322b0b033d13d53ec254ae32927ac127a9ab24c0922c8ae213256a049db06531f142c0ae2475923257295ac294d244fd4551d294ed358fc849098337) (br 96 (k 6 12 0x47d3745c9ba56b5842e6e8fa5757618aa94f9ed5c85cdd1699ca44d55142e529584ccdd178aa7b6153410691a2e3e61a2e999174ce2b31) (k 7 14 0x47d7250cc4cf0c4a9ab8a763e9eac28a9455ac9d33d0b19f3d2632b21761848b090298ae4cf106a994895ae430d4d5cc7d3790adcc904eec33d0b3b0a8a58581a4cae1231d6113ab0b242761266a8accb169baa66208b42533988ad408ad4dea2a926433a7198b2453d49184814c52b64d86522f433e6e95a168fb2485a8642cb))))
(br 107
(br 152 (k 7 13 0x1093351d1726aa76918b55ac8b30d0944c7c6a9274d572849274d456ae5093351d94a4c30512a498d4765284d44224a1848adc9cad24f4d5ca742dc7f4e94153e5284cf495a46515376094194a420e2cb84b3c49ae6b18b91665ca258632ac14895ba08d58ba422b4952262315) (br 158 (k 5 14 0x93ae4feb495b1f4dc93454cf067cdd2b608b76a93542e372954549196a691f8d867add7b09) (k 7 14 0x252d53044263e47e82a899e608aac7e22a11824993ab49128aa3e4c89aa2515256cf888c126652ad1798f88fde526ad82b5271f309455044e912b6ac230489bcc7e425053f4d6122aab72570b27f352b7279492b8aae415b1f33d154491f2755142d4246cb745485a369aca57258491a8a9fc7d5133e13492aa4c88ba82cf4564248572a4867ab43061642d6e9aae6522aaa4b3d294562337)))
(br 101 (br 152 (k 7 14 0x284a9324d5534648bf498fe44ccc5498e5b8c39a84bcd55f1dd132916e93a6ab092717ca5b793594b3c5ba2e99c540a15b936b920499a468a94a59aa44fb253a0aec1af6b5ab7571724087350add47266adc9cfe49d4719c8f17260b1d264dd616794f4258b60d6b56d7b52c4f99e5fc9d470a8cccaf3712784ad6355379999d131f) (br 155 (br 149 (k 5 15 0x16f52982a6b66c1ae659ab6d9223331493362290c549aca4a0a530b24ecf) (k 4 7 0x2d623e968da16c3276a2a3b8322333)) (br 158 (k 6 14 0x3045a867ab6d95095a4557216709525926093b56653613548496e52a8a61c6ca4a834d282a496784a8e52cb3a6b835ed2bab90930e3627613e3f99f2751cb75994661e4c5ba169ae0ec31f) (br 164 (k 6 11 0x5154d46c8a8b96c99eb716e671dc50a8288ddc46c956c91249a2b8713350a22c7212336b92b64233d435726629a3da2ac348eae22ac34cd231b377247575b8b348e8e28d1548d8f1f) (k 7 13 0x2a4d928a6ac44c1192294af2829da6b096c9612754546d9e999094851112651967618fa8496a9a28b21325091674185896b66b632509998c126b6194a2a48499b23090cd475822fd4a8a9674114d9094184db48aa4264a52849865181fd6f935988aadd0bc1d863eb923eb49124c9520af31cb790c7d722e4892645cb0a95aa6522aa50a748933e22ad))))) (k 7 14 0x98c8d5b14533e12909b34d07f5c9437516f5f537a6dac5c96a6c94361131449b29088aabc9f2dd72225422e592d51414d4b75ca5254ab4274cf225526a867aa48496a8932692424af49d424dc64e75ad11b8d17b6d145549934d98848a249333ca156c4491845a4e825996b324d95a55144666253275ab042947b305722dd3761854a7a8916649a8469ae6131b))))))
(br 133
(br 107
(br 132
(k 6 14 0x11b2dcb914f8d997274a45da4e17a5c96b3d099255ba67ca4a9a8f278d8a7aa71b31c9ec9d966ac7d354e49185a9732717253b1caf6591ea19225b9ab2b13559c2867b1f8d9964adab19)
(br 128
(br 141 (k 6 12 0x1454b52148c67a8b375dcbbadab1dbcc7a6ebfadf672429ba474725a4a557535535054729b37a28539863bcb6ef1f26f1712e679235b953538b761852a5cc313950a3e9f186b7608c1142a548d734f) (k 6 15 0x2ccaf2e4a12ae9ba2ea7af44dd4f9ca1a9aaae949374a63e9194f30d17909455b48fdad5d23ec396b049ca524de2e8fa4629f395152990b542beae246afb1a2e48d1763b2c91896cdd76b7))
(br 96 (br 140 (k 6 11 0x1395453722f6306fb7c851519e3a92648cb3578ce1273939d2ca5a6e971328b8d0a47454566e5163ebb121b09379cb1c59d421fccf5e96f2434f658cb2f68e5155351d435dc5767a94d3e3f1b) (br 144 (k 5 8 0x5091661a2f6112d534ad5863eb909f2863e8bb74a086522532544cf2256a53d870d) (br 156 (k 6 9 0x1372ae514c79bd849bd6c9bd3d4322e22f452d48ad5cc79bcf454c932cd5e49d374a52bab94746d176593760495c9e5b0d) (br 168 (k 2 2 0x21b29) (br 172 (k 4 6 0x2833753d431455d543a0a2b2b) (k 6 15 0x1434acc2a2e96a570d0a59268ba5b3d8fa868694550d179b8bb0de9bc9e56b9172328a14a9baa1a6e4b52b869275756355d4b4b67a992569eda51509ec9c9ed163ea7a861bb274566e9589bc9e1b29)))))) (br 80 (k 6 11 0xb348c55d27bcb0e31d4ea096355d27a78895554929a52ae63e4adbb2109731eee46c65abcbb598cb46d9e46c4f5378d95f4f47e4719) (k 7 14 0xa7a873918e4dd3d9cd848d9614f4b55c50d9ca0447e368a95b13ab2d34b345673412a2a09455d97228345a59393558e16f58d4f6e99f415c48fa04b0a26368ac649398e8d82f5331b8ca9a9116aa0a9e8fa2e49c8dd3c6596e535695dd4f8d9ab1f056c6e3edd1163f8d55d95f432825aa9e8fa2f190a716cb55797663cad7321)))))
(br 128
(br 97
(k 6 13 0xd94b4af19617c8f1fd4e5b8cb57c5c958d95146f27caf3366ec7031d5ac12526d2249b2d2a7236a6b7455d5e8db2cb3a28d352d1b48e9f1f)
(br 102
(br 143 (br 167 (k 4 8 0xa2ca45351769a86a9cfc9fcad23) (br 187 (k 3 4 0xd0b12a726f17) (br 192 (k 3 7 0x584d5a2a9c8b5ad17) (k 6 15 0x46ccb3556b3e8de1fd4e45a2e870a745d41a2abc9faae63a6c968cb5e55d23665d04a1c5e8b9f2821aaa75e5175068b9511b50ccba0ad616e659ab4553a2f8b)))) (k 6 11 0x1575152d2f43babc32e729f8b728acb59e665154f9b8a6d5d3395c5c2050da184dc5c8b29cb39c96e2ce3660b3c355363bace28a9b1de6e538a745d96c7))
(br 92 (k 7 10 0x4e55722caf4cd2d514a7a7e698c1182a14fcd35793f1eca553c5c8b92b4d94e2732b56e7e14aa34cd5348e6ec714354d2314ed39fa964a6361f4ad1662cca5c3b2aa71aa65aaea1c5c30552a5d3c8d9662a56e65d068b1f) (br 162 (br 77 (k 5 8 0x4cd424bb04cb2a4b311f6094e598a329cb36799632d8eaf) (br 72 (k 3 4 0xc12a4b311e53966af) (k 7 15 0x22e99ddd6316e32d834f26e28cc72dcd347844b3d693b8c733d4e28d336591f4cd66af18e678a34e5425391f6596632cbb14ecf26651b1d4a5f18e33c99b2d5e599a45b91f6399e6e8cf659664dca69ab1f23ecb2cd5e73169659aa31c63a3ecb529f45399667a2e63851a3ccb29cd32cd5e87))) (k 4 8 0xc134cbd4dc4da3e3bb3ca732d33)))))
(br 110
(br 96 (k 5 10 0x8ccdcbd23a93aa2264958ca4210e35997575353e4751f1f26e959278f996c723264a4317) (br 166 (k 6 12 0x52453e3e93a2eb9044a9cc707f2567ab78f93da7ab62368fcf52148d335159627a91c7e92a1c2537) (br 101 (k 5 11 0x19e971cc7f58c8bccc4dd614365216e619673d4ad338490d90c9c67a8c42542c7) (k 7 14 0xab91eb7a8c186a3538ce9bd2cbb142cf45c49d374cd02a0a86b092b50c28b57a0aa2b8c7e121471f4ad43586428c820d4a669715cd5d52287092a4b950adc909762e4999499248489244c961850a657527a4c942b784891284b7668a113da793d4fe3f0929f1d67929584244cf8f973414364e2133d8b8324a1a293d4fe1293c7d8e19b195066f1b))))
(br 134 (br 89 (k 6 11 0x33546306363392e2e45ca84244996c94296b064eb726ea794d58596af0b729e8a618a0c6e9e8e9213252993c7c8f9769389b2bdb249d92cf) (br 86 (k 6 9 0x11252a46b928abb8bb9392e4e5418b8cd243276791f33d8ec10cf2ee8a11319668cd1e4896089cb064ea1) (k 7 13 0x579aa66987194a42bc939392e4dd2763927679198bb044cd2758d59578c12d53619e8fad4c18e91f61b6445d5e33d6a61b24c389ea5aae4594646c69a36b78f8a2a5b1f57894a72b711291abe4e16acb4ac60cdc65a572728a66a4f1f638c1324d94642d582af2262eb9232948c3648a196ea553490a2572a7))) (br 143 (k 7 15 0x5794e516962d73f48e1290b542a546c993766945a597628c8b5dd37b7d0cb697a568bd2b54e848c1668cd2cd694f98f1b0a75190e8b91e6796e10e66c6cce46c8f2dcfe3989badd17b7937252a08c348e135728a66cb4b7c8428eaf7b57860a8c26ebe9348d8e31ca726eb30ad2e682a2a6e2d9075314e57b0e4ecb) (k 7 15 0x1b31b1b253a8c8b2bc50e7ead94a60c5c4de728db1c11d6ca5260cdd09638aa8fac9955998c66189757cb94dd66af0fe57b1c84a8290a9e4e5bcaa92a56ade99d3c56a7aa2b364ba6f27678a124f61142b0b24c15045cb662e2bc336728d8a79bb1c5793684a3a8db3c304cf9992e24d3363c5e32cb))))))
(br 143
(br 141
(br 107
(br 132 (k 7 13 0x29c4590637aec5da8c6e8379ba5fa7495a9d722ed42b70888cea9cfe862834395a52711461843797ebb27ea6d7515a183aae4992f4d50b76e97aa1c494351521bd8aea847522d150de4197eb7b69fc2f5424a8a15ed128d14d5e5295c891445ba1762ccdd4e8c267d054220c732d6a3acca0b0e7b2708b4f5726a99a5e91a2e53e27cb52f5224f4b337490a25322ec8933d4319) (br 128 (k 7 12 0x5152d5053f05cddd454eec253529485455b577b98c357512304c32f69f431431dd06a792918259ceca7cfee628f2d4ff362c2d2ae5499b97eb72a6a3ad65ad4f5e4c35167629545375151724c95330cfe8214b4f19b4594a422bb775166f19) (br 136 (k 6 11 0x8ad25194a4948c23a8fe9915a4c9ba5e93e6aa2428c91869322c9124a9ba56b044c912c485e9123a9769bb04cf26f3f8c8cf4fd4f51692a1) (br 148 (k 6 11 0x14122561244245663d93f44840a833f5294f4ed412dd35b48b4d05bab926b212329aa4e2fe65cf46d4b4bd374fe254a55d99ec1) (br 96 (k 7 14 0x28ab4d4ca78bfa2d95612d6a3d74618b34c8d65d99f5516b3506ea5a868e4fe1325a9fe7a464b51a41bcfeb926852c64792b94512a4c94a7f3087f358519fe2a28c695a59f411125d89930c851ccbb3fa6a214bb33d6f21) (k 7 14 0x265492dd351ba5993f2cd76448518ea3f9855dacd7729ea0cfc45946cf50c649da9a176c35e4bcad66a30d4f5b8a745489205a126b710eadab1a30aca8ad84aaacb210ea5d94aa18c84f6d29f9ba8ac669250c4ee869d2ed350874dd215394a0ff3d5998d2ce7e28e2a4557719a092ab9))))))
(br 132
(br 110 (k 7 15 0x2ecb351c7755d271766597a1195da4eb92cc93af4cf3d8ae264bd469115049161a9c2949528ccf29cbb8c95318cc3938a369b1c2254a5e9724e966504914ed52bf0c35393a0fe4ed05114c853d2b3f9468c94da2d05715482b8f67f25542b7) (br 101 (k 6 11 0x2870a2fc53a6aeea50a5538a55a57e89099aae51aa4d9a0ae288c549390e16c6f5399b52d6eb32329396ecf) (k 7 15 0x4ec6467a6697b151414f62b775a49e8ba5e9ec504816859d5a67a5ea9452a2a890d5121b2ad65ad83a0a52a39ee7e13d4a947b6cfcda244a923443a845a9426aa246da68a12e4b3afa509ec5c942d19064aa3c549225093ab7528549b252a556d5844e97ab9464a0afaa3a773d8a85bcf5192859ebf17a668cd4f9492dd192833d03fa1cf65ba857eb3)))
(br 147
(br 136 (k 6 10 0xa72cc94a446599aa12f294952ad19e609866599b1918666922dd0b333726ae945576eec299e6e86cd15812469b0d) (br 148 (k 6 10 0x294c93046445feba9ea8b199f866acca5304c7c9ae4608c15999ecb0aeb620cd0572504715491264982dd) (k 7 14 0x24d5350cbb5cafccb33ca5a7ea1a9e29ebc987812f371306aa2cb3dae84f97e6399ec1182913029fb42a1a2915284a9a86c117b54e2a26f159f8cd60ae48a96e3057eb30912a54e5d99edd14e67b2e83190bb5fa7e5e9322e467aee9fd155d0c130d7e455655cd063361172659774fcdda29655ad3b9eb245f942182bf5c8afd3d7914f6b182c32d53d2da9e97a65d0632d9)))
(br 102
(br 103 (k 5 14 0x29c5bb7430ebba32a28a701a085b98f4f3ead62254e99ab45094129e02b31830d) (br 99 (k 4 7 0x444b9324405ba4067e8ac645cadc8d) (br 91 (k 5 9 0x5c9224c85994b015255288d146e8da528b91ad668a977190b380976c1) (br 71 (k 5 7 0xb92cc54b2d0d0bb438b932f163258640511326eea7232698a3e7d855ad4f4f) (k 7 14 0x8f3721a57132670a62a6222a5862245cab57358676484b912156ae6b0cef3a264a93247a1668a9419f9bb3b17651a7ec38c921504c9444aface9a921aaabb19bb83270a26e1d9d27f19a784cb7480cfc88d368aa710d4d4d319d665697222529264b9539dc46952404528dd45546265455d9171917265cd428c71809166eaa54e87)))))
(br 97
(br 162 (k 6 10 0x5bae49b8c15bc045bacc5bb2c5db7469a321849f9babb1669faa73e52ca917abb9b89aa70c9c08c9ae85ba833f2cca553552bf1195ca024d4b757d3726e5bd2d5d2edbac7) (br 182 (k 6 12 0x2fd57242888bf6c8ea80adc90953cf89a4fd5713ca3b5a9c6e95ac7172658536028ca43851354e9b8659a67f4fd6e2dca74dd7e2b58f3b) (br 187 (k 6 15 0x16f4fd4f0bb9d837c65712ed063da9d674dd570bfcecbb539dc5999619ad65a8a72cccb9d9fca7a1c5196eb5a3c80966659195c86634f725aa6e9f) (br 192 (k 6 14 0x2dd1929a94a82d31678cdacc9d7cb3b2e63d4c61f6e5d9064fd6eb395f9b8ee29ccb3f8a94d4b743859a7ea76dd6727eb74dd3e1b2b71dca761d375f8a72b58f3b) (br 197 (k 5 8 0x14b1cc53aa56f63c8cdac53b2eb396e63d7c439193056e61c532554e1dcad29d8f3b) (br 202 (k 6 14 0x8755c4a572889826ca02b72dec2aa6af96fb5a9c5395a80b1c4844fafe5de1d3559d4e59d3543b2e2bab7a9e6e29d375f8d93056e68d8f3b) (br 207 (k 5 12 0x2d7879db6e34d194d6cea755d370b3a9d378ca6a8723cb59192547f304bb9dadc86a9ec7) (k 7 14 0xad1ecc126e53acd0d374659ba32d4e5f98e55ca731e9ea504d5ad375396e6385390e5baae63934a916e8cabf6b2d69eb91414a55357f0a5a8cbadd5fb593730ab5ace9b94aa712260adcc79def45ad4ecb96f6dd3f5baae2b4b963ecc4398559d6b538a957425797b5dbdb74fd6e404a72b58e1354fa1d3717f2ed6bc3b6eb3a6ea70a53f982b731e77a9))))))))
(br 157
(br 72 (k 5 8 0xbf17e5ec04dd2826a93e3049f3556e5f915639bab9) (br 67 (k 6 11 0x15260992bf31c51adca0aa66a8e23fa6a1fd3e24c835f84ccb5499771918c7f63863a6f413556eb9) (br 62 (k 5 12 0xa71dd3f03fd04d527d66b731cbf27e5fa25153740cc695c942549b2648bd2de02a5) (br 57 (k 4 6 0xd55cadc2dc475c9967f26ebf) (k 7 15 0x1b24c992a71dc7f19656adc6eb1c5a8a153992bf1ba2bf8716652ddd45a09772834559ea66a886c65352a53e29cfe1aaa751d375f8a292a608b33fd049f3556e13f8c9a65bd048ca6a69d4c9f63ae44dca09aa4fa9d7229cde2e4ee14b411148d3f84c8feb92d56e282a993eb93558e5f28e2fe6e22a60ae58e69)))))
(br 92 (br 182 (k 6 10 0x29cb716abcabb8b0398ca6a319524cd6e8728e9b87f3656e73232908a95756f772ae2a449906bf4394127cd5538d929d01114b7a7eaba7cd55b83327d4b5758f4f) (br 187 (k 5 10 0x2a4a19534f15d604a98087f1d6326ca420ff4127cd50cd6ba7adc34e028ca42464dd4069ea7) (br 192 (k 6 10 0xa72dcc1b2657ee63192669e2c8ca6a319525ba1c22d7e73053b753f2ce32548a35cd6e0d2dd29453acda74f) (k 7 14 0x474d4632a48cabf4b2dc439525b97f9f33e67d6e266b7d989becd3e730bfa3aae2be54906bf4389fa254d2ccdd5049f3554e0feb7abeb5aaea3d04a08cc9faae9f3556e30494ac2a4a035d52d8f4f14e5f9192a53e2a4319856e1854b1b97364c54a4d0e34c9f2dce61ba60d04331a444a7e9f3569f8b)))) (k 5 10 0x2fc7f4d4632dc5b93e5f9cc29e02599ba5faec2dd966ea034b574658b55f93ea9))))))))
(br 107
(k 7 13 0xa35ac56e42b4abaa8a2a84d0c2e68a84a5b233269d92d95a46c71aa88821d7515334c39115faec16f0eb9a8d37a18b0ad7195a4b99d9092026ea6f114b6473f22a0b95198e5da0d879f93716e9baecc7adad695dbc80972404cf4dd694fc91b54a2d0d6b8c92d304d550d4d9085cb16a2d0ccb356134b)
(br 101
(br 99 (k 6 11 0x2aeb94750912d455575fa9652d06237269329652d379da56d1a8c2a34d4468a2fe624663a8494b2fe77331425c9828c93d6ca0323) (br 81 (k 6 12 0x45537109a6a2b4b256b59431b28d26cb5c6696bd9235ad2b5ed5f4d519b79191553515a8d0ce9b26a4dcae66af20c2a473a294b50ec29ba1acf) (br 87 (k 7 14 0x25690a6e96d2c22e96538d65fcec4468a8a931406ae96c8c235192dca96de96959cd7b28a90888a0290d151527a95a47094756ba5915c986348c424c64252b61d2f0ebdd0c4488aae4d58486ac663a2476f22b379896b44676276a5adf4d2a3434468b33) (k 6 15 0x9321cbf29c8484d916bf16e664790e5393c4cf6ecf8adedd7e3714e67096d153b5fe1c419264397e53dec1cd3b998ce53dbc969264398691a6757))))
(br 110 (br 136 (k 4 7 0x13b4244794e40dbc9da9e988d384b1c9dcdd0d) (k 6 15 0x4c5210456af3120572508b9a08b9908a2aa6028cadc2849d94b012e56b5ba329914553d3b80972a094553d3b90a1343324989924cd4da0a428c88ea3c832fe86c1)) (br 134 (k 6 10 0x88ced1d2024ed5b88ac234ccda1d155717e18280d144668b7753d5b5128a50a9e6094580a3a5cd2d2d) (br 128 (k 7 14 0x4cd3f5755546541484ab8c72fd574feb6bd94d305374869615a5b9ab4d4466630ca50b9334c344977356f6b2abc6094ab715e52b3e87450a55b8d5584a35aca294ab75696b186b5add721ab4d584a52dc44c454e5acb75f8a7a1cecabaf6a1a962c2aec64b9535351119da97415167e52ca1cee434f182a28c74dd458885cb133354521a68a6ae5ab31) (k 7 15 0x4752114b306c2d50ad9fad29194a608af479334fcaf1fd6f431726ca428c9734eec25154f4ee8619295244bd3045391e4aae4b522a44a6c9d0e6a16a95530c5d9a654cc49d986a7a6319888c72145ca2250aed1518246572a95693f286516667f5ec9ba2d571526cb4d6ebf)))))))
(br 145
(br 139
(br 128 (br 152 (k 6 10 0x1374344ae736f17b9cb1cd30a957d47534d39cd8c6aade86d5c31d375be73510af31c8f56d7f65831f33392eca94357e4e54d4466f33) (br 107 (k 6 10 0x9b947390accde7250e42bb0d3dcd474dcbb9cb1c9cd2c88a7a9c8bb33d4f5666e6394733c47b1f173f0cf53e8633d6f1b) (k 7 14 0x55d434fd1bc49ec4de72a1a36692876517e95a6e25c65abc6cafeb22ff3e4e543ca86b56f164ad3dc0865abc972feee17359b6b0ca1a8e9b85fabd5750ca59f8c38dd3ca78fe4cc52c6cd32ed7e50d212873952d33578bf9fcec565774ee86b393f46d474ee9e54461d654f4ee6e4cd394ed4f6593946656cd))) (br 108 (k 5 7 0x5b9826594250d731915e2b2af30d962bc9146542535194b5730d) (br 138 (k 3 5 0x13954460a2284cad3d) (br 103 (k 6 8 0x2329ea62d72128cb748cc3432e3232d1b6e93746dae304c94661a6921a4fd398c8dd908a346e128d) (k 6 15 0x1273546e9af395444457e09fcdd915b6a3192a3314ac98a869bd6d3d6b9194ad5b27298cf5ba5451986aec4657e8694526e65cc53d4353b33)))))
(br 128 (k 7 13 0x624a7ae55d1332ed86186b72a54327d7266cdc9fa6e32d9a61b1c9b8b6a873f1378ca877f2feba3782dd4364c97cb9fc5beac5b9ac485698cadaa1d1e9e29e7f0b7a7eacbb4dd86d70a1a79662f4c16baf252916cf) (k 7 14 0x149222909af373649398e6b8b94243068eb3a6ed749c5fb1cb75d83068e6194f51e528ab5d370bf21c9727e528ac9d121115fc9ccb1970933427b4f50865ad58284b5d9e186bf17ab317a63ae5b31911950db22ed8e6785a9864cb6432db311939af0d)))
(br 147
(br 141 (br 134 (k 5 9 0x4f4bb30460b3c245664499e32cb333cc39cac2d92ca6e97667891304cf6cc642cdb311) (br 140 (k 7 13 0x59b029eaf4cb44459891445bb650a55f92e599964f8a0a22dd2229dcfd4f2927e2fccb31e529313d9f911599ba60aecb297a888a1305116b9ba4acc5a4cb350d96cf2969b8d7112b95e8bf31d260dda19ae9bd05a117e5bb3e63b06761ae7f1b4c765c549eb1a5e9474a53d2831533cc15f853d4f3d6345d2f416a489536d3e8ba9e97abf5993d23596d9) (k 7 15 0x8ac44b7972568a1b3e7a8aa8e1768a99f0930459a2b116bcad29272549925068e2125c983614762a20529244638abdbcc72fccf4fe1264d84c105d99ea12ae48aa4998489d97abf53d7260d0433d4531d4260ce67a4e66edd))) (br 134 (k 7 11 0x6a997310cb98cccbb2735909dce57e57850e72bf545761966bce59ec111d30d9629daa4c899acb242fd96ad8a1986cb538bf5d8cb15ec1224c967c64534c1374cb56e66284c967c444cd5e6794d1aa42a2443b04cf5f93956572d9) (br 140 (k 7 11 0x88afcc717ecb286698bf31cb9262d5998a2d0cc713fa1b5459687399ea9c53ab656e565453d6b943355115faec52dae0af40d0d3365ade56cd34cce6223434ccd35598ecf15b2dccf286c15f8d518f11538529734330d96d9) (k 7 15 0xcb3542eda76a941b0a8b4317ec3287631aa4ca7284a221b2bf33c3657e2fd8e2d8ceb78d95799f3320c5f97231ea7a9ccf51d3357d0c57a9ec365cac444cbad85f94e5ca8a449114eccc64b3c98c54a0d1e564cd474544e4c9b0972a2cc68633e9e143315044ccc331d6e65c2465b249cb067add))))
(br 149
(br 139
(br 107 (k 5 10 0xbb6e9818aab667c253128a33e728a8bb31e62c1286b78c18aab71114367ac719) (br 128 (br 153 (k 7 12 0x294c117e7b15d4129a26eaf2feb2cf941ca8a72feee17f59436dac314d9c86996f3946541acb34665aa27399638cd2eab4a7aa1ce61ad394151edf3121a34d4d9c9aa63d7f2fd6f6588cb055b295b345) (br 141 (k 5 7 0x14311e3f97ec329ea2952a19a6b929e638b7479594e59ecd) (br 138 (k 5 7 0x7b1a565286b6a7ac315ebf8fe5fcec9cab2cd2ae5d98e69ac731) (k 7 13 0x2bc56b34b91aa619a65653529f190d3acd7e736f06a9b2d350e8a9de1c65d6d4d69a4edaa2e45792ec3a84d94ee865a4d95148cb1c2e56ed350ca1a8e736330269a862a66250ef2ac8a912e6e912d999ed3294b1d7c988b9b29459ed0cb7cd673571866799a4d585a78c0a9e4d996af29e5f0a6abe8669e3c304bb579bcc7a3c9cac2ab9a76f15e6099669b3e8b4b)))) (br 110 (k 6 13 0x17e304ad4455e444c92854e44931444c94eccd5b09d4ce12a0a62649833d212182af31c88afca799a8eadaec32e128c992cf18238a7698992245318489dd55354c62315) (k 7 11 0x286609aa88ccd472725cb64cf0d54e63264a221aa96cc450e671915799ce444b65721773119f11304a2a731956c3431d7e5190926731325114e9312628899333539314668e16e9acf4b92da36a3b192765ca3b0d6c8c1444aba6663cc62a4249b09bd2d4629abd6f0a35793733136b795e9746d9ecb))))
(br 107 (k 7 15 0x5b52ea5dbc8c8a32f4b384a5260b3cbf0889824cacd83222a330d6e51d158c8c14a460cf4cfa1cfc50929a3d9c5c932c090250a2260a435723260a6a8a8b3a3a7b372a6a1852d47192dc60d0d9e4e88894e67c6467a2260ade534f) (k 7 14 0x61adaa7a14ad305112525d9b28a909a3c6453d73010975f8bf4d68a538c3a78a91c5350a56c9864ea2ab716ea75c95f53d3f6686eadca98ecdcafa9e5f88cabe5b9a74f62c3f9a777a38d9212a2a3aa7b74bf1722dd9b019fb1c9986cc64a92dcd34d68eab9194d66e9f8a912956a826e9662ad4f010fa539ba59a671926f0d668a7a6e43b2cdd8e869d1c94919a3abeab8b79fb745bb2e12cf)))
(br 153
(br 139 (br 128 (br 95 (k 6 11 0x46d375048d91bb1b0c46d7d356aa556ce4f56786a32356b73b2ce9eaaaad9119bd140c1cca9b392edaa638b9acf392ee1a444bb4e68a2a5512de6f31) (k 7 13 0x2325cabc5ccfe19cc3af91157888cc5599ba9cc715ebb98616fa31ac98ab2539ba3c354bd44662ac98626311a2a6c30cb91129b57afe9f8773f89b0d93568a98886b75862255714572af478284af6aa6e86cc457a7f590d5334b9578ee499425353f6cd154f430c74d8c74fe6f5b05f29ebe519311bd8e16f398de2d956b731d1e4f44eeaa30d4a57ed77329a88e5c98ab21ecd530d5fa2d0d5ecb)) (br 134 (k 7 15 0xc33354532d3b0a0c757751686af96e67b04277394dd7e65a8b5117e3f9762fca72ed7244922176b922543310a72fd3757ae69d9aa29d9667c644dada32e86699734ee32c90ada18cf9b94e658c35fc4432e3a5392261a764e572d9) (k 7 13 0x4dc5153798ad3393055b165539766c96f432869d9432bca1922d94ed825b939276bb6a93130d3b88afca08bf98ab64254128b31a18909922ed82af1828daf42ed82acada30663650c3acac632663119b85ca8b43264b715b31d26c14ec98a77118cb74888afcdd6f31e629a857886278b6bb8ce8d98737a18a0a63093067a15e549933137464986a5182d909babd4e891435fa4c57a3a84b3e32cb))) (k 7 13 0x232bf232cb4045b8c1534dda291932eb253ccb1ba8aafd8629f0129edd1830d32d9a8e85d98660a2b192e623cd665add8f371ba1558493bb3986276a72dd67a795959d4fa1c64a7a3b375f93714f8ca6ebf6394f15751cb729e764ed4f5cafc66b1e033f14f84a869b91d233096e937475964761acf))
(br 139
(br 128
(br 141 (k 7 11 0x14317ec32866791e63b34a794fa1b5ca78fe548bf5bd4f698a0a229cd3e873b088d3e764e5aea1cfc51572618a532d439d8a2d0d3b6bcf49f9a651d3f55e8634d439dc841cc539ae3ba8cc35b8c35cebe35cc34ee8737) (br 165 (k 7 13 0x2874558c6eb4a5eaab4f29e6b94faca862af4f2af4356cd7a2cd51526b3f14fa2a6b3d29e9fceca1aaea69ae30b4f28a8ad0e7250d7356ca1b5e7e53cd79dc84a7ae661861a9f3944632548acce5755849dd36a29a86b9875958c32e8cddd4d578de444d967d168737) (br 173 (k 6 10 0x50efea797f635bcc72629ea76173315154750d3b90d5c4797eb7abf151aa3166acc5191b33788935ab8a5334b935e873f) (br 177 (k 7 11 0x2ed7f7f27ebf97f7359d3719e334a524cc34790619eaf5353f0cd34caf6788f49ab5362f4c333cb712661a3d3720dba09351d3757a6c578f237a3c835c9314dc57a77212734526acb8cab0a32bb0bbc6b2eb2cfdaf43) (br 181 (k 6 12 0x26ea324c98dcca78b75fb4c578af6782dd4e5159e49a8c4316c7f1196baee7e4fccf2dc8361da743) (k 7 14 0x272b7abaa8b4d574fcbf986bf262a7a2b6712661b5c57b2d370a76bd5e6793114590a6e57e638f24c9aa63110b94e4e1aff599bd94d99f93b53c868cfdd93f5167aa7cc45c98da2cd6ae2bc5eb3c90aaaab95f5d9659fa9c5cb3ec39dc9f99e8369d0c35ca59c96110639dbd379f890a7ea714e4399e9b2fda64fccfab98f73))))))
(br 134 (k 6 12 0x5463aa3ce4a39b29ecec19e69ce551a1cc53719e6cd8c53d6f57e629ba775b08c983395067a5d8b96cd2c64982889b267cb4679b2a0a231b) (br 140 (k 7 11 0x2fd1106b4de76ad865a8cd356d4e17a9da42bba1d1c27eb4a6260b5d7665d44a19aa4fc5c5513754f4b9ccf413d9fd0dae5f88e961848a1425ae1cd5f4b65ab6cf061add4a3d912ad9aa6089ba1290b55392dd115f85b99e19f4357d2cadb1d96d9) (k 7 12 0xa3a2a9ece433cbb50c845da7a50e72b90bfad93967a2b111438aa8e678ada8f43c1ae651ca62731533ce6455860d38da6f39286afb241425d99eb715e63b2e3a9cc267add0b75ca9a9c8b754a1264915889372865faed82304b9535091771118288cec172af445098a86ab0511424b95d911304b94dc5d99f459fd0dae15e9dd5cd731d9731))))
(br 107 (br 134 (k 4 9 0x1834f55e02a397667adc5d99f19) (br 140 (k 7 14 0x11127213f8d69539a0abb01143aca77292533d277150cfc9b06b1894b3d3f4ecbfcb9a370c9fa7a9aa5353bf8cb525654ee8747276619434a53ba3d9c0d68f14a60a7cbf2833f808bfa38bf4fd762f4a0ceccb3062a0b550a2265a8caca8b43222b367cdc50e729da6e1bab4ced399e89129e5226ea514a6a95d5cda4518f24893266b7437986b5b3e9bb0451a873f809294f4a0ce459cdd9f4f) (k 7 15 0xa1225394a4c14d44d5114e488a72c1678c14e4b98a8c19ecdca2a8ea09159f9294ec10c63b78bd32cb9304fe538ab67d3c1fe9f671725e96619b862cd2e55d1c5dd15b0ae7372eeb6a9f3fa196f33cbf0c6619465f9ba17e7f0bc571ad821cd9f4f28630c73a7d9c2ccb6e1b5e5597f472f632a86a78b4ce47d9e97f3f27ea797e27c8f33d3fa1cdd6f01))) (br 159 (k 6 11 0x1671950c9c9820b75cd3ca7ceca1c24949b28ab0e32bf067b7565a789da9e84c657ec722a4553d6ecdc3354f9ba762765ba9cb328234c9353ae57e27290a6e59b359f01) (br 103 (k 6 13 0x10143448632968bf29e0286d3c4368f5f55c809b29ecdc53c7d5692d4e5421134f538a31ce6e14180a426494f3753d661674f14659a87378c93955d2d4de1acd0d93061b1d139a7a3309) (k 7 14 0x17ad9305151726199a29cb3af91e1666f23ec62869f13f4d2eea6d7e8a5ccc329c97a7c04528b960a9a5bd3b5b62a8eafc5f9828ab2c4049ea9c2749130c9959982d92ed6f0d0bf8aa0253cbf53b74a791934d7e19b19659195b4b734ccd80a1a30cb1986dd18638c066ec7)))))))))))))
  · exact (br 136
(br 137
(br 159 (k 6 10 0x7d34ccd2629aa324b5594ad32264fb792aa6ea6a8ca5a4d52d4ad335d26e2fe629a94531e5a5155d4e5354ecd556632df26ab8a6e9dab22cb4d4ee5b4f) (k 7 12 0x54d3b15621da69ba6a8ca5e992aec3a5ea726a9ba9aabd3c69a6a8cb7c29e53a3c735d84594e8f1cda66f8a755d6b14ed312bb4aae9ab7e6e27ca6a2c509364fa644da9c66b7d8e1629793ec734d572d29eb58df53e5a2d73756d4f9aa721aadf55d5d9daa634c4d5bf3754e622ad6b2fe5f45))
(br 107
(br 145 (k 4 5 0x1414eca0cbc63cb42658e558df39) (k 7 15 0x4b5354e51517e6ec7d2f14f5667e92a629c85898a639aaa2c7d3f26a9fc95598794f97d4c979ba4bea69ca5a98d8c5055da285fcfca2a6a97c3d57a9832cce2dc3ca322cbdaed5655d0f6acec8ca62176c718eab96a2aa28a2cb5394551f5652f4c67f43))
(br 102
(br 111 (k 6 11 0x12b4ec98a9e9dc3c98cdd4526e69c549b931879a7251624f8d2c4af24ee723ccb469c7c8f8ab3567719) (br 146 (k 6 12 0x5dc8d25a91953879a7690b6d155d4b6d269153879a79912d54e24145afcdd2d48c50b4ed27916d34cf37925e9ba8aa8a2b591aa1148d354bd50945354d23c8e21565d1148d2f55319) (k 7 15 0x13f54519156b0a332d2628cd14a5ac64b686a9a328fa5e9189fadeb0a6f2d23e8cd14fa55c91c3cc72ec8a4fd57296a9a470f31cbb29898a470f55d4b2ecc730d3c2466ea33394c54bae93b48c2cb63a1a9a98a969dd765a2772d4dd1947ef28a96354d5725ac734ed68b25e98aba34e8a8aa5a5763223cbd9c9155152d464c228519388d3284f23749ccb56211f2d4dcd327552a7)))
(br 152
(br 67
(k 6 13 0x34d231a6ab29691cdc5f9564fda655e6e918d955e969cd4c3fb54a5d146a86a9bca5a2a96a8a371146994653a08a334d1628d4e314cf32cc16fa44bb)
(br 62
(k 5 8 0x2dcd3354c12f446ab224b142f4cf69a468794b50e8a5165a9b)
(br 57 (k 6 15 0x15348c2bea6cad3b8794da595d9fa5aa288a534cf4eca741246a9ac6639a647cd333d368b11f33e969da47252baa6a5adf) (br 52 (k 5 11 0x1569d99e29d0496a2a8b37c18e9baac634eccfa08a343e4a33d162755d4b5be9b) (br 47 (k 6 11 0x11e612b29da2d955e443cde45d3c8aa9a968ba36a9cdf0de4ed434dd955e487d3d162fcd35390f58d3b48e4a4b5be9b) (br 42 (k 5 9 0xa0d8c53ddc96d3c6acecdf0df4788d329374093f456a654e8a639aa9b) (br 37 (k 6 12 0x36549124795e4535748922a8b112a737c3fa1e15b5d68d950d5aede5162ad45a093936489539450a3448d56c8f34b58d3b48e4a354c1315be9b) (br 32 (k 4 6 0x16322cdf21e9fa5b3b53c2ca72235126c8f29b) (br 27 (k 6 10 0x1234ec6598b4f14c639a6a71529da2a8b152df0ab43e9e1fcab516822983fa8b41308ab34cb75382bb3fa9a8aa9564d992869afccf32cc7314c1355be9b) (k 7 15 0x14548d2f12da5a466faa74f1412835f1d67e5052553c96b7ca7cde96166c1afc5e99ed38f9932ce1e2973f47d0fb58a9cdcd34b50fb1869a9d5d53d41a18a99aadf16ea795863c3d3991a6c6f97617b154b66e2ad374e6a643dab3b))))))))))
(k 6 10 0xbda5d631fcb1a8c59ac614ed5515534b9473f12b4b6824591f4b6bab5a9e91c3c47d66499372049d6299e658ab58c6554d37609aadf)))))
(br 145
(br 132
(br 154
(br 99 (br 101 (k 3 4 0xbd294b92df39) (k 6 15 0xb129557a6aba2c53aa109d69521536dee98b935f565bc86cb8ab90f065752155eb6678a131576bd30235e7287aa349)) (k 7 14 0x55afc8f27c5733c2f64217a58a74d554eae971cc2d9fc67aaea319629b5155c45af639dbc5ea76b7d74fe196b2aaf6f218abe5cb2dbcae1cc2fdaa5c90c65a76b2aae57c189d2acd554cd614a58aacbd67c3c235421393f8d667a3c6a9346370c5ce057a2e553356aea4b4c16ef63fa4269972485aa2844e9666aaf6debb))
(br 146
(k 6 14 0x14d5d54f52d5117a5c94b55daa2de9b3b0bd2a66aa3555a68d532f122f6e3312ae17aabaa66cd64b1624d5a5a76a898f2b07b23655a35535e863aaf5958b1339)
(br 174
(k 7 15 0x276abce54936498a96a3a76a1a934d0ca6c9ba4e8fa2ca7d53447b75321f495274d91b2992e8a9364629664e9b2509ba99348992fc9155c6997e5daa44290f55d323c922c53651b4115311b31542d28a33155746d96722f6d2ce53bbeae22caa9ce543a6850ce446d36624e63250cabce4bb172ba9245d1768ca14a1ada5da654da0af4a18992e4bda0a9a204bd2e5656854d50662d5)
(br 170 (k 7 14 0x55c8dd251910fb797359549b1aa231eaf4118eab8a9334aba969a2be55b34ab9428fd3428cc747ecbad23eabe2459542a4a3e34df56254e825bd9d594cbacce4196a53669a0b734e9aa11a5625d557a0cc413c652455750636d38ac9331b5073246d4143f1619491505573b32ab28b1a699a5595155e8229abf26ccb9d89dace86d5) (br 182 (k 6 13 0x204a3264b99c84cce69290a62bd08d9ca4298ac431e734114ba0a32d5165b394f50c8dd94a9dce8250e42506621726eaf4ee2cb1b3557d54e921776f52d0f8faae0f2d6d05394c5974d) (br 186 (k 7 11 0x4c6d2c89b531682485490bb62ce542bd292acaa22f57d9cb345298a28491504815eb74a4a82d285ecc4d5504ca525411a9415c5cd6a5535252a1625e9ab316e5492f6a8b4b392aea9aa341c2943204a7a86a4d05bb4d) (br 190 (k 6 13 0x5a457c698d5a53157a468bd6ece4a4d440c7a4af48d9cc64d2aa28c8bdc2a9341292c2c841976747ca9d2672ada42a7a7634d8552551196834d) (br 194 (k 6 14 0x2929cac4d51199ca82bd292a0b74625a50a550b4b519c8b79080ff5f34cb7508eeb12f4d5696629d8a5a72d32dcb8acab9d46834d) (br 198 (k 5 8 0x293414845ecc4a1a929d86517450b4a9dac4bd98a834d) (br 166 (k 7 15 0x35c9b2fc2f4b163e6290a92a1144b8e94a4d04695c1b3a3e5957146d53a08a1506623031b35553a4a5414712bd8f2d2b82acae2b4971a48d456c589025ecc58f4845293349509aad296f276a1c6cd546ad39d05897aca8deac702a1696621433132e42284cba4a82651799ca42a1a765c5a16556552682dd) (k 6 12 0x3149d9348d9c8cea8662a4ac43cb545a4a1a4a420d4bb3148d286626741d0a331d49cec65a509a55a3456542d2a32c59c9ad4e4c5a0af429446d32bd9c939a8953a48c74e682dd)))))))))))
(br 144
(br 167 (br 76 (k 5 10 0x27aa3a876f664d554d3707f2ed8e535aa4f52d8daa6d714296a9ab9) (br 55 (k 5 9 0x96b34b944ca5aae9b913b790c3a8a255b7e571acd5913b79fc899aecf) (br 48 (k 5 7 0x5ca95592b2bd17335172d517a669bab69a59ea5a7d) (k 7 14 0xcd2e4c4949a69896aa6bb10bd2ed42629ba4b543899739512d8992d5cde45952f5e91ac4ab21a5791e51935cb99a92f50d3d172abcd5aa7d2968992222519668b727d471fcbb5c89aab2bd27ad53e8a42ee2652898d25196688f1dc7f2dc875c88d20460a5e46af44d9965cb54fa371574b66a0d210ab25cd957a6a89a9aaa6c4caca32cd26ab9459148782b99ec7162a3b78b7b3636ab9a656e9653)))) (k 4 9 0x25abd5c4d52db3556450a5aa52e4ad))
(br 156
(br 160 (k 5 8 0x2cabd32cd955c4bd1f6388fa6546b495358eaed731655a373b) (k 7 15 0x2852db2cc48d4da7623444d949b6696554d72bd4d45d96d575956254d2f6aecd5596b86ed9553625355354a2a61569b2959e5893e97b1cd909f6392ec3d5c1bcb1639b23fafe67b4e2658d1b55e76992e69d93218ed72e466a766b972a9d657a18ed74ee6b25))
(br 141 (br 102 (k 5 9 0x2a4d34b46ac64a7cc4594d52067a98a5a7d069d64a92e54d5e962465ab25) (br 82 (k 6 11 0x13d525314b455712b689ddc549a19558c85dadd434646e35d194ecb9228a5adf43464a7411424491e4a95a6e87f5ca2ca0a7a506324657299) (k 7 13 0x2aea4aa650cd5aed04a1abf4f05eadb4f576828c96f2ed410c6479774f9e89ed3d19a18bd2c65a27a8cd1dbf65d832ecbf9d8b15bca0e5c10e8292e0cbb98ae46787f17acf11a5e9aa61a08469ab412833d4b4fa534bd2da5756e5555d6295da1d04aec648794733e9f3d4c85897aa95ecbd94687adcaca82c51aaa0c664ad7))) (br 155 (k 0 0 0x0) (br 150 (k 7 13 0x2f44cb0ea7ad313294cd1412c4a0cd4a093292b4f4d878a918485334a797f6fab88f27cd72fe96264bf5d9252c49aa8258d3ccd44da6b9025dae8999b7d878a6a8d8d24696162b944d3169853e825057ab2a6b0f2be9797ea7d2f1615cb11633126ca52644c97713336deab2deaea9626576172559ba60a64bd0bb4ca8292ac5ae35d4a504b12966227c61d6f9aa9b4f26a5ed76262947d4959ac7) (br 146 (k 6 15 0xc16595b1fccf5ea3eabb5c5346aa9a369625ea85cd6e57d5a7022f54110b5747d1e2c4f2b92b246b2ac4959655aa23ed554e9acd) (br 160 (k 6 15 0x14d4f4d955d595742baa95a559366deda94a184732a569575722c4a563975627326acc4adaa652e3e54eae5a6ca31e92d72d265c8755479296fa2fb89715b11c7325c9ab3b) (k 7 15 0x2e454d655e9aa172acb5ca9c4cc1a3e67cee6aa6a935d14752d4d4ed49aea2c6caca5d54b55c39942d2afa328f2b9173b7aa3139a8b7a3e6baaf35a6a922e68e156abcd45e962b926ac2b554d526774f1aa11e55dbcb931cac9b25cb54a6abaa49146aa9a530f261a795d53565bc85ccd5715245e91a205ab5d2bab2de4fb31)))))))))
(br 151
(br 135
(br 160 (k 6 10 0x28b3b4ad5b177566b65154b5253f9d93b95a8cb2a76ad95b4ef46ccb1e2cb095153b29aa2a94b9958d94b6cf6329224c6b33db39dac61ac9333e56b3) (br 146 (k 5 10 0x1932334b17a67973ad93f95aa709515311aa5897a96b3425b5bb194659aa6d7) (br 132 (k 6 12 0x4655f3155117a58d253129298d3452531a69ab6d0b75454a548a5a6842c64b72a57a2a5633d326a595262d145253f51cb7d357529b4554626518b9cc519526962f56514d6bd26a735) (k 7 15 0x14b58d5316f3997a42a2a2f55313073296269d972275ae991ae5caa630273215152a6263707389a762a54b9889aa65ae5c9142f4a9898d7a994c9697a17b1352e6a2e4d74c98489a765b93b5c91352d7354dae6f0b96a97a18f1352e6a13f134ec9aae4d74c9f4cd))))
(br 159 (k 7 13 0x28a9dad6a72d666c64d70a14ae96b49ba27ab6d64acb55358cc244c53b8aa5a95d045f99354dae2e68a988bf466124b4d517a46b42c4c659b250bd4d632558612c4955965a145355613f9b24b9bb5f31d691aa9ac661313) (br 99 (k 7 11 0xbf19a5c9373769e4b4bf376d72112d4e69e2f4d566a831919a6bc545f9356ba624659b252428a8399aeb7d4c9ed8c9ad0e32a08bba577358d7f0912db5aeab4ac65654da88ab554bf3768a464c533672135536f6b1cb55125aaa9bb45a78528526cab6ce5155e9aa9ac661313) (br 165 (br 75 (k 6 11 0x335194ec559425152b5fa762f4d53356d5d5358cc244c53b8aa8a96a57410d74c64284d3c1cd3b559425f96354dae4b59b25) (br 81 (k 5 8 0x3344ad562dabd4d633090ab8cd046de428fd3c559ae8499b25) (br 57 (k 6 9 0x1ae928cd4f9255fdcc334d78c9425facc90a576305f20cd733cc3afee6426a62de92b0ebf33ec68b) (br 51 (k 5 7 0x35c5297293212b5a83432cc49aa6378c635d0618d7e8b) (k 7 15 0x1768f99f4358c47acc58d4f47c1f5ca7647d9a514d95de1c498ac5adbf908d762c84ad6a0d8d531192fec663458576f0a733f3eb79195c52b091538de3b99e63b18bb1415db5ccfa1aa63705399f4354c6e2a68b5aede4325a9b8b935c29ccf3657a5dc26326e93c06f4358c932cf3e1268fae53b3342cef6bbc38849af193749e5b))))) (k 7 15 0x4950908f4ed372e5555e94aa0c6492a1259ad63744f633094de860b9a0c554513d8c9426ea8b0948484c952bb192d2326e957098986ec25255ac6ad8f2622b7328dc31372fd4e37613135ac89a9ea2a134313b2e4cd8aa5a9ca8a9585ea9d0989a4b63c3aec515214ac464dd84c4d776f)))))
(br 160
(br 157
(br 146
(k 6 11 0x2c26aa8a51cfc51a7f4b196679aadf2bf570f26289d2f53950a6e2f65a22ca32ec53d2cdf5585ea851f5fae4968bd354ab5ccc452c49b491b2c73f2ee8a2ac9d204b92c54657eaed7)
(br 149
(k 5 9 0x37ca327ebb3746a97e1737d584a8d14d5659895b77a1ab973155157ecb0f)
(br 150
(k 6 10 0x2c2ab1962cd3ea7ae5452be98ada9ea866b95f5b5732beb6d3d3dc2931aec6ca190f5cafa2bb3150e3715)
(br 140
(k 6 12 0x4fc6ab62b0d149eac2b1afa27b85b2adaaa8dd2b56d2e67e55559614b69bb53a2c6cb695a5957a6ece537)
(br 143 (k 7 14 0x54ccf89e2a55f67cc52dd7f1b2d2a2a72cf9fc9ca8a51696a32bea58b35faec8d9aaaaaca3168a2a4c52dcb9b26a99fcbb5fcfc55515c48b954ea2b6a86df2965b4a2a8f2657d7f4fd4b6cd6627ec5aeea5a7dbd53ea60c6d9b2ea917259aa6c527e51966a9ad2b7c1c3c296369fa8a4fea6dd) (br 135 (k 6 14 0x2ccbf2b4b12f4b916d658bae9e5d5260c7f33cbbb0ea2ad69fe5d6e1af5554d4f629bf6ad9770ccf58d53afc6c8dcdd51) (br 155 (k 3 5 0x5c94b1b51551) (br 141 (br 110 (k 4 6 0x5babe53d8aa1c246797ea7a86d7) (br 95 (k 5 9 0x2a6abac641966a931aae8bd849735f32e67b3ec7abe59adcc5) (br 75 (k 3 4 0x18b09294d7) (k 7 15 0x2f25b98aa29524757c2a67e1fca3ae9699ca8aab166628c650d2c6b8a15e99e35cbd6296c285435c94357e126b994849965c9ae6f2beb68ab53d39a18b1629e4625a59fb1e4f69eb68a1afa86830bd558912a4a15298a284952cc50b161250cc52adae8d)))) (k 3 3 0x2e4d51beab)))))))))
(k 7 13 0xc75b4a9c3c8aa1e95a4b5927252e3252d578793f52d5392869ae50f96d3c5cc9bd96323369935c69ddccf57cabb62dc9aabaabe67d4e3e28e67c7e574527e9b957a18a4cae1e8fa4b3127e2333fa9a86a4aae989534fe1e595535265709))
(br 163
(br 154 (br 137 (k 6 10 0x90a72a15cc90a72bd5245bd16515794c85cdbe1232ca9d96ba1176b2cb4f17ab9c26425bd752cb5d8a9492eaa8a8b092db7998c3cae94e5545fc3e133f) (br 107 (k 4 5 0x2a65996f51d2ca9ae73f) (br 132 (k 6 15 0x43d79495554c4aea72a2af6b9adea4a7f19454beaca5e8699e99d17ab9aae4a5b4a99726aaf5738c9578ad2c5fa2a2f53f526335b23287a624662b3b2aaabd0d2b) (k 7 12 0x10f4b4a9c7d2b296879724dc87ae546172a325d0fc188fb7c99494b9599194557b52d0f496e6a1cec13bb9b06a9c3d3fb594e47ca9c85bea50d35c88ca6eb9a9a865ed5d545254e6774f0a5a86b92258990a568fa2a4954f87a9331)))) (br 106 (k 6 13 0x6fa7e8fc64295bebf4dcaea130f21f8326ea591f4de1f73236a5a1e988df9bd8c11faf9fd7e87aa2424d78c8df4da4c8da569b9454fe324dc4d43) (br 94 (k 6 14 0x84a3e6eafea5c6c9d2e452d098d97371087c24d744e3646cbf52d0f5593a44e6e8d10f25b1b2756146a6fbf24aa7a12dfac4226b1a87095ad4f8d957b09139b9736514f4261f77) (k 7 14 0x46d154e5254ac84a9ec482fe369f8fe4ba9c5b9825ca6495a3edf1ba669730953ecaa50b750ecac48bf3753e2728acb52b4c50929696a6f25468b727cb94cd3443d3fb591f53ab246d154c52b47dbea78bf2365ca8a62c3d314ae122e6a5afd2d4de4ab1))))
(br 166
(br 157 (br 110 (k 5 11 0xa55a5459ca7a17ab750e131b25a9ea13134d42d31b516729ac7d2b) (br 135 (k 6 13 0x594d558c5e5558aa3ea2a365e65a9ea6496a6aa2a9298d7460e5aa4a7a98d3c4d53d95a8a5154b8fa361e4b996a62df1498d936a2aa246d5198a6b09) (k 7 14 0x9f9be67a8b254e53133e67b2e3198b1b212aba7a1be62c6e2a9ca264e6629a93f8f9314545498b1ba59454553944d1f4aed2bf14553e7e6faae61cab55cb5e7d8f2f6d992689a874f2fca1b7e369586fc6d7d2e62a16eb92a4992f4549328d92cb41bf2d4962a55e56a2957899772e4b7172c565c2edbe37b1e67d0e3737))) (br 132 (k 5 11 0xa9c94a2cc6970f53cd345453e4269a631356d43) (k 7 15 0x121087b7d5d4e63e2862a95ab94e6434526e9688fae61f4f17a50e926595d53ca4dac9cd9c9bd7d5b1766fd0c2c69e539beae8df576bf3f968afae74f4b56b908515beb5abb0f29e57132264ad5f47d5787a96a79596264331115b592d52d15ae92d43e9ed729e9f94b53d1f56daf25)))
(br 169
(br 154 (br 105 (k 5 8 0xb2c659121e92a429cd3c57e3f4517a8fa4a95a2b31067c3d1595919a1a9709) (br 110 (k 5 8 0x4ac8fa1e90a56a527e2bb0f55d3f8f91f90b5ca795d53e1eb788cb0e994849bd3e7f13) (br 155 (k 5 11 0x37d1543d3fb297aa4c4c6faba87a934f24289a928acc498a268ca4b3b) (br 140 (k 7 15 0x10912f7b27a56c84aed14b294225ca945447956a7acab9d757aa48d5af5739f9458fa770f2765d67e14f3fc993fc390935ef6b7a8c57525878975cd5d17aa4c3e12a2909496774b22619f4f17b094964244caeb5d09bc913424e2c7) (k 7 13 0x27f134ad1f4949cd54aca129da566e4b94257d8ad2c6ba125c93d5093d11b4f5557aab816c73899735d2276b18e2858a5c9ab0914989b669db7e560792869eb929e52b073b2d6c09792e6bad78f8526268d5f4a52e45cd662a23eabab2d753c5ec264b0f))))) (k 7 13 0x1253752b4dc0cf1b1fc975394b43d376f8b72a4b32e612a7a944f5154ad1f4957e879ba9bac45a53958d3f8caae12ea7173255f91b47d2b6ea6e4651587af447c8b1366bc954b5f8a7a1266c6d4b47e3229e84a8b19544df5753d4552b87a6ed5))
(br 172
(br 157 (k 7 14 0x18d5e6be29cad2f58a5bc6c5c9365ec9492cd52b15f3153592a6217e31db55f8dd2c4f5452beabcd656574df53e628dc3c87cdca5a8a2645694a8d292b3a9f65212a7afab6a4a9e967b2af49fa964fcd7426d22daa727f83bd93d8793fa2b563630b454958f5c66e21e84b549fae5614dc6a8cb459ac648ca722ae2add) (br 137 (k 6 15 0xaeaa29c9459bace4e68660db307fa757e7e8aa578121e9329eada8621f4f8c95d545454fe6f6529e9bdcc5961e6f898e0d7b5967e57e56cb0b5abeb3a9f6f878ad4ae8b49) (k 6 11 0x98d2ca5d95150d3a7aab8155c5152667ade232d74c4abae70628a9333ee70f1215ca1e98a4b370a12cb195c9216b86ac6612988d355cdd8ad0ca58b798ea29ab092e5318786ac2537929bb2b)))
(br 154
(br 157
(br 171 (k 3 6 0x879ba9bc552d26f25) (br 165 (k 6 10 0x9faacbf374c593f425aa5fd7757e8a9bc6424c5195ccf8cc3c46b4b3123216bb2c666ea2cb45cef651a6f25) (k 7 13 0xab354b9a2a128ac655522a92cdc3274589a2b2d1518f8b2d454995a321bb518a97d5855113e53cae58ae65a5956157c8ca56c99bf6b2f289d7509a2c3c9caa2464dd35d134ae8a1737b4ad159691984aec54496a1eb9e256124ab0a7c92ac5655588ca7cb15957229e84c3c2f6aaadac3196a91347d194268b3f)))
(br 137
(br 159
(k 7 15 0x1092ce4b9be879a6575435953753d51c19bc37c9a5550f4da6e62d37c1a1c4dcea43932558a74277214eaae2d37c1a7c5556737d5d56d4f426e226f2d32f2a5755b26f4f29d095e8aeaa36f62d3756f07bf29e4b4936fa13b32b6352449736532e9e60d4f2ecd35392d4ddbe43cbd46613a705952e2a8dd715bbb9a6531bc92d2e4a91ab196f919ae94543e135f)
(br 161 (k 6 10 0x2cb4f33d5f137bdb26559375d9164bdbcb5aee3f92d48587af965a7848a654f28a7d67b4c4dd4249a924dca52e44bb1e5adf) (br 149 (k 5 11 0x87a13492ca18ec99a76b375a756f13514e4ada6e5bcc74dcdd29296b4ed745) (br 173 (k 5 8 0x2faa124cbd57d490a1bc8b92df6b4e58b2d2cadd) (br 175 (k 5 9 0x15d4b4ab3745ee5ad3093dfb070f30622aa4b06df33ef62eca733da61beaed15212eedf37) (br 179 (k 4 7 0x51461d7bbeac2b7a8b2d) (br 181 (k 6 11 0xb7d15615753d262aed54969bac99655cc4f99663cb61e1172d698515424191b2d5553734dbe2f6baadf0f4254534e334f) (br 167 (k 7 15 0x1214e50f173376429696f87e4da321e0c7b7c652d0d62b8ff0f37c1eb4f279b10f5e949b899f7b2caaaac22ed73554dd43ede486eabd90f84abaa8a72a48b0a72c725c63a6eb0972df2f6bb0d2469625cb4e5b83) (k 4 7 0x149b2d453d514a4d54a8a5aaaa8b5d)))))))))
(br 149 (k 5 9 0x29652d572ca6ad45452bf498794b8ac24a582e8e26ac24df87a3f31) (br 173 (k 6 10 0x58cb52512d69abf1f1579b8a334cafa333f52d439689921ca557e3f4512d22d5557cbf8fa2a92b5c8ca8709) (k 7 14 0x1ae92d3cb7c2469996b9a2b3116b8c85c9ab19848c1b5cb96ad6f5ce9ea29832cd7398851966cb14659af5575ccc98cbc1aae5733e4a8ac3c96949989574650f4c68b37096d3c264bd60da6afc7d7253d6b2ba16cdf4869eb98c9454fc9f8b3a2aef191566e8de45c85ae8a95727a2f290b1cb93557aa4c64a59a6abc56125ad6d57d5745490cde6343)))))
(br 106
(br 135 (k 5 10 0x596baa79bf31555095153d0cd2f6aa8aa6e9ea8b19) (k 7 15 0x1092628aa8b1b1726b967254ad1faf861d6992cfd134ad1f4d89729c8b5baa249551a5afc5e99a568bd9b3555a6da424d73362a53e7a595096568a58d4b2d2a5a12b8afb554f4bed164a3354b3073f155bda966cc6c6caa315213458fc64555438dabab1aaea8866c65252452ba2a9737))
(br 94
(br 178 (k 6 15 0x1191464b97e5396213984a9f19574a7adcc550cae6956321d022fc5ba1c91334931b21e51a965d862c6d2b4b67eab19e5fa9e87cdc8d8fe51a7eb9) (k 7 14 0x878cd4251b1b2c2ab4dcb9109213778d94f9b9726921e5d8dd2fd0f409435b579555194e5493484ccb51919b39525254251b7d14e92a12b124a29ed7334a542466a128d2c6362c73223e8795d495093484b6329cb35254251a58c6efa2128d2c6c21a4452c57243d3b89))
(br 88 (br 78 (k 0 0 0x0) (br 190 (k 5 9 0x43d4555549425154951f0d78da1287a568aa3f65) (br 196 (k 4 7 0x17e96a1e6ec6c9697e87ae561) (br 202 (k 4 8 0x4dd9d43d553344c972cc8b9b2a732d5b4dd) (br 208 (k 5 12 0x29ef24cad32d5251547d31424b499a5ca13252d62635f3156d6f8d74ca9e5ca1365) (br 214 (k 5 15 0x46d6352d3f43d555152b47d154c48da56aaa3eb6de53942525) (k 7 15 0x145bccb4dd15a264b95a543969ba5d19a6ba128d1724b51fbca9e2e54e84a9431543b589cc6d494f5314ad1547d6b5388dcb54b4dd314ac5cc550f47dbe27f2d5253147e9e4f613652628f91f538d72e5394c9314ad1543d1f6f81af718dcb50f4ad4947ef2849554de4bb9))))))) (k 7 14 0x25a58d0f8cd1437d4f4251a1665da9c994254f8c8669bb09264a753d6e37457a1c6c22c9753a9e6f93337051adc7f1675f50e3643e2652d0f8aa6e4b53798a5652cbf53d0f8caac9ba965ad0953e32b9)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x2400040000000000000000000000000000, 0xafffba800000000000000000000000000) ∧
    ClosedState 115 238 (0x40800000000000000000000000000, 0x2efffba000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 101
(br 135
(k 7 14 0x2a484a3b4929e44863c854195ae444a925c952ad14e23d8e409272e4cd4c91a2aa53a94b348d6e6496709514d5b61d4b6118e9f32484c6e3ed10a52ccbd2c32b2c2898488fc2572213615257154592425414a4b4ab757169b0a3691c7da33d236ab8a531e565e8226c3090a72a48952b467add1235b9665497a449aa2ad4e2f491966b731d723549f12b91add5f01)
(br 139
(br 138 (k 3 5 0x68cad7154521) (br 110 (k 5 11 0x8ca1a9ea02a79454863eb712f47d6e56b1c2a49d4354a9f226869b28c91b80a42ab202bd) (br 166 (k 5 8 0x34444caf3588f014ac4bcd584a4296c7c809a23694b0d) (br 187 (k 6 11 0x2fa40ad6545924694f2bd5115f01559015ea5c4052e55a9cc7232a8897a1a27a67195395f4bd8e584d13644d5334bcd7194355e27a8ca5e53d84b9040d852f849093254f454b63ea5) (k 7 15 0x2bc435719c89ed857184a5aa8a8225689ce51f546028d90190a5c688b3ae4ad34656584d1545419e8a7a5e6b25e47166323261a4f52f2e48ca82bad152d8fa4223341236d14877a1b28ca3e86d8486d44d14875e344569a32b1a2a8a833d0d6516ab19172a2c7d0dd0886abd5f27c4ee1290919a2afebac7f26a5)))))
(br 143 (br 91 (k 7 13 0x688d154893a7697b45196ca9449eee2a69a91abc405528ca4268932cd2925153b47527a095b534b348e9e68ae45ca324a8d12546c9a3852768de4d4a13d53d2e569a367061b09a32bbb88f14a39ca51b6e8b90ecc71b24c99a9fa68bdb273b1a36f53cc9cad2759a4709) (br 94 (k 3 5 0x1092a4c94045ca02c7) (br 100 (k 4 8 0x2a453cb5a2a1290a4eaf14a2ccd54bd5ea7) (k 7 15 0x5aaba848b52b4b328da22cc8f25db2a523290a023e84658e5d95a2d5130908525284c9d8e599275ab454aa70f659a4655d27094d5cc784a8e90a4ed1127225a28cb6493aa54a468b348c28aa731c978495293a5a6c9a233642a54cabc2bda23c8af31cbb6c9529f)))) (br 99 (k 7 15 0x46541167394848cb645297a89ae42bc8f27cbd89973010a388e438935bcad0d40513354bd478d12b53d2e50d4055e4fc9c25a8ac4d27688dd345491673d466121ab134650d6c90951468c351944ca0a668caf5732f) (br 91 (k 7 13 0xb39724bab62cd8f4793e13ec5c8d5f011726e95a68a021787e2e4d14f5014794d57cac529724f95f0d212344375238494da2a2b67252a0a2a2e4c9909a35515784a8ab7a3c90a8268adeb39589f172668d984acc6b13e57a3e321733b283452529cc9e1b2f) (k 6 13 0xfa8751caaa5c3ea9c471ac17c491d6568f0a7899a2b309faa8d53249f59c644b94f0d172568b0cad419e82ad5e64cada229c97869ba013acd236aabc93808c94fc9cbd))))))
(br 110
(br 141
(br 143 (br 103 (k 4 5 0x8cb3527122449b3090de52a6ac3) (br 99 (k 4 6 0x14a5e9873b12f0920327) (br 135 (k 5 10 0xc32ccb11013467ec78d659adc335095b97a771867f21261a6a8f) (k 7 15 0x17d4d41fc672cda24092290a942529319d0156932b104fe82b2a8e97868a4ca95be5290d3d72484d12de4bae6761a3194052166a4e344909a36763c9ea76939dca09a290ace122b6770ec6ca423656256d2768cfd86b7)))) (k 6 12 0xcf49d0f1096c89a9e97a9398e465016790187acc97a1e8ba0c344b12a65256e8259c5599f4f2ce124eda34fcc733e328692730e02a7))
(br 151
(br 137 (k 4 7 0x94af458b3c8691e4cb653b21268c7d17) (k 7 14 0x9eadc5c97a212b731c5bceccd8c86cadccf86acc54529465494294f18e47c65554988f2161aa71555384989a5e90ab733d0f2e628a26adcc79d93b4c90aa7b3890d14b914551ecf093585ec24b90b15b98e53ceca299f4f335665161b2b18629f41525516c840ae2a0d14644d9a0985a89a32914120459b456e4794eb908f25ca761b3eb1a76c7848b91a231d72ad18e67296669c47b17266a8ca7a3e431f))
(br 91 (br 176 (k 5 12 0x6893fc5ace4a5214feaa23a9a86cad5b0abd547d95a3286d3c4669e8f202b3) (br 181 (k 5 11 0x29221e679dc2fab88e0ef57524bd2990f33d072b10faba9249a9cb3) (br 186 (k 6 12 0x1212122e6431f213494350113f33d2743e56ad90da7901435064051e51549545015054b43d2142484c9e3f57) (br 191 (k 5 11 0x21f8b59d0d1724ea1b1f56c832ce4fa7e8f11f4f18b5c95686a9ca0ab2a8a4284a034d) (br 196 (k 6 10 0x28b41565494849ec250110d46501a7854d143ec9d1d28286a8acd282a2a9687a4eb94263e21e93b45214065757) (br 201 (k 7 14 0x1572c693ba627d17c588bd8d27959711fd452569a186ad2547d29c7c21abdc7eae2431f49cbf7318b58d4d12b278fd9c8fa4ea6d6c2b45ca654d8f89a3450d465014291f27d0f49a9c132c35dc5f17327212a3d363e8f1b2b3) (k 7 15 0xa0a469e8a95767f1f4ac9ea32ada024fd0949e3e3450195a14172589b34552d0f49c49e83098f8d12c6561f6029905cd15271730923290a12cd17258a963e8096727ab2c7c90d5656232b9424a547ab450549172b4a93214263e2e4a4ab2d9346569e90f336034d11f94a8aa691f90ab234571486924a5498693b4750923ed11c571486325346cb0e039d))))))) (k 4 8 0x13d51541525134ac424b98fc8461a2701))))
(br 104
(br 141
(br 143 (k 7 15 0x24ead97e7e84a4c7b0f6b319a5c8b92d54a1275c94b3f2cd6e648ada4f3f68c6361a9c2e509132b31ed6e1b489619dc9d92261859ade127f19a849870f2764ed865349ea52b356e1255cb593a7c5b9924064e61861cf5214a52784a3cae9294064e61a12c7) (k 4 5 0x202a7202b3524479662cd8f19))
(br 151 (k 7 11 0x15e66acc94a2f4f0d65555e598b3538849acb36382be7a1a6930953d1f2b094c9c93d3d4e1b2b731caf59890ceccd53e570d19aa78b7a3c5699a8ca7ab914a59ab72915b30a465989ec784863a2ec396c7c0a74c95ac727caf5985395ac745ece29cb9212c78fa1b13) (br 68 (k 0 0 0x0) (br 166 (br 81 (k 4 9 0x214a93354b5ba4284c7c95a2717) (k 7 15 0xa714f272b2294952457284b1c5250d52abc49e5659857cad8e80842952489169194a53966b92768ea4e84b1c93c363eb70b72832795893a9ea4a42a8add098fa028f0b790a828b961484addbd532e63e2431fa4a7a80a2699)) (br 83 (k 4 6 0xa95ca3b1f43c5c95686a32a5) (br 149 (k 6 12 0x4751f4ec2e4ab434c745d27358af16c852a4adc9d1e49d0d45d06a5276a398e93a7eb4927ad9b48fa6a63a8f23) (k 6 15 0x29e53d726690d2e63a28c2b9025c8b9a796a869ac4714c5c90a578639acb68f528c753d1d42646294b952d0f2bd093dc7c83)))))))
(br 128
(br 89 (k 6 11 0x2269397928ebed76c2526fe48533a68af22658b1ccfb5b546c88fae69ab70cf47c5b96ab929e4eaca7629d3366c6c264b12e58e0992e5ab2727d5e49d3f3356e15f2744d9f39) (br 83 (k 7 15 0x1595e4a91124b956b90b9224535ae7e224b12059e1735764c3f14d2e22549a6b54534976a93e5599e8f29a448d54ba644fc8923e6198e9733daaa324e44caf49d2e6386aabd49226774b59f3911f44a4e31d2747e7e30d1753d2e2fb1f67c6c9da2e9391f23e42a5acd67986b7) (br 137 (k 5 9 0x31c5362e10d8ba7ea7ce59e8fab48fa2e9d89957972d5) (br 143 (br 141 (k 5 8 0x30c1f56e31d2e879412d4f644ae45b8fa61972cd) (br 106 (k 5 8 0x49ccd30c8ba1e5bae49fa529da0c890b55ca3c5155543486d357295) (br 74 (k 3 6 0x7b48c995b962b9) (k 6 15 0x18ec3282cf14549e82aea2e6184ca2eb930cd6388c32987b48ccf3b83da46b93e85c99b3f5a425d72669874d1eccf4193f5a4669874d1eccfb0848e9ea0ae52730d1eb7)))) (k 6 10 0x4b96f1743cc715e5b8d5584be16a61b3cc745e72316b39ad0da68cf4fd0f2732741ab443d8629f232247b25c4b97ac75c89fa472731d5e8f)))))
(br 134 (br 86 (k 6 11 0x99a7f2f3544fcaf979aab922616e63ac571505733912d24cb3528d24e59a4889dc9c529123d92f1f31caf5cc842de3e5798e8bc6454652488c3a094130d72a9) (k 7 15 0x14a3badd3f091d3d6e638d58b852c864f2b1216254122cc345d6ebaa9a30cb545daa232a0adcb58dc7d1311b3558e3551b93a3e4b93e19254b555e334a531c6ca5b27091428b96ccbc97a9a4594da0c7d6eb30af2459247cd519a4894a855889395e8fa3c6488558a8c23259c863e4e5594864e8bb54aba5ea6a4e8b88552add72a7)) (br 137 (k 7 14 0x33cc7a49094e5292a67a2c28f31c9f33e332f0af9799e3258ea32c54d18e44a7a8c99e58b5427e95a3cb39784bcbd3f2954d3562e8f84092258a642cd7f23e5e25eae4ce7e8ba3ea32734d63ae4264852a65e5888fcbc48ae2852c57245458acd462e495a688923242562b36aa9c2c6124895231e3214a58a9ac747c9c98eaca33172bd72ad) (br 139 (k 4 6 0x89295670a79f93f4f5aa97c7c4e6c248a832b) (br 99 (k 4 7 0x16713b97cacb309ec253b52e5e426371f) (k 7 15 0x6b21259d234ae9e8f29c389222746b5e94f425b2b3126529862454b4244ba1371485410269025f9f94a3d8ee59c6ca794755e8284d856e5c494d84539663dc85aa1ed232cca752c529665bc6e5f1f256538d52f5664fd411ec8496691b5491cbe3eaf)))))))))
(br 99
(br 101
(br 106
(k 7 11 0x15747d2f2d53345c2be4e2cd275a5238999b012928f8a72d491ccd178c88fc4c91c9c9780a841f481254a14563a10e57acd234564e49d232531589b448991f45e32534ad255a30913345e4e9d93640450acd3345517899215449d2063a8ca12d9)
(br 94
(br 128 (br 102 (k 2 2 0x284a7) (k 6 15 0x12f0c11a65e8bce533087dad619aa5e90a661f67aa084fa9672267395e541348a56a58130653275a491ad2b9)) (k 7 14 0x455233741768a93a9952ac62954548cdd13299c56262859a2856147e3b194a40fedd2886530a42233151268fd6c8796e49b7424ca71acfa4790ea50fa9c95b23509211265b9ba24c8752a46a13c93d4642ed4a6ea46a140c248791e425414ccfe4e90945e321294f51949b06b186b51a5ca548e3e48c465431589ae49ea3a2b5295b626485ba11e35ac6a525f1347632c1))
(br 91
(br 89 (k 6 11 0x1372766687f5153b3366f6f2128ea3c4dede0d13fcdd0117cabbfc9c8daba998734ce764f5192f72b848d16689192f0112f0d93cbc3466e6684eddd3b4bd4d95927336030f2ba25e12199a287a471f) (br 145 (k 6 11 0x4256308f9bac76f2bcb3b16ad93e9b95e9ec9c80a8a8490d4264f2f20295c3c15f375bd634a52b84909a2a1f1f) (br 73 (k 5 12 0x11f50c24d93350187956dd0b9374d92d61e7b21210a991f517425722329966a5d15) (br 177 (k 5 9 0x24f0125f194ac14a6e92f278085ca132f11eaaaf30f9592f8c88496a976bc4743e3e73) (br 143 (k 0 0 0x0) (k 7 15 0x5c976568cd809a2a48754067a2ee6e8692f8ca9468a1280d348b9093365e23c5f1fd2f93b740cc735ad5e234471bd1e4f9014665e8792ba692f51cab43ed21bd472ad4d49cbe25f193687f24eb7a3c9f2370f1014364e3e99b2f6e884a3a66cdc87cac9bc662b33))))))
(br 79
(k 7 15 0x101a992644c89a36666126e6c9ba80a263351397a1e6f11f6c9f4286326450f5c837a4c75609b317182948fa465b35d13656a326e9b30915a4990144cde304d9469bad1142304a13c8811e612a704db64c19ba92246d1284c189891a5e8ba86324cca344c2724e97c8e1a26caf80a1eab)
(br 76
(br 82
(br 135
(k 6 11 0x1b294982275732b25737050cae1260cf4ad256d10b38495a949b2dd0730c36f25e8a57895dad615064f01)
(br 143 (br 145 (k 3 4 0xa6a5f4525709) (br 75 (k 4 5 0x7124c1c5271714689926470e67b) (k 6 15 0x28d130fa8b92a49d3b54d832cd635087a289ba1cc8f2bd6a26c398f24796a6ea4da338b5328c8f5f15e3d91ea98862994689913cd96c4d91e438f737))) (br 151 (br 71 (k 4 6 0x404dd0b6b1a67131bb091a327) (br 87 (k 4 11 0x3e8c63b8f62da9c509d4d91b2ab274b5) (br 23 (k 5 10 0xcd0ea2499b0d1265d86edcc6324d4e4b90e9ba84898ab9da4eb3) (k 7 15 0x26e5314580a6e869dc80a8294a76849833d3668999a9d8b5c4d3bab909b1cac3aabe9590a2d946d114286c645dcdd80a42608546725dc051934626516c6166755c92b1a295a9c752ecd99d8284b389cf44bb75198490d1d59a6f12eb384bd9dbf6a551334ee256ab25d4e36529484c12028c9a3132e495a3309334de14ebdc4c5ca8a8dace6e0f21a9ba322ce50c9e021f)))) (k 7 14 0x10ea125c4b947170da1d450a2e935a9ba4ba3c93a2e2d4973751f6f2de14ea3cdd2331a2e45d26438bc2da464b85f0c156e02584d186a5727af84a92c8dc5c7b21e6e4f0da5a8e6cfa464b92b2333b2264856b95d1c45e8a66a129dd5d67b790d2a29ea5319406be1564b9d46121cbb276a70c13a94e8f9b9bc1ccea6c8ae4391355c869d443182571850136517378509d4d95593a2856aaf))))
(k 6 10 0x26eb3a8e731f4cd1276e8f660909b78848ee3edbe6e7f2324a5212859a345213e8919baa12ce132f2462f8f6365198a982af1364f5492b69a80a370f))
(br 73
(br 82 (br 135 (k 5 9 0x202a4ae495284c112780a9294a133d17260c7cdd) (br 143 (k 5 15 0x4744a53b49f26304b910d7b2ec3e29c6713f8651966d1ac668d6347d7c6097217a5d23) (k 7 12 0x11749c509272e5a28494e3311a18c67509ba44ca38b91c6ec8c424b529cd1978bc50a2e919ba4045125c8ca848cb64519ba42b4468a32c19793c2e48cc2501232d9344c19794937468c3519b784f68295a5e871cc4adbd3056997ceebe4bd3b0a197afe47c4eae4ac6950495a276f2268f57e2e6f))) (k 4 6 0xc1376fe7f0cd689b260cbd0f))
(br 70 (k 6 8 0x166a752c644a64e97a1e47d0f23c89a9d4ad11134750f16a878dea5358eac114211ed1136a1608611bc771f55e2bc7f43d56d9) (br 82 (br 96 (k 6 11 0x26c8f25c25cc225f19404de47da21ec692ac79204975a9ac5ca5268a3e21caf28c8f25e027517268a3e8ca02d908126c8f9993b49d01b98a63182f23caf47e26a7) (br 108 (k 6 11 0x4647926c3ea848ba5c688fa254de3c9192148ca1d42b310e4292e508973786faf8be2570945e3ebb2ae8b90945cd1978be87aac105134043e91f2b4654228556af) (br 104 (k 6 13 0x4a54911e2855e4d837a14a15989526d5626c9521572750558b6af1bc5f47d0e518879bca116d0a2bc4f3746f43d1f4a86f479ac4a884a05195093325327478a11650aa7) (br 92 (k 6 13 0x5aa6c9710e3d92e5189e2f9191dd1e8fa1e6b0a14056a11e519370199901a0a9294913849d425cde12f2f45c9b27abe2f9238faec8788f47d0f5a92e9d) (k 7 13 0x97a3e18d138b8a65a88aa14952048f53977191d41432f2bc4096672a4941948a1514cd8c91911758e72813349cc9ce20de3ea8281348ad1ac5251997a3e87a84f30111f4392e478a6a3a6ea04792567d538b0caca68a64dc4cb093638b74ea2cc9b2557709))))) (k 6 13 0x10933426639a1c81509134d93a24ea1304b54249db79fc2936d1545a9a626a29139d8fa848d166cbc509b2143151eda25a8852d48160abc80a6f0f)))))))))
(br 110 (k 7 14 0x8facca70a78487d4ce2666a8c294d91e49d479a2c317a711ec852ac17b095652294a3225eb0aae8ac255949d1368909565494850150ab42949d6ca8a4dd1f84a0228d1d203274ceae10e39c256349e5e66adc80a1a8c8bd85191c254119b194066e2cd2730e3f1b) (br 104 (k 7 12 0x48a1ed50b28cb051b2b65386ac066e18729364c98f8c12dcd595c9c1aa47a5ec39589a8f232b0e3f6308ca3ec1ab95b4f5375251fa68a4a532b47d196aa371d2366a81ce6e91d253d1772f8f82b69294a6a9ba7b2f153a4a3ed595c248f91fa48bb09e8a976a3146859788aa5a9fa3e97d25010b1a4a5309465aa25361535194bd8313) (k 7 14 0x4a64e89b046a849d2f47d4248c255a4a45891661b648d96ec9868d94bc4bd46569ab138cacc23c898ee912c5863d9765595348cab28c15ea323cbb8b96b135091730c61b0449ccda994691857c5e26a14d84d9cca314d15f1747d2f519371315e5eb0d4e505591f55d29c9126c504a74654296a3ecd12750922af25e56c4c2b4f26c9aa55b0c48ad56701))))
(br 97
(br 101
(br 135
(br 128
(br 91 (k 6 12 0x528e26899a54da46751f5e4514ce56bdddc54d348f91e95c8c0e77368c4364d1b9da661cdab4cd2346e86b314f4f4654ad3a6c95a6899add) (br 83 (k 5 9 0x13a569a25e89d2bd4a890cd4494ac11ba25d823569a990cf3294d3993a24e36a9) (br 139 (k 6 11 0x257675542cd0c4d91c6e9f44cd21ac9435053d4851ba7a4e8f25e93a42a0a6a9f0a952a6aaf24ecf) (br 147 (k 5 10 0x5ad9d2b2cc732c259eae97a5c59891d9d4f4ad2e7f16691abcb091ea7a3e9f141948e6559aacf) (k 7 15 0x41d5c3091b153673388e9f13a6aabcb3aba39a3c57ddc50d4d4bf2e4af1e25f2bd18cbd0d4f2771f11d3ebd94360d7b5992b2cf8e086518e72b08e9f5ecb3db89353ca548f4e33a5363ebccad7b2ceee26b452959f25691b0b9562d815dc44b0b6d334aea835913d504c2b2d3ece97)))))
(br 110 (k 6 14 0x32464a535108f544c294a6428d512948964895c25514c9c44a52b388c2d913e09f59cb39bca52b23647cf515429b223f2966b4455d3b5454553cb5c7d2b949b2c115a688a2ca46ca765721) (br 104 (k 6 11 0x5ad670cf48d3e238c7575dcb5c9cb712729d5639ade55c8f2dca7949aa5ccac67a2a33d773048dace3f37) (br 155 (k 5 8 0x5451309364b92a2c9304849926c8d933d4da09832b) (br 158 (k 4 7 0x2e6121854964d845cd05510abac3298faa2c1) (br 86 (k 3 4 0xa916695b04b9) (k 6 15 0xa18e2d92ae2394e5b9090af64a123394e5bc8581506574929e59ec24daee53c60aef61aba4e5b88489d6354d2f52d59e425368260a5ca0a132745c4b49d9094da0ade56b9)))))))
(br 147
(br 87 (k 6 9 0x648fb3d2b49b9aa89b445dd4a5559e27a8f6098f68c949569f9188325d2359c045ad3b5993e58e571f177216725153d58ec291a5e4869b0d) (br 103 (br 104 (k 4 6 0x6095267152730a91d6b225a6a7f) (br 132 (k 2 2 0x374d9) (k 6 15 0x971455452d4bd398092a9ea6e95a3e86b04a0844a5c6b2cca727c9b1fc8d80aa4294b3354b52a60248e1a22680a56a52cdbad9))) (br 139 (k 5 9 0x12b44d732424050d4ad134ba3c47adc4052e86a272f113434ce077238faa7c05134352e9f) (br 91 (k 7 12 0x5291e13e7f19e465996723d3d26c91ab74f4bc04b387fbf91e5b53e53c341324a95a772ccfea78d116c974fa1b370a7ace86a6e973f8b1a5d1f2b07f2cca0cac9f4b895a5c662364ba8ab363c3b27e6e0769bd9cb71f) (k 7 13 0x193adb56b1a368990e972c68da0c9d8568dcdc649ba5b08547a3e0ba9a89664cdc5991c23c9f53eb24066a64aacfe304a9085559fd1b27901324a92d93711c1f2ac44a0289a1aada7c5593c8f53cce17d12d6b326be7f3568d8e63fb1e59a571f2368f20289cbd2ea7)))))
(br 143
(br 141 (k 6 12 0x30ecdabe9bb26d1d9c4baccbe99a1924d14a64e14abedd2e27aa7b0a97b3941344c19b98359c070dc4f1fd4e4d50e9f04396d3725d3ec7966cf06526d2e9b85c89a9ba5c4b9fd3e2df3725d66b7) (br 171 (br 81 (k 6 15 0x970a93368a336129088e203450b509484b94b92343a7c42abc4f901a2a43b702d92e5711c874f95e4f18ca1a9c2eeb7a3cb93552e354b64aebf17) (k 7 14 0x13eb3a569713e8b9354f4a2a7cb559d2b4ba5a09f4b8de95f0e42430d927b452753e22e4313d8b92db72429f4be4ca2a424ac2a6cecf13caf0ca485729f4bd8c2b90e325190ca6a973094852d4b896a5d21db8c6505354852d3562e5b16e48cc12de9b8ca2dd0948572974f89e958c67f)) (k 5 12 0x4ba7c634ad7713745e265baee16f012a541305293268a346122de42485b75452d5dcb718ec6af)))
(br 139 (br 141 (k 5 12 0xaf89cd3d2eb789721e5e4782d26d3e678973756f014dc60992306726c99f0d) (k 7 15 0x1014accf0a296462daf56c86c99468f8c8b793e67cd53b4f52f13a6a84364ca347a873980a5a27284cbd1d4b62630447a870195a5c4ed2b8092d868358d13048928d1f194ac1f53a9089728c83479ab01ababc86a324191e23d37539194359e3046099f19137689832b183014355e19e89a1a95aac5b13f5f4dd4733)) (br 91 (k 7 13 0x10d20c8ca1a7f30e418bde1d672cc6f20e66734ac324d946dba2369f8ca57372322948db766e95d5c53e0286a329b891c053726f192f72bab853d3db3af7014acc5b464fc6543b1a5c4fa6e50d379589748e024de1aaf) (br 155 (k 6 13 0x7725ca367c6316d872cd2b5ed0d46430425b44fe1fc372d8d1424c146499982becad5e13f335192e1463f9ad3325c8f50cb3cacddab8a196625f271937636cf) (k 7 15 0x10d97abd1b21a9f05ef2e4ad4fb1cbd5e53e369704b515b1abc4357b57ccd1b9781828acaec6a7abd1b4bddc404ee4b8fa5cd134788f9592b08f404974f88dc671e31a7abd9ba28caaabc9795d3d9f57101abd9c4b859cbd2b55d5e1bb4f43636a7)))))))
(br 110
(k 7 15 0x14e4a976d111f529625e8bb2928fc6c9223e91234952f4ba294bd388d1428bb2caa4c6ec225d331fd3f2ec4588bc791f9fa2f1bab8d94044dd0d4d5b242a3f1ba68bb26e4b94e8bc6e868f0d1a189bd0c4719c9721db22d8d14250a22695b65012c49b29d7a08e3390ed91b2848f258af44bc7c5ea9e36a32365ea3e23693c7c772f60246cbb25e8da148d9dc4263694c7da21768793a489471f2f562ad)
(br 104
(br 106 (br 145 (k 4 7 0x25680a3e33d5c9fa668dcdd27) (br 172 (k 4 7 0x1214349b90a2dd24770a94a9165187d48abd2d) (br 181 (k 7 14 0x86a7b4f44d274248d91f4052b4864eb1a12899bc24296a4fa162496dc484ca4de3a80c1950906749f1e6f34b429485493a122cf4f15f27425133789c2ce3e96891578e449cde29c3e29c779b87a8788e288b63c9064b) (k 6 12 0x12755ca1ac2d0b1365286b0b437725b712e31d21253d1342484a9a6f34909dc8a9427422123786f139a7125251f27a6f4b6e24252f4748fa5a6f1c8af16c830f241e85891a4a69bc977d)))) (br 141 (k 5 7 0xd94b43b9666c94f19434ab94ea7a6ab18a54d64f1f) (br 96 (k 6 15 0x252a68f254ad2accb55708f2ec9528c9b19451cde5694a324a62686b649b8a786abc44d1d94a6e4fd2149e1b1f) (k 6 13 0x4dc6715e87a9c44d414051f2b287d0e6e47d2d4661a47d379487755929426c2ad26eb0853a8e5255d5c87a1a949564254f49d1f2f))))
(br 89 (k 5 9 0x90b64b10af23e5ec9d595688fc9d1f0142449d4b56848aa501579ab13) (br 132 (k 0 0 0x0) (br 108 (k 0 0 0x0) (k 7 15 0x252a0a728cb04a4ac48fa1e938c15797a8d8ee6a8bd22e4fc7c114b14695647caf49d224fa0cb78bba5a4f1311b28cb6224a95797aa7073449432a5224dd1f8d88921ca95d9dd5a25a8f97a2ec913bab51e18251abc770d22ee3e11289ab23caeca9244ee24e912a55ead4a8bd35477066d5d2743e561da2e4f87f3bab53701)))))))
(br 101
(br 135
(br 128
(br 102 (k 6 11 0x8baac9491254a9c9492955abc4093a49d2d48d214a4a755a7c3465245cd13c8e225d232cd722b58928b4d5552950552b72522a682bd15e53a52d5) (br 92 (br 87 (k 4 10 0x123304d55352d2b49927c9d246b7) (k 7 15 0x1bca12ac399ec810a38b96a379175588348d7945cf640a5c1f49e518a0a2e5aa952e9313a2b4278ee40a952e992daa6830d3d174bb5453d2ebd12e25cc14c97a7f0a1d6c529376924d0a2169a4e952288fe4ac4f53c36506a6927174b87d264d1598b391adc4e9463171722f4f4b945549234ce4e9f)) (k 7 15 0x9712eb70b7549414b949b7859a66b716142a9c5396a979d855a533bc088bd14cf22e91a5eee214b510a60a9c9727ca4d16da516c6182a727c9716a51982c09414bd16b250d734ccb4a2f45a7a9455e52a2ac2559293655b2e659d845548f3b94e67dacb9a4757529ab271564cd6e4a561a79aab68a7cac6328ec62c34fac8970e641b6e59aa451e055da29632c6834cc67acc94a5a9ec8e4eaf)))
(br 110
(br 102 (k 3 7 0x5b92e4fa3f29484c1) (k 7 15 0x2248528da2475b23451790a94938d94a66e9ea6c99a3aa6951a28b32c2c912f4cd6353ce625c93294aa4dadcbd9e8b9946c9cdd33475234869223b37a1850af4ad1664fade3e27ac0a42949a22cd339b9214a5022a94a28536b709b2955a5b966cf2f65709))
(br 155
(br 143 (k 6 13 0x17f29d472837b56ec2d98adc24c1a68a3ced778dacc830b3849a2649b294e0c2a33b2bc9b4f860aa33b2bd6743) (br 153 (k 3 5 0xa0a2a60dad4d) (br 81 (k 3 4 0x33d2952455f2709) (k 6 15 0x1094a5494554d2ce5bcaf5152dc1a0c33d454b515282276852754a5c99a57e4dc328b73306c20d1506bb093354597a9ab3))))
(br 158 (k 6 14 0x4cc5152b508e24af222cd4316e598b3ad99e606d32b15747e765a55b97d76c309544678b4ab76195d040ad84ab32b2e6c24ae82b8ca4127a0a94bd8f992a8b04a1aae9390925f292e52735656d1) (br 104 (k 6 14 0xb0a36b319e2cccf5baaf430a54f9662399e53a8ca3c8c156afaba2e9391a49d32648fe4556956d232cc599fd6e539aa29299c25433559f2b) (br 161 (k 6 9 0x282ae8b78494e9f32ed3a8ec394eb318c58535206122bc91ad30933455d2e5796eb99096118759f0ab4dbccfa09832b) (br 164 (k 6 10 0x1451b31d2d6a096ab927691c24424b9a28a7dada753484a9f5729e422baa7ddc671dca755ec25852929e832b) (br 170 (k 6 12 0x14297d154d90cac4ae13412a424659cad2f45e42ac92ba0a2ab92569094124299a832b5cca4504b09aaa195972d9) (k 7 15 0xa2a3f0956551504c1256a091f60941242a094584cac59b474f50d844d54da796a84a824d95a42541b09292c2a2a6b09161a2a5ab4ab25aa9f212c25ed054d282a6e445867696a8299a9b8516b5f53b4bd4d2d6423068284db656b9)))))))))
(br 103
(br 147
(br 128 (k 7 13 0x1fc8f2ac29573b3a2e4d9cc58e56bdaced993e2ad0d8b9634bf46832aeb595b53e724e52195a5a2c2a55ad59a08a72d4238f67d9a83357c971a2832be5343d4c112b53454a5392f57acc516c216ac2d4d639c91753cd19785796d7329ec2d7ed7130b52ae6a9ea7323) (br 134 (k 6 12 0xa72d54a4089b6cce46cd85590c12668b94e9b14f619cb244f6a2d113d585514bda25395199ca4364c99996a4cda321) (br 143 (k 5 11 0x5f4c90d92d4e73714c57ebc56a5c6491b2ee6eb30b5a9b46831615467a9aa43632eaa6a1313) (k 7 13 0x10659a670921254d052913d849092c2d9a09412b59d5456194cdd21161a0a72213615bcd5b1b262c2d942521242aace4578ce233264b8cc2f8f64b8ce3f90e53a989ec24c1484b5d04504d9486ab399983f97709294871aaaf59cac68951586524f49ed86126a860ca4d126a9ec265e2ab29516ea27b0913d84d85453069a142a8ac253d92949833d2b464a8b553667313))))
(br 137
(br 177 (k 4 5 0x17729e9765c4bd9cc3aeeb395f1f) (br 153 (br 139 (k 4 6 0x5448ca84a8b24d921ac114d9b9566aaded1) (k 6 15 0x1434f54f535a23447540885232ad2aaa7ab3393557f50d4d5094da889f4ad83371b79b96bc3859af7373052bbb857b6f37afa9c0ff37a1ad76710e4f8bbb38af27d4f2f)) (k 7 15 0x1be9e0fe439b2a18496a608a6cb50968cdc9ba9e39b0e9708ccde72a784ba855543656a9a5b17142808a14056a2be91aa7512044bede33a8612143a8cdc9bc55a225b5305e68b61355555366f6f59c5554d9baa72b155b7acf2f50e2e4be3ebb)))
(br 132
(br 143 (k 5 10 0x46c8de1c9748c25f0eb396f632a6918a2a526aa6ea9575468dd5c20d2314242a8eaeaf) (br 149 (k 6 13 0x2cc5cc635555ea9d5c0aba84d191966af9be4c509a29093748726a9a8cabdec8b936bb145b58b7d5c4a5199bdada24dd571499c89ccded6a1c8939a0a4333043a8e9f63) (k 7 13 0x1238d92eb791b285415466628c9721eaf370b39ecbc9991b4cc9754e6f4f0a0abf1b9ba3a2ee4697a434917b2734f5dd538d93725d53b7848edf37579395ae661535091f37af850abc4cf1ebdd3eae55ca123c99976b39794f4cc7314235abcaba5c4de6697aee2f19)))
(br 142 (k 7 12 0x1170a2d05596c9a299a533728aa0a66455451a333a7a2f2b133306726c9a24a4c1252acd04d19ba430d0b53454f5445195e5da5717ab8a0aa3392a2aed0c21caf9bd5c6355e4d93f5f2734f99c64176d12c260a52a0d16ae516c71f) (br 77 (k 6 9 0x106971cc3ea8c55e2ebb26eb3abea7ccc9b917ababe4ad334dd874069e24651d163eaf02de569ea3eafa7ab363) (br 172 (k 5 10 0x55d875ed514cd394f53740450d8b59eae99a362c2a0cacdd14319256c19b90f45) (br 177 (k 5 11 0x4a6ae5bcad3d051a674f5dd6755e566ea1b45080d74aeace5b90f4fa29a31f) (br 162 (br 67 (k 4 7 0x99abc276326ea1ad921a2ee3ec123701) (br 62 (k 5 8 0x16195d242853558657395049eca445d575797645e3701) (k 7 15 0xb30a7c5eae9ba8d3310651aee0eaa348c6e97097258bebb12e2573747d6a2e69190c5b61d935ecc228cb3a0886aaea98b68328d438b94e287175d89ba9f194a45554d9ba9f2b99abc21b178dade4dd0d47ca7578a0c65353766673))) (k 5 8 0x1579c8b6bdcad1f1462d8e69ba7ac3c54509669b8fb33)))))))))
(br 139
(br 141
(k 7 14 0x9797c24c13444852f0a397afec7adf3b13ba9ae74f528afa5e972dd722ac4ee9eafa5e97354bd2b69f2dd9a283532837393c049992f37053c04a914eb4b44c952839946a72ecd9325826e96f4bd2f0d)
(br 147
(k 7 14 0x479cd335144b8733543743f39926b727cafb989fa98af5dcc199c04af9765b92ea79411828aa9b3364cbb9828adcd5f2b13e5b956272a8abea6294c1376e6544c11a34d376670d0b53652e4f95edeb5e09b586725ca12689b2a54b70a57c55d674d5555465eafa5eee156b09ab09304d1a6901425bb13)
(br 153
(k 7 14 0x1cca33546a97c3987317cceab946bfa3c51cbc6bcde4d8b69babe8986f57d2621c60c4c89ced469f1093353bb788c9773b2e5454265e3393eb71394be02a89a29099226e6f6349e9a289c24216023461b6915755abe37a6e56e4c546325693768a1a13dacadeafd15574ee0377529454ec9c97268c4c89cf53714580a832b28e4fafa5b94b0da690d23c44d429b9454751e86aac9f27a86b25823062aaf)
(br 93
(br 183 (k 6 12 0xa324cdea52f4d508fa94bd89cbcb3a26afa6e44f169f0a3528de4f9aa8723c12ea5356263195335506af126b7) (k 7 14 0xb59ab1f5fc233134bcbc2339f5fd1fa9b065352d4e62643a7c5291a86a026a91fa9b463054d35626af2dc57a764eccd08fbbd1515a18af50c378b6cda7cc647d7f57d3b2989721c8f2dd2627d462bf435fd67c192d25e57b5f3989d5c22697324d58fafe47d3e5b9135789723abba271f23caf16c9cd7ca1e6eaf930abc4d43979a350d098f99f60ca347c50f175721c9b4f9575796f87))
(br 87
(br 189 (k 6 9 0x426ae9691f908c1b468328eeea52aa2963e8692f69226958d93461b4d1564f90d64a5a908c94863ec1) (br 195 (k 5 8 0x1ab5292e60c4d532268f982a6a8c9b89cb5769156c189913a98c1535476f) (br 201 (k 6 14 0x13747ca6c4d515cd5323a9d8a5a29a24e51f89b06b991d44c2ad8345534c6a98558de53cad1f51d5c14689a3f575295754d2ea6c24436a24dd3d9ca832d2df15) (k 7 15 0x1ab4b484a5a306428a896a73693045ad36264653743515d9b067323eaa9a2356028692b53c9cc050db990dedb46831395ad135350d47ce75305593301364c93454ac2982a6a5a90a2aa31458fa1a48490f0d15a18e1a2b433190946501436e625bc3899134aea622b4328b13d58418de55b42a514a6a9577714a6690d55b054d4554757))))
(br 75 (br 137 (k 5 13 0x10ab0a94bd2ae5e4bca34796151460af4aba79194fa3b3905b28e5e286568fc244be732d) (br 169 (k 4 6 0x90a5b1f23c9ca5a95d7d6f) (br 193 (k 5 11 0x1ab33e9de4c14247ab71940484a3b1fe188fd3d594753bbda0c532b68fa02a3) (k 7 15 0x4263e47d6f2fe2c2e51d4263eaf93e875dd3b08090c931bc218df77e1b5646501518a34548ed3c3754b8b26c1aca39cb268aa42b94244da123304b1ec33e1946834799316ca353d3e4ad21af909505514863f43)))) (k 4 8 0x2f486a024ee868f9836bcaba78ab89a7d15)))))))
(br 143
(br 91
(br 89 (k 5 9 0xcd344ceb7cdc7f0ce2127f51468b666f272126688d9f44514d930fe6ca430993a5d23) (k 7 15 0x24f2b63c95b1faf70c29e68c6cbbb388ec7e6c424b58d83f97693c255d2d6c60d523d762d8e63f95e93d8e562c653d63aba5c7f49cb1abd3e8304358d57579765a55b04e362c72f60c3355e5743084a87574b897375938d8971ee4e9316384895d5e8a5145bd932ee1241a7d2d58d5f23))
(br 87 (br 106 (k 5 7 0x4ad6b51c39aa61988712d06970ba64a8e3253793acc96ac723) (br 79 (k 5 9 0x12325d372ccc149ca7a4e504c22748725cbb49e124dd4721c814352149da2a5) (br 76 (k 6 11 0x1130a3a98a34aef7572aecda46c3a6f6f2ae90953a3d8c59c9c424e25091293ad41f4e62189e55c7354d2395a5c50d3729d474bc31d5e8a5be1290a4ec9) (br 70 (k 2 3 0x7d2d4a7) (k 7 14 0x12730428d23a992328e562d52359906a50a7958a584a4ed1af659893adf532cc667503e90aa12d4835298c4b896cdede0ae86a96ae25ec66f0bb44d7bab897b7ac6424a793884a26bdd5d6f58d27649ec48c8328c90d4eaec392151ec620d1393819c57aba4e9b94ea5318a9a8ec3a5d2729f46083a9a26518a3c9a944b94f6914ac1bda049382d9465dd5d6321327a9b4654c8344ca3bd9272ed6687))))) (br 79 (k 7 13 0x29eae9f45da4e9b89b9aa6489926a708349c25230b61a289a9f5721d4751947b18a7d05090faaea131b4b89b8b66725e4e13693d049397b09182a75da9453cbbab8b9b78feb18ab92f092e546167092e636304dd46e4ec9) (k 7 11 0x11d1926ac4c2139353d26a197b8991d44d77571aa15f18d7b534aeae64a8c5e99212f5312e930de9bacd4a2cc9328cd54382d92f534d849a8659a94d566c6c9b8662d92e3253713c7f25d6617d63ebf53354e6344d53254d4262613615a275f25d1b2264b9cd2727))))
(br 147
(br 91 (br 149 (k 6 10 0x9316699cdc5b2ce8315b514e65d92e68f5e8f1764dc9720cff6f2824e66630eb3ead6b5ed3359d3c99ae6af) (k 7 14 0x4196699c24a910659a46a2ca44db24b396715f7315eab3b9066345926c689369eb757753e66498bbab627d8d2e56c94d3d3d28eada9e9ea7c9ed9e462467f1063f91e7325d67011662cebac388fb585993e91d1d294ed3d688a2e65575b5a32db8b1933d2a29ea8b67998a52bc5926d6a53c34948d1366a29c90964c873348f1674f27cab88f5bed7332a294c8dbb37)) (br 79 (k 5 9 0x7d344c9294aba12a2a66529931314b012a649a6640456406f68d913435375d8b6a7) (br 87 (br 100 (k 5 9 0x9ca84b934515484c11a2346463662a60c4c584d15994a5858290a470d) (k 7 14 0x212478c19ba7aa110e832d4509064389ba862694b444a4c15a94550c0440542689530d0c1c7aa6365614e541424b51f656344c6ad61a304972732380aac95a6e8688a40537a096a53a345687b21c971a3134050d5096a5cd5348d331091df1ea9c4c584528ee63c7af7010ae53626dd8570b8ee4bcad56991664ba46b9ada5351589a9e4549cc366e9e88ac84d1426560b52592eb30c64e4ee59c8e02d5)) (k 7 15 0x1cc63147175566a992b3182a2aae43642534d5998b64cd132ccd5324ff5f22637612304c7b5ecda6e7346c5a90a5b25d4a1326a9ccbb2ad0e8f2661395ad9f39b575324da32733395a7a4554d898c1376034f30abb8732ac5b25cbb899336e9134ce1b2f))))
(br 91
(br 163 (k 5 9 0x11b16c8f27c669fc972ec95af6af133a2ac61cc7f25caf4ae9f2f) (br 167 (k 6 15 0x334fe39c640c9344ce41c6d664f83facc8348d33b791bbd8835eeaf3707352c04ab9a32b01569395a7a8cae4a5336c691a369ba5c919019993eabaf661d2355d7b95891cae6eaf) (br 171 (k 6 12 0x1331764be7d7f5bc7f11520e324553ebda56af15ebda1c29cec4ad5e8d891ac6af246dfa5cbb41857c8c6648d09218bb298465013352f635ccbb4993b426672f) (br 87 (k 6 11 0x68c2db7761d4a8ae3cb9a46c3a7ca1ae68aa472b22a4b93348e5620d3f3726e99dec9da8a4e51548e5763) (k 7 14 0x2128eccc21cfe338cd5ddbc2ef3eb78166a6cce12732e4fe8f27c4548ca96764354309fb1a7719668a4aa24fc661220d4327a8cccd232568ca47630b7b0edd4552395a6e8cc244cb35772f0a521d7b3365e972125c99a5bd1e26d3e2665396b01484d9464d12669ba3268ae45055b80a329bb3459ce643a6e8cc265f1b)))))
(br 100 (k 6 11 0x27284cacb7a67492e41831320eaeb1a673d226d12929e9a2bdcdc4cd099e8aa9b6daaec6499a425a5234868b0d) (br 106 (k 6 13 0x53d73436ae9ba8eb1c8cab9764aec7150e641aae974cd7b28e44ccd4ec68c26de247471328495268a9e66b3) (br 79 (k 4 8 0x3e94280a1b57226a2a9f4725c1a2a589a1b37) (br 76 (k 7 12 0x14711f3721ca712b40a321dc8729e1a9488ca1b6f55e6e6f0a79491e4e944286c69996c44942b5157218663991360ef697232959235dd9761cee256c1a26734ba6e63ccdcaeaebd889a1a399dc3b5ee66ab) (k 7 15 0x474acbbb2ec39dc1dce6974dc4b8ee58e57575ec4050d3b876bdccc28e56bd8d142441aa4d93b868c4ccd53e8e43486cac772cc51aaf872ef7b2ee6e20c399072b68c3b1dd7b4b94ea52461bc833ba8e1dd2b2ef7b9b8b54252e5397b99886a9b771ed2317c5dd231ec5f3b876bda57474dc4ace6bda5d56811a3434ee0264195651d5cbb58e564ad0dbd8d9284bb59a1c4ed45a0a9e2ce664ec755a94e8d)))))))))))
(br 110
(br 141 (k 7 14 0x12459d854d17459956672ec710fa5ea66a32b4a7ab612250ac34915fa4c54c0ac33d136a7d066e62c6b26d5b29d791b25eace320a751942bd2dcad2ec509225254a64ace3f09109508b710a48acc8b2ee3ecd2b62ce7a212b360d239ba1a21280accbb58e3f270c59434f2cd439e8a699242d25610856cd066f1d) (br 151 (k 6 13 0x28c1a49652d3343cbe47ce7090b384a1c2ccab84a4427a94c7e1363095c2546999674f0a32ce3ecd0ad3457659a6658d3f4cd47131b2213652f4d95986cc4d0d2dd7727) (br 91 (k 7 15 0xcd294418cd519c4909924f51f849239399a852b44adb290959525218e9454d9594864e22f3747e1266d3484a9221f7321e93c8d6319aa3abe241375747d4655ca32ccfe8797666dfc8f8a526d09275b2a490d28d6324e84c8c4ae1293a1a66cceaf752ae2af274d93747c4194757849572159b6b0bbb99464ad3d23ec6212d95269b6117756496b18a325e9e2f8a547c853988ea1ed92f4854d8a92159b43) (k 5 10 0x5052b2c5014857328258a0290c7d6552426e3392e53c754647c6892e33a8e2628ca12159b43))))
(br 104
(br 137 (br 106 (k 5 9 0x23a8ccfd4b29250c545ad23a4ab32d212948b5a873759d4fac9033320327) (k 7 15 0x42566c5ace2ca3f372ac814341fc6759d665583719d1f45d764ccaf61c80a32a8cfca6d2ca5a669f8a6a88dca747d4f19c6ca3f1751d0c2ec5b94a1a9b95645ca74dd472f26e8b9514667e8a8af29d2d9989ad0c856057347eea93ad623ea32ee5e15996ae75147e9ac1)) (br 132 (k 7 11 0x97cdc56aad530b329e922b4a7509b31b29257b5426eb7a68a75fd5b525378d92126f2949cbb11b2ee6f496a8a5ac6a32ed732cd2397c7c94a6e26ca75591e1573d465214d5375254f9782d506538d659abc8547dab2b) (br 142 (br 141 (k 0 0 0x0) (k 7 15 0x4fe925d1c57516ebaca5535851f4dc9baa68fd34a0a7a90ac29496148e3ec113f53e929485dd245aca63ed528290aea545715654148686b08d914b2948541585824cd216ac345b93fce85dd5c7152f1215e8fd0eea2851f609572a3335d5ab19)) (k 7 13 0x12b3044295239a6c958b6a32cc3552f8c84295253d5d43536573312f8ca3f4b12942adea5c842b6529089bd5d4328660aad5315a60952d58cc548f8b0add211b30d47e9a14e52d35614845868290cac428d26c95f01161399771f6088fca457a3e48a56a96a88b58cb32eca093796a7b01436360d92bd670129e5f27))))
(br 128 (br 89 (k 6 13 0xa71614f636568b556e5e365ab270ad93a443664f590b722cd593a6c538b55690a565aaaf16e354a32dd1628cb7539275b450d6682cd1aa12797a86ad354a1a5e8f8cea35a8a349d4f13) (br 83 (k 7 13 0xa32d9563b94246d3f16ea32ae9e28c51c6cabbb837a2495c66da286b2cd073a18a7d0c8545906232948734e513455b46a983590decd51abc878d5458e65589ca5e47a2cab1575341c9c4fd1f5152d22e8fa7eaf4bd469395713) (br 77 (k 7 15 0xc12dc6a8d5a2830a0d235b88f93c8551abc354a3458a3354af8ba82cd2a68d9aa53e465b8c141c9c49e2e308d53ec4c5494234a9225d272dd5e3b84b4decd2bd27a093950c2159a28d5e5bd3cfa2ca49eaeb98c20e4e25e8a13498258ce48f9e44355ea915e47d76abc662ead) (br 102 (k 5 8 0x1f54645c7c771465dc4c458faa08a356a0c519061dd1689) (k 7 15 0x1768bab40ab4bd43974188e2fae609ca8656a31068ba78285473f23287ae697a5a95d166e3b850a8c8b8fabc5b95a044a95165da848747856a0e568fc9c1f421caf50ad48f87d272428beaf50c5d46284478af47d5b171423b88e2fe1d795757713))))) (br 134 (k 7 11 0x49c89a4f290b59484d976af4b67251682c10a59c9332d642a12822829b28e52a90a3578bbab2a166828d5f4515ecd60c649ca9aa08a749cb70a366977192a54249d2958893a85512722d64e872663e9169b1aa51c4c4d9165a95251abdb246c2bd4ea32dd92b3) (k 6 14 0x49cbb1519bade9fac25396221d4297850a32a7a1a9aa31525896115951850e6ec39bd5e91c64b150b5427297ccd425a84be6e4e956a184909488919489397a8fc2562ad)))))))))
  · exact (br 139
(br 97
(br 101
(br 135 (br 81 (k 4 5 0x3149d18a8c9e454a3446a1a4e94b1ce42b5) (br 53 (k 6 11 0x27b73052a9ee75959c5854d99919d1b0625e67a947b24ca7b9d2d4f14d9e94d90b46a7afe0be5ba2e5e88ceca58b723) (br 144 (k 5 12 0x1a364d6753cb3b0e679274362ca1e0c2acb935686a78d53cded7326aa6a5e49e873b16f1b12723) (k 7 15 0x1435cd4f4ed2346ca0a7694a46a6a3692d2ca2a82a7a968da5292a479f232a5e44496978329aa7a468d89b464713169775125a5d9c549162d8c12a69a26cb72a53a132949aa9d1aa5b1326aa534d3ccf452c5bc6ce62d8c1d2d1b50c6e96f3333c47a9c9f2f)))) (br 81 (k 6 11 0xa91354a4a5356968dad42644126d6a8d19e2a4635591b412365591a2348f47e67230ba2ac734e91b19) (br 141 (k 5 7 0x19c7325e484a5a3d9eb511a9790f4119e97b746791e9090f23) (k 7 15 0x8314a49936539568f0fc6a97a6088f2ad6a54b3c9988f0932f4a72acbe1f89e47a3f336e860cce3209d1ee4eb52a4a714e274875ab749789e2355f93aae9673135294a93049b316962d49d294b76e86b4bc871e6824692f15233b3c3049ba5a268f57cafa9e67a7288b746ed048d93811ab5678bd4f4792354a609bb4b1ba67ad34344c529826ecce328b))))
(br 136
(br 137 (k 5 10 0x515375448f4bc6edbc55931a2abaa8b4c5d956c71436ea322ee6f3317e919766995648eb727) (br 141 (k 7 14 0x2354d5b55d18a6094f58597b3a1c2ddba9ba1e48d3743ecec18b54dd0faca544ec9db369bd3cfe26e7f2aede2f9234dcab4799e2c2a7d74732a61eb11234dd6a2a48d55873879a6a31363656e4e515628a36989b56d374ccc529ab68a55e9c48d2dd5254d3b59d5b20e4ebf093d0569559ba5fa1e5ee6f2f) (br 157 (k 6 13 0x4dd1934c34d4d5768a55a1a9bd64a2a1a55a6eb12b251a662dc713564ebf1634cd27a0ad2b9a326e97e9b8b4d554587cbc374c156d2334e4e5192f99a9f67) (br 145 (k 6 9 0x43ca31465fab243f169b18e69a1e19d0f9988fc5aac4566650e4f5b15350e72a8a4e999464554f4ceb2bb) (k 7 14 0x43d5d54451c55390b14bef655c9c5197e9b945c58bf28d36d583f23d4328cb1cd8bf23d2f55ccc28ccf47c93cbe86b7a9ebb1465597647ade8fa5e2accf2ec4d976b128c55927465335dcbd67a1d8c9390f4dcbb2ae675311525edd2fd3799a4f5b316bd9565d93347ec643c5f60d1f27d6728e86d3)))))
(br 108
(br 94 (k 5 8 0x13d2954344c529272351e38c6c699218d9373750f2365e92a64499765394ac1) (br 82 (k 6 10 0x6e8dd9ca6423c8da18a5a469923e4e54c6c3c93a1d9724792f8dadc4f4992756aa6867aa5192755646a8c5aa329a94ba691ac1) (br 154 (k 5 11 0x37523272b091a9ea8d4d176176dd5351599a262fd1951cbc98ab6176dd99a46b729b2511ac1) (br 160 (k 6 11 0x5d4679bb610a38dd3451cbc235473949447e468aa626eadc6e841b171b468ea46eb6a98c54648da5a668f15d535099199e25e6329699a3dba99) (k 7 14 0x152b707f6293a8f28cc10b52e85d6e8dd3a91a21e7923453956dda694d56cc129add24cb7d69394843c9bb4dd08d3212b53754d2371227290c8cc133c5b67297a1ea5a128689ece509a2b742a61e9ba462247b1b5a64e4c12ddbb4dbe8dd53545424a696b21b89371a691ce5514250d515210b71d5ba46d36ca99)))))
(br 143
(k 7 15 0x51d2cc74cc2ed53b1abe89a829194148e66247434bd25136d5306962469963ad44e543a5a424d65f1925e5d93348d3b5bd6edd113518949aa92a5ea3a5afc3767222b4b49546286a9a66b7a42bb4ed6ed3)
(br 94
(br 96 (k 6 14 0x49d334ed1b19e4791b5a87a238b61c4a227ca932c8c5aa6a54cdc5d93b93a664cccb1916252ad254a322956a288b62c4a72a4cb0f12343c9358a5e89a3413f214bcb1a1a2643c8f4be669da36dd) (br 106 (k 5 13 0x895fa32879069d136b505143cb52353a91089c8d6a991229f29c4daacb9) (br 71 (k 6 10 0x24667ad4653748d1063296a5588b107273157e4688d43c6c41a6e8797e55a32132bb628932051b2f3024668631e4631f1f25) (k 7 15 0x4cd234ecfe27a9e6799c5313b3f99e7b10e2d48b2aca55fade26c8d8799e2a42d4fe8793e870cf91872a3ac5214c9232947b43ccf339212fce31b13ea794a6784ccf487ac6374318a11252ad54d43cdd235332f17e6790f2d43db4d3325))))
(br 157
(br 73 (k 5 7 0x17e4cce45f9bb2f4945497248cdd588b95166a4cadcc1) (br 45 (k 7 11 0x6797ea78cf3919e13654a954351c6c2a28cccc6d51cbc1b4c519d47251025a9a25486913a7929e91ce4a9588812669d0ed4a515379aadc46cb5375614dd628690d529379ab0443d694489b2dd433caf250444a62b548cc19c8a517c7b5dd2333cd130632d5) (br 38 (k 5 11 0x6914d5894da094a38c6c28d4aaccbd2525e38a86177594bd67a6a4ab716252b04224b9464d2d5) (br 31 (k 6 10 0xb70b74c96252c6c5f9a70d1a65fae44197ed50b91778f564b74c8993054a20cdd34cbf588832dcbf6a8b94de6a69) (br 24 (k 5 13 0xb728cc13542354111b898da72978e292a6a34cbf235193756e5a5392e5196a98269) (br 17 (k 6 10 0x4bc671c4bb1ec5597e8ca8c6ea32c1106d5038a94b14d54629499cf50d234dd5b8d337532234dd60851aac99465aa69) (br 10 (k 6 14 0x1fcbb1ec97a325fa8c8cb042ed06d5141234a5534718d8a39c8a397a4a27a90c6c699bb39243251bb2f4c85fac535234dd5b85fa8c9d2edaa3758269) (k 7 15 0xfe69a6469976b70fe97a325fa8c6ea32c11322ed06d524217f4d5048d294718d89a852ccd1a6292333d62a39c8a3978a39283767a90c6c3fa4299ce452e472514a6ecbd3211a97a870f14645afc4cb4d191165db756e19ea7c8d0f146bf465aa07d3cc3c8d3758269))))))))
(k 6 13 0x1fd4f33c50e962fd165dab6a3119a597e5dab64ccbc8f1463751545ab64d976b72326e92387b0431d658797e698c191e3c2f9464788d3750f44d8248c9b2ed5b5b8bf97e0525)))))))
(br 106
(br 101
(br 140 (k 7 13 0x9d63c468cd508f22f5325c945444da51d112773544cfc21d210742d9eafa2e8ab2253a5f4a1468af2ac8966a94a59419e927be89d1b509336ea52d3d446da4f4a3486ca52e6a92c8c448a1224990b67a2e8a14688b43c5baed7acf) (br 135 (k 6 10 0xb9b2693d2d1b0a733c9e2e8ab2e4f266d0c4856a5c88d5586b3356e57c8c9391a5596e2e8f266a7b330b53193a224a72d51aa3) (br 145 (k 5 9 0x26c3588d52e2666abc5b9064fc6c5a86355b1c579134c97246aec319362bcbb2d51aa3) (br 90 (k 7 15 0x2368344c5caac4a54a44c872ae7e14697cd5272359f4b1322c8f284935949739b2265752726c8da5e4422499c4a125c8cf29697870991e5394259e09ba5943392e54b7d127139432da220fcaf1ec6f0e2cfa5dcc4d96f6927e89a864fca5a5d7c4ce5e9e94741) (k 5 9 0x4c9128d1bc41aa699a6c294bd596528493214ab718ca35c89916e792e54341)))))
(br 137 (k 7 14 0x9dcd5234dc9ad2ca5a469dd0c58d094fcf6459339d8b9abd652de9fac23ccee971923ebe8eeaf94ab4a768893549c44b0a329a28d91888a76b59b852abe8d27645cd5275f8a5aa666ac2a1a5f3b11a5f8de67abd1124667982bd8caec5ea2229691cd4a5e5ca5ad291e2499d7cb09a34349d1a2fd6950c35c8c9aa87373189199f732466788f4715e5e9ae32ab) (br 141 (br 93 (k 5 8 0x16e37a0c5baac55d2d371ad1057a88ad488a4ebf) (k 7 13 0x444449a2a196a4ca343191b270bd20d222873320d4268adc4e4790832da8a890ae41e0499508bf234a1246ab24eb528693d2c449328496f372524cd057a2d44867e6797e5b264671fe7608dbdada93afcb1336229b0fe5a84c907235f54750a2214288afcb546866a848d31c4ce762362215c8b508f6bf17eb54d97520ca112988a13330fe53a66db8b920ced6ea3)) (br 93 (br 153 (k 6 14 0x60a7b1948cab046535c39563fa8d7eb7a7e464b797cec465239dabc424b95a923306324852f21c6f5fc7c9ba46a0a3311) (k 7 14 0x12f48497b265b8a533cc14fe3255a0c428d2bea225bd4c41a7e4d6962e6829b844a9440912cf4fcc18c956464abdb8ab4ca8c9388da899a5b89ca42832fd4f4fc9fa66764645b1946f264ab2355e26426c9d66a34ab5e8a318e5aac4bf17ecd0992bd1aafa3228d3637d2e3e2333f19b512731549e232326e8ca4e14b8f97a88a7683222b514666a34ab4c64743)) (br 77 (k 7 15 0x444e7274eca3a2a3693fdf891264d62dd9e2de66af28e99b1c57a2226f394242be3e58d6d678ff3fb587f19a86cfd214f676426b642447d7f9ca2a2bcb733c7f9fdaf3e23e50a76bf23c5a9fc4453b5f99a589755b96b3f0bbc7d379ca7eafbd8b12d4b7c389dae688afcc12c4aead44b182b799867afc57b34a52d452b04b117e7ba585f95c7b264a53058ea3) (br 85 (k 6 12 0x7331c2fd5e50a762c4cd2fd3d4846b9395ba198c0e68e2bcd61acc7190a349caf5f8912257a5aa3428e728c92942522146a13c8d61cca31ad72242af445a2b7) (k 7 13 0x23e9bce51515d4dd4d54e3e88ccd0f17e57ae62331f2dcaf41b362e77b2db431198fa0e7e63a1e7b306b397f47e6690a864f5213361e43573335219fcec8aa1250cb787b0ebda6663d6c5093d3349d8c8535631ee3e9d94257afcc123e57ad51b4b)))))))
(br 103
(br 137
(k 7 12 0x1565e846952ab57a642c6ab93a7f11304538f6c4aa60b629696ab29691a044692fb7ca491c355e374af39b2c9b9234dd1926f2f5353246545247278889ba8582294a11325094ab521b2365aec48c9fa8a93c445fb05767f23291a6e48d379f9234dd5b578559433726ebf48ec62429ccdc90c66de0a52c559b699a9ece45b4a79cd344dcab579b28fd0c469425ab2e96a3)
(br 101
(br 145 (k 6 12 0x87d954d54c9f2365d92723cbb1565d93f1b54e9652cbb43ece52eb26b29646d4b338d95d93d5648d879e4505591c49ec35299f8ab234b58da1ea313e2eca349ea721) (br 141 (k 5 10 0xa591aa943cbd304b512f6ea82a58a7530a0e3e7aa58ab54c9f90d0c55a1e18a5b4856aa3) (br 157 (k 6 12 0x2bd3f1030f1769309e87a7e57dcca295e5dd0c43e8aa318343d06299455195cc1ae76f0bb409475321e5794d4652151aac87aa65a9bb0d) (k 7 13 0x22cbb25290897a354dd1a3ea30af43c93408e6295355191e6cc9b53edf83097dac9328e521cc9329aa355dcc5788f9e4a6cbca3486c249cabbe8ab4797953521a285e54da5d15394853f94d0c2ac3324c9b64d46b9b0652ca125255b74b0a62a2c3d41a1d6c5da8293883116b52ad3f14249866bb16a559cca6a8e9753))))
(br 141 (br 81 (k 7 13 0x26c26c83a11b49c952c511a9911a162b2b14b75588d1365496ea55fa142b89b1b4c52dd6216e84b146d4686d1f532a114d5f55d1f4cd508a7ac2209a2c52ed431a2b75596d1fcb7104288ba86b157e434c51746d50d5d5ac445a9425f91ad9) (br 93 (k 6 11 0x16eab4dc6c932236da136995b87f29e55ad4d956e4f2314c6c8b55e9cc509b248c535ea7753222284d94a4bdba87314d321a33752f1743) (k 7 13 0x992dc851ac6090a7f1111424fa14fe5326e1fc6b8786090a7f5f90c8898c2de462e8a6a1aa64c8478ee19d0c5348cceab11a28486314672d4b755885444b75cc5b982588cd88a6cd9318c117b43d2162aaca65b0dd5e891b06bf8885ba14992d45b97ed9559cc3f8c6444e62866714c5896e6896a6c9cc628a65b559ec2acb5a1866c44d9318bf3045aaace68b))) (br 93 (k 7 13 0x9905ec650637a9613288a0c90939a5a8d6a6e841a5ea34457e8113149e825f8b76e95350e32a5aacc1b4690a96486c6a1aa73717e58d5349d6a6ea6f0d282a6a4a8885069ab71195ea83393052547ea658d27446524fca8a6b639b90958c5067f114961b23) (k 7 13 0x1112dca9a8692a230f066a42af5bd8d4b0d9216722de232723c9b91e8695326d3b9c855ce49b66d5b84a424ed25305112d64da82cdaf73750cb6a824dd4c245114db36a0ca67e4352954e1e14357a3f2954e96a3)))))
(br 91
(br 105
(br 110
(k 7 14 0x28a84a434d5d42ad7b4c9425889d434ab264bd9dce45899a5fc4451483436722f4a1a995365daca797e8cac220e7688d8c335594853d2fe9a32ec219645a7d5350672889633305fccd0943d21a68ab4a67228623230cd2c4a6a8a8ae5cca24258d3c82334a648453ac6c22c4952867a8cd0c999b24f4b98be779f8771958f3f93d276a29de1e59d3d335212c69e2557f1b)
(br 138 (k 7 13 0x2eccb2c2459965c8af55a6f4311a50d636b2d6559761636153cd1a1d8c4e51132d8b2094d1c525445392a4d932d5e435073b13ba0a224f91a58ccc444cbbab6e1b241c5850ac5112f5062fcd91589f26f3f2fe671b) (br 145 (br 47 (k 4 10 0xcba128fe2c6b50c9ea32cb26f3b26635aad1b) (br 61 (k 5 9 0x2c4ab254a30531ad7e4a4d99ea337523e2b0fe8f8299fc9f5ad275fd7c35996af) (br 26 (k 5 10 0x16517a94a235319a93d048da7c8dac462c990ad338d8d62bd765589327d9643) (k 7 15 0x43537306a3a861cf164c85699c6c4a9ac4990ebb12aab1264fb2c9d9535048d5583b02c6b26f4344576282b2a5258a23750b635e2c2b276b2b8e88a65338d92121d9651069b29114ed1fa086f43cbf47ea646d6246d3e13215a671b1ac4990ebb2ac4fb2c86191379fabe27e934ee9e2795e5fa3e27)))) (br 152 (br 61 (k 4 6 0x4dd3d1419e97f531073b143ba86b2ed071b) (k 7 15 0x15350d3b46c5656240a528897a9aa7b3f286b9ac6b5a765d4838de4ca9a37af2a64fd3d485439d8d61dd4354d3d6586f27c4fe663f9dd3d0a3998d6bf8d97c46d1a44535cd9434ed094d51fa091bb2911a9962271722e56234a6a94902888cb4ec58a5288c6cbe351654a48699b11364bd8d9434cd965d857a665dac4bd4d48697a66c467643)) (k 7 13 0x13da9ae6cb1652359658d0c1b327b9a6f1b03b5897e8cab290cec47d9642545a68aca428ca1f3f9d93bb9ad64eec65d49db2e9390435976838d97b24c7f2ed1f13dba94543d5eaf9074d2ea4fd5e2ed07bd2224a53747e9b93a19ec65a364867643d6f51c65956bdb373f5cd6b13f51e8763316159073b14320aea41c6cf769)))))
(br 101
(br 145 (k 6 12 0x43d4d16ca693a5d1275d85f1bc8f27e3627b411ed9b2361eb39e42a49d1ec9b24e1e43d3f46cce2e55e5db3421f1bb293f3d93e266bb49ea7211299f88f8da3e87) (br 140 (k 5 7 0x24e5d9459fd0c9fd4c39a76335216e93d27b454d42325e4f90d4b33) (br 135 (k 6 13 0x9312f484cd218b0a8b5b178398cab9cbd213354e335274314e4194aa1c6c2f5112362a4ed1108f2867a3b86f2bc8b2984641cbccd2354a142444e64ec9e57cbdbb33) (br 110 (br 141 (k 4 8 0x28699aa6a0cf4cd484398a29ce66419772f) (k 6 15 0xb9907270aaaac5bccdaca1373156b9c9c60c932fa3e4795f5f2ee5e1395649349ee65dcbd113351fa088b4fccc4f44f9993345d4c3795e4e9573b)) (k 5 10 0x8723617d151bc7b398106a54565e66ccd4357aac0e633c6caf2f846a0c63528f6b5)))))
(br 141
(br 93 (k 6 14 0xa1aac1bc7f52ad41bca1a673d1dc650cf3623847a0f5e2f53b4449ea5e90b64a1559af67d8fc3b740fe9096b65242bd282d96ac66c44b3cee9e2234f47c8c97a8737) (br 81 (k 6 13 0x8d2acbf0c19ad971fca74192f1379768d679998a48c2fa15333b0cd878c55586b3157e2a56b11099cf5624e8fa8891a4ca8427b4153c1f5593e5a89e93b415f85fa158d42646d9) (br 69 (k 6 10 0x1cc53a0c2dace9ba229dccc998de1ed7f730a51ee1f4310e3ca426693a4c8bd29d822349f52a2a9b) (br 63 (k 0 0 0x0) (br 65 (k 5 7 0x63c3597c6f0d9998d6539cc29ce69b17e2fd0f9994e5b) (k 7 14 0x55821dcd4326e665b54c4ce1e2673f53c5766619c3d37230692d93f0bc8f1bc9f63c6094a53c3d36633124d899aac332d9ac0665f1bd0f998a71dd5b0ce86919534cca70bd6f14b0f1bd36266ab0ccd66713a5091a2f5416ad290d71127e6e91a2fade37a5f7350e66375321bb112f4a109d150998890a5e94ec14d9cc398c60a74d9cc9f93ec7d0eea2e6539cc67c598a7b))))))
(br 145 (br 85 (br 146 (k 3 5 0x9dcfc88aa646a830f) (k 7 15 0x2bc54f56a3acf27283332ec51cb53655e99e2d3b126a795ead93f5d82fee66ca768d27a9dd046cd4e6654d412347b87d34b2a9a2e74da98f613f99dcd97595476ecbba0dd493a1ead9153751a2ed0f65d5b3d90fa9929c4dac57abe5197d62d5328ca991a9387a7f4312243d3f49caf28cbb66537436823750d597121a4bb28d0f49ea622a52e34309328526cdd4693f49c4c529adc3cf711)) (k 7 13 0xca8ad343651528a1f251379f847ea69bcfef6879ec87b0ebda675b2669fa1a9bcec3da824fc93d3cd11a28f1b265274b1a671fa98d14f54f9b8b49465acfd394855b49d33948dd4cd114961abb2d69dab62bef6c38af306664ce1e4853915f7b49c47a5286b05152669096add2768fa1a4ea95769b)) (k 7 14 0x22b2f12f4d5410deafa323ca35ba9898252b6452a2a4c5ba9ba33110776ea331f13a2bc6f5584f5025593aa51ed6a35ecd8b6814349d13d54942ab61dba3749c93d9793aa53063209ea354e6f3b1556ea828ca6ec3a4e234cd4dc8cc445165ed947e6743)))))
(br 94
(br 101
(br 135
(k 6 11 0x5cd0d1b26a69d3469a321a5529d09995d164cd43538f611999aa4c5559272f2460d2bed0d3b46f12b297324e5f2123429c8caad3b99b06b98ab91863a848d4993324da6cd)
(br 137
(k 6 12 0x1773f5dc112c74a53e50b748d11a2350e49c5dcfcf6b5053cfd2f4c64e0a51c90250c64c563aac47d8f232be5d8a1a96cfb1d292753148d3e31c3f27cbb9f89f2ee3ed3)
(br 151
(k 6 13 0x1564796b2ad8e23cb7330ab63a7eada4c999272716a8ca2ccb94b21d1147e66ad926bb16d4954da5d4c374b52acba22cbb4fd332ac9e66d0c2d53a5c9573b0b554af662a4f1b)
(br 102
(br 105 (k 5 15 0x1b526398ee2b8f6b790e4597c4f53c549bc4e9764dc7c0f691a751b449429f) (k 5 8 0x17254838b1d1b2ee46a1252929595052544543192663998eab))
(br 144 (k 6 14 0xdd46449e86499a6b9ab69da467b09cb4d5150c9c932713169a5f712a393d9489f91f55acd4c5a93b46da646e468cd94509ba252dd45a362246d274a1245a69f) (br 67 (br 179 (k 3 5 0x13e37b4cbb18b1b) (br 158 (k 5 8 0x8f638ce5d9169b1531ee7ea78a14f8ded32669da4b19) (br 186 (k 5 11 0x11b16d332ec8b129aaa9e92a62d354499cd44713236922c522a9aa5271) (br 193 (k 4 10 0xa791f31547a5ce57f2776122b112972518b1b) (br 200 (k 5 8 0x54c9aa62d35cd5b0d3466b3330aa699772309f6998b1b) (k 7 15 0x8dad45b245c32dac72378d4cca6a4a8d90469925a9ae6ad8bb91a7634cc58d8b7a7d3f99d6453d6d638da2d91b4891bc696a84a6654d7356d234ec62c6c4fa7f33acf2424a94a6b4b34d1b638b634d22d891b0aed35a8a9d6667bb12569ad698ae6ad94b2ee469d88cabf5999a37ad2a6b993f455a69891f2ee4613facd553147e66316379f)))))) (k 7 15 0xab34c69a665b0914c4b96989f5596a9d1ba559334fd1569d344993f47ea653da691a662a69196aa91ba5527292c64a7b4e7a4cc4f923a794f8fd2f3e48d1934c448b6a6d2f223748d0e63dad5231265db4f062465aaa4713148fb4eea27a8f1a74f27ece34c2d53a2da9a69d2eb26b)))))))
(br 105
(br 76 (k 7 15 0x15f1b27b2a69dafeb5cfc49876359764da77231339ba5244d8e9db744f89f448a209c5de4cda1523fa669f918b159d4b6ec6c9fa425d889c8cdd9cd0caaadab0a32ae848b743bc8c89588afb388131e2711242153444f65da768dac45d1ad3d4867e4fca22773f13f1b43e4725) (br 136 (br 56 (k 5 10 0x9f252a9a668d91b4de76bf1291128a8bea9988aa20ac463c4c8ca36cd) (br 51 (k 4 7 0x894e4593dac46b2528c952cd) (k 7 15 0x2c42253916562253232857e66a76272a6aad374a6267b0b13dace3582c9b27b5f99b1b02c9ec455899b431426c9523f07e2a6b124e8aafccd4ec93c4cf610a4956a22ac4cda18454f6b159c6b2fccd8d9248999a5893f4550f4ec9bc6c4e5634313955a6e94c4cf6530893653e2453922485589525d))) (k 7 15 0x14348cb14c422c915c9526cd344ee7f4113b22cab5c9226cd64bb10f558fe4197e4d9234f88d1125cd56b2144dda087f5d83fade1fcde87a6c588c515c8150afc87aac3642a258feb785b1fcde9f13a508febb3d8224b91b6aa150f46514428d04dd087ac4b54d9565d97e29a430bc6cdbc7f4f9ecba1ecce26c9f50443c7f4d97e4f976509ece31b)))
(br 137 (k 6 9 0x91a32bb1424586f3756a5fa6f2f1ba5088d285265ab04a998e5848cd449ac9d335d899aed17111629793f49cc53d85daa4999262d4d988a351eab) (br 85 (br 71 (k 6 11 0x112a919b1105899aa93148d0ce861525356d43356c526c439988d41c6c5da1e0b558abcbb2630f21cbf88899aa5431532703696c5335a669b3163723) (k 7 15 0x92a14639768796b0c75fe8e359767b50c6788c8c0ae7320cc74d89ba191a6281cd2287aa54310254a6c41a342e506c5428c550c22976458faa91a835977234cca1952939cc3324842a6d4313a45a1e5db145291687976a9298bda6c27c6f4dd0c429023e9625cb145d8e6a92e89b49c7b24f2f136629530f1bccf1b)) (br 73 (k 3 6 0x58c8c8d37466a853b) (br 145 (k 7 12 0x6e9fc2d4853f98ebf43c909424cd065f91a9f1212fcfec18bf998d66f0998d68f1ec99216da8727a14292a766f1828d8f6335891b9089d2859a1ad213347e23721174cd25846a6466c445494ac11ba468fe62c6d0ebb) (k 7 15 0x54c99215372742a527315436e8a9c9d435aa6e2fc9f8f70f282a597b8786f27d5b1fee6b189bdbc9fc187b5fa0c2fc8fc184ed99271986f306a6b9887a975317f273d93e7313b1edba5a87b51c9f588dd4dca5c3e4266d0d371b11a4196a4a61e6e90a4de22b98dd9d89da3e88b75370cd60c6497a3688ad48892c4e5114c4a55aa1d7733)))))))
(br 105 (br 76 (k 5 9 0x224b50491569a488f244a34a6922b69b42456add) (br 81 (k 5 11 0x6d26c890393d90f918da235123362ad10cd24cbe2249e578fe3353e8f8dc43e364da9c868dab5) (br 66 (k 5 11 0xab099a7ca78d8d65f09f24e723c9423b9a27b454194792e87ab6a1a891126691a6d) (br 51 (k 5 8 0x2ec3b1acc199a9b46c37852449766396a22a9b24da27b) (br 46 (k 5 12 0x2a46327c8d07ea1a4c4d8ee5f98e419564487716cbf20c7f469761ccbb1b4d1499227b) (k 7 15 0x1136e8da59d1315dac4d977430cd1bd366394e18d424fc6c1ce723483f8d69b3c98e4497609a9b24c6d234911e4893789c8d29b584892fc361489ca2a9b13ba2a2a9327da22450d1b448b756a7b1365d8ab21cbf0da9b0da44a7cc7244f653)))))) (k 7 14 0x6ed04af9533716a559bab4a6f3b1379dd0c6696a5f90f2658a49c4cb158e2a56d277274cd155d893a1e7b2649ba1a94aed3650d5d31d6d27f334550f51c8c6697e5a90f4a4a92d58a3053b43ca1142505ba5eca99b8a987b3536315276382358aa094287d3491c3460d744a4a946942cd2476d518dd11b553520ea7666d0ca919b275dc6c5153349d56638548de43e0c9aa72939ed6d5d93748d4713)))))))
(br 141
(br 135
(br 136
(br 106 (k 5 8 0x565551a4894a4acd14aaa83432dabe97a66acb19) (br 97 (k 7 13 0x17e97acf6d62467b14d350cbeaea6e97ab6a5aa29845594e4a94348d534bf0228781d291f32ede732da555454b63234b294649962967a1a5ca68a3256ce1374d4b4bd5892d5f56d2f48d2dd7e29ccf232b3adf3397aa434cb75892a37469ac4cb4c8996898324767548b12fd7b5d) (br 103 (k 6 12 0xb7464b1a764c54d4ed3f91a6c66d0ca19ec8b2922d71e3354d9f8b545a8caeb025499a50d3f918cdbba76464d12d65eb325ecb) (k 7 14 0x183136418f62fda6598d337c8c874bc6e9821f47b0f6d129cae952b55192f4587b699535ed652f6b2cbc97cec346b6998ff230f6a9a46979cd6665adc16aa323d6e4599663966a50b1d3d3f1ee46246cd2fd599d9379794324698a76d3132c558aacb6a9a1ec8b2ccab5face1535d534a76687b29cb314eab588b532cb34ce5ebd))))
(br 106 (k 7 13 0x51484d042cca530572d2ab284adc71282424cb30d6f7b0ccaa73b4fd4baaa42a09419ec64335435998e5f88d1fd46618cd50cc3bd8d153c9297a8d558a13445eaac6896aa332cc35bc8c8f97a658d132f4a27a66ceccb47c5baf63329) (br 148 (k 7 15 0x7f31c9dccc25e574fd966088999a9ea8ccba484694a691dc89b2cbd4c87325aa314639a2cae952668e6b3276ab24690b2c4b5462ad3b59a47a55b8c306951956659743ba12a9a7e9dc8c65a04335464595665adcc78cb3b91648e7fc1123a98d1318ee534ab9fecc918cd5b903a562ab22fa5bab252acc29566a3166c317a4ee3f532a697c4e32cf) (br 103 (br 157 (k 6 9 0x51d04408ae65c65ded568ca956b13d8cd645a8b1d0566a9adc0869b2acee1d9432e6a1aaeb75984caccc3bd9494867f23) (k 7 14 0x30d6b61c314b797ac458a87532d62129b30ccb91af458e7a9f868ad6b74665f590de619314955b8484097b91ab30909959916659569badcc597d345252d58d46204a5565862eed1aaeb1adc18c8d46556a559863f12a9d8caa953b1b145bcc55916352e9252eca96896dfd3fa9db43f858a6c71254e63389b4c92e1336354d3f1335b25c672dd5661decacd0e4741)) (k 4 7 0xc7166bdacea99fdab27654d67548e733)))))
(br 136 (br 106 (k 5 8 0x2e65f96b9bc9d4316a52aeab68ab1c4812857a66acb19) (br 103 (k 6 9 0x9398a5594337186629a2bf286dd145b6a7e5e9ba669474febb190c5a1a32137a2a72aeac76b93a5f2d) (br 97 (k 7 13 0x56d5759d47272a6a62dd08f2fe9a86a8abd8d16294d4c539514d1a1a4f370a3a5eb53764ebd8a9698b5628c534ca919ca323d7e50d454dd4db0d54344d3586de4ed6b9b9572aea2ccd5b54d7e54e4e2736d6957b3152797cb425c5da64a92aefe25d274f97e5b4bd3752d4ce5f19) (k 6 12 0x53a356b1ec2ecb32aa6ecfcbf1be76b113f46677532941ec6d3349769a8e5552d284bf49d66a991f4dd4722ccb54d7a9f18a939765ad335ecbca3a6e9794317ec52a49f8de65e8eb5b4d62ab)))) (br 106 (br 151 (k 6 15 0x4e6da5e8b4b26bb94a6099f6b2b3339e855d675ccbd99ad684d65654e62b1903195637cccc6ad2bb99e60dacc38cd549513d4563327) (k 4 5 0x296b98ab5cd7f272ae5168f19)) (k 6 9 0xbb19b532fa66daca6a7a6e8c550e764eccd5ea93470cb9392d6294b376871f18a30d6b5f96b18ac36e8ac9a2a5176bd4a63230cd124f6b3165a5ee6f2f))))
(br 137
(br 106
(br 154
(br 85 (br 49 (br 159 (k 2 2 0x2853b) (k 6 15 0x456d667aee33ec6a9a5e99c3d7319f192ba8aa5f2314d4c4c387d7c2cd3133d7e8789315c6b91c9c588c32b8d65399f37)) (k 6 12 0xa5a6e4e56b576468adf49b97c9ba2a8b266a11329e93a2d499275a25c8895e9335ad43195345f8ca1dc411947d4c89a1dc93445a216a7328c9daed122ccbd2fd428d)) (br 135 (k 7 13 0x50a3ecf54c870cf3d8b635a4c5c96a5f99e9188d2fd273b4bc146cf21c933d8b63594d9da5eb314d9da5e8b068ac28d55519194bf2d67622a9d24cb92cca75e87b8fb0c5794a48c5194a48b3d6a1243120491468cf28d42cb) (k 7 15 0x4e5214fd4b32e30ee652d27245a28d2966f12f2f89251ece45a769e85dc9d2f4fe464249fc8ebe17a88aed6b22d3b9b8344e3754e696b516651851ad6464f4b39ba84a59762ecbe176b54ccc39d84ccafa5d1c57d7caacbd374589da9651ccd42bf05097f478a8c757eee28eafd2cbb67a464ce5e2e688d9ca599699a849ccee7f19)))
(br 136 (k 6 11 0x5fa7e516675f2c222cbb30d7e5088d2fd572750c2a6ab33c5597ec3938d1a1cdc30cd193a7f230b593a7e5f4a55b450b368a5f6cb19) (br 148 (br 140 (k 5 9 0x17260af49d335754f42936b9eb1a66d14c699a5eaeb33) (k 7 15 0x1334dd232a645c3ca58733361e4ed5799a3430e1e5da6e919541ce1ec3ac6ab9579998caeade998e62fd23a59767131a23ec325ecb19ebb1865dc8d6a2ecaf48e6e1ec54d2f49a2c27d16c319ebb5f92f13d49a3e65b0d23878b08a5c16243d196689123b97ab5145910cf5797a659947906f4254baa96a3c8e4a3ac297a72a2a35572726e4f5555364743)) (br 157 (k 5 14 0x10f4dcaaaaeb2a72187594e62a9fc654302d4d19fa8f3955d0f57d314551a52d3f8c890c3e8723) (br 163 (k 5 10 0x2ae4cd574feaa8aa7b191158cd0d371462d4c36591949e962c6a5c6543296afa8693a355723) (br 166 (k 5 9 0x43d554dc2bcbb8498668c8c3453d91d0c4c543919c4afa867f) (br 145 (k 7 13 0x2eccb166635aa1e4e4992d54224539484c70d149ab62b8af0dcd6632ed572714b98a2a909c4abb12b590f98a2a5749d334d1df452d57b2db493b0b55456728d0cd57672aca1e8aa624e5314572e485a2aa8acabf5d30cd15ae7b4327293ab255e92a5abe50e5e9bada9f8c313ad18aa7b19) (k 6 14 0x5140df394f53132a9997f492e56b271c422c93b0cbb5f94226261afd575f0accce7b0f27aaad0d37272a193949e9216660ccd3faaa2a2aeaccccab9596b57b5c66693dae7b19))))))))
(br 136
(br 103 (k 7 11 0x4dc9ba8b631312ae6eb1cb49b97b2ce5ebb05fa6e7b56d6656d862d4dd25ca148d9659c3b18c39a7c1ce324497e68acd5625eb363d77270ee8c90d516ba26e869ecaee0c57556419669126e59af458e1d6a32ca118aab465375388c9ed8329da33f) (br 97 (br 147 (k 6 13 0x8f3f8f62798e69dac5e8f65b17e4fa5e264bf27ca92ced68b11615d4727ef24a45d4354519cb659d6c478fe8f8a8917954ce5ebb2e62d92e91b2c4dd1eab) (k 7 11 0x2728cb1d7b17b9c937b7abaa8853276a336ea8b3e7b8fb4c5966e9496b6392934d374668b572aea3863c7d2f6e85598ea291f472fd2f8c886af68b2deab2ee6f33063d5efe31d334f849d5d335f8b5cdd5b4ccabced5332ede63d6fb389731c55aeca8a8aa1cce5f2d)) (br 85 (k 7 11 0x23c5493f47a7c5487d47a3499cbc51c8d5a94e4be66cb093a2d226c94e25aaea7e892ba9fa04915a9ec4dd125994647869b1c8d2a4bb315321064a98a7b28c8f5a93331cd3539454cc34e7ea31a64bd359f9eda2b1) (br 82 (k 5 7 0x659165db1c4597e8f0f64bd7691a0428da25a94eb1) (br 79 (k 6 11 0x265a659926539ec4b90a4c84bb44992d54612d6896ad33d92659cec51a4e599ac3d93356c9bd7d169d88b4cca7498c754c8f65869ca4971cd66bd) (k 7 14 0x13f4cc374bfa9a4c94aa69bcec54d3249c8d4fd2d5ac8c31e7e9696631ed64a6672f09bb4cbb252a2abe9bd5c264a7699665dcb457e1a9a90298cfc5fccc6f9d82d5a299a8c549a299aee5e21a94ceca12fd55132dd49863ce45d9a3270d15db0eaecfc21d7651ad646b1))))))
(br 94
(k 7 11 0x2d4dd25e4e8f9275db2c659670f19543d96579661379aab252ad5762ed0f6189320cbf43cafb5cbc658a9b2cbb4798216abb43e5e28697aed3b9b94b19e8faecc71762d98e87cbc47a6e63b04167aba5cdd218b647e9687b2d8723)
(br 145
(br 88 (k 6 10 0xd114cb51469baa694ce433d4647b0c518ab4c9a25997628c3ba65872f0b9a7b294353731d865f96ac1) (br 85 (k 6 9 0x4dd291329aa533911ec3109519874d04ba872727b0f29a86cfd9ecb2ca27f351329ad3612d190fb593568d09689872f) (br 82 (k 5 9 0x86ad451926d115731d0f5190f978a6a1eb9434c76091e27a9723ea343d96c3) (br 97 (br 148 (k 5 8 0x63a6a69a4e47ce45d8bb9398e87b04938cea591f51a1ecb) (k 6 15 0x4353727297a1e90a7a8688fce50f435214f53b4b4931dc87b2e9a43d4db2a649c8c743e5e43d9735)) (k 5 8 0x9ca9abb52c9a902a6b2ca6a773704cb2cc1a6c3465a866667329)))))
(br 151 (br 181 (k 5 7 0x2cd5f32cab1565f8ab57d8c59d53519824a47759d7b65c3c1cd96558b6b196727) (k 7 15 0x2fab68ab1748f265ba464bf96cd44c95647a1aa5156b127296d94a2a7296ca42d849b2e1e32d3b5197b49d76c315e43c87ced46bdab65d8a32ed272e8bb33919388a343cf6232a34ed0f49f46428932ed82d115e51851decf6ad97651d35428dd4653747887cd54d4a59709)) (k 6 11 0x51ca6986938934ee865db0451c4f54cbeacf6b5d543938973763e04fa5dad1f1673b18b4d87b2ca3a6e4b48f32e4f39))))))
(br 105
(k 7 15 0xa928d3b2dc27f2931e465ed3f2cd5350d232a6919ec8b246cb5b86894e5a97eb115594d6493162999d868952cd28c2d4f65186b4cac55648d675d424a7b919299dafc508e240952cd2462da7616a7b55ac57a5ecab26d771375edbaa6d4c4cd572314658d0cac95358af65fced8711)
(br 145
(br 97
(br 99 (k 4 7 0x49a3e7b2968fd0c4f526a5a672714688a6cab) (br 89 (k 5 10 0x17e7f16c731aca1a233b1aa4f5834b25e2652d4a50d3567a35512cb13a86a6c35936ab) (br 39 (k 6 9 0x2aecb4952f29a92a5f0d14a51b54ab2ba938cf47d334d93d6acf65591fa5d4c33d963d8d632ccf3f8cb52e6767) (k 6 15 0xc5a3ea59ed4f2ac33d2766d8b358a3658931acf64cd560b739946a5a4e6b50c7b2aea61969354f1e1ec5b152abbda762714f2a543519365586799c971cef62674f156bf4f6ce3b))))
(br 106 (br 85 (k 7 13 0x3349727aa7d75310fa448895093268a34988e61accf4ceba4ba2a2fcd146cd463d3aa996656d7b50c776dd5327acba878f0ee5b12e35acd2131c9c578e651827e24a7d75314888d3c8bf28cb91e542445a2b7) (k 7 14 0x12f5fd431423b97e68adca1a7a224fe2bc77444d68f9ec6796ed58b699cec8fa6616c732bc7767d2c4d4b7358995353d4a53108d4d4b7c193294a9b6b3d88d2ae90a7aa6cd42bd0c9fb3c266b36896ab79d88d33e96a30af3da66224532d93da58999d94b14d3b26546931292252e1accd5785a98d46639260ee2ea24a1598b319aa15e8498ae379fd275c8af2e4a12cd6ecb)) (br 92 (k 0 0 0x0) (br 78 (k 0 0 0x0) (br 94 (k 5 8 0xcb2b68fa6625a522fd2f2c4ad9ed564bcc74a59711) (br 103 (k 7 14 0x97adccb302659b3250da5052566c4450d6ea6a4a8888926d3d485960ecb718d477d1494c53d978cb28e8692a23b518bc7af659acfa7068a132f5b941659465064a4be2258e6450557928a52354165892a8d82525314b54d4ee232918256e4a27ab3978a690a51cbd25558a0cbcb9a8c9b4853d65c3424a731fd3694a965ad2f50dab62c97a875b52d4614693d0d2f4955753) (k 6 10 0x1535bca43598b4ee52b32948f0b366b2c9f86b365661dca6decb3be88d948a6d6c4315cbfa9ea4ccc93a99594c4911a23d94642b34bf58aacc7)))))))
(br 103
(br 161 (k 6 12 0x46596a3484b12966a8d5558b2a9b955ad412c659a42a6aac44a32d52d692a7b4565cbc2a6c32ce5f3b116bd8a9315195592f9d8ab4d849706aca8ca29572f6599b11) (br 169 (k 4 6 0x4a54d0bdbe94a36f7f49ab32f) (br 173 (k 4 5 0x17724b2f5045056b97ced11) (k 7 15 0x465214f4928c3bb86ad757d374bdb5ca45acf35f12794d642429ecd4c557e534d093df54d4f6525ed044c549848c36ed7358ed6526821dcb392cbca5a7a5ad4158d4d24e5e908ab252889aa8b3463b22297cfd4616cd1d5d6b0a39a97e5e96a55b554d05ee8efab594a49ab32f25f1111288a1b8f15924c55a2e5e4be237b6185e8a16a92f3661a2a48d55b2d673b))))
(br 97 (br 148 (k 6 10 0x1964d537536d6bba5f111192dd354c5164bd598893525e576b31159cec2ad8b8893523293a5eacc467753135b9967659274d6774b) (br 136 (k 7 13 0x6ad4d2f651e6c638a9458b76b0d641a5e59aac22ef62798e59a6c4bcb1bd8a34bd56534992a4bd2d459c4eab16251a5eb39eed64dd0c4db2655a9a087534d76b11fb5a0cb362c939529b2ae67531495165e22a98cbe864cd46cb12e26e6ac7d334c5195193713cb354cab5156228b274dd4d4c519ac89ba92a9d5493a86b6d1450d569bcb65f3b) (k 6 12 0xbd55cbb8b350e5ea6b2c2872f65d051f54c18e86d2d6797af61328b16c44972ab5e88acbd4d65a3ea0ccc4dd435ae2aa692155662234b92964ba2a9ec654312e4c98250e2b2722a93ade5f3b))) (br 101 (k 7 15 0x4bc97ccc9325f3b24e28e6a8889328c28d2743213735ac2f526c187f6315d5b111598b92cd262bccd3b0815392663978971ac348f24493250a341ad5d4c6766355b54998284cd275673397a6a25f3b1333765e6b266496b654b36222632f2764657397c4686b7) (k 6 13 0x2dc2a6a2a520dabe9b22d6e439cc0c4236a6979cd6eab31c093b9a228b1ae5e094a1a9326b8321ee72f47e9628d4d046dcd272f12fbd8ba86ade7616f114bc97ced56d5)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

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
    ClosedState 115 238 (0x2000040000000000000000000000000000, 0x6fffba880000000000000000000000000) ∧
    ClosedState 115 238 (0x40000000000000000000000000000, 0x2efffba800000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 97
(br 110
(br 141 (k 6 11 0x24e4b98e8f21e93abea7a9ca58c71d81d92e47d9d8f31f16346a763cc729c7c87b1e2de3e8ba0c639075b) (br 136 (k 4 6 0x226acb1c4f94f2714e4191f0f2971f) (br 91 (k 7 15 0x47e4e3092e990b145c998f89947ab46384c9b34519b094863e87d34276529a9b20c29396a9528d322431f43d639d23e27b1e2f93e87890c7d1e0ff1f49c8f63d0f53e4c93a1e2fa9e3b90d4191e53e246c851a7b37274c74c9637f0933651f4c90d58dd423d7f53e6e8798f6b2569b92d479b361) (k 4 6 0x4ae3ea70738f99a9f45c23d1f4c97ac7))))
(br 75 (k 6 13 0x44d1e9928d1b1468dc5c20c998f91f3653d47adc494bb9ab11226a30ee31b4663c6c2c55788a37698f8519aa8dc7d37a7a4e2655e47a9c0ca5ca8c8f8f95e27ca346e2ec5) (br 145 (k 7 15 0x4782bd11aca3d8f3726f1353c15758e534d355255685196255c8b2aec789ab4cd9c939a585bd8d1396c7c2225ea3e6e578ad35857ab62727113639132de3e93ae427e3e8db145782dc7356ade8f2e4c595a3f0f) (br 91 (k 0 0 0x0) (br 173 (k 5 11 0xa3448569525199a4aa253f1f314b923615e4f9291ce3e89a255a46c47ab4a35c8ad2e4bec7) (br 166 (br 47 (k 6 11 0x88d9c2b4a323ca744a7c4792a2c54e28d72c713e2b4a71b4a33548f8fabd4f08953906224d94797262c3c08d1e63e35a1a8956a4a8d9ab17) (k 7 14 0x4191e890893b876146772784e51c6f5dc4789ece2648f4fa5624c95d1d1128a9c346266290628e40a6a1fc7c9353c5c6282355a1dc9f51a245698a31a568f8fabc4266e15e4fcde264e65608989a12a0ab44951e1f9468dae4d18f86b126a78bb1c27d5a23f815bc4f5751e628733348fa22578afaa91e893022799aae9454f0f)) (k 4 8 0x1392a51b21f1123cd5254b9)))))))
(br 106
(br 92
(br 131 (k 7 15 0x49d332669ba4f2505b4f20a8a37d5a4a12d64b45066e557d5b68ab2c643ca2658893c84b144efa52cad564b1b69135b559514ada69214fd6d49d7b3511b41a2695899a2eaf22e99cfd5fce8bb9f45329c2327e472be59c58938de459434f264a7142b54953327e99e751e14257a9c992d45797b25237335985ea3cb725ecf3d) (br 139 (k 6 15 0x47ccb23e23e86d355e6d09965ace536262bd772ee3e7b2be57828545a6a32b4d3d5f2bd96958a12bd4e32d57242a5d363e32ca5c7d379fa5c6590d95a3e2151f53a1e89) (k 7 14 0x4fcad85ecd46f59889a6f8f68cb391859dae7eaf2fe9da4ea38de12f3757927a79374ce7eb71235361225d3f48e9e2ce4a2cd235a93529a51895a76a3c9a3647a5ca6a24aaa568ca6f3f132b35389f9f52329a91c24919672529d6f1f2de428e6126cd27a851cd5e22523938b31ec448f659a3d0e267234fc50acd6e1b56927a8511e8fa25272768f95e50acd4f0f)))
(br 132 (k 7 13 0x43caf2ecb7334b528a2be6a47cc749d0f4d646448a38ae55b1d0fad8479942911e792369aad11e25ccd1e74ac891a8ca541fd0f364cb638c78f92e5b85564e8c8a387a3e9957acc18e469b69a12758b35694b846a64cd2d4b72c566a7) (br 102 (k 7 12 0x2842ad424a9662255b0743c0728c9f44ba0e8cc5c8c9854258a52af13a4b8ab4895a4a9668cadc328722c95a23e42926b12ecad448c2224e227244a1c44ac4ab24d4241cb743cb11b45a48d9f92f2909358a2522a7) (br 137 (br 83 (k 6 9 0x5da3249d1f44899464db3f18e5dd345795a142894656a5893f232af638995dc1c93abe2bc6f57c8f4ca3e47c4b1548744962b3) (k 7 13 0xa12567eaf8feb309921d664a9428f0998395a479060874c96b072c5424a86f2d49aa4637a76995984cace6eaf2be48d323786f5aa9f1f13f1215797a5dc1d964493f41d5a4ac5c519161172315e45c1d421fc4f1bd1f4484cab46f21d1e4a8b4cfd4d24223cab93c8c3fc1d962643f8b59fa1c7347c1bc754cabd66c7)) (br 72 (k 7 14 0x5bc952154b25c2f4d631cb73c96252591365594f52115a5a9e5424a86b11e792464ba0e9fc8441d5e2f91e876585892b3f292c39124c92b0753c9c12e4492a50d6c4d692ac9b3071b294cfe4f4508728cb12555f3b) (br 157 (k 5 9 0x11743c28d965692a25cb5538a3484439b24ac9c4ac7d1159962af) (br 147 (k 7 13 0x132b32425aa9c348e246902ad08d43642a11321ad433d1428b94e952c4838a13649715eafa1e37a65662cd122f4c72cd1e14245932b34a88b97c5996e8f27aaf61c57df4265754f55ea7dcd96284812645167e8909d23542409124cc1d4e8716653881264d619921278a19e8b34a844932b329e4795e26722c3afab9b2c44a9d0e7d) (k 7 15 0x5b96aa12722ca3243caedaca6d1d3524d334513559a9e6592152d42690a1254a3927454c9c4146ad284b390aea438b3a592ad90fa2a8a72b68a8110a41d1753e9643a7b6d2429e9462d4c75092a21ca36590725d4f6313f6392520535445194860e8790fa7d64b1))))))))
(br 94
(br 102
(k 6 14 0x20e911c4af21e212459069fa471f212b35ba364f5194b52583ae483a249f94f0bc4b93d6e1194bc5d078f8b3878b743cfe41d174384ea2e894fb2c28cb324a88a5e0e8793ea1)
(br 137 (br 131 (k 6 13 0x88a6b3f1225d94f5f4753e8912e516244a14c96a8f1961f51e3b97c2049d43842a8cab2cc8f5c9227f13257d47a791626aa3cfd5f8ba5c4b8a39f91ec711e10e889f5176289d5983da8e9945d5aaf) (k 7 15 0x3ece4cb444479464f8b98fa7e62847d345f27c84c7d3f5689faaec3a656b4ccb547d09658b54fd394ce22c719613ecb47d3f4458f2715a31d462d53331cc588abc28c7b2152e628a3aae97568c74fd1f6585095b4d4f84fb2dba29aad2655f17)) (br 132 (k 7 14 0x24b0f4e4b71ba59d0e23d46a58c52bd622dd173590f2dd07370812b6b920c8f314a1375460e6c72448db14af2e5620b7a6a4b3b4a6431f2465ba732b16e2bcb78f88713cb128e1eb322e27b2763946484a3878c74863ecb) (br 147 (br 88 (k 3 5 0x10745cc721e8bae4af) (br 144 (k 5 10 0x12955c28532b9584ad2bc2ccaf4a6aaafafa91ce4579225cc1c4d49ddc6b65c60f25) (br 158 (k 6 11 0x27ea784947dadb1d1e4fa1e8720e5995aaf0822a90f5c859b3ac3a1cfa5793c2a456ca5223e8ada3d1753d3f43d725d) (k 6 15 0x41d1729e167a797cb7a3ca5cfc5d9678327f758392e16a50a3d2b6393e8ba1e87087838b32b622af)))) (k 6 14 0xb14848f28c9e946ad11f10f1b11f3323f3f2969cc860e20e41e7e8da5ccb24cab10e7f146af8b90759c46d634e53383cf42329ca5e3e83a47215b88f2de1eb923e878ad2cd5f3b)))))
(br 91
(br 132
(br 110 (k 6 11 0x4853333428d525a95a2b4d228d426c8eb41069aba364f4a321e9a9912a388f25153d568695496a1a53329) (br 89 (k 6 15 0x13b58a6a94b1e4ec4b1cd294f91f3708d4795567d235fccb4fc9c8db12ba899366c24dd334d52948e9a92b46cb961494a136716bfa56484cd65c3c4a51a4c84ca5248ab48d335631f) (br 83 (k 0 0 0x0) (br 145 (k 5 10 0x15e2bc8747cdcc743c2b6828c8a0a9ead3465292975336731f2732b10e66a3ecb) (br 180 (k 3 4 0xa117246a5ccb) (k 5 15 0x32c163412648d569424784855a3b8d6419525192a5c9431f23e8f3d91f43d974d))))))
(br 102
(br 136 (k 6 13 0x125185411bc8b0ea7d20c3ca528ca9a83a9c5991622ab48fa829291f235665694ea908b598dd41d4e4a55ab128243d1f50596810e24f94e498795a5294e4591f51f4693b5489ca529f2aca924d5ad1) (br 88 (k 6 11 0x24e9fa1eb308d6e966a716653a1495a1e9bcb49329a8b91743525baa521a2b929f16374b341c7c4b63eacc1c378711d4a927da2af) (br 148 (br 64 (k 5 11 0xa0c7d1761d2d4ad370ad6585720d1b8fa6edd14f8fc8c659ec97) (k 7 15 0x2b5393745163e59d340f7174de9a8d8b39cdf4a6a369cd945992a53853a2e5f2cc7b5c859aa4b9215a225c8facd0d489d42a59659aca0952f8f659ae4ea2108b94e68cfcbe49d6632d173d89d1e4756e8b46e9965690a24cf2689220b91add42112454ce4852bcea39122274752b459a44d22e4753c9a2511524e90a459a22cd2212ea921491274dd3a9743b9a24a94e598dd254f22cd228d)) (k 6 10 0x29f1f22e4fd6d49e3e5f1ec9713747d52acb74488a6d05255481f682a9248b21a24095341594f229c2ae82d159521206722723eb4491166b28d))))
(br 87 (br 101 (k 4 6 0x25d4d4348d0a99aa524ccf44c91b21) (k 7 15 0x1230b917e464bcac27b4527e99a3291a434f1622fc9d4307099588b1508fa4ed471f1468687d5ca0c1ed0d5c96a0fab92d67a2e4b590a3c25d070fa995c86f284995896a95086a7a3e97e9e938889f52d838f69db442826b4093224f2325d0726e95a3e83a652a46a22ad)) (br 92 (br 88 (k 6 9 0x104835d53308b1ac5f8fa5d2308b3463e7b27e96a7693927879253463eb309d135422734558d278f893d165b07) (br 76 (k 6 10 0x13747c9ca7a4f521a7ac69387d23ca1acc1c4f4ba278d61f4471ac834386b51a5c4a89690a50cf5212564e32ca1ac91f11676b3) (k 7 15 0xa7ac74d1f43e92b6729e9da8c86d6487cf44f52d269393e95a14690df451a436d1711f77b3d2b2c4d344d2432d3a94d2044d2b48a1074ea7a9689a3c946752b4a25f49dcf54d4b49695a549465392e812e87d21428d210d6da4969a269d52d2b4d335047d3b45a6b3a1214ba76fa1e94d2693b49e1a12630a552156a5a25b3f53493a6e8facd233a92d1ed2325d0329))) (br 62 (k 5 7 0x13d097282dd43a644392a90a342a4d12d50f3505aa8b3f43d0f11) (br 57 (k 5 11 0xad2853d4845994eb119632c9e41d4e598a727a63a42dd48c7b2cd1e37a1e87) (k 7 15 0x2cc6e9a2a998e65a56598dd48d2b2cefe8f25668996539660f6b5514d94851e4ac90c1c9748c7e25b074acdf3f17123e0e37ab65267e55ccb9192f4f166928f691c3c434ad176b21d67a9092a2cca758a44235115092a688c0d9d3d5494f588814a490a35112c5225f0569a3294a9621662ce0e95a3c3791168a2f3f1a26e9974f24692c3d0e69)))))))
(br 79
(br 88 (k 7 12 0xdea78ad538892532546d111a245a8e3e46c7b28d1f8bb3423f2762912598215666ec9d4e910d1246ad8f906494a3a471f598b353c244e85ad8e53a2e733355a212b8a6b1f21cc72454628a669231f0e64888e53b1e2313083224a18893244c8322546af) (k 7 14 0x13250acc8919a8493256b74658888ea46acd4f32c56a9d9a56c66c452393c3c9fc4c32e4e89abc8d850b3509a6ad2077284896594656d35615a62632d39494ad26489538cb6ec5c22294a1caf93a125352927ea3c46269b94ec7))
(br 76
(br 88 (k 7 14 0xa7a9c4b93a8b98e8743c378fe878c51aca7555265550a5b5272b63e096919b54228292c7d0f27e87c9e5ab914f4ad378ba3e87cec1fca71be0e2862e1cc8710796a229f9bc3990a2b52e7f63888b1e3f131668ba1e1734d2cd4f09036a5b07235424492a555a2274d61b4972354eaf) (k 7 13 0x1bca389a5c9114e7f18a5c9228f06f538b924ca1123074789f2706f4b9ba9f8fe83c5c53c3c2370f5bc7f84829ccb379cc911393785e7d0cb399223e9fc4f89b1c68887a2ebca5acb35912242cb2a4bb3e91e4a91727a96a9b075c90744542af))
(br 88
(br 87 (k 6 13 0x8ba3e8948c47e9aada464bc941dc8351a267b13a5492612f391a4a9629064492a508389cca321412d9b3731d4e31442c7ca11ed73070a924da25a9122d5425154f11) (br 99 (k 6 11 0x29d074948d91f56842ac649d5ca1ac8ad93ae44452b93a1c888b9838872f9073fa3f1304b96691c7ca15691f1bd4709) (br 75 (k 7 13 0x4fc2223fb34ca408ad4948546d7239c7c5394269ca35d56113f5c93b5756a4a1734f4fd378dc5c9f92d1ec93a5a851254d54f5051749e3ead5c82e95a9ea5ab92cd2249c4594ea121492c7d2d24b116694f45e2707) (k 7 13 0x146cd8f89347c892cd731b167250938f91f9f84b5731f449baad0dd66c442167e6ec9c2b288d151b4dcab6686f5148887b93cfc55d9b4f438968de49956852b4518f6875c853a2e5acfd4f0b953d4e6f89824d72872440e2a7508d242a5a88a3ecd3fc1c4ecc5a691b59a7e46c912048dae5464fc893755a1666eb36230f))))
(br 136 (br 99 (k 5 9 0x8726f4b06f488d243899cfcbe278cb4dc8519d073fc4caf) (br 135 (k 4 8 0x11e87166a69426895acd28caf) (br 83 (k 5 7 0x23c93a8a42a1c5a94256a4443cec1bd223f942cd) (k 6 15 0x19b2b10ecf913c588728f2a49f02b6ab221e8a3f92e398b54883fa7e87668cd0898999ad128a89a855f07)))) (br 148 (k 5 10 0xd662d3d2ecb4fc47c3c27ecb4962eaf091abd0f658a756e372721257a26c7) (k 7 14 0xdd8ba4e87b2cada47250dea78fe478c52855e0a5730714145c84a26a70af93a12c743d965696525a579234529e2451e3795f2713f6589729e5a5092d2851e344b92855f1312229ecb898b94f55f593360e2b2a5a7b274ed0933636065cd62e9babc56a36c715e96a83073369a812369286697c7f8b85f23c538be47c4cb2a5acd838cd879070c533489839ec8528c28c854966aa6b2d5e8d))))))))))
(br 97
(br 135
(br 102
(br 91 (k 5 9 0x22e912748fa9446a22dd48c3f9064bacc59a4652aa459a46d1) (br 87 (k 5 9 0x274d122452a2e49d17409a32929a3696644d1494a2252b0441aacd5) (br 83 (k 5 9 0x4e9ba448b346ca4534dd4895260c444a4ab489821cc9d44a94bd112d5) (k 7 15 0x24ecea7a3f2751c609ba55c5ca321223e812347d548d238888aa4f24898213abd28cd52cd129709dca5ba2cd560a9598b262e6462d9462c5c472952e670cea38b32252e6f17a53d3b339412f68e47e4e2448126d2e7f))))
(br 81
(k 7 15 0x2de5588e4f1cd472ee8f8754f45308e65226ce47c8f3149da5e5be86356aeb3d948f98a132de4994fbb86ad96afcd18a4795a5cae853eee60a5eb4e0d934ecc1b472b50d2f170a9354bd4b8a2cad8f25dba25d82a722e314894b8674253b51c3ea7684a5d1754a7caf)
(br 144
(br 147 (k 5 8 0x11a5adcd1f13d6aa5385172c2b049a9554f6525eb74a4a8e9e96723) (br 183 (br 79 (k 4 6 0x8b96e4f084906c2a78b31e51297) (k 6 15 0x25f1751c730bdb38a6b26a3cd5454bd3b8b96655d23958a7c6c4de4d6327a5c4b9bc4ad474b8ce7f143344ad59b1e95a2eb7)) (br 75 (br 210 (k 4 8 0xd54a4a6a7a6e89f4f5b4469bb591bb09) (br 201 (k 6 14 0x18f55c8f65d1f23eb1e7ca1e0c4490920d9c265664f85c45d129e9178c8948b9663305359a2e4fa7a8c9127913b50c2fb09239e9178c93c9b) (k 7 14 0x59a2e7316ca79371b28e9dadaa7dec449b24ce04959664f889267021729a6ea9eb6a76a28d926702250b38d8b670c5bcace653d6d25252ceef633236b48dd45ce64ed4fbdb027912b4ed4f5cf862d899b193c133818db8639af6b1f6cbda36224d92670229d6d2f52b199c358c9fc9))) (k 5 9 0x1baa71fcb706ea9d172dc9f488b33756a2cd6948d5f81))))
(br 151
(br 147 (k 6 9 0x1454a5ba60a9cb18b63988f3f8a0d8ca0ded234b8d792edd2ccc153d9c48d3b4b84bb74c1539234795f9724658d7b1cd1e252dd2a4c15395f7f) (br 183 (k 7 15 0x2449e37acc8f398feb708e4796f17112d189f45ee659ccaa1967958532385e59cb32872b27f2e1951e5cd4317a50cf26ecac8ba244a17c731bc4723c2f14c6618b0950d3b58c822eeacead6346c9e97) (br 84 (k 5 13 0x16545c5b70c95a2e7327b1ba28314c2ccd9c2fb19979da5caf05e91afeb710959982a7) (br 210 (k 4 9 0x84eadc34ecbbb46b3d8d1b4b8e64f) (k 7 15 0x2bc5b9cc5b94e4f2564aecea19495653b58d090afd1509d58b659ec68d93c175326c9724485ca4ab29dac65156d4ed6316d1b27894a4ab29da1216d1b278cc27a768b9176fd95aca12410a7609b26a972529e70297)))))
(br 53 (k 6 12 0x15d11f6f29f270b35391e73123ae8b729d52224dd13cb3398a723d4f93cf43c9825492724eaecf493a7a430ac6c9824f2a53e378a73f83fcf51f67) (br 87 (k 0 0 0x0) (br 179 (k 7 13 0x1845c94a971bc4b9fc5993e23556275728f14a4b982a70f2558b60f24750c3c9f493a12b31663e9052e3786a97ab309cfe25d5d49c671cc688da409e51e2b2a7a12976955d24a91c9ca94f83e966971bc4ba4e7f1523ea9c2e4c13ca3c9f3d) (br 158 (br 39 (k 5 11 0x5c8fe5a9a22cd83811cc59aa491d74356ab2708ba3cb34b8a7398b354923aea4e79) (k 7 14 0xfa9f63d176748bb464fa3d2b2764ee56b98b7bfacc152b751c975992ba1e7c1bcab20cb727c6a3e96629e9747e0c609522a56e24693a86b32872b4b823a5ca94f85c8da4a62eae95923a18b325743cf82fafeb31f48b93e95a3f76256a18fa59bb6972a4a1e4f062514f4ba869594729d662cd6e286a3b46bda56a7a5d2725673478cc5dd2323c47c58c5a56bfced6d425275988dac69716c7f1ce8641)) (k 5 8 0x12324629c9f5d0ff6f11e4fc9c1b2b35b89d344ad539cc599b2489aa235825c89f4ad4a97)))))))))
(br 139 (br 140 (k 6 13 0x52a0cc127a9da568fa6a2769ef0d7b694cd23f93909ab64c5b354cd849654d5419ca5c23c9f4bd2ecda8c19a9aa955e51aee609bb33) (k 7 15 0x5791e53a948dd6c4f92e1394a57d3455c56d69abaf75549d1b4b8af47c8f5295b64d695bad4c111e47c8fc989f23d2f9392f23c23e47a94c1242b54bd5cb72189791e23e4e97bd90925f272d85bcbc8f3989ed3c4bcbc908f243a3cb78d88f1b260a7e66dd)) (br 143 (k 7 14 0x3748f2d44b541b3b1e959c3247ab2479328a8cc6d3e97043d59678d897c989f1fd8f2dadc25a8dd5d2e256975bdbc12e5ad9d8f8dd8c538a75989e319cc95ace31a36226204b98ca5c4bb7496c8c48eaf6f4f96aa32465b9195052320c632d52bab851a472bb1abc335136e8cd2d71396a8327) (br 91 (k 7 13 0x3744af562d8b32d6364b6f646ede27b1b63da35ed2bb1a5c4acb3478b3376367f166730dd3f91919add39ccc4b96aada9a91abc4b827d1a599fc4f19caf16697918b396723a08975045292f235a85166aa0945436b29ea65a7246669064b9a3294edbb27) (br 92 (k 0 0 0x0) (br 87 (k 7 12 0x11920c8d0ee9593e59a6687283972465bd6b57086d8d4596a3258e464e56b47145484cd21a5a398b6506f628a9693c3bb3487b1a5c4ba9c6165ea7a7a90a264344319a89a9e13e3c6aa1ba325286a7c99ace4623da329d7f44ccd4f65a27a94c8e8327) (k 6 13 0x52aac9a9369727a6691b0fe1fb2eab5ccb9a5e5e252b297a7faf8591f5793169e47866a5eab02c4707fc996d3edd05b0fe2dcbc4ca3694cf497335bb41)))))))
(br 101
(br 106
(br 135
(br 102 (k 6 13 0x24c5f1e46f1eca52cc0ad22ab29e2744792a128ba5c409fc25ca54888ba5c915cadcaca3284a525cabc5652551632234bd2b51222522a7) (br 87 (k 6 12 0x14d25c37acd231224694358c8348cb34b90a53d094ec85d2a4f2111a1e8599ad2e42b4a1cd3348cb393cbc4853d4288d29485c09232cebaa3) (br 92 (k 7 11 0x1cc1ce9f1749c4708bd3449ab430882bd9086f264b545e5e45d9911cbd24d466dd2727693c5c3e91e0acd693d3e7a9705ec84a31325acbca7cf52e7f08ba5e5e534ad908a528493244a78838ba5e7ab7) (k 7 13 0x16a8ba9f8129cb70c25bdbc8ba5c58eb6998972de4622eab24c59a3cb725ca752c9c25ea728c8ba5d4b3b126938b34b8fe2956e4789da9aa1dbca6e94a6e048549e5e5145296a479e6ce4d5454957d26a93a4aad0823289a1e55b4d122bd908a717a568bd2b4995a94a972154709))))
(br 145 (k 7 14 0x4fca7a5d3319aa7d1c1dda34fcb32092f278632ccd666c9c66a9e4b9765782d4fe3392e57aac4896668ca484af64eb712e5bc7c2acb52867eb3a3e978b546529ab8b53456b9084a64226caf898bab50a55a9e444eba99a849793851a5e9725eb514697aac97a264bd572725e5796a89c7e12157394352910d50a333325e8fa37254259ac713366a3616e57cf42bd56d397b354464e49d5d55e2707) (br 166 (k 0 0 0x0) (br 140 (br 131 (k 6 10 0x97a9497a42af1662f542b927eb198eaba8a15e3f98f6f998b35dc4c4b91b15e63ccd172668bd1445d5e4ba3663c95423c972cd) (k 7 15 0x7751d66af0cd4255e8dd6c44d5e9d99a84cfc8915e66a1292a5c25d5ea713d9f855b0e3796a4e5433f55e264d56d2b4bd84852913335e5254259a24b093365ec709e99b3355c66b1ca32ed4a2bf2619ac719aafbb8a350d930a3ab98f774b8a3d549aa5345226b6a8b3d9f8a19439fa5caf19ac7adc5c4fd852cca5909095b49dba93b4265e11317142a74259b1f)) (br 92 (k 3 3 0x5b50d166af) (br 132 (k 4 7 0x2bcb753d1747cbbb26ad9677d2b251a276d) (k 7 15 0x4f5114a4a7a4243a7a51abc4be8b5927ab3ab33b30e4b95b2dd0708ec6157636cca62df462ef2f56d0753ee653d21566a65cd1731a664bc7f47c8f25d6658c59ccd5f2718e97a3e8b8c74feeeb493f5a55e599355153d4860f13)))))))
(br 94
(br 137
(br 139 (k 6 13 0x12f4a455d5d545093533f4bc642c2a7c667e93aac2c33f8c9578726693dcc4fe335f534ab93551e4e9fa66dd) (br 143 (k 5 7 0x91ad66e89cc8d6a0b59ca532384b1c4b96a50abea7) (br 131 (k 5 12 0x91a326ead653a664fd2f5ab1c63d4c1fd3f5aade29d8e374a949c5b99946ab2be91a9a9d266b9) (k 7 15 0x27f2d151525435a9555354e48d4d376122ae6614955a665a92f2d3745e55d424b5238ab0b787bfc64464dd4c94d8496b239f8a4a9b2d4cc5596a96b0eb09baaacfece5ad23424dd535332473fab8dd1bb731565396ab5cb4aba5eb5a124bd6b239384bc6493a42bca668cb745355d375325ac8e8ec7))))
(br 102
(br 135 (k 7 13 0x49d1751ca31264485d0f74d848aaa748992850a4d8350ca38ba5c1430914d171f52e670a92e49124c894b9dc4e95627e1b88b0914c7d4b9fc0eeab20cf62887d425174b94a49d091c566b70a12363694956a71125392511240d34714454228556c7) (k 7 11 0x12727c8ba8414b0949d42c7142a70a525d6e46cb9838a78f94129d332ad8f2d1074a4b731cab538c7929334fd298ba131913f46cbb47d6e4264e13f338390926630a4e29b39485254ce12a1213191094654248aad8f23))
(br 147
(br 144
(k 6 9 0x244895252929ea494faaa7a5553d639492e60f230b5ca4334996620cb360a470f2aa183295e66add)
(br 151
(br 67
(k 5 12 0x176831094956b63a2e53906730a796b6641e82d1a4cb34cc3f92e5d8b54258e4fa0f23)
(br 53
(k 5 8 0x59a0e9fd044cd52a4a525252984b7463922d19665ccb42e56f23)
(br 32
(k 4 8 0xdd18d332cd2321254a529129259a52a525ab9)
(br 25 (k 5 8 0x41c39b1ca718c831babb98283ccc839330aab54258e5cc8cb3) (br 18 (k 5 15 0x1327d23cc513c83107b304c2310da318cb321e92ccccca728497323) (br 11 (k 5 9 0x9318c832cd4b7327253e13234cc41ee699a46b9) (br 46 (k 5 8 0x2d4a9224c1282969ba5aa449a9419ea4b0915b4ccb35061e91a5ab9) (br 92 (k 2 2 0x43d2d) (br 132 (k 3 4 0x56d4137523) (br 57 (k 3 4 0x23ca72cd33) (k 6 15 0x2dcb305b18d52a4a529122e5381494a366386423129488b4118c63717c551666923640a5241d4a7d)))))))))))
(br 186 (k 5 7 0x27f411065aa0f232122cd559eb74ab9bb0f0b34f5ba41e466b) (k 7 15 0xb19072d48d0f2d4dd26691a3d9d2525cd548792e6e96a53acc92a124fa2e212a725d1741d6a14f2d48f1a2cc93ab87324d8e48e6618e5992e5b94e7f23c9f2674f25a91cfe7a2d58d31d330fe4793e9fa9f3dd693f5053d4cc59b748da7a4f8b94e60f23cfa1c9ea82508b99ccb313e47a7f3d6e8c727f3d9697327b2dcf93d41e466b))))
(br 132 (br 135 (br 81 (k 5 13 0x664ea49956972522f98b17156671dc9d0572ad2e339fc4ca7c4b87d264e6c716a54942a7) (br 144 (k 7 14 0x9b1cc3994d12525278c393175252a8a64ad4952fa5129a6a4a9adbc4c9423f96b8110232a326ea1453535a19664d6461709f31ede30b022516716c734b96e13d8e538cc398a1a4697374b5c98c23750a2774d49535b78a6ae7025d) (br 151 (br 32 (k 4 6 0xc6418dc23cba7313e5397d3b) (br 25 (k 4 7 0x23cc514e4789e7308c5f12f3b) (k 6 15 0x4b94e4fd9c9ecfb164798a3714e11f6f6dc54e04ba7304f4ba2e3b93e5397c9ea9b3b0be5cdc739a761709fb78c229d5225))) (k 3 5 0x8da4a7d2668f26b43)))) (k 7 14 0x1669fc648daacb527e5da37232de4b9575353d5494d4a53250b74b38d68c965909199e9291694fd5b3986e43c655f05ad9c7723d0e52525534ab1bc8c48ede5da7add97b1c91a4a2869720d5f1bab4abf4d48d2597863c8d19284832d4a7518dd2d52590c7c21ca350a7e18e5da669fcf5218c8b4ada9aab69fd056a11eb38d643cf49493350e9b2f08128491a6ac22057d94c85bb17)) (k 7 12 0x275298790f535258fc841f4a128d2987a0f3d11b11c9729e5e83a3e12f2f25ea7253218784bc1d1f43d464fa945ba3e83907969332824fcbca34861e267074fc91c7c27b199fa371714d4a425246331064225c8f51c3e9eb9)))))
(br 82
(br 91
(br 102
(k 6 11 0xad28661e6641b7497213232aaa1a3f0f2529ccb4166ab234c22ad3a418379570f2354e910732be66848718baa46e9564191a20cab2b8dd43d193a94ed1)
(br 144
(br 150 (k 3 5 0x4a54d29c4cad53b) (k 7 15 0x94c9d450d509174995d4aa94d4f5956257d15f35a18278eebda7e73b195547ca61a24093e6b15d06424d159c3c2ada7265299389d25d72534ad84c8ca2ada8693311fc18f6abc24a734545a68d99a8b51068194b741676d274dd9aaaa9e859ab45d4f6cb19))
(br 151
(br 145 (k 4 8 0x25ca6c254f059b1c8f30aa7a751b4372b27) (br 89 (k 6 10 0x93ccd1b28a8493b514a74261e43e7e2cf3329d45233096ce3643db320e4e7306b21d3984981a2a4ec7) (br 65 (k 5 7 0x1cc39c9c35c3c27cd69709f35abc5711f3c8babb) (br 161 (k 5 10 0x12b39ac69dc3c514e6c728296a1e20abc9faec4a612b79525dccc5352984ada43d33a2a9e33) (br 177 (k 6 13 0x21e27f5523c4684f55d9d5b3b877a7a561acaf43d1f569418392b8c9ccc58c74cd421cd3faa92db3a3e53) (k 7 15 0x5ae8a84b1c41c9e57c9c56a331b0ee95c3c0cd6a0cdba96a3208e4fb752d4642627e098ee1dc9e7313fbfa8eaf31d56067a55bcbbc9e1f3321e2314f3b8af31d272de93c3e664318b8797609e2f9cd272ec62ca793c3e665324e578a95be1fa30ab4ecb7a8b0f2e66659d3384a9f83))))))
(br 158 (br 67 (k 4 6 0x23296a473f2bc93a2f4f) (br 60 (k 6 11 0x45d2349c8ca4696cfc48c86419669f095a76a297393398c0cec9aa5694c254f4286b1f441d0cb35494f48d2e5864f0f) (br 39 (k 5 10 0xfa479acac95687a8243d2ba6ccc83d4c4d52d4ae1e638674306b87a4e83acd23) (br 32 (k 4 9 0x10a54a4f0f21e972d4479671917293c8cdd) (k 7 15 0x1524bc3d0731c87c9c5727433a9cbb15e9988516673274b50e6a925e1e4cd232ce4e838d12e58e6b0912e95ab09769c91743e5212e399aca72ee6a43ca148e9a0916a6394314c8348cb38785c5a9524b886268ae4e873152af19cc72a6138764f98e973594e5d894517724d4515f541d390f5154f41f0643e524269a33))))) (k 7 15 0x48c6f24e8bd3c91c7c8f22e83a4ebf85e49c2fa791e465235790724f4f13a46a1a5a9ba49e468ccfc59a7c173933987331ede2e50a48d2e93c3cf20b52ad195157d3ca744d166465453cb746e89b4d4349e1bd7f53c8f15aa69ba869e4ba31c7323c91abc25ca692e3e93e1e83a9e178c72f897378c74f9e4d759)))))
(br 131
(k 7 14 0x25f3316c66a5e43a4f3f19a43c6ca3053a2f1354c5324d2322ea346cbe971414b55f2fb1c538ee5193f2a49b4b97705631c4d8e6f132888d1222b52269d99a88cce5a2e62a511999ac8920c4699a41de4a18c8c74ae46232874f4a7a8e82af)
(br 99 (br 77 (k 4 7 0x22542a188e25c878697c508fb0f) (br 35 (k 7 14 0x669477709ca28e61ad13669bc1f1422f2120de8a334e61aca72cc7d2841f19a6f89cbc4c90a48abc6683e25d813365f6705f668ba9795f5f0e629c9e334a32f93f89c5c398f611348d5b434ee5395b599432f2792d48d5f27) (br 28 (k 7 12 0x212a0981a299b3f2be89c5c96a468dc9c8499aafa4e8babc96a821ac892855e2be2e2f21a6694244c59c24cd2845eb3cbc514998a1a0c9ccd0d7099795e4bcaf8b93c39b6ed2909b787d4b95e42881424d16695b28296d864f0f) (br 14 (k 5 9 0x8495e159cc27c4c89a5c852464bc9798c9e246638795f270b2348f2849a2cd) (br 7 (k 5 10 0x2794eb3cbd5f17c338be44c573f077434b3284a718e5f2719a15a4f0f0ee5085eaf) (k 7 13 0x146979cc872bcbb90e57b34b7a2e2f95e5346692e57a44378be5788e7e2229108d2f2bf065385fedf2f2bd5327c4c43866d5b3b8b643cbc9727a1e57c9c18539848a313ce60f44f2f95e14f635dc3717caf6685a94f3f51c6ec5e262468997c53cbcb196691c3caf9398c6690e14f3f45d2f13e2625e869424f43e4e28d5e09f093345f2bca3a2f1321e57c9cc601)))))) (br 135 (k 7 15 0x9d1acb504f4898284e044e95a306279e46b167219d858d2927a3615cec5b2365e85056ca519489822148d50b345096660c9c8b94e2461644d519dca72b49ba18d92e4a726eaa29c30d3d0945c8d3589348c35a8cfa97242234d649e5e4b9468f07718c8bb06a9358832859a45c8533546af) (k 7 13 0x4352b48c66d1ca396360ef69995c424cd9f87627a56870ee3591ea0a9e84a5c9c93248a225ce5a9993da0889266774fd1191c9c4d5ba50d534a632a08738d88fbd88cc4c4346ede465464fd134bc8f9384be664cd46a1d04b0a871957c5c898a2d04b58d9535cef6193504e73f0e637a72670e72f23e662046b2826e97c9fc6c89a5c9fd3c0a6a78ee448c64f3992f2f23e4ea7)))))
(br 79
(br 85 (br 136 (k 6 11 0x438b64b9470707725ca749d9a9ac3c66a5e5185328d0ec70c76689e31a864190e51abc5398e8390e9b06ecce0e5398e4bd4fb79934ce4f13) (br 148 (k 5 8 0x9d94e4da4f0f2bc84a5e93a26c70dd2e91943d023750faca6b17) (br 154 (br 70 (k 4 8 0xfb2745c9728d0f2bc9b) (br 76 (k 5 9 0x4bc794851342493a7283ae436a7a3e93aaf17244ca357a0413d8e57a1e9b) (br 52 (k 4 7 0x14d1427d274dd0c741e4641e326ea1e81) (k 7 15 0x6e9bc93a1e270a33e8656894e43cdd3a8c743c9721f4d48cdd37863c1d2743c4e811ba24456b450929d0215232969ba51509a08938db3f5352341cdd408b49e8813e8c13695a49ca325ca96e8e4268793393610c3594d1320d02450af408fa48a2613c975ca1251054903274892743a125c9365d)))) (k 7 14 0xaf11766a464d850b34a357907083cce5e41f06b990c20f5599a7e6894c31d074f4a75318e8da674315ea310757a3651a0d03411ba91897a1293b1d0715e4dc3c5797319136ddac87d26cb92bc579ac4d9e457a8e8299)))) (k 7 14 0x13d1e4a12468c8a2cbd3da093f48d4d9a9555a54148e52285230910f9da2ea68a7c3d2d46652284ea15a628fe379023ea5c9127532b90ce1e4a16397631c67244bb9ea6c1023aa22833589eaf1ba1e4d112e6e8755364681a091943c4f53f87a3f232cc274ad20d023c88323552dd94894a349d2329134491aa622cd))
(br 76
(br 91 (br 87 (k 5 7 0x9741c1ae0f3309fcbc4f35c8c4ba0e9992b91c844ba4687) (br 77 (k 4 5 0x9e97c9ec1c0f3276390edd) (br 92 (k 6 14 0x25d07156aaa1e426468cb0650519ba923b386550519ac9742e89d8c9042f87d434ad4b8fe4e9acaa9428c9354ee5b210fe0612992635967231cd1924b2d4b90687) (k 7 11 0x1674110d97c8c83a7e59a472d2470f10d569a25acf5210973445698aa120e4648ca7dcd4141d6a5cc332cc298fe359672320dba4fc8f12e41c7c919672f4f65a87159145658ca1e59d2fa0894a830f2855546566a68ad1194ae7ec743d1f48431d999aacaa6cbe4649c87a4f5913f2a6825069a43e525bdb7a2cbc556524be9a4bd4fa092731cbe43cf5bb09)))) (br 99 (k 6 13 0x1e53d4849e97c93a4249c7f194f2911092e8f27d28c45cf21fd0f9389e49e429b146af12f4fdba57888a9b3f59d2741d2f91848e869ca233f41d174bcaf4a63206f5de6aa6cfd2715e3ecbe5b13) (k 7 13 0x398be3ea5d870629849695b991ed2eb91732705991f09247274ba449b14328c18ab951c3d2744d2f172465194544d4f43e8e07695d1cae48d134b81de5f234cd2111191c4e4e21f434cc60a8d138babc9392d4652789889a4f2d22651a67191469ed052357c1c4fe824bebeaaa5a3ca1e90919314dd8487f4da26a7)))
(br 73
(br 91 (br 136 (k 5 8 0x790cc91a5a870fa4664a3c94e29d5247cc768b349b) (br 70 (k 5 8 0x12f48425d0229d1f688b325cceac28c842dd54b349b) (k 7 14 0x28b2f1e53d12e54a5e9cae44b8f69ea472726c2f87d4b8f66eb34a08c791a1e9687f1ccc725a975c8754d9232cd4d84cd43352e2f9ba335173d8972b8ab20c972d4dd3a85aa04a912eb91088317cb32d4dd16891374b52b4a92e472244ad334d12e4a2106b911f918be1f4612d52e6ea04ba24eb3144652ac9721e63a3f2324a8b9a24dc644cc87b35524db74d329))) (k 7 11 0x1419fa272925335235270815c91753c54902cd1030907d31502b94bc3c4b89aa5e47cb44bd064e4261ea714121d024d92993a2613c6f4bd4526ca6a5f0943e6a1fd0f142cd26c29e7e938d197c4e22c70a329c9731e264fd2f31ca091a7f9383fa057307))
(br 70
(br 91 (k 7 15 0x99a472f59c4d5b250511a4a72948d1374b5aca1d2123e8790f21e91c864e25d0e9b20e5992e21e3faaca18e62b8fe9724a8b8c29d4083a90f47d554b652b2d84a0acb3949487a46505bb4d24a53a823ec45522472946c3fa1eab24487a5239acc9b0ce5da36a768b341cd2325d0e5490f2532d465231c59aaf) (k 6 15 0x8d9464ba833f57c7719a2f1472f123438b53454d4ce26669fc4b859c9d133f83f92f2797a9c89a4e53c5c45c339a250a9d9a4dc3c8f094ad517899171dd0e252612827d45d9a2d546af))
(br 136
(br 91 (k 6 10 0x5931e4629cd16ea5a871651147593a6c4ba0e9990691831e4f2325d0eaf0ab3753a4b892c8c970f3414b4228973ac652224a97549a2cd) (k 7 14 0xb33042cd0e4d99add2565152da392e505331372393abc4cc99dbc9b43848cb33f8be873352f939132cd234b89751889a4f2d5554148d5f070689fd0e48c871cc699789721c5f16a37a5e53a4468a46698984ce7e83c4d3649d5e2323c9841e4c2a11225092e6f25a93c944647548a9c375194e936d166b1c24a970631bc75489a250a9c83668cd28d5e0fa6290250b35370f))
(br 148
(br 52 (k 7 15 0x25d6745d2725e8ba4eaf22657891669a262982c721e43e7e2449d598b92a4910b387ab52e42495d3c849a32747e4627459a464bb34af26e320faa910945c614ed274d5023ea748f3449b6eadc40a4653d1747e322ddba87) (br 91 (br 46 (k 5 8 0xcd2149d314b92a4879068c96a2d52e27b0f47e4626dba81) (br 40 (k 5 11 0x16653a1257a449d043c24cd4e91edd15e48ad44e94ead1665692e4eae4d1) (br 28 (k 5 10 0x30ae4711e45995e91043a046b4bad430ab443c973759a43a7a90a6ca71225390aa9) (k 7 15 0x286a9906c2aee974d4b2cfc8789796d3455a325f13f93a9e3361e8fc8c438fa4d89766b749fa3211e8caac6f59a461bc238deb3879065a884aa485244c52d52e344b56e9d417d66a74b913a53ab4b5409a223d52211228caaa968832ce1e5a8424cd4e9064d91e812a5ba2d)))) (k 7 15 0x43cc76cc25e1e1ee828c9ba31c4bc3d2714eddbea0428d2e6e90fa6e842041d87a3215a81344c16ed648792d5d64f350af44d8e2bd0f93c8c505193762e25e1e49d0f538cd2d4dd2b4c53058e3921e376b23766a24e89b1c8f2bca71124b9070f4092753d0f9191424e87a5d4d3433f17256a245394647b750243c48abcc73790f4652d3766a31d2791944a090225e2e25c59a9e1e4249b102cd44d8e5d)))
(br 64
(br 166 (k 6 12 0x41d1f09b2bd235bc3d2d2265396edd0af23e2eb3a1e53909638af26e0e31d07d98c741e460ad2861253d732f1524e92e274c52a5bacd29e84cf56f41) (br 172 (k 7 13 0x2b683c649fc3cdd27e839ba668834cd0e375073350fc1d042e6e32327a49d07919614954f12f074be32247274edba2bb3f49d2387893a3254d834ce3658d339792f3dcfc49ea6a19469712b5798e93b0723091c9ccd97a86dd1339395e5cc1e82ab) (br 178 (k 6 14 0x424b93348c8f66ea1f7310e90f0c41ee7b31ba87e8d930cda0d8d4354c424cd3a9093350f23107918d129d5d969638c9ba8790f29d17212c727e91c9c93c1e82ab) (br 184 (k 6 9 0x2bc9b49c2a55e63b35090d9b68ad2a5793e90f41cad5c8ada296d574ad84cd423d728488cabcb94265e9e89d2a59a1f4b91b29b25e90c266ab7) (br 190 (k 6 9 0xb50cda0a5c66a6add06ecbe76b3a42669ed231bd4660e9690753e4649d3b6ea1e2aa47a5d2724f2314e63b744dc1e82ab) (br 196 (k 7 11 0x49d3b24e84cbc919bacd22e9dcd46394e8392f4f4a3424cd3a9091ac97a1d6727e68b348a335092e86926c2d4d1b6abc54936899f48995e4292e9392d37552911074967a9695ab912f91955adc266aab) (br 85 (k 7 14 0x21cc73750729c358f243ace4fc9724f233759a4520e6e93949646750cd28f1ed9a8e426465d0dcb336d57672424adc5d2f1a989a8a5ca77078c9274be5a41e828790744d2754e4645d27584ad4edbb351063766624e84cbd7559c8798ecd28f5a2a4a7464ba27b1950483c8c97cb50f3766ba1) (k 6 11 0x33466b8a2e9093766a870c18ea734cd439790f9e99a9acec9799a25d073766a3344ba0e6ecd7724bccd2666ecd74317))))))))
(br 67 (k 5 9 0x41d5b4fc63a0e1a327424b95bc8c4ea7a97ac65bc645396f2d16edd) (br 91 (k 5 9 0x29a9ec247d2e4164f29b2bc2e67a6b22e536122843ca757210c7320d5f2f) (k 6 15 0x3f92e47cbd0908f448f2ac95284cf4691f53b26cb9063c8d0f4652d9794d4f6b2af15e5ca8c49d8e83a5a53a2e2bc57a5ca758e32112c723dbb13)))))))))))))
(br 137
(br 106 (k 6 10 0xaf2929aa224d9274cd5737132bcad29bad44fd4b5166a2ad4b5167a9b8991bc932f457aacb59996145d5b5553d58d6597c645e4d190a9723) (br 88 (k 6 13 0x4f53349c9ca8a5ae7a9acdc538819bd5445895a734d60c7537939538932e5112bd3215b33344a755cb411659dad432313e53a2e9713a9e97ab5) (br 82 (k 6 10 0x8b2ec93374334bb24d431948c4de2e970994993eb52668b89129d2b12295dfc28502b98d647379770d6539bc5ec5d3f3f896aaa6ecccb519ad12e717978a12555eab) (br 94 (k 6 13 0x4bc9cae2b5a929aa22a1132539165d99a518a74bd2f2d2f24feba4d4abdf62e99c645095e2dea1aead72308b45d5a6287f4bccd53aac45e326c8694c92155499364fadd07d508ab4895eb5) (br 136 (k 6 13 0x284ad12baca8b3f0de2b9fd2f14e9f15a50a443793e488fe5f1834ac9199aba27da26915a5989cd352f9994e2549d68b345fe665396a3f93e9b1a2609365a98aaf) (br 166 (k 4 7 0x256b6949aca8a4895e99) (k 6 15 0x4995ec1174a3214998a1b78a1515599f8fe4f83ecbc3b9bc6e1dc82284be5b496cac653485f1fd2324d3624c854895e9915e1455698a5acb4930faa12be6a81)))))))
(br 102 (k 6 12 0x45d1149d422e56349c979689cc953334646b10a191b5428cd549d429baf43552320493a66a550893c9523888a52c4d15794d2953949e5a5eaac5156d5594a6a852a84ab5ec64446b23c9118c912dd) (br 92 (k 5 12 0x1e89a4ea829392549d411f49d5ba844b892a5d620a54ba6ab193cb450c8c4cae31913650af4b5) (br 87 (k 5 8 0x48cb12dc9b28c9398228c91c9d424b5a2ab4644a899275625597ab5) (br 77 (k 6 12 0x1214cca4a7227b2337643271564cd7b4b1aa9517f254fe1e51f771565ea7a90db4939aa5ed8c48c9793899a7c7f0fea5559276ad64a3) (k 7 15 0x27a969aa5ba8451a5cb5146dd1774e54997b66cfb1eafa7e0f8fe284a763d7767c7f57cbeab09396a462f468a945eb06b89ad6a3d8b7284a5354b5599762f5ba28468942891e4992cc3fade9f8d11428897b3397a95562ac559ac7b2ecbe294569662b4d152aac9706348d565b976dd348409320f35f4fc59cbc6b1fd4aab0b35596a1d54ab1354e62645bd3f2672f17d56a526e9196ad52f4fb27)))))))))
  · exact (br 135
(br 103
(br 145
(br 141
(br 101 (k 6 10 0x484bf16e55d433162e1469b3ecc44855752d5f9dab2b1a944bd52af98ac3a2e5bc24a3b0e8baae4bd8a5febe56686c3) (br 161 (k 6 11 0x11755ccba5cb74dcc56d16e2cd4d0ae4b96f3d1a3214dcec9d89dd06925fd21acb342433b4d8b352949669ac495174ecababe98d65365654a77) (k 7 12 0x282a9a969fa775769c5567688a529293b98a7b17092cc56655c4ef0ed3b2eab98eb3848b724ab366898adc7755cc71498495921e76bf4ddcc638aecf52552d214d9315245b696c1d052f848b757d6d5296f25d4b424d1ac8bfc5c4d9a75721c4ba2e569ab09212a55657e22e5668292a129b0faa334c928c784acd9b5b)))
(br 106
(br 101 (br 137 (k 4 4 0x52d4328747296b5a8727) (k 7 15 0x7117eb70a52d5b224912948a5348a33ecc4b385e2386d5f8bf1b882258bf244aa2f8d214a59d9c5f11cfb270e2af8c64ecfe5ba4f0925e19d1725d1a17e4fa5ce225cfe17f314f54393b0c468b688ea19c4631fc4b957272dcd645d46af)) (k 7 14 0x18669cac7728e2b98e34cab93c4c4ed46899871f13e22d3b9393b4455618690a35352dd4624c8b27cb169a26bf1063ba268f8a344cc34948b5fa545f946698d347d5e66a4e2f452a64b589a848fa865798693a2644556d129614b2ae6a3f9a7673386e4ed090e6af3b8c358eae2973528d432ac63116d3638ada972f1323c9126cd0c546b69dd5e4e425273356eb3))
(br 99
(k 7 13 0x419a652986294c3598b730511495361874d8fcc45989f4d8a1a6cb334d87590a34d9296296ecd1665ba561de5f0905f34e862825e94b336226096f434dc9c618c34255a3145698668a6cc1a18598ee5358b2b2ae5f13)
(br 134
(br 148 (k 5 8 0x9da4eb722e566aebab2c5d662c0ab2156ad32e1289d34a3aaaa9a569fa8325) (k 7 14 0x2929ecbc9dd5c90d0d2522e98986136ad1e4d923ea9266125ad5d2ce65c2626264952fca1374c53a8c34c50944d034d13250d6e5698230cd12d509978bf2b2cb22c9326cb3ab84bb0cb4c5c2df0626cb3abc269aa5066a263ca8d592a6864c94334cbf2cc84d356e2ccc39798292ac497ab2a18a929579565492c4799893d32cbf5656b55e7617eadacf4d17ecb2af2f8492f4959b41))
(br 148
(br 146 (k 6 10 0x1674745d571679a9a75927b8117e59ab2c0b345691f5cd3634cc32ad7e55cb72ad662fd5f65cc456e8ea99563155757e969fa6a4fe5628cbf2dd9709) (br 136 (k 5 9 0x14b0c3a6abab2cc42fe2ecd1a65babf5915b32cc9d96929692da3c9cac99aa5a5b3b) (k 7 15 0x1271dd172124392ea3a2e2bf6751d1722f35315960cbb390ea3c4d81565094c91722ea398acb51d342bab7cc581564994269ab708fb0d13a6b0430d1798b0284ab214b9a98a57cc55f2638158c59d7e90c9d3b2bf5965866b773149d3b5656e49ccd2ce8fb0d8357)))
(br 85 (br 169 (k 4 8 0x44d2f2fca32dcc121289d3525) (br 197 (k 6 10 0x45c3386ea38af5b868d976765d2b4bcbc8b96e44ccb5e4b3cb8ad2bccb28cbe2dd17bfd0c659b298a12669632505b58e2ea39672fe4e2fd273356f11) (br 204 (k 5 10 0x2654a50e82bab2c50e8246adcc11416592a5f94259cbd250cdb1927336fb11) (br 211 (k 5 10 0xb3a57312636d564cd12e6695f7d4252716bb3b0ea3a4f13) (br 218 (k 5 11 0x5298666ab4b394156686bfaeacb2dc4c962c112e9396f2f19b25127336fb11) (k 7 14 0x5face59e274d22695cbcb396e6696593d0c66c946192bb199a50e9b112cea095919a51d04b122735a18969b2ad22684b2c61b04a0a12b7a68a3c4c5f967272dccd4265e22e4bb0cb72bc5f966cd49e224264b7d0a5b2d934bece5ed4bbf95bbaa56b59134ecb398b2733686424cd928772fccd5362215a629665bd34898b19399b4319a84cbc66c4484c96fbc3)))))) (k 5 8 0x59d1724f4322cb729645cbc84c94978792259aac91f84a4e4bc9b50e2681)))))))
(br 136
(br 141
(br 102 (k 7 15 0x7156d7515c1f55234b121f692ac95d8c879625494646e152b326c8a464a929d0450e82b59bca4a523c8e28c919508a3608d31ec93256a32cd52a718a4d952349193889b14aa9354f226c62afd0226d6260b0c50ca1d34f2564d2a2b125155d535b9625524ae5317) (br 97 (k 6 8 0x12f52cbd89b69a33372c6a3b2c62a3269c7c34e9a968d3accaca2931257064ad31ac98f47d3745e9743) (k 7 15 0x29aaed644993759d2c4a4815e9ba50e9a60d439694d5b52da2a9432ca3b19a65754d4b6761634111fb5a76a716228d7eacc5d365358d5b4dd162bd4b49628cd317ea595faca6caa2b45d3752d22ea0a6cbe15a6ec5c26d4556a5b41349bf62cd52ee565758ba6ce62ab4b2552f3e8a314e45a829b4384d94659adca950d4b31)))
(br 105
(k 7 14 0x55986b12bc98945565629b13655a8c122b35593728a3f8b2812ad36cd252559aa1528aa8c54ac4bf0d5ae8c2c0a2b596195e24450a6ca4a1cb12fe4e13649a32429465baaca0a9abba2f37232d51868ba4b2966cac9895949e8625aa2d052566d6c94a8a6a855c7b58a6c53b0caf1368728c4da92bfac8bdb0cafc194d16661a2e7328461a2ecfa7c379868bded9b3b)
(br 101
(br 149 (k 5 8 0x4bcac9675dec6c309497f599da6caf14d949ab312de6a97f27) (br 161 (k 6 12 0x514d54c42acd55156b93a3e9fa6a49e634b117a2ab2989599da8ca29aa4fd5615a5eb54abd28d52ad672f) (br 173 (k 4 6 0x97cec246965fc9ca59469b146af) (k 7 15 0x24e2b4bf98d9d7fa5b0c4bc68d454c6974759d878b25e1aa55e8d2f0a53cece9651acc276a2a4f8b1612fe4f675fe97932624bd4747d676195957e0c5fd2759d86c183bac255d2d677b12f9d931296aca5a97cee525344c6baa6a4b4ba285eb0ca56adccc1ab2979274c494afa5368a49dab7347c61acf7fa5dacaca5e5c4d5584ab514af8ab939e46a8ae47d3f4ba8c9fcbe9763))))
(br 149 (br 89 (k 5 10 0x13b1431ee4e3b94e4eccd4bd6eab0c355cdc4b66230d252859a57cb75de4ec71865299ad5) (br 81 (k 5 13 0x334bf0c74dcd631531539374d97e23e5fcd4c5466ee66943546b231cd52aeda354899d96ac3) (k 7 13 0x57de5375345b8a697831d0517494a76692f9dd8c349aa97a4c538b14d94a57a7645ca74959a3353b17a9b43099578c52fcfe4ed598c93b9792762d815dd3b2a2a6d666e2b4c52fd6749c6725c33a76a75594926b4d1498cd653b9493123e98cd4569a253c9d19137ac90e66a96bba6d8e19aa7254d12fdaac3))) (br 165 (br 161 (k 7 15 0x5153735431c3cc5d67539ec3654e62952ab22c6e8ad3448bacea73d91c514ab93aae4c6ce495411c5190e32f4d54d4c54e18e2bab4a79b9ac92a6a98a5e5f0ab1ccd593a4a9a88998b362ad374965eb32d6a6a8292c7c28e6e494b8c9db323e92e9d9b6384cb1c97558a2c9e2e9b) (k 6 14 0x4f9168b8d559dccab136346a4b262b0fd2f28d3e1397d5554dbd8a364d2f8b92f59cdc49d164f9671f)) (br 177 (k 5 11 0xaccdd1f2f6ae8b09ab274ec639ab314deb262d7b18ebddad3b45d9a45c55a9cb397acf43) (br 181 (k 6 11 0x63d375fc9b13ebfa9d1f19763a4e2b4c59b8c718d8f1aa399ad3b2ac3ca76a353a3e5eca322d3743) (k 7 15 0x1669bb3618cc5538e645946ab2aeb7a6cac99a157a1c5ca1a7d4e4d85fce6d59174359859e0cb7a332f5657f5fa3f3b05333706bfa5eac88b2acb3127aca6255b1cd527698cdcaca6e877b0a3b4e8ba5ec735537bda8acda3e538cd5ed362872f14e8fa04accdc97ab3293567773))))))))
(br 139
(br 105
(k 7 13 0xb7556b2435559ecee6f4d13b5f94ed5494a9a7eb58ba49829f164dcec5653661d94565362dceebd3666e4ed0924b37b9c6c578c32bc58b344ee6257adc99a68a0b364a4f4cd19aa1186bf6a94528aa0cc4c38dcac5397e30c539425fb5461a4f2595d9c5ad5e1b2c32bd4e22e6e276a2abd2730d062bccd3b84d48d3ca3254ab41e53f56a64b093b9ba1a63a8c3167666a8a98c6d3743)
(br 101
(br 161 (br 87 (k 5 8 0x14526a9ea4f4b564a29ab2128a38945908672f0ab4367698a8aa3) (br 147 (k 4 7 0x36490b4abcd6455d042949190b54bd) (k 7 15 0x18b23290af2b4a9a0bd2f2372126b4dacb0c28d869b0b7465359eab218639e4c61e046121515908a6da5215165e629794bd593e8ab514d52431b3152228c8da8a8ac85373b0d9224c36aa36a28c7b4b3d4bd21c598b31))) (br 141 (k 5 9 0x97a96ac93131677730575496d4d98aa32da25f8b5498a17ea94a48d3152b4befec3) (k 7 14 0x4a52f4d68ac30d6af2c297c25270a99eae2629aab0a8a24ab0b0e4f6709ea5f2725f0994ade2ce22caf39c9dab73109242a526d46c99864c4af0c19acc590afe9895997b0c1acc590e4f1625e51b550db9cec4a52f849255ce4e2638364d739dd6c57853696ac9e4174e2a6cbc20d2e45afd86c9861b550d4a6e6435292ad26504bd3542068a8697a949c4d1ae6c9d344d96d472b)))
(br 141 (br 97 (k 4 7 0x24c6e98abd3646ccad371369b8d95498abf) (k 7 15 0x5496e62afd3750c84a7650ce65ea9c5cd43acaf23c8a1548bd949595053728cb99cc5097a62d0e622569ba8c4dd47731cd53848a1a2833521c59214c98b430c551aa6bf9da6c8494a277431cc6354c518e6a9c25454da2c5f8a28a2ca5254c6c75b29ca2aa6d9cac98a7773133434da4c26d3729cc6398bf17d37518a129e861ccee2576513343499371326698b439d9b2ab)) (br 149 (k 7 14 0x25ea6d943349b5094f4326293a12832cb531425f8becfa8c58cc6419dc58c9b49eca930b52fd4a9389ecbe12669373b09b318c54194649abc93a628495ed9132609aa17ea325252ab525304c749852a9cad2d4dd20cbf3557a29c83578dd20cd5305b2c3) (k 6 14 0xf63594a318f2559a26e98a494d50d6af28cbda4a6094a56a4c3569652af54f4313b16d4e314dd22d7a29cdd6ccdc28c28e6e63af493a1a6c6290d5855aab9aabf)))))
(br 151
(br 137
(br 132
(k 7 14 0x18a46c3b31d669914a9a929294bd4d526ad24ed50b335676314a9a7652ace367324e9aa8e4a54546d267b14a9a92733485499aa830c54c94d4a55a4ecaf6aaac2ccdd315324ecbd56927515aac30c54d74a46726465351cc4c9426893f024d50a5349acfd51515524659aa3166868c3dbd4e29c57b385e9fca9464c518aa6a8b354ba4ecb)
(br 104 (k 6 10 0x1ad2b46c968879d95ea31629a9ec9589751a0c3551b0d63ea1a5bd290d3151b9b92d366c6ab1aaa3ab29aacc354e217886e94b6156a2cd4d54a6c64377651ca749d66cb) (br 97 (br 181 (k 5 11 0x2d4ab0932bd1a55a9c9d95649ef64ef26832549399a41b7455a36c5146bf146cb) (br 195 (k 4 7 0x2a663c6c6b5ec9b966bdceccb) (br 216 (k 5 11 0x5ed1b4ec4554e9387f16d2ecb0a720c952ccc54c8bf519826a8a7376a6a5cbdc9d9795) (br 223 (k 4 9 0xafd3a6aa76dc872373731d27) (k 7 15 0x364af07f16d2e1b82d93d4e5ce4e49cc659b2d7b2dea9abf2b2a6a3c6c544a59bcec524bd364d5958af558bd4b4d98d8b32fa52ab337343779d98b46cb314627a9cbdc9c38a9a9765e544dd7719c8729cc74089749cc7528972c2a749cc74992b2accb9a8dda3659b2e8fcd))))) (br 90 (k 7 14 0x24ca32accb0e64ba4e54a9c518e6418f65596306d96530871f4af498af658dc314a355af61aa63acca324ca98d94704f28ca759acf6f2a459af72765e1c2c54e9398e2ae6e2ad270931fd66dba7e3bb2f0fbf2525e96228acb4ae6a465abb1166204bd1b28cb550d4a5962ce3695891153634dc3e92254acd57a30e6548a949d262b4af315561c56349d976b) (k 7 12 0x46c316369aa8c21abf3995ecb1826691a62aac2accd21caf538a7398f62ad061c45fe9563658a132c59cc73999a57a9c4ad4e870cd5394d476b2362859631556096a71cc7b146832acd28e2b1b2ed67d)))))
(br 141
(br 97 (k 5 9 0x24cd95397f2b23262cdc4ad4ec3aeeaba8e256bd966e3a9d875defecb) (br 102 (k 5 7 0x51afc4ad46a74dc296e655919316123e8b1d6caccdc5ecae82b3) (br 132 (k 7 15 0x256a70e6b1afc2ca48cec1dd19469ba730e6bf18eaba6e8710e54cad6e08d54cbf39a56b735439c64c7528a9d6e8eb308552ca965d66ada4c9594e5fa6ea4a76ab0a524cb354a322f58a0e7730e6b327b634ad6ecb) (k 5 9 0x58cb765853e1cd15dd6bb983456e8cacca39bcec2e6bfb2d37c38b3204acd8d83a0ad731))))
(br 101
(br 161 (k 7 11 0xb72a49752c6aa1aa28b751d734f7173107361ca928c9752cec5654a514916aa825ec9c3994665d2e28f0e2c698ab297b39315668e15951ec3af21a5952d313764ec326a465aa25cb751c6aa832735921534b31988151d46af) (br 149 (k 6 12 0x606124b096acb66cfa8a7d091b18dc5dd9f8497c2acd54354584cec4bae64996651a942053118b2928aacc34d50ecab4bb0c59946af) (br 173 (k 5 9 0x55d4749c117275dd4db98732dd6649d3fb19473b) (br 179 (k 0 0 0x0) (br 191 (k 6 15 0x424d153e9db75dc0dd2856f0908b5ba94af5988b28abddcf0e16673bb92e16777b18a5499473b1162cdc753ac6c3aeec3) (k 7 13 0x73d1946a5acc2dcb39de0c166a7a59164bb0c9d9576cd4761deca4a8a52776ac8d1424a721b871dd77122b7598c3a69454ed3128b096fc59b44535aab0a529fc96977319749c538eedda7f4bb9dac4c68e1a2a7598ee9fa4ebb861eaaa5c9d774fe7763))))))
(br 97 (br 157 (k 6 12 0xdd2f54e9f2b35325cb5ab2528a568559a9cdc8b26e4b8c51265e9b3972ad3753caca993e958f6459aabf00f3274c9cc494a4abac9574dca7175aa24e733548b2ac9ba4e55ab54a43453b5526b3) (k 7 13 0x2b597465413442bd4e2e61195ea735dacab22c45956b314a29d1514e5fa5c8ad5d8152441966c74989bc54a912a559ba62a5d5e0faa1a62a72b4c522cbf2cd7a424b312ed5305b32b0f655916358be4dd25598a7314ad1acbf17a6cc94d10a72ad295998a98c24639b2a4d06574b)) (k 7 15 0x1a2b70a2a9466adb598496a92a830d1a22d6125799ad521266b1c4dd779d82a6ca9da93415ae6216354c6e25b17653654914e86a7aa2cec5f8482a56ea4d0525668cbd0c9357aac5299a578be5f8d516f0d31d66a3)))))
(br 148
(br 137
(br 141 (br 99 (k 4 6 0x16a55b14a4a8e5ea5b190bda3a56d3) (br 163 (k 6 15 0x2aa99534d2b0adc96a9eaab492baa2961aad7c2b49f2fcb530c9b11ca78f8b5a497ad315f2aa61d26baa2c64576b690866d75635d692a28bf466aac523f53) (k 6 10 0x57c65936d9ab252d4d4f4ef7769ca5a7a872a6262a6a5aa2d7d3bcb859d7d538fa9c2cd8f68d7b9dac624d6bad92d5753d516a62b6b1cf4afd4eef87))) (br 106 (br 166 (k 4 7 0xb30a6a298255cd47f23ed3) (br 186 (k 5 9 0x49966659572718d2f498b0f3d5ab22d2cd48fb4d19) (k 7 15 0x4f53524e8c9562bcbd698a74a8ab0b19d97ad34657e68dac31b35b5af63f8aeb1a86dae4e8cb2c31b6b6866a8ca8caa99aa2a1a9ee9cd38ab34c952fcd1b5898b4335465461fd27465979d24e69a329a8af2f4c32aca3254d124e8cb2ed7931879da625750da395d2bb619a9879ee24519564992a5f96665abf7f))) (br 101 (k 7 15 0xcad255d565634f54b1668faef3b21a9eabb472cf2b16559c77a5aee2ab352f290b1eb2d164e958d2dde761a45390a9f26b671dcc5dde8f6b27aa5a76655812968e5dd6749caf8a32fd3e2fceeb3d1ed7892325a98251d4a2f298d2d4951d45b5dd4b5945b3dfcdf8a3e6d655ded6ae8a747d7759c59d1d8657c9b47e134d) (k 6 14 0xa35894aa721ad12fc1ec6728cab538a96188721b6b08fa6ed649956338f65194747f2aa715f51ca6439694b4da9eb0c4355e5ea3e55c255b4d))))
(br 141
(br 97 (k 6 10 0x16b19a4b8cd468cd2fd5224c812b58a2bb458c8c769c7c5fa42aca3ebb85fc64c55ee8e566becb0b3ab8cecb92e638a9a4d1f539972b) (br 102 (k 6 8 0x62a6c4d9a6773745198a2dda66ec7c37912588a9848a992acc5664a2a4c584afc2cee628cb31aa58b4e3e34cb1a8b6b54e56a7) (br 132 (k 7 13 0x162992a65723e54e565dd96b70cbd2d212fd26b59215b8b0c7e8e344b1d2b14558792fcb122cc74d8fe5751a6282cd2b4cb162bcf4bf54dec9d95b5f94e5d4bf4ed218f93d51656d313653a56559975f) (br 152 (br 82 (k 3 3 0x2d4a92835f) (br 67 (k 3 3 0x57c5fab6d3) (br 62 (k 1 1 0x13d) (k 6 15 0x31546b9926599a62c6bebba6c9ecec519a64b15fa5ab29e9543394e6397c2ccd3a0897929a44d96e4baee73)))) (k 5 7 0xc7967192d75f166136bfb98d15043154649a6d964863f3b)))))
(br 105 (k 6 11 0x6199b2b1575dd0998a4e57adc5ea3ec0ab2a295e2bd1f61a632517a49a3e2256f21495162bf2ce56424579672badb54a3a6a5b8a721a58afd21b585bcf4a990d6ad66af3b) (br 157 (k 7 15 0x5849588fa576b2d659a3f9328d7f6ab0c5cd63a594690ab2316aacf4a32c75948455a334bb092128caacf76230cb329651a7a5fdcdb3ce94715db0d2ca3292ada57212ba84a82ada573dc98b5d2ca326a96c8461a56b9cf7124f52152cbf5ac9e97eb729777bfb2c9e9aa1199eab290b66a314690a96d1acc5197eacd8d964ac263359ba56d51462c73d5f8bdaf38b2ce9690b2d8757) (br 169 (k 4 7 0x26ac31356196f594248cd14ab) (br 97 (k 7 15 0x84a4f675bd1f5fc62a8a2cec693ab34718a93893dcd3e31af659ddc2c36723eb0acf8b5fcf35f2d62ca65aaf6326fa3152b7dac65ad7b39a96b32cd5bd8cb62949516325ec65b14a2c674e62519cd8d1a424cab34d232d526aa0c94acace90b2ebf2b) (k 7 13 0xb1a8b4d584af52484a4e2eeb3cc4c7ad6bbacf092bd272969088318d7ea295f2bb18a2cf4bf12726ca5498e61e5272fed6a3d2ee6212a295ec52ae8fa7eb1ad6a3cd51951b2c234732ae4e5794a314a92ad9b84865956639ab092bc464b1929aacd16e659ab311ab9b28298d7e56b3)))))))
(br 137 (br 166 (k 4 6 0x98aba57587590a14c8f37908d5566309) (br 161 (k 6 11 0x7b32c46aaca5af64c6d6aed9cb3f1cb5af3a72f60e6cb1a6ab53e1c8c942569a337193454c094b214c8f2988c3575b2bc981296334711955a96c7) (br 176 (k 5 14 0x6555461e8e9da7a9f981aeaab896a479155b5abad9564b6afb19145366bb79) (br 191 (k 5 8 0x515534adab5ecb3b4ebbabf4b14552d5a3b9a25fdaccb) (k 7 15 0x14b212bcb767b11995a8c4654ec3ace93a8ecb17356afab6a3eaea5652d795b56354d5957555bb921de8acaf373187194ac8fab4a5a56a3b2cd18a844d2d5528eaab6579426636b28e8fb56c5af65e6969592b32cc3ababbced5f49c5c6cebcd2cbcabb4747caed56d79315d5b6969eb0652e8eac855e9ca3a98bed2d6f49d1f58d3b574a5a4eb1acf594acb3a3ebc8d18ad4c93ac6aed56d789))))) (br 105 (k 5 10 0x109142599275fced1f0b12fd3d5dd5f318a12c4ad2fed630cf32b0b15798743) (k 7 13 0x43c2451abc84a7aa6a9498a126c95eab04c6aeb5c84a39b9375fd7e2a6bf2cd218f8bf2ccd1958bf344a72cc579b25ecae9615b2128c8947c7914eb334686c3232989615656b9394d4f5319093d494ab51455e76a2a1257c66962c2a6c84bf8f9314ed2712e45946c3244af9585656d5156729b5f4ba8ec32b290a7b3b276a2946af4c686cb))))))))
(br 136
(br 97
(br 95 (k 6 10 0x3751529a6e92b91aaa8ad645254d999178d94945c8da664cca7b5a474d95cc491a572729a55495c7c8ab173e18b5363d7bc192b4553753555accec5895a6aa9a46e6345) (br 143 (k 4 4 0x9de0c95a4f672764d97acd) (k 7 15 0x334873144dd464399a8f0a34deb2669629b09f9da6645e3615a4c9b26a9a359156b1336864c4dd2869dc5716a706b5390e4daea28a55a9d637f1364f96e50c4394658b073b53dcc50d1e1ba2b6631b262ab53d9c28dba1acaf1fd5a6293622a9399aad3151e162ad23d6e334b108613a2eaf1baa6e3ca6d4c4554daccec9da32933654f2b)))
(br 77 (k 6 14 0xb307ba9a5649a468b88d98f2345e62bf2bc196b54cc8b45c65d657f3b28c0fb19508e240952cd24624ea2d6493a8b753353e3350e27c931275a9ed7e1134553ac423d9a5787b264af21ca75898eab) (br 102 (br 94 (k 4 9 0x7d1fc71152bf23c810b247a843e94238accb1) (br 106 (k 4 8 0x92a84b1204496b2a29e4a29a45395a58ca519) (br 85 (k 5 8 0x2cc911028f102ad0b348d1a5195ad129c5395eb1) (br 79 (k 4 6 0x53a445391ad12a48f88db45255994eb1) (k 6 15 0xd1284a28fea70ad2fd3a4190a4391e4695e5184953ab328ca7488a75888d23cad68824d964795a9b97e7b08d3993a18c87134a747acd52b7))))) (br 87 (k 6 9 0x68942628d14194eb10c5514a7589ac2b50ac091221676a293b8aa8c1f8ce3d86c9229d284b1252ad6a88b9ed2b07349d595aa668bced7abf) (k 7 15 0x2c4bf1622e8d63c89fa82a6acf1748d2b5f9cc28ebf31d7a558bf5b9845f946589562fcb15baa42dcdd16e87ac97a2475b32c4ceb6cd899d6e4665adc8bcac2466695a46d55f87b0f52b29296a6295a669ba875b2ad632715b2dd3150e4f4516f5e9626a8589bb5d556b21aabf1815657ebd28a55515516b2b19386a8a62dc9313ab693afca3c1cec2dcd5439467d)))))
(br 106
(br 139
(k 7 13 0x5794283106b915e5bcac5ae6662d4f91933458cd1b309514c38d89e9fdab60cb9d1c6693daea4e8acce7622a5bccc5795afc42ade66885364a14491b0895c9b36b112632675515e99ca49a97e621b31b5145fa433b142a3b34af9f866dac634fe2aa72422fd214ed45579214564e28e121e4a74a5094644f94e89668a3334bf2dd72cb)
(br 145 (br 95 (k 7 14 0x6b22c92a7a909d418657ab8af3b933a38cd1ccc35b8af44d8f4d061488e632d5793a2666986578932551f2d4af5c8af58ca410a9149d1316eb9336b66183dadcc72986330cd251c772dd333f847946499ed5ebd11b5ba8e93861abeaf3b) (br 92 (k 6 10 0xc34799c53d1e59d1c55eced1aa65995f2708f1cd5e258ae254579425ea3d56499dc57aae2b88a90a8f24cee7f0a122d968f86694656254a128d66b7) (k 7 14 0x3b99350c5088f6b63c4c6b06f28c9f11e26958ee3f8d68909957a3e335428f18e589865ba5448a7623c9393a123f850a453e5b88f8fea385642a2a93c4ca30eec7ace6b5784fa44a12259acb13e3651f23c7f27cb7848aba7d272dd9a27a994ad5eb3))) (br 157 (k 7 12 0x90d5c576c298a7aa2d1cb493db0d64ada624cd66b70b759858d66629fc6c17e36d6eaa86a7e2d25aa835d15789ab365556636b0af4cec2ab889c7d3d4ac8f94259c869a5756354521142aad354325690d5e6247cb1564a7a632144e7e2ccceaf298dac619722e4b15b95f438aa4f35) (br 160 (k 5 8 0xb5cc54f30d2b1278faaf534cc5ca125795923f4f50e2a4ad5598a7f35) (br 163 (k 6 12 0x30cb3424909629ecc44f54f46561535562e5315dd4db596b5e51953c9f65c4c4662a9fccc49e2a9fd4c84a9e61865a44732bc57a1c57aacc38991332c9be3cb7a4f73998b34fea729) (br 154 (k 6 15 0xcb22cb58c72cc571225ca12a7a19139f9154fe6e93927999316bda164cb35358f959132cd374aeeeab22a454b3a195f4f5152ce56b7156a2a4e4894d84d4c47d5a5f83662b2b17c895392b50e62c3) (k 6 9 0x4cc57aac4f974870af55dac55a4c49d268fd4c24e9a2fd5929cb998b0c5399638a664cd7232cf62e566b7)))))))
(br 97 (br 148 (k 6 12 0x2b656932dc55d539592b5ec6d330a32de5655abc334a92bc9faba8e4ad8e8b857cad8b47d6e55caf47e4a14c0fe8fa7a13a362c63a6e3723) (br 154 (k 5 8 0x50c50eaf2329a98aae218f647cabafe46b715747e4698a4f25) (br 157 (k 5 10 0x5194e3dd0ca1c8c3768691a6428d7e53a471b04e9b2a76ea565f8f68aa46b7) (k 7 15 0x4ac7b2b49b46c8da644c956af0dd4cb644c84d56af413695a3e8997ebd569620fe4f95ead4c8adab85c95a4257e8faf4992c64a23e991254b57e8fac56e12d47a644798ebd2c421d175e962bf8dc8c55cd9988f68a92b47cbf55c96aae6ca3f2518b4ad7eb70c72a69e23cc7a1c6e4741)))) (br 88 (k 6 14 0xad46d3641a7caf10a2e55abf24aaba865095e998bf9d8af22ca197f3b8aa7e142abc6d334548acec8631699afd4310e4626ecd106af6e84890e830e693afcf6b7) (br 85 (k 5 10 0x12128ccd4dd2b1dc7f21caf1216594e3362a9f8862ca3368246b2e4632cf6b7) (k 7 13 0x12b26d2129e59ea69ba572509f1ec7128c5cab57e4254f63c6c5191b28e423f8ee5799b431464ad7e5954123519498bf3d8ce3b8de2131b27499ca5194fb2c2e4af6586695e6b242cb2fc849b234a6a3657a949733128865abc4ee82a9ae4cd8a84c97a438fb09196af11b94b35ba2ea99afc8308d2f507432464cc839d8e657b2cf6b7)))))))
(br 106
(br 139
(br 103
(br 95 (k 5 7 0x29cb127688d549dcc493c34519764fcf71f34217eea349221ed2b29f16a1) (br 80 (k 7 15 0x13f52ca5a6a48a434d18e5397a5add44d82799a5752d3f5194e5a8fa48e846394f8b0a6aba9e8e4a7a7a52d5a95a049ea572315a86a57110b3359c8816c97d5b4408fead33632af14e5e88146511578be2bc61348b12153648a0cb6a8a1362712cd206b40a46af2acad2f4fa99) (k 7 14 0x8113528c8157a3431cd93e94b2ee3e2bc7f2acd6991463ba441f5324696a6690a58927334a1aad22a716a5881f502a31e49f2c434a6439a453f56a0c5d98e4895652ccd5193e16d2b0a6ab53a24579b2515314a63e50c6cdac5790b2b4ecab53a544899a5885899aaf2acc7b58489f41e5a5234b19ca1294c7c46cc493c355a9b)))
(br 145 (k 7 15 0x23e5da6c7728c5da2c1f43eab532428ab488912ad364a9621f485204428869b24455a557223491255195f89b1ecab50abc90a7eb185f5687b2ad21508aba6e9fb2f7b6ad8b5acc5cec8b2ed7e7f23e2f9362bcb5508ad2ecab658954657e9f156a5a562393651c5747d961fc8b4ad7ec7) (br 152 (br 180 (k 6 12 0x4dd894ed4358d5f555572caaa93f9eadb47272a3ecc58ccda2a6e95a8e9daaaab8af27cbf5fe724eccd3667f11) (k 7 15 0x139272892445694ed92d6889336668eafa6abc8c76c9474d4a75ca84b1aae36529424b9111a2a8e9f88b2ecfebf27ebeb5050d368e4fe6ba52c6ae939a69575356b17281444a3a6a40a22af27ebf9128e234a117c89af95d63e1c5353b48545b594d9aa224d5654ee8f371452c533949358491114eb7dae723354d2d688ce5424d48929d7355)) (br 159 (k 7 13 0x14d435112773509e4f8fe378b9438cb13ea35f855a847563a243f8de4397e6394d434da5115740a225fe6a21c9aa7c6f659355586cb0e8ccd6765f2229aa8e0c25d93c5d88a3095c5d91d7e4d4bf2f847e6a32e8e5dabcee378a117cbdb16465699d976bf3f82673512d1150a1abf4388fd1c6f44493cd53e7b) (br 61 (k 6 13 0x1154286afc58a3e5e97609e3faaf1f272a28969aa84408df0d5fd345fa1c2531f1ac91569064d840967379ad1f5c97e4d4992e54207f9ca061aaf17e1429aad6bf21e9b77) (k 7 15 0xa5cd464652b4d142d99647c6b5790e4f9555a57f2143410e2fda69e29eafa9aa737828edeafa9cfe196a78f8a132c9d196569434d4f9115fd4d284cb07523542a31470d47d7e0be43d3d1f15f47d4e7f2d29f23e86afd27c989da8e88d550d2be4fd9caa863ce5298f8d686d370a50c27eaeaaa86a7ce41fdb332c5f9a4ab9cad694a6b4d13e5fd2ca6a330949eee89))))))
(br 145
(br 103 (k 7 14 0xaf132ab244a31622fa7c50c675aca34c962b326e59abe8fa9ea5a7e27e4e8919a2f51f4445f3355a8f13259a544853f9b8490745f63a4e11e9931c6f49c4c8ee638df6b1639ba8e93c25669b15a4697a2b4bd3495f47d4b2baa19473f49c93daca5a4f4f3e87d23c915aa849da6eada561bd365da4ebf) (br 99 (k 6 14 0x2baacd0d4910d5b52c3793e47b2e5fd1c4268f67196a586f30e8f5728f4f156bd936c1886a3a57371422ac631beba27cab5aa9f3f09f65af6ad91517c894d9871f) (k 7 13 0xd955c56c241bcab425b2c687dabd754f28e27cabad96251c6f0fcd6b513ec3056ce5154c89b32cad8496a4dcc6a798632e556cf7b136659775752ca7cfcbdc553e30c4aa7d1f1f0a39767b30c9f8485d9fc95466728a84fd6c84a9e61d1c618de432ee4e26ea3a770930d4f2734b4563e11f2ec7f3ba4eb515e7ebf)))
(br 136
(br 103 (k 6 11 0x95a4e5797aa124ead17d195195699a43542a70a78697a156a707fa4906a13e92747cbe10d44906a721c8f398a1578ad1f4bd48ad426f1b47d27568893654ec3) (k 7 12 0x47c93e6c448962f49395e63d750f470af2fe8e9bdac11657a7e4e13e37afe7e8f9ec32c53438c63da6621d1921a56a254e2fd3329e3e9bcec23d8350d6b98b2657ccd1b29cd767e51d272cd3f6395e9daac2fcaf47cc7112b4ab66224ebf2beb6c3))
(br 157 (k 6 13 0x167139a2d1c43a56485455ccc7d2d55a394fb3945586bf3521a90a8629a5fc554b0cf4c515b5ac32129b459aa373755c5859ea6cfca197759d472738757c90cde6b1f) (br 163 (br 154 (k 7 15 0xcf4fc9fd552b4dd4b4642cd8e27c63d6d155de4e264ad2c481365492f59e8fdf42fd1f198de3d987bf0b357a724c4b363a7e9ba3e47cb5a86a715a9b232b3679244c4b36393157a6e2d57e8f8bf4dd1f3d8af55855515310f6259027d0faa2a629b2459ea1156258ae4c4de4f9862bb6b4ad5b1428caba95d2d6367a7e4ae6e8fd9c166a6a1c6f30d7e1bcab30d8e8b) (k 5 8 0x13d6154998c9c5569aada6259b1c64555a6a62598f71f23eb9a925e99a5155529ececf)) (br 166 (k 5 10 0xa5942a2cde6acf19e15b3561b1d574fc33e6b1f) (br 154 (br 97 (k 4 7 0x12726e93abc93afc5dc7c57a628fa9cb9) (br 85 (k 5 6 0x5acc753c93a62af4fc245b2428a7244b15095ecf) (k 7 15 0x11f5854f4dd3f50c18c4b60d1f3387d26c91284285378318d1e4dd27424f65193f5dc631ed83c490960d5f53d1fbf91f4fd1929f4b9c84d977831ee86cf05ea7b3715ea4df4488fa53a84a487b46696ada8695d9ca2a7ad7a2aa4ab6a5a8695d7c4ac9b5085e91aa12b5432492bb3d3d9f6b))) (k 5 9 0x10a5e8992455ecf15ec315e2cd9e5f8bb5f186c7ab757186524af678bb3719f1f))))))))
(br 103
(br 141
(br 157 (k 6 10 0x13e264b529d66c7d1c4fd3c5a94e2eeb561cb129c4fb0e6e16a5894eb32bae1a7c5ae3e8e29ca2ad67f11) (br 136 (br 97 (k 6 15 0x56d4364c33334556eea5b662b4664af7ec99875e4be66b4e5ec6331d77c18a5df5bf2a456e4ccdb5cdcada971f19b47) (k 7 12 0x17749d471626c97651d271d493df6ba990bdae2a4cdc9bcad5b57d474cdac4fd6f57d4728f6b58855a5ab1c4859a575f5acae26ed398ea3dad3e4649f2c6eea7087a28822f4adaca6221d1f2f8bd2b4dd4b52221c56a7cfab5)) (k 6 12 0x62aab4f57c662499abd29eada862d56fc7849336d650ebf2d31eb5d24bb8de49c5ab1f1f1f1450cc498fb0247d9a42890b369347)))
(br 136
(br 150
(k 7 15 0x4e53110d5a8ab63d0c63ac34b2d6326d0dad95c79674528a555515172a29647a7d77538d951447946a73e8a59ec556d69da7d772c56a13bbdd35455555170c9daa3b7276b5e4c95c9c9d8cd59cc7b59a119b6bd1d2d87372f2539372c56aaed7c63ac24dc86de4c75a9795385ac34c7586bb3f)
(br 159
(br 83 (k 3 4 0xa5d0c8f276a3) (k 7 15 0xb7ac34d18eb0a8a24f0d585453ed74cbae68c91921a668e6bb62cab0a3a6aba9ad2c98ced5a4645e9768693ba29562ad8ea14d886ab2a2a8451555196284c94c56a32b0d0dba316a5cdd0d514a2a8d7f1705d94d4323ca34f8578e6ad434bd3d8a12fd62b5))
(br 147
(k 7 13 0x16655936ad284508fc4194e31cb53654515a646ca1428eadb5949ddb4e2b55d1f4dd6ec56e9d3214ec73650a5308bd14aba5ab6958619ad2b06b2d966abb58bb4acabd399c51536d49458c97756ec256cbb2acce45d715255d0da6cdb49bd150d569375550b430b529d3e28a9929cae18e99348a72b4cd61a3c2ccb11b68a13345ae84719c7d244af08f4fb1eb389e59a1d6a618ab434c7aaa2dd162e7b)
(br 165
(k 7 13 0x14d2528c955b496a6c95961d1916d569a44163c5c9ad1cb6ab6a6c7c5acb561c94d768e61d434ed355aebe47c4c55a66e1e6e29ab1a871f0a1ad7652dec32c55a284bf3169a2fd1966cdc8c97f3518b47d5a8c9366297eaaca62f45)
(br 168
(k 5 9 0x4342d5558ba325950d95cdc63c7c63a6f470bdacb1761c8bb0e6e8ca6b45)
(br 174
(k 5 8 0x51d434c4436865365631d454a68f3957c4ecbb1eca398e53a2e9f30e8b1f)
(br 177 (k 5 9 0x2862c54d95c5d472b2156cca9365a1a8e616ab372d64a415b39336cb375562f45) (br 143 (k 5 8 0xb53653731c167879d936add159f0c75a8aad0d3b5cd675862f7b) (br 175 (k 0 0 0x0) (br 163 (k 5 10 0x2d34d5b5874d44df269d942cf969a699ab6b0f45) (br 162 (k 6 15 0x1694ed35535312ca6199a14da1deda728c2fab0dbd81b296266dac28edfab2ceb0e4d878b8c3d956b59ccd5554d98cdd5b) (br 173 (k 0 0 0x0) (br 166 (k 5 15 0x5aef66194f3759c0535acfec0dee2e98946638c24c94f6f2fe30edeb3c8d3b) (k 4 8 0x17d43498d55432cf2326f2b4ed49))))))))))))))
(br 156
(br 139 (br 76 (k 6 10 0x39a32aad14a29465a9b2ab0ae4089eb6545486b25888fd169b370af958b62bd5607950dad4328d36c706b568bb26e3e4286ea6c90ab57b29) (br 66 (k 4 9 0x26e94a1a55a8c519fc2b6536916250b1cd9) (br 61 (k 5 7 0x15686a8494afc5091f588ab9a8a2c7e526c9293657aad) (br 56 (k 5 8 0x86ab4c52845098a1a4772855ac4ac46c98e1068131d46b0af4a1ad618aaf5197b29) (k 7 15 0x17a589b2364576b162948d95ed0c314b55094e56a768f93b47e9a31cab9a80faad2fe6e8131d7a3151f2f652a30b14d4bd5094e4a57e47d3526e63af529176436765097ab15694ca6a6a18f4d5f5294d63e3b854a8d7a6c974568c8afb45434c7a6847d0258ab66a1528fab65267))))) (br 154 (k 4 6 0x63cfd1f276968bda39815163e5164f29) (k 7 14 0x994fc0c36ca4299accdc8526ea315d3493e61962c723cbd84ca3cad5642ed328496a739b84ded6849869b52c9fcad8ebd2962c56530e6e8f95d9fd344095a19ca5936a350e3e49eca28c712d57a2a48133449d86309a65a1873751d273d851d463fc250a16a54c7cbd4b51e4dc16b099baf4854b45eb0296d3c2d64618e9bc7c7ca2abab3d1d332914da398f48c5190a56d3ca2d1e533b)))
(br 67 (k 0 0 0x0) (br 145 (br 86 (k 7 15 0x14b84986a31868f19b4c9625bd4b4b52747d865bd8751d274fc55b1e9e243278b96b4312761921a78fa8b8c75a89dc25214fd2da6e4c45d629a9494852d94896a134f4fc9fc5e9b8926e2434d86dfc4269a5966a50e5227d295edd42d34d9b89dd34d95962e2f64f6b) (k 3 4 0x52c9bc5455cfd2d)) (br 148 (k 7 15 0xbd5253b2bc6929e8fcb54515d58d6947e12426962d31f1698fc5d65a2937969174dcb2a6e42a928fd2c61a6f2d22f2751e8645c8fc249dcb527c49094845951f8babea491751e4e90d0cbdba9674b415f27b3d0c968af2f5494b6864915ea4b353bb5959244cd23e66cb486c9c8fc26c2ad) (k 6 11 0xb12f4bea428ca969f9094ad3148457a3f35a68a1ced7347d615892149cc726290d357aad16952d5a93a14908a5cd44866eaaaa33b28b194f49aa7aaaa333f49e8699)))))))
(br 97
(br 139 (br 136 (br 147 (k 3 4 0x2ed4b4acbf) (k 7 15 0x5ee9b37169a6ced5550d4717f1ed43a6a6b331199993e27d064398e4b936539475fd74948aa93b395c6de4ad8eb0d5ca6a67510dd314ad29d5e1a5878f97e5351f5dcbf29ab7a3ebb9ec20d5e4f97edd99d2c23f674de72ac9672fe520fe2b4bb4f93668a24bf17e7b17e97b485fda5575566345)) (br 86 (k 7 12 0x52c6b15ebb2ac948af469625ea8c4c97b7506ea34995799c1333b2f53e5fdfc8f848ca432a34bd26433653891464897a4cdd55e7b0bf8f71f4369a6ed8498847d475794e4fca48fa62afd14b931e9b5717a12abb4ec5da34992f55e2bd8e534af4c54f43) (k 6 14 0xbd2adba289129f1b23ba5c1ddba3e92aaf29c8f8689365c97f39486464a6d29893b5a5234c6ae5a6c247caf17a5794b8fce69aa3146af835b747d28d5e4cd4747d7e7b))) (br 136 (br 143 (k 6 12 0x28c9d68c93a2c9b2eea3aae278dd93a7c7f13648d3e8f0a34fa5c4ce7635a9631976d18bb4fabc1473b60d77448a323e624ba9c59d478d8d6458d161d5da5a46c7) (k 7 13 0x4348f19add0ad374a3868462c8ad364b52f51e892ee972eea3a769ab9e27d35dfcc523050d5b475793e5aca3d2d2b05f56c6d1e41851d1edd13c5f27d360d7476894725d315385793f6b25d23116a8d1eaec704fdad2351d2b6e967544cd568ad688a3a2c6e92e91a7c91aefa34ad7e23c9b3458e167b797f312654f27)) (k 6 10 0x47a7ca3a9e8f91f1bd4f5c8a3a3f3947b1c1deae9b9574dd3e11ebd524af272ab95f471162d9371f63ab45788f2bd5b2723e9a9572af1f56a4ebf)))
(br 85
(k 7 14 0x314b116a4fd271674724e59dad62c716b93a9d3b1435853927d5a2663f8d64dab58e1bc571314fe662ba7ca3a5d965787f2bcc7196429466295a464ad508a154a7c3993644922344a13146ecf633a6d5e28c672b42f1acbe0beaf3f8d1314a126c672150e2447f28d2e2b58e2149953ac62317)
(br 136
(br 79 (br 88 (br 99 (k 3 5 0x91a2d6b16d1b) (k 7 15 0x68916379a4b5a46a395b9d15b4556cd9a6e3448b4b96750d4eab8a755f4e25f36c79394feee2d68e91c7c5aa66af1314fe8a574d14ceb614f5f2f76618f4e46f36c78a7b5aee91c9c4fe9aaaaba8693a15a51c353758766272a5aaa9acdd0d585294cf3a29aaca86aacdd0d21a4ecfc45977333f8a12d4acad64a531cdacb692d25096b4b5568b17)) (k 5 9 0x914c9165aa671f13b9989d5aafc245325aa66b5b1c638e64ea524de32284ff17)) (br 76 (k 4 7 0xaf58c5c91c7c8f29c15f2345d62c7) (br 88 (br 145 (k 4 7 0xbf4fd2d49c9cc7c93a6e274a35aabc5a916c7) (br 157 (k 5 7 0x47c9717e5acdca714b5561ab09874fd554d68a5a66f17) (k 7 15 0x8525caf29ca32565d90e66d8321c6331efe15551467b329663ab8bf376d6a18a1e6d835ac632e8dd18c8725cc73387f31cbf1bc5de0d6b18d5a2969598d6b51c5c5f854abc4e9a498b0a9baaa2bed29fd145accd4d916519767f0bf509521b9a24e9164d9465da1cbd9764e4bb3fa5e2e7b))) (k 6 13 0x7a29a323fb124a425cfe29a3337274f71726f2322e9391bc4a1c45a3c9189d4de2e45f12af22ec7))))
(br 101 (k 6 11 0x12e3d8bfce90e8cca56f12e459462b8f643ae447cae3da7437aee2fd1f2bb1c1bc4b27298ecd9d6392149d3332a32b093a9f) (k 7 12 0x27e9731c9f2841ecfe909b221d8e5d85ab75234d822536c74a49d4f87d31d3b19335a56b926d5e25c9d2621ecb14bae4a11293dafc58b1c9f51ce4b289f4f67215cb127d8e50d754c6524f565464bbdf572246af27cbfb593f09fa1aceddb08a1b1d292bab9ab96107324652972fab907b596525ca6eaf0a1ad74b2bb1c31f3a28d61d989b3fa7e9aad))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

theorem omaChildProof3 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
