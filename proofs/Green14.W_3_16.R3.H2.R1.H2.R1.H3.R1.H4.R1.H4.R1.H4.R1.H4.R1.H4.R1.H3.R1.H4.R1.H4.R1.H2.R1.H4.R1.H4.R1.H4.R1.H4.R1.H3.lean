import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 0), (134, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 0), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 0), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 0), (134, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 1), (112, 1), (108, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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
    ClosedState 115 238 (0x400040800000000000000000000000000, 0x2afffba000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000048000000000000000000000000000, 0x6fffb2080000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 105
(br 91
(br 149 (k 7 15 0x30e52374b3b7af2adae4266531117730d3b48e3ed126288a121cc9d43459d74cd948733371a07794a22dd294b3b7923bc83351194cc54d48cb3222ddb294166d5f4ed2314e5ad326896b29adac445caf5c95794826a9da284cf41629d2656614e598fad110a58ae54a58471132b1445216eb644bd729492988929689b315) (br 141 (k 6 9 0xd6ad8774fd173d8d96e853ced2359c041ecb3376021cdb30d27eb786366e9ead866acd3f5ee764fd6f1bc51cef1e4ed5bc19871f) (br 161 (k 6 12 0x1624553f2ce5a6ea2e9095b2ce4e11aab91c0453a02a8a4229220732b0ae62a889a25bd495156284cc420290ae5459d98691a7f1f) (br 173 (k 5 8 0x1454bd314f4b327b7b2024053d4c6ae404992d69a2430d4c65e48cdd4c6233b) (k 7 15 0x88b2d9b5dd2f55d3f2ae88a5eafded8b07123e8ba4696c052123e66cc69a53d6d5553d4c6ae4a4ab253494c6222530d29294cc65f3b12d475494c521a6a5e88dcc6ca2a535614fd5780dac9eb168f99622a6e96701253315cc51622a6c7e7763)))))
(br 97 (k 7 11 0x57485172589a315212688d19e8b7ae5612c3213462a94ab43449d9e91358c4997b2b4ee522e521505293462a2de8acad0d6ccbcc0a2a6c92931c738f89da4693ca515988a1a76b136455af4b580c449494e8f94a80a4629d1f398a523e73109445016e986de22284c7d6543491c044ccf6ba36471274b150491b451122284c7d0b1b) (br 88 (k 7 15 0x9942455a468b855b450929cb5518cd2b533432124254e6896627ad12a222d754145d092d5464a494a466ccac4f6528bb75332f1416c8d95ad2b45d2384a4244d2b9496b2051710a278e666c8e021be3f1b13b4d5274c51746ca4a632380a2a2629193b8dc068615a6eca6566caa22d484a4c4c53f94a8a63c8e3f11) (br 94 (k 6 11 0x112ab24d57246599564062eb909380a428ba65092568993a2ac3fb072345e028fc6c212a0927295c8b9375b25062b2f1172bcb316a45a2ea0aae024565698c44425238fa7a4be2aad) (k 7 14 0x3452107b9790e91997291a291c7c91252a8a3f1108fa267b48d17658b32d63688b6429ccb94a2228d4d32d118a88695e8f214486929e8ca5ca1acb445b24e842c6d4d0815a99a5cb2c48d494c56a66c4602ab0cb5c95a8899a638454a798a3e2b4a394ae488b654a93066ca468cf6562e62648c938f89312a504919e8ca68b649d196444915a83db2d1b5c91168c055699)))))
(br 137
(br 147
(k 7 15 0x8b30c6ca1294a644c50d4553d27b8980932589596889126459b44b1949314ad2f5354384b5447d232ad724f5358493d4be52ad0a747c931ed7b0f74b2632b61894b0d2f4592f59b044094248cc3ac9232ad2f4c9354f467b0497a665220291b0c61cc52f2ad724dd3d55d434bdb2262c33544493750b3cab48e12cb)
(br 154
(br 141 (k 6 12 0x284b911f4f5a22b53db4972a6d24166b3a56a5a24b532d8618c5729d562f4c132cd967ca40c31dedecfa4ae65e9960e265b3d3f6ca5309) (k 7 13 0x9ecc41a31533e62479322accf80a126cd0c12e42af6c896ac333ec2404cfa6b045599e404ad6186194b01524ab5c8cf608c316a55ae66214e5ab04b9366523653d50e12cb08ab0d6b1a4892d6b9808b5c04b94f6922e6624acab68aba32d5136454d6355af69599632eba23cf6132f))
(br 70
(br 168 (k 5 12 0x1626890aba893296c24beaea30deaca6484a52ad534295864596630d26c1252225b2cb) (br 182 (k 5 11 0xb50c1448f2b4af2ac9330129251602d115946cc196aaa3062a8eb643551b679b309) (br 189 (k 3 5 0x101304d136509) (k 7 15 0x67d856b126b5a472f5348fa2a80a12d5252679614be026cb2c2f2a4932acd84d1809b284d0c6aaae95a5aaaaa697a7ea4a9a4c50142687b323a9da5ea9a7ea4a9a4c509a1e944fd4597a9a4a5096a94553549284d965901305594c4d9426879727ea296b48e5e405096aa9a296a699b013659626268c04d94268789))))
(br 63 (k 7 13 0x27645ab64eed6a6b0445b5425c85619aa67b2c2b237ceccb08b59cf64bdad864c50949931426461b31b67d0c345096a898a02c324d8233d098d8c3354cf65dec96a3630cb529ca198a9245501688cf849b36d0a333e862f6c32cc9333d8230c8124c992f59751) (br 161 (br 42 (k 5 10 0x264c136451a366cd2446e5aa6aaaa492d4be8a9ec04609a222ed2a49733127b09) (br 35 (k 5 8 0xd93048d87396a468ac045ccc5090f65253136676459376593b4263663) (br 28 (k 6 11 0x33cd925a91a2b014c46c9aa98c245691ba4ab222561345154f602247016088b2b2d19891b6c91f3661263) (br 21 (k 6 12 0xd930430e5a8da468ac048097331263092b2195155848d9aad124697cf60254562236aca4701608cf24c6aac49ec06623051b6c91f3661263) (k 7 13 0x4cd455911544915b0899355a248d2f9ec0430c9980899a8ac424d2380b048a99e49879344b530d62186894f6033119660a36d923e6cc24a8a2a679b26093f4dd1b1872d48c68c5602455012e66236531849c4456026ca6284896a2a9ec04b112380b0460a36d9186459a331424c61d))))) (k 5 11 0x2945936429298a8ed652531ad8932f437b0e7645cbc2b58757132509b284b2c809324c6134d))))))
(br 141
(br 154
(br 143 (k 6 15 0xb32c45aa8ccb2ee2ae9bac29eddd8b2a6bbdb4a9ceede5dd3bd2873644cbc08d1506bac31b294a922d55d9dad6b72ba668dd94a92a09b2cf) (k 7 14 0x222d158432e13551a22aca358a2349375432aaa1961555435c92d689a15a54d29b37a4859a876f65ca1a97836eb64186a9b3d77177679819fa9b37848196aba92b4ab58984b3e8217250e04612d2a6dbc4dd2db2504b1609bb3d2ba2f4d9444cb1bad0d265729))
(br 161
(k 7 15 0xcfc9a964eeded91b3651413659f5b2a65994158e6e5bcaea42a2d34a2b04a4a8add28aa4da6762acb71565ba936956ca4b3e5a3076d17390a9b590ff4f91c0429a6ead33b33caca76a7c8e033d2ae9f9b22a6cfb79099ecac2baa544566519414242149745966be95dc7ced866558b514b4aba668c33b5b853d454fe225bd755b4892d4975754553d4a53efac3a99655055358d9f1f)
(br 91
(br 189 (k 7 14 0x33c9b08b4d8fe39aba66d8d9360c4da0c1cc436793a6c906ab0d13195629aaecdcc3abad1d6d4f23f3f336ee2c74126f093355d97937405ab574a7aba5fc7c68b2aa0aba217276f23ecd9dacc5e692aa956ad8ab9ec8c849964e8a760cc0d95b726f9321a959176f1cdb248d5d1ce02c3) (br 182 (k 7 11 0x3049d95dbbad71f3724f7325357528299c48a7ced41bcad2506b20f65cd673b4fd571a32f48e9301091d2559809595a549688d148e1260b3c41860a64b92d4a56194b1cd365595b58d4f6dc476764365f6f099b79823f8f44767697e04b7a7667a5f4b25e679cd66d9) (br 210 (k 6 11 0x27aad923a7c045ca12b1a931f27a609a2525732b0736cc3453c6c93d5ca1491986611735d292cd808a330ccb27667ace3e26549296d98684ea8ccb25eb32529eb0e5797) (br 217 (k 6 11 0xb9a7aada9f011498099e5bdb30d14951ac62c73b5dd66619971f0cf5259b4bca75991f61cac14659a4685184cd808d9345015061a14f9fa8c53e7667acccb30e3e11fbba5eb330e5797) (br 224 (k 6 13 0x599872b2e632d659d99eb5b071f1726cc34a4ab6aca9f0120286a3e47d0161a7a10d51e8cc632d09c1b265dd09b989ea56b7ab6a5ddc9ea032f27a80ced66276a7c049db1ec1ad71f41a4797) (br 196 (br 128 (k 6 13 0x304a0a5abcad25cab2a48a32cf6e8529e7314fb1ae6c1dbcaaa7aa4ab6b1a9eacd741865268982ac972cd) (k 6 15 0xa49a230cb36ca7a28cab32cb367cac94a5a9ea22a094f32d659db7e2e73bd393bc7b3667873594cbc1868937295052db5c7c908c1dbdb30d)) (k 7 13 0x919862cc88a5aa4e05b742949181a4ced5753c61b7829e76adacccf4b6ba29f2912348963492e59b010a7cfdb75bd4b335464fd8665826d0b3b334cf59c7c223294f546559963653d618d52ac7b66cc34bd672b2f2b4861c05215c861c04b9a48b9dbc91d2db30d)))))))
(br 77 (br 148 (k 0 0 0x0) (br 196 (k 5 9 0x10d27a88853db67648cb6cee422d6a765d2333e5b012f66ccac2fd4a379325899e445871f) (k 7 14 0x155525093749b8e6a5b6452db38d1b30d07328d6b67aa68ba475b14967840a46851cd4b6c9625058245d5384cf490a6eb5a2e61a460d67f29e764b5230bdd4d7328d4f3bb68c348f822475b25a9bb3c519869ba9f6630d1727aa7a969fc8cd5cec5199e8ba9f4b01149528a54c9625ac306db53679014251161c7c9685e95653af7019d8c3aba8bc05414267a33d6b45e5630e3f97))) (k 5 11 0x1495950d304444cfa4979a2959266822ce7e9692d91c042958665b642c311295862059f1f)))))
(br 101
(br 149
(br 108 (k 7 12 0x18cb324d1748c94a6e9093a0cb615067a11a8f275375089d2bca55ca1ab7141485095084ea46a1a482aa12a19e846a8481485114497286aaca18a649849d853a13a57a84b5255564d6529ba1acf109388b94344eb7642608a69829516eb9a0a22c3) (k 7 12 0x26b291865b8b74d6522267a26d9f0916e91937524a0c859e485315262a9e8b72acb08a39ba8a55b3ca298f1f84a842c2814dca0c359e30c4cd067a31e2a52ccd262b0a7a6ecd652c113513152509485867f2dd238f83fb0d1724e97c84c18a81e53ab72c260cd652b9))
(br 145
(br 134 (k 5 12 0x26d3d5aa2e4ab64ad12d49d2f80a3e9e93d94a4256a6452b046caae3f9175badab9) (br 143 (k 4 6 0x3546aa5288acc94a8a631aac7) (k 6 15 0x5b99a56c3b1dccf24c3daee9798cb71668d5585e954b71fd725352f29a97cf5116a93516f494f6524d52d56d115352f3558f010c780a8a424c3949293059f31)))
(br 157
(br 108 (k 6 11 0x639ed371372e686299062849959adc2e6871721a9309d9e8b732a5212b1f5c897a4e9d808b52dcb986b0c2cd425c84f25caf80a1aab) (br 96 (k 5 9 0x4ca1a8ba4d0129c9b8715ca1a14a5ca4286a2cb394b0c48652a298ebd) (br 92 (k 5 8 0x4c54149c6aa631f4348fcf45ba4e4866b2917a30e4e558992849d334af5b859b0cff01) (br 80 (k 4 5 0x524dd1aa5bc7d3d28a265ab01) (k 6 15 0x3290263c7c2ad7a6e93a6689d52855a524b93aa53744eaf4d54c89d14a6ea64c22f4d2097528ca5e9aa99388ab1325ab54b7374cd3c9630af41dcc20c995b8a755d0c9328d0301)))))
(br 173 (k 6 11 0x33c9345cab1568bc9c9b13747db250a62b705962f274b4586da9eac72f8091540662136d99ba3e4c53d4049bb649bb059f43) (br 177 (k 6 13 0x12f16e47d3d4590d97e3c3b19e9796e9ea1a77135c1abebb9014365eb325eafa7a8fb1c67d9ca49b26089aa9f153756949d3125abdc7d37b592d4c6be4c4a096ab5c053733e5f43) (br 181 (k 6 11 0x94a6e9a96f8316e67dcc67a2e55a8c988992e5093650d4dd1f4591f27b0c5bc7f5caa28492d45d2f0ae9ec2733e2b27136a7cc60212ed9282a49b2cf9b93724e9a9278f5eda333e3f43) (br 185 (k 6 8 0x26a5be0d770b761aba84cbc9ba9e9ea1b17067c9d2d4be024bd17545151aa4eb3e6222ed933e6f43) (br 189 (k 6 12 0x26e8fe0c3650167aee97acc4d5214be02868992e4c19b8b998b0c45d7222e67cd53119e98c9d2d2dacaa632f808c126267a75ba45c475b2cf9ba3f43) (k 7 13 0xd98f6559014de5ebbacd171825855753567afaee435019789aa5f01435378b9294c5674d44f20298cbc4be0317d1b0c2cebebb98e4f5378be4c45c679176ec9d214b496d7c93cbe024051757c60b3e6208ee3db21b38f60b3d179b859b46c78c667d7e3f4326e9a9314a4d94690d2531f4c56e26a97c044f54f8099f311616ccdc2b66e9e92667c7e8783)))))))))
(br 97
(br 145
(br 143 (k 5 9 0xabb044aeae1cd66b715a68aa26c98280d0c98a56d51aa9498f11) (br 103 (k 3 6 0x4a5313753d4050d) (k 6 15 0xd93551110d4056e456f6b693d9a93d5ce4e3653d25715cb9ac224bf53d4b4ec9b809018690d6ca524a6564ad4950e2a304a32b4d54bd299ea4c5ad3b26e029e8c12b4d5869294f6567f)))
(br 149
(br 148 (k 6 12 0x7f4bcd525eab8b1cbd576ca923667652c738f9978892f55c9da3f61afadcb08935ba229b16a54d495d5692df5557622585112d58335) (br 108 (k 6 12 0x37acd3f454a55c9a21724ea9b211c4b16ea1ab70b9acad216ac5aeab9a0b044b55d6893731dbb11) (k 7 14 0x3452f42468b5426d566ac44c121a17260d0c5cd5cd59094355da21734d3445cb04d59885bc84d1a489fd0e124d54349cc7356231f29218ead1f4dd2f4d52926eac455a6e6aa26225e4a196f4968959608c123e96adcd116ea6d24555cc545c932375cd68453486adebeb998943355574bda2a489a96f4326a5bcbe133d)))
(br 165
(br 161 (k 5 8 0xd94556f33c609aa51c053d0e24d92f33ee640692abcc4405212fa4f4ff06b5abf1f) (br 106 (k 3 5 0x11a935f5591a2b7) (k 6 15 0x2957556480daea2b689baf88fabe9b9ec672f77f5d56b9392931c65469319ab046ca3e282d948531a6adc2dc9345aa7571314dea24c6be4356e4064f2f)))
(br 169
(k 7 13 0x2029edec49e3e80dac5ee6e4e91e9b12733c9b80a7aab14325e94a5c6a9855d49e024049d25ed95953d24e9aca4a8a869a935bd946a79b89ab057d1294dcc75fe6aa8a4f111695c93b433563e14ac14bcd55661b3b)
(br 177
(br 157 (br 134 (k 3 5 0x172366c2c13552f) (br 143 (k 4 7 0xd527a5c95ab511c1ed16c79669fa2565) (k 6 15 0x16155e528aa422655fbfaf2b69975bee65767a354572ad6fa1a93010715c9432e556275514f5aab098e4d65331286355432dd2f598d55be2e50cd5d198ebd9352ae97ded1731f0737))) (k 6 12 0x12d33cd947d37b5a5e8ba2c499aa3f99e9bdeca2a6e9b098c4557524853659e6adbb31f6b156deab))
(br 181 (k 7 13 0x4556526b290d52e62a4d5494fe53310d59492f6cc344fd824fc5ab1d37888b96ac7c64f46182632d96f518765bd5d49c8aaba9389c7b4595d49c7f0f68bbdc0467a7e8a8c7a7edd93a9bc54b7a4ecf9885be6ad18d5bdc545262a611cd5d17b8aa62b8c9c93d9e021164d862edeaea2f97370c13756925d16b9355a34fe3f43) (br 185 (k 6 10 0xcf0b9979aa9bb36c799f7b11e9b159429935ec8b938d94055d4569a2bab749e5e1168fae545101988b76ca768624d592dcacca5aa5642d51659a7f2951480a628fb5498b1e233b) (br 189 (k 7 12 0x98a02b912d44662d50fe6794f371726a9013666e5b22a679b29e899808aaab0cf9ba6c354c71215ccdd498aaca868306b74d54398ae498a6ed15267a2a2a6a92a1a5e88cdc60a5f0d6c8b0ade9ba1ab717286b04ac96ed512726d566ac46033b) (br 193 (k 7 13 0x5726f1f1b24555d5bc8fa7a86a6fa516b6d5b84ba2b374053d29b0da8890d349ba8a63c449ba7b579a8534dd2f5fc9ed5e4e172a293a6aa2c59b46c7a2fab2de3d92ea32ba4de2e3191718c76db94669f1f93a1cec9a88d4bd1d4f531a1a4e86943434aaab) (br 157 (br 161 (k 6 13 0x2ac6dede5bf565be9eabb362bf1fc5b0ed1a2c55844b176f61d574596a55d6f2d49f8f2929a8d5514b96aebea7ade0472d776c5dbd4f45acc49eff17) (k 7 15 0x1290abd594657d2f45c04569466aa5f0d4dcbbb0ebfabf1f0459174fc8b4dcf651b06c216aa369cb726e98d3e22554405174f2ded194f374f53fab97729298a7b6f2df3797f0c6c880d3d1f16f59aae2ff1f9fa2f972ffcf11f4f5014de9e86f042151559a2ec7a7fa529eb2a1a5adb56e16f4d4457f55d3631e63a7f6155c2cd3f5bcbebe5955957c31d5e4f93)) (k 5 7 0x11f33d170ad4e91e33e6e9b4bc2c4d94059e62c5559e5eab)))))))))))
(br 89 (br 157 (k 6 11 0x31e3e6ea631129e5ad346aa8a55d0c3564268a62a4a22444d55352f8a8d55352f5267a0aba1adc5bcbd116c88892f8a99ab71fc9b4d6532b) (br 161 (k 6 13 0x1aaa9a8a7b62c8f92667d2c33e8a4ea6c33c9380aac09358e5e91add11305b248e2a2dd238f853956a4b446ac44d967cad37) (k 7 11 0x44484cbc9ee2c97a22ab2125a931889829b0aca82d94c56e4a494aa6732acc78884a6be88add232f5822be9193788a9ab72a7276a894a2233c5cb6682214cd455a24f4d94a612b7149446825ad7c4255d9ea2b3597cac5b95f5dd536a8d910d1cd5f5bca5154d65e19e6cd055da690153468aba84cbe474b))) (br 145 (br 77 (k 6 9 0x14284a629eadd0120298d0c9494329b5b1ac938099e98c44344c158932434adca56e345174259ea3) (br 73 (k 5 7 0x4445ba6488c5c256b78fa5267c243e9328ba12ab) (k 7 14 0x34450d57445a25aac488c5c8711f18e869923e958a1c049d4551a1ec6b3fb54264d12d676ad835ac515a5821d3f5889ed1424b6345093d93f3184ec7cd116ab14f515959158badc54d3f45c7f2dd35358a4b449ac24b545e5654d174ae96cf1b25cada364cfa1a6a1096aacacf2752998a7a0573199f4327aa1a5f274d446aee4c53d6a86ab44b597a9ab780846b552f25e6c93a67ade1aab))) (k 6 14 0x29244926519431115a5baa651b450928697aa66a946b116ea99475b142a491258a422874968868add495cc5498a9250e133d053a93431cc52ae4934356e0e6a9b4622d926a4daa729))))))))
(br 141
(br 139
(br 128
(br 105
(br 144 (k 3 4 0x50d552f4cb) (br 145 (k 5 11 0x3162b8dad8b1227d3f4ccf46c9974d435110cb9eaf2b3a8739) (k 7 15 0x17f554354f37421a3fd3cbf9dd349cd4ca7d2c9cd1d4529ea2a9b4314f5862a6ed04435595554fa095588a2a2cb3b5555950d4f9ca8b3f13b32e9a1633b16ebd32e2a4e5ba2f67f3d17e4e5554f5459fa2b27)))
(br 147 (k 7 14 0x14756457646c9a7f432876735e9f93b30cbb3f98f551866cd3c9d93f4ee8632f26c18adb65651dd3b61d149d98e6ca8b0d061d3ca2d0c63a8b559cc4466861a645da86d96e95355543678bb9fd046c8d9a796d2747d3346698359664795e4b9aac546188b32cbb30c8a32c1b646a1aacc32d832d565cd0d232ecc32dc9ca6c619fd3b3d) (br 91 (k 7 14 0xc32ec458259167f1b26b29d4629d864bd766585655b2ee7e3f27cbf4da0c65b2e364cb618a72accb13f53a6c6caec30d23a7ac6ace950633d3f6de86412b2284b19c868a9491604a0d65455b5b37514351885284bd6089ed3e461fdba30d4a99) (br 161 (k 7 13 0x445631b250d1422b8f479775153e28b752e78b679736ad47a7ce453e733f08a51c7f2d93b3d2f25cad25669a565699e8c1b56a3a7c8f2d2accfd8b63ccf9cc8c26d61ac959c78716cae665c841fe9e2fe519867f61d3f3b) (br 77 (br 196 (k 3 5 0x4449dcf54148539) (k 7 15 0x4ed2116233dab51d8320d43390a760e73a924261c7f19b3f19e728917e378a9ce59e4f87f20cf21969dce4cd19d13992729098b9dda4a7a82a2a4291a76acde453cfe4fa7e99169265995e67690db44fcb1d3d0d5cd614f67397)) (k 5 12 0x2f2c4ab2b4a5f4d52c97d1547504a2cfcc593323))))))
(br 134 (k 6 11 0x3045d96267c449d28e69a7b3914db6b125364e6992734e8a1325d99667c9c7f186b2a3ab6b12b734eb24f58369451ae79751c4f547559972727e44b069eb4e72d9) (br 155 (br 161 (k 6 9 0x23c5c9a29f2fd3f17e4f8a5b667f5b2c29f97f58d3f88961555639cc54aeac65fcfecf8ab32d3e364bb07c5d9fd7f47159888bad85b2156d9445a2cf) (br 154 (k 6 10 0x29ad12e53d0dd4f5b3410dd345b23659ea3c842e66c996a330e7a365a2aac245357955612cc932375b311) (br 91 (k 7 12 0x33d2358c50972335a29ea8c28ad1375b29eb0c33a6ccb1416c96348d73246cb246bd848cf2aab2ac296c54d9888d95952323acf90db441b26c18d92133d61a461768ab0ca31b267dcd23b6f044da464746c93a99519236586e972d94b4cb61ecc6e9a25cd8348e7a14a67a2a6eb646ca2b091b311486dba5) (k 6 9 0x2f5770933d150a3689bad90cb8498233c8988a422aab0c55470a7609633d9c93212d88de55928e8aa7b09486da9b)))) (br 149 (k 7 14 0x162679159cb043092250cd34a91254c5d9962647d51d85421a65b9973d9c98b475722c4c131ea693ab1d05bad919e16eab1fcbb28cd3183416c8cf1575914ebb26d42d113549eb60b95596ea1364c3354bd32e2a26cd31c4ad32c992dcc36e829d426c996a354cc367c2453ca7a39434bd350d3aace62a0da2ba8cc350d9e534a0a9a9cb74535396ea55b311) (k 5 10 0x5897665b0430ccb938b169852b4c529325093ab751d35a0b646997a439320f74334d6e6798709)))))
(br 105
(br 97 (k 7 12 0xadc9d6f5ed6713aa68bb1dcab23f1e4fcfc9ea529fd5ca1a6a9e8acb65114667e4ad3fabacf7717e1478f27cc78face47d65455199fcec84a32454a72ecabc7cde4654a4551f9a94528ad947cbb88cbcab915554a756e5f6b) (br 85 (k 7 13 0x29e02b2a2b3f135cf8b318d1d17a5aa7d2b1b25193edebf87759c88cad7f4749f478809624fad46cb467f47111ae8452cd4d689495354555d4784cbca3aae162b321c9d9789da8b2f55f1e4befe29d154051f6b) (k 7 12 0x8943562d12d49fa64bd28e5e91e5f851d6ab129e7e8705fa1e8f6b49c5c9b2365a2214ad1665a93a7b588d13650946888d747d4250e344339114394d374deb14c8589766ca6458c2458ad57b2f0896891127b0911d68a7a5f9114a539264a756d1d624257a112d110123b494a5a25396ab11014f6ba8caf6769f)))
(br 147
(br 97
(br 151 (k 5 8 0x55c9ca126d19e5dedc9fa6b751765586623a641d54e5da0d4d) (br 103 (k 5 7 0xc1176490cc751764793fb70491d6d65ad4bc7e84809a375) (br 181 (k 5 10 0x5e2792ead94e4dc419bd8f3fdbc3fadeada977f22280c7c3787ebf) (k 6 15 0xb2a23bf057c1c7d7f5bc2233f67f0654cae7f23cbf135c1a7c536aeb3985536a66f23e5f93554d3e54da137ecca6ab2a9e9c5bd7f47cbfdf9534fb4f9b14d61e869595d9faceabaa78f))))
(br 103 (k 6 14 0x25e5b08d2749169d2f2d89e7b27c126d631b1e97885366a6731a2ba8aed09fc58a12398fa5a9a223f424b8cd2b885baaac2c4d95a8b3688d984aec54d2f2eb6d2f52b5a8faae92f36612cb) (br 79 (k 5 8 0x153212a9aac5f85a96cc725d574729a4ba2a8b28e84aa6cb) (br 61 (k 5 9 0xb306fb796316c9d2cd4d9784789f474be7e2ed7eab) (br 85 (k 6 15 0x54c59aba45a12689853751537a9b2f2a664d155365f8f1096ea2aa68fc2ecad32e5e5f1475554597dfc8a8b69ba9a8f2ba689092d4d13668e2cd4da9cfcb586895a47dd68ebf) (k 2 2 0x2a6b3))))))
(br 140
(br 151 (k 7 13 0x5249e97651d4994a2a67d7425d7a4c8b3264b5334bf559aa264a73554667dac5253d809b254d9e5db445d966658a134556525394693e4c8a15e9ab0922a6c929364aec554e2d74954d376789d4dd76c3) (br 159 (k 6 12 0x2ee9eb07351aa4f909574d14f5355592b27d3952d465dd1c80a8f530a32670e68cec9aaa69da22c3) (br 171 (k 5 12 0x2dea3a52b2ac2aaced49514a489f9dcf42ad4bb78fe0d15ae8ea2aad7e61cacacad737) (k 7 12 0x26aaca96cf0bf5fd86539652acc367dacaca973b0bf4391e21268ababf25d5627468abb1529d3e424d11aab293fa112f8b2bb4967d1c29d4b6195d67a76132c592e9f5fc5992e51996c5b3e8f772b25f9596793e5667631f3b26437b549f0a32d7422d5093455da4932ab3424f56554cd5a48a3c5b3e8f6f14735553b791e23d562ad3e2ed8767))))
(br 161 (br 103 (k 6 12 0x4d57b1563791e5d9015745db44fe344734f8acb449f8f1865de0c445015a897539932851168d1cc5aea8e9114e6933f2229498f60d53a4aeb1f) (k 7 15 0x27315404a72ec9aa7a949114d6ef1f59c47d5b88cfcbbb1f5717e459966192e379c3bb88fafedec38c3abacf5322a25cbf22cbb2f4d515d88a0294b0c8097a4a501619bc5897260a0294a7e3eb38bfabcec8fadebface31a2d96a51cdc6f146972fc8b32d3f4714913e424d15fa368e1bc39b39294b537ab828ccb63e8e8f0b125d8fa3a7d7f05e53d5cc654e7eab)) (br 154 (br 143 (k 6 9 0x17654d5b6199ed10d15e5125e5994c96933e926cc44b5ac6a9ab632d7a4f99e2c2b4d4d55515492de5dd6d8729) (br 159 (k 5 9 0x2aa6eb65730b984982bd4ed612aa84ce44e59ea39b311) (k 7 14 0x424a49a2143492ded184b3c426b6d92d658c65da55d84ac33d29a9cc54439322fe761465fac53e424b55e909344d94446ca8d9e45858a1cbd4bc36a92cf5d8cf658dd2e53d344889a25c9f44f91f9b1a2bf55d1c6ca2a4bccb27caba3d9d590c38a8c3156bb90a5ed1e121425e99709679555dcdd6c86cc554db098233cb9304d9ac884d1d493662337))) (br 132 (k 5 14 0xabd1d6b5965f494455d5655551451e92aea8aaac7c5a692a2a232b2b33f) (k 6 15 0x22a96aaaa2b64c11498facaa2a5697ab66ca5b1108aaaaa6c7c9f5fd775bd6755d3f9d9155365e294a2c465b01))))))))
(br 143
(br 137
(br 106
(k 7 13 0x4552d1094492331284c14444254532ec632eaea58b7b265ef0f4529a9ea5f6355d4b45460a532d5dd7c1eccbb18cbab8b332c68a8e9656d4b9f9294049fc4577430cba9b06b5894a4cbb32e8e32c65c259e1eccb52c67aed8727)
(br 136 (br 147 (k 6 8 0x21353176b125263a9445b1e4259622ccba3a7c2d67b56d662d50965976cf2d626aa1dad1665976c3) (br 159 (k 6 9 0xb334c9aaa254502869a75b22e499866789330ccfa1a6a69aecb4932099869bb51555b231e9231e6b3b) (k 6 15 0x15714d9ba5e98a52bb31c9498ed3129aeb2ac390d31cd98b8b356c25da73b109b6836966730fe81434f6ab89969aed6222497276b14f856c8d5b30484a2e5acc57a21abb31d576199f45))) (br 101 (k 6 11 0x22f094a4c140428b514a5b228a89616028aa4ea513253a2e34e129f10d80a5298893a9c9f60a2e49e12cf17225c459326ca36969a8c2c05093664ec3) (br 96 (k 6 11 0x8930ca526425a99bcb1244ad24d573010c39a897aaea1d154b27aaba873fa8a4ed90e65155731c69bc93f516d249d73312a297a7a5468a51686514fe9a89ab0c9f33e4f29) (br 151 (br 76 (k 5 9 0x4dc81524a2b02b4ac2d92e4a2ca4abc045898709) (k 6 15 0x98cd55f50ca2d4458a4d570589eeb6d3162546ba8ba7d151a65dc242eeae69b0cad88d5db3c16d525765798eaba34619167134e124262a2e65aad056a347134e1218f494065a85)) (k 7 13 0x2e468a7f490a54ca635111ac4abe698c351e4e4f92767c2451473625125152d6c8529b258ae45c9cc9da4852d629345c9f30ccf80866b4cbb58d572d74b9496b2965dac612524810b3618cf52d2768ca49b94b49e52b90a5976b191a8e8b94b22d3e5ad8709569234ed4745caba9684a7ec31629f1a2a51625097230ca568ab53343))))))
(br 105
(br 136 (k 6 12 0x9fae6b1afa5fdb551515b7a045353f4252140d4ca2a2b2328a4c53fa9931919cc485159d93bb1a46c74ac2c4a32de7e375795a68297a570d) (br 101 (k 5 7 0x404b91728aa6291adc90961486325145118515485b2a5) (k 7 15 0xb9172a9ac49f28ac315390aa2486628493f213455f553276864c50928284adb43b0ab40a548d7645d0ca1ced2b52e8ab794b48d314aca0a0290a7f435fd728682ee7f4329b3b4ad31b0adca0a6229a52a649dadc53696a39094d4c612242b931c9d8aa5b2f)))
(br 101 (br 99 (k 3 6 0xa352d2d2b48cd5) (k 7 15 0x16e378cee1b0f430b730d1621816f9f6196ba9a2c6e2ecb612629a2f0e16b8c87b5ae8629aa661a2c9e2dd755ac8c9365be0db326f4354d233389b21c8d2026097293264b7354c339d2c678a557ca3a46b5c646186e33a6c8da5a8ca1a569686ca0284b3c9913a86a9491ade96af0dd8c96e52cd528d352dd7654d2b2dd5f6f)) (br 97 (k 7 13 0x213635bcbb0c9a0daf2df375d86ad8e2ac391563911354c70b67b2dc354b6d7a8cbf9fcec5b88cced7d2de5e6ad2c4ed46d394d69d76c9a969f93f5bafe28b634553f88c8c9598757c2dca53f99f375d8932941badc5ba2e962fb4b14e9baec16c9bad8cf8b627e6d8748dab5d9fe7f43) (br 149 (k 4 10 0x48daf61e8abb31d6f2474b22298c552d) (br 145 (k 7 13 0xbac64a2c250128a96cc48ca1280a629b21280a329fdfc809016ca1228b635452d98d340d99baecaf24cc726e8a58c2dd193557663d166217abb9f8a69b3373562b112dabd9375153615361d5f8c96d88d151522a2dd994649bc56aaa6c25765169743) (k 6 11 0x1ab514649bdfd6b4bca5a6e6a93ab725e5ba4c436229784cd44b94649b6a96f4dc7f5ba8c48622a6a5e137114bd62445ab5326e28ef658f365f8d95a4b98ab0f43)))))))
(br 145
(br 139
(br 101
(k 7 13 0x41a8ecf63c8f53d5f0d654cd567a8eaf10967a9eaf860b3d5e6713980a2a2adb2c705ba3c4f2bca99aacfa5aec16a8f80a2a6c8be364c167abe365150c1ccada8ab3d5e272a6d1d5b24cd94558e354b72a64ea1a6ab3d5f2bd77270545033d435b22ac9f17286ade028a976d3)
(br 136
(br 138 (k 5 9 0x4059935495b1caf97e678afce551b1b0e578a1ce5513667e3658f37) (br 128 (k 6 11 0xacd344655550d76518c1a9ad0cdd8b9f98e31da73915e639a61573754e7f5129ea3a7616aab23c5ab54aab1e724e66327) (k 7 15 0x4dc58c349badb19127545435593669a5607fbf97e3755f7b23289a872734c44ebec7d8d3f5d9432aa6ea9ea1a1ab14ad27472fe5f8af97e90aee4e2eec651d6c9ba8ea18a367d6d51cb7546c658d5e515314364e51e7ecf13f53545869216e863ce53f51632d9)))
(br 106 (br 97 (k 4 9 0x275151773b2964c509484793057663af52d) (br 93 (k 7 12 0x18317e7b5b52b4548c962849a225513405325cabc98a424c52157e74b6a2a2d6bab0eb1cdd1357e044e89b2acad448f22756226d822729fc050918180c8532bd2428aa4e121a1e3d5e2bcc749d7e9fcec224b9988b99ca432d) (k 6 13 0x22aad99e7319eaf31ca896eafa3250cab4b53b9fa9663a8c518ab16d9e35ab6638fe830e6244995798e19e9fa2aa11dc2857e854b480a2aaf2b74b31d469b24e46a326389cc054713))) (br 161 (k 7 12 0xb954c6095a5babc4ad15608d95196ecf19e55946bf146c593626dab62d86232a32dcad65d562b337594d92e5452cb535dcfc55857cc4b2b1e57c4d5a28abb2e58b0ccaf3014c6ca46aad6e26280aecc7c4cb960c9c4e521beb16345714868b4b20290aa215eb92aca8d149f9b353519452e4ab5b8b14555ad3) (br 96 (k 7 15 0x7b2dd3f0af69cbf4fcf64793f5f50d5baec5d91e6188f15e479ecc3d3c4c80a62908c72ec9b4ad3b52e72a313b61946a5a562733d2352b464b75da4f931468698e25a8f4fd4f6193e2e56e4359f8912d48454cb9bda77395da7e26d0d93dfc4ae724e68a17651ce45ed8b9ccfe6e454b163a1b75262ac8a327b452bf372e4c79ca276b) (br 91 (br 181 (k 4 6 0x15940509316a2a6e469454dd6339) (k 7 15 0x9cc9d4b27ea5a8c68d8b1ad4b4ad72a2a1ad31399ba7ebea1abb1a6a5a5652d8643577931214244699e47a7e5fce6ca59442176af23cbf3daacc591e202d35c9391ed564c61b89137435761ed564fd464ed0d1acbb2ada77f20298861ce53f9ba1b75)) (k 7 14 0x24c9b2ed8f14a499779331e4d9565ddac5de7c4df26b5cfc8ca6e5da56b5d7c2c4a55d936619577f13661afe9f0a5a7f01aa97333e3257cd326e7a2e4c734e62162509373d454cf959191875f1b3519ba8ca8a4230cab808654548ccad468f1096255b0b99c9a33d5884f6736527351272a895f8956d7648498a3284ce59e2c44ee72bb56ccfbf9394249bc8519ba8b9172a8ce50956ed64862aad)))))))
(br 132
(br 108 (k 4 8 0x13a345864c99e58a8c67986cb1a311) (br 103 (k 5 9 0x4d457a929cad6ad23254e7e28cbbb1a4f2f0d146a4e8cb551105ee34b593a96cb) (br 148 (k 5 12 0x4455732caf5699a6a973550bd3362249daa2f597311125cb74569aad1) (br 138 (k 5 10 0x1a258cbd4327c68b0cbd0a327cab30e6e2f4c3c5ab468b54a88e2cb) (br 163 (k 5 10 0x49d1934d431a25c932d52866a932bd24ea19a657d2750cd35d92757d87ada9695ac4235629d) (k 6 15 0x4e56334c63c9c8893755919555326895f3458613f55eda9a96dbeabb492939107125693855e49bad6aba87552a62ae6ea2cc49795a42b456351))))))
(br 104
(k 7 13 0x4fd2d24d272ed0146452e7ea3895cfca8c5545979454ded6515152b65da8f43ab898cbe9aa327eafa6ea391568e5eb59514a5152eeae524b4ad7515669aad1294993f27d8626f2f50d9ec111a38945456324a55922b194064ed5252ad86a99e61aed6b2ac6b5364e57d274be5a25b0133c93d1e7f11)
(br 97
(k 7 15 0x8f544809a6a8a2a9f07f519a6bf16622b8f56d1ea894b1acab32d8f4f8bb6797f2715b36551454fe35977770adc9efe31cd34f8bb67d9ca6869efd972eeaf5f15b2accb9394656d8e49d195d9152eda72f1275d98e67cdc5c88a99f194f582157a8962a32452f27a86b05b22bab1232d933e233f)
(br 90
(br 159 (k 6 9 0xd920cb31b2ab29695b3c6a939444ad3570e364cfdfaec33d764655669e8c5c9821aabb62c469a6ab4ee0395) (k 7 15 0xa3acea8b12b6a6a97abf6312f5d95e63dec58e722c65eb3abed31b240480c65299c939a8d5c27caf33e734b0fe4e9b2679113655b33cad558529566796263c44991325ca22d52b57616263c44ad698d52acb697acf65c9c6c9761fcbb33e4e27eee2eccfb3957af85db47014465f2d))
(br 181 (k 5 8 0xcb4bd1135449d1e1fc65c9d5eaf95130511464ab94663c065e5166e99) (br 76 (br 195 (k 6 11 0x34d2d49c69a5abface9ba4e8f2a228739a3ace177195b5355466e3647f2457b93a5aaf57c9ca22a19ab3f) (br 202 (k 5 9 0xa5354b93055b27296888af4d5aec04576029d12f559825ea1ad91564f9ab29) (br 209 (k 5 9 0x119142a4a1ad916d4df0ab9a330124ea5ca4546aebda965468aafa6e66c9f2c64f79) (br 216 (k 6 12 0x51d190d39ccf52905198ebb4ee7eb1af7511b23659631d76bdc9ca8a7a94cb5451a6466ae9b855996af23c9f93927a8a8a2575796abf79) (k 7 13 0x15721d8f1ab5f2332f222afa5e4fc8f4bd562ad3e272a1a5f855cd3d589aa3727a80aa218ebb1ac7b62d7b93a964be5a6f1a64f5194ae8e3f895d1d264accbc194c5456d50e8eb3a6e304cb9388cd5d7b52d454dc378ff27c78b127496c04aba8a9bebd3e253194f6fe29b27356bf79119ab957a897fa2a6e15665abc9f938d5af95758d7b544abcb440529c29298ca7b27276615762aee68ca569ecfebbbf))))) (k 4 6 0xb9444aba223567a8cc042854a888a52157ad9))))))))
(br 137
(br 105
(br 101
(k 6 11 0x14713b2f45c29e124ea2a25cdd1844ca1b116c97251c8b96b2724e8f80aac2f6022f6129f1762ee222324ace527144456c261445b2274bb365155c93ea5)
(br 136 (br 128 (k 5 8 0x12d4fd2745c4a4bd9d84cac6b645a7c968b393ad64c49fc9e2eab22ec3) (br 108 (k 5 8 0xc30899ca7ea52c49695b4b47da2a52d10c74a545529a25ac64545554a539515622c4c34a5a30d) (br 93 (k 4 7 0x5692eb10c345d5a3e8b38ca644fcaf55986d1) (k 7 15 0x5a966ab13f5846ed455649d3929351a2855af69da56ad276d163a1ab115b9792b55d864b676af89f2ae4e425454e68e2733b4ac864e52730cae11655c9d394b4c217a4ad632f25e95b0cd6424ea30cfe4ac8727cab27293b0d4f29)))) (br 86 (k 6 11 0x1152048ba94bd09acc5865462eb12642c4a7b59865aca45e93248c641a65e4a4b11fcbb4e5175e9291fca7ab95f0915e13351425629494d1ae2a45cfe30c992ad76d1) (br 81 (k 6 13 0x1633927c16284ce68eabaac4395755dacb5b0ca3d7c9c861ce6623654b1714e8a92d809a284d3445cab6c93a8a93e15b51cf64f956d1424b545d62162454d6a5175356182fa1cc322d4f2f) (br 76 (k 7 15 0x7f28e47aac5291e872528ca129f30c4793e61c9c6e94b171b2389025c96245e033f27aa38a2a5a25ac6524a6923890248aa2172b12eca7848bb4a63215eb12eca7215a227e309029519471162dd0dda88e240a24a290294b45b32f) (k 5 8 0xa890238b646ca44539765acc455a56618bd30ed648c64245566193f09))))))
(br 147
(br 101
(br 103 (k 7 10 0x4bad4dd3542956a388febd2029ca6215a9eabab545e32a1145539861ccc321aa712e8f5a8fec104bab49d354a9af71a286f64c51126e4ea856b0914e599564650d2553d2856a142b524ca730d8224c8f5285d143612153ad9) (k 7 13 0x22ca7262a6ad50930a6ea9a9907b47a5e6e8af23d2f52c5c4b94daf9152951e3fa4c80a2a51d2f57d4e64cdd2cd328485b2be2e9f25e45cb92d50998a9a8ab5425c9e2f8974786c93a80942dd25d31535155793eab11e15ede8b88b24ca29ba988969a926a69febe57d174553e6bc22d2621a5e5ec3))
(br 85
(br 86
(k 5 9 0x1a38b2d46d2643589722d26444932f54e5ad2f67ca6d5cc78a8b525d9e631a28c8aeba9328d)
(br 106
(k 6 14 0x284d12643693f448f62253a9b898e9484a76b62d4c759a9a30c31cde0f86d57dae2a244b56791c8ca124b5a251d374a55b889544588917cb354d261671111e932b8d62bd9e631a250912405328d)
(br 136
(br 71 (k 5 8 0x9715e31a325b22cb599f3717667d34142bb334b69ba9a8d) (br 76 (k 4 6 0x2ee9aaf1ba599bc53a7d2f) (br 51 (k 3 5 0x5e54d4dcb31b285) (br 46 (k 3 5 0xd9254cd2d4d1) (br 41 (k 4 8 0xcd2c4cf364b1895aeca733cb69ba9a7b) (br 36 (k 4 7 0x12f4247d30c8b0fa8496a398b55d9167b) (br 31 (k 3 6 0xc313ebcac6a6a6e7b) (k 7 15 0x6cd0c5f9092d55e4b85f91c8d5d8a7459ec5a98e6891722d6727c36b16baa14b645ca72d55d30d093443258c7be88aba8e4f96c6ca174ac786ca15672f17e5799e51c572eca71625096acf3d8ac6c98eab8af33c9f744ab96b634dcb3534f635))))))))
(k 6 12 0xbb1728488b319572d6322d41e0e863158b54251a5b17280a322851a455346c96a5ad8e27ec99ba452326e94b8f1b29d0de2f93eb39795b17258b76ae364b555e86123093469a99))))
(br 97 (br 136 (k 6 10 0x5cc5b64c43529354b75b05bb59ec3dab77b13229d192b6fa198cf4bea2bb1b32b09f80926959768b) (k 7 15 0x16f45d8f4fc9f2f62189e27d163597622cbb47cbc469064bd5b10c7b52c49a2a8b4acbb9688b25c52aec97b1d7a17232d7c8f13d2f27eae26e8f69ca5e4d7f32657ef6a5daca5d0d574bdb2c1091344c13688b2ed2f536be5945caf6ea4cab42b4a72cc9d26526274994284e94e5d96a489330114ec14242651642ae57a304b9183294e65ad5)) (br 93 (k 7 14 0x9fb0e529aa9922d091aad11a284d7c11ea12b4434f61b27b3751e56ac6222726cac58252c471bd320fe8131cc12b499528889ec6f6ac5c4c8f652868ac4ad30499354a546860966589ec9912c4c9bc84a4c8b982a5126d52acbc8b85092e7b0955a9628f888b56a8849a27f568bf20d4b34582cf) (br 69 (k 6 10 0x8a94a6f0b92857a4bcaf1fcbf608adca6223055b5349d4c93e15bab8afb58a6a1d1ca6a12adabab5cbc60ab6a6d4daa93) (k 7 14 0xb59fc9f0d55ad5f33e1231d4e68a2e930d54ded6978de4f86793e970cf4b8de1bc8fc3ae76b499ac4f88bb0435b5543498b58664991ecf45d432dd2c0d516cc152eaed3ad747163b591ecf4988f5ae2f2b037a1253c44ad6782c4cfb5abaadd7cbf9785e9665f99f1121253ab451d5333e1253b5425d4ec112e5796699499ec49833a4cf622e4f91e2bc973dc44b624e9683))))))
(br 140
(br 159
(br 97 (k 5 9 0xb935537609a31517a88b3c446a2d92724b9565da973d) (br 85 (k 6 14 0x2ec2aab1e265e456ea2d6c24beaea3066c25468b94e85117424b551ce480a7aaba86990a4cbd5750e128b9a2ad212273478bb546c94e4c9011f4ad5a9a311) (k 7 13 0x6794b51127013651519e49abe97acc28cb39c8a324daaa1d2c8096624d7aa89b28acec67868b3d3b264a551909574d18a91128db32b099284ad2762e3e897c5d8753a125a8d12d5094bd1724daa051d4e728ea5f171835d2d54a11e6a95a529464ec5cb53446ac259ebb)))
(br 132 (k 6 11 0x5dcbc56ce455b2c6c8af45d265da96a314e5da6453a7c8a94ea59b263976c314628cbb57d9632c9764c8f28e5ecf262524d18a8d12bd9ed5) (br 138 (k 6 12 0x9357ccf2ae3f94621c3fa4c6acbc57aad176b2be4f99f790a51865e32d264f956678de1724e9432f3ed745994b679562629ea92ad214a1305aad11835ad8fab976638d550d4baf8a32ecabb1e5ec3) (br 165 (k 7 14 0x117263370c19ba5698d845ae8e4eebe8bb5427d825ad4798d5d4316b12655abd9f63e8ebf94728ecaaad1e5e53e1b260d1d9528f6b6798629454d4a559aaaf31e3882b1c6de8f14e9f0bb509b218252cf4ad474cd51b3e2e24d3b2acc7b0c9ea7eaf39) (br 168 (k 6 13 0x18298d5cb5d0c67ad31117e49a869b95d5ae5e2f2b5d5d479d85db04a358cc75dd318b93e276c755d562ecc76188b96a61aed9f39) (br 171 (k 6 10 0x4ed533549330c9f182dd1865da8f31146262a13067a2ad2f4ecc35d8bb986a3de457e1c5e9876b576022952f14e9322250aac5fb0db339) (br 177 (k 5 8 0xb5d1c60ad298a57172ca6aa5e50d474be025756b5dc9f4be7a45cb52f5b339) (k 7 13 0x1394d5314acaecdc5fa7b3b59c9ed7d2f15632c60cad3b5a531b0880d84c6dacb0ad6a36a8cf64d694c5294ed5388a8630e59ef233ed7470ab4ded72f0cfb28c3906bba99461774728ec24aeab179c91150c2ee8e51d6b59d374ae2e3665e33c9927ca551ce6bb6f0a9cf4bb3662e61a5645d3d4a676b3911304d5196cfb265d95661e77390ab9cd768e404aaa933d51e5ec7))))))))
(br 154
(br 165
(k 5 9 0x4c4a3abe8bb2c4c69aad0ad9ba2f4306eb64b3aaab9c05518b8ada3a9339)
(br 159
(br 157 (k 4 8 0x4555118301344ad4c54d0ab514c78ba6311) (br 85 (k 7 15 0x1112126c8b72f4e4678d180a2b43051c5d2d88a7256ecc3995a2b58e445013653945546630c64ca9a5684b8c68988911de96a4f91556e720f0a1345464253256a9a424d98887451ac25d5612651ea695a424d9889019c8ac44a9a8896a569019c8e442546a68dd9c8d1375318891c84a9a366222d67255) (br 93 (k 6 10 0x809516cb054d2d24c955849b296c448bce41cd372e5829ca22471314b6229c954213114b6be424d1576e6425172d5152f4a5cd9172957f2f) (br 53 (k 4 7 0x1b296a7228aa9a8cb330e235b) (br 61 (br 97 (k 3 3 0x4ea8c88a727f) (br 89 (k 2 2 0x2bc7f) (k 6 15 0x4249925abda5caf0b94de2ed995bafaa65149d2e5cb97a8e16c972fd264c9114b5bb4f9372754aa30d98889f30e93bd97b9b25a57a2f8b))) (k 3 6 0x2736131d7d44545))))))
(br 99
(br 151 (br 177 (k 4 5 0x5da03394b4a3aa26ca7b09) (k 7 15 0x2accb4ac9b841d6ccbb997e2b5568b196431562ad624f9cc84a8a9caec375b256d7680a7a8adec4c53d8490196a2a2af0c345096ca029ea2a5150945577b72023668a8a8d122aaecf613ab13d45a56444ad559779f)) (k 5 10 0x304cb5365b3759d09197154e4455968891128e124551767e7232d31426c747))
(br 93
(br 151 (br 177 (k 4 5 0x25b17574d11a25ca7b09) (k 7 15 0x274a524c99074c333c9727aaf212ae868c26a2426724054996dbca2aba45c98c26a24065a8aedc8baba9c86cdbe124065a8aeac36547a2aba426a2968dd2e5019ca2a2b28aa89a2aea725b6128a8e451e8aae909a897b9ca2b9f)) (k 6 11 0x15e5fa5b3b56d5f58c56d01a2a73431514a51132cbdd0e5a5459fa691132d4d84a2b3713188a9a2df112b498d3612375499ca2b47))
(br 189 (k 5 10 0x2a6cf06e56d2f2f0a4a129cb3cd91a3014f65eaf2569b93756d2bb19166598717) (br 195 (k 5 10 0x14712b4ecb1a3915558cb67abd6722b5f19e28c9caad2b22ec717) (br 75 (k 6 11 0xcb56c18e5e3b93eab4ad5f1964f9573728ebf92b4ecab2765593ecb2cede58c71b38b3afa6e22c47aad372cf3eaf) (br 87 (br 207 (k 4 7 0x20ca3b59ec9596c8b25e88a5a84a2a45e72ab) (k 7 15 0x4acab22a4e99ecb08357d3745e8a516a29ca2aa32764317a4f8b5cbd568b055996959cc9493c613368a45e723462b631472df2f604cda2aa28aa13c32bea192b22c8a99eab156afb2e5e33d0932cab9bedc5765e8b92f9c8b3848cdd0d2b4ecb7cde2bab)) (k 6 12 0x15b22d2b28e4f5fdb70cb5591e6797e32efe371394552d5597e41dbc7f57c32d536793e5bd573728a9ca5b17)))))))))
(br 70
(br 175
(br 159 (k 6 13 0x3650145484a228ba3a97d6c4990e67cac95d2c2c49f3551551cec518e63fa0ca3a7697858a57091f4d14993b4bd1724daa528b506ca4e5f0967aec88a8697acc6c8d9ac8d9c794ac3) (br 165 (k 4 7 0x13b21c9f116c32ec84d1d17) (br 132 (br 171 (k 0 0 0x0) (k 5 15 0x11158a866865e4c9aa67aec9722ca1a5e67a539330c8be1ca317b22d6b98a5297a5763)) (k 6 11 0x16b51d7945c4c52d8ba8ebb25280d7451d775161c4c5295ae5e536a295d8c2d69dd1652b292d6c8b130cbba8a8f5718315))))
(br 182
(k 7 13 0x28b4712da19aa97b3ca3aa256932b1454a8a8e58a2a4cb045165e95a3a14b5196a2aacb64a2a622d745625318ba968a92f4fe5b0110145e5a9b93b45d594dd2b555b222f2d4bea2a3c4419bb7a9747544cf98aae4c67e8a8b5ac48893fa3aeca3abaa6d6ca4b64a3ad6cf2a2aea9b15978a4aed1528aae965a4a2b2f4465709)
(br 189 (k 6 11 0x22e2be5e2ed4b9fe3c4be026cc44a5dac45e635910e6193e8aa3a1a32d2c6ada87318bace4e4a1cc5119f82d906931bc6393aa518eabdad119784067268a926ca943662e97c466f51) (br 196 (k 6 11 0x539325aa12af1268894abb2922eec6c99a2c72624254d97a7654e875752c98a2aa5a7296a3a5643654a4ef6688cbd1da8cfc5667e9da728ea964c52d4bc6f2976b446a317) (br 203 (k 6 10 0x213475153b183312d72d0d196a631729a88cfc51909514b6459935797614a88aac812767f2f12d61e76297314767e15b9fcc53b8b92945d1da3915222c7cfe5f43) (br 210 (k 6 11 0x1115352f45c5ac5dad717b193147529abce51525298c24a3a2f4b10998a026898252ab288cfc4bd314a6129ca5a4b515ab96b55d17a593926569425594467f43) (br 217 (k 7 14 0x5587b5789e338fe4252d4dd2e4551631d1551dbc4bd2db7aec29b534ed2f96a2a84d5c336d797ebb16d3b979395363a9bcfc8ea2e5bc67d866e4754d9fd2c84a5a979762ef2d45509ab88b95eab14998a728ea5abb9f96b45e9743) (br 224 (k 6 12 0x8aa2e8ed1d6756c9d97e4c52d5257663cdcc98e6459460ad772f23a6154d97a6e9dd5c205474465e8ea6f3f22eb5d2c9799e5dacea3947aba2e33d171ecc1d6e7e5ad5745e9743) (br 161 (k 7 15 0x84d1c4e515a3d8cc29154255e4252d455772f2629cc5c57676bb9094b6a6a3d5cb5a2f4b0d945501c79518891d456b2edb96545014573622b2f4e51d4b71631f2f2d911263593d897e3d11566b645e973f) (k 7 13 0x6c94229cc32d56294a124c90956ce43648b4ee8ed0ab24b69ab58b5b0eaec11b24de5245e02cb1395154994a7e4ed6b45e5b11316369064c9394b51542593578a7274d9454b1e7c68e4d8e525171853468e88b262b5d967616ae182931b2a5444c5d1e7f2f))))))))))
(br 63
(br 161 (k 7 12 0x13b33c678b7a2d86bb2ee2fd860fd0930d2613b51b0665cdd3e32cbbafd5c32cbb67aaf63115b19765ae3a27eae27e13472a24e6c64e4af3653d84c5c8b9314e52d5ed173d83562e679873145468c7461cb5773f) (br 182 (k 6 11 0x356ae8bcb4a6c544c5769eab665b0eaba57091314767642517476b695a9b3f12d6099626f2d4262351) (br 189 (k 7 13 0x2ca7b5fca320d3b22cc30b5ac537406724fd375158265cc5152c6ad94d32cbcc466eb390dabcb44c98265c743565a20288cb66e8ea56304d58a92b8492d4f5374252b8b90155d4d29280a12d522e9ba7695c467f5f) (br 196 (k 5 11 0x21ac2ced3f0d5455459d8a2ced3e182a6b3cc34ed1d2128ed6ca6cae7f5f176476b69da5717) (br 203 (k 6 10 0x8730c9f2768ed1cb7ab6a3ac71729a88cfc4ed2b45509aba2e28d115359355cac9b2a4ced1d4ae7f5f) (k 7 13 0x13947461996b5d5d5b153616af3b2a696b369dcdc4e44ee6f115d8bb638a9a22cdcdd5bb1c5cc1b3698a76277393454d8ecfc9da56659154b5534aec64b92d58d762ed1558f2642563c38a2a7a8ea5abb56d2b8b8444d596ceccb5ad2b1826ac55092769fab8426629ba77614acac90998a6e9d9371268f95c455725684d367f5f))))))
(br 56 (br 175 (k 6 12 0x94a2e9693b22ea22df438aa12af22a96e1c33d0957dec619965accb22c4bb0ea357117a1d2c97a62889155553145d1d4b6b6a59319da573f) (br 182 (k 6 12 0xa4a7e8ea2a9892d6c95b22e132f1b298a12cb2d26cb0496c449b996a999ea396b4b53733d17b1947aba9652e7f43) (br 189 (k 6 11 0x30cbd25e9fc05150f665b3c9ba628b97a9f8c70a763acc730be4fa8c88982af5892f45c5fb0cbd6c8bd5ae2a4c51510957a7f2f4759f51) (br 196 (k 5 11 0x4eccba8abca991657a768686acecc3a1d5cad99661e76c752cb1a96a1c5c4ee5e98a96a1a573f) (br 203 (k 6 11 0x163186a5d5caba97470cb57a872f296a194352d2d51a573f0a327ccb30eae9fa564fc40d5e5e971aa61a2c61a2ea3a7ec7) (k 7 12 0x11715597a2f6331c49a5e5e9875716397863cbd319f82fd8eb5cbeaf5b09f2ccbd30ede6150dab85e9872f187319fcec2f284ce68e8b85ace55ab59395a509a6d2c8a8b1cbd4b6797a52d86cb29652d868b2b6459966794727d5333c4599696a12c9cbd5e8b8a30bf9da4d4730eae33d6b24d17a585b19e9722f4b2be7f43)))))) (k 7 13 0x2accf22aaea13470cb67a8f6326ec7a9a2fd665c55d426c72f1b25fac77b45c1569f51aee425874768e24ccbaf89312657aad2e61d5c0b55ddbb51dbd831328ba4c44546b18e6cf29c97558c361c97a730945eb73f))))))))
(br 105
(br 149
(k 7 13 0x2dccb9c922a2a5b31504989bb0925ad10992f5122e51927297cf54a534276c238963392131113a4a94acb27265cf5bad90b72626ec255d4b62265927a1d1c588ab689b22b4cb638b74bd4d25eac9a284a9aad32d724c46eac53b15)
(br 161 (k 7 11 0x2c5391724eaa64e5274fe7ab28cba2909514cba8865ae4ab0cb5c9569d8acc4688455e45b2767aa39695dc5ba22dd4fdb3190589a315514a2cfe6a156b7264cb908c32c4b72bd4f16f3f4564e2bf535166301) (br 165 (k 5 9 0x4e42dccb6c9764e67a2a2a7b665f19272979970d16b9f9ba518b599a5eb75155359701) (br 177 (k 5 8 0x1465bb654716ea3a2b3153ca28aba993f5353230d4f5193f5fd6f011b24c6030d) (br 181 (k 6 13 0x51cbb9ca9a6592268a224bccb446a73128e9e849d4a6eb2d116c8bb3657a5bc644e562888b76cc34a99564fd32a69462bd962cb3932d6f01) (br 185 (k 6 11 0x4467665a7a485274e8b732ea25bccb345118acc413ecb2dd2f27f116ca7b1916e51ac24852729b61659318892732ea701151588b732db249e030d) (br 189 (k 6 12 0xa69973d1118ca1ad951d0128e80d3c4667290a5b8b2aa5848326ccb988d94061a1b280aa2a2b2ca32b5114be325367b3b) (br 193 (k 5 9 0x1064d88362d6e569333b26261e76cb13f8ca624c61b111194353d9d9972f) (k 7 15 0x447564f65e4daac5687b19e2220e5ebb1274bd3d8ca9a98a1a49e02cb24e5bcc75855398aaa1b2a3c44a32b4b715ecb1b2aacbe3216e65a32d94061a2332f5367a4b51514a9ea9a8ac9c5b90d88a5e4dead87b3939272b71319ca5b61232cb4bc5b95b3fa7cec24ecb2de024061a295474fcad272b78c97959493c050d456238b)))))))))
(br 101
(br 161
(br 147 (k 7 13 0xc9ab64f0fc5f51c41a3c80b3c56ccfa5b0e33d5b4188e8b22a849b25b14e2ac43156a756c55dfd1e1f8be465014446196ad93059e670c614ad93059ea394eaf11e13acf23caf4188e1b2cf4bcafa5b0ebb) (k 7 15 0x4ea948335441a6ecf19e6f5fccd95f2f13ea79014f52b4df3e3642b8de83136c328c51a9c7356c90a02608e6cf2786792637e3d9f27d5fc3890c043f17c6f67c60b3d5f3385be0c8aa422960260b3c52a9d5e1b280b3c992be97af4d52124cadd774b))
(br 157 (k 6 12 0x25e6a93e5b9014555e8324c5788d465566aa8c8a9b2c72a626f4b2de5e2dd5ebb15e4aea72727a2dedec79192de5e938cec3) (br 169 (k 5 10 0x28f1926c364cf55c9c59497d44b5d1e3251eaa33d2f9ba1a49d4180857e729bc667b4b) (br 97 (k 5 10 0x1568f33ca6a5e6791924f014f51533d162d8b933d2c8c936a3) (br 173 (k 5 7 0x4198e4bd265d88d10167a6d474b12f80a1a21288a4e5727) (br 147 (k 5 10 0x1cd3d43464d9e8aaea97a7a86a9a9322a33d272b) (br 165 (br 81 (k 5 9 0x284ad6789940521528cf60c648ca028d05721c938097211d8cb652b4059e711016790e9b) (k 7 15 0x2dc2a8e24d93c8a8dcaaa1a9ba7ad7b461157d45565a791953d371c49f6f23290a6ad7a9e9b99c5e99e5b9cc9ea1aaf31c2df06b79374059e1b280b3c67adca399eab398ab3548363dcc5157a6796e33cb727f2623286a57af12f5e89c95e4cab638cf4bcb748467e4d7693)) (k 4 6 0x2ad9ec3a8c930cf37a5eaf946bb))))))))
(br 97
(br 149 (k 7 11 0x1b28aa3cbf1b267a2a93a2c1568f0fccf9399c2dee65fabe7f2b68495f4dcab52e2a52ede2334b5bd9e9ea8c93ade19d9f5bd4b9781f4bc471f89e5bc5b937a6a875f3f8dd4dd9ebb0a6a227b3f89e4e4d54451ea7a5ec7) (br 165 (k 6 10 0x80a322de6f2f09eb798f4f232aaa9e8acfc2e5654998713c5b1a2732be67aec9bcfd276c84999e8b16c9a9cd374fc9baed7b43) (br 169 (k 5 6 0x31c97aeca8a333f0bf80c9c53cbf939464f67f43) (br 173 (k 5 8 0x434c7121b7a5ebb17e9ec9c6a8d986cfc19e5e33cbf4bd37b186ca22b2cdc88cc67e4c64f43) (k 7 14 0x1370d907c379bb3c5b99e4187f2f15619f375d89b6acd91659babed5aecff3f30e5f97b4d97b1cc8b33d5620cab5dc9c5ed6f3f89e5fc7e4dd6f3da5e115b998e55cbd6f2de7f22a6eafe4e518c9a737b49d7707f2f13c4dcb3a0cff6f5d88caaa5557751595314567f3b0b64d95657d2f07f67afe9791f375d8bb9388acdcd94667e1b217f39576024de2aa31b28b31c9b90697adebb4fe7763)))))
(br 93 (br 161 (k 7 13 0x2726eb3d2f23c939ba5cafc6797e578ff930ab8a9726c8952e6f36331f8757c84a32688acd96834b05cc55459ba72c3a4e0836a9fc1eef78749d7e4dd2724ebf3793961c60f1f27578d960cb756c5bc549e969a8d152797ced3f) (br 165 (k 5 8 0x5bcb7a6f6354c86a6f2f2ab3f13797a8c57ccfb1a5ec9aa6272cf57c8ccbd472b) (br 169 (k 5 12 0x98d445ecfe57a5f374f49fad25694660ab2889ab1927e57a6c8cc9c8cabe18da75ae4f2b) (br 149 (k 6 11 0xc1264b74452f16e88a5ea689bd554d8a85fb74954dd9e33cbf4beb76329a30e37a6f635baf68ce4c14abfc18cf2fc7f31d5fb1963cf9192df2614a55afc8fc39372ad5f4b6dea3) (br 81 (k 6 9 0x137137ad8a76f20c41919558feadcfc4c51931c98ab7879f8fc86a6e8c96f2f232809725292646556bf) (k 7 15 0x5fb0f7f0b735cdc9b16f5b1314667e63ade4bd8f5bd3f1fef65fa6e4fd2f4355b5fcbf25f37b186f13c5b9aaaf1fcbfe193f2fc5bd8f66832c69f86a95b635fe8cad8d1c648cc34a896e8ccdc5bd6ec7930ab5f9af418b7c5ab616f6726d5bb18bfd196f6bc5b61c88aff0693)))))) (k 6 12 0x1532721168f33cbfa1aa6286a9d3c5f2fce7270d99396267d8c2199e49ae651e9651dbf39aa654ede364cfb1abc58d6e4e66a33e864e53550e968ca8c46a4e8c936c7))))))))))
  · exact (br 106
(br 105
(br 83 (k 7 12 0x8dda5134645a9626683b90ab9234bba694db49b48995a48a125899a1dc8547d7224cb9434ab2b49d234bba6a244495611240c9d6a5888f214a147d722ad112359b071623a95e5591a142b1102992ad7297) (k 7 12 0x94b0ccd24cab2c49d95f8995e5899a5bd353f25c8996266c1c27f575ce562b69fd5d7389a0e4fc8f1eca6a7f130752ecfa47c1d5e1335b28aa5a8f4d29e8ca973f233078f89a96ea3c7c57c4e76b920e4b8f641c975c8af22c975895a41c8f22556498274ad83abc935a91f4ec7b49d6ea1))
(br 135
(k 7 14 0xb12b4d131cb70c12354e5a95a11f444a16394eb10a15391ac16b96e930c12dd265aa0c294c12258f50a6635c8f498d750d5b4ae7629cd120d5b23cd788aac4ad4326a95c7d3b5c9a250850ae4ad31cd1234b72d54ea3111529565b91f5c95ac3)
(br 140
(br 131 (k 6 12 0xad89aecab16a4b956d71325596aaf28489b442d5ae89b042e8da29cab5691fb6ae489b1c6393b44556cd) (br 96 (k 6 12 0x186284936ba267d0a1224b93edf46ba264d0b52acb99e97409e3cb5caf2e4c328b133edb444eda6d1424a9a28d25288888ab2a1a2afab6aea27789685594a67acd) (k 7 15 0xa7254cd10a66ae45a99aa108bae5464999a6396e2e58610a57ae4a1b48d72531f4af4223c61b5c94a6b1f4af2635c8f26d2b47f0a970e64991e8fa260c2b918e49a852e13655ae4c7344da1e49712e3cae45cad4c72ac66a6ca144d6c44942689722775944d295699a284b93370a336ea47d13516da44d0915ab99a8abae4af2af135267b3f)))
(br 90
(br 175
(k 6 11 0x30d3b2bc93a7629e265798650d0d23d3625d5a932cf11136a11512e4a16846ba26a1e4d4a50d13ad9439fa0f55)
(br 180 (k 5 10 0x12529ea3a5f1b544578f7334fd07226ac91acec8457a764a517899862bdae26ca3508af285734b) (br 185 (k 6 13 0xc30bb2adae224994d88953972508b72874245cabc9a944d926558c744d17a5d6c31d174d95661b0488a423c9124c97307) (br 190 (k 5 10 0x23e4995e50b26a517268d6d07057ced832ad175294f59d4335d8260cab45eb622455ae60f4b) (br 195 (k 6 11 0x28585112469575b14a68942539446d0d7bbab697172c4af33f2f307185528a32acaf1446d1ae97ad93b49d139f8a731cd720cab30d822e60f4b) (br 200 (k 5 11 0x2956d2255d18952a0c6f13228572972ad070a32acc357b02b28d1498a324d428fa234b) (br 205 (k 6 13 0x52c349d6756d14a6d64c895744bd6c86abb3f243070c364d854b9514eca15290d5767e2da9b20cab30d82445254860f4b) (br 210 (k 5 8 0x27e8356d07172ab242971654971a5692944559ae9118694968571436db4b) (k 7 15 0x284c32dc5c8b94d98649a5c21d7153883a4c772bd36136a73d831c9c94a2f131ed8e4cdae2bcb935d0622497295462e4d714e4c972a55d91f35cad61d2c83a56344b95793b2bcad498d788aac40986559575451b4852ec991f44e7e2acd1ad93d83888a2457a76619aec9a5c9d94226f26a51672854b8524e9da2697cfc08953a4ca19e91a86b048da3e90a4a88c1e97af)))))))))
(k 6 11 0x93aee4b8d74f20d6710743266418a118293a7a86a72762ecb952ab62e5123d92e4ed86d70c799aa65954990a2e485275ce3624caf928a9c9e2307)))))
(br 97
(br 110
(br 88
(br 143 (k 6 11 0x1292268a35e1e93994514ee298be6ba2e73252812964ba1e8f15ab49ae4aa7435c8f94a82968299dd5b1b) (k 7 15 0x94a6b4925299c449307725299c44934b51e11729628d68bae69b1299da5a4991f432361329523c46eb635ae677252558ee89b384091e77d184793c409df1e5cc3bae649e2296e8c5590247e3cc64ed1124ef68bb5c5a559a28bda2f572aec0a239960c2325a65948b6a6b2d24d11479274ec4c62a2696a224a4ef2b))
(br 96
(k 6 10 0x41a647125c9b25494a5a20c9b23e224f51123d2f4caac4d529564914c8ab4451b2e9293aad423535175114d9564aa3ebb047dac65a775924e524ac8f9268d9a8baad)
(br 68
(k 7 13 0x15956946992d4cd146c0a1a84a92b4840da49912309a69815a4b0d454943486d371211f3d4344af12a4a1aa2a134dbe9275548f24e95cf4a68ba5691eb6aab21436b2a508488281568ad2acd23a8ad28d322656a2b59a28c47ab59d62495d84518f295d349952ca4518ab4a54a4c97d595294b481114992956b11)
(br 72
(k 7 14 0x23c9d3341271b2046127596275064a91ea523e4791911f414c843a771918e9914347cc7408e44c8f2479744e98ebe9a66a24d4a1dc492051b46ab424e8dd050d4cafa14b5652f44d33455f66a23d4ab51414d4992959632ca535cb66055529676ab11b4c8f28c89523d4a1332752c97c6d564bc55ccd4711)
(br 60
(k 6 13 0x16550d4d4b55a4e98a5aca44a4c75b4415655a6296b3506aba95aa509b5299b110813f8a3196811cd4a6284da956a21329b7852902cb4446924d3a2567726cd76391e09b27ada1ca94ad2d63699)
(br 56 (k 6 10 0x2d4fa2aa8a1052152ca48893a4692a1a55b190ada0a4213b45554a5596530913a9494a208b529702d88b50f493276a227420ad4479264aa94c21464ea961299) (br 52 (k 5 11 0x89882438479fcd64eab44ea544a55acd12a668c24ea94c50439fcc72755a1849d255815298a99) (br 48 (br 76 (k 6 15 0xd4a32b510e97cd49aca54d31425e898b56b6d1455bd299aa7a8895b8115a9d2529e92ac0adcab1045698ab2957090209dc9b2b6260fe779787f1d4811cd2aa5) (k 5 7 0x1564e94556cd5110393355a52ca45693a32d4b09)) (br 44 (k 4 5 0x9d294c526a52a52b513a5596a2754a99) (br 76 (br 132 (k 4 9 0x13aad314a32ac3a8224988a108a24093aa5) (k 7 15 0x358a232ad45a9b4c527475654411264ea9410e89947355368a24c5d1d6b2208fa52e0436ec435841094fe638811d4cb24d4a514a55a91124d3b510899fc8b252b515cc52768a31457274328888255d4b5450f0ee65d16b2274fa49)) (k 6 11 0x5440c4195655a093455a93b352b2b6c4444429156cb24d3a2758a2b3115156a6441cb34410cbcca775919b21568392b52152ca450446ca55a4a93a2b54b09)))))))))))
(br 98
(br 75 (br 166 (k 5 10 0x1524f9467728e4d444932bc4ae3e88866946a92e59649c3c205525c9332d) (br 180 (k 5 13 0x1e495336fab888a1c6ca815645d23466a1e96ac4388b25b9465885d2c55311) (br 194 (k 4 6 0x1a7292824688d9492d589554b6235b) (k 7 13 0xd1936bd98c1dd9c8c9a6771a687c5c446329685d265112c46a444b134d2d288d34b4db5b2425cd2b6988d16a9d336324d5294452b9686345e1fbd1a623c77d193b09f1ebdace43e2e256d35044e99b1913e95a3692a22b3a5eafcb6b7af09b45e1eafa965cd13698cd8ca5a26c58a224cb4d194b6b7a12b6a18a6117adc7c8cd0cee465964b4cb2bd1e4662656d3793)))) (k 4 11 0x5c945552c469d046511b58a827920c8d4b539))
(br 86
(k 7 15 0x34c23ed34ad19408b5258d349ca4b1102228a22e91247c9b23d624c89924cca4192d52d0d46849a2e9aa8e5bc7d0d1478fa9e2fa3c8fa1ab38ce8bc4da632c8f55d345592da6a1a43d2d11b8c95647e1e969268d9488fc3cab58b0494a368691e16e63c7c31e9b431f4499068f8789b16d3b32d56a5)
(br 101
(br 140 (k 5 7 0x13d44cb925288b3445d2b4bad4595525a9736912d266522366a33622c1) (br 160 (k 6 11 0x9d2d4b910f4b65e4b48d27546265699e891668cd2ad2dd08a333726a521259e5b5b13d5295266a5b4d) (k 7 13 0x4793a498a344512a514643a5c0f2972254a668892943fb06aba569754854a5ccd5184ca52a55c84b9ae9f5b58313c634ad27559350ca7713c6326b2b5acb466946c7a2e5ed6726a94c5c94a238552894ab288a949e94aa90a594ae6d24a497a4248946a5112cd25e519174baa69a4d494cf46b0d6a19af2f11a52c8494a2252b35830f)))
(br 87 (k 0 0 0x0) (br 92 (br 143 (k 6 9 0x772249b4ac4969a4ed2d948a53066b0f095d361f4114a14b2d43cc19aa82b51022c4994b92944b4d19) (k 7 14 0x8cb5c9b44c2e89213cb7a69296089eb5d192328f26ca6a6b2b1354ba3293c4cd2534c12944629a9aa952914ab118cb413641a5c89304d23f286a693d1f54d6ba2608952a6a58b5c4b9a713145238d686a4e89a6e5a5b06352a52419329a89cb3aba8a0cf436cb50d4ca94895a88917c58a5da62263277)) (br 96 (k 5 9 0x4963622d6745e52638b547c3c0b4691f4ca31eae4d6db2d11aac8a22e83991e8d1462224d3319) (br 82 (k 6 13 0x992a50d23c8d2244093a26d8e47c3c1f48d434eea0862879734f47d2265a2dc5d2663e1749a88ad43e96d504d20d25d084355d49a96a22ab) (k 7 13 0x12d14d24c8194a2227a9691b0f126d32ad624c93a890d3264ab275135b21a408891c49b23c34b02b6cb4204ee4ab4d6211eb14c93a4b53e4b423d6230c4499275569722226a774b51f11a86a5b111024c9124ee84a0a5288933932db854b89ea5ab11d49d16288a26d2224815a4dab5)))))))))
(br 91
(br 107
(br 82 (k 6 9 0x2ec8b11610d565dd0c559162189a2b8b5142dd4b576176575cd0d2e4fe8313a26c33559061dda35ed5345d7733) (br 96 (k 5 11 0x334954bcb10e68b88314c734597649b74a12d49aa525cc6441936a1962999270f) (br 110 (k 7 13 0x2548ca529aa74b508747c932ad2f4e87747cab5aa642d532889e44394d46a7a505322c2cd4f6524f66aa90ee299369ea42a10baa74a727c1ccee991c44ca8434ab29569a8645c39ad4cd275361a7291299998a8127526b1) (br 140 (k 0 0 0x0) (k 7 15 0x10f20c9306514ee62c4b9b08a0a5b4d688a6ac5299eb4c969265cd613453d69ebc26a94ae4d1555a65593d26d6a4a5111634d87a5ba121e4a494cf5a649e4c4097294843a52d326d622ad2d43e9b8511f69a5a24e1f7725223ed326d6228ed32ad2d43e9b69)))))
(br 83
(k 6 11 0xf73f3350f127514bb4d8fa346121523ca3511236b166b7422da25a9565c9425da9466a4e14c93879425a92716254b35ba08a2eb3632c10b166a7620572085b3a1aa7a128747c7d07958b35bad3)
(br 143
(k 7 11 0x49c2bd094b8b949d093db142e4ad4ba3252b3487b44879725096a33632c118a6884ba1e3ba4c24c8754a0ca36694a1213b8a6379767320e4edd0b93d8e23e906172b1234994a93b2452742542162cd4851956835906b9254a14b82a4972b49d94a2258b35bad3)
(br 77 (br 167 (k 6 10 0x119334ab10f9da8a284bb93956445191e4712c59add0ab689425c976a510f2d58a285ba97276a2a4e20c93878cd2e632c1) (br 161 (k 5 9 0x2731905f2ee764a4b166b744e97666a9427ea3a2e5f21a2f6298e9721e6ea32c1) (br 185 (k 5 9 0x9787982a3a4e7310f66a8a93ccc5da0c58d0f5bd170f6608bf273992645d075b) (br 191 (k 5 9 0x45d8719a3dc3c294c187a8296d4c52a8c93ccc4eccda9887cecaf49aeec190fb1a4f5b) (br 197 (k 5 10 0x29b2b21faf519064aea69991c43cdd66a139725a55a321ae565f) (br 203 (k 4 6 0x2e4a2abc4ae5a8792b6eb3509) (k 7 15 0x51e5663a2ea320d3309396c6f20c9da5e5a558d1aa866cfd1731d2b8c9ba5f0836e88310693b76b652843eb6831bcf67709354cbfbb117238ee334752ed83418abcac296570f45d4649ebc41a662569fa2ea324f5e4cc931ecefa3))))))) (k 7 15 0xc13744b49194a8252b346ea663d8974242a59add2bd4614ad12844452d1e4a966b7457916c51566eb04bb418b919a84a76dd698bfa12dd3047b22283298231279f9bad31ec509baa311968972569425d93f375a660a0cbf2b0c52ec509096eb4e5677)))))
(br 82
(br 85
(br 96
(k 6 11 0x10a88942a1a9c49a9ea194e9b2428da2e88c1c8f1292b68a579295c92b26d079d894d14c793cb44454e5c9454ee5ab51723e92b5093b3354fa191f0f)
(br 93
(k 5 10 0x41d434ad090a72e4a190a2241e4e2144aa85118d8522224f4849521d02d7)
(br 92
(k 6 12 0x4ec535b38d933a392f2d2841cd0e5a8f254946878871e47325ca9308b544b2c7f0d7968d228d96d1)
(br 102 (k 5 9 0x10aa1061408f2489094e4794b54e4253920c9350b2c3ca722065284ab4af) (br 99 (k 7 13 0x24c2fb2eb988711d214be4ecb0fa5095a23d9c28537431364ce4f2b1269599688922409424f5214bc398a649d9d2b93a9c2e92d24d2a2b4f251c1c4b93621c94a5a794bd2708e97d8ca621c9b1be660b637937470a497498c186627cf496a6649c843c91653a86999263ecbcc6d70892b5416594e26ca75092709) (br 107 (k 5 11 0x21e224794b4448f24f9e86359d170be508f65393e5e2449325e4213c2345c8324d0ecb254af) (br 87 (k 3 5 0x96a82cb28495) (br 101 (br 132 (k 3 5 0x4389790946dd1470f) (br 147 (k 5 7 0xb1a673d0b2449ba96a1c5388e2b90e21e672f21f21) (k 7 15 0x67d2f2853d25a949439793512f2d43e4251cec2d5123ca1c9da6c87a528b90f4a6438b14528e5a21dba28e1f8123696a1f7710e3c8ad51a436d08517441538ae4b96751cf25150e51d8c51682909212853b879455453312e5a90b216ed64485baa0a1f4f))) (k 3 3 0x44453a0f3b)))))))))
(k 6 14 0xd1304d71828d15a6692d5c9ae24d82970816694d43c899bc4786a16a2238a4c49a1d176384fa2ec75d8eaa114e5788f5189d2edae63982b514e4989b5193a4796a24ca76b843a049327576dd))
(br 79
(br 88 (br 105 (k 6 10 0xa1254c52b456ca4735849d0773d92e13a776e91b12681448ad9ec40a5c948e6dd6287712a50b756a22444d35a2d727e2ac811cc9135dbaa7) (br 135 (k 4 7 0x99877a1a6c374b5304c7498e6a7) (k 7 13 0x2e4d731c66a4cbb1ae9692da18d731863c1cc15352d9989b35cc139946ab18e0ab398c649b5ca73da7e176ab31cc583d0417313968314ad6695f2d4994615e35ae495304ad55a5c13651cb55d1758a5d98e689ae4ead44896a50873274a7669a24a4a9111249291ce76c10f24b511948e6cd10247b453621c9118b273442264293a525393acd45847c9ccd35cb53455651976dd))) (br 136 (k 6 11 0x63b3483c9caf1bad720e479ae6315e4d9ae731964d9ae5a95e830c159e4e6b92a3750f66a97530a16695ea5976d30836691ea3) (br 148 (br 55 (k 3 4 0x1124b9bad7) (k 6 15 0x1ae939ba63a1233936cb5252d09b37596969d41aedd43cd365a9249c9b35e7657d6432d49216b25789c9f9824b9ba214af13cd410651b747b25d964287328cd357a5a81)) (k 7 15 0xdd25c569825dd345d96a60974569165d84ed276594eb3a9f3f25e92a5b4d18f0724e84a3296b7497a0a044bca3408ba49d09a38b92ecb516add15ec1ac9214bc69d1d2da6a6435ca73d8c79f91a25aaab2cd12d4bb31e0e4b850a42d72d4bb6e84d8e648c9c2e95ab92bd8335))))
(br 76
(br 85 (br 107 (k 6 10 0x2051120c63942658329a26d5c9534d0815c93a5092d4445d235625aa2418d724e9525aa5c2c4a95d9422849b639961f56d4b5725ac1c4bc9327596a59424a897b2c955a962dd) (br 132 (k 5 12 0xa94fcdd8bb0e26b3d28d2fbba4e53b2cb115a5092658b1cbb) (k 7 15 0x50d4e52e0e8b942c12b4b50f2c1a42cb13d305ba5495a1ba87a42cb689a611ecb24cad5a96263890b04ad254b12d4d11339ea42cb4dc9c25d4e8391e17d3b23c9f8f64715c699469749c51c1d965d845d22519123f8ae93a0ecb1a52d6893d5352929b5960ae420eb9305a25d9421428f6992f4b52113c8ba8d96af))) (br 110 (k 5 14 0xc68b9a477284934db5c9744cd118a8996ad322ca3) (br 96 (k 1 1 0x10f) (k 6 15 0x5192707224ad6385cb229ccb4ad62a849695e5c9ae9713a8d8428c6971ec7f21c8b20ea320e4488943a9d720e6972e47b628838f644b5d3f5db4c639ae4d92e2345d62ad43d8d14492f0f))))
(br 73
(br 88 (br 137 (k 5 7 0x1546295a9708763a84639825d9a2b508bb5cd15d8cd51936dd) (br 132 (k 6 9 0xd725cbb18e6b98a5dd042ad4e12e4a512d723ca76398b0f18a5d893a24976b88146cee23f4d2254ed3) (br 87 (k 5 11 0x839126894e39a524eb4c839126b93a972d4479365a9a666982ab) (br 102 (k 7 13 0xdd152a79ac4b65254a72c527244a8440a8a53d3d34489948974e86e913291cd4e0c596a5ca163956d712e55887a52891c54e29ca62f8d63bd0c305ae25a9493ad76e94227e6d374c155a6c4d9411826eca436d3517e493b1f) (k 7 12 0x14ed32ecc7304911ba559761a5a29b1ba96a8a244ac922979491e17369a5a891ec0334590a5a88b74275a61991718d57075d85b5454bcb44ba8231aac3d8ca4b5130f638275a7591a5414b496a35a243c9712d39b7582d7))))) (k 7 14 0x3349b2b4c1424bb2bc3458e2fecb59c54e4e9da334f9f8d72be0e4cd2d6e92f41182344bb31cc1938a16ba1257cd432cc71f4ad20ca76691e29f3f3064e31cbb8495e334d16bca456cc126e4e1824b9ba8cb2c9b31d9a2edae35d5f11))
(br 70
(br 85 (k 7 14 0x1646d43a424ce5ecb25aa5a52c1182b114ebb1212c5825a893b067921d969b0b15d9075a92e65b5c6babc4d94251d4d2835913a3f92e811a2348f2609521fd03290a743cdd3e93f18cd62a5ae29d4311658a1304571d55e107539ae6ec4441d4f2d214af0b288a8562cd19a569a309) (br 105 (br 78 (k 4 5 0x25cee35b5c1642966a92a1) (br 141 (k 4 5 0x18ad741c318d640a9cbb) (br 57 (k 3 7 0x3da2e4a91256a5caf) (k 5 15 0x628e26e9124a95a3155e3f94618c3334e3f21d4e68976651af5312e51897668a129d5e81)))) (k 6 13 0x1225aa6c8134444d2e489948f029c451f286a68b8ee52466c3cb54b4c61435345ce6d70c5969ae5a982af1453365a879ba5a90968a8c4d888b752d2d5ae60a12bb)))
(br 88
(br 105
(br 83 (k 7 13 0x1073744492e2bc7f488af25c9531ddc41f32a595e1dc5b2bcc75f2bea6a76168af31d1c2248b25cdd3a857ae51b288974fcdd9484a9dc5b2bc8b3189c8392e6e8cc458b907aaea5a8146d2e4ad139f8b92be0e335ba3f1134d42069ec88e74d2d4da222cd838d7284cd448a135dba8727e2250742a92272cd88942ab) (br 85 (k 5 9 0x111509a2cd24450abc2045350ae42152d4a92e10a9acb57221c8950b5c444d64b53bb39432b) (br 81 (k 6 9 0x5c9029745c8715e9d887424af95ab6a79dc378c62e4c517d0e4b94d25d698bc4c2be8aa98ad4e9412832d0eea7c7d7307) (br 93 (k 5 11 0x716b9ba9d10223e29a267b4243f22cba952b45787747caf4245cc4cf6a1) (br 69 (k 5 7 0x6d669cc872742852d1e4da4ed1f4b4ad90ae45c90309) (br 67 (k 5 9 0x22450a5ab94ed09173130c6d70974a50718d173592b4fd17898c54aceeaf) (k 7 15 0xee7b40a84a92241ed724498a9109d37a543168a35d2b1c4dd224ad9482e8da489943c8cd6b8ba969dc6bb7489254a1408a3acea7b5d078d93a14c35d3f41d132992c28a2e6b0892b4771ae3e47e9e47caf2152d8386b9583d8998c46d296b8ee359078fa267b5ca5c50877285727f)))))))
(br 85 (br 81 (k 3 7 0x1072b4d1374bb31c8f) (k 7 15 0x43c57a6b2d0d218c73578d788a1e35d2796b44b5374508b92b4dd28656b3ab61429ba1857a6c6ea85ae50c99cb4509a3553760e2143c8ea42c44a153b3441dae11ed76eaec4b4a16b850b5d0e29ca166a12c711e4ed3629c9b6695ec1)) (br 93 (k 5 9 0x35c26c8f2229528443a75ae26da2dd02eaea88b75076b98eb5) (br 69 (k 6 11 0x23cb930441d9a8990ec712d23d5e1cd1329c25a6ca35c94d57d4121d8ea108fae55b2448749d8e689830f1a266946dd) (k 7 14 0x5ca1e60a5c39a223bb74a9a261de36399a2b519a2a496a22cd6e831c3d2d0ec7711f1a6a6734b8998e6cd508634cca99cd6a2671b28699ca48f1cc2991b3191f8f45d8268b5c5c96a334d72d542af15a63821572971128990ec79687b0f644840e2d073152f2d668a129c1ed4e4cd4247cdecd1774bd2e176b6c5879a22b25492d446524eb348991ed16e88723cd12bd6aa3)))))
(br 136 (k 7 15 0x68942cb304bb31d0e182a734cbb31e96122cb53d3f56e5e4a8c125537270d294a329c886a447d3c91968897548dd27e515088326c879063e9366e8ea34a44a90d2a1608838c6a711948b2c4ab44839baa163b3428d9644906478894a88cb34c1554bb50936af1075a9226e9425483ca3294a44d12bca92859ad7) (br 148 (k 7 15 0x5c9366b919376b2cb18242cecacabd2d06f6595e96df44d9ae95aca1b491334ad276fa2e4cd274ad304ddac9a487a5a6e90f34d194b4dd34cd45f4c12d466c6541375594d5962b2cb4d49a4d50a968374c1be86bc64c1376b29ab2c659366bced494b4d25d1594254f49d3f4d4374976691225e5e909478f119209065f6bf651ba8ce759649cd750c6ba6d2b29e7645d2725c45b5d5e59d4329e5a81) (br 154 (br 52 (k 4 8 0x28491274dd3446eb04c71ba6b9a25d98e81) (br 46 (k 5 10 0xbb155839559fa9a6eb2cc124e6bcb45c9764e98263a1549) (br 40 (k 4 11 0x4935c9146450a7ea6a5a2690256ae47952509) (br 34 (k 5 10 0xa68fab9274d131cb53741cabaa6a5a6eb045ca5a3d8d131c7b9f85aa1d211e60e4b9ba81) (k 7 15 0x3698250852b9245090509b57284dc45c98e6096a6ed643692e9f9bb4112128cf6152cb2d4bb344c71ee7e2e49b2bcb52ecd135cc783853ae49d2d4c74b9ba810d331e7e1527ba68b9274ad2d4bb34435b5cc783827a751ac5765ae4d72ec9d31cda6e971608b450976639a25a8cb2ec9131c793693f41ca1569ba3758239))))) (k 7 14 0x334a906b20cd766a846b90725cddac895cfd4d3749766884b754d4fc979798f51b2c5955b53e7e4ba0e59525a6abc2872f59c8728d96698b935da25796a5d89b49c9735d9b3b1275c95e4d8dd25d9b2d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, true), (133, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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
    ClosedState 115 238 (0x2000042000000000000000000000000000, 0x6fffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000040800000000000000000000000000, 0x6fffba080000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 110
(br 132
(br 101 (br 94 (br 174 (k 4 7 0x12b2c2a9a9ea6913290b394a333d) (br 158 (k 5 10 0xa950636dbcbd334ac4490f549472954c4bd2b505294bb02c7) (k 7 15 0x14f5867ea1ca491a574914221eb4cbe52a1a6619561a4d34b8ad218e9953561b2d04a0a92a6e5494a92a08a52a4912869b8d099ca69aa8a322a683851335069a24df495a8250d41a6a43752825069b6d))) (br 82 (k 5 9 0x27545879198d8c34badca321e53acc4b94253922c7) (k 7 15 0x123195595321324399eb72cc8a288ba132b730cb334d042756e5392254831c9197a2e89a468fa74a1195322ed349e94262a327504ce1e9192eb728cb32253a0694e91e2147d4cadca354850533655f450532a7d7459533451d58b29))) (br 141 (k 7 12 0xb330c35d6e6998e61a6459a9ea193f50e3ea51ae59a8650e662e3655353f8fd0453e5e29f2fa0a8659d3f2cd4391a6650d898caba266d72cd439e8408c34d1a48929aa15c642bd062af69e33cc7b9966a185b966bd6b8298d717d3c61a8a6528a771525ea263f29) (k 7 15 0x17a2ecb331e9a152bdb08bd248bd4cc6793e7f14e4fb1d3229c9f334c52a4bb2e853966bd47c5e98e99338e233cb3314c7294993d8bb334c5428cf43c3354e8fb1d472f14a29a42a963e2571f4e8979dc4ea14a1a5f1f4c8c70a726e9aaea7a810854c94e4918e511855f53d9498e5909b25d023998e61132979a57a27ea1a5e95a331f5244651e4a57d5d4fa53af55223e95d4c7350d2f31d4527542b7)))
(br 137
(k 7 12 0x4b52b4bd4f45c56a0e96aec4a5195698a5d98226e8b1335747d2f15ac396b1c96a22d30569831730d8e5d90769c8415a52b1d3241f0e32d9e8fa9e9785ec85354662f3f15a60996a389bc44cb51dae2ec6731e5e31ccb8ba9f33)
(br 107
(br 162
(k 6 12 0x2c447ab247d2d564a15b88d65a0f4d12665d84a0a6a58dd42dcee0a54e9530f25c7f659265098e990999aa429eab29489945d62c1)
(br 141 (br 187 (k 5 9 0x12d595895f4c4a5b4d434a697abcc845854f52b12bea4246c6496b1297a3311) (br 182 (k 6 9 0x99d3434932b4cf44ce9ab2a430d09929d7ab2ad32d14d5766696c44444b1a4845a44c74cd794cd04a0a226698319) (br 89 (k 0 0 0x0) (br 192 (k 4 8 0x4f51147ca7a9aa4890d3d0f45e7b294b537) (br 197 (k 5 10 0x1210b741cbd376cda350d230a7cbd4351cc645cb5a2f2f50d0625d5d2ed8629aa7cbce630e4763) (k 7 14 0x132a725aa92849d14e2f48d29d424e8b154a44b7a5e45e1e678cf32c54adcb12ee9e4bd0f33f8e5058925a90af4b15f44ca7a96ca77a45d0712e5dd3f66a50c12c4a79491254a32cd2e6d1afeb3ade5cd3d59e5e8ba0e4bd41129c792354e92b2aaf3d4dc88a5333a7ea429ca5336524a5113369a535218692f41e5b9f22ea3a1e97897ca54943466d05194869f95)))))) (br 135 (k 6 11 0x8fa5290a5b4d25291a4253e7a96a6f5727a968b5d3d5994894ccd5b55ec263b2c4c8fe3c9826692a508cd25d6259c4425c735ad4b618c3252b72ce664f62f2f) (k 7 12 0x18283aec61b1c53d43a48acca523ab949284bd55cc79794f242566527f19c27d2f539825eb1d960cda7ab3294652f4de233318223d7753e6683d2c99899ad72f51c63c1ec631d33cf8c72ec4665e31d4183d8f2a31cbbc590747f0223c3c97650982c7436db2d))))
(br 102
(k 7 15 0x43512bc92d3c9528c88943479466b2a529abc8f254893306b2b105b996b095b4558d52aca33410a79799e87a2e0f2b72b4853046924c8da5e4295a60c7c8b94ecba78a91d4c12c52dc08a1952ad124294a95698a8115a5498ab10a931502449634d3068a10a4999656a046930456a8660ac6b32917953d6d6e599564f216e4e90a6598b4f2ecad0a72b55d4369eb12ba86d64aea3ec194a3311)
(br 97
(br 143
(k 6 10 0x25f1b26aa5a56a3c3c5185dd5d6e2c57560996132ce983292c5418d863d2e5e14b354354116467c62e15324098258ca4a0da69b45)
(br 99 (br 162 (k 3 5 0x4b494d2493274c1) (br 155 (k 0 0 0x0) (k 4 15 0x4865eabd0d7f17d595cc6b1dd5b26d2b45d0f))) (br 139 (k 4 7 0x9bc6c58b0452b2cad17a65a9c65982b7) (br 83 (k 0 0 0x0) (br 155 (k 4 6 0x8f2f4774bc348b63bd14888b64ccef59) (br 135 (k 6 15 0x12ea3294ad27c4badc2dccb94a3690a46a5a8aa394d32e7a99d3c27cb7a794f30a964ba6c59d73a2acc658cb17c9b2cd2f2b) (k 3 6 0xc9adf1b4cca3256bb)))))))
(k 6 11 0xa30e62b90251b2cb3099504a796a3e3b9422828ba5d96b712e50845a2e999cc99d2c976055a24d3325d4ec705d838a15b93329cb356946bb))))))
(br 105
(br 97
(br 75 (k 4 9 0xdf17d1b51c8f27d3729cb7) (br 145 (k 5 9 0x31c44cb756a9684a9f1f14f2e44f47aaa8fc3cc5) (br 173 (k 5 12 0x7717d2d1124fa8e05744b7d1e338bead05719d122fabd3723e89a6ec7314b7) (br 166 (br 98 (k 3 4 0x125592e4d9) (k 7 15 0x519ddbe5b8638a64f96f450ee8b96f4f56c7c27d5b130ad6f96e8321e6f96e244b91e4be91a3ca255a2e48d3652a8f06393e478523c91a895696e5f0668889ab735a51345424139b9ad2894b6aeafc4e3ea791f53e6e2f8568bebf9471f8b96ea7)) (k 0 0 0x0)))))
(br 132
(k 7 13 0x2dc9733c6f88f62d235ccac3367290a569289ca568929a92a73235cc7c5c8b96f9ab130cf48e3e89b146a88fd345f5c976534bb46e2e6298e31d2e5b8c52c4cd67a9c6aa4a44d4e4f857b54a346c9f8792b5fd1f5b92e46d9eb3)
(br 137
(br 111 (k 6 12 0xbb2544d5295dab4d514eb114e549064a95acd08fd150d4a54e275295497658b1410f4d5791647aee3da7ead91f1629acfd4e4b60eb9) (k 7 11 0x56dfc9cafe6722e679ec45d9e63daca794e8b98f572464b84cce5799f94f29d798f84cce4a71f59e8f13f5389fa9e2e48ca763b54315874ce7e53853cfd9e5e63f1117aa8a564ae728893f9a89acfd514e63221cb933646314b92cca7908638c7678fe991bc8b29c9bdae5b07))
(br 102
(br 89 (k 5 11 0x5897a88a532515f6b23e57a9c43d1f2be8b414cc3554e99ddc444a12be1e29d2567a0f59) (k 7 15 0x33d0f2dc95314b91424492a48d7262cac5b9be8304f95ea1678df2bcda918af27d12246448d2bb9aaad4a8df246b75c8cf48d8b1f04ba848920ccf5897a284875d92a2c511204cf568a35c8d52b4955556f0711220e44afab94dcb8c6d0d5884995e86ac475acaca2365cac6822d26d2249723e9695ecf94850cfc8fa2497143076a93f4dc9fc7c6ac1e22a7))
(br 162
(br 92 (k 7 15 0xdf46c29dbeb78df5da964ad73073a6c7f264b4a1c28d5bb8b1356d2ad9b4465554c9aa2bdbe8922e4186397c869128bad29fabc8bddc738f9ec23e62cb4a1a68afc7d174652b4dd3923e3b92650a729913269a09194b48ca5a50a666a22cc729cb7588a72ddab071258394e5de3e57a1eb3) (k 7 13 0x1bf2b67ae6ada9e7717c244932355a17c93238bb0d6cf3e84f92258b3cee2b46b4482655a54962cf4fc894ac7c15a99638fa5d9be8f08d1d5254449928d9e509626a93963a9c2654115244a8f251bca78fa1eb3))
(br 92 (br 150 (k 0 0 0x0) (br 177 (k 4 8 0x2dc6fa7e5b93f63a2f2b27ea727f07) (br 182 (k 5 9 0x27e91cacabae66cc1c58acc2a71f4ae7ead8df1bf0f45d1243e464853f4f60f4f) (br 187 (k 5 7 0x29d6b4cc83c5cdf12b9fab637d12919394d60f4f) (br 192 (k 6 13 0x589aa4f532a11dc508ee1bd5c8ba1e9336417e564794e59abc46d39a6ab629a3e95a5e97d5310c9e944899f8b3cf53f4e5358391f41e474f) (k 7 15 0x48d391a4854359fab926436ca6ca1c6c9cc87a5643cdf4794e59abc9e93f4dd1743d5b368df4dd0f22f1f4fd5b448bd5949fa434d5f53d8389fa96a3c7d0791d3c2445b1a437ab8a72cd5e499b22ca9ea6aabc1d5b5452143c8fb1f3f23e83c8e9f8b)))))) (k 5 10 0x3166b434a117c892542fc7c25d6e879be8f19ea7)))))))
(br 135
(br 107
(br 75
(k 7 14 0x1065995ed1ab72524ac11259aa5aa09255054d9ec8c30d099ea8aa09412cc3b74daf68d73a5aa71b2322534d54447d25614644790a4cb1ea4a6b3d848774672a2528dcf459d8519a0859e7a3ba336314b54962c32cc63c8e4b2f1539288f56586a097330e8b3708f5e986668bd294c36a92948c919868f6085e98261cf52551541187378d89a91b91aa4c1284a52bd974f)
(br 60
(k 7 14 0x24aa5a328da2e30b4d335258fd1452652b6c852323665a9e2a65c98ebed351b91a2292d044951a369254e89d1b6da424c350525a699b2f17330eb2445492868a30e9f370a7b2e5292a822c48929aa5306922c4a988ccc91a66a4aa6594731666094aa93368a14b45c58adaa745c09112e461ac4a5bbadb2d)
(br 55
(k 7 15 0xb11365495e8916e579ec2651131d5e19aaf315964190e575813347b5b9864d9532330a2c50ab789b2be9626d9a51449ac6a9a475719657e0d9954b044985170c872685121c99aa8d5152b9c0899c6d371ccc629b4562d8156652b307348d6e0e6b718d6248d375791b1cd66cf)
(br 80 (k 7 13 0x1cc830a52d8f6419232a4e6b733c4793a9b89d2188939a6c8b0b1319963b8e614d5b1cd16304a54db1c998893984cb5646af0a53058e31d36931124d92542499aa84d934afcb84dc94994270246d37266d53194ab3) (br 50 (k 6 11 0xd530c91304c518649ac414d9e608f6b7112a91524497208b608e244aa49d619361235490a66b04511ed6e2c4bd32d9e83) (br 45 (k 5 12 0x2dccf0e691abc8b30c930a92e5826a8cd2a47b5b9624793a23ca52dd964999e83) (br 40 (k 5 11 0x9d254c5334a51c4c1204b12246188f22d0a3089d398b324ca5c0845b0ccfa599a83) (br 35 (k 5 10 0x731fc42a9666b045990e619369d22c679866296e5994a589822bd128d) (br 30 (k 5 10 0x9d1b447a96d5a36670b7305173390c5499a7f11e4e9cc5b99e8b15238ab260902589128d) (br 25 (k 5 9 0x23c4796f1b58c43152ae8c2668867f22c679cc33cc1578c133d6e274af5994a8d) (k 7 14 0x731fc852a4cd13a2cd523f8e645d045167ab68a63b9372d14a4c96667c6423d522ccb723cc32788f24c56274a92cc6e2ccc3314b10f6b716691a9e44aa4e61dd190db4f224fe0e6b730c934586ad745524649a055e8d1324d9625b88f54a3630ca5a6c8f2792353c6e13c862744346cfe2dc9b23ce633d1610920d845894a7714a60a6c60c642bd8236d3c893151a29)))))))))))
(br 132
(br 101 (br 80 (k 5 8 0x811a4a68da428fa66a9425cdf9e8faae98a990c725d3223f1ba6a4abd) (br 55 (k 4 10 0x3a8faa917469264d925236b1462ab2cd19ad5) (br 60 (k 5 8 0x59a643eaa44c98a40b64408fab91665cb544d53a5551f2cc6da6a948ca4acd) (br 153 (k 0 0 0x0) (br 50 (k 4 8 0x1235491ec331c4c93a18a9733d52bd2bcb9) (k 7 15 0x515491733d28aa49294d67b5504798e913652e33c3598a59a5c2a45c3e37cb3a365ba2e4098e97198974d529174691525caf453410bd3352f1916e6f99e2dcc722461aa4c518abd2bc6a97ab34b8f45290a63946579414657a12f4146532315b25c91c6793e5b8a3232a510227512bd334c54b9446f99e4f8c516e736cda364c62dcc3310d2328caf30d2e5b)))))) (k 7 12 0xb91b25785ca8b2f37d2550cac516529f8d591a4a9592b50c7c50ac247d7356e9a2e5be9b16e6f8a2cbd61494df95867c94df4d93f24b238fb1425d3a5c8d92e44b91abd23f4d478cf25d461dc25d86cfd9d8b5fd738d89592b5e99a972bdaa4bd251475712b4bd474cc8e1cc9b20f2e6cd5721c9b3bdcca49b25e8d5469437f27e94a4a95c7d6eb3))
(br 102
(br 177
(k 6 11 0x11737c4b8c12f4a55b9336fd3c4192e3e94f5053345c6116254982df5092916e831dd8a5ccac37ace3b85794b291aaa38fc5794a750fabd4b8a125c6f638419ec5112291886618de972956ecb)
(br 182
(k 6 13 0x69464895796e2dd7a60b2c609128ca6c354a53c8a53563246512ad0898d8a5a28972ddaa4eaccc51aa3a97ab9)
(br 167
(k 6 10 0x5192e61a0c61ae691a669b0a1b2aaf2b1414393e578a55b9413ba8f1f12e51d172dd864a5414f70651ee625d674f52b51e469fa66cb)
(br 187 (k 5 10 0x88da46ade4b90c1caa2252c6445cc3959064d97219f2530d335991165d64bd) (br 192 (k 6 10 0x284772e49b28e9fb2c4ad3d92986b32225c54d4a422ac5119289b2532b32dbe4dc6aaccc561a2f45) (br 197 (k 6 15 0x16555caf27f110a59ea7e88a82cb08f8ce5b92e9ba578341936c9ae664d693158624b1f2229ba9858a229bc949bb0d6745) (br 202 (k 6 10 0x2cca1484a3a8325554a0d9494a335d0a1958ee305192863e4d8609871f4ad8a142731871b15e9d35566295575c4d52848db05962c57345) (br 207 (k 5 6 0x1972517395a6f5d59445e5632cb3b389fc466e5054d33c5bca63f45) (br 212 (k 6 15 0x5e44dd4192aba9eacab32caa10c79b9625c966659876708c9523cab489284b98fa6e495335999622eb1234a54d84bacd1f5785baccad3158745) (br 217 (k 6 8 0x61a0c9bae695a6c6fa4aa09871f1719291ba08af61accb9a3eadb2c509724d9334f54165846aab255056759) (k 7 15 0x4dd232cccb5fd1f25641a3e354b9598a5e4c832cd7354d332569b967594d91f2cc999be8ba6cbe47c59aa699a469b39f1c45c7d509174b93732d1f37abc449063e92b4deb24a936304a52cd235698a4ad37e3b0c5c9662847d554b34d86f578a0b2d87bd)))))))))))
(br 97
(br 177 (k 6 12 0x16e6f073479e656ad16e4ba0c1b28f17d2ec509762a6c11e3ea94c514a44af49b14a9d09d628613eaa44a4faaa91eaf4b84e9526aa5c47a956ecb) (br 172 (k 6 11 0x15e8f20c9b15f371822b4d58889b4ac5120c6f6c9261bd5eb31662bca3275aa0fa4da32970da792354a11a9737d8256b2c2dd96505b2b9) (br 182 (k 5 9 0x97266cb26ca6dccb4a4296a6b1f29b2b246608bca5d172dd964d96f52cdf1bd722bb2325d8b4f) (br 187 (k 5 12 0x8f26c31a9a8da2eafb0699b2cafc7d571626aa9b2b0735754b479be52d5e26a95b2c9526d2f4f) (br 192 (k 6 10 0x4b4c1a57691798f9119ba574d2578519652ee64d88d4d52d8fe4c49a7a5e9172dc9ea8f235cd83658b94d94d48cb75698b4f) (k 7 12 0x65c39a8e4bd9ca3aae25ececb26c63859e0d73ab88321cc7a5a8f1f0a925caf5998a52d73372d219621947674dd6b55e9b2b14a2dca5918514b23ea5c4795f1714ab765860adca952c65b7d7225c43a8e5b92f2362d3c64ca92bd6637d8232c952cc9b4ad2e2a4c11be54a94554c51f5964a93697a7e545992f4aed232c9b47f262949726a56972c11493663688c8e9f8b))))))
(br 92 (br 167 (k 6 14 0x51c8b8fa8c609b29f0eea3a2ecb02c48f1fd0a832854a296de548b9996734fc4f28982b723eb9aae65b7c39952a5942af) (br 177 (k 5 7 0xbccacabd1441dcd67252c9b02b79be106df2a68acb) (k 7 15 0x32cb356424e3e9b966366b28716665ab25f07313cdf2a68b951168b8de329064d53d2754215acb366b22b4306de6f95345caa6c4b49318e6fc7c5bb2e8b9f25a42a9654abc9eb1a56b26b79be2a51737e8b8b19657b46c98a520ee62bd2637d6ba996626e59d342864a6fcf46fab6b3810df6aa6a0adc0c956b45d33167935bd4b37eb37729abe902528df6aa82326b79becb1beb7caca0aceb36d))) (k 7 13 0x6a8d5468aaa8eb99cd2ecb2f46a8a34dd82a10a5a3eaf60895a36a123c4ad42af47d8e2bd9e5989712ec12a4b1a66b72cc2b6bac094a608b35499329e7345d2eaf15257a4596304a918258abcb72cc9994652b2c2854ac74dd14c5))))))
(br 140
(br 75
(br 107 (k 7 12 0x53c48c91d0e9ec9a8e3548f5bd374a65e83d2c539525299a2a582619454bd4f57d8ca2aa69ba5241daa47aecb78de4fa6e2e2949344857a94a0537a789eaab4f42541979231cd2f67c6c3548f5e98230d4a4d8c344c935393ec7) (br 132 (k 6 14 0x18e6795ebd17aa5244a9334978cd63a2e6fb2c65a6c9513d529524e5255e99aa10c745d7a66b14b3) (k 7 15 0x14f0ad6c927171434118e8bb2ca70df4ae8a9b8c6b996364ce691926af2cc182549143988911504ba4a5593a9114697a5286fa24691c479166c16ab3425e47a6ec717a49c5d4e37d1b2dd1765966c325e4dc8115e61a3d76b18399029961c6f53ca2a6ea72bd2f15947a6e32cd9a2c5e7e0cb9aab288cfc65a0e6f14e8ba3c9f1438bb3c9fa5b2f30d8e18e9926a8d205116f8df5165313)))
(br 65
(br 111 (k 5 11 0x142d519729505591aa4699688a82cd0bb5866a5c902889aa94c4c3691267c243055a5b98ac3) (br 141 (k 6 8 0x26ea7adc5ba6f3f10958d4f5bcbc528f659a7ea72865de6eb3a46655095065e3046d2d2a51413fc8d77a7b5c14ea5504d5a28a932cb327dae2f59b07) (br 159 (k 6 12 0xa733cb71595c8b93559a33e12a316e4793e538dc334bb5b99e4f90c5399e4f93c5c8d584a265b19c889aa658b94263e97a2e2ee0e4f9cc538a52556e67a2e7f) (br 165 (k 6 15 0x61b5c7723ca733c5699a5e9b220f453670ebb0d75d9664d93f6f1ae4394e4f8dc33d76431862d291b5d0733d764f14e4998641d3e6796c335095d986670bb26dae6793e7309f5657227d0766a12a3) (k 6 15 0x45c4dd531fd4f6b94e54d376781ddae8ba0f451af5d5448bc852d426de53d2f29c5c9af6f28a899875d545094b70e6152327296a8b07b1aec9f)))))
(br 60
(br 150 (k 6 10 0x28a6b987112046ba3489ac6b6a8a61a6435d32b194e5c96361a2651652a51075cd2f4de265c98735) (br 102 (k 6 12 0xeacb2948d3545290b4114594c7cb8abaa0a84b0ab241cdf31ca1ae894d171ac2863a6745be8a9216eab68df31e4b11) (br 174 (k 5 9 0xad364c529cb328a9caca40856b1d3337e2294c4c4a5415498a50b5caca6a509b309) (k 7 15 0x28c71304958cad54a48dc44889aa354d9244c16d495316fa354d9316aa9aa4a35d092975a8d0b33049e14ad72e5766f8aca82a51a453a65113e8214faa5444c12b2b88eab91e941444c126891304d946db46a845e3ea7a7e5b94e28d1729d9e29d3f45528c148cb36193f4ccdf2426fd9626ad))))
(br 148
(k 0 0 0x0)
(br 55
(k 7 12 0x1b45c98a56a646915aae98b410ada0a5a810ad1f6262146d315af110df9e96f37efa56b5451537ca945be8cf228936aa82cd11e27e83d1461a3d379aa3640860a64952b4cd6a884b3d3f152b341e8237c83a266b95e871af5f15eb89d4304c56b95a57a66228d)
(br 50
(br 80 (k 7 14 0x305254e43e9722e65a5b4b94b4da628bb2bd5ab8a646ba1254c41d8256a734527f379aa348115a4e5252b51a9a8ad4cd041770748ccf305ae494c1669394fd338989ece433e6a9949612bd18e33cc72f62633c6908abea7c93234bd6689bc6caf12f60a47336bc442b265cf56d134bd5c891a0f551273d5659a225076b93f37c3066a91c8460cce26d5) (k 6 13 0x3555e48926668cf304895493ed71ae9b2548399a6aa9c2f532409b260b1467911a28af4ccdf89986ad))
(br 45
(br 80 (br 106 (k 4 10 0x6ba26a2cf58d1bf7d16e8d2b4bd1235c55ecd) (br 136 (k 4 6 0xc726e5d98ed726e6798eaf2a663a36cd) (br 94 (k 6 10 0x8da6ea59763058ed71654f67246d3292c2414f3948465c258e4597129cb94de7e99c4c65982b8a82cd) (br 154 (k 5 9 0x314af1f5090dab928a9b972a50c54c9a44b572a9a6e751074fccfa2a6e8d) (br 160 (k 3 6 0x1452da9ec24d72e4cd) (br 184 (k 0 0 0x0) (k 6 15 0xaf27ab94249e91a56adaaa82bcbb1e9833d1347d23489ab52db2a945165a56ab39509695b6552e24639768dab37d))))))) (k 6 10 0x2bcd515e61a26ad15e15e4fab62684a3c61a5467a0e2bcc3448e230d3248a9c29e2666986c514b4794b9b88929daa29cd529636d7))
(br 40
(br 80 (br 155 (k 5 9 0x15e489734522252ae26a97acd246a9a674f27a9aa5ad71119fa6713) (br 145 (k 4 5 0x6ab349aa4ad744c5ea6b09) (br 165 (k 5 9 0x2944f57263cd4bd1ae5c99b7128a8daa7591ae4959aa2b5511) (br 175 (k 7 13 0x2b5415c5952828d5f47527abea5aa5236424cd63913b8af4668816b95389c4429cb399a7e8d9be63b544cae20ab2a46afa3a94a888c72457a2bd3f46cc737daa0b1323491a3aafa528d754d1388884b1d7a46cdf31daa47) (k 7 13 0x5645e9aec728a8154ca0ae2a28eaaca231b17ab927e8d98e6fb5433d8e4ad7633dbe2966633e3650c63c6d634ccbb19ea3a3eaf22629a8699b7c8e17ab954c40a225eb1c639bed5047298c659c6c1656d0720e53a3ea7af5711d5172cccf093638c733d1f579766f91c3f73))))) (k 7 12 0x264d954c83912609b2d514a62a0429502a993337daa295098ddcc8f28aa98a540a36224d923e90a7f451bf256ad7ca094aaca229a9ab4b0d7a99024963635d076ac8c445413668a92a5a5151335e6b37))
(br 35
(br 80
(br 111 (k 4 4 0x2645ccd5110f644a0ed5) (br 155 (k 5 8 0x9f57973451aa5eb34a9a674f26663b5c9fa6713) (br 165 (k 4 6 0xa31cc5d9464f4fc6bb1c6399eaf) (br 145 (k 4 6 0x90b1d6319e63c6ca0a12a7cfd33) (br 185 (k 5 7 0x2a6bdac6c7172bb23e97c6c53d2f6b96e63a2f33) (br 205 (k 5 11 0xc75158b35499c6c15a991a5111aebd63885408752f5720eabd446364fd1b4cdab87) (br 215 (k 5 8 0x2222b532c717242a0467d4c99b5467c6c999534b67e4b6375f) (k 7 15 0x2ecd52c6c71aaa2aa73f1ae9f98e8bccc67c6c8f8cf15a991a51112f89a126baf58e0e6c72bc8b28da527f5d21502a99351347d4b4cd2f5722be3aaf5118d88bcfd1b1ae53a57336ae1c58d8e99884b1e7e2ce3631d7b1cc8b28caf58c839af1b22f332ef0fc3))))))))
(k 5 12 0x57936bd2b422ca35e98a56a649aabe8894a9baa647a366ab045e95a5298a8115ad9))
(br 30
(br 80 (br 155 (k 5 8 0xd557973451734f334a28bd5066663b5c639769fa6713) (k 7 15 0x60966ada0e991d463af51733c565111268a40972a98a747d074fcdf6aa3613f31d0d3354c5324d8e2bca733c84b1c3058e99b5c662bc8b9af3337cbb46c318a643926c705d7c2ccbb354c5a28bd4b5722f59a1ab6519f35565416b92537e1211ebb166af10a57b1c66a8c174b0bb25e8fb1caf6b9254f59a8994156407363916a5ce4bbb2af5254d61323)) (k 6 12 0x46c8113f2136f5151ea9959444bd40a362b4cd6ad7c6b8d78daa63668a35ce6445026ad2c41ea6408d78d9076ac8c3549ba298a61933515ae4fd338999b37))
(br 25
(br 70 (k 7 15 0x4ce834554c839be811ae839bed546c6b9aa33e8aa98d741ca5314c3408d7398df8dd2c478e6595aaa9a3635c73334d554d1ba5ebc41d8b1af6f4790241cd76aa363556f514cf204731af1ba5e6c6a99e1aad741ca737ccfafaa68d86d295038719e2dd0737daaa9917408549965994ad737e377315e19abd5b99f2328aac99a529864cdae22d3f4ce2737) (br 155 (k 5 9 0x1253555e5cd1429d175158e9fa671323663b5ccd) (br 145 (k 5 10 0x27e92af61266b1c5d9964d966d718eaf17a56adccf) (br 185 (k 5 13 0x23e278be4db1ccb2cc63aec63a9c63ae28badc6aa8a63abc60b7ccf) (k 7 15 0xbd2e45697ad546c639be57966679ae5387c6a9095eda46694b2d11f4cd4f4d8df2bccfd18d546cacb1e8633eb659d2c28339596865994745d0733eb641ccf17aa729699b5c66a12c746ebfc314f4d909a1ab65986fb55531ae84b1d1bafebca1946399269996667884b1caca83452e45697ad546cb3afe6c26517579be678a1a66c754c5eae4579bed546ebf87)))))
(br 20
(k 6 12 0x16f51449205532669f9bed546c6195a62966283455a4914cdaf4b2a68d9aa204599af1b54cd5a5e1c2068a52cdf6aaa635e37730bb30e8a6299a3169e4fd33899695ddaf370cf41e364d66e2ddab23)
(br 15
(br 70
(br 155 (k 5 9 0x41e823362235ccd6aa6b452de49636a8a669fd648da7e99d3c99a7f13) (br 145 (k 4 6 0x20f5315c8120f1b09b295ae5ba0ed5) (br 185 (k 4 8 0x999be40d14491be37e96d554c849af1b) (br 195 (k 5 7 0x2cb45125531bed546c8890241cd78d8d76aaa74b) (br 205 (k 5 8 0x2669fd8488ab34520e9fb551b0bb204571ce8a41daa35e374b) (k 6 15 0x2669fd8447e22caafa52acaac9034554c999be9fb54849871b186669415651115c81a28b32b4cd6a8d71ae61ace36a9d2cb19be2ce669fa3647d5b41e97c3296a99654d5aa35e37af))))))
(br 155 (k 4 6 0x27b453345699b592674f18e9fa6713) (br 185 (k 5 7 0xb9354b1a6649b1d5317284c6c4d9263189b399674b) (br 195 (k 5 10 0x204bd2231b1aec7355530c12b57a4cae2a0981ac91b888bd2b5ab5f) (k 7 15 0x889b55d0c76ba12bd4b4ad0bd6ab344f57d52a82ae852d151356a5a8899a334ad6a91b2ec84b1c735ed7cad8d783a3e5051135449612898e6bdaff0c668b36b8cd848bd13452a22cd2b565292b2cf488cb6bfaf2ca33682ac91b888ad2f5aa1aa26ca62bcc74319aa324c734cc39ace979b)))))
(br 145 (k 6 13 0x4793e5b93f58d8752d334db1c21aeca3132af0c72ecaf6b99a53e260cd34a4a4caf6120124a354c22f55d2b5328485441ea64094f19d2f4fccf41e362dd076a9654d66e8d) (br 155 (k 6 15 0x4cd5d89972ac99a6bb1d1b2ec4fe26b9a66af2cca3236acafab8a829a9aaae95a6697a1515e8d834902d52651127f352b69fa0f41a296f46d334feb25cd834fd3354cc3a793f4ce268d) (k 5 8 0x6b8d740d8440d155315a6bb54619af1b11e519aa6f8d523d5e514cd35d8ea1))))))))))))))))
(br 145
(br 65
(br 107 (k 7 13 0x4dd09484618bb41d255067241e5a84d5c9b08fab92155e5e354bb2929ec869f632424bd074b88f33c9f30cb621b2f47cce53d1f39d2c9b8b4971616af41484a0abb2952c52e834931a90ad33d122abcde9e65d3d2929ea234f14f566af41292a5a829cc265f1b) (k 6 14 0x66a1259c6cbb4fc30ca5336365d8cd9fcdc146b71cd6f84916a597661828d6e4391e2d8e65dcfd4ba7c7d1329e92a1a9b939494cb4be1289b3c1214f5731ba7a2707))
(br 70
(k 7 13 0x2668d966c3334659668494a668495aacb2cc59a750d4dd5f2f030e72af4fe26a78d5848629666ac254f5bc7c46d9a46e1289b3c3b912b195e4d89ca22d529f533265dc34bbcde66a585796e5db558b2675384a5a5cc89296b1cbd7759cc2d1d3714955622848973354ba098163e4b4f8db5ca78bf93ea7c6c505398da6b53355ae4b62707)
(br 60
(br 80 (k 6 15 0x31d0747c484fa2647d3693a294b996b5c18e4f99e54ab5025894a41daacd15d11f4bd8e5d902a9a1b2d4c95d45856a667e90a9f130da668b72c469a0a6a5293309) (k 4 8 0x31d3733d0706923711215625291b59952d7))
(br 55 (k 7 15 0x15f2f19acf31c186b127cb3274c53b9092655d44a7a4d91b2ed512bd4b4869e46e6ed716666a27070b727c8f4dcc741d1f5c9255055d2427d1aa9d31e6d107889632d6b9111a48388a67ac463b559a5741f6bb3f4854f8986799a36d3418f4d33d6234d04978d3350faaea6612a1) (br 50 (k 7 13 0x19709334c32dcaf41c9b2545493e57b462bd2152e9e2bce62bd768985495f093185893b2f1fc8f53c9f61b5c89ab45ba0e27e4bccb99abe9e25a5e8da99244319767d0a947976610b12e58e536b892a72bd0c34d5649fc44d52c59a574c3a1b5714c5e9955b559ae9b33948447eba90a2d4f898b126435e5e9284ca4ac78f92567af612a1) (br 45 (k 7 15 0x30d625293a489dca7a5617a0e41cd63b94661b2c30d4f425ae8915e15309184636ba3c9522695a0e3b986c52b44dc9f41cc747d7232d1f4cd9a4954f225332667d236a598e536b83ea7f5d09f4c94caea428b53e2623f7d33c448ee47d3f95b1c4ad8f8b54c2c4bd6bc6e12a1) (br 40 (k 7 13 0xcf28cc741c58a4a1dd8646d5152e9e1de122c49f2bd12d7212950ee83b144e9ae9ba7e5ba0eb322cad19e53d7247c65b1d076693353cc2a0ea7c946394dae15e8f99f391f456a569ecfd4f8986b8a60ed3c2766a8929a535254d57a3e9dc19f2f9acae12a1) (br 35 (k 7 13 0x30c8b4954f1130948435cb731d863e844cbd2b51d2984917694fc46d096b909599094fd97551ae5998a6695a589b3411af2d23e5054f47d724cc9eaba54d1b968bb5ea64398c67d14dae0c3251aa7d22d336693f534c5cb496a7f5d14caea428b53e260cb979ae9fb1c3ba9e4dae4a7c6e12a1) (br 30 (k 7 14 0x10930cb7196af2cc1dc89abaf61375753cfe4bccf53e4226d8ed729e8999b0727e20e8fd3d721ab33494999729ea4253cda4f55326e5a9923696a427d08f26d8e536b88b1f488c95336686392e6cce44f47d6399e29cfc4e58e8b53e261356392ebd17a4e8fab70e23d90a29a40af4b91f5332f12f6395e99b2c9ac949796e63c6e12a1) (br 80 (k 7 14 0x266c724ab741c4860e8f93357d3c58d1656563a0a9e99b344b6661026ab0a9ece52d4ce4a44452a8288c6c88cb5213e94f6353d1764baf4909f44dcb5321fc4ca4aa0a66c729b5c0b983a3f2d2daaca5b5d4c83ed767e31c732996d9088fd752145a9f1323644c89a573f22665cbd8e1dc29d3c4ca249b6b89fc6cc76784cd045185caa7654caf43b98552d3f9cd35494963f09) (k 6 12 0x1214944a5ae5998b091296ba6e6395ec322c6b99a4948b9c853dae5b98ec322e429f9474fe135514f6b99a5b67251c59a572f8494f9fd049495d495416b92f61a272d)))))))))))
(br 150
(br 80
(br 137 (br 153 (k 3 5 0xdf4fc9f8dec74dcd7) (k 7 15 0x10732c31c53cfe0e3b8cf959a34d873095cdd734cb1ca6514c2444de4d5113e93747d17792aea6a2231d3783d7467ac661c3e94f3719e6f107458e77363dac242b95153231ccf334bb2bcad2dea9a8a56d34254ada6df54a334b914a6695f5ca8b4d5895b47d3f4be6a54d3f4be22df)) (br 107 (k 7 14 0x52aba994953329c92a22b792f8daa76325e9ba2290a3fa911f4d897838a79f1474cd8e5caa68fa6f9527a839362370726ec78b12f8da3e5364b8126646ee624ab931cee595419e9376d0b1304a57253d4cb52b48b1295721828d54a9345) (br 177 (k 5 10 0x283795a549092b1d0d54e72295a95e4f254b34b9a863b91e5cd4e95abc52ae2a09629a99ab9) (br 162 (br 136 (k 3 5 0xaf725991e499) (k 7 15 0x6da6ae4ad0d9a6a6445282511a47523456a425344d5ccd44c9255ca924d95ab12446656b364b6de48fa3695d05354cb3a05a4aa64b911f4ae8299a42d95a69a195bc9b2a4a65331334d60a94468a2349725894acd)) (k 3 4 0x8dce4889e4b9)))))
(br 92
(k 0 0 0x0)
(br 65
(k 6 11 0x196539662a4794a59a489374520e335be4dd8c515be4bca7b1b0c29e7e2b4a76fc4c574c35d8531947741e3650d4b4dd1b41c529524bf2e9ea0e8f1cd2ed7)
(br 60
(k 7 10 0x2448d5a458a22949414cca725d4b4514e1229766d8c4be8a5392e639be31ec6c31764588f1cd0d6fa6618e67a9c8b19f5d14e54b7cc34bc4c4454d44c88906c23ba0e4d861936b129c9f2cca52a52ed7)
(br 55 (k 6 10 0x972cca72c46797631caf33c5895edf4bc4c23552588a9a08d294b3437cc74bb0c6299a2cd528391332d6350d4b46ca0a4b2f41d2ed7) (br 50 (k 7 11 0x2b4a925ca72c445a662a5be5748b19ea70991a55a1fd5258b7d2f13162249822c4bd0fa4aa35523486f99f134de52cd062b7caf29d3731d2e2b49560b0c2c4bd665a94ca7244c4792ac119e5f41d524a458a6457a4423d132d87d04e8a30d223faa52ed7) (br 45 (k 6 13 0x25c9529c6590d53862b7c8b0a54ca1a588ae48a9d2f13089b2d2e25d1eb192a53abc5492a5395a348df4de52cd0264a363a9c953152ec3023c5f2094a4aaa4594e6c2838ee1ccc723c7741d2ed7) (br 40 (k 6 12 0x2526192a2954e628b329d5f4514d4d5734369240a726c867d746598adf30d2f13139b08ee838b1494c14f5074bb5c9c8c120652cd) (br 35 (k 6 13 0x2bca731c6c8b3608a092a9729cb352962364974d8d95252961d14619b25e89f2ed8a2648d254c52c54e59c4c25e3f93ec71cd2e25d62d70813067220652cd) (br 30 (k 6 9 0x8115e6199a6bd7c2a5ae66d2c22d338994a6199a6bcdc5295d18e6098adf898df4dcc7618a91a59a264c12a5ae97) (br 25 (k 7 11 0x19f132bcc3334d717686aa640a37730d7a2a363661a2b903870992a5396b99b4b0a75796e529866696126daf3713253853aa5291a56d6689358d5e37cc76188399e33d8ea722d5d14e4096254b7cc389861aa689a3c3b9370d1cc4d94e97b1dae97) (k 7 14 0xaf30ccd35c37ccf41e8a21a99164692a5396b99b4b06b1dc8f4c94e4a4695b59a37ccf57811f53ab95f958c79fb7c6f94f0727ecf0c56fcbe2614eaf11e4a936df31d8623ca0b2a92cbd732834718a30d627726c8d91f076ba5c4ba7a23446aa4491646926b990d36936549a28619166b94eaf14ebb14ec714f3f4ce2737))))))))))))
(br 80
(br 165
(k 7 14 0x5155d435110cd2bcb99c84cd15ae4e6124369e53e7f1f13f8bcd53d1725159a6b8cd35e37254cc4bd1747d7224a88a6a97856a73431ce2f454fd33579172225ec942c4693564a5ee048bddd3366899a5e8fce5254f5ae5cd834ce9f37)
(br 170
(k 6 14 0x19e4b94ac2a0ea8d3c92a6b5923f3f1078f90797a2e9f8b341e4a88d1453d3f8fa2e9ea6b0927e59ccc8f9536391747ede5152f44eae1ab135154347d119f8cd2e4d753e3646d2553d1399cdd21)
(br 175
(k 6 15 0x14528b6f31c50e8a89d5c6b9458bccd3f0b350d336690d5ca9f1b099aa76d4fd1b6688da7ecdb18ad32cdf0ee83ae4912949fa6d632bd33a28a2c7d336b841d7266c6e9e5bd535153347c99c6e1341)
(br 180
(br 144 (k 0 0 0x0) (k 7 15 0x594d714d95d15114f42c511a2c942a6bb2be8a6ba9f1f575572235128a8ba5f3f27e5b5aeaca8a4894552c6caca8b3314597a7a99a570929ea9a26ae95944c5ed758ea889cc5d4153d5d546de4bd1353eae53cd727a3058f1345e6644ca6b0aa2c451f9f8b953c9eaeea7b5e3737))
(br 185 (k 7 14 0x8ba8eabac6cd53cd705dce63e9a8cf2726ca574d41e5e2e4af92a234510da7a86434b35265e8fa7a92c6c19e59c6d4597a8e9a859ce63e58e57091673312f45ede334d754d132876f28b5d5457b638a1abcd753d13ab8b9334a299ed0b5d7716e6b99f4f8d9135dd4f99cdd21) (br 190 (k 6 11 0x5368b2b0a3ce511a2c7d2513d6b99b1b14f9ca9b094cc2a31328d536392f1394d626c1c5ede50d5344eae14d5dd8f1345e66266cd2674f29ed78dcdd21) (br 195 (k 7 15 0x5190659b06a9d144ad2f51e8b6323e95d3d5935c8fa7a97c6c60e8aaca9ea9cfc8d89b8fa57091669fccca18e659a664fd2f27d1f5c851e8ca2a7f434cd5e2ef8309bc194c730cfa2acc4daef4354d336688926d3d6b93354e9e20f45342af55d3f4ce2737) (br 155 (br 141 (k 5 9 0x133106a196639a66cd0be39907bbae49eb5c35e674f) (br 153 (k 4 6 0x53d1122688a4ac735ca697b17) (k 6 15 0x18354c2d688a5e83d162659a876f0b350e8a66a9e5da8c28ea4a1abca8b6f11f9cd75518991fc1a86a9b1c23e9ad1706a1aa6a791f4ad0789d5ca2a6a59a86a985ecd99ca871789a2244e3f3f))) (k 6 12 0xa7a568f9af4d2368fcfc6bc1c8399651b3c2be9e8492b9f9ae3d99e35d664f4d7839bca794f9f87d2748da968a4bd3d27f2b46e1233d9a6ba0c50d079594597a1a6ba2229f2f8d94546e4a97)))))))))
(k 6 12 0xc3314d72cc45e8b6f28c619aea2aa235ef6c719a619ae4bd4f41e262e7256cd4344d3520e67cae8b5706bd164a9aa2e94d2c45e2688aa694cfc223596b911a2827c736b99b7330e9f1b))))))))
  · exact (br 106
(br 135
(br 89 (k 7 14 0x214cb4445a93260942306c24d44cd551f5872ec294c5548d1e45ead5974c942265627723e534bd94aa22c66a2f622890a14e99a5eafa52d1f50d214bd37baada4dd439296db28a5dde6b19121529325894e4e89922d5ed123694b26938792ada25a8736192ea58a132c94a4ebd2bcd1928495435924b694a6ba26a91a4ea12bacb12aaf296aea4f3b2f6673d) (br 101 (k 6 14 0x8956569124692051912eb9264a12f6574979eaea4f5434cece7914a2dcc7b792530d2e93a472f13d53eb6c293d5284ca14411e4a1a698553d3d91c845292e53942284f2408975c912cd) (br 97 (k 5 11 0x27abbb26a55a4c1534539165293a5ba4c31f774b921a6a4629d82bd16a52adaae97b110c71f) (br 85 (br 91 (k 4 6 0x56c2e4d1a98ef2313aa5) (k 7 15 0x48ca50a6224a749a5c9da225ec6c2d4bd9192e44a9b5d0af4458e9d9626884bcecaf5c96a244a12257a39087337124ecbd4463617c89ae92325e934b8046690e4ecbd44488c8e3648cb5226ba358934b83c589726896a2be57a5d7a2c49d96a8897b1b0fc44a5c66d74561d18e4a962688af4456a25e892857a6317a8d)) (k 7 14 0x5a95e63182add0c57ccc50916468a7294a1ae492b04991b52e122b12949d29cbd63919116972355e5ba4c5784897ab1274b912ea72bd265b9cc578a63995ba192750d350af92cf53b499ec5c89092d7a2b8de5796e14e528270fe3b1dd7260a5cb72bd2683)))))
(br 140
(br 102 (k 7 13 0x1563c8f6931091fd0a9712e3aa9c97a469d81fd56665563648d854467224733be892acc7b2949746eda52c52ccd1b9e8b31eca546c97a2a842f4b32e6662858e4ba9653e368491747d4fa2a24a7a6629e4be243ee85594a67a8b89dd65294464ac1) (br 158 (k 7 11 0x28e97d8ca2b1c92ad657a9e61cbec954f90d5d51157a7a2e92a8b4b09b5d8d1639172af4fc496b18ea5c5ecb390e62d4792ad7611757abea7e2571a58c12cd236b673331812474b2ec5d9fd39a78b8a5260d3cde2f9335ad4f25e5f1b) (br 94 (k 6 11 0x11b08fbfadeaf8ab57a3f4b22e9a96d1733599859a936524659cd612247554a6372f17741d232d502389072cd23194b54c8b348d421329a9f5a960c8499aaea5a728494b55d09b6acb13) (br 182 (k 7 13 0x55a2eb8abd3b47c4d52599a96525254d6122d2bab5accae3558dcbcb291b92aa284a6b5912f566369295552e66594b2a222d13445eca889b49d495759ca8a791554d66684a8a615179c975094b4aa284d643a2e4b520cab272a1168a52849a55c49666aba124ba372f14b4b5651a2949741d3a8728e999399aa968485bd8f83cd68b13) (k 7 14 0xf243a6481113a2a36c12845795507424c8d608f27d102688f45d182689b54a4ed1f4cc27abd7209743a262dcf27d50df448eb2566d2566aad0b12949595844854ac0a12acd56fa266acdf6ea2be57d6529a2855e8b0711250acc94c8e6a425452b2a2df4ce927751334273a91cd75a12facb0284d557520f355171a9d)))))
(br 145
(br 153 (k 7 11 0x166a12ac5fc6f5aee665a22abd7c2ac7632cbb2785f23cc62227355d1b126bb59b4608e2b8ce2851b31aacb9947205429323d8f2f20e3453d598839a2b3bd89b24cab63abc5db562ee222ec9552d575cd11196aba3627b391116e93d26a74f) (br 141 (k 6 11 0x22290d0d272fa508c3b496b3d09e93d1d37109484a7c34d1a48a79a2a4c8511aa8a4c254f3450da6909534d19c85ad3d6b9ecbc0ee9b30e9e7f) (br 147 (br 80 (k 4 5 0xaf3ed749aa234f166b5) (br 70 (k 5 8 0x86aab2f41ca4c449799b39272a5ca4265591765e2be2735) (k 7 13 0xc353d2f15e61a5e24521a787b2f47aab1865594442587575566196c4a45b99aabaa9bc61ad6a793914f0f5573557555848a7aacdf7d212618bd98eaf172cb2f5115599461a5ea792f23c90d3d56790bb2ad1e55e9e4f65e4a6ca4f4ab27b5f53d2f6585471ea396e8f1635f2534f2732f5e84f31c318e663a6c27b4663b2c4dacd5e44d47545394be22b5))) (br 132 (k 6 10 0x12f1495465e8fdec978b12d4b3aba5c51cc79672f0bb3bacf4f4bd2c49906137a320c93a59665d8b3346f6af1362c4bb2cd874b8b1cbd56c7) (k 7 11 0x44e6f7b2f72f135a7c858714f97a6aa3a8663ca523e97a5e724d54716a47d2f393fd5c2d44d9a339ab866d3cd12d44bd1f3bce449deec6af15e979254bd1f4dd879c91f23d5f565774deba10d90ad492a86ae484cda8b1cbfabe58e3e978d121b7915f8731eb3d3e434b)))))
(br 155
(br 80 (k 5 9 0x4d9133350c6095f131ec2bd3683112ab0a64bd1f4491f2bd36b3) (br 90 (k 6 12 0x47abea7a5e84af459976329a24dc7c16f3946d254cd5186b3a4e4790f45d1b47dbe97b1125e2ac6589962af) (br 70 (k 4 5 0x8f2bc31aa62228926d6697) (k 7 15 0x11e8911e57a67552cc8d84ab0d5350eaa9725e578af186a9a87554b91c598c350c94da52e3d24aa79862f5112143f13d4f23caf559449791e57817d3d978fe8fb0d2e5b1123d943222c34b99421569a4a22578338a697acd43222c34b9bc50cb33487e8890a4ed11559e48da8a998bd23d765794542497a7aa7c6d2e83))))
(br 90
(br 175
(k 6 10 0x2348f95e4870a47d134bf5e4f5214e457ccf42b314a88ab24bd5345d8e57ddc2c51393ade8fa5e57d6d0725e49d2fab87d4bd425ea760fc6f8f9132c55f4b)
(br 180 (k 6 12 0x41c83a8f6f12e8f63c41e3699d3c236c75dcb144ab659a0e2e5254bcbc2497284abc50a9251d2f5e94f51e7621a5e93b21253132c55f4b) (br 185 (k 7 14 0x13d2744ce1a9eca4a70f28d088b1d8d1bd35978fe57a3eb3236ab88fc6d67771138fb1eb784b8bc3f9792f2c51357d6d0720e22e99cecbd2865eb7848aaf2f2845e2cd07284de2ac9b25e94acd5e2fb394a63f4b) (br 190 (k 6 13 0x224b94249da3e6594257a942b284a24b9c29369e9a2c9acc3c97284d6d072e255aca8b9422d884a428f4bd7a4be762ac9b2265eacd5e2e2d0acd5b41e3f4b) (br 195 (k 5 8 0xb35bd8f2bd1f2aebbd3c4f53244b13070bda788344c83a26b357921575295c63f4b) (br 200 (k 6 10 0x16729497a4e4f52e41956b313d4b90655d6cc4c1cae8af53d2fabb024f55db29424d44b174815ea3f4b) (br 205 (k 6 10 0x2344ba3644a1289ddc8faccb7a1293d6cbcb1307182838bd2865e55c84af4a1478a137886c851749d1357a3f4b) (br 210 (k 5 10 0x485332cd5b15eab31aaeaee6f136972ef4f2430731a31b3551c815eadaaea1b4b) (k 7 11 0x2ed3346c3b8b1448874da7a2af77a7a0e970b3ddcb34ba0e6f1112bd4a23eb62660e17b2f59aac97a9e4beca23d2f50860a0e8f26aa38fc94cbd7a4be7621b211666b157132c55e5c5298fd2c9ea524696355d13bb92f49c9ea5cab59b262bc7f47c83ad8bd2354962579838b3284305074787e4a65ebd25f3b346c9a66b196289abc9ca4a94c7e97af)))))))))
(k 6 14 0xd153d2549a76a494225d4d51c8b90a50a953527cbc25c63a2492c1c4ba36b3978fc4994b5f0f2212a7dcd264d96941e922e5426f28e24292d1d273d95951c938394a4babc4b986469368f))))))
(br 97
(br 101
(br 135 (k 7 14 0xdd5956d4954d5742cc8118d1794932528a91ccc79669724a91c9c5ed74ba08f2b87ebb8df6718c93a4aa1a478f1831727cf45152593aba308e645d634a46e9832755d255367a6b0a95393a4f51947853acc89374e649c93218832d84f6ce3b63c2e4f2b32c6b7ae6a193d5cd65b39664f4bcbc2065226c6116d2725d4a535234c8b39664da5c348e24c9726093d7b21) (br 141 (k 7 14 0x6f24e4ba7ca69595049f5ed179e8a6a833dbad3c919ba96d9d6f167a7ade5beae8ba1d1f0a72ac4f5484f9ca4e5148109e5b102911b43b84e1d96648ece330b636904488da7921c3bad52e2ac5990e9739cbc4a5ba2f65a29ec7a5d934e6465663321) (k 7 15 0x91a3c3f27254adea79234b54122690b748d939fc2bf6f978de47a9e11e8fb74ab12597a3f2d5064e1ba60c9ec63f9ccb38763291e9392313e48f1e59d5c91a4fab21827aac3b18b172438ed3eb3b1f572d83ca7c4f13f5763c8f47f2631f9316d27c38e61baaac9d194b5211e513bd82e8f284a42dd2acc98e690cb497d0487b789194f65d1f93e3da35ec97a9e33291cbe4f6721ec697)))
(br 96
(br 135 (k 7 13 0x12f26a5ecf49ed644d92a1345297269172d92f49f6f166374bd2d58e218c726cb6294b52cc9b458bd364a7279352f4c34b1614792f5865217a8b9b8b51bcdd63a465cc9c538af8df430fc227468ca4a9ecbd1b63896a3eb12f4a7328bd294a7478995ca5c96a7a5eac2444bd8d88b99652515292494a1273d4b4bd2b972a9) (br 110 (k 7 12 0x5bd6b97a7ac72ec4bd4f39873b78c25dccc6ca764d50d4a4b196d2c162692f51f94894ac494a775944e224365e252bdb0c9c948bd63a1b211215e8b09232d13b9eaba86df562468b748e5225ab14be231b159588b1948d924d3345) (br 140 (k 6 12 0x13b96a6abea7aa52342db3b2354b5925a235268f89347d4b2907949a64b6913ae894cbd1396c449b88fa5e43a0c652d48d446364cd1b94817d293e922318e6971958ebd) (br 90 (k 7 14 0x14a94c34979b226c52d3d2f2257a8fd2c4a5375ecf42257a6c87d2f6237d24e9991fa5dcc9caa2aba66366976917b5f24a112c74a51b5e90d6ca3f230992c4bd6a4ca264954489a9634b485361367b2d) (br 139 (k 0 0 0x0) (br 145 (k 6 13 0x11e8f8f411e97449369e9a225cb72d0bd9e8c8d9c9fa79a25109e1daf625d3e639945d8754b9bc47a6e5c8b12952e7909f2ce529b892d3cd126e368d) (k 7 15 0x5493e5994b2f14a9517699a36b111f130ca3c91b49d1a172d4a244be6a2f54a49d849b4f65a17b1b5446cc9d4531e20d49585254f65e4dadf2dbe9574a55149c2e6ae33844b1c730d94cb424192a654f65f2db9888a931b545452765f493c5906a4cb6d20b1be89b52b1ea3cb6be971b28f8a92c4a52cc3291e4d89bbcb9a9a91f1bf0e23eba92a5e5b4b)))))))
(br 91
(br 89 (k 6 11 0x9d22cb93c86f398732387328c3c29632830b1274e63f897aa49b2649d2949545a3424d3a26511295b2dd) (k 7 13 0xa7edc6f23d2f47c2ed1e378fe1d4995365f670de3fa1f7b04393aae8d9a69f0b14bd214f49ecdc4ccb56a1dc4f2ce97a35a35ec9f91890aee322224ca9a8b45e1ea50a91cc9d1fe468c97669a2e5f11f4e88faec9d529115a846cee87a3eb534c9d24d321cc1a52a5298f45d36bb1261fd2ad327562564a524e5dcbc52c85b2dd))
(br 76
(br 146
(k 7 13 0x11e27a3ea793ed3222ab43c2eda6878bd5a9562ad4b4e4bb368c71dc3213ed343cb52ac831a8ab234be4cd1b17b4b4e4a32321e8c8d94b511558d95a88b46acc43d2721e5e3c9611dd4324f4f589199085daf4932833b4b67a56d232ec91d352956494cd696166add5c67123aba1e93cbc5dd0c4a57a499356ca7696d2c262f4a7a4c771e496c845e92696cf73297)
(br 136
(k 7 13 0x1b47d434dd2d4245815156a5494e598691f5452952b6716a6e8b5374f222d0f34cd621a6ead4bb29d0f5914f43d2e56d122d4b3a45596e91f43e4643d66b117a4b56d434bd598b519479234448ee8cb62a7a5eee25b1b31d3725b0d9189ba471b2e691c9eb646c4896a8798f2718f6f24e9d8bea8a3687a5dbb2f08f17efe25c8f13c5fb78a922c974f86ea47272ed339792334d275163f13)
(br 141
(br 108 (k 4 7 0x2acb32a49ca94bd0a597d041748da6a1b59) (br 94 (k 6 11 0x16a2ced65d2424b12956d2ea69ba8115d4b490e85954a54db392f4849253e1f2310f978614bdba5a9192d642a5) (br 31 (k 4 6 0x2cc3ba7759152629ba173573ba5b23) (br 143 (k 4 5 0x283470e49092aa51ba81) (k 7 15 0x1d45f59c8b6e4296ae53529297565042c64659d65292954d3b8459772f11d2415d43e7a86d2682ace3ca6919374ef8110d5298a04f17d4a5498a44cbc45acf4f242b38be45d5cef6509e2f8fe4f8878fea551cd33b0d1535655068e1c893d05654a54d9188f5054d1fd0f528a513c5f1fc472d)))))
(br 161 (k 6 11 0x31d332cd5b176a5c8c26f3524d5951e9a296c72ed33bb96f296b7c3cb7ccdba1a34b58eb662cbb4de472f) (br 166 (k 6 13 0xbfc8c47a3e4f91f4ba46d32ac0cad1cb50952d4f5052e4348d4de463652d4ec3f1dd5625d4b1cd336e929515374f4acd861f2f) (br 171 (k 6 9 0x135505592eea3abea523e4facca0b4ea8ab294a6f230b931d6652d332ed0fbb9414deb611e974cc93a96c743dba0ee971ba68a32c74de472f) (br 176 (k 5 12 0x4bd6ca52cc5e89743eee2ad0f52899a9652b64230fcbd43c936e8c737496c9eb72f) (br 181 (k 5 8 0xa88c74353797c8c5aa32878f2a508ccbce68f91663acc33ade93a1edd) (br 186 (k 6 11 0x2465994c672b691a3c86a52375261fb02b2886a5349605653b8dd435b22d53743cdd4a57a2ee3f2f) (br 191 (k 6 10 0x12921a24e5223edf2714a919270f14a5a8ca3c956c716aad8ca3ca3246a1e8b2ec1b2b52ad4a4cc792356617e4739) (k 7 15 0x1134de3f232cc6712dad9262ad4a57d294de468f1374b8f22f51f5a92d558c72ec87adeb1976a7a9697bb8a5266639dc3f4ed1f36494af441a4c31cbd5293bac9278559891484ab2d53343cbb13dcca268fb1c4ba1f8b2b30d4de464252d12996a47271129e8ca688f21632d36556c7ad92d29f4b27b0921a94a8a1187ea892996a765054f6c97b270bd93a96b794b63ccc5e9266cc3dbb2f)))))))))))
(br 141 (br 71 (k 7 15 0x91ac4b927ca5534d312356562a68559a6524a54d52d244097365162949295354b2d05d449ba51c154b8b1162ddc7ad60ee4fa24711254e541c7af663ac4b991813cbb9eaac872c446a6ca7408b9246a69126e85ab12585d2254abd14a449a24a8f231d671ba449245f2f663c3d631109da6845922ab26c9d6e9212554ad9) (k 5 9 0x9f29c4b9ba5a91a951e44ae0cb3b3e47d0fc1ac443d4a53da35dcb34bab66e8872f6472f)) (br 146 (k 6 12 0x9748cb3d3455a2296848972bd24d2d12dae9771191890af4b1162b91e4694b45366aa08f2d94446ca552e8f) (br 136 (br 51 (k 6 9 0x2ccb390f17f06b1252a2a461cc8b2ee6e49c874ce1a63cbc5ad33978be3fc4c2ac9329e5e3c90f1fcbb31c975890e8f) (br 46 (k 5 10 0x1450a6a1a5e589cc5717a5a962c72050d0bb34d56b892da690e224872c57a8f) (br 41 (k 5 9 0x162a69babb34c97cb491c9d0f17669a8a59d5193a1e8f) (k 7 13 0x952c48fc4c58a261588f93e2b63d5c4ce274328a4a537514ca25c91c9e1a2f58f2f0810b4452356a539a225cab534955289122469a5e6b21d7a31cbb12f0f17d628f0c725d271e6ce4dcc7978b529cc5346261cc1ccc61d96737434c758848ad4bd3444b9122fac51e3f12a3c94558a2628ab144c56a18b356d233765e16268c8c58b745e96268a251e49)))) (k 7 15 0xb92ec91ac49f0971d562344c52749f2acbb348691f8b12249b490974e54a6297623495344c52e4bb2ac9f3bd945291a2e4c52ecb1349291f8448cb854653d26cb45592e4e98a48ca51748d448e218aab112a518ea74089d31ca5a729758831a5cab5caf4244b927c9d9aa822ac3148d55a057a49cc729b0f1548d52b644e8dd6397693))))))))
(br 94
(br 137
(br 136 (k 6 10 0x16d4b463dac96e1cb59f48fa5b5d0a5606aaae93741c5aea2becbe5ab52c6a714926f354cb0e5453951d49ae841195075a86553c9c576326eabe50d5196a9a5366f33) (br 131 (k 7 15 0x8ca473952c2bd8eb7956c28c32d0a12367293a5a2e4819aa9a4b6ba49d21ca95f13cafc3a64b798ea985908289366fab52969785ab1ca6ae65b6b14b9c87f51ea6a194b9aa7697c5c2ad1e2acb5578b931cab4f84e972832acb53765f33) (br 96 (k 6 9 0x464bb2ae93d4c8cd845a9ba4f6468cca44b497a5aae93a665dcdc5aa6e8ca4648d1922d42285ba37526c7) (k 7 15 0xd32d48d24648c93ad967650eeb0a33956245ada651e4696d345e63e4788f93a2f3529a6e92e9186ec256b45d334c86ea4cb32ac7e48c9237523298ab25cba4cce255d274b4f62326ec25174cd0b2f212ba8d32ad662ac97529794a494ccc5aa672d485096e8dd57d552672da68aba4e90b0e995acaba8eafa5e8fad497a869ac2646cb))))
(br 102
(br 96
(k 6 10 0x99ca45753d94c6420e32a5c6c46cdc32a6e8dc8c4a4ae32a370f11948d0f8d8a59ba8448e5249636498e697)
(br 91 (k 5 9 0x41ca51564a51a418b2164d2911c45793e538a755ae421a0e5294ea9) (br 131 (k 5 10 0x8ca9696a3630d74918c34f24688a732518e18f2323463c64ab34d964e5194450b3312569a3317) (br 136 (k 4 5 0x4b4b125a58ca4428a538c644b94aa9) (br 101 (br 82 (k 2 3 0xa120c97) (br 145 (k 5 9 0x122409521486f25252a0a6692a9e7d1255c9125054353e52611675b59d6169aaea4b09) (br 64 (k 3 3 0x25d4d29b41) (k 6 15 0x244a91292e4c744909494a74b8da2e4ab5997d5954d23329e2a4c968971b52639069c7d0f4992c968a6a847124487a24a949e8414248a5c892cd278f112ad8da59dac999a6a09175063347)))) (k 6 10 0x45c91ad65294f0f246a38bc3f0969194a9f21246a324e4a3a9a2ac9d91ad6b91c49108b5ca064a85))))))
(br 88
(br 132 (k 6 15 0x5353d4d4498975590a59cbc0bba58e641a5d1e288bea68da11e9b3d9665a48d42c942ec834b97326d2529a97a1f3d3d9414292351d3248d671b) (br 92 (k 5 8 0x125298ab53a2e8513b53d332988b071214b89759a1e1672541d1b6987f1b5429911729d568f) (br 52 (k 5 8 0x23cc12729489712ea134ca7250532448740a8e22c5c2ccbbadb23137472589b2ecba99) (k 7 13 0x16690982991656908d8d91f39126a91662848d4c9371ccc734d6a4a62e29c8798e99222b545c8381272beaba2d09b07b4dc4507304d35aa2e4453330442aa64a34cdd24c46b14831ba9b23d32911223056a41cb5a094e1425a9ba4930491a6b2113a428646393a47a45324443929cb5b4888c1c8dafa88c8cc10d32ce36b09567245d136d))))
(br 144
(br 53
(k 7 13 0x1163f95e3997d4d5074b8b625cc132c64848bca5d664dc8ca5a66318e6276463d8b7419236589d3051b4a566b508fa58b341e3215f33424b5918b541e5aab09f49d2999af25a5794a5193662e8494edd11e2de9e23c99494b757896d54634a63ed3)
(br 46
(k 7 14 0x992fa32c244f5258d94f5e5094952e58555494cb1924a99a472d13d496d2aa8b33063296860a9ca52dcb32884e94a53a5cb629cc12dccb0f04ba4ecb2367b41c8f4488c9f50924502295b225cd9102855caac43d565d96e2e49124a4d2053a599271353ed318240922228c24a5554b4fa4b6f21b2ab2dc9f1b2a58b852a24815386c9234d2de12dd071275354a4654c8a72749924502495b226582b5)
(br 39
(br 145 (k 6 12 0x195139638e6c3d957d4a49ca5a9aae2bea53791658da9a94d3cab2362aa9ece575bea9a94ccc9a88532cb72669b09) (br 91 (k 5 8 0x10f0a16e98273156374c18794c142dd55cccb320e6e966d3) (br 82 (k 6 12 0x29659a6a2e4a7c6d062d933bec650f14e9708f44a521c9b231c9d4a53223cc760ad4a6a6a0d652dd07b8d996ab) (k 7 12 0x83d352549d3b595292325ace4ad9664c90f4659629ebbc64d34b60e197195e529365076e8a5a5a8f584c74a583352729eada839074beca928cb1a696c1cdd252c19ae3c60a0e29acb16a5cc1d021564fb2c713047232c40b0293c1d1b304977d05b5cc7b3189711c7ba1a663996646d2541da624a8524a97a3d5747))))
(br 25
(k 7 12 0x264c10994b8e69397681156391824092c5aa1e2d89b32d2e6e8f655a94979823dc8c8c9562eda66eadc6390730461a5ade1fd2329ed39c8b73052339889124611a471364993057623683a647b29ecb3052e87)
(br 18
(k 6 10 0x5844926abaa529913255ac3654b452902489324bd345ba6aa6c94194c74b87a93976c112530461a58b76054b494e62ac8334c4fa5f239c8d9264c15d9791834f4952e87)
(br 11
(br 32 (k 6 11 0xb916a8ba9492ea44a4fa5c94b9f15669a765de5434eee5de2c8baf25aa4b8116a5954d4a48a5352997929a4d3c214cb2dc99a69472d529b28b79a9691a74d92c24b0aca5baaa5865e83a4b27) (br 132 (k 3 4 0x4f491c6cb717725) (br 157 (k 3 4 0x9f1fcd316e979a70f) (br 167 (k 4 7 0x4cd392669ca524524d492672f) (br 192 (k 2 2 0x5e525) (k 6 15 0x2249b41eaa4cd3dd689a4791f5ddb4a525e4793e8fa1fbd2f21a64ba911e47ca55da539f16daa89ad694a47977952ae27da687ade4292e295778b))))))
(br 4 (br 67 (br 148 (k 4 7 0x23ecb23d394bc48adcc1) (k 7 15 0x6596e478e292a04c12462ed6e6914a5d91e9912540eb49c860aec733029dce497bee841c491d084eadd23349339527a9290756e6b8911b5852f11f074caea20cd3284e29c8bb60d9452da691a1e41ade6e9769c92f4d)) (k 6 13 0x1c4c14b5251074cac238a4a60cd440eb492a5abc925aaad2a4e84374c19aa5a92e5491a1e9689f5a9576525ab7a1e4b9bb4d19647a5e5b98329)) (br 67 (br 148 (k 4 8 0x9952a471b2de5dadc91ce496cbc52922c1) (br 178 (k 5 8 0x9743c42a9a9caac9cb4c8b94e84a844e6364091e4bd8e55ad45aaf32d) (br 184 (k 5 9 0x6a4b0aaa92e545088f5e5326c9136d135a796a92e04b7a9632c4d4b90ab90dda6a6b09) (k 7 13 0x125173072c2bc8bb47a646ea77d112d4cd349a902918bb46d6e691251bb09a6aefb9109495024ceb483a72645693752da6e8409ab9d088f1434d4c813cd5231768dadcd39512da396e5289d2b66eb1cab5866b891824897284883a24c12e491d08a5087122325ca129db2c1faef0723d021032522c479773316e92c24d37d)))) (k 6 14 0x12f4f52db2ae29a969304cb192660cb4d84c8c25d36295352dd165e5670f2c22dccba6883d546527b194b50a25d0792aac49e0e4ed338da5a2de4ad322e9994e84b74364e227b654d53260a4ab5)))))))))
(br 151
(br 46
(k 7 15 0x4ca969ca1292a6e23cb1a774196a5c2cd074591b32cb34bc641724193a934b9670f0e6a1a669189722d0614a992a4815d8734dc9d59ad45393e5492e224972957612e60ca4c7499274a566dd165445418c89234a524783aad50f14b332455211e69166a5245b24cd1744887a66e89f4914090f1527324a975c891c6d3530294b2c4b8935498a8f1ba45ade12ab)
(br 53
(k 7 15 0x25d23234dd11718e8b94f5518c53a950a2128b96aaf3148d46c974792320cf62bd1b1cd6eab156135554a58152ce62ac559ce4e46d1141cc14b9292e49757acc4e6662cd27399232cc7346d2e24d3363b2c60a0e3048941d6a20e6e599264686398c9f24d2e8b)
(br 32
(k 7 13 0x9731c918ee3198e8baec6392ecb22c5d92e538b72ee129dacc8796a20d2e26641a468f24725444889ec91add561021fae70f08124556c7246a6a5b1b106a1a5d9648d2d0ab52ccc91c25762525cccc5ca534116b6b6049a96f092225bced664f)
(br 25
(k 7 11 0x7314d434cd231762b8f6831764194e4bb2c3d9722b96eb304bb2d4a928ce4cc53a951e2b68f9a8a5246221ec73374b35baac156c725d265bc7325d962473346d0945c6316a4b956c75d87324c60ccd163053922c972ed6687)
(br 18
(k 6 11 0x8f0e64bb2c3ba2e3198ebb0e68b182459764bacc58cdd318e6999439187b0fc5718c4c93e8b4188348d0f286976584089f918632a54a8f24b1121e1dd8e3992ecb2dd564d51132cc11bab741d664f)
(br 11
(k 6 14 0x8b27c8491720f4152ad655d0f9a89f88a0da364c4ee1f431ba83ccc18f091a4a555c8c5ca76445a944ac24445b98391213ad8c8992dcc19ea0eb30ce4b976b788bab8bb22e6622e1e48c934cd8e87)
(br 4
(k 7 12 0x8332cb31766392e57916295667b1663f1969f0e64f91659adc1cd9692a22338c52351e2cd6eab0a5424b95988b4f884a9b1b27a44c3c5dadf33b3883d352d594a0a9e84a7683cf69243c55b1da322cb39a85da1e831cc87a4e2e87)
(br 39
(br 214 (k 7 14 0x132b194d4466691966a5604b59322cd6f092e4599b29196b48e1e639768d9114a6676711152925deb524972ac0ada5ca139918e5da362c691966a5604b94270b8f0d9d491936489b68a0a4a7dca94bc0a125cdc49994b17) (br 186 (k 6 10 0x59c8d0f12e4dd164257659ad448e3620d232a4c547854c8d9648cb35ba22ab23693a1e4cd0f9ea222ee12dd) (br 158 (k 5 11 0x99a865310c6598c732867b19683106a1a668b10999aaebb12ec99bab3) (br 132 (k 1 1 0x135) (br 167 (k 2 3 0x1234cd39) (br 187 (k 4 7 0x2cf6b494a69575466ac2acf3314b17) (br 192 (k 1 1 0x117) (k 6 15 0x27259e665396a3664ab5a2f6d18d9aa2ea526ab5a2eb92ce8b9619aa9a92ef48ba6ab5a4ba92d68b90f9ae7cb4892e157145ec795232b0a0f8b))))))))
(br 214 (k 6 11 0x18e8792ea56044fc2463ae45ad4f8d94d87a676725a4a6365ce1f99276a7adac097284dc4b594b17) (br 186 (k 5 8 0x14b5053748c8308b8da5c2167b0f1554f5118da1edd) (br 158 (k 4 8 0x272b192f1b31c9ad5c33aae63ccc4292f0f) (br 132 (k 1 1 0x165) (k 6 15 0xaacccb529cb3d052526687a3717266b3a2fb322e92ea44f98e8be7c99a3687e54b9ae28ba0f8b24a8be044598e536ce5ae2f632674f)))))))))))))
(br 67
(br 165 (k 6 11 0x2931f53c918be126995985da64674b89aa64f7250a7c8e4a8f13b4fa6e8b8a394a8fb7923a79231cc8b2ce1e54cbb20cb38fc6c91a663990649966234975db042ed1ebfabe2fa3e22d3f07) (br 186 (k 5 8 0x4949aa8294a2f3343d1b2469485aa834f1a77f8d85ac6d57494c187923545bb3d) (br 193 (k 5 10 0x1a76722e9e4fccca7a725bc249ec6c999828d95712e59c94c19ec3d1f) (br 200 (k 6 9 0x29ebbccc55ede9b93f2d1830f1968dc2499aae84ac622f6d4f9635453955d33a7909af91b535253061f3d) (br 207 (k 6 11 0x1372ded6abebbac6a7ccc53e4a65c2494a4aa693ea7c6c4de228da4b0f18e5d9096e9a630507af957545334e499a2d17a78bb34cc7478d34cc99c253e10b1b30496c961f3d) (br 214 (k 6 11 0xb6ccd514249da9b1b27c5a5339da834f57ca6a3660c3c84a66b1a9e34c4888b3fa674f23c9f8d852afa91c6c42b052587cf51f) (k 7 14 0x26e69ccc5d1174dedeab98e8f42491937b78ba4dd1f1b27684a7c8d955186674f12599d7ca7a36b5aaea694f929830f08e9ba462cc7569963545096e8b4c6c8d9a76355d514e49187f33a78be19d5731d1e4cd5725ca394a53e471b31d3e55d4d2672530507af8b314a67646bec6c4292f4d12eabb046270247c961f3d)))))))
(br 53
(br 179 (k 5 10 0x91a368ba1234cabbfa3c5592e31f1e9f236abaa299a134f08da4b274253b4f91bc7ade34e9f4b) (br 186 (k 6 12 0x4dd412528da5c2d31ba7ac6a8a7257a6723091acb4f5fd1e2f8fe41d5ed317f8da4648d3edd22e48cb32164aa688b9174f47c9f8d94f5bd1f83923375834b) (br 193 (k 6 9 0x13745c63a66d7a7cb9a46559a77f24e91a2eaf14193a474f091a667225e0e22d8241d25938998496f47e374b) (br 200 (k 6 9 0x4dd1748c84ac77f22e99a12af0dd84a7c8d95eabaa29aa1299d3c535323d88f53d1f266362df6d6057753e0e23d81295834b) (br 207 (k 6 10 0x2bcb0a32a7c943d90649966c118f0707322cc74fa9e31e3f1b1234cd274dd074788b45c6992e7fa78b5464c718e39b7483a5cab4f9234dd4f45d334255f3d) (k 7 13 0x91a4aa6a6448e4aa6a3c27d8ea991e58ede8fa9f070ba52896918f6418c749966c122e83a9eb796634e3e22cc74fc6ca3a9691a4e48cb5c9e0e9ba2e204a916a992dc63c1cc15793749d171a6af3f848e4e84e3d3e20e1ecb35aa7c5f2c6919268f20e59abc2dd5e47aac9296e4dd274789e2fa2e274fed3bf93354ccb24d2308b3193e49a5c8dac69395e99aac4b916259261f8fe57a2e5bb4e9f3d))))))
(br 135 (k 6 10 0x14f1ba52966b724743252a5a8699a474d2325494b2a49752869aa54b1eefa5de4613248e055d2a56f1b232848d216f2923d7255d0254c943298e5a92ec1) (br 167 (k 6 13 0x41d251125c91ba4dd493dec4964e5d9a763177692375d2c6a1aba3749334e4f5717358e36a1a4a60d2c34d6354e36a6a865b8a6a5e4b094cc2af072dcc1bea9b39) (k 7 14 0x16c474dd234644e966d3272a5a8e9ba2e24d23938d354c9350e1234cab2472758efe34d574cd63df9074956b45d090ab34e36a696e92dff5e34cab2729ba1224e4f8fcfa3c5ad573052593a96294c1998a52e672496125dd091f865a0e92c9c4964e8be2d774251f5f1a699844a445a9f4a52e64e16aaea4a8b8ddbfc9f0225d4d376129f))))))))))
(br 88
(br 85
(br 71 (k 5 9 0x972bc4a8874681e54aec9695eb51764355ed1244c08ea628bab9) (br 76 (br 110 (k 2 2 0x25cd3) (br 131 (k 5 10 0x5f27c4bcaf9696a3d1554f66aaca221723da69b41726f4bc9f96a7a5d2343b9069d) (br 89 (k 5 12 0x1e68284a4b2f0df5f17c44c3c1749d4f92587b4c9b276968d249b444b922b9) (k 6 15 0x46c25b2f43d1b15ea7a1f111e911ba93352e1aa0d3449a22314c72e52e4bd4346d11449113dd6c26684b1cb5314bb29ab94353797a864b64a25e87cb4852863621b594b446e056d2462323)))) (br 131 (k 7 13 0xd35051734448ad444493284de31d4f1a25acbc7e1bca5a8317344b5579414cc68cbd172f99c25c50926673783e1787e2d5174ce5ea793e530a39bc1f0bebe1f9412442f9ee5e1be9e4f9745566669a5a1226f236822766f2bc9f929332ed1b34e2e85) (br 136 (k 5 10 0x368d344967331664bd0525112a71232ccdd574de448915a91b43d4e46c66c3da27b) (k 6 15 0x12eceabc59cec91a9b2d02723d4369b3b526b24b4a1be99753c979ee8e21559138854b6461bb3b27685408879dc206768510642cb4ba1422052342cbc5f2770f53ccf1b)))))
(br 105
(br 131
(k 7 14 0x45caba93214b51b16e8898e5d9254b92d5251127dbc3fa2e5f16663a2f9f25a89a368be3ca9a2e24cc720492a829737925505172fd7c44532494832ecb7298933792549d35c392d67d8352cab98f27a096349da2505358b88badcc75ac7c3f893c7ca2d256e52557438b71fc6f4992f4f051264ee1389e2e4731a281318b95bf6e132b92049dc79252d44ea658e52d214ce2eaf)
(br 91 (br 110 (br 136 (k 2 2 0x19561) (br 141 (k 3 4 0x9dc3c50d3d1f) (k 5 15 0x22e91a3ea2a4296d359313a39a659d133892924cdfc49dd493a5b6b04c9dd21aba929692761))) (k 6 10 0x1bc5d2514c3bc24d10ee68d6c3b8a647d0f6890f9e88dad749494af13f5747e9f2323e8891f584a613e991bd093b842a7c996883b9430f25a50a7e7ab3)) (br 136 (k 7 12 0x12751c44832a14562ccdd24d5c5992e6e8fc27da25ac6c2a49127d6627e466e92e5311a5d92e49854922b324c6d25c89429746e9422250a4b99c929122bc892448d5a91b2350f689ec4496a2ccaf194972251a244a2db4da25cb348c894e65a2d5ba99) (br 141 (br 76 (k 5 11 0x53d0f282852937308c3f4ec87cb4969ba6913ea128f1f) (k 7 15 0x2d6a3d345dd4d37acd5b14e9720468c8c47e9a5aab6918d15998e439764b9ec2ecf64b8668e46f5984fdfd4f919ba532b691966639764b9414f53b47d2d42974285666392e5399c4491a4a98e439764b9421bc4b48c815050a71)) (k 6 13 0x13d147a692691b124b682ace4c5ca5b3b26a46a8438a1a0d7571766714e4627634a3e96ad633b4496a76565354b56b42d849da5b3d5984cd5c712bc9519d2e4e50f49d0913a4e65a46a64f725)))))
(br 93
(br 110 (k 6 12 0x23d116cc47037a6c93255824bd6e8391f3311e88a0f411895d56e8da0e6055988ad441d4f9da3f17) (k 7 13 0x12553c57a650911e889325b8a52cd07266822648393341a5a84446664e64a2cc894c85995441604a0a4b45334a546888819a0a655d223254bcb4968af13c8f11e8f9528d6891b8489d2353224c9d23c8693a9910e319328d378478be8fb45090a46f264f24948fa224995e994252e4244dd594251a9950c8c8891e4c96e2851f4449991850add115292d4ec43c7c4e94aa14460eb5))
(br 89 (br 110 (k 4 6 0xb71eca713a99069444934c94ec1) (br 75 (k 5 8 0x24a8490d1b49d4ca0ec724a53a1ec124a256362824ea660eb9) (k 7 15 0x2651113a5c98e39d048d98e5c8e72d22229cd15b9824c9e424c9b2e89a528c16689b4e8a4344bad383691912331235f5598da22608f41cd6e4b64a336226091c1dc413456e4c982510889ce5ec7abe3fa3e264b917239adcc187a0c46d094950a4e8f631c9d5060e0ef1b41d7207a4a89336b1d3241c7712587a756ea12969994226c8913ad13061e1dd07224d1304fe8d))) (br 65 (k 6 13 0xb727c6ea1e7f17266982970634a646af20e236dd4dc37a4a4cc8c1fa6e16d1710c7f8dc3c97608654351b25c735a86261e8d92e39b0499628996889f2bd6e9b) (br 61 (k 6 12 0x990475368c7727c27c7f43d6a4c9a28b90c5792e630cd18d2e532362de4e878379432748d4b4f95e8b9cc1dd5d264a74252e2648f4448d334c12de1e509ba93) (br 57 (k 6 11 0x4c92d47d82669a353123218b5335ba60adc22257b046d41d6a285115bd4b6ea7d17107304674b8268dac72e49d334b750862a648523cb78793343dba93) (br 53 (k 5 8 0x43c8d069a993e8b94c278ee4fc8c47a3e3495e4b98c264c141d2e469ba93) (k 7 15 0x83a2f3327c998cf5325c5b8670dc13e1e4325c669fea61dc4c93f1e4fc8c54d17338b5284fe0de1d90ec123d2e5315e17263a6496c45073052e06f1fd3247a82c7274b9334b75088f11262a6425d8e66c44c12de1e3354b25dba93033a6507304af4b89923cb93354228a1a8d32f879ba23c990ce23d2e57b0409f0f49c6725caf60a0ecd13257b453663)))))))))
(br 82
(br 91
(br 89
(k 7 12 0x3446f0bc5f12320c6f9792393a6e48d37bfccd1f14e68850dbd235fe667f11f8c9ba11999cbd8f5fd2755a2c13d0a5482691c7d458488fa4c9a253c6c6b3646c94e8b558338de218f645cbd3d3352129d3b0f)
(br 145 (k 6 12 0x2430f19caf23629906ab08f8d8ce9b1062d486bb0ab20e369984f20e1e5d8fe8fd4c0eeab1ec8317c8f8d8558f64f17d9f5fd763fd9c1dc3b55dec9f) (br 41 (k 6 12 0x4869e4f91e2d4ab20e5e8b136658cb668c2335530f21e458f64d90f6587f4198283c9c3f9b20a13b94e45ccd3720e5e1bc5f1fe7a07945cab40b75194b4d9908814659abb) (br 65 (br 93 (k 4 7 0xcd0ba4399a6f0ae7f17caf) (br 77 (k 2 2 0x1bc9f) (br 101 (k 2 2 0x10f1b2af) (br 69 (k 6 15 0x43d4108243cb568a323bd5c87a4eab8ee430ba4087c910d63906b2bc7647956489024d09399b3da08724895c93952669fcd910a66b5ea7) (k 1 1 0xaf))))) (k 7 14 0x8b0dd6f19d571fcaf34ac9ade374c266c3c21b4646caf10ee611e57a5f9341c879ba5a9564308f21a0fa3458a6b2683a2e8646c8b93eaf61c3b96f3362f0f6588b2a68b9170f19d3622d7607f27c8f6e8a95a91a87a2ccb2ec4733)))))
(br 71
(k 5 10 0x364af444338978d64f19c5ac861e09e8ba26630ac8d5792ecb04f878c618cd94592e25d52b9)
(br 101
(br 87 (k 5 10 0x13302798e439993345d06919ac21667211275aa668bc4ccd) (br 135 (k 6 15 0x14d11b20453e36c5ac26b428a6ac2a18ba4f0ac372668b96d5293cf413a4f2a527a094e056535529393e6624ebdccca72d89dcce2f2f1272769e5aa2f2122e53b3491877244c729d2697) (k 6 14 0x244a733891a834f2794f41d2e2f84f17d9f25c832ce5f1b08dd04358df3317399ab6a1c5e5e07715ca721c6b99a828bcbc9e2f86f45d074bebec706393c9797a9f27)))
(br 131 (k 6 13 0x10235b1cbb25c19c7b0ad8e669726f2de4b96f46cdf8f18e2d8ce8ddfc3344b902c737d7c37d3c4b99a339769797c6899a4456a4c90aaf) (br 76 (br 92 (k 4 8 0x8b1b4852d4972662f17d0f) (br 104 (k 4 8 0x93a372f24e278bec757d4f43c448fa4aa22af) (br 90 (k 3 5 0x4e9dc8926cbb) (k 6 15 0x1bc6c93c5f03b8ce3193c9104f3b8f23e93d4ad0449a9c499b317978be44499a8688a472faf8954bd1187b1c60c915065e5d8f62568688abc87821491278f24ad04338f649a9e5eb3)))) (k 6 10 0xb3214418de8b94145d0b2f1412ec8d9787c5f1174cd8e6888b25ca95c96b0f1768799b4f12f43d8e57a9e29caf5d85dd042058e3cad457b44f711))))))
(br 79
(br 91
(br 105 (k 5 10 0x11f94c8c94d345a9526c942dd2cc599ba4aa3459879255ba99243351ba2a59b11) (br 87 (k 4 6 0x26f2312a8d18283a464aad4a1) (br 141 (k 5 11 0xe653d4749d5721c8d071ec94a0ea68f68b07f41b2c46942b3) (br 171 (k 5 9 0x4cc88acc7b24e930dd4192619add6156964d4d998f68b) (br 69 (k 4 8 0x96935505116e89eb769b332829696a93c1c7b) (br 183 (k 2 3 0xb33347f) (k 6 15 0xc141c48d4397acea3a6e1bacc830f683a7a908dd234a159c9c93a0e8f967930c193a0e6686b484cd6bd678706e0fa4e9324610c83998f62772759927499fc2847f599977b)))))))
(br 71 (k 4 8 0x94c851362a2cb932c3756ad3) (br 101 (k 7 13 0x48ca3acf4d56d0718d431b2056dd4e83594e42a0511264a16292966b1c10a9aa1327919238da862e51b59a269728649e462532341e6689abcada2699aa644e8eb793d44d2123692c9ece44d21504a0c9ebe0fa2790e97224dda783dd3490b762ed3) (k 7 15 0xa120d291d41164bb14d134c4bacc4dad5b22ccb916a3d92a62b4cee5083eae4b557a645a9224494231ca2922b52bcd12ccd34cc449aa221dca12bd33070956c93a2264aa645544d44eb2b6a048492aa11baa962840952c55788142461464691e4916696685))))
(br 76
(br 91
(br 89 (k 7 14 0x374f2cbd64954849da5a1acee65926508734a4ab1ba6ca74f22e50e5349d908ab2e49b4ac3c5f246364a18daae46e66504d1247332cb935ec43878a94e5816dc54b039f1560fa6f9311999dbc247333cad77b1566e942418d937c9c4ddb254aaac0a530f3986caad374650f45cbc90a5f1f) (br 110 (k 7 11 0x20c9322d7f07f2d68286a2210a50b4cab24ece95182429114ec34c9e39ca5230cb94a8b273c894a470f5150f59157545274cd45a7933bf9234a53524694d361f3d2669185162ebdc3c41c9ce64a413d17aaa5273559272f) (br 96 (k 5 11 0x11b2bc91aec14f23c9e8f9e536731ac1428c8ed175da0c1748d878858ca2c93) (br 47 (k 4 5 0x20cab2ec3baa68f95f23) (k 7 15 0x9e88729346106ab97c6d0d127a789b87a3f5313d1d8ef7b1a634cbb4788324cbb3f8cb24cbb97d9c4853da994f23d2fb395e1a767278ab434af3b8d449539699428ca464b51b24759439594a92d536422e67a2d4579772d1771948e5e13c6f47c699267f29f3323ebb2bc5dcbc1634ca12d497a429ecb42795e5dc8c320ab97a429ecb491a3296a7a5a9746996a55a748707)))))
(br 136
(k 6 9 0xd11947d2d4a112d5b6462d4d1ad835a672d5b60e09eaaa52c76ecbc3458e5d94d434ddaca8a3ea5469a661bd4d56ede278c72d55e4cd1e4ce5f13)
(br 154
(k 7 15 0x32d072b623d379183198aa59cc972aac76e868a747d5345acb53d374ba4b48d1b44bb74b91b2659744a2cd0756cdd198cb2d4af2ccc7344b920cbc4cd0f2bc8795eb52ccb93465e32c658eeb525eb93467a6b0b54e8fa2cd2341d4d1f6da3467a41e5b21050dbe0e6585c8d70750ccb535234dd5e22c972ec84a2f271276ecce5f13)
(br 148
(k 6 11 0xdd1969d8d257d64a6a869d86ed659696974548da448b9599ba9333ab28da3d99d5969a6ea0427a90b2d2d8da4aa1a724e50f93a6f23)
(br 160
(k 7 12 0x344919661bd4f23e0ea69234354dc194dba8a7a1f4bb39e49991ea794d8789e578a92d4b9344d73d11b50d3991a9a2d60e599ba9509741c63b750241cdd4988350c9321ab341c24e4b9cd9663b76b2326adaccdd41e8e314d12ecb6a5a209bac72e50d4de472f)
(br 178 (k 5 10 0x28e87cbd214b487a2696ecc97a4cc5a1a9bc8c48e728ca7ac6aba46a1a4bd4341dbb59) (br 184 (k 6 10 0xb925e92a5ae2a4ca59ba96d1c89ada84973231459792fa692fa190d514a6a1ab92d4d18d8c5166b5344a14ee4a839bb59) (br 196 (k 6 11 0x284dd25a90a264aa4c50aaa6ea5b471132558e5c94f8daa686c8c4847d44edac6919284b59e919ae98b5bd912869a869bb59) (br 202 (k 5 7 0x11324289d1c8690d90ace4aa27232daae8d12345da6937869bb59) (br 208 (k 6 12 0xdd2b64492659a0e436466e9149e8faaea1a6e97436a1a21e9d1b45d3c8a4c850d4f539aa8d9c8942315ba96d3443525466b24e5194b6468d) (br 214 (k 6 10 0x10f2dabca724b5395e57284d1c8baf22d49cb652e56d122728dd2c6ccdd0fa68b5344850bad928493a1e93598d1839bb59) (br 220 (k 6 14 0x10d3749eada46ccb869ba7503c996509726d3144092687a750d376b246c5c98b4b34cdd4b68e2bc84a4b2f21b5f54d0f91d3418a689665a9975963e5e8795e8d) (k 7 15 0x43c9baaa4be966e9214be5a4952dafd1c43d8e5ca6e53e368690fa998b4dd0d46f0653f672327a869ba28a6d2750d374ea1a35532c65314b94f50d1b25c98b9118aa13769a314cb18b5518a5cc644f55d65a766cad483b74ba314af2ecb3344b524a86c8d1b59)))))))))))))
(br 73
(k 7 14 0x2fa9e5791b07063a4f2f17caf83cd4578a942c45290dea784eb1d2725e5e12e198d72f13a50cf44bb352187b2c5b57669a1e5797265a3c68d67918ab599821a6a96e84f6a6b38ee86a5323252dd24f074094d564458ab2557657cbc3d806842a96e96660b351a3043761e8497433059a34baa68dd8b8d23acbc699ba50c842061e69976879a857d6487a9e57b34459672f11669d9e22b7)
(br 70
(br 91 (br 102 (k 6 12 0x425364a956dd17d2341c14d191dc9b5989d1fcf683a4421eab1fd6683b44174494e52512b4d1a24ac4566579118383bd854d6eaa447d0f4d8d257952c1) (k 7 13 0x2faa4a12ac60d3c2ed33b7a3c84dfc284796c9a26296a26d823149d2d4c12e89d29cd657d6460906306b2918a969966951072ace61bc6eaacc1998434eeb3876ab919064cd1b43cbb2bd963047b4581ad525392a4e9828b04943c9154942609cd672f)) (k 7 13 0x9196a59a2292cbc66c3caf0bb25d3349c5f97a9e3355f07152489426689e59a1e57a1410a3c92e84b64a1629521b244aeca96884aa266cb14a9578a0a53394949a937115aa3c44e4e4b91ea7817d1799dbc39c9c979784b96691b344bcbe1e45c54b355ecb))
(br 136 (br 91 (k 7 15 0x5bd4f0873e9ba2d4c5868d759106a197b919662cece950a12ae0e60a46345661667dd68b3ce8b52071a2849a286da48cc12ce1a304b36ecbc15eab22cb34a9072cc454d94e0eaab26ca74898222c9520552cd) (k 7 15 0x21ab52841bc8f43d6a6294254a1c25cd91ba40a25963391e5d98a509072bcb52ccbb548a968cbca0922314a13450f3d854b1454aed1e314a931c912cd0a951523754d2ce66c3af22be57ad4a1ae94e68c4c1063e8c253b2c7b21483acd224a8659a4458fa81509a212e4193650b2d52cd)) (br 148 (br 91 (k 7 14 0x34cb5534a9b4653ecf2317c5494e4d93a4a8912aca72557268acc2d51634b0427b4d1c4c15496add0b33052a2ccc1488c12cd164d8e427495345666e9825114f47e462749b2543caa4d159887255ba609744da9a090ccd962ba768fa74cd0e6c5254b56e8772bd1f165a7d9e4681) (br 71 (k 4 6 0x1a53949462952cb2bc21ab53759681) (k 7 15 0x97a1f3b4b4599ba25c893754d4088937453d3742314ddac90f4e527918a6a430f9a8a9224b916a911c8b5374892e44ba9a919126ea048a19a91274892e4dd0b940b14a22a4b912f5498e6ea244ee1e2a65e812e8a921c8326cc5244b9224d2cb))) (br 64 (br 91 (k 7 12 0xd323e1cd43978d955d3b99b742326cac238a74a9285bb351214bd3d8c8a16e86ed64952da6ecbc99cf6830709b3a967438af365565ed6754eca4d487a1d71acc8c48c99b750f22e5e3759a43d099eace26f2341c54b766b4d) (k 7 13 0x46c92a375b09225ecb2e90a9c91e1b38f92c8c25f5518d962d4a132d1edd27a32cde2f95e47c1c25d1e43d9656d1213365cbd254e64622635aca4790aaf1725ab2ca14ee0e12eb0a86cb0a925d276591e9dc1dbb351378d88323e5e99a0e53cd991a4a32d0723efa084b655baaa26cb0cb57a77070dd65a3e6b4d)) (k 6 10 0x5c96a8f04792e4f9784d18c8f359238990ecb0dea78be1ad5e47c1c99a1243c6722c412be5e2749b358a2a5a9eb4c6ec3d0e1a68f0859734642b7)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, false), (111, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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
    ClosedState 115 238 (0x2400040800000000000000000000000000, 0xafffba000000000000000000000000000) ∧
    ClosedState 115 238 (0x48000000000000000000000000000, 0x26fffb2000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 140
(br 141
(k 7 12 0x55d4726f6f0a14b96625e4660a2a25cb312f23454c1272731f8c1183153028ac8cff4f0aad1d6b174b7598b942481284d191a2a60cbc48d574bd42849a260b3c2934727b6b174b7598d1678b6cf545485831f)
(br 99
(k 5 10 0x16699246a116649b0426d824bd66a7182c345cd11a315090c8d692cd3309)
(br 93 (k 6 11 0x2054514b40646b4a6459ae416ef6b4aae16689132592e68ac1344306f268a2f210cf408c248ccf909a3092120f2ad20485305a315) (br 165 (br 69 (k 6 11 0x2048488330eee9712e7b14f9ca6e9da5297a42c115e97acc4beaeb48da52643151825ac8156542cf) (br 57 (k 4 8 0x2cd5350d6714f51d2f59a2e55926af) (br 51 (k 4 7 0x41accab24c598f65592661a1297) (br 45 (k 2 3 0x17b59d17) (k 6 15 0x469064293ab32ac59a2a9314e6193b4be422cc7b26cab1856a264da9719e20466ae52e372a63b96661a2e43037a5c872dd66298d611f48d4759aae21abd6745cf6898b323d06559864f))))) (br 177 (k 5 7 0x60a4c9b13ac32ac5c923509a260a2aaf22a53c959072f0c149abd2e8b) (k 7 15 0x5a449ab294b0460b3cd1129a29a3511666099f2119f094548a8c34b8cf2428094297159134ac771235a9862d52184a569754c8496a6898793218cb186a7a5ef613655ad56b30c4ad2f09344b633d1518250a428aa12973383b26c771063192661a5cfe4e5211215c91a6094315286cf16b95a6e53d8742547a192654c84d0d0661a5d1757))))))
(br 128
(br 156 (br 167 (k 5 7 0xca5397b1b0cf90a5e94abc90d5c618c367ab727) (br 139 (k 5 8 0x4d96e4193b5d986c10cb379022e9435bb3c9da8b4d) (k 7 15 0xacd5d3713d60b5e166af23f0a2af5d2d4c36789930c26fa95cd59aecf461d564657c5f33eb72728e679232cd5b33e4f132fea59575799ebb957b7893a770d576be2be6f2916a61a4f210a9b3e4ebbade5bd97a3c6c172bd535869e8b9334b0ded0d526d72f))) (br 144 (k 5 8 0x5345eb055b16ea3acca78b35c93253e932f29e2934f97c8c869555d57a66ca49daeaa2a8f27) (br 134 (k 5 9 0x13b48ca4cbcaba7665cf432caf55e7a53d4b97a76a3aa327) (k 7 14 0x48d2f0b79dca54d286aea7629eb926e53e7759277895c45ea76aba5f2914fc592f41da67a53d2f25ea7cf69253e9b1b54416ebd2be6e9d85992356ccfc0dac304cfc0a474f253b145c948f244b22b8aaeb091bacd7455d61aeb0e8be667a2656d566a32713753e368996945d4f2654997859982ada9b3b4be3e16b59982b49bcaba4c59add59948c315f6b252c1161664cd5ca52a8ab35b33e4f45))))
(br 144
(br 134 (k 6 9 0x994a5391395365630cee2d52330d4d568aba5c53a56b33069eb9182918932cc531869e2cd4e5aac449e8e4a65e969515654d56e76d1) (br 161 (k 6 12 0x1494b5554bd2923ea7ac632cb92ac9316cd130c67a2eae58466adf553461e4bd471155c98268d5d772b) (k 7 14 0xf32b182a68abd15934e4beab247a1e3ca524254d5dd8656b925258923455395851f5c942ad212bca52273792ae93a1f4f30c28ea7ab6eb0995d54968a6aab47322a6ac2b7cb4b0cee56d12eead99ea6979968b794825d154e64661d5c96ade8fd8c5352d5c8a6b4532475452d56284aec48d0930eaeb1b1e5749)))
(br 132
(br 149 (k 6 12 0x2b4b92642bc7322cc7a4a2a2e652911125ca2a8ea927123a81149568c72dd2a25c732ccbb49d0f5c8b6d15694551d5745798f49d0ac458d57a49498aa52d1) (k 7 13 0x1370b9534c320cb39bd84a2a3b6d1964de8aa6a72a3d54177232cd5e8fb4453ccf8d8b330e2a16eb320e3e536a62ae5797663c7e5e176604d18dcde4615ab15867349246978bb28b4b55d1b43e6f4312258939aa859d85795c8588e2c0c8e92292abac72f49d594a5a313))
(br 104
(br 164 (br 141 (k 4 8 0xc72d56641a8691cdd69) (br 170 (k 0 0 0x0) (br 165 (k 3 4 0x4dd4f4bd1f) (br 168 (k 1 1 0x11f) (br 99 (k 3 5 0x97a7a94acd15) (br 171 (k 4 15 0xb7a2a57cad5353d474a52f50d3d4dc8b1fd1f) (k 4 8 0x8fa2697dee5abb5a48fa9f63))))))) (k 6 11 0x11d0bca1b2d4f50f4cb131f4dd1522a50e5a50d53aba4656d159d8b5accc32dc9348e3e2475747d2f49c9dc562615793cf496cdd3b5442dd82ada46b4d2e1a2869dc565729))
(br 96 (k 7 13 0x11f4ad1d614aba5663a8a1749596b2d47573390bd4489a3292752d5d5858923bc10ca1d4a8b9284475454a94207573370b55c8b530eb32b9ccf49b95754d3796a7655cb512a5cabc604d25b97266cb4ab98e5acee730d055e3a9699ac0ce61a475599ed456d) (k 7 12 0x8aa84bb2c481053955a54096a5094553d1758cdc16d025096b2b11758c348a887d84af2dcb538a461269717c7b48d154885a52699172a2b02a7c8c56c9b2cd3230dad5d2dc558912bcc74996ea72d56329)))))))
(br 91
(br 135
(br 128 (br 89 (k 6 12 0x94d054d11b27855c6c9d2e50a66ced2748ca0a8a9aa5a93a533715ba09a32f2ba32d655656d429593999b43) (br 145 (k 3 4 0x25b1b4a57b) (k 7 15 0x5344f22c6cad31703b92642a64d94e89924ca75e92a5096266b741268b45e4ec9ade13d4b636479728b24d0a6689ec12dec999a4dc9b2ac8f2e727335060c22da4e8b5ed1761a945592745d3760d060e74962d5951686cf))) (br 143 (k 7 15 0x3650917334d5b60d63aba37291b268982504c352636a1edc276ae9b8b9a2e3665dec46d4345997a32878f0dd48da648d36499dc909a26c8733455d51692848b7d5d61304cd1ce532b16146e124accfc85722948d932a1236dd6c98246d65688a5a771b32e52b3) (br 155 (k 7 14 0x4189959a8430cb3a4aa2ac8b2454c32cdb22cd32d12c4455b22b6a6a2ad9a0ae43455510a66e044da5668b644cb2cbd5992b5454322c50ae2a8accc36e85e996b320d9f0923a9694330e82a8b0441a5622ccb6192f32d6729) (k 7 14 0x425495c551284b13044996650481166a11bad9293211bb75658d9484a2abab1a4294a6a9ec2434d4a30b6f56d666099f419791530460dcc24d1621527b18b9196f6c329ea2c8c3654a2c5216eb4eae1a3493044299a8a94faca4697c845998267d044bd59c98a4d85216ea4709a18b4c85595245c8e26eb669b2b))))
(br 87
(br 145 (k 6 12 0x1434f50d2872f29e86c9d1f1264259669a7c26c83abcdca2a1a9b93c93a6fa35ecb1a862ac9b2ec93ab8a2a1b2f534cb4e5a72b) (br 105 (k 5 7 0x68c353d4052b127689626ca946c9a234632a4a7b15) (br 73 (k 4 8 0x304172b6994ab1ad162ae5715) (br 65 (k 7 14 0x45c27e4e97a528bcdc93c0465c7c608d15292f678cfa591f4ef6e4dd1fbd94b5bf1e18252a2ccb4f94b17284dee2e1168bb04cf93dcc5ca1aa4a028fa33a308ca2ede52e3e22a67a2e6e5d845cdd4fc78ee4562e1828a99e8b05ca2e3280e3c8aa7eaf43067a9a52a2c7745e02305855dca7c563363) (k 7 14 0x80dbd4b4ad6317c4d976c113acf2569ec54a7996455090e78f68c9f32e6e22c774ad5623e8ba5e0fdcc8af0c8ba568fa5e6f23295aaec65bf0e08b2ed8267dcc455164fcdc8caaeae53d170732ac9bc7876d1a2e4fcdd3d47e9619e8b15639e3d1723e9baae9b32c6743)))))
(br 105
(br 128 (k 5 9 0x11f23f5b127a7a3f2314f5bd1f8daa2264bd2c4a2ad68d97ad9938952f642dd13951d3e3fa3eb3) (br 140 (k 6 13 0x5a44590ab911e65a3e42a64910853651f8db44ab9969c8ee4e6568fc8c53e3623f1ba3ad612266c6d6f5754b5446c99a65c865e4be72b32c22ce36a8a4225e99848b9275b2dd12159d2f5c9a315) (k 7 13 0xa0aa3092c44a494b64a2d34a2a4f57065ae4993654a3656739a78295bad924f3955cd1b786e91e91c243389f210d952967390ceb7c565f2b1322cd3d24e8db76524ac49a5a8bc8572172b348c54532dd8487b17240a36a51098da5246d294865eb348da24bcabb0b2946cd10c345d3ab96cc7c4a497996a6ae642484b39c81f69e459868ba748bac4b56c897c845a46d48eaf2d28296ab26cc6da30d)))
(br 141
(br 145
(br 103 (k 3 4 0x26e97acd7b) (br 167 (br 89 (k 4 7 0xcfad6364cf1930aa4cdd0d2cad992a7f) (k 6 15 0xcb3b8e66f23c4d84d9bc7d4240304cb6358e61dd866593c7f07f8ca1a9be8c404e6ab98626d063f9969f)) (k 6 11 0x344b55ad5d425a31877b0ceae9a284a4eb32124dd863d996344b549cc34bce6d7a7c61a125a9fc8f)))
(br 89
(br 63
(br 65 (k 5 8 0x2e7371a35ce6f6f2871f53c6091a4592247d4f650ca95) (k 7 15 0x7d508a19e88d286323295a143991eda337014ad9b7b1ecf9b35969e0ed3e15e8468d93d095d759be1c0ec1224fc248bcc85ab2dbe6e678d9acb378f87c9da86b985ed8d428a12748b295b265cdede1a256cdd014f64e12b376788ca8486b64cba78a4a152726ea7a86b99ce3e6f))
(br 69 (k 6 15 0xd9404ab19d270d951cab8c8559dd4786a0219a4e364919b8472ad4340453db337b793c2ac656c87c2e4ee4293a21b4f6c9bc6c877364de17c7c6c9a2cf) (br 39 (k 7 13 0x3794e4dd3dd99872f0cb37632364915166e86d3ccf04eb666e938489b2a2cdc5ce6e80c9d3e18521db248a8b371396cc34c350e9e4dca78fa4854e5bd27a0aba4f613732321b67b9330e5e1a3374bd9e73) (br 33 (k 5 9 0x6693a30d236f06f50e9eb7acea38dc20cde61b27271373463e9799e274cd3798667) (br 27 (k 5 11 0x2529ca874f03320c6f8f99e6761c1ce3f6f59c8f8adc7d0d404e72723f47) (br 21 (k 5 10 0x20d3f6f33c67e1c1786c9a33752e3ec7adea799e67) (br 15 (k 5 10 0x4dc418664d8a29b3372e6b7d2d4339c7c398ee558ae199060ec2f58cbc364e6cf25e9f) (k 6 15 0x15a4e8ec4c9561289a5691a4e91c57379935cd3e67dbc07b6ca8a6f20c772723e02f6c8da85334de29d6f61cc32f8831bc3663f3717d671f843c650d4052747d9e67))))))))
(br 97
(k 7 14 0x364429396c93a1729f326bb9bc5f2d837a2c8625e5b2788ba0cfe4bcce36576a525e55d2125f19429012e5196c89b9684d9328b09c4dc5b458ee3ec126e26e9eac639e0427d2d5d49e9e1046532c772b6de4dd4b97860a2e3edd04fd24d9197094e66e4dc6ccbe3315)
(br 65
(br 177 (k 5 8 0x25e3069f0127c29e9ea949b4593f1f13e68d6797a3e55d6f1fe9f19) (br 161 (k 5 9 0x9f1828aa034f5bc1fe9eb7b744556f55c7f4f88aa7f1f3705287c7f4587f4fc7d17) (br 209 (k 5 7 0x2e6c7a6c5cede47c6e93a2c4e527455168b9fc4dd27b7a3ebb) (br 225 (k 6 10 0xdd8fa9e478fe8b1177b08b8f87e478febd8ed17182658c167c6d4589ba3e36a2eb629757b48fe3da2a9f) (br 233 (k 5 15 0x55c45af6ada968aacec78e63fa2e93a7cada96caad69da131f0b72f08f8ce27459574f) (k 7 11 0x8b1161da2e8f1fca5aced793726f8f2b79f6bd1665a7c276a4942d19b9378cb176f09e936cbb04a53751665c7c11e3fa9416cfe134de4db048fa9e3f91edd4596b53c3f4bc6f17c7b3b94f0fc8f1fe2e0b6214d92f516c10d9458fea532c5f1ed3f73))))))
(br 177 (k 5 8 0x50d492de1834f33ce7012ae3fadea788aad260d3ce71906f1dc5b39b361ccbba58732ec671f) (br 57 (br 193 (k 5 9 0x9ba7d776dd6719f2745d1f084e3e6e4dd6f4f8eeb3a2f43) (br 201 (k 5 14 0xcf278ce3fa5eb790d93a3f8f5ed6715665c5c4da7cb78fe4f99e8ba3f43) (br 217 (k 5 11 0x13f3745d1f1375bd274bf1e53d2f3baf6242dd33cc18ba3e29c6b26e3da3e9b17d3f73) (br 185 (br 79 (k 3 6 0x11747d36c11ec5f) (k 5 15 0x19a4593c3fa7ade378fe23cbb97b74479765f25e7b1b268a0258b3c33d3629d76c10cf45af71f)) (k 4 9 0x458ef6f1fc9bade9f33d1753d1f))))) (k 6 11 0x278df8f1dd1733c51e3219eab808d99ba2c458f64f93665c7c8f91f0faae3d91f659565b19c1bd162d8f67f)))))))
(br 93
(br 143 (k 6 14 0x10930c930b1d5d274ed2f50d17b768c93a5e3be3c49decb19634de8717050b74a7256e72b2f64a50d4b65723) (br 103 (k 6 14 0x2f48545a973768d2b4bd17086d9c8b93a328ba960af6f0ec8b45e6ed1845d5d2f45e8622f01b1a0c5593a730a15a9a284a6e59e4f23) (k 7 15 0x12b2ae95cdd171bb2726e93c541fd3751eced18771ff1e4def64dc9e8bdfc142d92c5ba2029925420d439ba858222e2fa0cc352dbc5176ecf841986a5186aeaa284b7441b06de4dc2fa0cb995641a4c48656b3c8eae4dd3b1bc6cd5db767c07292848dc4198649dbc4dcbecf86edb8c1b787c919862fbd9495cd4328737a590d1ba91c064f2f)))
(br 63 (k 7 15 0x3646c90ac322c9312b47d6322cde435062e499068d056641b646c933511668fc248b9ba474d21a195af61c5b1deb656a9e918a7c067a4b4d930c8b9b96f53ccf95ce4b99011b242917370834f8ef1f4ad8647d2bb1a463d927571062cc8330e6e4f5372ce46cb) (br 57 (br 147 (br 151 (k 4 6 0x6e98267a47011b24f54f948b532e430d) (br 156 (k 5 12 0x679456657b9ba9f01554b92b53d07b6c99649c352b) (k 6 15 0x915996240536d92f4a124c9ba5649a1a51c24453614cf2834f599864dcdd2b6c8772cd2b8fa5b4d11e0f87e2fa3e6796acb))) (k 5 10 0x9d8c9a26e9395352f86b648c95a9e99e6eaf46e9dc2ccdd25ec10f99e4fc7c93)) (br 147 (k 7 12 0x2029baaccb11fa68cf17e726593d52e5eb325e5363e9319e9bc8c37b0c1de5a27e76106599363e23e37124c31b4b342901424b92cd7a29b1f27cab49a2cc987721986a58b314d16b18cf4de464f11f33d166586ea2a8b61ac649a465b) (br 73 (k 4 6 0x60c354950c6e9831f182305ba9f) (k 7 15 0x2d2bba2a67c654926f3d1178c99ea6b746ec3460ab6a69ba67c7c8f86fa329221467a5ed92f66e4ddba9e9454263e10c264dcdd4f51f1986ca5a9f45d6f53d2f47ca74304e46fa7a5e838c96f07c538fd8c978d1968618f8b9428dd3b8dd464b9435b21b5154eb0c26f3950e9ea392910a6cc35430d95149f379790d53c2f8f99eb3))))))))))
(br 101
(br 97
(br 135 (k 6 11 0x84d85510b92b4cf84d0413a5a9572b5c9ba256b92b533211725692b4f65290b0429495aae9213b2b47d726eb6425d4a2656a275175c84ba94b52e5b2173275bc1daf659a5d8301) (br 141 (k 7 13 0x4e96ad913eb91351bc5f4f90e47d3617d06c117d64c750df3b4face4d46f48d663b9fc295821fd724c93c2ce23ceea54c86523d8284852a469aa749aa248f8be7f5ca5c53eb22b4de4666a730a5809b267) (br 177 (k 6 13 0x4050d47d2b09799ebad9e0286a568f86ca952927cbd224c1194a793b8c93b95a3eb92aeae9715a5592673) (k 7 15 0x2b2ae5bda31123295693a7cb3c9a5c1565c93e3b93b95acf572af9307759d2b64eaf6f4b90c0beb92ac4dd3e67c9d2f7b04e912b9172d93052e5b12325e4e1726cc9cb6247271bc5bcf82bc9c8fd58504bab58969196749c9f260b7276af0e172484cf86a6f27bd8b9304b50adac896b58ad9a8ad49c9ede7f16a405294850916ad9259721b341425214057d2e8b9ad7014dd1f4ae6a47d2673))))
(br 103
(br 108 (k 6 13 0x812825361250e2ebb282a792743e2e94a3647a948b8de8492eab0878d94a5593eb30af1e54a5d9669515e3e94a46d669d0af80a565092a8696d43450b26bdd5cbb46e32b508f27e2e5a91925682c1) (k 7 13 0x29cb545c378bdd5caf46d6a5396f8bc642055e59976103391245d112711e56a2ecaf2ac8f2d5426e83e94a891a47111b9c8e2a15ec0454d630de831cc1ccde40a6a4513e53a0839dbd2746d0f8b8a52851b21c8f5a839a272750d1b43d4ec1121509665393e5584e9560febb40a855a48456b12b0a857a0874ea3647a849ea056b09))
(br 94
(br 96 (k 6 14 0xdd063ce521508b6a7a32d152146cc78c91b4a46906441296026ea644bd576392f23e97d5c8f5d8ad404dd9385b25e3687a9c5095a6ea4243d1b80a33170995a5292260246e32b5) (br 92 (k 7 13 0x202a545490a02202611fd15a08b328501b59f418e819c8e2a4a3243d6b53e0253d0103da5ef232cad199084052e288bf5b294b3a0849a5c7f50a64454a224d1530a4612e44a46992b50248d151849d50941525432cd3548d1990c2452a2b17) (br 128 (br 80 (k 4 6 0xad96691ce48c9c43f97687923294dd63a3699) (k 7 15 0x1714a6ba34e9eb59f4cd29487c5c24882b52465989f29cb33e85aa4287e045d9f48211e9720cdd52a643e99a528b5904893756d295326112743e2e13e5993b2351d352425d29532691a65a89d29532710c713244c9d1b43d4a34919b699a81)) (k 7 11 0x14111750d03451c51b16b24d122332324d35a8935a08dd1ba9e95a8940c2426a9196719292dd84c845296618e8da664631c718a8c743c5da4e87a4d351ba81149375194ca73238489caaaa4d6d433749cc8d1546642a1))))
(br 79
(k 6 13 0x9942441a12083014dc63b7532d9254cd212ad0796395ea11234555e4bae4a08a6418ad4ba4e2b58e578af46cc73e88cabc86b06ba226c716d2746e2e31c89539a6a5)
(br 76
(br 82 (br 140 (k 6 11 0x1695ec5a8da54d1318cab57d5cb496a2af1f2be8abb26e27a3e4795e8b93d275019cb1c9e99a5689da05515068ad315a4be1b210b35d92e6385998f1f4dc9e2fa5ea791f1b) (k 7 14 0x4ac5086110a892750d90ae42ec814b96a21b414853b2913a29c8724c8f11f3d11e499dc9b6394161ca72d4a0cf54f4b841d853d2249b5d848e7aa6a5a869047d2848957c04c286ab6aaa368fa09bb683adaaaa6d21e4b84f25d5e7d508a15552a6eb64434b24a86d3354231c972ed72c1)) (br 87 (k 4 8 0x2828697290a034d2436924250a0323) (br 71 (k 3 3 0x236b517297) (k 7 15 0x46c29add1ed8e25ec727dbc1ba36b1e5f630b52b6c68d8ad46ede27a6e9715d5065e27a37572822e5021f8464b940a6a91cbc9e90a02d3123809a689a1b2709e9195731cdf7f25e5f06f15f3eb1b0e46d63278d3b7aae202d346d2e12e4f93d3c4a5726c9422d60224701a19019ea6f0f))))
(br 73 (k 6 13 0x1126c90280b4d27202c71726c94280a7b0f23c0c2b946501364a109737a1e5313d5c8b949e02509f68210f5c93a9734e9e0de47a3e55b1d0f0de97aec5cb4e2e11ec743c9734d4ea5) (br 70 (k 6 9 0x2057657966a50922ead418ea545e32a122e9785e25444a85194055e5a8a12549d2d556d92822ecd98b96ac1) (br 67 (k 6 11 0xd31cc6731c80a5c465014de36275a74f0b9255a63390a50a3c50427672aead489a37176391f23c8fc6cce2828b96ad92242056a8bae453b057653d2316b1320d2e5052948445cb58cb65a6a5) (br 82 (br 96 (k 5 8 0x286a990741097a090653106a1a27171194792e4dad4a78c6a189723e26a7) (br 92 (k 6 13 0xa112e4e88343cab2cca625d6a454c34123e5995687e1c25cde278972151e8fde44792e59dac4e9a620c532d46f4b9674f06f1dd766391f17) (k 7 12 0x12b14e4851546d764b98f1918e21e57a14835591e2bc611f44b95f4f226a70a19c8e2b5408af2cc9c8e2b50b65a93abb44c04a19a6419662988325c9b23caf3e85791e4b88caada64d9bc7d2ce9e46cd3375190f647b1c41a4e9b98e8daee2e12d9c8bb0128490c656ad9))) (k 6 11 0x12e811e45d5a99b0129e57a1e848b6c04954356ad9282908af48c854551e364b550440c252eb911e1bc5f23cce1b236a149d20469398b94053d173378790f26d8e4548948d5ea1))))))))))
(br 96
(br 97
(br 171
(br 99 (k 6 15 0x5ec9d1b4bd15a0aa227cb548e524f673371a2b0a6e9ec044ca3a46efe52ebe97c6463d7f4fade478a6dcdaf4dd2397c4c466729da5e4e57bb7cac5885ac85b35752b529015452bb59279aa471f) (k 7 14 0x1393648ca726ccdca0a329ce65a728a9ca2a87e2c8c9b37d5bc514d19aafaacd8468a028c92b18c8b27ccb291764ba1e44d19278bb1d8c62ee562d4ad4593e8f0d624d161345d2c29ea3e95cb4b6a331d13e4cb752e27c8fa5e47a2d27a5829a944591ead2657647c94cae1eb915d4b4991a4bd29aa2b66024044ca3b419b9590b94297a6ca0c5e9b38b2663230aaea6a8b5ae3f1b))
(br 141 (k 7 13 0x13b1bad92f6824b4bd36673372ba9c90f27a87a869b9365a50d3b594d25154d564a7c85396c890a73230e2a55ec045065a485396c97d4e5411329ca96770d17a2b2a1d3e76295b22165f19242a094d13f85243b768d0d575b321a5caee97e3cc75298f2ccc7b58a2ca5414666b1f) (br 161 (k 6 12 0x2e48f0395c46d6ca7a2957a4993757d3d96a3e8b296b394b8b91fc3a6eb7aec47d015c9599ba8b0f) (br 156 (k 6 14 0x14b4ac25ec658c45aa29db266f2569748d8e44d01b7919a5cbc5aa8a202d911eb5a3aaccb4bd6388eded455dcdc5e94dbe8bd4590d2d4d9a8a77272774f) (br 151 (k 6 13 0x56d4f2d71f4dd192028ca5c2b52da0a02a8901516968c96f52e428ab1c5c86f23c4f25ec6486de45e96bb13b364b9809214a61a5454d89c9c4a66e9e941516570f) (br 181 (k 6 12 0x26e9ea1b41564a2c04a588f282505b35f2836f33ca0a1456af64e1b24297b27a79455454b53d0187880aa2c70fd2b43e3f61) (br 191 (k 5 12 0x5ee6eb1a3f2d23eafa9f4b28224c8517280ab6a7a2686b654147ec32714d80a3f0f) (br 71 (k 5 7 0x202d959489cb4b292b43d4f498a55ed844990f6c97b75) (k 6 15 0x18ea524d230499fc6f33d1f13c739391f4dd8e47d762c30147d378787f13c6f33c9bc3cce19f2747d6323ec72ec8fc3c7f9314a91880a33374a48cd072775)))))))))
(br 103
(br 93 (k 6 10 0x86a6c8f2544aa94b588f41a8451569436726ca42486331708350a7a568ad8692b410834d92a5793746d42d1) (k 7 15 0x13d11f2b0a125d6f58d1622e1e8d84ad0d9395e8b43d1b3188b12e28516533dd4c23c710ea95458204af45d5d6343d1b3186f205b310a6cd656b3d90f29d0c5a94e5788fa9ea9c6c9758c909b32724eaf4d9cc2bda32344c344a7578fe4b88123250d2d0d2e77b23286dbd6316f58e52398a1ad697c64d140a1aaf0af809424a5639e8af86a3f27459292061e83))
(br 88
(k 7 13 0x29e971fd1b15e202afb1a366313e25c6743caf3194b29d0c134bd9391b8f9b243501579cc4caa26ca4230a7209287c056b230a72645911a89868639bd2a1fcaf2350f25cc78095a6ea4c299120ca8d8e7010e657a370d375368312a5689dce5213662e434419269509236a425ac93a2c0532bb24e8da1e246499130d2364ba1e63c0493a1e8da02dd4c84cb74712370d2b682134bd24d4eb3)
(br 79
(br 89 (k 2 2 0x2d4a7) (br 73 (k 5 10 0x4a4c723c2348c936796388fb1e4e22d433f838ada809bcc72548357845ae55d31d2ea5) (k 7 15 0x5685344c634490126c893d889375065d2265aa8231d4e270494490a5a9434f51f44e6a4b26e39ac6a191989d1c80a5aa1c8c0fe53a0d2318e366382848d25ca6158f647a37530d91d4ad29e96098464b91d25cc657d0c538348f23b15c8f808d9688a723d421a50d20572830d1576aed3a8645c8d978f647c4d16a5)))
(br 76
(br 94 (br 110 (k 3 4 0x21e49acca1) (br 128 (k 5 15 0x87994b520d364596650927810656d0969aa8e2e9a431d1b50a9491) (k 6 14 0x51441475515b4308ca1967a44c654f67290a849e8639433d5b68a90a361486a20a525152146d121764d8d655104cb19))) (k 6 11 0xdaa1254af25c1a2952858e578f20c6b931ca14ba4c4ba0c808695c92a25a57334b950aec80a3268823e029b9b4cd5092a9b))
(br 73 (br 82 (k 6 15 0x9389529c83579365d8834bc3418415a2c634b8fe47c9521a8b23f175dae42326fb78a13455b26d3d40453ac28bc641faf93d44d2b4641f978978f86f5793d47e1ec71176394e435232d8fe57a1e8f) (k 5 8 0x8b11673204c723c3995e47a4e8798ea714e5795b17)) (br 82 (br 93 (k 6 12 0x7f2bd2f23e530a1a09366f575172be8f95ea712f1366f15d165cd4e4349b4651f58e2e8332257d6f2be734304b21e2e53c4d23) (k 7 12 0x26e8686b5798c18cd66c8ea9706d5097a428a11186657a9c6c8ea43d1b5392929c8f2055f4311f4bd8e31d0d47893cbc8f47d2e2841a5425757c4c879b221f4b58c2ba2d1b21e379b25398c138ae3190ea61fca715c6f18e8612980a1ab510f6c8d6d191a6c43c8f2b90f31831a3c8157823caf31c64534b90f1bc37a1a22c952b9fd3683)) (k 7 12 0x8b0791fc8945ab51709b44889808c738ad44653663a844653945a3649d2f46c9b3988152d1b43e864652940626a70851ba8153922508852d4a157d0f1fd36117194055e831415088b5788b44d5a28480906af2b62e51d351742c9125155a8153a46bb10eb591b25e8e3d896224792154e4d682918a14656ab3))))))))
(br 141
(br 86
(br 134 (k 5 9 0x559025294130ca75893248c844c99f190cf48e32d1) (br 140 (k 6 12 0x2e40ff4f4bd1f5c9a2c314a50a64344ee344999d90a5096f2f8852851eab282a3937bfade29e9e2eca7979778faf46194a59a7c8f97a408b3509a2cf) (br 155 (k 6 15 0x2fa9aa8e52a9e91b029dd244ed4fa48b361246b92644f523a4d64176b131ed5aae6917631a4949269432d8cf266e62ac9f33d4230d432cd235e8c350e3f0917a2f57339) (k 5 7 0x424a49a2346821a629587215c8a793eb11bab9948679bc8119e599876b51e131f))))
(br 76
(br 88 (k 6 14 0x86a02d7b42b33748fda4375865d9a61764e97263acc97374d3378d94e5091cdaccda862cc9b808b354e1a29eb39b9ba26c9747096c84a4ca539809019ba1b231213463e849099ba7335) (br 94 (k 7 14 0x9188150d236ec2440c7c47d732909b4093d15c3959561275222254237683190b4a4666a258d27633213645984b96ac310f61a0c6b1ec5a98e47a6cbb2cd4a116a5d4c7350cb334e8e3750252591554b9364a1ca4249231929f214e64701) (br 97 (k 7 14 0xb31a33513ab596a6e8b5258c1aaf0113690a3341244d145d4a29e87a6f4959557919a42e4ea6e88b31cb92ef1f17c3a9168f529a237509344ae2d4a5449172ee8bae4d126c9f246b53f9dc90a1229489689236ea1448da24484ea9523809ba0d1374aebba5ea54d63e48e1ad9) (br 79 (k 3 4 0xd133448ae4b5) (k 7 15 0x116488d943d1f639a6b30c72756669ae4639a66cad4cd2020f301428624651d33542225b2bb0b32d66e6e877286321474d56691b1cd311650ae4cd1a645d06bb2d65e077458d2b9284d914e5cb44cd2d69e22cd3284912ecb547880ae4d30d180b1cb53361eab)))))
(br 61
(br 103 (k 6 13 0x9f25ccd29cc392ea1897318e6bb06f4d4815a99a58aac3994e55a6c26f1947e6a0bb5090ab2a5b3754cd926a9ba871f1b327378bab3) (br 94 (k 6 12 0x87c24b10d35c9431f08ba24d92e4ba25c4ba39214e5025056b45d4a91c042cd238494980cdc52447a0d8b9788fb78b3455234f96f15cfe5dcb33763f19) (br 85 (k 7 13 0x2ecd32028c8d35a4b331efe4dd17d7a7c5054780a7a8c8e6295474d5a3598d1575099190d42519698bb41cbc5f65ea395751e322334755e92466861629155cb59bdbc564a19a66f16aa520468c8e030f) (br 79 (k 3 5 0xb10d352acc9b18e8b) (br 70 (k 4 8 0x50accb536450aec5d91e4b94e6389769936b1) (k 7 15 0x7f47d0f5991e53b449714e6cb1c5047d2d4d15991e142b35392e419a6b93345c8be8f8693f8f248481125121fd2f47d422d5176caec668a16888fa845aa541ca3e9d5d9224798e1fcc75392e274c724497698cd4dac443d1f23d72488b56c8b523c9726d422cca726d6287))))))
(br 56
(k 6 15 0xbd31c202b124509344b9464ee5e90f1bdb2c320c678bd61a2c5eb4c08968a949f598a561816c971e58669a94815c901374b95e84aacc5091268cdc50a0c6c9a30d40480b4d6285)
(br 51
(k 7 14 0x284972ec5db3c45c775d8631ac7367ac4c7162272a5434bb2d49d2c5b2b28d196880ac4eec30449748134d23808a14066e2849a943894e632bd17610ebb1ac7320d620c7275626f0fc875983787e47aecc75587322c8f25ca72acb1678891e481245092c57a119529665593a86b645293659976d12c58685)
(br 46
(k 7 14 0x245865ca945b2d5650469a6a5618b9235565a8a563976d91866c9763656a2949f5ccb4488a512e93a445520602375b234d72bd0919a6bd1235e99eab2cd123c9021418ca02a5274956c848af495336122eaa4906cfa3aab1d4488c280a1c90a02a52d6bd205720a720cd32354ac309f34d4a4d91ab333452b3c952ec2cc8334d4a479764892a40ae5a285)
(br 41
(br 66 (br 88 (k 5 11 0x22444a463991e4f9065db446c99e91c346ca12678d1b4c7c5299e59a4701) (br 97 (k 5 7 0x908c286b649110da086290922b910d13d4a5c8f2d1) (br 103 (k 4 6 0x3650126e9ec24d1334bd) (br 94 (k 5 6 0x1192053d2449ba4220632b92d620d4a598b93664701) (br 79 (k 3 5 0x69acc8322cab) (k 6 15 0x6caec1126f1d439144fe4d916b31594d52310639077378c61ca94695c93a6697663aac5d58b475728101f692baa3aab5c99a4d8b963a1c8d)))))) (k 7 11 0x5097aa7c6491c050d093c34eeb294f0e641cdd01435b24057b751596c8c3848b9274a18ca7a19e77364bd80a1a30cd114a50c653d4050d24d84a4a8255d41525a29692d80a7a3661b4d1b2186a5534cf34d23809094dd4522b4f8ca1b39))
(br 36 (k 7 15 0x4257a968c320db24b484d85415d5a3372922e65a509b251c6d33d235e9030109d6c94262c5cce425e257b191866794b0d1426693a3651934ccd2443f99ed1528a54f8cd558ab27d8e14243accbb23280aad72404b95e85093a52aeca78cf27ca1688d14f612b32ad622e4651f4950fa36b44dd4346c8ab5c92268c658685) (br 31 (k 6 13 0x2f45893a5c9b22da5a508332857b6112380a6e86d34198be2ad433913559828572669634f23d0f5593e2ccab2c4a7678b9274b5a6ab161880d9d0f3357a85) (br 26 (br 66 (k 7 15 0x2ec1a4d9224deb3089195195c99a5d98eab17268a04639768727c66b3c6e8a7195a2448f243a1248491345724ab0c29602489022cc9b27db22cc912aca75caf4a193e448893466e50d174e67a45e1a34602b1) (k 6 11 0x448caa7c042c60284cf45c9b3194342c5b22c4ee12c812957a0e7374654361232869014667389142688da96a026ea7a86d34294b16c8a52c4ee0c669c057b75)) (br 66 (br 140 (k 6 13 0x2e4cd26cbb0d931cdeb315db783eae49d3369e212b947aac5da1c5ca048d27c66a829d8814594ebd17a4693a485415c9214492211a86a94b91e5a2c3) (k 7 14 0x2445da85578484a9ba17d841956691d3c9b225b231cbb2e45391e30d064f976b168cdd210791648968942103215c84e91a5e9bb414d5b2286b127c37b0ccf84c7c16261c85722e4b16c941365a30d0ba906b9559366898e1bcab21d664693e0cd449225cd1c48a948148d7a2f59e53cd116641956a745d6301)) (k 6 10 0xb12944ea1ad95949bcb45b28e9a8d34094abd2842aec320db29692d809019e893b661b4d08953d722f61245c409637d17a40a2c39a4641a843297e02156a1366323661b39))))))))))))
(br 86
(br 166
(k 7 13 0x1324569e8bac54110d21b796a589585328a9724ed2dac8b11234f52b6395e69c5692d116250a8268851d6252a6452ae63e3448fd069243cbb52e8616d8fae42c68349285596e8a7ac4d186c842bc9ed5cab95f278998554d7318757524af9b9231a327d175caa69b98e9196da2ac48bb3e3f09)
(br 156
(br 92 (br 145 (k 4 7 0x2be97a269bac45e49f4bd276196b21) (k 6 15 0x13551da6b1162ab2f6506ae2c54163a4205e9874296af294a7b611c4a4a868cc84b1bba94979578693ba7a929ea864bc9f89a6f5b1023893d4dd62a0a4315)) (k 7 12 0x56d4f45d152ae50a6e57d5543069ac56195a2b490b195a4e8bcf4508a1b0957aa8589439d16250df53da4c4c9e895a2686a7b5726e96a2686a7ac72569ed1563291578694fa4a2e50a87210bd24c9f2ac4bb3d4226cab2d4c314290acc66c8d3319))
(br 171
(br 161 (k 6 15 0x12d4851f09f5c93a13eb9558f6668908a238ae4cd285164d96a67a5c212b9275267f162172679632b3754190a3233da2bb19eaf0a7cae42a0a130f) (br 140 (k 3 5 0x14f5ac6ea466199f09) (br 144 (k 4 8 0x6797d514cd91c24dd5050d) (br 132 (k 5 15 0x48c579564f94ed31411c4a14ba96939a65793e6899a930ce669a29398e48da6b122a93b0ccf) (k 4 6 0xa7927454cf68ca43454f94a82b9)))))
(br 151 (br 140 (k 5 8 0x58c50adebd30d4b166918bb6ec84cf2f6578b9286424898f15) (br 144 (k 5 9 0x1614ad5529693d3c51d2b84a82a7d248b94284a9ea4b748fd0c49cafa796a33e82505a30d) (k 7 15 0xc3059a4da36186f4cac4a2a4f4153cb50b543e524a6a243cbb52e92d12262c3454d54150d4f2c32b302a8a8b3d5e86d43d0a515354f54214589b4d2b1baa8a7b0f52e925793d504a2a7ab118ec333e3f09))) (k 6 8 0xb7af4cf2268aa8eb3921b7aec5a9614668a10994a2ea0c7e434b1174d523849414d4336468acae430f)))))
(br 151
(br 66
(br 76 (k 7 14 0x459a6b90dd2858e5c9a6b31a6af33480a4e909b2bb12143d722846d36576364dd638b93759aab27c5758e43da2344a122487255762ed0651da11733548d562e50d3349d498d169ac49b9026384b91252a46932cc8334d726eaf4122b93761249d0d68a3231cab1e642c3) (k 6 15 0x2e50f2c6278c7a588631cce39a4e4ad3787b0caf20c5797a4f8a56199e8b21e579424696243c8b6199eab10d589566797a16cd931caa3451abb1b2274b924632848af2eda2d3))
(br 61
(br 76 (br 94 (k 6 10 0x15b2ccdd1bb351ba1a75b374b349dac4b9a6a5a6f472d2ad9ba810a137602275214a6326c972a528a5ca6f23) (br 85 (k 6 11 0x2bca1364dd142810e6419a6172ae9a34d2ccdd9a9bc538d98baba68a94398d1899666992da1d1c68aba3761323) (br 79 (k 0 0 0x0) (br 82 (k 4 8 0x2ccaf2d4a134c3ba5a3e9426eae4cd172d1) (k 5 15 0x14b5ac9718f2313a4a8ee35eb9a7623a1f4d56d355ae2e6ea4c8318e5c9a293a1eb313b8fa26d3))))) (k 6 14 0xb524420cd32e8de40a46b92845d9060c646a040e97547559a691af49327c68906639a62bd26a51a221227d9d2b31d175d9231bd56b102b5d956cf))
(br 56
(br 103 (k 2 3 0x939868b) (k 7 15 0x2950f2bc3758e4e54b338e6938d94bb0c830b52e4915293e5eb4c4f8da5ea2c639a25c95e21ac72e468972a55993e2cc1b5e8d618e932f49f398b3418dd1a2346266eac49f29463ade94a13196986523d4b06c3194a479263b896c70dd0ed8e67151639cc4994a5149f91b4c6e9a25ca9e86c9c80972689ba1bb352f4a59bc3d862f51699))
(br 51
(br 76 (k 7 13 0x5ac8c5f1a6b325c48d4b4d58e6692e93b7449a465756645901112d9465765a9196999a226c768a9445d8f5ad3548d762cda2213232ac8693ab363889375a6b1242848893450d6c886b665a9d8dd3452611647d2c7314a559165ac9ca5b1ceec30dd49969375021bb01484a12426ec654a25c6ca94a2acdbd5a4dd9a9454de46bd) (k 7 14 0x31c5590e5eaec732c45897ac315e931626889350d13b08d94269a45c8b2bd2752cc79c8ac4ad9345d762ed1657815b0c8b63861a2cc7a587745c8b9383c6c9426887444a328496d2944ac2562509a28d106399168795e10f5294ec348d8e4998c3454a3757ad3))
(br 46
(br 76 (k 7 13 0xb311259ae49d18ed90dacd2d4dd1013658e578912bda26697625c775c96aa51b23ba7c21349348b596a764d4bb12ea55acb56c830922b9374d9345261265c9b2b5a5c791cc8b2d4eec30a59483ea5e1232955909b24863248481448c2a82a7a5c652d602464812aea5a4f41405babd) (k 7 13 0x172971cc5ec3c61b1caf24c5289729572448c72ecaf68954879a25798e345864997601068912a52e4bb29c9d6199e0f0c2348f2448af24da21d2529ca42505152463213ebd254b58490d465a2d30d95296a409a28d))
(br 41
(br 76 (k 7 14 0xbb2c689b1c909432734cd118e698932864e25d6f31cd343c86c9f26b3116878cd2f4d92c52e186a5a5c7322d0f2f8d136890c64d13654a2ecc734d0f59da4335269a8b9a38d93454a4f89aaec5d9064b34c5da4e63a4d623443ba94879769361d34558b92943bb0c632ad4b639663993d5150d93a1e2e51969c8c5c98e598e636469698d934e4e4061edd) (br 105 (k 3 6 0x16a5d956d92f52d) (br 49 (k 3 5 0x9722c27d1691b1c93) (br 70 (k 3 6 0x8a9ba67aec5da5d0f) (br 14 (k 4 7 0xb92f4b5172a52849e8ca869bab116ad1) (k 6 15 0x18e17ac7c9ac631e9631ce693a1ec320c559024f97a6399e8b156409862059e5eaec2c5764e8bb93a1e93053b1c97618cf2f4c35d8bb1b49d49d0f499160108b45d769398e0f))))))
(br 36
(br 76 (br 82 (k 4 9 0x50b64dd4a50d4f450ae44899ad12823364319) (br 110 (k 2 3 0xd331d0f) (k 7 15 0x3691a66ac4c32f469a1f5b06d499a64186d20547559874d06c9bce62f8ee43877a3a6a4984e9bc68cd4935593e49d3524d7a43c9361acc639095d8d64192743d66698c762d4f27b454dd5618eab34c834f849b1cbb34d0f61901514b94dd7b23))) (br 105 (k 5 9 0x485515acb5504812445792a5ac24456569ea9a86a5ad1) (k 7 15 0x15ebb18f1515e731864196f5d88b938b6398932ec8b63893878a5578ac33d76358b549d0f5582b13d2743d8644d16011861276f55d76938b6638935783c868d9284932f576398a563894c4cd153d0d93a1e578746395e630a15da1e5798e8d)))
(br 31
(br 76 (k 7 15 0x12e33512931ac8314b639a25da1eb334cdd1ba25c8918e5cb74b3498dd1126e966931c85c96a6ca5c8910163b75022869756c5f224dd2ce8e224b33766a1bac753d454353791aac9f1729493a21c576386e962c71ace687a4e5395e69893419764a4bb34d0f59af4598418eea6a5c63a1edd224b34985dd84ab29a369bac71bb454de6a0eec72ad451a30d4de46c3) (k 6 10 0x2ac9334c588c669853b0c9f34c34d02ab1099f61126639a64f8969a33548c936199f4d1765798e25d23425a739))
(br 26
(br 76 (k 7 15 0x3e95e5db4450ae4b53346399a5cb74809a6688d1868688f65a25c559e4fa668b9335baa51ba9aa4640a769f0d32ecd1368b98699a6eac447e461c85f3654a1cc8f17d26344b12d4633bb0c12e2f17c8f4980e57263a564790249a5e6a4f519b48891f4a12e54a2e52959849a8f0949dba126589b269976c74de46bd) (br 105 (k 4 5 0xd94851917a4a96b09232d1) (br 49 (k 4 9 0x17a972bd0f31c7320c878e663b0c93) (k 7 15 0x29f0124ed14245d98e436964053d4364e878c324d13abd8463893aba4e878b9424d1a6ec4849ba1f4b12f48cb750db0e746c9a2848c721b2725a8cd2d0f22757b0e2421291aaccf5d9263645f619633916a3754a2e57a4356268dd4898bd50d7691852a6ad91dcbd618af498045bd575d88b938c320d2e24d5e6383c4857216abd508bd589a21d))))
(br 76 (br 94 (br 79 (k 2 2 0xdd1a723) (k 7 15 0x31a5c2ed2f4701ccaa288d697179472f91e9318634eb73509720c5117d724e63369044e15935de02b49218c9b22429749d0f34cc727572a50ae4394556e6a528c2abd26b312e3c8e6939a624cd363b748795e6984790e9318cd32ed8e3753da2a6f23)) (br 97 (k 6 10 0x21b234d4879a2a507d91a6a52b645287291a6b2d1073b24652c7c39906358bb4394e478972ec8b2fa4c24ec6156c727ef65453ba5849a4646c050d44e4e17ce61b50d2351677) (br 88 (k 5 11 0x12eb9224cd2d44998e3cb4483089b48971b69a42646bb10d2558e5d9a2b31726889d9eb4cdd) (br 79 (k 4 6 0xb34d4639a72315e9d9b23b9a681) (k 7 15 0x335725a9b2971725f12d4d47d5ca24508a19a926b31273354b68da2aea9e84c8c6399a5cb7445d5623293538a1459014ad193657640463d0491285214655d53d66284bb5a91969921185012322760290a4c310b5a4c834b96663861459dca15c99a1262ab1c8b244cd2e5a2a5))))) (k 7 14 0x294cf14aab21f431cc39aec6ca5a5eb0c5e8a557b4ca0a922830d37543909175054f242d180891cde134d0c348c834b8e622cb7cad175d93d4364e24ca5578a12c58e43452ae5092844352641ac43a17a9190661a5c732bc61b1cc62c45f2851a16b1943490902a08beb9425a739)))))))))))
(br 97 (k 6 12 0x16953523abd7d271373fa871714d14c6750cff6f13c22e9691a5648e4e9ba2e8f1432cc8f1fd16a894b436774f26a59a469f) (br 94 (k 7 13 0xaba4e8b86996652eb52d1965622e6eb908b31d7290a84204a15c9612c6533d11e57869a5cc729c9bbb84492ed0af361486d2545214de462bcd327d4f59c642bd77529274dc9f4d52d44d21ad97f2ba2fd7c9babc9f9196701) (br 88 (k 6 9 0x4ba4c476beb327a8e93a86aec598858e8b34e89da149586ae4c99234b51d9ea564752b9daa2d304aed6b94deaa26eb9b0a1acd) (br 79 (k 2 2 0x2e4cd) (br 82 (k 6 15 0x1012024652150949555016caeca7119275775f23d4f0d929c955d8bb5092eaf137afa4e57a9eb30d95dad420c934b8fe1013791e932d4b3638855252d24d7650ae45455d4f63294a426cb4c8ca52cd) (k 4 7 0x3343364645cd9506d2af0b35c99b4f1728f)))))))))))))
  · exact (br 106
(br 139
(br 105
(br 95 (br 80 (k 6 15 0x814453541c972347713b3f8d6458ee1ad022068e9aa1ca38a3a6a7b998d68f89c44c879ca6a1ed355ca32330d6445134d4813d8fc44e0e5792c62e7628c5b21e66b5a9635a568d95cb7) (k 7 15 0x1d4892ed36254975893a8512e4d8ea66913c785697695d345d41d15be89fd2d2ba3a6a5bc7c5a9225b9464b99a49d6d58c441ec9b8f9761fd832ec4d69a92c7cda47d832ecae0b658972632ecb7113519627b21c98a3e9b99cec25ca326c9d1d46b409192d4e21ac9d4886d27562af)) (br 92 (k 7 13 0x13144d272564d9314fe2683d5c2631341eae691361224dcc497456564c5434ce0e4fd314d626af0f6439161027b4d92e558b1c1e8e1f66a5ba841325d95ec1d0d36b3a569fa664c53f89ceca993f41e969597626d3b4acbb12ec9d2f1e4c4ba2251541c5dbe92144e6a1869b41e8e4ad6f1f) (br 80 (br 91 (k 3 5 0x95abc4890f3b1e527) (br 90 (k 4 7 0x132af21d2724421d123a9624ca6c9f) (k 6 15 0x9f1a40ad4ad9e33c7b25e8a4ace502272cd88a8e9a89552d3d102ad336321ac9f4cabc83aac1373dce42aa247927c83d1c838891e5036b2723cc459ab1))) (k 7 12 0x4ad4320e9fc4c618b63f83ca0446932c3282b12d53644d764b96f1f03fb3c6727c5f25d3612e992dcef3b16a5b826c4d9ad9e2fa2b3919ea38ae359770909f2559e83c650219e83a2a4b9ac1ad9e5aa6d32af))))
(br 97 (k 7 15 0x1132fc21e69465ae56a5689834ccc571365ba338b5f8bf2dc7e204c1119a394a5ba6a69268ef3b1394a49ba82a5ae56a277554dca8d2d7e35e331f28287a324e529464a8ada93a32895fc4428c9167a9a8a94a09d4cd02b48ea8d49c551c5294657e4c982af) (br 141 (k 6 15 0x106bf4dd0f20e26c6b22e86156b9916bf2be2ba0e4c9174143ce61414dcc4d79989b41a841cd427726e5f96e26cb743e673b0afd4d7e1455fd7d0f998c69b91641c449d8ee5aa22bb) (br 137 (br 93 (k 5 10 0xaacd47f26cbec9d692235f107b2b425966a378bf35e23191118ccdc344d788a3eb5) (br 69 (k 2 3 0x119234bf) (br 140 (k 5 11 0x2e450ab44dcfc5cc1c136a1578f26898e5ab3cc119a5c97e609ec67a7e2e4bf2b53683) (k 7 15 0x14b2347f0992e5422b6969b1554ddcc55536a1da55f040a2252a6aa14d83d9229b20cfe3051a06524536a14ee86afcdc9a88f47d5b16d9c972c4a5293850a227b1bcfe21d3a58d54aada4444af1ce6626aa1444873f9112beb75f2f69acdd36bf)))) (k 7 12 0x8cae493a8a98a8463666419462339350eca17f194df3a49d31b9abc5b8c64d97e83cec4654293a76989a3110ab57a1293953445419885b5ae52a4e98c44a5a6eb1a3298c7c93d5e662ae861ae5b52d370b6a5a6eb5119225ae6895a83aac11931a6e6625e9eb0688d5488d04e65f511a98a526d0951afe76bb)))))
(br 131
(br 141 (k 0 0 0x0) (br 157 (k 7 15 0x50466adb1927a588935fcd467a6a43cac1e53d8ca6e24d332cd7e4652b50d6a8f8ab2d4ae8952d6fab693abf2c622bb0cf304b90a2d2e329894b99ad4aaa84516bec7aee2887e25839a4cae3193343afc8acdc6793326745499722cc9f45c3e6b13) (k 7 15 0x1534c54788aac524af2d5562bd094982be4ea3a4a8cd2d5b23e8aa6343678b50a1668cd59aac55a4c5ab3e22d313357d435599ebb1099a857b3d11698b928493d24af2b2a4aa2283595264e26cd34d66311558cf5dcac173358c88cc456a879374c52b048962af21511285a649d215a85da869bd1414260dae8abbd2c9bc55098c89387cd59ea689b91643a850f2fc692925f88b87a4c9aa6e95c46a713)))
(br 141
(br 151
(br 147 (k 6 14 0xa9aceab1260bbb9cfcc760d630a6a5d4d56bf1dca9b5c3350935d5b456324557e5a84f54a6b99a5cdcd97a0acc8cb065d911ada82a79aec3061d55735f9422d53d27aa799f654563313) (br 140 (k 7 13 0xd730d09674b90c1a4a836d1665c92ead1661567d0b4416b899274952fd86142b32acc36693f335735514959a76166a14ed72899760b63ac4d261af492e44cced873d15950811eceb9a9ed9d653f9d959b2849a845a6b2b1cee7aa0a3f15) (br 91 (k 6 15 0x17e7354d3309dae55635d423357e4453b87aaa173412130fb689bcecb9afacc8794221511285568313b59a2c930b95f96a87b0cbb) (k 7 15 0xd7559434b28ab5166689434143c5d956504b95994e44ca7b6884aacbb226b330d1a256ab22666972b32ecc30e8ab2ccc31588356d374ac5cacc5fc4cbb30c735f11a9986ba128d59a262b49dd7d864709d8fa669735f598bf43c5f9735f6194b4dd765516a87861cdd4f4ad13af98ca0a122ccbb30ebe7119a61a1e19a5caccbba76ab1379db0c8798c5993b619c6bf7b))))
(br 136
(br 105
(k 5 15 0x21c5d1acb1539264dad4ab14550b3466adcbb30c4ee4e4ed3666a2661afc8996219e4ba859ab3)
(br 140 (k 6 11 0x1810c360d14a11437d5d44ed36899869d1699da72a09132068a688da4edb45997e1c92a2351326d42348e2cd0a1be86d506db65) (br 135 (k 3 6 0x19a49986b72255f) (br 155 (k 5 8 0x30c4553a86931515396691b7b262be8b366a7628b3b176cf89d7c4349dd256661a2657e7327) (br 165 (k 5 8 0x2fcab28a5de629d853afe275f16a1222d583496668aa08bf2d65327) (br 160 (k 6 8 0x2c4d10cd589a214ce461a764cd3b47edaaf8a12d5b966539939e4294b723522689622445992a8d4354259) (br 95 (br 180 (k 4 7 0x6350d5b426c712de629da275f) (k 6 15 0x49c93d748d13a26adc9da538d5b50d28a9d8a28feab136934eea641927c1a6649d454eccd599764ee275f0c1246aaada2b7d156c185164e3f91aabafa7628b5f63d834ed6f73)) (k 3 4 0x870b3afc4cb1))))))))
(br 143 (k 6 9 0x59afd7b13b5fa832750c172ad4959aaab4c9da8e5756a24d4769a874b16624da70f0cd2e6aac2aea2fecb19) (br 157 (k 6 11 0x11913fc592e29966d31694f54a60a7e59e62bf16ea389751d36358ee1a6931dd4f4f155698cd8ca83431a657cd35bd4f53aee50cd3b3c4c4fe323053f93a86d7) (k 7 12 0x1a54c54b34c449323cacb192825069a9ea322325bdac52d7c87d4c8727ccfb2a145256ebb949678cf60d867723251eaa2beb5d2d41ae9475067aa688ca9d1322656a6c8cacc9896635afeca262a5afcd346469a1e8cd973a44c9b28ebf3471e4648cd270293)))))
(br 137
(br 151 (k 7 15 0x14356c5caed3b08b2ccbb93a6a12659ad6ada2d3b1662b8debb4aebe14e46d7ed2bf08b2ee7aa7a86614cd4f6722b33d27ac19993d4ae7e848cf4253f9a96b5254353cadce56933c67c26ca5ed7129ea1a765f8af50d65655844eeaecaa9e9fce457acb358ac64a1a6a4c93550e8a8caae4661253e733716646656b9aae1669f22c879d8b9aaf5b17e8b1718ca873b4988b2865aced870f) (br 136 (k 7 14 0xa755cd74dc8c942459462ecbf69a1c34d37467169992c50a6e6995cafa329b8876998c9b85999b19af93b22d4214244acda69f1422fc9ac6676930a5a7ebf5a44c64e9fd7ca14993e9bd4c93a6a284b114244accbb6986987b5d4356a1827d334b58cb3c19b195988ca24915f9a6c3) (br 157 (br 154 (k 7 13 0x23e34e7f7f4e450e9eaaa3e265b74ce1eaf88fb4d0f2b90f47d3f57ccf772eeb78d3dbabe8fa1e23f3950f0ea70618bead29cb369aaa4555b2c33f8cd9c5a9422feb5d7d7e8f8b587b5c53d5d8a96a1869929e6d879435857d4f64233d3153696142aeb3dbd294c15368b37) (k 6 9 0x5753d0cf4c5a68ca864b1a68c90e2ccbb26d9e4650f34c854f9554f4b5d771e5d296878abd1632a1a4c9e95ac4a1e5151a5aa86a5)) (br 166 (k 4 7 0x9ac3c678a4a3ecf9a93561b4c4d586bf) (br 169 (k 5 7 0xaca92cf09ad2d2650ad42851f9ac3c9aabe2beaaad287ca526bf) (br 103 (k 7 14 0x31aaea7b4b5544295e8fb4c4999b1923f0f2b2a49464fc49942286ef4b1435f5556a1324d962af47c850af2151f4cacc0727d1353d5794e5692b59962a1698b524c8130457d322656a68982af1394fcfa9e91a2f8b328d364fd5f57a863216693296b5a852b47e1f35) (k 6 11 0xbb24c99c64d32af0f23245a6e508bb69a1f351a65f899498bf57a3e5ad8357c989bca5232878895fa4c8c9a65f8bf49d245fa96879a71f2be52c3)))))))
(br 135 (k 7 14 0x5397f3b28498c4424e963d80eee72f5fc6ba328aa9b359d858b34a588a3e4d53b2acb285fab8b79dcbc66c4656b314b5ae86948b91aea1a6f2f112ad15aa7ca52b129c5afc5992a5697e939d82ccbf9dcd63e224814ec4a498cad3b44accd788b0c5591f30e56998679dc9347d3394961564935ac95a3e5f8b959cd6762fcb316259b34c38892ad3) (br 105 (k 6 14 0x28e53b3cc31534ed7e07f48933411948d56a329315a59972aaa32b712b6787b18ccf1f4919d8b15b8b12fe4e9887d0ba3e95ab71bd724ec9b2fd873517e2852624e8e378af5b8b13359e61c4495) (k 7 12 0xb546535090accad2e63228d4b143a2cbd215a8a9e2c45622a6a5e9ad24af5fcec5b932a69374648ccd586232b31673552e7656d3b2334b97ccc22b1956858e5ea2a6b194a4b55989aa32c35cd7e4be972b2ce979629092f50e9625f2b4cc2d65e23a424fe973b8c85b8cf5aced339b92f1263190e21e5f3b2764dcad7ebb)))))))
(br 103
(br 139
(br 101
(br 137 (k 6 12 0x10726a888ca514bb4f6534b5cc88da44a511cd8bed149dc85094fd2e295354470e2a529446d24a48fa5886ce54b4f535b9b7495ac25949f30d9ba2a2252d5549d2b4be5319) (br 140 (k 6 15 0x4f52115647a5211a6e8bb4b4853da2adab993d486b6c328a97cac04dab53d4895f292b341a1897a7b2950511619594455bb9a572726ab795952d3da293d5bd45a0a233b26b09) (br 110 (k 6 15 0x24ea5535294d427caf9398a54a6a2a535314ba1768324c770b8a544535176549744a30c664d45d20cbc50e4e2d4c561a628494b4f6768d9ac848a5314b5619e4a698a2d4c594a6b21) (br 135 (k 6 14 0x11115a689425498a2956a81186572776f1a25a9cca1926256c312b61ced27468988a593d0d094acc60e74352d2125d36ab2b246a830d0accad8729186b98e62433b515311ae871b) (k 7 15 0x24ea2a4b294d53b46c428ad3193624d2f28c795485155961ca4aca65114ec206524c956af2da49e7aa55a88d88355b0c9b2bc5765292a6b271573b4689b2bd094b90950d2c3c946359322bc9b6889b54811aad51a7a9b244af295425153149c7311a9ea4451abd6b41)))))
(br 141
(k 7 15 0x34d27424c50cd49c7d244a522cbba1846b353149da6a10335314dd0d42127335429b698ee2ae0f7330c21e3150fa1b16bfa6eca29499b9a0e931a6b1986628344dd36834e2c77208dd2c5214c8d325d37374cd43d2162a6e8618b264c5a19269b358bb2d60f3b0a11a661b14d19b91e34c47b0e5711)
(br 105
(br 98
(br 134 (k 2 3 0x1414a511) (br 148 (k 5 8 0xed37a1a6c33509a5a631f23e42a222d53957cad530b2a055e88a3f13) (br 50 (k 4 7 0x11a58a22a6d144ca3284cdd53) (k 6 15 0x12723e9d838c4d314ed022bc9da04762765724cdc8fa220af25e96c8afa5aa82aace458a26a9226a092a88c649940d1413b55d624ca3e54a6c8341d0353))))
(br 110 (br 137 (k 4 7 0x27290a13371428fd141bd3557a3e88ca50d) (br 131 (k 3 4 0x15639abd09) (k 7 15 0xa1abc932858f55d1154c50d119b911c5cec888a1216877f15e86dcc98a6e3e9428685798767213375fcd6285114ec8e222cd2549bac53d298c32d4af2dc8b2fcac848af30e5624337516764d9dc83109408e62134b50e5286aa71f))) (br 77 (k 7 12 0x4442bd071d46d2350220559a987b16c4f9e47f55ac4bb15e9a8eaa92964a8f25da7e15e49d95572a6619271f948c35049f9a8ba0fa35a04c31c461922839e4a1468af30c6523e87ca4ab4c93b0cd51d0294b1e9ac7c41d024f91a4c9072648d55a8562ad) (br 74 (k 4 9 0xad334122ad3350254d047515a3e9529915ab1) (k 7 14 0x9da4c7b22c08557ab696335272bcc3959ac57a3e9d84b9ac3b2050d5088e2fc4c2b55e2b553848af2b59a286270707611aaf27caeb78e64ed1f9b91f16d2b2ee52868af244cd0af5699a8143542770a3408ea226ad4c90d336227d15e21b115a9622c4a954d0d6681ce269910239956b10af216562134b2ee3e2bd1f89ca55a8909f126488bb2914741226909468d12650a655a83)))))
(br 137 (br 110 (k 6 11 0x56c5798f4b4ec58a1a2c58a1270d5798e9b13673039abd367b15e5296a831529aa52589652db1f4ed4a88aec4ed1fa291f18f39a593b2be4284a4ec3) (br 140 (k 6 11 0xee5095e9917469095afb3556b1a08f9aab4d1b689aa86ba810814dc571cd619a91e8d14268c449e849d968ac0a2329) (br 170 (k 4 9 0x914d8d641cf6419769ea84b5) (br 90 (k 5 9 0x4fc444fa4894b4b14abb08fca55ac326f7315b69) (br 97 (k 0 0 0x0) (br 93 (k 3 5 0x1352c498a768fa9511) (k 6 15 0x294b10c558aa72b245424d529444ca9b0a13453654a86629e4630b1314c72a5424d5292655a4d4a9314f26b052a6d4235a347304da855e609a27b14a6091a83))))))) (k 7 14 0x5295f071267754c9ba32374e69b106a0a969ba325a85ce8626d0651a844d8c641946af107a19473b1274bd0651c45572b09bcad6a1f48d3363287894d2ca522c9b2ecaf2c51f10f4562220d5e8fcadba465413748c96b1f296b9a1e9312b2656a6eabcab568ad47c6e9dc878a56e92e55a6c9ba3e4daa640b1676c3)))))
(br 136
(br 137 (br 105 (k 7 14 0x20e95a1aaf236b12ec9ba4e47d27298be83b145a9865da0c5796a58a244ad8a619768f162869524797649d7716fb5a764721c9741d8a9b27e8f9452d64eb38b1162466ee9dc6d319ba0eb314b307399b8a5cde3659cc1cdc979fa3e8384cad49193b74b29666696a314b54f8cd4b59d61d62a7) (br 110 (k 6 15 0xb698e95d3d555349aa333929a9cd8c9da3f5d0899cd4494a6eaf92b9cd2c9114b556f6435374a56ac69374889b2ed8f2715f4da4e62a331b25e58935465222449e2c4ca31f652c52f4ee573f) (br 90 (k 7 13 0x38924792242d2aa9a8e4811d44a4c32bf0227d2f2c444abcc3a28b346cbb112549ec334bcc33e8c59892b29d4b2d2365851ba58b34f8512685d27c4daa88a619621868d9f5814c65b5d26ea8abe29eab0d) (k 7 14 0x26cc313654a6aa898a1825d94a9b2cca386859c34a33e858a6ca366a844d926618c56594528c2ed8e51ce462da4892369bb1a5a68a51aa5420b15094e9b24c50b2cc33285498a58a84c337863a725195257ca9b4a84f218aa141cb44b86d1d45d608a125c5d548812458d2a4a1628a92859b19)))) (br 131 (k 6 12 0x14528b2d4c51f0abb3917271a6b1858a8247a6eb334e4e10651aacc798cad4f15639b2c559456599a4de573b) (br 141 (br 97 (k 5 12 0x1629b12b53d1f14d622f91e4f96ac50a94655609bc6a3291265ba1e56ab32b22790ecb) (k 7 14 0xa723c9899a93887ac4c116e4bb14e69b1ba50aec438a526ce6c1b2c29ccb47e4e52d594be6229d1f66a4c629274edba588448f25892a7f18c711624aadca95289524e5bac5591568c9434523f3b4d90f2ac559458c89b465ba91091558f2a908e4d95211632a166acc314b5a589da6c48c9d6243850a6c8724c0a68cb15369f23cdd29cab14226c77285224291eb32dd9ad3)) (k 7 14 0xb31bb1f033b0e1e52c5b55d376970f93b2cbb14e5982e8fb451e5374a45ee6e94b34a291e9493b9bd2d0d8fb4c2ccc36391994a1a8a8505514d549939494d54b536629d986ab2d6aca4e4be773726261a772912f5994661b1e1f2b))))
(br 131
(k 0 0 0x0)
(br 154
(br 137
(br 151
(k 6 9 0x1772d1625db750f21e4e65a32d558ca049c96b4ae1e665492ee5b451ba555195ceb6958a52c49920d76c708f9aed6d5986262619ecc7598c3959154257737)
(br 82 (k 4 6 0x63c3d2d25ab51369eb329591edd) (br 88 (k 5 11 0x242aea9684a8a9ccec90a72a2c7c6992e851a2af3024ee8b2d) (br 64 (k 6 11 0xc7abc8532d1f16ba28fb2d25a65a3f931452450956897235a26e9452458b7d296a7a3e9b937a997c65a3e96c3c4c55b5690aceb26c4a86b0a733b) (br 46 (k 5 9 0x911550916a6ed4c3eb128490e48aa65719642aa69f0a73ea1248936398c13291e8d) (br 40 (k 5 9 0x34d5a6e98a154af32d6a990d35696a7908d5696a91176c1) (br 34 (k 6 12 0xa9374711b4792d4c50cad107d32a5648b049d8af59493afaa60b5b2aa646d1509d39454244216b454278211a8cab4b5344c12aa6531) (br 28 (k 6 8 0x16a63ddc93a6e32ed64de769f1bb531ba5a8b5154a33298ec3122608a93049235e95b04ca34ce68d) (k 7 14 0x153276a9b0c3f10a375893d8854f8cb57d864b0ca6391ea99273da4c2ccbb256b5a98f66f14d2455a6e96a2b4dd29c6523d521cda22ed8249a342bd5268982498242d4dda98ad1b4dd618d134a36a4509468544ad825482a91a6ee055925a9c9f4aea9a96ae25dd15094c8846e90669a321b56a30c2aa486d9690a154c15658d2ce5392d4266e9389c689226f24d1a2d)))))))))
(k 6 10 0x61ad6b3a8ecb26ed328698a771f13130c9baaecfcee1f2b26e8fa9f27156619616590e30d454ad318fa4f2f))
(br 137
(br 157
(k 7 14 0x174812ee53ace2ccbb30e6ea521e8c9434666f590a93166ebbd34a99532be96a868c91a6e8b3699deee34d530d33b93ea994b774ad2e46469946a98a559e1d4e5554307faf98a29e872d15a6294e5998f5863ed32dea2a9719b38a94852d31496d7d19232afdfd2f50e6f29)
(br 166 (k 7 13 0x13f46c98a73675dcc714e3bb8edb90e32d2b56ecebb98f0f21f55177371962a75f316364e6b72d13729c5394a9796865decb3aef5f09b4894e95b161e4dc9b99454936629ed2b6e84dca79695e5de3e8123e5d21e8f9bca4d65a729) (br 148 (br 82 (k 6 14 0x57b753743cb50579972747d5f6ea6e49d5f8796a4f15232e864688c43d9625c8323536a721e5aa44afa6f2b) (br 64 (k 7 13 0x2d4792345f25ccd43cdd1ba9b92e4da1e69c7c5d9268509b29d1f6984917d1f5a846d15555754b8cabc1865d9f6ce18a7dbe8d21a75216b5fe965dd9e8a6547d2fe97d14be8785366cb46e8bbb752d4649225a8cd2c6f2fa1ecb) (br 88 (k 6 15 0x5d2d45dd2f5acbb1f0d2668b5234d3b589b21f1f2d1a687a14af0b543ed634d674ac7b2eca32cc671dc8f15cc7c79bc348974295f59) (br 70 (k 6 11 0x19b18c7b0f75f12d24ace69a1e66dac3d8969250f336d78f2924299632cbb5904d93c549975e6989b344cb48a566f10f938ca1b8f64b8ee2a4d15387334aaaad52293) (br 46 (k 6 12 0x32c658ef9b0ccd9d7c3bcbc9f1ba5a9a76b0ae6f0b56590b592a62465e931966e99a628b332c9325d525d98269) (k 7 15 0x15e99244579159508a244de32c69b539543c6f4cdac3d92d4650f348ae6385ad9c5ae4c5693e30d525396b0f336d7650ee349968f82bd1f32d5a66a445d95e6e98a3d96a9937df41e4978c8c1878651ec8ca456a1f5ba1947b1063c92e9134a4c2d596232879a65adf69205799653c9d458ca1e69926ad3744c9a2c52d6cb59)))))) (k 6 12 0x10f234c515edd23663c6457cdc87a6e43d37a48c324edd31c97176a118eb51275467254539b49532d0a95dad68dcdeca4b55543d37566e2a515a0c735dad5b4ad46284dd43d595986396d3756576b1))))
(br 135
(br 148 (br 141 (k 6 10 0x15334c98d252d0c32cd9166aea90a971f0c729d1f59aa6699872b2eecb966a38c5a83470cd7713d86cb) (k 7 14 0xb347c11acd16eacc2458cc492638b3947315150916621ac651ced5647c8fced872b1092956614ab347e7625d2759cbfded8623f3b26d19518b3aff4b28ed614747d7f319163b966b3d2ec621252accb1ceca3ad93b2ccb38cec395b2ca394e4b66e26c7b22d7b8f93d505455251f2928fcc4c3958a709962ec2b326f2b47e76d3)) (k 6 10 0x17d3b14eb18becfa929daac285494b43356e2e95f2aca952ced662cd271b13b55d66969062d926c30c3a0a9a49d1a1463ca044baac49e870d46d4acb))
(br 147 (k 7 15 0x27cb3a0845af65f13e47529637304f96abea595f52eb258d6ca0d3c318ab49b1616327d4a58dcd66a7296466763356748433509c7a8f4b2433b6982045d2956a4b6326ed2d216589ed24b2aaa9ed0c69a14698d654e872d4ec9694ba1a9c42a5a6993fa5accafaa6699192d4d34990a31cb550c69ace5b5b18b978d643aea576b22acdd2d45b9eb2c2d4dd34e96466ea374a2b4d9b1f8dca52b) (br 151 (br 141 (k 7 15 0x599964b895acca732d56afa962ce6e0e6b38cc244a6127d21c5984de76b34251a28eb35483f8ee39acc8b2ed6ea50b16ea32508a74dd2b55b342b4dd3ba561dc9351c6731d6625c4b8be45d1c4fa1d96c3) (k 5 8 0x1165d8972ce76c316661947a592e5050d5aa332b1baa595550e5296a3250e82cb)) (br 149 (k 6 12 0x21469a873f51ccb33aad943a28cd17ba2a7f6728b216e96a1a78f1a6a6a63472d6964ecbdd1543a09455d5655ad3b8cc7d37) (br 155 (k 3 3 0x50cbda433b) (br 141 (k 7 15 0x98d242dd47a4d0c69a144396f3b2765054a50cc766cb461cab52cd3a797c69a866b1a6b194961a8650cd32de769f9dc3752624c5b5593b3365a16ea39263350ac0d3d494b5a6a725a9da8e9facc2cebea795f31cb750cb34fca7ac747a4852a874518652d3e5b5b1864254b1625994e5bb353130da63365a5aa331f177a5a7a90b2e30e8ecb) (k 6 9 0x3754152e86277458cb0c4d9094c4c3a38bb26d3130ea65dcb751d5330e864e53f5159f2cea3d2d219db4ca59364ee8696a32cb))))))))))))
(br 97
(br 139
(br 136
(br 98
(k 7 13 0x693746e8d2b12d4a2aea0cb3217ea6a6e7b25d31488cd58ca40e51a3489712f851b5154c4b5408b14c4e33909717562518adc345d274dd5a9769911a4e89d48b3a669bb1909d114992c52e505552d6621ec8325d5543e9aa9)
(br 107 (k 7 12 0x26d56dd15654afd371734dd370f464b0a8a464a959d569bcec51ab6a9b2c588834dd0f2fd6ec484494a60ded895485fa94b1b69555064f1b1332ecab4ec4d9571b588b14c87d4c552d326e999ba4cd2769a3313) (br 110 (br 140 (k 4 5 0x1414e53526b6d2c6ada2765) (k 7 15 0x1394a499d65632633b1559cc4c235995e4f22d34d448a52c6724cdb41636d9ca62949c422a87cad3756d368d89b4de267f1294de24a390d556728a90f98a832710f4d8c1295065653b9ba3e43d2720c4dccd1b4ed7eb7156448971dc932ac9ba6289aaa9b588b127cab4889b20d3226687a367f5c4ab5a8b166b4c52a52c4a725cd3335)) (br 95 (k 7 14 0x29a576624b97498c34102554492e8d11f23d1a23e47a36da2e8a926d5149cb786a944d4150b4452066246912204691c4790b238aa4aa8a2146d23ca254a9d29a27225d52c4a6a93974ca52ada24caf08257a5ca54553a24c4494a8accc47abd1ab10892953abe8b4b0220a2491294974693186ad44894a948c2348e28c89d25ca53c8a525d52cd) (br 140 (k 3 5 0x2b64bad454b34c1) (br 135 (k 3 5 0x2fe98ced1b2632b) (br 160 (k 2 2 0x1acb5) (k 5 15 0x97294cd3041292a69636c9d594eeb6c29824354a4e6e698852a62a9546d2b5))))))))
(br 101
(br 82 (br 110 (k 5 9 0x85750d4712b41e45d4d8e21cc792751a4f50915b2993a249aa4493879388939a93699) (br 135 (k 6 10 0x46a6a93a768d90ca191b24f43cb895aa535b795ca1a768dd1c9d84ea6c55236b227aa9a689d9a93594cccbfae626e865fcbf8da7693) (br 95 (k 6 11 0x4cc998bc4891f4713654a6b1f0e4849525c9344313a57152488e2b98a954471b48b9146be751554a4b247a628fa249391a9a93693) (br 160 (k 4 7 0x2b93aab0f22ba0c9723493) (k 6 15 0x2047d1e47515c3ea74ad2249ea1a286a8a4f59305cb686729890d4c6e224e6a1467d6344d2748d4365211aa8d6529b49510793aacea8d2ebeb5))))) (br 148 (k 7 15 0x515274c487a4e991bab4a62314750e686a3499ac89e8fa92a1a6e9d45130299d091949cb49ba60d66fa3924e988266bedd4644cd550fac88cd64aca67421ba8ca1e5fd66fa4b12e51889304974c56a6e91b8797e93155466b6a69ba1d58298cd45fa320d63ea128fab4cd448ad3169a13a86ad50f4652e5050f98890a1e4e99aad2d45aaadba81) (k 7 15 0xc125c6095b1943c26cc5435195a93e579435e56756b75152b23a9023148d8788d2bcc56e8912b4a95fd348c9524254d17e5acc42b73b50eaa47a5c5698a5ab75020f247a5c2ab656e56a4f95e56b754d45533412262d48d464bf25c8c97e5f15646adf5516a5f9b6b61e48d57c9755456afe9a1455a93e569564da648c8d22ad328116a5848d569e5ba25689dbd45988b98a887a326e9d58335)))
(br 87
(k 7 12 0x5042ed128aa6a4551a4cb4c94983192942b47d1dc8f4c86692c9491a93534a5448a396f294d4996091f44c771268f58b74568ea6e96a0ea2b93a8110255528a52d452a04e2234a554835a5698b4d134cc54d341cc772b51a388469ec7154a951208b46a0446a3c1d8d69d1a69acdc95a6729152ab58afc9484912e98ca519408d256d31374e24e46912e9896a24dba66ca509588972c552c5)
(br 143
(br 140 (k 4 7 0x56d6910223d354cb74c12245d656bfa8729) (br 110 (k 6 13 0x4cd1aad1d4972dc5b982992d44af2ec4adaa18f24c912287454de72b11a695a8e51e8650d6f290b2ab5734ae864e4995e6daa513b9ca5335) (br 105 (k 7 15 0x5154b21b332770909aac57e4d5725d9527b1765497e4316256944b709d2e48d40a6a498a92dcb93d97c5f93a668eea3893589324dd534ad435dc932963fa8695d1e528911a235622a53a28e5bac5294d4995c99a4858a4ec95317262da4eac4c5c28bf17c9bbba5c54d554dd71589324ee824dd419ac545569ad992b4ee82a393b49a6a44e5331) (k 6 12 0xb731535282529629bb169a8a8d04a54d5379d93b4a6962969ba9452ac5294d6264cd45424b129a4ed0952a63414a53595afc588a5d0d2b949434a5554e5334ae6a294974c682b5))))
(br 73
(br 107 (k 6 10 0x2f6a5a1b732a4596965dd0d5b1ba8cc4c31d36ad8b733161515624c9526094a2a4994645d2333927d3b3b) (br 95 (br 185 (k 5 15 0x4eded652d4f232ad29ca124494b611cc44c9d588caa08e652d4d0d) (k 6 13 0x52c9494a58c4cd326223c9496a56b16b649efe4c48f4362652d6369d942de378105731533145aa8bfc6f4ac3a978b56d6213346b1651509add55ada0a6a62d3152a273b)) (k 7 13 0x256ca4a4d6ad5cc2d4a521add1bac5a197f34c77ab863d97021024ea1f439d94354d0d31ee69b15a8ca1e52d1943d368f15a5293370d8757c94a6662d2c2c65298e053518f7313b3b6e92e2d4ad3148d24e99ca63313)))
(br 52
(br 157 (br 154 (k 5 8 0xab2fc89d2d0f21eb92968aa42a1a4b3721ea5d1519) (br 82 (k 4 7 0x1ba46b5d2b1dd131335496e93aa2bf) (k 7 15 0x11970cbb165314453c8a6a72929e4bb44d022a4c549c2ee8250ed3592e8b9174810bb44d034dc78dd1e449cf21b97435cf281a381b97641315335bac420a66629d466952608da62a3489976374c125d6e35e8e99))) (k 5 9 0x94cad5b26cb3a631350c5f92e6ea3c56d198994b2ecd346656a1d14516568997247a836f))
(br 157 (br 38 (k 6 9 0xab46c62cdc2386d2c98abf17e6b16558a8252a6ad726a32c4c9a94a2046eac48d628b0a056f1ccb946e66294da77) (br 31 (k 4 7 0x5baa66546c731352dcca3985fac4a55ca3677) (br 24 (k 6 11 0x56d3708958a829a94ad71ae5f0f25d9026b1021654abf232a9a6e32c4c5c8ae234a5368bf1ccb946e661528c976812e58a77) (br 17 (k 6 10 0x4dcab46c8d85755b5c16f1b4d5372ad6252afd1309926a4bac45fa95724d48d504b12dc46a825896f37329432fe3677) (k 7 13 0x1acbb08635aa63f97737137a3b0699dcc55a6f5b1651743ca048da6eb7588a9a0a6a2ad4ad70ad63c54a4e5d2dca2cd5621e5271b4dd2b53526a632ca31d05020e68dccc39e2c6d15d4abf155a2a32a9890e0e6e4d4cb130ad4d502334ad588975289ba6ab1234a53689bb749b46cd712eb94c85b994aa8f25da04a197f1b2e58a26cbf15d6f1cc44d6a6997eb946e6677))))) (k 6 12 0x94d6c266bf31497a59698c89892f296ecac37656bfae69b094b754d25d3195b4c2e5625657d948ada56a5afc4091edd52c4c8c91a4b9a743))))))))
(br 135
(br 149
(k 6 15 0x16a60962449ac8322a49e3eb3af249d2f4ee62bf23c93a6e5b9316ea6c6fcc7564b7c1ada60c9993959cdb1e98a5e60dab47e76b30a32c4d24c53b948b540a3210297548dd2cc8f45532c524ecb)
(br 141
(k 6 11 0x2632d525655745f93324d474dd377b10e5f99a2fcd721d536d1ae54d7e2fd66b7036966913482aa46524082e962972cd524cb14126a9314995991213ea9b492d335826ec64989bad3)
(br 105 (k 4 5 0x9b136456a6bf2a71f1315f8bf26e3e565af3b) (br 157 (k 7 12 0x32c5a9835293360d522a58abf0ab1cb16a290e2fc95314bdb5cb3c1ac49f18f18b535f89d2ad2959927658cb53c9fdd8bf2cccbc1b34a794d9b9278f99649d7725d574dcab59d2c9497393a629bd64a29555cdae6597b4666f2f) (br 169 (k 4 6 0xa5c7d371895bd36d714d2ac8762d374f) (br 153 (br 151 (k 3 3 0x156d71aecb) (br 193 (k 4 6 0x16b53c9aa9ebdd2c4dcd759aaccb) (br 181 (k 4 10 0x2524c95643d9c4f18d8f27cc7) (k 6 15 0x9b9ae598875ed8e4fa6c53d379493243a9b4b2524ca9acb136a7a6eab0c721e96c5997cb2f665957bf17b27d36a595627d97b3167a5af6334a365957a70b331c9f4da9655e6ca2ade26d1f639578f)))) (k 5 7 0x4c7168fd1c05cb35fd2f77131a3aef672524c95727)))))))
(br 137
(br 105 (k 6 14 0x272aaa5b295849d514df93322f4e4f8a8aaaa5a377b1dc9fbb9459d87722f073709f9b9af671764db4645ace46d3359d4bc7c7c4a5836ea6327) (br 140 (k 6 12 0x2a49b2fc952649d11b4a552b31675b25a2a4914b8994b4a959b144ca529d9394d53a62b74cd2369a91ea29359b98ec1) (br 110 (k 7 12 0x999339bb129b13735e9a26ea32d4a6aaab6ac672c529a9492f9ca6f352b244ad29b89921d3b534c19cd444cd37625364e58aa8a6b4b1374be6a2245aa66a21665aa658b2d0b124499629374dc6c9c9374b535c1b2a29f3552d550d23e94b3926ea5a66aad653226b2d2b2abcdcacac2a9d2c4bcf6abd565327) (k 7 13 0x3fded97545350c58691e408c54b84b8da98b1493b2cca2048949cde3c8a93349b315072d18a4dac2a78c54d4a8c9e5a5854f4b6fa316e626789545975eed22ccbbaa7294ee9612bc1acc511af294ecc59bad4a2aa23157b8d9299395753d7749e965756d434add2f0e0b346a9a4eac4b5336fa4352729a9dd2ee65155152ed221a6333462952a8a6b4d0a593a6b294ee6e5b49b315514d54f26b3749e5abf))))
(br 147 (k 7 14 0xdd2fc9ba326eccc5f8b3afeaaa59374a5ba8ccec204c7435baa5a332b17e668996ea628ab4c25487488f63365a12b5998ab5a5a822d66e19755505372829bb5d5619ab335cc58c94b0fea3a5eab25ea5a6428b46c4e0caaca45dcedba162d76984e912529ba98ca42c5126ea2a871450d8863f906ab1666ea2a3751562ced7f1b) (br 149 (k 6 10 0x2974f4cc9cae6a59a7634c494cec31dbb15156a69194bd37b188cd1cc759d37ac8bf25d4b1ba992ad295369e4be631b) (br 151 (k 6 10 0x8aa962976da2a333b2968cccc968d72aaa0b7455afeda2a6f610e94a76bf26e5db5cb35b841b752d52d371159db062892d94afd8a5f4dd4b5755b4cd274ad8d7b3ae2c2d56331b) (br 141 (br 155 (k 6 11 0xb1264a3ad69d8c5c1ace4c4a3b073b5f93b66dec5fb4c66ad6c187731cb358a962ad7f970cda2aea2fecb19) (br 143 (k 6 10 0x28b3b4e5312774118b4b18a2fd6edd14152f2eb528e0eebf1f56e13ba9ac5aed32964a89d314dd5f99b19) (k 7 14 0x129232969978b232a5aaaa08cd96d6cbeaaaa08bf3365a8c8acb5cc7b595933676a5d3c6ba76b588b335934a5331ba66a5aa5cee8e63dfcad8cd5654ba7ddcb0aaa5055519b2d52e9f6f1534ef56cbade99829b553754b4667696a66bf12daaa32d73325554b9da7299a5ab3133b6af662b2e8f67))) (k 6 13 0x5a4b5bea5252ca598266c64b54d466d468b3b167a2aa218fa2afd314ec9b37696d308926cd769d4c54d379dc548c9195acbb52cc62c4d352d32374c752d37296c7b4e9a43869adc8735e7733))))))))
(br 91
(br 139
(br 105 (br 107 (k 6 13 0x8dac5354a46944430690cfe76359315597c5496a3a8f294a6a8893246d621dd42dd17557c4168c3b20ea6b5ac657888b16410b958a7a51a42af9d9ec9da668da2315) (k 7 12 0x88ccd1b4ec24f1b2ec8ba1a0c2e4d18a9312f846abd3b335096e8af4b89528d3d235072b0cd4245ccc45153366a12dd456564597615e48972b11747928d21336771f1163d93f4564e24c95c4499c7d9a2851f5c850a3f2b848335098f86eac48da39045c93a8dcce76bf)) (br 141 (k 7 14 0x1331ec4da664c89b609cc8309b398c62de9b418ef651ae262a29af335f86b51c2ae626ba8b334d89b4aea621e95a6d37318d749c9b41c445face9b89ba1cec1ad114d8ee9da2c0dd306e69b5f855a66bf2f927425063b8ada6ccd4272e1274eee6bfc5ace0ddcb8be3ba1e9ba1a4c4deca4de229d926bb) (k 6 10 0xa0b168cafe565319bc44b1a6e376631f55c37537465ae26edd294c14d88ca6f2f59e3f3b08312741e1dbaafa6e5a8c128e323445c942639aca3a6631cd64ea6c4cc6320ca38893328d429dafd572b)))
(br 135 (br 105 (k 5 8 0x2a6afa76d71a25893a2cc9f53552cd055b344f9629d264a92856691) (k 7 15 0x15366c476ac9f2b298dec4b16c6b15339b5c97aa62a7779b8bf4ed6ca3a5e4bce6ab0526be35b34a559a9e98b0651a5f2b12b2ac5298a688912c545669cc3ba7d673b28ea98f69d959318c535cbf398afa5ea9b34afa5e5fcc429cbfb9a3f3b2b6c797ba9a76d7598732945fa6d0614a6bacd1623e98a769b4989bb354f4c53b35d571b)) (br 141 (br 105 (k 5 9 0x12b0d158ab216aa15fb5c7d25c58a442a66625c9da28c5acc62d6698a9d22cd) (br 93 (k 5 8 0x5aa33591ac54ab287133515376ba5652cbc50926b1) (br 89 (k 7 14 0x9d4ec49d7e47e769b1f423f2723f3b5f98ea52321dc331065e358a9244a10fea55f89dafc9b4a92d284dd58b5c8fa8eaf93b9b860a34c523242a54a527496aa4b199937504b14671a06946b04d1aa4b1a298e18bafafcab46522cd) (k 7 15 0xd72bec19569b1314d9ec29d9a689ae2be4bac46e92e55b34bf4d9cc35e665094e638afa6e5597f334d90c51d3b256734dd8caf8de4ad5611a4e92240afccd344d71716b57ec8aeaac99a9b39d4c9583756a4892e4eac48ca3ecd4d98c528a7668636b89514a60922cd0875c6a61dafd36830d71229b418e68b17e488cd2c4cba7e54d7362e4ec1a8e9d85f0fef6bf47d3693)))) (k 6 9 0x1ec5fa329b4ec54d3f1ed83998d71aeaf18bbd91539a72cd9db4c869ba8c8af69a9f2b25e95a329d9a6bb))))
(br 137
(br 139 (k 7 15 0x1424da7695a348b08f4a51abb2aa5151a5d1769d14d5653521d42aa88fabe9fa62b2da4b4d2d55a293535ec2534974c652d328ab1945a585151ad39c850d36664e89ca8450d159b3713ab526a2ab2923d532ab379c850a6cbb24c98d7cc52c36d4d66654e4edd) (br 151 (k 6 10 0x2e7454d49d11b7d306caa6a5151b4cebf6d1665d8b35f8b322d1b4d52e265432d1769693a51ad462a4e9ab744b6bebda6b37) (br 157 (br 73 (k 5 8 0x46c652366f1e494a364d53abf09d5f9766b99aa113ab52c294a36dd) (k 7 14 0x4b4d34dc2767eaba0e9bddca2a5259e364ea0f8f20e2344d174dd44933bd8bb5ad7c3352d698c5334bb5096a4ddba4ea7c2cd7e27e96abed725d571cda69b844b4c972853e570a317ed3bb8a755d07c7abe14ed326cb53753e6313f699761dc5725ca2d5d3741c2657659b5cf66f17e4b48d53895afcd72d4dd5d916152d13154627ed729d7709d9fd9ca2d5da687)) (k 7 13 0x973524b6fabf25a43932a12be31a524cad443ace4b9ae83b744fd272edba5096a374a12d4bb15246c962ccd73d8d731b4ebe4a45094e688d7698a1598a1499775fcd84eb744d946b52364eb4f1e176dd2849715b29cd7698b5285362d4a1499775fbb8b50d14d9162b6b329cd769926508d324c9d5ad7ed69f))))
(br 141
(br 105 (k 7 11 0x2fcbdcdc4dcf637c7c26d3e26d562fc9b4ae2f3109b29e62870574a99fa6e8a3756a2349d375232714713f374d84fd9d4e136ab1424da7d6626293aad1795a3ecd13760ccd59c879d95b4fd0f4dcb3a6f3b1332d5a3475593f276bbcdc66ac3474f8b9ced2943c5cea693a7e9dcc56722a505bb611ba66cde2ed7) (br 93 (k 4 6 0xa926cab12724d335fa1c2a65e8b8a955a6ed7) (br 85 (br 63 (k 4 7 0x1757e9b2d4d131c4398e91) (br 84 (k 3 5 0x59afcb516d59b34c1) (k 6 15 0x33409a93adacc9e4b6d6499a8b394a59a26e87a5acd6b96a2cd8229244b749d3057e9b13629d2224e94a44d12d5ae166479242927259565291e59a8d))) (k 6 10 0x8727639afc6e96a87a6e10c735fc5c50a7c338ee539ae49c91264d7978cd35c912b8c64facc2a527668a728e43afc49d3b5fc5d3693))))
(br 105 (br 143 (k 6 15 0x336524c69a4cd4d3315e04b49b5c4497749d3763d473d86b9ed9937a6cbdabf0649cafa58af49d8f1bece284a726d9b3b17641e962969b9da624889b668c1cedaf17) (br 131 (k 6 14 0x5854535c318d759acec7a4e4c52795ab62623cd1e96c1895cc56d514539772756cd7af9454c498b5ea6ab131a9a4c4e96559d6d4949bada92d159a28acd2a6a2d34c5224bf989394cdaf17) (k 7 11 0x26ca72fca2cdd3135c439314a537ac855cdca735d9a337073b2629dcac27d9a98a763992208735a84c534656334a6a2b3154d3b296a285352d3b5159a9f1425d86b6898a1f8c537cad3609ba9a6f3109d98d152727695abd7e26f7b26f6b1a250aac1daec9b9564dd773328a59d569bcedaf17))) (br 93 (k 6 9 0x4dc57a96ab57c2494256d61af8a99b8d741d379da97171274ee2ea7cac4dd4b8ba5e21caf52d2f9da571f) (k 7 15 0x26d4f09b23527509521ad27455a218ca34794ecd2d4c12664895e31afcc719a988cd31ce6319470f1562757e2ae5a9b89f54cafa62ab35c529af2f2e6ada633b87843d9a17f074daad471bd2f9592f51c63a4e3eb3)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, true), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
