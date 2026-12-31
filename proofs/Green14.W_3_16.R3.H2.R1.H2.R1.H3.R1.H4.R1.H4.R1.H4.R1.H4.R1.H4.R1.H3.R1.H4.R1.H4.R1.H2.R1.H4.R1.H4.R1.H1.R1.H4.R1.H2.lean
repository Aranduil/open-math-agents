import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 1), (80, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 1), (80, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 1), (80, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 1), (80, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0x420040010000000000000000000000000, 0x209ffb2402082000000000000000000000) ∧
    ClosedState 115 238 (0x420040000000080000000000000000000, 0x209ffb2412482000000000000000000000) ∧
    ClosedState 115 238 (0x420040000000000000000000000000000, 0x209ffb2412482080000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 111
(br 145
(br 95 (k 6 12 0x1425787ea74a9294af5da1c294a143b2c63a52a31465d9624395c8a8c74a51b589ec23a57c7e8a2bea686899d15294364e1428728c57a3a0e93) (k 7 14 0xa9916819ec4e9629f107578ee9304141cfa4189d24d12bb13e2ed1241a8cc7152275152c55e4993e638a5424af5da8414a54a857663946952d44a56254927454b124e83a4d5e26e8dac529454894f8af21c54a4c43a12635d8c2ac58ed117a2ec892754a4a51f2962626e52aee12116bb274a3284a526a8fa06b5439291075da2a4ea7c2a4fd4e9ed5ecb))
(br 151
(br 79
(k 6 11 0x93a244dd5e5a93746d625db444ea6e832544e8fe0fe775d926cb07f5d90e46d62a10c122626848511f43b2a50e24cd3488698fe7e8833d13a772254aa7)
(br 55
(k 6 15 0x274b114a3faec930a6c74cd4c53ba490db692789afc44d4241a8cd31124dd6222576d108b5f9469513a399622757655c7751d2625546dd0a1448fecb)
(br 61
(k 7 14 0x11957a75291fcb122c93087588fe49b449512715c775885749afc2a4472d53a3f926cb34c47ccb99906499336ac5b26e4093ba33b866a773324c39c4c4e28d7311b4367b13253339f8731fb1328d16081a89c43297ea91fea65cd6122606a7)
(br 155
(k 0 0 0x0)
(br 43
(k 7 12 0x1763e8ce5f92c5197e3f97633147519065d9a76b0fe69d4c4667a5da528f85da05331a69d436ae21b573b8ce4351b23240a1aaf1cc2535150ce28c9fb132527ee2d4e62e8e1faa7344cb34c53abe4e93)
(br 37 (k 6 12 0x17e419a26e996772bc8689932cca408713049939a9c2051f5397629da66714e8f9769985497665c4c534cd0315268b4c42294a92fcd13763a29cbb34d6287) (br 31 (k 6 10 0x37420465538cc53a3e5f9625ddac338e6a2cec44d274868a44cafb7945398cb2fcdd0ca6ea9e522728ca933351c44d4e659ba5fca439a2657aee1a29c94c9e3693) (br 25 (k 5 9 0x9d0a55faec989ba52a9c2f8fe2fcdd4395e49c6e13abf28cee2bcd3338bf4643b2046e9954e93) (br 19 (k 6 11 0xa317632da75323f3b196278fe69946274bb49c43d1d7e5784eafcaba8cee0eebb2bcce1cc466528fa66abe6c389fa698fa6694a2f33ec5d1d4e93) (br 13 (k 6 12 0x264be358b64182e16c83178c127a9c20465539a65d99c28d22669dc6596152c8ca371f176b1448a7254cb19cda28cbb32dba87) (br 73 (br 83 (k 6 10 0x232730ec650e6329d444a04488fa2fd3d19d5e6691434d2739a36328c13748a3745a375031d146b1) (k 6 15 0x2957e3e9124185893a8cafcd3264b52a52a2eca36e9423755b65a1c4e9761a4456584ed5d467708949d5e67)) (k 5 11 0xa920c731acd332caf2fcbb14e5f976659a7530a756c6b4cf368f8cf3b))))))))))))
(br 79
(br 157
(k 6 11 0x20ea2a6e9490244d332858ea71274866e4dd07a9a5263ac44f521a28dd32cd19489ea9ea683a4c999265894e529825ea24449ba4a9629d)
(br 163
(k 5 13 0x869a24e529454fd40e928c916a8c7441d37456a250cc46597a24d432726e8197b09)
(br 187 (br 169 (k 4 7 0x29d6f31d6726681cdc4ed3d07) (k 6 15 0x9d29c1f4a521d764593629c9d418a7698e68192c5893f46d431cca35d898d950399ecc1cca35d93a34d035887353a679b176998cb40ea2292a72ed03458926313a32d4e7b)) (br 193 (k 5 14 0x21289cdd1b41c8d8998c651aecb12755b9bb0e595731a649906af2f64e2449b5394963a0f5f) (br 199 (k 6 11 0x4cc83d0cd340c4fe52b7ab6a8a679b27a8aadead9033f8cb53ecc4c51564d3f9388f53a0e9335e83aa24598c5391d46e0f53) (br 205 (k 6 10 0x31d6724257cdd072264dc9d46d6f31e2a5248b17a4940e5222a90cdcb9c9d03a889326ecbabcbd15fab40e675f) (br 211 (k 5 9 0x13334d031624e8feb787326d4e7b13db2a3bb31932848b9394e83a4c89a0699a7e2be6e4760f53) (br 217 (k 5 9 0x9bd4493a8649e269bcf44997a57c542736731ecb3340c8aa1a90a3a8da7a5da6753) (k 7 15 0x999a6bd284af32d49093d6d9789e0503162b793a49cfe4cc83539ec9994e8db0e266ada2b730fb652bcbd32e4e83a0693252998cb249274dd3340d07a88c749c7b4598c89adea7a6663933b38bd32d0309d99976af9b91d46e0f5313ab78fe538c9a672729d074993f6bd0717a819248b3198731d6f59c819973741ea7bf)))))))))
(br 157
(br 73 (k 6 11 0x4746eac44cece8f93d69d6747d4eab93347e0f5328e9ea421963f4512a509ba9d0ee9388ca3ea759d278e8a749eca51ca749d6227aa719ea729) (br 55 (k 5 9 0x5f98eb117e890a15797a3f9165198e9d0d234ca331d6287) (br 49 (k 7 14 0x40c294cd539a229d36639a65f839a9cd328cc745997771135cca3538fe49e675f03f97fa34fcc751b061fcbf32ec6476666988ca2aa74dcd381d1c58ac22247f2c65247d331ac891fc69a289fa7aaba0ea74cd1fa998e87) (br 37 (k 6 12 0x7332cd32c43984e9033360c3993a40c4d4e09d2d4eea74d9a61dca71fd961cd7e1ba399a243ccd8e7b) (br 31 (k 5 7 0x1291947331d451a494881a2a6e5153732cca2c47f3998e7b) (br 25 (k 6 14 0x81876518e663a9c50a740e6a722ca331cbf158c72d4734d996939a7772c6518a6999a681d1c465614e95b44d2147ea61968ec64d13765251d3347c7fa298e87) (br 19 (k 6 10 0x11514e8fa2a2553a63c742247f94a3e2bc5f26ca323283936731154de068989b1fcc1399954e28d8e204b0904612853a7b) (k 7 13 0x2954e459031cd5e6397e2b0ba205125a98e39a6c99c9c33b4c31cfe31e6631cd332eb627e63ccc8ea435327ea991611c4c274ee1d98e45a8d4f5f24eb193f31d46998a623a8aa9e0669d1c245314eac2344bf13abd596522068c8ff295144aa763a6393356c41e3aa70af21996458a71fa98fd34c5fa04a91bb2927451b1d6223f5331c4ed14d287))))))))
(br 155 (k 0 0 0x0) (br 163 (br 61 (k 5 8 0x839cd8b14e83a6d271194366241d1b8e8b166a1234e4e87) (br 55 (k 5 6 0x41d270cd426a62f4a928e3a2547eb44a13756287) (k 7 13 0x13347d1520e8f903b5c7447c85cdb0a5497eb121a84a368fd4c25286cc4cd426a63355334898c7d1b4cc9ca3e98c1d278e91f4cd1b49d0758a4c31d6247d0720683dae3a2668fa4e83c745263694ac5263f1a699a060d8d3a998b53d274995c2368fa671d2c54e2b91d939318392729509334bf54c8fa068da4e99c744497a549465a99a6923693a1266ac50e63))) (k 7 13 0x13365d8f5fd6f1a64dc7c09ea2aa798cfe268dade44e9f871294e6264a63e46c94c7d1343889d7d4f670a13750247a1a4d48eab33340d3f22a8fc4d0e4cc4263e8aa1b3f50d030e22aa3e7ec4caf5711598a1a13b318fa362729ed0d4b47e3b07)))))))
(br 99
(br 139
(k 6 13 0x23a4faecd90d35893ea30bb4f4a99a7159891f2ee322ed1f56d2323ea8cd53790869c54bb4f6726cc1c544bd5d85dc65218f91d539514e56214aa1375b2fd1225794a5191518d36c12431b)
(br 67
(k 6 13 0xbb0b322691a746b1d63e1ba69a7475948a16c84ec8cdd2cca527d7610ab95553d34562fd1b2589769b84faedfaa314669889c7ea6bb850a74d9102bb1425fac68e1367ea747f4a4d9242bb2c6471b)
(br 145 (br 79 (k 5 10 0x5893a3397647946fd26e5da7e3d91e51ce46c8652f51d295312e5762ee3f071425e9b31b) (br 43 (k 5 8 0x28d1b177071775720f4920ed947c16727424bf6c95e41e3e7b) (br 37 (k 6 11 0x3f4c134d7c4e9336508dd7d771d182b10bb8e9622723a3f2665dddcad927b7a0e9f8c146d07999078f8d91faee7b) (k 7 14 0xa33047e9828d91b3f4c134d7c4e9462723660d1c41d3a6c9777713a6c9775311b2fd768fa2a3089d3fc7428e0e7ea3660ac420f5f588b926d3a15e5fc9d3f6c8fd41e3e2c4d92751fa39073f51bbb9eca7a3e41ede5f8a33051ba39072eeee4cd0747c47a3f475dcf63322a15e7b6c88b265763f)))) (br 157 (br 55 (k 5 7 0x49c2e4b1344f6fd1153653d4ccf7070f62854ac1) (br 49 (k 5 9 0x41ca324e0fe9f09c53ab68fd7d7783871545212c4d17e891375827b) (k 7 15 0x9b2e50639c1ca32522c68e939313449990651a7c5cd5358cfe21ab68fd7c93a67778390d273193758214f1923258acca393a58ae490b74d17e9ec9388fa6c7f4643d8e727608b17e8731b25894eb3838fc172831ce0e6983996699c1c69966589a2fd2329892a6eaae8fb04f64b))) (k 7 14 0x2ec9b318f76320c3191f4fcf6a334c9cccc47d134754f8d91f44dfa9c8fd4e66e13652d3d314760f53146237634cca334cc64ccd3258c147cfd46c4dc1ea78f2366994699933a791b8f8832ed7328e0e29e89bf53946c2be662bd0707a9e0c8d9fa938735cca354e0f771534cc4dc4cd38d946142a5375fa1cd1328d8347)))))
(br 105
(br 131 (br 139 (k 5 10 0x1155453d1264763e65a9cd9153409313354e659a24ea1a5c9b2af) (br 151 (br 61 (k 2 3 0x127474cd) (k 6 15 0x19d5e6ca9cd132cb328ca79fc8f10d5da66a994e589276ca1c434b9438fc659663650e4b0cda1e4e570539733f59e4e59e9e93)) (k 6 12 0x4c52b46c66aa31d153594b15656b5c84f45721cbe47f26a8d4e625451f51e3a2a73153d59afa4d27))) (br 139 (k 6 13 0x2957654b2c9b113295399ea425ca1a8c8a896a54b2e62a709cd14a524512ac93f8c91513a5da3e8ab2e624d91f455a229cd113a6cb2e1a45572af) (k 7 13 0x9f24e5eaba3c97a8eaba071b0939793b2a53ecb2c432d3e4991e2ecb11311f50e93b2c9393e0a999b650e3f9675dacc2525d962891ecb343aaeb90b94ca6265946232449725107f598da409f4a9438892953149a9e5eaf1960e26592c2597d531973b24c579793b44c65d1c572369b1fa8d936a71dc8dc9d3e1fa9f14f5355c931724aeae32ca314a9353cbd5f1f)))
(br 101
(br 131 (k 7 13 0x5853743577394851546c48c93438bb29f1ebbad697a7639c9c4dd7651a36a50f6979278f9278a92f5d93b54d2f1ecfe37893a2abb2629d4fae447493cbd0e1dc4551f9dd4cf647d7b52d2724f2f2ed3e21cd92ed1f9188727e2eaf) (br 95 (br 139 (k 5 8 0x11310e2e54645d5c539b28fa2aaf2a2a39b28a95f272a24663e8a9b30327268a431b) (k 7 13 0x2668d99d0e9f5ad3b10ea6c8c5393e3fa464987f3d87f40d1b43cbc4c535919355ed6754d032a65f572469d926ab93346d5797d3c8aa365bd5746e5f470fe99ab6918d948cf648d7ba394348c4b9d91d44c5095252c8c91ac73b319314541390ea12946089e6ca9d261eca54c4c116d4557649c8c91ddc4557615a365c9162dd1c29d16819b25dcbc45ced3f27)) (br 87 (br 139 (k 6 11 0x14352d3549ca93f45485293ea99eaec9d08cbf491c9cae5450e1764f49d6d4fb642251d689034be322a66290c7c98a6a54a4e5c93b15) (br 147 (k 6 13 0x19b14e4e977535b27b2ee8ea5e3f89d365153dc8c0fe53acc4f14e8b1dcf65dd4d50e5e91cec08e54a5ebb1fd3b2751f32854a746c9fcb0aef1f3d8d9b6a2a9f) (k 7 13 0xe289538ab9fc89cd498c650f2f13352d0e538a9a265991681a9c4e9dc3fa1e5e7b0a9a8a94a1e3f231335ec91a76877eac20fe8ca1e5e9f1833fa6a60c7b54dfa549771fa90ad68ad8d4b9d8d14f44a5fa9f918b7aae819fd434d43daa65f37))) (br 139 (k 5 10 0x939465da8e6ca3f1324e8723ea98bb40d1f97a9429cbb5291f8984564ebb364a74391f455729f) (k 7 12 0x13346c2e51dbb96146ec621291bf5352a6269dcdc52a629da262ec9d5c8ff471851f70e40d335351b338a34ecb93fa1ca691340d4763ec242636664bd5b47b16689d1eee586772707d89a629da122ed035288f10e8fcec4cd163b87d16d66818fe66d0f2f0a90fe5e27a3e478ce930b324d2f4ed4a13a97a9626848b343a7e4ea7)))))
(br 89
(br 95 (k 7 12 0xaf22cbb2a47f25e4f8cd4bc2bc7e8e25f093351db38979ec4291e931769f0b13d91f2393c6c53d4749e3739049cbc9f4ee4e2b84f99c4715e8e23d29434eec128a21c6f49e36948b12ed3e252c1c9d6b4994559d1b4a64625f675dea6fd1764bc9fa3a8c51ede2673b4746cabea61b2955261a49e3707) (k 7 14 0x9f1421cc8b24c871217ecdca94c8774285724d8247cbc2e47723e5e4998226e438ee93887a9bf484aeea9c6c59c870ac777ea323fcbd3f1f0d923d1f4fd0e49886a6e879790d46c86a5f27142b94f886a4c9f57c1c97a36478c1a38995788f1fc9f8fa0e3189941d1b3f4a34c50ea7))
(br 87
(br 90 (k 0 0 0x0) (br 93 (k 7 14 0x173171425c9191fd4e548930ac8747cbc5156926f5314e872d29f22e93a4d1224cbe484b128a9bb44bf23e8bae42e4854f91ea1918872a4a71748f48c97a4e9f24d176e84fa84b152bf4869ba4dc81434435424497e6ecbcde22e6f1f8dd45c9691842a8493a2e9b4f88937526c112f49a2e1272f12750e6e86c8d3f07) (k 7 15 0x2448541c99a26ab8ce83a4e28d4e7b0a74cd273da2c44d2b9788fa1a4db04fd53ace3048f93899a3e47f4f314bc8fc752783a4c146a714f57214773da3e938299ee0e258409724ea1b0721ac149cecb3aae93a0e252fd30493c1d2613f28d2b1de5f5759caf231264ec5348c47a4e0e17a937e9168713a434609fa51a9c9d9e897c6460a0f314863e41ca36ca2b17)))
(br 95
(br 131 (k 7 13 0x9da5f330f64ee666c9cc4f50d21b3398adeab93355e768ea4c4ce7697a462749f4bd2349c9c4f5218e99a1396c9632393c6c45e62978b9435619d9154356f46e3a1ed9aa322e13f4745d1f4f52b4be3a5850d5be620c64fc8d6b4be4e45d2f21d9abb) (br 96 (k 7 12 0x1527ea9d1739c4ca2a667e9b2818931ed23270939626d1748548c74869a4869fa4a54509f6ca0649a2f0d4a91f40c692e9172629f2a4a142a6ca287319ca3479218d89dcf531948a1143395a561465214a61aa528a47ec26c6aa22a8fa3d1b8c840d4e89ccd652ee1acd) (br 126 (k 7 12 0x4bd4f56c458f64bd0e21e9f771091ee5ea7d9c22c3ba4c7b97d5c1ec892965ea71138d889a471b1135ddbc91ccd5797d1c39873498934bcfe24e0614a5cd1ca751cfc1dd2b3d94abba7e4fd3e46539267214a65e1b31914258ce55913b214a6472711989a4e8ea3647d7317) (br 81 (br 143 (k 4 9 0x27d4745ca9a7a269dcbc9b) (k 6 15 0x1b25dcbccdaca8d854e2c4fda322c9f8ca6aa1953132674f97d1c364bb1ee5f7709b9daee1cc5f0e67b081c4e6a8ca4e5ea71399ea36908bba893946e8e8a9b317)) (br 141 (br 61 (k 5 10 0x424cd13f132332f19b29b4358e8ec1ad697929364b191c9c89a4f1f) (k 7 15 0x43a2e9b1fca912327e8e143191fca926d0e47445cbc6f0da9f939218ba1460e4eb5a4623ca997a2e3f13fa38a99786d176a545442c8e4e2ba2e4908593a3e8b94c8b97449d3e97a466722e1613454a4a91d5892745d3e854988ba3d1671)) (k 4 7 0x8bc9c6b117499cc6722cbb))))))
(br 83 (k 6 13 0x23e4e39ad62d69923ca34391f258af2f2670725f5318c89a4e225271b5154c89b295821cd1e18d3383a7c23cbd40d1f8e87312c81a1e5e4f8bd3651f4bd1b23ea717) (br 131 (k 6 13 0x11d56526b949ccd1625ce3a2e5a71fd1b4345ca3d1f9191d8b9274ce5e8707d23d4223691a2f394f4a497b3717ba3e3d1f4be3a17b3727561436622e47324cb68ca4e9728d97b230ca5ecbe4e9f) (br 143 (k 6 15 0x11349dba368b9918b9d7ada5297afd12f91ab6a6ac29f8da99454295faa312989a4f1b1192551b4d9bac1) (k 4 8 0x13156d215451522a98a33031366eaf4d9)))))))))))
  · exact (br 82
(br 105
(br 108 (k 5 10 0xd1464952248fa2e232814a55e5998ecb1625496a59a8c639528f162fd) (br 84 (k 4 9 0x17e8bc6c8f37ccb11f45596af2d4659bebb) (br 104 (k 6 9 0x15a5996a7f0cb5f96a57a4c9390e28c915f90d57a248494320cb3518969664dca48146dbe23f294255ab1) (k 6 15 0x204a751c872ecaf146bf49c44863ab4891fa953750d9486eca50d1e682a490d3744ea1a5a8f244cc6724e5491e4899084aca4a4c6cc784ac46e88d91e2ea24dd84a444498f19))))
(br 111
(br 104 (k 6 12 0x9b58d25592a50913b524af2ccb1a08f648ca44ecaf32e521fc1e85ab12be9231ccb2be13150919493b2beb2a49530122a6595e548f64891a89) (br 99 (k 5 9 0xbb1d6125a94ea1142b1162c11479aada93abf01) (br 107 (k 4 7 0x1622048f8a89214ead4f50143652c1) (k 6 15 0x28490a72034c555a93948ea565394a6020e24d8fe7920ca153b04a910154a1250a2a60926af04ba4d5a4794e4aac450accb5152142791a5292a582bb))))
(br 107
(br 128 (k 5 10 0x2fc22caf2b853c9d6d8697263b044598e8f286214c78ca6aa32365194e49d8e1ad5ecb) (br 108 (k 6 15 0xa1a324663697a4e465278391e285fab911ea720e5184653ad4af09b486f22092726da28c83d9371b23d424b4fd5cb0440d2725d725395ecb07b32c9b3187d2554626e46c7) (br 138 (k 6 11 0x12d5853994a3647b0452d1ba493f49e7649e5a2b48f46cc181942b90b9305464d8a326e069392ebf14689b1c28d726394e57982cb) (k 7 15 0x45ab63fb0489b1c9122449ae5210a35c8b9225a260a42b116290a74584f61fe820f6b908c3dab4af2fccb4990240c9332cc7539031fca36bca7449221825a97f4315a8dc9d3526d6224e58cbc8946da329))))
(br 95 (k 7 15 0x2c46b404a7464fd14e80a6c9d202a320e51aec63a062a49d40493a081c64e9aa322aae489424808825c8faa98a840972bb2a454c0493b68a131cc15384bc9d6331cf6cb1615360224e838c67324e972329a91a31a8c9b498a3245274489731d62d1) (br 93 (k 7 14 0x2054ea084da83452336d2bc91c9e0e6722e83a148fa12a30d9838d92a501b688ca1aa12048cae4a9a085cc5d078a88bc0509102d953b2c538ba2bd4745d1f65824e9199d72d983946dd067175fa54d734cd1323323659634cd238386b3749523546c7053d155346d42174fd5c96d1425cd051510a40a9d96c1) (br 89 (k 4 7 0x10a6741c33a0e9d40c83a8c4ea1aaf) (br 87 (k 6 12 0x569ec8c9522327e9534110263db47b6c880aa5093653a4051f0a91c4f69d15d1211ac74a49d8ab2cb5) (br 99 (br 81 (k 4 6 0x4e8e27eae4ad1fa479a2b1) (br 101 (k 5 8 0x31a4648d335cb648cc047ea74ad266304a142626a7) (k 7 13 0x23d1b0fe569154d94c6093b9c9fa137478dc4c4ee724e48544e3626d2314e0f330a78d87f29e0e364a74d98c999073f6a611845537532991f4b549899138b9139d9ac20233b048f29d3626ca79c8b1a469b2c60e136a77e9cc4d91f16c8fc6c588fe4ed8c2b4853c96a2b52e2de0c364853c8b66edccc624ec14e46cbf48faa7071b3633991b3f50715a83c7e46344ad4e493a470746e667b))) (k 6 12 0x2e48daa43f57250d7554a068dc5c3651f5ccdc80ab68da7a818a98fcbc5c9414553b8fc9c6ca2a147872668d99d271b2975cc1c9994625ca34987b44ab4117330dd1b40c6f16d82a7)))))))))
(br 105 (br 73 (k 4 8 0x254ad098ada84b5d5abf2d4bb) (br 154 (k 4 10 0x1530ad625756fa727eca49d31c424fd6895b1b) (br 163 (k 5 11 0x97a86519be7eca46bd4c56a74c7089e056d245274251dbe8ad4077e15b095b54f44ecf1b) (k 7 13 0x1311e4892a4d94248d8d7c192747f363190d31e76bb85f1af830bf94a1b3b18e5e37cada98a323f8324e8fe6c2fb072f1af5313e3c8d8ad3f4df25f1bc792c6f8d7c191f3d8c63745f15e6be0c7b18e5e2865996a5f9fb29434c79d8d747509a991f06c6be0c6b8f684b072f21353139433f4df23b1b23f531b284cbc977d)))) (br 99 (k 7 13 0x73236832ec5691e518712b5826f89183d4457923204fe4720e519828d9543f98c57883409071071b37c7b2ee4620d239d9238b97f37c89c6cbba3c9c84841946d7245134263615ab94267213ab9172af2460e35d31424916fcd412ad129cbf23e50ab6128e8a7898955789529c8fa5a83ab572fd) (br 111 (k 6 13 0x99cdd270958e9fa56c24519264aabc48e5247aa68712a9b1532774712a934d92226c9557b0426da2b50a95793684982bb24e4a5271fd2654d1b4d8948fe9315aa326da2136d15ab5c9d) (br 93 (k 4 7 0x2e5fa4c90751b44c121257972d9) (k 7 15 0x489372713d7e973094ec2163697a0ed12b44d8e2c112e8d93646cfe4d47f212ad519294e449d0c244e72724e971b24d906498934b9fc4b4d94dc6c204d924ce224cfea36088f28c86ac29e92a80902c15a9072648f24c40d3b4bab448c56a5a26cd497a3729364e2318933fa8d7218c1b248c9ce6bd8b69340c5bce62dc6c81a6d7ed7115838732042712cc1c8c4492a42a4d825a8204fea341d72af1b2b3))))))
  · exact (br 76
(br 88
(br 99 (k 7 13 0x34cfd292d11fb293645c95b091af010d33d8c64a4a4ce425253855bd2da3860a0e4b0a895304d76cc5ca13a151c6f9ae3fa1cde37c689ec25272151bd2d9acec47d0e37cae3d96d3450d288ad129074e4fd2722e5fa3bc28d94a5094e42504a7bb787ea9b5126a7ea7f2130529365399682e673274d603230c1c1a76404c1a38d948501b5921544d94e5019a95146cc1365394064717) (br 111 (k 7 15 0x404474d744d091a259996a619a59c263651c55245099493a9316a6099a688d1166bb2d4c1948cd9b93b2f19a60824e3ad135cb530652334d72d4c19b93b3b26e47ad28da429ca52849ba599225a8d1374ad6698323) (br 105 (k 6 10 0x12f0939c95a2e49d9786ccbe36d703f652b92765e93abc25d35978b353c7c6b849ae51f3668e14ba3a3eb93649d97c1c80a8e1619cd1d1f0a78fc85015c921406362e4774f4dd2b53b17) (k 7 15 0x1a2af11766c1cc1212d90733d9355191e4992f28d5e4d8af91e872466f14683a4c9aa4e46cbc41f02b68828ec5d76285015a9224bc908bb2bc8580c8cb5a471711d244da2a90a9360917504a9ac2a0a6e8693b514e4c115b092129c92260d1d9a09731cbc8745c29ca39c9a34712e5d95e489468da5f2921a9a93b015cb5cb3))))
(br 139
(br 105 (k 5 9 0x11514e8f9229ec64a9344274c72e4d18fc8431c95579525d96ad9) (k 7 15 0x8f1bca91d60249a3e4e9b2972828a87f8093a6cb1c6087b54d1363a9c39a46899462027122a38c9c5393a80c6437aa59649abc232c132cc753972ad9a2908b531c51926af80850a5a7eb04b56cb5c5395e485016b880b5d820dea132d2d47d8e3059a1faa1254891352b843011a5b2bb))
(br 145 (br 111 (k 2 2 0x304d1) (br 99 (k 7 15 0x14f2bc3f9b24e890a1d762ec9617d1f32caf2bd4c1fcfda99bc578fd26ea6210be1f91e3f93f35d0753d1f1fcaea38fd1c47f3788f1fc5d8fe6f0ff8f51c404c6219b23f9763f0aa388fe4fc2f53d1f1fcc657df87f23d47cd8d93f49d2eeee69127808fd6c9014e8afcd901366ee7b1215d93b1d) (k 5 10 0x23e1dc7124e9ba3e839ec6f57b2c5d91eb31215d8cb2d497aecaf80857cdd1b275b24e652d7))) (br 151 (br 111 (k 5 12 0x9393a6b01424a935c2a596b52125ab4c499123fb44cd0c6238f63f952c1) (k 7 14 0xd930421d7230596a7071154a934c38a3240da68714e809b26f6599aaf0549ecd33455e4050e499722bd1b40c90922d32e54eb310944c576c99a32c4492ad3304cd57926464c1364cd83aec365a64187ea33294348f2747149849aeca334cd132ccd14e80ae4ad3196a1a260ca45cc0457a9cd93d86ca02bb29ccd142b52b50ed7)) (br 73 (k 6 12 0x1725695e66b5d1f41cb332c306524eb7c5d9ae37cbb35cae37cd7348df18268b5e3b470b52a4c12ec60a9cb36f8c12d4b32ed5e11f4cca75c95ed32ccd91becb838ad2bccd2edaf53) (k 7 15 0x569fb3f41c8f37d1f1a6599766592e538bb8f9be83d4c598df32ece2ed2725cd71fd1f37d162cd4266d04599a6658fd41e3e6f9ec2e6526f952849a31d1ae8f9be838cb34cd7406a634cd72e4c72ce8231e3a2e4d12b4cd2d416c775393a6ca3e5ab1caf2426c92268acc539ae4b84b8de71154a957b2c3f63e6bb4c34ca9659a26b99a6396a60b7cf73b))))))
(br 73
(br 88
(br 111
(br 169
(br 107 (k 5 10 0x25e96a53132d253cfeab92323151989a294a9696a131d41c4a65e9da0f21) (br 93 (k 4 11 0x1578994ab695e69a3a87425670d343a1347) (k 7 15 0x21d073887254abc9b123455395252998ada29d6755d1f41e7611e4e8cb310fd98ada954f529252d18e8afa7f8713a4792e68d5c9ca52a789afc3f55e4db744baae8390e4d91f41d155b54f46c989a31d5f9314ed1d29d6ad31a2479362b49b69966022a6ce2428894cd5a7315a8f53b341125f8cd0e55b43071374ad39a6ca95392e15b314ee0ec1)))
(br 157 (k 6 13 0x894e427a89ab5494044fd3356a3b315f9ba21c3715c578a9d3a5c84d1d276888eb45ae2b50137583291014a57e579466e9ae6996a9d) (br 145 (k 5 9 0xee8392f6f1315257e5a9826e93168ca4669771b) (br 175 (k 5 12 0x41d33425272671b4a423a90b0298a1365525039491d34d3a29c94c9e372f) (br 181 (k 6 12 0x9ca4f612136f2071b2cf290699fb7d1a767292aad448094f932a4dd948bf2ecdd304d1284cd8d8b39bb29276c32f) (br 193 (k 4 7 0x244cd2530935c49cd715b099493a49e372f) (br 199 (k 5 10 0x24f6126684dbc81ca493c6c344b52ec93b5c9394ed323a89afe5234d3a3351349e372f) (k 7 15 0x69a6a4064f1b1ae69a746ba4e2d6e249d09beca447d27b086ba3c9d426de425278d8699671f40e5347127b092db79278d927424d794f2c4e91d4251f4792744e37bf0871dc9729cd71af932a4dd9491d4e836c9d1d4ce362d3612131b4a68fb31278dac24c51349cd7949615bd29212a7a4e99c6e8fa7236b086be4ca93765220699ca56f23f6121293c6e8f9b))))))))
(br 107
(br 96 (k 6 13 0x4e5213645688ea3d2144a026cd84224dd504abce6a2a3a7a8093d6c8af40cd947d4c4c595335794495725f7b28d219c869245b30d29e979213664f29) (br 131 (k 6 9 0x2bc4325c7349c989b2bb21a909b25db4c47a1a1b32151ea6d122e4c53b49e2a50cd3a393b49db2b9) (br 86 (k 7 14 0x246451dcd155c69cbc8aade9fa42a59695ed2128e7224339ab8d14269a2ecd397d7c9cad26895f22ed34bd7284e84af91e57e5f8b2421fca36865ac0909225422fe765703893731294cd9c9a2848bb4e6526d) (k 7 12 0x1b2aba6a9391aaf2ec40cd3a3a469fa2e4352926ab92ee5e45c53e07470cd9fabaa8a9696cbec221289d1d2f1435cc8d0dab88f2745bd3fa1ae50da6961434204373f89d9aae445d2b5c9123bb4c46aee72a3))))
(br 95 (k 7 14 0x47497c2457d3312f9d95d7225331529434bd1b84ab44765ea3a7e8bbf42e50d4ccfd1ee624c64256886cc4adb6a4f0710d9391e424a1252b97e89118cb348d3b83b64236554352a34922c110a1fcbb2351b4793149d1d8388f09b84a831b040d0a8b98ae5fad1) (br 89 (k 0 0 0x0) (br 83 (k 4 7 0x1fa4bd1741d5a51c56c5d0751ae4b5) (br 87 (k 5 7 0xd126cdd365071b2c10718385cc1d0a4bc1ad7244c5d46d3) (k 6 15 0x17235832ae4e251b4c262b949c7b839177e9120b938c1dba20eb9245095682b8daad668ad15b075d9820b91dc892b62ed351a5c8f)))))))
(br 111
(br 78
(k 2 3 0xa94247d)
(br 157 (k 6 15 0x16b01345092723cb056f202a3d8412e6ba8e93afcb52bcb3688f2262bf11d1b48d5f95e5995ad1488bf2d4d724e3cb2e024c4ad136496095329) (br 145 (k 4 7 0x27a8aa3d1b2930d12721cd7c488b46aa729) (br 151 (k 6 12 0x1aed12a4c110e938c125ca92ecb329cd31dc6c939a624ed11e491404c19495c49c8d2bf295a5824494269896a0729688b354c3466a02488bf2d4dd2eccd50856ca437ce58273) (br 175 (k 5 8 0x425314552910360a131d13344ece53aae6ba0f53) (br 181 (k 5 7 0x28a86d05292ce66a3460c7423e3e25ca78da0f53) (br 193 (k 5 10 0xaf4728f1b127a3c34a086bb44a1304a9a9a06598ee8f) (br 199 (k 6 9 0x24e84c6d7d5bd0d4a46895284c748da0e1245734e1a1aed1424a1304a94788395a57b44bb136c1424e753) (k 7 12 0x101426362cd1e8696794d044c58284c743994f55cd71af072b88d8776755c68c1cd7378d14a501424d7a38698fe4db4509404a94750f53099c6d6f5848f4a50da096d252488f280a13352a4455a284b4cfda9e9c25cd741f4e41d572b8a94750e0b394a2ad1285392728aa52c12368ac045dc268f9b)))))))))
(br 107
(br 78 (k 4 8 0x7eca5152ca02b92bcd9) (br 134 (k 4 7 0x8ccf460a33292249134449c8d26d825199701) (k 7 15 0xd395b4069e9ca46c12ec80b2c6882fce523609424059a65a3c519238385e5691221d4da391d1a72f2ed3f40d2725e3051668c651348e525386325493ada9a85b2d146659f4dd142fd6c84ed2d568faaea9b41247891a283a4e49d8265c762a4b602b9)))
(br 95 (br 105 (k 6 14 0x1294243ba091d18459b09939892712e93c7ca72ed33456421a459288978f7091443f6528ac84c9cc462184a31452ab922e49d1e49d17659175188ec7d1549e0ed1236819a291) (k 7 13 0xa32248da1a47a8443472ac8322490d47cd2c12364ec2457839d1c971dd2745c8f8d88fa8e99a02b92668ac648bd6493ca58223f571dd4745d464bc9da3a93c7d4724f1583b443ba2e2528aa3ec12149d938afa8f6720f531de664a41d4c62a92ab917301424890be378aea15d87eae519405091faa13446d1dd2e5ec971dd072025dc5d46cb)) (br 93 (k 4 6 0x2e4d9142669826ca5caf) (br 89 (k 0 0 0x0) (br 87 (k 3 4 0xa368ad495) (br 83 (k 5 12 0x2824ee62908a21d8570cc6245ae4d9244cd2126c81fcbc6f47c8f6095acb) (k 6 15 0x2a71f56d6b4bd4745499a1e0eb92b4cd23e37a5e56855c9d46e3ea79b297d4d8f2a691a7637a5e8b11da79013665e2a454b4c9d8fc5d2e3bb2c11d53c9ba9c7d151454c6a73351d7251d5a8f)))))))))
(br 70
(br 82
(br 139
(k 7 15 0x139224a91828c8a9adaec9d29c4e479609531511915957a2479284a9658cb26c7f2c5826e9a2146af6b856abd770110127632448bb34d531f12a47e328098232c7d5a962688a11f495374d163858adaa116465ada519f4892429540463c6576345a6d9)
(br 145
(br 61 (k 5 8 0x65b5d1f10365abcb322a949a24059a65afc2b50d345626c93ac70c14252958a3e8a93adf) (br 49 (k 6 13 0x1628a8c2659364e9b2c70b163aec970c128d8e659a2bf18e3354665906284cd5db5c5490d609a2df) (br 43 (k 5 7 0xc732c5f92e63aec609a2df0c78aada95922d717e6b9966c97687) (br 37 (k 5 10 0xb331c4d9064598f571628f8d780db4659bf154ac910c7459662a57687) (br 31 (k 4 8 0x10ec7334d722443aec6bc04639a26096ad9) (k 7 15 0xa934448b64549a26ce24689ae5f9beb1203594a4549a26c8a1344d9c490d58901aca520f22a809b22a4d12856d246e22ec9d36501c4ab29486c4256248a325095268a026c884868e66393a391a25d1a2658bf25d762c47f2ec9d638c1345be106bb6b9bc5d89d2ed8e838bb275be6b85db1c68afd0735c4eb7d0e33))))))
(br 151
(br 61 (k 6 11 0x1012a5090a94a5096fafc5f91e59a0ed10a92c57ec1089808d62bd074e8af23c812850353b2c548af5893ad312958a3246d198093a53b5c0eeaf659a258982d9) (br 49 (k 4 7 0x7723c9729d072526cb5c32d7e345be405ae87) (br 43 (k 5 10 0x344c12fca732cbb12268b4cd7364659ae345a66c97687) (br 37 (k 5 8 0x32cb323ca741c5391e59afcd70cb86892364d3398cb4e91e87) (br 31 (k 6 12 0xbb37cd70a7224b18688334ca322d0235c9247e0c5f94e89a9e579af530af35e028f865d9c49949b36b1a66c9af3b0d947a369ba1a23d719489be4c59d9ca123ecdb5880c34699cc8fa99374367687) (br 25 (k 4 11 0x699fccb35c6b2246baeca7274d9142689b287) (br 19 (k 6 10 0x6bc051f17e6b94f293645f8836bd4c344071b249b3b26508a747d9b6b14e4e9b33b1ae5f9966899a508d13644e91eb1266808d3a3dc453a5729a98d13667687) (k 7 12 0x1cc3b2748f9966c924cd2844e9892a6026c90d2748f588bf35e535318235e022763e6c8d7167676fd9322c4911624e3e5232cb323c438cebf29d07106d7a984e89d0e91f36493671a26ce4c809b2a117653a3ecdb59bc9ba1a3465232cd7364df3b))))))))
(br 157 (br 55 (k 6 13 0xd1304cb1822bcd337c7722d9681197371be699075f9cd0d27458a32609a26cb1c34ce69ba1a6393a87) (br 49 (k 5 9 0x1fc9729cb318283946bf34ccb202225a260b7c83a3e5f901112d12a5be87) (br 43 (k 5 9 0x2fcd332c44b44d918e2c4d12bd666986098e6ba6eaf6594332d075f8912850941cd1305be7b) (br 37 (k 6 13 0xdf34cc735cbf14e6b85e29cbe83a3e3f97f5f0bf40a6e398d32cd8e868fc6f8d38f91f1aca75fddc6f8fe34d7f470d16587329c9d31dbe7ea0e87) (br 31 (k 5 10 0xa35f88b659a6814dc599a65f9cc659a70d10d345626c94ec72529ba1a3f4d932d8e87) (k 6 15 0x182df31cd335cbf18e31d624e8862feb6538df808fd37e666ca0e32cfd41e3f5f1ae838b317a7e5f8d38f8c7275bf771a641ccb5f8d1305016fd1c659a694a6e4ea1a2c49d3658e87)))))) (k 5 9 0xcb2cc68a026c99767152659b2490fe8f9be8b15268b3426d7e59996639b2a1)))))
(br 139 (k 6 14 0x35c9899a24f31486f2891ae5a9ba5458e5f8adb584dab507a38bf91851b5c9710d6b9baaf2fcc7608dd908c134cbf80ce4a90d12a922d9) (br 145 (br 61 (k 5 9 0x7f6b9b2bf28caf2cc46d0e6b9226695ec70a94a5a2509badf) (br 67 (k 5 11 0x5d96a68b5d272cd1f2bcbf15a2ae712b48f28dfa8db1c579ba31c9d46d295d8c72a546df) (k 7 13 0x1065db5d1f37cb30836ba1266922afb1c4dafc304af245be6c97e2bccd2458e11e56aec836b9bc305be578cd2bd8e5f82fa8c7726c830c736576359bdae271466f9164d9665d97e2fcbb15e48b1cd7378cc2458e4d95e5f84a5828395a47aec836b84bb349135caf2edbe4b050a8c7723c8326dae2458e5f8df36457b1cbf35cde57))) (br 67 (br 163 (k 7 15 0x63cc4d11aec0a632914e6f97e54c2493a12d90639ecbb2163631cdd3455a29cdd7ea0e34d3340dbe4b1522fe7235d814c65237cbf2a612809096c8539bafd1aead41c99a06df2580c345ae53966639a66f8dfe38d95fa5a54a03350d93457e6998e6f8e46f9ae5d98e6f) (k 6 8 0x37cd71ae6f9a643537544736b20e37cc7379371ccec838bf4b4a94046b9a76b97d4c31dbe569fa839532751b4de5f35)) (k 7 14 0x9b98edf1aead3f5071ae5794e5f8fd698d163a049c912549b2848df4dcd741d1fb59bcaf8d331c5f9a663efd024242bcfe3594e8fdacdfb30a36b9165994e2b57e698913358f470ad6997e63cd4698af28ca76b83352e5194ed7a391b4de6a2ecd9305093442cc8b28dbe5794e47976cd0ad5f99a9115e4790653b5cde34cb329cbf4d45fa0e539ae489bcc72f)))))
(br 67
(br 88
(br 111
(br 145 (k 6 11 0x11f39a524a5168dafccd15a9ca42949a2344f6c719aaf2629495a689ba6baec25aaf9c58e4e9fa3f952a3) (br 151 (k 5 10 0x3193117c97459293dafcdd11b449764a9bad311fa993a8db3434d272a652d1) (br 169 (k 5 10 0x458e63dafccd35c94a128eb4cc7063c7e3a81a0e8d8d33449731d9a6ba1347) (br 157 (k 5 8 0x24280a25392746b95a6e89aa5ca92b456aea9b68ca43d87717ca135d46c7) (k 5 15 0x4a942236bf3d9ba6899a6b9764dd8c399ae4d94c8fa8c8ecccd31a303)))))
(br 99 (br 141 (k 6 11 0x18d66899394264727127598e2459234ccf67f3f45cb4c2fd6651a6669a4634e035f1a7530429072734e0317) (br 126 (br 139 (k 2 2 0xd9272b9) (k 6 15 0x11f4fd3723aa32af1334c139a39b2a8d5d7ea7a6e579094a63e5b67f231a617256e14b6a56bd927aba7ebf91d7c1431d44d09a3d4c28f361a27b2b61ea8f0a2be5b3b)) (k 5 8 0x13534c426724c5092aa80873399a93945d3b58484a724ad5e4e2cc5322c349ec689165dd5cfead))) (br 105 (k 7 12 0x2fd5325c80b5c80c5c869724e8d95462e45ea62e4d146cd9a3c1c93a5e6b8974be2e579ed3b05fa15854b65e9d94e839218bbf49fa562aea78ef3b4ad1b57c96cbdae46d2f8388aa8e80ae49d4346cc6e2ea3) (k 7 15 0x3644d91d49da26e9b307106404d151d5f2d497a2e80ae5461729ca8c48d470746cfe15a631467f5d909404bb2d4d14db5c818fe4d96aa711eaf1a2a39b2b326a4d952284b93891e252b97e838cee0e46cbb26dae0da86c1c5cbf5a2bf))))
(br 151
(k 7 14 0x51b64449b22cd423452913a86a531911c539c55e4b93349e0ecb0b33351e659474f4d98392e2a4bb274d91a3335785ab64d18bb4c599760e28ca24318e2b912e818c6a1658cb3f48f14ea3a66b9244a9699a2bf19a0b2948f3275b535809225085d9a6bf33495548cb2bd0147da2df0fd465761a68c9fa96aecd9197295c922509a2177191c602d7)
(br 142
(k 6 12 0xdecb5d8c724ecb8a91b94a6631cbf29d073763eb924429d21455965c9ba6b98ea119aa9252518bf31ca93fa0ed1)
(br 160
(br 139
(k 6 10 0x4dd4c6320d0317657a8c5c92268b4c4d976b1886819474f51b3f5a62b4af2ed4621146418a3698cb3f6a640cd328f6634cfd018bf2ecd33183c6591f29d7e365a67b)
(br 169
(k 5 9 0x63b7c6fc1ca7a6e6fb2cfd0d32fcd78d8d734d9634cbb6f8d9839fb47)
(br 175
(k 5 11 0x8d95a659fac747ca71a70735c81b7c6f9fa83a3f3b)
(br 181 (k 5 10 0xcb37d073f46994641ca332d3959a0640ece668b340d4347) (br 187 (k 5 12 0x5dc6d5749cad29d1f2fcdf23e6fc1cfd20e6f9fb3b) (br 199 (br 157 (k 3 4 0x32d0737cfd) (br 49 (k 3 6 0x2fcb322ccd2845d) (br 37 (k 3 5 0x6fb4d032cc8196657) (k 6 15 0x2fc97334a159c1a71b32cfd63a6e93a3e539ae2edbe8387eb1d1f35ca737d07e58cc4252769a0657)))) (br 157 (k 3 6 0x699aecb41c54b7cfd) (k 6 15 0x34cdd2fc971967ed9ccd28431cd335e3647d4635d962edbe344d9839fa19653a0eb31b2d340d33e58cc37da68195c37da699a06598ae4b20e658a75fa3e2fdbe7b17e59916669035088b3d8ba63))))))))
(br 61
(br 196 (k 6 14 0x11f32d0737c83b5c35ccb2fd1f5c98e2453a868df28cad3f53994cec6998e6ba7e6fa3e122fd9491b37e477723e37d1f41e776b1be8fa0e4fd0735cdf91d7c29dbe4ee0e32cc737e3f53) (br 169 (k 6 14 0x6bc64a93f4d3136549fa69c5c485014e5093666a41d1b8c952699fa1af193f4a934c8d9fb17b88e46fa02539b27ed646f8fd34c6fd9c8ba3853b7d1f4de7729) (br 214 (k 7 14 0xc74dc8f9bf4724280d34669436b20e37e8e42521b5901a6ddc5f9ae6fc8c639965797e8fc5c63a6e8691f37e8e4e501486fa31d3723e6fd1e6a3653921b214069a344d9405212126ca4280cd6ee2fd1f37c6fa3f3b536d635cdf34c9ca0e6fceebe32caf2fcc734e2fa111f37e8e47c8f9bf47bb901a686997e6694347aff44639a647eee365019191f37e8f71) (br 145 (k 5 10 0xc72bd072028fafc5fabed737c579665f9ae6f8845f9ae6ff44809b26fd646ba369c9bf29) (k 7 13 0x32c53afd1f37c2f8cb29d7e8f9be390df32e02539b3591526c9a32919653a0e41d7e8f8c76fddc938af2fd969c94635cd331dfa2fcd78389d31dbe2bd1f2fcdf1bf770af65a72518c77ea0e6fe877e36515ac8bf19663b7ca32b46c95248bf53994cec23d965798e455476991334d7e18e178fed72fcd31cab317)))))
(br 196 (k 5 10 0x41d1b37c35d967e9be83cec6fa0e41cd737e475f0afadacb3f63e6f9ae838fd37c6cc1e7753) (br 169 (br 16 (k 6 12 0xbf37d0735c2b4fd63a6e8f9ae538d7839bf470a96f9fa838a237cfdaccec8fa6e839be6b97632c8f1a2bf1fb1f1af0737e8e3f47f26cbb34e2e3f50737c515667657) (k 7 14 0x31ccb0fd8fafcdf35d07069b2cfd63a6e32e3e6b94e2a4bb6f8a73660f4709b5b4d32a5be4cdfa35cdf83cec5d8cb8fa6e6ba0e6f8ad1a6cb23ca74dc5691e65b5c7ec7c6bc1cdfa38fd1a6df1bf079d865c650746c9b34cfd8b95c3f51b23d8e6597e6b9be8391b14e6b9a6cb23e5fbf454b7c6cc1e8e41d1b26cfd34e2e0f)) (k 6 13 0x13f41c8f196bf47cdf206599a64b17e8f9be6323e6fdac8f97e6b92783a366fc8c7ea36839ae6fd7c47cbf35d967e9be83cec8097632e3f17))))))))
(br 61
(br 82
(br 139
(br 105 (k 5 10 0x22ab9564b09ba8a95257a7b394843463f190b94b98e344dd31d5ed9) (k 7 14 0x10316ccd0fd17e7eb7a5e3fa8c8b1162d99a8f26c1fc8f47cc63f51b219154051f3646ce4c6ca03633992d47cd9918971bd46c71827e99a63952af20650d7f40d1f4b92f93849edebfa068fa5d1e839ae306b785b54c041ce02a71fa4e952d926a7ec7d155795363b2c2e4a93f8d64492746cd731ccb80901ad850a7665c068e4067a35cc7588cb2e4c75388c9fac732e3ebf))
(br 145
(k 7 14 0x275153646b93a6e8fa0eaf20e2c4d9274de1f8ad2cc9726cfe524cb4b51e46cc12b4fd9f907578c132c60a123a9b258bf5078fb1c8fa0e0af7eac501639012259649c638c793c059abf11e65946af8571475f5dc4b9ac93d1e7e4c521237151278d947014a57e1b2972fca3979831fd5ed71a26b89ea52bf374d731c54b44c1588fd4263e8a93adf)
(br 163
(k 7 15 0x50cc128c8aa3edf3f50718e3f5ae658be838d328ccb41cb35f9078f91541d2d3f4b69fb1f49dbf9b101435ae2f9968397e8f9be4e5433f50737cc1344d94250158eb450ccb5fa0e8f91549dbf771828f99635dfa83909344c16fc741b32741d4e344cb5f889a4ebf698d34d5273f5be3f49aa4e45c4c8c9faa31b2d350daf2f)
(br 169
(k 7 13 0x538ae6b98e5853d31eaedf0c15358e599a66b9be7ecfc9499663a2aada03370a934dbea694d56982162c737dfb1f0d9244d12c58e18e5cc548929cb15f9ae6fc1c464a9579be8395725d0729ccb3357e15e9dd5d0769865ca4d9232a1c05af2f)
(br 175
(k 7 14 0x455011335f96669859a9cbf658c77ec9c809b2538c7609fb3f197370c718e5397e89d8596146c734dfb1f09eacd7358d8e56dae65c1c1fe529994e8a93a45602df1468399a2ce45967270d1304a13882da74d94dd1f54abc57afd076590928450a125894ebf374cd3043fb45be49d670dc6737d076989d15ed91435797f0129daf2f)
(br 181
(k 7 14 0x2de57b1c93b7cbf47d071beb3a7e9ba3e83e9c6b96f6fa0e8f9bc93a6e838c735e7e6f9015f9198f90737cbf47cae4fd3737d0747cdf410df8aab6948c78f869c552947cdf1d1be83a3e2fccb37d3f41d1f378bf2b73f41c4ec7c4e1a73f55cbf37c6f98f1f287072be245f8fd9fa6e838a76fab6374d932e3f770b357a068f92e334c16fa0e146df50ccd32d7e29c9d28701365ae1ae3fca49d365a72f)
(br 187
(k 7 15 0xb7b2d5f2734cb7acebfb5d0724e83afc609a67ecfc2cc63659a71f05d32e6a548b34ce4e7e9a6df0a36889aa323646b4dd52af40c9747d072fd96162af25cbf69935213273f44eb4dbe08b699faa1ca4a1c05af2f)
(br 193
(k 7 11 0x41d1f4dc8932d0d1beb38d32fccb8f8bf37e0e9be9c32c4bb4e3e35d7e49d076f9370df8faae83a6f351be8fa5247f1247f5bc5df95c5f8c13f64e6f8cb9b8df838d332e3e6f1334d5032a55e4d4cd305273f5be83859abd0769883877a31a6a1d9cb34ad7e32ca72fc69a2c5894e9e9b26314b49e86774adaf2f)
(br 205
(br 151 (k 5 8 0xd108b93aae81b2c40cb35793f2cd7ed31a260a023f65299b7c2c501366de366b628cd33594ed7) (br 43 (k 6 13 0x3f67e2f95ec732cd74dd0718e3f5a71f1ae83afc839fa69a4edf1fa55cd33f5be6b86b4fcdf938df83a6e56d6f59e3fa7) (k 7 15 0xcb4a56f4dc5fae45196665b1c9b9cc83c3463a6e5ca1a43493a87290490d2c280a8a39a6e868bf47e5209be8b943463a8a39a6e86df7ae23f1d2bc834cd07408df59d3f41d37ac93717f1f41e6a2fd6717f3f41d371a65fc7c4fa7)))
(br 151 (br 107 (k 5 9 0xb127494a9c6994689b6449d358994627e2ba6aaf52d274668701) (k 6 15 0xa1a5d07202cd0b31dc5e8189613a715b4d94d5192ae35a6ea95794b44c8340d2e8fa0e5fb2c4e8a9243334252993ada3366a7eb7c579078f93a49c9794841d669fabdb2d3)) (br 55 (k 7 12 0x555435247ee844a672de9133518e6ba0618edf2b507304fdd0e9c34cfd938c13f67e6f8d94f60e2763f890d75c93a364a72758e4061a2753731d0d58eb44e64ea19fa1bf294550147f2a1fb3f37c9ec1c65c7f123f4699cc699fa5d20f39434cbd093743501acd04839be94a6634e3f1d) (br 43 (k 7 14 0x14324e699fba11b280a137d15741d43de90737e7237d1f634d765a1a0fd9c99686e875a3649d40435e326fa4e699fba1d38d31729cc9cfd50e9a456b3410af2ccd369e7e1a6af18e7f938d33f5276f8df1966f97e539679ae9e3e50e0f8923e839be275b91a67ee869a59d5741f131d) (br 31 (k 7 13 0x4dd0d26f4d26e638df47d3741f665bcb94dd0dd0efc41e7265a1a1b27343457a3e9990620e0e8120286eb74e1fba720f3932d0dd0915436b3410b129c57b658e37cd747e5247d4920d075c93f41e1b8925299a3f1d) (k 6 12 0x13f37cbf47c939a6a19fb4d0bf938cb8c9a67ee84809b35909d6f9ae838c734cbf8fe24b7a7e6f97e34e3eac8a5c9d6f59d574fd0756713bf1015ca1a50cfda0eb4ada52998bf34e3f1d))))))))))))))
(br 145
(k 7 11 0x46c83a36d112ac12b48d91b41cc12be4e41d3946e6a2b46cae44ee1290a72a8c74af7eb1c9fabe13f3fc6c49e8ebba5d7e23c8325d8e1fc3fd7d462369728e5e4bd0750c83982939ac9b18e7f57b5c28527579226e8bf6b8d135c9ba8c50a5d9a254dd608953458edf)
(br 139 (k 7 12 0x9393656cd14049c96a5f9a351366d6d712e4595e5f851abc9721a8dead6fb5b4c3f8ad46da6939fac720e8d880ae51b4ddae5f8b9365014e58f3503fa6aa1a8c8f26c8dafdae3f51b41ca335da62b51b24ec13f58f47) (br 163 (k 6 14 0x2fc9cb5c63b0469d0c5bd2b58cfe9f98e599a68fa8cfd41c26c91426529b93a63b7c849a26f8bba2693afcb328d07699350e72750c5fb4daf2f) (br 169 (k 5 9 0xbf34c69a8631b5c6ba048da3f3518e5b4d32a5be47d5a31dfa838638a15ab7d3950cfd41e6b3b) (br 154 (k 5 8 0x26e63b7c6b9129cab5433f5071ae598b36986bc6c56ae57f2f) (br 181 (k 7 13 0x47c63b7d3950c63b04fd106a1c1c2be93dbd0150dae50d135f8bf638ad3f5a6811075f9a66f8df28689afcd32de9697ec7408e428cc16397e31dbe31e6e4dcdf6ba0e8f9bc89966344cd6f9076992734daf2f) (br 175 (br 151 (k 3 4 0x1a2df34ca19a6d7) (k 6 15 0x35c99b7d0747c0fe3b9bea36b9165794e41d435f9a65bcbf63a0463a0ecb94e99a3e2bca72fcd331d03b31433f6decb94e99a3e29c6fafcd316a9c97ec7408e47e9be838ad50cfd41d024b)) (k 7 14 0x2135149ca91be93b4cfd0df9ca02848d731f4e2da54b7cc13f54341eee182df41c83afca724e7e9a6c71be83b5cdf7d1be5f8fd639072b4a88ad93a86d73f4d337c3996a9cb1d02390c76fa72a19fa60a0e2fcd31a6c74092c639a631d272a4d33f46b9be9ba0e8fdf4de584c14e4fd41f7fb316641d7e539ae3446f952a19a2bf15ed322641946a189769b5d032f)))))))))
(br 139
(br 64
(br 88
(br 49 (k 6 11 0xcda1aa29aa8c539b22728dcd4fd51906c726c1b2d751906172448eea88eaa34b94ed308530503365ae35c8363aec5698247936bf) (br 31 (k 6 12 0x29e0e7e8a71b54656b4c4b95ebb15a47b5c6095abf09b6b88d9fc9b519163652e26cbb5794e0fe3ba8c712b41c572a72bda61c4c128d8e26d7e57) (br 25 (k 5 11 0x8f6ba8c8b29c9b1076babc1fd2726dae57aeca90a326d4e28dae28d5ed318235d5abf) (br 19 (k 6 11 0x1826ca5c3987e9bd4641b1c60abca711e538e29388e4db5ca90538383786d467e95a28d1bd9853a8d073f4adb59073f4ada9b4c4d916bf) (br 13 (k 6 15 0x6c87a2396a7f5191e285034db5c971aeaf29c4b91e41946c70a731d468d9fa176b9254a74295ad30ad69936bf) (k 7 14 0xc12bc519163f976c708f4db5ca92fc7e95a518a32b6d62b4fd9d9073f4ada9b4c1825a9fd2f23d464d8279faa322c7f63811ec13453697b5d5e1536b8e68995e7f49cfd1729b5d850ed6a346c853f4ad286978a64295b3b54da615ad326d7e5708f11c5a9fd464d8831cc364e27ea8d8e25cc72bc639bc6095a7e953235d97e19a24dacad3f4568a67eceda60f))))))
(br 49
(k 6 11 0x47c80afc34e7ea79015f91e8f95c4792e5f8c732cbf34cbb2bd4c6ca3e4e8d92769a31ccb34c4eafc3f916bb2bd0432d4e5191e5f9a62ed016bcbc2a57644a7a68863ae4a9304d18a8d18f93b1d)
(br 37
(k 6 10 0xd92ec9d4042a5a6406863660641d0429ebe8395e365152750134d4c23cc16c9198f88380cbc8aa3e4ec745f8ee479135384a9fd762ed1635cbb4d9061768aae491365a657)
(br 31
(k 7 12 0x60b650147c5da02454d9406a7d114641853d7d072bc83a991f3640635cbf404a747e77412028fcbc3462a8fc748f91f908b922632489826892346521176578c19dd0469d4c8fcbdb232d1b0a7659765fcbc9dd0441d4e0257)
(br 19
(br 43 (br 169 (k 4 8 0x3faec2bd2140e327eb2cbf1b2d3) (br 181 (k 4 8 0x69abc8f2fd1f0bf80a3f2f23e47e5f9b1a31d) (br 157 (k 4 6 0x40480a3f4117e2fd1fa0e6d1d17f2f) (k 6 15 0x3651947d011464e606419a634c434111e5f8bf2bc5d95e5f8bfc9b52b38925099a1ba0880a628c98f51e821b34e6c8f972908bb1fd1f4558268c745f9a72f)))) (k 6 13 0x47d015ad3b1b28a93a80d4c80a3e455012035951ea7d120253a3e4051f15e989ae6688480d6547a99a917ccd2854d0d90147e77411762fe3e35cbf80cbc3462a4ea3f1d))
(br 13 (k 7 15 0x9d2ec4191e4dd4c80a3e304fd91901274d9a9f444e8d36c97646e022ec8332cd3a9880afcaf47c8f1065dd4f365713a6c8cb26c42334a113651887064051f9d8831b23c8cb40d727517e5de4da959c6c924a133480a3f3b1967e8d3a3d4caf411ae5c9225498268a431d) (br 7 (k 7 15 0xc120253a3f410e629886699154051f51cd35323e80cbc4ea3f1d1b2808d92750147e821c4fd34e5e3463a10314d9641977191fc9b1b244a3e4ebf456b4ea626cd311e3889256a727ecd480a724de5fc52037d2323f9fa4d9a64de8f53cd95c47ceab389b5099a14e29b2c9b20cd3a985f9467559c4da84cdcd8af23ca72fc6cb5cd397919345218edac6b99632cfd1fb770fda9e6caf23) (br 142 (k 4 7 0x2ec5dd1c5c952609a3152751f) (br 43 (k 7 15 0xd1276d94648dc04485b280e0c8d95a609fb232422e4bb276324891f45582688af1fc8f6c8cb80d4c8fa02274bb1a6d945501203591078ca867e9a747a98cb3f4389827edde47d117e8f9019d8cb41d1b3f6461ae9b20cbb32c5dbf4d3a9efc57a3e4057e47919484d136501a9e6c465216c93aad8af2ecbf80a3f2f146658a6a190669860b655b275154051f9d8bb32cd33f469a867ed1ea741) (k 6 10 0x182d94049d47cbb0af305b28a93a80d4c80a3e2b4c13f646454d927501a9f4480a3e14f5f41cafa99154051f51c8f9b24e80cd2182d9275154051f9dd04365762fcbb8f8bb35e032f))))))))))
(br 82
(br 49
(k 7 13 0x5d9a73f53c80afc8f47c4b91e8f9015f9a468a026c8cb2ec65afc7225c8f2fcbb288bb366b21fc8f176971a6bf34d4c4d92e638ad698d13057e1fc2f2fd76182c732cd32ecbf172609765fd34d34106ca325d95a60a9d962edae4051f5f91f4f5a72f0c7244d12a463b062a46521304a95d93a46489244a9504d18fc742b4a36389720c8b1223f916c729da62365ca1ad731d762ecd134d7eb1)
(br 37
(k 7 15 0x3651f2ec196b9244d12a5a681907411b24ea0232c9b2fc60aecd3530bb6c89d23e3e20e032f0c13462a3463f1d09d4ba0e639ae5f8ee40d134788dd0d13538bf254731dca72bc9d5d857aec89b1d16226c729cd72ed364191528290b6491345a657)
(br 31
(k 7 13 0x11f18ebb1b280a3f531768f8d94051fa9f445d8d9406a7ad11e6395f41caf2026c9a6a636406364a74051f9dd04538d780a3f2f17e4798e2fcc735d47a98c72fcd3b58d72fe76b10d148562b794d4f576484c13462a8fc746597f231fa4d94e0fe8b28d8e28d5e0fa38abc8f2251547c81a9d9648d5310d6b98e2d9fca98ff2f2bd762ec63a6d7e48519244d123651b65a657)
(br 19
(br 43 (br 157 (k 4 6 0xd71fcaf146c72fc689b2d3) (br 181 (k 4 8 0x35caf2329a9fa93b2c65afc89946c71b2d3) (k 7 13 0xd915e478d3d0dc45d97e699a4a19a741182909a31d11e5fac46894320cd3a0941cd8d347eee2fcc734d6213669ddc69a3b59272809b2b1e28d9404669a4608f25ca0268d0453f42e28bf1e547a0e6d1d2e889a5cd726ca72bc57aec8dafc26d4629b1c6cb4c07831078c8fe7ea86365a619731484c13445098268c6465c0489b678a304d93446cc848f99701be8d33f6b353))) (k 7 14 0x4044e9b28094f412026cac480cbc449764e94f1d47c659362a5a6365014551f203592eac5a0f47348bb4f51f8e91f2266bb650120269978c72fcd717e6bd1d63531b28f90147cd9a090114341d69013651f51ea6304c723ca30d969d4d6231ccb2ec68d1d1f8e86c344d948501588d731cd31a67eac6a6484d11a33d2334747e3a4051f97dac196d929d154051fa091f406a647e5e4549d47e3b3b))
(br 13
(k 7 12 0x3646caed1f1064dd4c6ca3e3651f9188326ea7d123e5d89d404d9a9eb43651f69a8681906274d951c6591e4d886a64051f9dd0468a42808a3305b28fac48a9124e94e65ade5d8d1a3a3f1d1466c91e5395e28ca76b95f4fc2f2fcaf5d8bb4185d98e81c653549c60972fd658af1224db1c591b5a657)
(br 7
(br 145 (k 5 8 0x237014551f3646395e4d97e5d8cb6bd4c5d97eb1) (br 181 (k 6 9 0x639a6b1196639a753242688d19ea8e8fc749ea6290a028fcbc29d765797e243194d4fd49d9628c91638591b5a657) (k 7 15 0x4044e9b253a03412026cac52f17653c751f13669847982d94051f34869c549d2ed3d47e3a47d012026997d4c4b9ae5395e4d8af5d8cb14d1350d7e136a314d8e365a64f5151b28ace48fc045d97e699a2638da46539404d91c9433f4d328939404d9a0f145d9a74713665a32699fb59a98af53d1f0eebf23c4dd4f50eeedc9379793958f149ba3b7d11590a72808fd2026c94541e2937a3d4f3657)))
(br 43 (br 145 (k 6 11 0x11f35cbb22c8332c46e028a9b28f9777722a6c8d72bc8fddc723f45f977772889b3f45fa3f7734efc35d36a19fa406efad23e5d9b226cfda9e6c578a36397eb1) (br 157 (k 5 10 0x49c4d996d714349d96af09b51b1c50d4665afc8aa3e9e91248a428c9a218e5a95ecb28db2d3) (br 181 (k 5 9 0xfebb2bc68afc4bd218ca6a7e88f93b2ca9b1c638dad3) (br 205 (k 6 11 0x6b97caf0eebf23c4dd4f50eeedc9379793958f149ba3b7d202388329b8b95a5391e4d90be26d7e3655e392327e9a6512068f95e6cac78a364d122b21406fb53) (k 7 15 0x206a1b1689a5c77146d729c7ea4eaf26c57aec7e93689a86bf09b518a6c71722bdb2d31ae65865afd7658da617244a6c68b4cfd27a449764ea031907f23dae3995eb1a26d9e28c1364d122b2119701be880a6ccb34d193f6b353))))) (k 7 14 0x10147c4e94e6ca028fd0480a3f2f2026ca3eb117653a3f1d17665936344d9698d927463c5465c0447c7c4e6eac5a0f47349012026997868c551f8e93d1771f365010d969d1d63531a66b8d355d0d658a72c51d4554763cec6ca028f8bb47eee284d94ef5a47e5e0a3a3cc5152e51f3450148437672d9589393453d2334747e3b6b18e6b96f2ed1fbb91f3651520377d68d72fd6323))))))))
(br 55 (k 6 11 0x2e4dd304d92bc579162728dcd4c13f5462e4cd5db1c6c9a24dafc4797646d0723d36d70d1484d9839fa2376919b392244550a968bf8fae55a11d41d2e57ae51b27425d7248b1d46d3) (br 145 (k 5 8 0x25c23d7228d9a48b1caf07f5187f23d761fd3657b5c4d916bf) (br 28 (k 7 14 0xa33f51b2b463a6f3b146539366b9765f98c6993653982518a326cbf6b8a36387f2fd1f5d863cec1e2ecbf35c4e1365f94ed72ec51b1c66136d72fc51b1c31aa6bb09b6b97e691447f471724e58e9ba3617e63cc4b9344d94068f6b) (k 7 14 0xbf35d0317f614dd1b31c5c93a63a6e8d8cc5f98e9bcec26dae4b94e579a66397e4dd1b16ac70d8b9334d726c6bb4cbb2fcc631d0729c63b4cbf13f23d4669936d7a38c72ecbf1f89c6b94e6397e6986b97eb923d3746c41922c71364e59aa898e6b6b))))))
(br 64
(br 145 (br 88 (br 43 (k 5 11 0x4d9b29da06d725caf47c518a396b3628f0a80b1c334d72d4c75195e5db7cbf) (k 7 15 0x27ea3a18adc2a02d747caf0bb28ede3456d4d55196a02c70d145936bf17e578d118d76252d12ecc735ca1519badf1016b95e63952224c1254a325caf2a48f5d9062fd361b051dbd2d4058e5786c95f430ed016b8cd35caf6f89b5f89c28c8363880a8dae5d97e4d83058e8b26ca32bc51b7c1fd8ebb202d7378cc41d1b304fd6392e6f95e3043f8eead23ca95d8bf4d9064b)) (k 7 12 0x23d1f182bf37c3649d2ed8e2ec9b6b97e65d4c7e9821ae4baec8326c406aecba99bc5f9ae6fcbc4e519424a93053d5da2a4ec7426dae32d7e4b88b32ca35dd8e6f83faeccb20c9b24e568df7e8e24dddc6f9af2f474de57)) (k 6 12 0x6593aaf23cb93046995e60906a70cb3054e4baec6ca02d719a68982df176658ee41d4647848b4d4ebf0d3579825d91e22c7723d7e538d320daeb1))
(br 55
(br 157 (k 7 14 0x1b280e246fca46f9ae639a4275013491f404a3ad4746898241c3fb7c3f4d29a982a363860a2c9b5f9aeb10d1305be83856b4cb35f9ae0a720c8b2cc972bd5a51b4c4dd5e5fa0ecb0cb948e64eb7c80b5d4b2f) (br 163 (k 7 14 0x41cdf35c6f98e6b8b328a53532021b3574549116651a9eb46fa0e6b8df31cd7a99011be6bd4f5a6913b1d0939fb1b14c7e8fe29a3660d5ca363a3e18f0949c9392e63b34916f8bf28c9b838365036095a83a6daeb11666099612254b4cc134453b2d7e304cb4b87362d276f8bf838ad29c60aecbf6b82bafc3fb4cbb1dca323c699829729d0735d632f) (br 169 (k 6 11 0x15ad31665fb7cbb1a6d71a629d964b91e34d5725dbe29d7e1b2d332e0e1fa8cca5016ba94839075f8bb639014a5ae166ab976df41c37edec2a5a80b1c9b09b83afc23c9b5db5d6323) (br 88 (k 7 14 0xad28d4e29cb322d7e28d5ed32ec25e528d8cd2bcbb3066edf106d707ea3ca325b1b30493a92a8a7a6cc1d8e1165db1c9b304d95f8b31cc91374c126e4ea3693b349719a39922c72bc688e64ea523f58ea314a57aedbe12e4e91ebb1376095a83a6daf23) (br 151 (k 7 11 0x635c922a732c938e6538ee3facc15c7343596af15a609964e8c12755e4baec2e4912a5a66088f658cb28d0168afc1232944a666083faa53549e0255c8934d764eb7c5d93a29cbb2bd23305b22ee02d7) (k 7 13 0x4046bc6527166419c46cbf49b0a95da024e9b231cb32fccb47cdf41c3fb5f1235d3f13adf47d0720e6b9be555632df57c7ddf7e691766ca022ecd9404a2365011ae6fa0e37e3f8934eb43462a37e3f1d))))))
(br 58 (br 88 (k 5 10 0x50c7f6ba8c8b26c83a36609fab31ae60aec60afc689badf) (br 151 (k 2 2 0x37cd7) (k 7 15 0x2fd0735c6c9574549118377b892747cdfc492b9495c8f97e6f88f47c6bafcdf2b90735c5f9bf891968fa0e6f97f8f1f83f91ec720ebf35cdfaf8c735e8e0fe47b1c972fcd737c63a3e4b97e839af53df8bf35cdf30436906838fc47d8e4797e455ae6f95c639015f9ae6fd7c639af47d684d9fac725cbf11e5fb5cdf0a36392e23dae5f9156fe3c7ed1f3623d07202bf47cdfbb9a46fa2a8f93b1d))) (br 88 (k 7 12 0x19a52922244a54790739848a3c7f47d1657c4f47d3f5d880a633507227bf546c70be3f93527f431fd4613551d1e9fabea36382babe7f13c8397d7619a8f4db5c41d8e4d9823f49b305b26bafc13a8da4ecd14abf3056626ead3458e6b9374a4cd26a7eb1d4635d76df) (br 151 (k 4 5 0x1a2bf25cdf0b95d9b2d7) (br 142 (k 4 8 0x11514290a126f95260aec9d) (br 52 (k 7 15 0x13741cd707f6392e6f97e37d2753d076be2483a3e6f97e2ed2747cbf31d073647fbf20e6f88f2f91f66915509162ed1f404d91feb42ec7f6391e23dae35d7e6f95c17c7f23d8e41d7e26c8f6b9bf5f18e8fa0e6f9af4707f23d8e5999641d275f8bf23dae2249d6f83f91ed72aebf1a2dfc790737cd7a3e6c2a4c15da0241cdf2453a47db377) (k 5 10 0x9741c83afc8f47cdf0bb3658e65a6e32e3e839be365af53))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, false), (79, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 80 = 0 := hmem (80, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, false), (79, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 1 := hmem (86, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
      · have hcell : c 80 = 1 := hmem (80, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x420040000080000000000000000000000, 0x209ffb2402000000000000000000000000) ∧
    ClosedState 115 238 (0x20040000000000000000000000000000, 0x8249ffb2410000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 93
(br 107
(br 88 (k 6 13 0x81cc51b305014844aa1a6688f68a024de624c4b3490f36911b49e02908b095a81cdc8bc366226f313063b3918280a649695e81ca494a7a8a95b09) (br 104 (k 7 12 0x15152497a828e87f1bd1b3140423aa19897c37eca26e86ded674ae5e284998e8df46c8c4f486d452140532284f251d018c92d94b04a0a5ea4891a1a9912519526a25251ba3c1ca4b12b4a128ca52669296095b15) (k 7 13 0x2948ea5e2d4ea4e891a3b49266a22b6ca8a883ad4ad1568dc8ca545632a14a44bd41594b59ca528c85ace48ad251950820d96a52d4a13c8979463fa82a54cc0443521404f2b4832cdc96a071b4348f204a0966724352127290a8446c0532434286da53d1cb6cf51528b018c898a5519404dd94b0424e90aa2dd1ba5ad3495c8c51c554309)))
(br 102
(br 100 (k 4 10 0x4e8da3c8fa4090a60b7519132a7) (br 96 (k 5 8 0x46c0481434214973ca3220e97a0d32d121a4ca9c8f95edd) (br 76 (k 6 15 0x1f52f5051d242234bdcbd41476a24bc8d5074211a75c6907bc88f1648326c7db283aa0e7d232ad26c7256d1f50519128575049086aa8b3b1d8ab4420c9b68a7256ac42c55b09) (k 6 11 0x568dd2b45958ce46e89d216034913a46898a72ad26d6279425190514bcf28ca12425491e51946880a92795a4591028d98f0958b44a7))))
(br 132
(br 82 (k 5 10 0x1215692a8cb2cdf31c47d15659566f91a4cc8ac8d8ea12324aaa4b1) (br 77 (k 4 8 0x29a5f4549717add13ec747cdf) (br 87 (k 6 11 0x4bd1f37cbd32468ad23469a511a2a692a6f97a699965f266b4a3e6fc542b5a26997a971375148f2ad2a5493a11e9d2f592514ab23c8323542dd) (k 7 12 0x9d6493d4a5a28a9448ada4344cb28c8c47da29591fb19474bd77259611428fb452b93b7447d472ada24ca5c152d129ca28a8bd27497b25ba4ba1c2a5a2538c9345ba2141d4816896a5e996a109d47d9669aa4aa9964dd1f6e8af9072f2869ca7e62c9264fa5f))))
(br 142
(br 82
(k 4 8 0x31e326ea84df2c4256528caa4c1)
(br 77 (k 6 12 0x49d1715e8fc1d151374c6bea3a2e8fb44bd0832553747da2c12be93a0e8b8de49d174f92957b742324c9a21297ebe4cd3e345298fb1c2c62a6e91b43582df) (br 67 (k 6 14 0x2a4b1232648f24a4fd5891a1f4471945f1ad3718e94a54834c92341d1537552d1131185926e840c9334cda94a2a83a6440c834ca5cb50974ca35a2cb08aa0521184dd64952a7) (br 47 (k 6 12 0xfe418eed115220d92609baa133691a3e83b2c242a11e461648c940a524c9528c8792844faa4504971d53d456ee94a65a27d) (br 87 (br 101 (k 5 8 0x83a2a994652920e8ab2464b7483ad298a2a9489f235baa9) (br 80 (k 4 8 0x13948c8fa6f311069bc1d1525cc1192dd) (br 74 (k 5 15 0x3040d63ea642d37556a287240ab254a3294b449d) (k 3 5 0x1d55260891cdd32d1)))) (k 5 10 0x5d63294b4424f151b50748da28ca644296323f2783927918a1255bac91964a42eb45baa9))))))
(br 147
(br 82 (k 6 13 0x40480ce463ca418ea165c64d3080a332f0fcaf47d966f9a699252699ba4dac44044fc65966f9a64a962a90995092a94936c1) (br 77 (k 7 12 0x46c8143498a829088f15eb211ac148c8dc5532436320ae395051594b442c4f210ac1204b11e652dd2f48a9ba0be6eabc6f23cae5345ec8c86c1d1512add4f90324d1758b24508ee5ea3e47cc6b982b97d1f4185ea7c8f4b646c7) (br 62 (k 6 13 0x48cd31a70725cdd119689524517a6e953411ba54a3448d1924683a63594a5a2549be69854b449d285ba5e97741c41b7592af) (br 47 (k 5 8 0x4a5a29520c8f1a29c9ba40d92a106691b2c4ccd340e5e2a4dda0849b456287) (br 42 (k 6 11 0x1325596ad129cdd2f4a9324b10958097a5892f2a4996889caa4995084553250b448d1ba8aa0ea965992af) (br 37 (k 5 8 0x9334d0317a649964bd779994d324c1818ad69926af) (k 7 14 0x15686a52af246a69824a5ba64894a8297b446eaa4c94050f451825888d4bc9f2c5522a6b232e7234cbd3063220c8f32d920b56495280cbc68a028d1a256ac50f3106eb24a94065e1524ab451a375624a5193245498268993590cb34e32465936d578b44a5a254992588dc6e89525cab2d5a2344d35499237562106c913294a02d11626894264b74455526e8a926592cb1a250ab55e41)))))))
(br 87
(br 172
(k 5 15 0x9f40e4696a5694a1aa0ad73759d5f55d1726edf)
(br 177
(k 6 12 0x12352d434556713d40646b5a5696a528acdc57f3651646b5c7c4dc8f91923535415ae8b071a26e99317)
(br 182
(k 6 11 0x86aa42f64281a2a86b2486c64242d1295012f4c14c886b45015491f37e32465214c569534c13759345)
(br 187
(k 5 11 0x123436a2b0b45494052129286a42c94a448d2b43515549074353d4ad1f4559247e5331)
(br 192 (k 5 8 0x5849d2ad0d207374a454a428ca52344bd32d0329a80b4d324bd9345) (br 197 (k 4 10 0xc98b9be838ad97a4c83dcd0334d33) (br 202 (k 5 8 0x202994e4a91bf194a48bb24455529c9452ad6143632948b115d9331) (br 82 (k 3 5 0xcb37cd32c4c1) (br 62 (k 5 9 0x509a2dd5a49741c325012a686325012a519c8a524391b31) (br 42 (k 4 7 0x4e486aa486b248aca4549329ca0264a5345) (br 212 (k 5 10 0x252d12f4a1404a91a2c1374c9192ed8cbcbc8acdd1f207173794b25ec946529c691fb997b31) (k 7 13 0x32483a2e8f20432d529c99337192ab25e8bc348cd848fca430632a48d1948285bac1345522a4df304bd34d3213ea1344dd64d1494a32404df304bd34d326494515c811929d2ad374348fca663bd123979be22edd25d4d48e3e3060fb322e6492f27c8d91ad24a4c96e92e34e0e304bd2344795686a6ea9525294e4435624fb26639f))))))))))))
(k 6 13 0xa4a533747c47d3e2bb242b93e64a02c709f2f66e9589f8bb745893751d194fb7c246c74e54294a32699321424aa5251b1cdd26d622028cb2c95548a16091919701264a9306b2a5)))))))
(br 128
(br 107
(br 105 (k 5 11 0xb5a9ebbad26ea9b0d46499145989ba8ac5c49e2a4c9bb1b) (br 111 (br 141 (k 3 4 0x525635cd43) (k 5 15 0x28c5318d2997aaea7906a19439bc843053149ae6a1c9d6326e93c5519)) (br 141 (k 6 11 0x7f53cb793ea7aee8bd0d2f13ea7ac6458ce45cfe831933353949e5ea78418c6bdcbcce5f88bd3c8f1ecbf3fc8c266ae344b126692524832665a53c5f2732f2fd42a3) (br 81 (br 177 (k 3 4 0x90c5d3722f23) (br 171 (k 4 15 0x24c634ee5ec4aeeb28663da8721465154dd23) (k 4 6 0x24294a332f22a94cdc90a2b17))) (k 7 14 0x106a197d7f0fd4f13c2b9bcbf13791a86cb923499835cc2f25f436fc571828aa4e4eaf08655af61bc5ec86af418c6b9dbc1ad065ed1791d8c49d4d91aae48d574192365891a62609618ac9d26439fcab84c92f57d0e4e50d5b5ed5758d061828a933274990e8b)))))
(br 111
(br 102 (k 6 13 0xb326c9226cdd29d6268d248aa3686855c552f4b51b43692acad27915a31d2746d6260ce44093a4b48fccc918d95624caf86aa42bd5652636245394e98f19) (k 7 15 0x90a2a8ccec2fd4a21a9123e96acad11f45893a9b598d12762b272533114a4d926dd0832ce4e49d294551f98b1c1ac9329cb111a86a464e2c4919885b2144ca851f4ed4ac109193b4c2ad364a9420ad949332149ca924f0d455196893a4552747da6af))
(br 105
(k 7 12 0x2369087b236bf53c9fad91b598cd27caf6e90d50d3951e62236c74ce2b2708da42b94b95e9395750c5cce5511734548662162b918e54abc5ca36cd8a96f1fc9f13a8698e90abdbb171725792b1455c952a4cc569098deeef5b376ae2423368ab952499a685dd5fa7ae54929e93a8a8cb36371f)
(br 95 (k 7 11 0x9a1e8bab94eca2a372f45c2ad224d94a5ca5b27146a0a668d94f5dd45276a7a8c9710e25923a7c6e5e27696c8cb324c9ccce4e46ca38bb342e64e13e4eae516246b958d2e8d84864f2324d1b25e8fa37336693318d4acb) (br 99 (br 147 (br 153 (k 4 7 0x28ebb9771ad471ed624e68357) (k 7 15 0x5ad3923f1b15b304ddb287f47c8fa0cf6a09625dcdd4c467630cd2becaa091f122833d9621067b504b1d190c15cb15af0660e2ebbe4c16bc1ab68ba0eae65b26532ef73026e6e96a8f57b288cd5cf628eb9265624f83dabcaf95c4da7cb19c95f53e37232365083d9fd9616558e8e9ba8b1b32e3eb3)) (k 7 12 0x8aa5694a333328a4fa9f1b2be4f9754c69f2307b2c49f5de429484fce6464e5318a8bd565453363737246999414659a2c47bb184857357535494a6623368b1f26e24651abccd53ca132e7228d6d335318a8cb2f4cd8da8b17)) (br 139 (k 5 8 0x9f12691a5c2e64e6690e8b15791dbc5c99b1b17216b6f60d1f9198365e86af) (br 143 (k 5 7 0x48cb5aae55ec7272ae93ccc4cd9a58e4f1b2464f876af) (br 163 (k 5 14 0x1454c448ccd2e48f57d16a787e2f92e338a911659ae4873f93f27) (k 7 15 0x246af2769193b5793b3fa9ea2ccc4ba8a29c8b25d9b1b07b3fa9e4ce5e4782ce5ea08b33d93e7f13e672628a9668b246bba5d722648f1a2b0a9e2995ab93e828a74ad2ac97075ba87d1d67256aa45495a469e48da1a7114f919ba4ba045588d5495ad166897d6ca7059a3ca79787e29d3e8b13e6713e97528a28b63f90c3314c358fe832aebb8a8c8d773765ea1ccd5f27)))))))))
(br 88
(br 107
(br 148 (k 7 15 0x9ba56a350c9312f59d5e95a8e9b89f6f58c579fc4989357c9c8aa4e4ed7757e864e509a3a564850914b2d97b4c2349968897a4e7729dba56b7c344b92b65b1b04253e304a32396b47a1a46435279c96f59cbf8d856a731549cc148d0d9b8d12b5bf03) (br 168 (k 6 10 0x3448691e4e9a6991274b61a5840923c81c353726e1913a9b99f868e6633924e97b16919234bd274866f09) (br 138 (k 7 12 0x91c6c8f6888f98d243229d98881cc66e6091e8dce469a9657a4e81a6e53eae24ca5a3681da481ded571423c8aa5290a40a8e72474cd2b456cc5a212691abc7f126a1a4641c9cd390ae45f57249ede14ea31ac8326e6e37cbf20c81b4c9b28e3709) (br 144 (k 0 0 0x0) (k 7 15 0x10322e93b4c97a9ea31320852548326c924cc6c8f2e692d12364e61a388164999e9baaace52ac12c24e857a5a81ce61a16955efe379615a53e23a7b24d2d45edf032076352cdf34c26e1a34d7327a3cc49ca4eb2a5e1a31b275372e63a1bf494e6464de6309)))))
(br 95
(br 111 (k 5 9 0x14256a7447c9c8e33d2b4d184a3b1b10926da2329222955b29) (k 7 15 0x7b429023887f328eab92944b8da5aa2e9b10d9893194898ca64e1fc81a1ca712a2a8e25687b42a4c9d0f68b1033f9fa90a5d722e45ca1b292a522244872ba8e9fab984b4cc109d4590d2ce068d9222a895284d1848912f8869fc4ccfe35a7442a2d035c936c9))
(br 111
(br 99 (k 4 7 0x52a1222c6b43b4459a5494a124890e35ab4a1) (br 96 (k 3 5 0x57b74b324495) (k 7 15 0x3744da84092a54c5272bc9b4265220440a6e6e0f73724d290b2a51462f96649c24ae4a5373289b8db448d93a15a53ca51b2754a21e1212aad4886eca49557b4c689ba53936568ad3742b612b4b4502242d1374918d8dd2b53acd)))
(br 77 (k 0 0 0x0) (br 105 (br 87 (k 6 11 0xc743497ca441c971ed038f890c5d1f49e2a94ae477132948974a44ec5572951a21072f47e524e972dd) (br 92 (k 7 14 0xbcce457525334a52f2364b65ea193350e0e93915324d15052f8ba142763da6284ca54797a4e4552f8ba4c4b496a9242a86499ba98ca547979476396d0321245f1612e2fe6c51e632d29b6fbb917b1a4e4be7666c97a8e9da4ca3a5f2d5bc90c5e9f1f) (k 7 15 0x94b4493b7494a36a70949c45929c83988a74a929569ba287292a5a24b642a51498d902438a563c2421290b44a74e4ad8d92f45e1a4c4ad374c94eb34948b229a83accfd4a88fa428d98e93ca4994255a91))) (br 89 (k 6 10 0x15f4ed0747c489728499acd9449d8a550909294cd8fe142b43ca9509244ee4283f8f25190a419fab950dbc9da664c53993893a47393051ba39514f60e2c693ae76b48e3f2d) (k 7 13 0x432b4b928e5312da3a766b15a478ee2145b5c98c8f95e3b877218772e4a66152d0769545cb61232d212439dc852531f5688b23c8fab47731c8ca115a5097210791ae4ad8f856a527ea1ab9173092448a9728fb370647cc11730718f4ee4e8da0e96e3412a5a6f99a0c848949214a73a3d05ba793e4b5178fa0f5b0ca83dc4948b621d5e535c842ae50656cee04e94cde8fae4af42542a3)))))))
(br 83
(br 107 (k 7 14 0x5151b8ca1a4e51d435311031961b199e90d4c521ad919a892746cbd13e479be9bc0d2d948951c5198ab045288328c9360a2a90a8427b4d45542375292f533092365ea4e9b83fa8c17cf6518fe22d4b0334e8e18294cacad18319b2840d1b94994adad87f12669a3c6f10649a7e2ab9) (br 101 (k 6 12 0x1a6274b513a8b8eb2499252a917e43aaec1abe1a7312b4dd21e5e21d3b9bc2440d4245a948c85556d3895a32a1aa2a371954a42cd) (br 105 (k 7 12 0x954649da4ead2d4207192154a6e88ac659a9908759a0e8a91546e122631d424dd45652a904f92797a3b312cd0748a124359a22a9340c7743b245dd6524e9dd351b8f817ca5bb9bb1fab93b2ae9ca6648c9e8e4cc95abea3c7e0e2771f4562e24d034b44b5664b54a24dbb2910b331570deee9dc7e5eb9) (br 71 (k 0 0 0x0) (br 111 (k 7 15 0x4c4dd4563a20d031ed1d1267d8489d264b54d8818aec493e8ecc55b12f47662ad97d1548b24a50389fb1d455924c9422ad15274b38494abd09d45499534dd6489984840e1a8dc650954b3449e32c4ad24ca52ac929a2a764a56b57d3747c8fa5ab9c9d5923f450ca55ced362543750255a6e3a464429524cc359a1330d4a54ac1) (k 6 9 0x65e6645606b911f41d155ca444e62a2fa0e608f6a91155cc2422c7f99a3622cc61226092a8b4991b26d464a4519824dc7d1745606c9))))))
(br 78
(br 100
(k 7 15 0x4c4810a3579264387b48a84950f68a9ba9b0ae97891cbc5727c6b19aa3289494a4be1731d27e2a0ba7ea4509116873692746e0ebf0a314d154cc6b22d723b8b94a87b27d1d4cc951ad1e146671f5174d85726c99c7542c709390ab0a9a83cc5218fa8e949394862ad307b4c5234550710c5f8e87b4749e9f45f8492334c93a5e83ccc81c7c6eca5155793140d2320f3351d2924298c5572cb)
(br 92
(br 107 (k 7 14 0x285411b95051d24f6f66537a19274df23312ca8eb122768ed0e8252ce4a0c848da4648e4e28d0348e6e49d45374a597ca4908d324d2328d0394d6c8ca8224f43646629c94358cd346d2328c8a94a91aee8ec0e5347) (br 110 (k 5 9 0x8f96c3fa1435936af28447e82a4ac22571f435172966224e42d315ea390a49a3ecd) (br 102 (k 6 13 0x48c4849159a9a91cbcbf31d3724297c1c4be620a297cc6ca908b312697a0941424998ec7c98a822328ecc491506674711d9092234ca348d03bb93124521a18a08c248944504e2bd1d72315) (br 105 (k 7 11 0x49c9114a59c853125f071334d6ee97a764ec81ddc81a4f3529a9aa5f9198893e7e431f2e25c4998fa9224f1fa0a734727226541909075853950e6315276a2a62127214c5452464e14abbab659a632fa793149d15a3947638fd2432f46e3f29) (br 95 (k 5 10 0x97295158192691c7d4724e97a072910745a0733) (br 94 (k 6 11 0x11b2471f454459368dccc389424554142429a3220a8238ca49a4cd152870a0e290c6453aa92112e91ca4cacb) (br 101 (k 7 13 0x40c2964298a832715e263411964e91d3cc70a7c9cc759a8681a473703ddad3b93a362438db1898c64652b6062ae971fd2746d2629e83cc4a191c7c28932a4a8218ea2d0493cc6534714f41e6241c83ab68263642484ca63542246ad46507d39234ed7b24250af72f53c5064f4731c98a4307b9ccc91a062834f2076141cad1082d98e711842dc848ecc493a3e8ba847715) (k 5 9 0x4d85b5985b1e5464c491456471f4cc3e8ce8ba148fa525552923e6635936af11547d4635936a1))))))))
(br 84 (k 7 12 0x465a6a52bc50af441d2f47d3345499ad291a2b2957855d454ce32712530d2e6869f54acb08fb2cdf528fa43b742950765a3e2651e2c8fa5f95a2362acd12340c97a3e7d0fa5f11f6ea32a5659be47c4c597336697b09) (k 7 15 0x40caf24daead524c72cca52f42668aa3ecb334df252d76e887244dd37ccd35d5a19a115aaa1acd12ea53895a32b2c65acc29652d78c8659671935e429915a5e933454af08756a2a5ec247d6591f15e3eb2cdf6e93147448c936e95b1522b196b8bd2fcdd35e42a1))))
(br 73
(br 148 (br 107 (k 5 10 0x49d0398856d0d398aae437e2ad12644c50dbfab64a8955cb045ca5e4bd826fb7437e0723) (k 7 13 0x2e651cbc49d163fa0651b251f1a2389724db04212b92b45c95b311315c92256d6c9092115f715c8a9254d123d0edd978b92468e21d155f897ae55b172909fadd46e3ed3098a2b27097939a76b48d4716698cbd72247274be121bb2f4751f43b2c64820e3a93b4460afcad488dd84893cbd1d43841b445a91a5e9f46eab55e0e241a92d118256b742d63a4fb245aafd36df)) (br 143 (br 111 (k 5 9 0xa12b44865e9d931918ba263231532f408cd424af2bd1451e9eb68cd8490e4da4f1b) (k 7 15 0x3aae53b12c7d21c4f946c926cc12128d91b4ed465993656b345f9492b483254bf3768a2bd4f14f25a4f4714da0a3a3dc5ca6cec5ec4cf23651d55e5f69e9dcbd7217c95abd1e12f5cd3c5f24497b35278db4c52d33439230c1d3d2e4389755f2633d2c7f32633917270be9393149d159d9a363d67adaf6d31163f9a7335c8870b397c25278d91ecb)) (br 138 (br 141 (k 5 9 0x1091a31d0d332e12609a28cc9c4da4f071a26099317) (br 85 (k 5 13 0x15e508c12f4a122a82198912fccd2f4c18e91adf45d070a35c92246942d70d1284a99392ecb) (k 7 15 0xd745d032bc5f8d1285be1bf5f51e0683a2e32d8427c8f9383fc5da61164b9a7275f81cb1643b4c99b2e0e55d0310a3e9fc5f09ca04453e97a2048b1ecea42922af10228a5440d4b51a4e48a842bcae144bf23cf6ad0b6579469193981a7daeb9))) (k 7 15 0x12f0fc9f02aa472f53d724bd0e7f46c93d1c67090b765ed3304304b3a78b3439099d8b9284c12e6acb44cb34e4ebf0459528db2cdd25ed35c922579370715ea7ace304b348d5697a5a246ab938609baab1ba814c63a1666ea731dbe8912bd2d48ede908cb8953774e9b21c344bf3263a93a5b4715f8319a4395f2313993cbe1a3349121c8ea6e36df))))
(br 138
(br 53
(k 7 15 0xa315eb39bea7a5683d0cd3127658cb218a6d1a862e4c9699466bd1c31cd7419963d946a19a649cd7a3e0c50d33659be6b88318d8f3b057a04515c8b968932549931711f659be6bc8c6899222c6711f41e662d8daaf25d962fccd305be14691ae509345ae1ec8d3068318c530535c99260a8d8e25c7912a51ae49497299324a9235a675)
(br 48
(br 63 (k 7 14 0x3db7c212af1dd166f88b318509a27b818b991b5c1dca631942c70cd0b6af15e9dccd8e27dae8312340d7e18d2363aac3d9164a48fc8c3bac76b35d062e4c72996b4ed2310ec1a471b31cc635e06cb2523c83da948322c8f254ad2bd728491a12da0a3aa1a52b94c992d3) (k 7 14 0x66a42991966e9ae6998e31ec22bd1f2164231d22b91ba6f8b96397ea113e27c7b2ad22428972336d4f54a62471212a8a425c8f34d0f29f4a942d10374a494a3655ccd9669aa46b98ec1091284ae2a4f6c9))
(br 43
(br 63 (br 157 (k 6 11 0xcb206d734c2448d3056647d07419a6c71ae459a663a046fa0eab0af659826bcdc28d356b9a6305be65a7329) (br 145 (k 5 7 0x1734f0dc5299a5f2ca6699696c9c284c747d9651abc51996d7) (br 163 (k 5 9 0x83ccd430cd6f9a665d8c344b930546459a665b5c6b99727) (br 193 (k 5 14 0x14f167272bc939a681b5c34c93b5eca20c7b32cb328d0750cd340c579471f46e8235f136b) (k 6 15 0x1ae9398c939ecc98831ecb332cd74aec651857b2e86819a76b1273d86640cd3b5e9c9b95e4ddae9386fa0e69d8caf26ed749ed79b24e5789647c32cd7a1c9ed78f))))) (br 100 (k 4 6 0xcd17e69997771be83e245c99b65) (k 7 15 0x57a06838852bd8e5f939698714c596b907d5c9ba6f84aae58e5fa842bd575ad3b9ba8e4ce4e83884cdc8146d296f8ab26c530ce1d89e63142b320d8e40c81abdae1e4b96997ed115e23eb9294af6397e1728da323ca8d7b485aec1)))
(br 38
(br 63 (br 70 (k 3 4 0x285291e4c1) (br 79 (k 5 10 0xa1528ba4914281244c11e440dae5199659ae4c9) (br 34 (k 2 2 0xcd232c1) (k 7 15 0x212df37451906d7172d332c64a32a0a2e252d1304c92e8c99c8c9658c746e46465414a49da6339192cb48f5a7b182388f248a121757b32da2648d1324678919a60a121bab93342e4cd2bd0238942ad3d8cd2b4a13045d32467650911e5a26e84b92a5191655a042d0e4911a291a95722fccb0e4a5345422e46eca582146a123caf304cd245931d)))) (k 6 14 0x1294252228902428f212228e254d4ab44ae9ba4c441344918e8951a31db2891228913d8af32cdd31d3eb90d784a3268a842bdbe46529252a320dae262b94e58ec1234244b9334f6c9))
(br 33
(br 63 (k 7 15 0x31caf34c8bb5c1e491204a5568ba3685d304cb9eaba2b59a210874c9523288750922450bf2d95e6590a2b5427b12a6e8ca196209d4bf3345fa54652957237cc734c65d1c658d3b5e3cd70b92a6ca50e9e65cec54c5da232c2e57e57b24c718edd1b5431d10e669228d) (k 7 13 0x182dd5754d4b45c98254b359d0994d5baaea9a36a5a9e86d2e484b752d33443411524a8ca6e972509ec1c43c902608d41d688408f2d1244c12a52a328d330457b5cc732c32b35722e5ba28cc732cbf1b5431d1528d))
(br 28
(br 63 (k 7 12 0x2a436eb4c163460cf463b355d2ba608c72e909336f6a7a72332ba609148f95e42942659ec196d1324c18d8d332c993246b996d1295722cc7b32c8318323172ae992d363859a672725b472733b94c7437582849528d) (k 7 13 0x214c9574a1304a90faa6a5a368c16b55d6ea7a3c884b745d1b47d0bb5d4b432b3443410b946d295f864c0d2d214a16f8c7578b946e3e7b1a65f9ae1a665d3d5f17cbf37e8e28ec734cbf37e661a699d3c94a66bfad8c7244a12a4b94c4c18fc74948f28d))
(br 23
(br 63 (k 7 15 0x214ad15a2a4cd304d722d9465956518a5599a637cc734c832ccab1a76b45c660a18195e51b5cdf34ccb3d8a93048b41196698d363a7c1741d3346d688ca264a96e8d12a4d73e8cb28cd75080e8521e88275264c93341fa52651327d07a20a95731d142549828d) (br 70 (k 1 1 0xa9) (br 142 (k 7 15 0xc72fcd734c24572508a1689523747160d1c57a06d3b1ebba2e2cd0334e8e51d0345d5691efc34e9ec7afe27abe5f9be344b9374a1b7eac5f9ae48d0334e8f9709f2ad724c9225098254d6c9b9bf330f25c952849831f) (br 79 (k 4 8 0x99374c118e5f9ae3ea9a6eae4a9) (k 7 15 0xa917260b755d1323e952cd5346d4b4305356e8da374faaea9a96a7a1f43e8cacd1b460b7442344794a428ede28d038fdac69c5c659164d8cb26ed625d1c1f410fa54a5a4f49ea5a7d37683890bf5191665a0640ca31ba0ea5a3ed948b7708e2e9969c8bf32eee32d39d687d194b93771223c4dae4c12a6ca7b)))))
(br 18
(k 7 13 0xa118ecb1732d1bf0305b9d83ca8cb3508c934e06968d12e48d284a9325974703197f575364e4b53b838cb9b8d1374a1325bf330d347a6e3258e48509465728dc7c559462e5a6106d72acbf31cd3198cd324a930491123892285b2bccb284f631c810a52ccfa569926eae53e6156d1a2848d53d1944247968a62549f44899a64932264fa52ae43053254b763a284c12a51a7f)
(br 13
(br 63 (k 7 13 0x57b4519284a9304d71425799635ccdb29ec244ad3de24638b669956172a55984cb4c4c8bacb2ac334ea608bab310965144a5175390bacb3d8cd574c12a48b4119a40d5751d234ed961ecab2cd8e41cbf47c5c99317698952ccdd6f8a1305af1d1ae64996698d363a7c35ccb4649950879609528d) (k 7 14 0xdf16691b1c63b2c65c0c81b4c84a629ca326095264cf43453250a3227c8f5c95264d6c34c3fa78c74f91e5f903285574b5be57e5c2cd07a08df18e9fcd9031369fbb8638da9f2fd5f37cf62a51a2e53149c91206cd234d7ade0c5187e3ba06699964247d35e7a34cbf37cd7addbc9690a65a4e5f91b31d3b8385790a65a5ac79b83cb4519284c96fccc478c13258e32d7213e46c2527336371f))
(br 63
(br 70 (k 4 7 0x1ae65a324ca843cb04a9) (br 142 (br 148 (k 4 6 0xd737d37286ada8f272075f2733b) (br 96 (k 3 3 0x31cdf172d7) (k 7 15 0x172cb28c4ed5168a6290a1264b4c68966df142d7079425a22042d264a55c95224593432062bd3b699466f9ae142d734ccba182c18e9928491205091e5a2335925487d5cf146890264848d05895642d204c95ce441e5a25048156572549935d))) (br 79 (k 4 9 0x15e8190345946d7324cb34c419a6c7) (br 160 (br 34 (k 3 4 0xcd196a9574c1) (k 7 15 0x32d6137d3950c56eb4368bb8d1533d1395c9532d25b290a53ea7a2ed74c11aea788b2ccd3d98b3d38d32cf1e258b931f36558c750cbf35d0328cd32cc6996747c18c734ed6344c10c539174992a62e331466596610e2eaccd712d430b63328cd3b595634cab8b93747cc79d83c189092a4ba9c8b9175967b)) (k 6 14 0xc92a434532cd304d715a31e462bcba2be72658af304d72e45cb34adb290935caf49c595ae68992699974315e50a7265f1450b0529df89ca9a56e45c53055d4a75a7b0ab2e4ad4a4f789)))))
(k 7 12 0x8f19a60b7cbf32c3056629946c734cc91429690a659574a5439397e5bda75f51b51d3b839494b4bba46cb9b88c8f2d1284c96fccc34d1e28c9f1ec57b2cc934cdd5ca6e1a246a652112ab9304c96384f91b0949c46b36371f)))))))))))
(br 105 (k 6 10 0x2b4b5102478972158e584af32e522134f8db4466a126ea648b825884978cc99c769e28f1d60d171eec61ed5e25ea6a670969676b91725799ac9) (br 111 (k 5 11 0x46a95663591651b4494a36bf324c11ba324ca63902cd) (br 95 (k 5 9 0x18d2310e64acc6b22c3ea76a330451966cd1724399acb) (k 7 15 0x5792212e5727d1d5c99a4a48d56a0d730ee5051e3194d41a369dccc2349f418c72315a49d5d46c854ee66919ec24529304c9b5a762b4a54285cc9c872b4561e9091f4b94b99ab303d92f6311d27e4e8dacd3324f0326281a3294c8d7248cad1ba919f45f84829c0d230f681a466317264acd0e2e4a6a5e9dccc4a494cc5164f98f2329b03578992cc972b48d11e40972a966b2ca3)))))))))))
  · exact (br 97
(br 148
(br 142
(br 163
(br 99 (br 94 (k 3 5 0x7eae519304b1) (k 6 15 0xc1464b13f44ea2a4492245491545328ca1258cec8c9224ed62849344ed156096284e04d106f1fd4f9db0277119c2b36344fb1f292588ee305ba4dd3b43d1f68a332d)) (br 107 (k 6 13 0xbd5252d4ec89a6e96886aba9f2fd5f68cd39dd2c6895316e5a4957b1b26e504c18db2ca4a868ca1a9d865a5d5b4fc9c44d1b49c4f17c6f23efe2738749ebe46d31305453f6df03) (br 95 (k 6 12 0x495192569dae509087adcfd58a3284b1497a4e87a36d108c99d9f12f6346d270ced14f8ee2a2a69a30fb3aa6cb) (br 135 (k 7 14 0x4b4bd4ca365b9fa44da4b09625bd351524a8d89b49c5122a44a34bd6092546c86a4ec14c87f2d4a35896184b7440c8cded4e4793ed31312cc970899894a4ba7cb74555228c4aa5c7f23cb75c8939fa352065986c498b30d91fbb2ce819671f60b2c146b0a5cb7658cb97a36d1) (br 91 (k 7 15 0x2fe538ee7f2fe8f67d6f2b265d3c9f14d586beb7b5ea7cf465dd54b28a938fda4b023f5434665a34459b16063446b65cbca6966465096892f659766e9a624ca94b45a9ba65a5c609bb9fa589ec0d5d5264f1f25a65a3f37) (k 6 14 0xdd4e4c13f4cb197bf1967e8cc86a32494eca2d441fa2bedd3e2327ea7d2ecfb0e3f8c5345763f429d5260972cb346064bc7b698fd93c7d37))))))
(br 151
(br 91 (br 88 (k 6 13 0x3c87a32afa96ae45a53156d7e9520c26f315a55b49cda52a9c5ed21a692143d6698b449090349d1b1268fa5c46cf643a691bad8be23e971fd66c50eed724e9c8af87a5a24d2d8da3edd) (br 82 (k 4 6 0x182a70cb5c92284a74bb) (br 76 (k 5 8 0x16a62d342e5196295268accc112b609a28f98add) (br 70 (k 4 8 0x24d222cd8ad1274b5166a90d14992b5d9aec1) (br 28 (k 5 9 0x4bae4a93446d2cd3111f5c98a3c96add087a4daec1) (k 7 15 0x9340d4eb9244c52d49d2a46bb042ccdd5c96a2cd52464dd689822626eae4b52a4c134412146b92d4a93048cb44345666e9837d0789d378c5274c6750b33753112e40d4e815c895314916896a2cd5235d82150dd25cb3275726896a549822106d18a972cc4ba3edd5c96a5498223293315a22d)))))) (br 107 (k 6 12 0x2c4a521e93839c3cd32eea628ca734d3e1fabb28cb7b4e569311b49d3e5b0a54998a588e64b57616b0d464fd938fd8d9dc5397635ab61c8d349d0f498993f4a9306b23054abd1468da1ecb) (k 7 15 0x534c11454846f1fd66a6b14dd34c28d4d30531689661830d425ba28cd16284094b2724e53c0d96af0bd5aca559c2c4b9a6b4cdd3154e29ac537462b44b3edc62e9d2e5ad59344a71a26ee1d0e1967ee14c12929eb74316f6a5d364e3166f0f30e818fd40ece438cb3754e0a5c3a9da657e6f1f0a94b8ce28d4e9382cd4d58a131b162fd28d8a2e51912e3d94a93ab6a94c59623ccb28da2bf)))
(br 147
(br 157
(k 6 11 0x13d484b113e528dd40b2c52a6429d96b715e22a9f6bcaf5fd6e6597f431212fe1a81ce421e325898afd)
(br 193
(br 126 (k 3 4 0xa4b1d1929ac5) (k 6 15 0x908dda6e4c81903c9eec52afba719cc9b76d39ec49e24b0dfd751a281a7a86a336b2f6819828691f3917b4351960d0cbf0dd3453d6396f6b88f3457f1b))
(br 205
(k 5 12 0x49b2c62bf51b21a9ca865f85792e6b94e9521d2129abf659197ea376b)
(br 211
(k 6 13 0x4dc19cbf52d635b9812f56352eb34d5f4cb0c1a4a82fd2068fce45f8bfa7c6c86a42849729c9734b4bda187967d754f4b14858232e8fd2d3d21f2121cbf659fa53e376b)
(br 217
(br 175 (k 5 13 0x1a22f6b397eb1d251f40d6f4d07f4a8dd27ac25fb2c6ea1a81ce48c94d62bf4a59615397f1b) (br 55 (k 4 7 0x14f43486a32c150d393f51b) (br 91 (k 5 15 0x2e42ec4e489a653a95a164c639ec63a5c63d6cb7afe9097eb33048db746595f15) (k 5 8 0xdd4555b2079318e2729e8fa1e5fa948f91e87853a553d485967ea3657))))
(br 223 (k 6 14 0x17b0c9d24af47d032fe8fa9f6352d6e65d34fd4e4c9ac681c6ca290343672a190d40d8226ebaa96954f52121cbf658a6a8aa5cb53d2f49ec0e36315fb6b) (br 229 (k 6 13 0x10f53c435036097e4f5212fd968d9fa9f166315222c439304a52a4913d9434673232d4e43da68aadc5ed03a68a6c0e7229a9513cbf658a6b15fa52d6753e375f) (br 181 (br 126 (k 3 4 0x29ac5584d0ab719) (k 6 15 0x21ab9684bd91f81a1b394642f7654b5735bd0c68a069ea1a8cb0413caf4f8dd435196ed9f6452a21a95ba8b8a56b257d4f9e8a79089329d0e5357ecb0b3cb565a7a7b1b)) (k 6 12 0x1639343c526369c8a5ad8da609ba8a9672c74b4f5212fc5fa945a9bab1e2adc534c1584fda4a729ea6e4e4c156d15b8d64183497ea369ca2b7d)))))))))
(br 135
(br 157 (k 5 7 0xc734438a42d74dc5f9ae29d374f966cb29662931d6b3eba962fd) (br 155 (k 4 8 0x16ecb496f76b16b205965196ec534d53) (br 169 (k 5 9 0xb7a7b4f47d09161afa32c11aeb3abe34e3f2518afd05ba9e92498bf3458544d6159e5b1b) (br 165 (br 193 (k 5 11 0x1975ec9f57d966ea9cb7abfb721cc715f81a9ed7) (br 211 (k 5 8 0xb794eb72dfb35f453b5681adf592065bef64392e376ce2beb7c0cbd68dae57cb73f58f6b) (br 217 (k 3 4 0x9731cd72bf67) (k 6 15 0xd7326639aeb73268adf55932e35ade8f94e4398e14ed5ae6d1b5ecfb2e43abf036b8dd536cf6b1a24b95fb395f638afc0c4f31dafcb2de4b90e63b8fbf)))) (k 5 10 0x21cb705eed6b7a68b3dac2fed6b735d96565fa282fd1aecbc1d3ca7c4c49b2eb79971b)))))
(k 7 14 0x25b3906f56686dfabec14945254d54d812bd3b32e2a9c853d2d536b59f4ee5a32e12b71a6af91e8196b40da120669a4e4a8c90346582534b334c5ca1260962c77e82fe9651a0697296b1a9d37658a5ac74d32d390d14269a60a73031096999662bf47e9971917663ac6959fa8c94d2ccd110ecb81dac34dfa8cced6f1f2965e865a7c4f19d6734cc79d9532f4cb8d8cb9ba06d7)))))
(br 143
(br 137 (k 2 3 0x13731cbf) (k 7 15 0xc51225cac4c13646ca7a58cc4d10beabb3912232b2ecc97b252a34d2075f1bafdb38cb2bc3f6dec7ba90367d6f2bc9295a5caf2689973f5fc241fb63b38a3d8d3b9c859aa76331e5a197b1d9ca327d31818cb3f4b1ce6ea2129ca92a0a63035fc044fd674f480afdfb19))
(br 107
(br 167 (k 6 12 0x27e2de2a80d342fe2a80d0c32e7aac97e2cea1cb5ab25aaea9b81594bd32e022ecc52de4229b592fe2b1b) (br 155 (k 5 14 0xad946659fd4d81a8e40d76638bb93a875f10354cfea3dfc479035248ab2cff3f) (k 7 15 0x24f6754ca1a3646d2550d13a38498d72744efe40eee32f27b3b5e9f0d64992744efebba3c25e3629a8da8ea1adc8f152ad93afd2b14d8197e0bf1961a84a268ad3480a133993d7cb392621b674ad3da697f2123d8f2d9aff6722a426ce952765462a2f612b10a95191ebf302b8982549633d92884c953d9c8a4d65272ca5e9970927a5fc66862a7bf21cbbaed9729293d1e373f)))
(br 95 (br 163 (k 5 9 0x3f5392b48f2c6cb15a65c9c364d132c976fcb793c6c8aa9a68a728da12a3) (k 7 15 0x58d3b0d99295a65a87772b2b1a76565814ed63b7927671018d941484b1405fa1594bac5194256e1ac275525c9fc46e7a9ca76a093ea4c051524d9645486a629ebf5392be57a92cb6c885292af926cb0ce35adda327276b3aee3f449ab71b50e4f4f)) (br 91 (br 155 (k 5 8 0x8ad9449e873b524cb0794f49c95eb132d4d6297f32da303) (k 7 15 0x53d514b4b1cec49ab65d8de2a4d1194a69269111e579eca1a9b151263458a8a93eb24c519435153597f53d67438af32cc51ac5795287ba94f2bc2b4fe4ba9e1dd4f57b14dd18ed158865c34379672ce9e4fc6c32e9ed795e344c1afc667a2027e93ca1982a69fa910c73055e7b505154264327)) (br 99 (k 7 15 0x50d1b0bebdac65d4bd8db5ecba7ab3d7ca4ae696a3c7ea128aa276f2762ed3b565438c9598d8a4a33598a9434349dc96133f1faa19498d88cd0d1b3f67f4f1015e95e96a762f713254b12deadc848a9623ca274d6084fcf70d465fa425139c88093f4389f5925a955d43f69e47b5e9fcf4b18dc9c578a32ed9756c7f51e864553f2932140582277094564a22aaf3667337) (k 6 9 0xd13754d1156ea9abab0490a8281a13390954f4b14858a6ebf44f67e8193d59d131ac873f9674f52144ede59d3d486b6cb)))))))
(br 151
(br 142
(br 143
(br 140 (k 5 7 0x28e965dd84a5976b93263f4734c6965dd4c61ed2c9ab63da62d3) (k 7 15 0x2925cc0cfd584688a89a2b9515618185cb45fb391fac126e5b847e4dab1ccbb4b99f16e3157e54a5c4f17e5b1ba7316e54abcbba5857d2c2cd5e5fe4c6890c52dab5793c5796c2db567f256a3ab8b7d44a912e5797eab94e3bb155f172b78194755ca694a6ea9cb74dda7091a62e4a9304d18185396ab91025cb45fb31))
(br 98
(br 140 (k 5 9 0x10254d456127a9124f5b2b64092230a248797e5b95e68accabb1686a4f23) (br 144 (k 6 12 0x2245fa1e5191b5b9fab11096b96e87a646b8cb5ba1eb91269d95e96b446b95e87e0c2dcfd589224c8b743d722bd2d68dbc2fd61849faa79a351) (k 7 15 0xb732d0327ca72b62656956cad95244adeb097f71388a3264611c4b0a56b92fa5aaa6a22a30f2bcbf2dd222e4ab4dc5fa6f5b61451b0a4ca249bc8c4e4713f57e5bacd630916d60565526b615f5b5269a56d975be465252d40e8e9e95b4f6e256d4db08b7135032beb22b6a32ccfd2de12224b3536a2d1)))
(br 93
(br 87 (k 5 9 0xcd2a432b223f4a2224a996aca8ca7ad111268a12dd) (br 91 (k 5 10 0x4c5214650913d5955749a924665a4c53d81b4454a12a70d18da12dd) (br 79 (k 0 0 0x0) (br 107 (k 7 15 0x86a12b12a6892ce27a748ca1253531375a6a5a4f5110ab98875357349a5ba11195eae79724254a325251b2f6138d0a7d2551429671dd2b499195eae78310a26ae649a5a5edbc3761260a7268a6246499304fda8d94374bd8498248d278c8b3a4c7768a63470dd849a298a333d) (k 2 3 0x121374d3)))))
(br 88 (br 163 (k 5 7 0x40c5f9af31272c124e519256999b0925a132931dd6e5fa1ed1) (br 173 (k 5 8 0x1a3391276b95e5fc25310d12e58b54e125b85195ed1495fb51) (br 178 (k 5 6 0x33487a5abeb448796edd13998a9284991375a33d) (br 183 (k 5 7 0x8dcc457aaf3914e6bb22599a30909d5796e8797e425af51) (k 7 15 0x10d157688d79885b9ae87d4d6121e93ae6a246c5cd47564ec5c8d72dea6b0d4742930dd4f56e578a8b4d7e547567f2a25c8b4cf61290a9c46e626894d5a61243d273f481a1e7eb4521426a3971ae599095459a6e86bcc52d5c98290e345a4b384a622bcbf35ea383))))) (k 6 13 0x55d0f095409af09245312fa8c8f24c61e6bb44b0a6246cfd14555e4eaf96ea8ce58217b0f28d4b49cb935cd321a56c993064f3d8c8a6ad2334bd2a67b61644c89c45293a54a45711535184a9d21)))))
(br 107
(br 141 (k 6 11 0x2a701146d94f46c8c52dca94f527809275365a32cd98689cb14bb604b790d6c17a27aa4c52dd572f64f96f27809495153784901364c52ee3347) (k 7 15 0x2b628e8e214976cc252d40521126a3aa71926ea296c670b297a6cc25210d951e1286d173ee7a5a4dd35534bd1b25e8ec1dd4c7727b2b3390d4652e0ef0151c90c66aebb2428c9214658f27d721df4e0993b89eb1564a3d361aa2c9c314bb3661296a42365534d6325054d8690d0424b151a9ac586a4f414e5354b486a6b21b290d4e67b3f))
(br 91 (br 166 (k 6 11 0x14932d2d8d95f0128e9ea030d49421b594c60260c0ca7a5aa2c7c0bdab65c9350c6b808d13768e5d9032ee3f09) (br 175 (k 5 13 0x4051f2ec81a1a8d93d4954fbeac4237bf6ad5180b2e5dade526b69e94b5920284a328da8735) (br 202 (k 6 11 0x5495a5cc049d3151f12780ab646d21465092a5768fa1c1ada26e8b2c6d2740d8a4e8bb90ad1206c55da3e9918b4dcb980ab68fcd4182409d4b91353a8b6024c893c04d64e976a5) (br 67 (k 6 9 0xc518abb11baca4e84ac446eb2b6a8a93d0480a7a8fcd48f98a40d1b9a91a2ecc54cab221ad1374c558dc48d8c52ed324695b58a3fcb) (br 58 (k 6 13 0x5157d27a375625dd6484a8aa1cd42948d264dd56535808dd5890d2e58a315765be3f71084a9f715892746e6a4053d242c52eeb3cb) (k 7 14 0x435a26e98ab11669ba435913a9098a8113a8f976a52121bb012333d206c52eeb21259ba4259d656d49d45a09014f51f50e6a1a26ec04b11574b94681b14465a262aed1fb8884a9eb12a2ada7a8fcd41ac6180a7a40d8a242d13157759e5a645d8f610d689ba629094cdc4a7df5624053d47e6a2d)))))) (br 95 (k 7 14 0x1a2a6c0454b64c50d9a68d949843a4f0151d654e8ad28d8a8d08180881bf4a388649a071b2ceaba8e4b93aa36c83d9565795251c059a40596bd37ea8927ada7a54d392a75749e0335040a3ca32b451b4457b2e02a5055b15fa1fa90b64e221a90b650a40e4a5691e11b4291e9711eaf68ac459d774b8ee17215a5c4b8ee7fab9462af4554d5e1dc7f1cca340edf1f) (k 7 15 0x4dc80a4a614a9316130346468a4221290a3286899b7b4486a12dd5d858c252d4950d48486c658a133094b525484546faa9c644c9630d6c903262a4a830d495199e82b48f2cd3a166a52c61b27098c9d2d86c0d8b0ab276ce2f5595064e18a6590cbb4bdbc1df46bd9669592b2cd3b5727281957adcde0255cabd15530a984a03371254052e0c5569a3094066f6f8fabd1b)))))
(br 154
(br 145 (br 143 (k 6 11 0x454fd17263a8b395042fd4989a828ab6531139ba896d8d575b45cce53bb389c97298d5d535fa27011396697e18f39b3a7a2dccd4f59719) (br 155 (k 6 14 0x4ac92aec1fd7647a36a7adc972025da7c5b9aca6a37271035babc50d1b2dd255db1ca1abe5789f2bf1ea7d6c8da4a23665a075f5fd4f5ba4f97) (k 7 15 0x4f597030935fab62b3031dcfe2fd2e5d8bb4551e5595b53d8e57c594d981afea65468a23c8aafe375720284a9a9c9b27e8b71b28aafd722b65ddf4ad3f4bf5586ca7afd2b54d226ad9b33963868a5b5b4c4fd17ed91b2a0c553d8d8fda2c9c425514b5254f44967b1919656a37156b925465514f43fb571523684a3292aed8e1fa8ca4ad924b5115ac5a37154f57f3f))) (br 140 (k 5 11 0xc0ae232ec247cd72ecc5595719ca4b69031da33932e3f5b0b9344c78f97731) (br 132 (k 6 9 0x455470ee57b1cbf1478da56afa6e4ad5f4dccb8ab5c2bf1b31d37ad8d132e2b2713d3f4a8c96d30f) (k 7 13 0x11b4b458ace8997f1f13b2fe8eb3abea7b5c6ec9c92a367e8819974716e8d9971526ebb16e2d54165c7d7246cfd23e5dae5533111f3142e549abc556e43cb0979506faa991f505312de6e93c55960abb1e2b1f35d279c95f2fc9ba1ea3cb49332e362c48f9ae879ec4e5318facdfad11724555ba19969c90f8d9fb21))))
(br 142
(br 143
(br 140 (br 126 (k 6 12 0x31cb0aa66997662a1e538a74b58f4b182304b348da256cb348d8b6713b4ad23a2aba54663751456895248ca529d72bf) (k 7 13 0x995145f891a62a35ad3ed12e4294b54c9a25cb1c5c8cd63a144f4cd4ca3c246d1a29722e58e2b6b4a64bac8d5f5c6ae2e553b595f15339b0adc93aea9c89f1eca50bf40cc4b3b085fc0d0f49c87d2c4b90ea35c9395d45296761a289ed5d7f5d561a9b2c55ccba2aa6b089da9c6b2f5611fd8e23d9ac1)) (br 132 (br 126 (k 5 12 0x12754d3b0c71b67293a7659d6c59e143890258da4b0a934d29aa3a569dc8ca5) (k 7 12 0xc53744f95e5f98ea313e5357e539c428d8e5f9ec6ea14c28b94ca3ca2a6ea08dd594b59e8d15b53d314b9172dd9c9855a6c211ad11a2dd2e69ab71025889bda45fd6d236285cd358556da626cb96389ed45815c5bb2510f55ca7a88c6b6a6e34aa096a9729d522e4d15b8611c491224b96296123cb91413470a54b3652f1eafcde4ecb)) (br 104 (br 126 (k 7 11 0xb7a8b5b2ce89a8b2318ea29734d2b6c2a9a91e442fd66265854b96744e9a4b583490799da8abeb22958c1a9b8d3165a2c55756e73611795865a56dd9536729da93510f21e962408a2524a94698396aeb31) (k 7 14 0x63972b2a9e918fdab5742ea46b2c0ca9966b2a9f0f0a949e922342a67b414b6c2586a257d3b98b04524a4c0d6e2e6a298a274d24e9baeaa693d4b6c22772740d0fa095157e62cb18e6099628ea355c5c56e6993607f4c902c898258b4ab7c2b1e2a28c5c91e57d23a2adca2abe0739)) (k 7 12 0x1612c4bf18a699bb030fd639ba4d9a662c4ca4c54a4a7243d039285b92b26d8eb97e85cbf5222a2af96ebf658cb44cc4262cb31572a9093d256d32ca94aa4a6e97226f49224a91ba65ae6622049eb1cb913b51ea254c4d2740e72c1))))
(br 135
(br 138 (k 6 10 0x13b5c95eb70b72d95e81b445b8a4adda254cc4a4932ac972524a92e6622e68229254abd2d40da2c105496e5eae6629084c9fc35aa5272dda2cb2434d) (br 98 (k 6 12 0xfd2453d49492a6f0950465c84426d2548b74ed853f5625cb2668a42b316e5cd3454521244b984962dd) (k 7 13 0x4d9125c953312fc9910d989665ca4a2ac55b3492b1d824cc6509092b5cd331e62a0a126885b88931d82929fb312fd092c2479327ea36d1a392134498b051b3f6cab10bd1229d236898491b2dc9990952989492643e8e3412b2449533118e98a8719608cb2651b6890950c5bcc4d1292a0b04a497b1b1692ce126ec95633d)))
(br 155
(br 99 (k 7 13 0x21484a62bd4ed2d0dd254b7282b99c89d97ab933662524892644297ab9908950b0ce65a5eae5620fe44d2444d82518995256eaf29b3b262269132d688af4ecbd84c544ecbd849156093b133412c49d68cf42e50a3b97a2f612bb) (br 107 (k 6 15 0x15249d2157d82304b76043b4ac9f8a8c14c68ead88dc848aa8f31b2a76851539ca6290cb427d9359e364253192af44f46f53d8a8aa8ecb) (k 7 14 0x2373d56d152422971514f3d29a454bb4f6bf6f0b793ed18d9a747a481fc6f53c8f3bc54b78c1426bea9cf55bab88ab456958455e2b214c4b7a8f099d8a58a3a76d166a631596915314a765adc62aca484c18a8292d1485328495315274cb3156eaf)))
(br 107
(br 163 (br 104 (k 5 8 0x113115a4c6c58a2b2d4ec5b9822edfa9329e3791e23d6e5bd7f53e367e98303) (k 7 13 0x214dd4b49340cb49ba5ad8440d6e409979122a4ca46a6d448dd048a9764e4b749562449253f4cb54cc44fa9e7ea5a5862a29a4cac53d2bebb456722764c93ba6ce6922be5b17a71a0b0458444d46d22e64657cbb4f66228ca7aed3d60c6462a2a5a4fd256bdaa7575cd0a1633d504a6c9d2b48e922c54116958a83492691b48cb648d26163253f57a2fab3c6ca6ade0709)) (br 147 (k 6 11 0xd11095ba86424dd9298242636b11199ea9c4f8f6a691246e466eb149eaa2ad8c1494fdaf98357d4fb7892cf55137aec549a212a449a28f5f468b1cb96085ec24d18d99715) (k 7 15 0x11b4ad235451527a2258a5851b8aafc4f465c56763145bc565640e462aeb12069697abb1a2c55949ca6291c56374f2324ee2a4ed13a8dfca997a49a0695a7640d2b4ecbe40c9e1771b3f4de50d2b5ad3b1392d54d2b50d3b5b88a9fb3b40c40da29ca431ba7dbca89134ad3bb78932e48dac57e2333d5469f6729a44d3ba892b9e93b48d03535392de2a2973b4f54348e9f5f)))
(br 95 (k 5 9 0x5acf4a294ea9484d12e4908b73f5a2b11233f4b784a422dc8968b1425a9dadda265a4315) (br 147 (br 87 (k 6 9 0x152a734486a12689fab10b7304fd689babb102489fa9096e589a2c51a29098a54890b74d1609612ad9715) (br 99 (k 5 8 0x60a4284972a72129095168a7ab10b142a5a5eaec254892e582305a211296b44bd8da1315) (k 7 15 0x8332c81dbd1b0caa2a367771c5da36b7d9c6e9193458a8adfc46d6f514b9435a26090d90a334f12357cdd629762e62a3f0b946d624e92d1de2a315766f16269824ccb689727f34e2a1628a92ed1375768f2367e8cb315150ee2d8e68da76305975f3f84e9727fc783f9fb09272c11327ec86de256c131ec1c8465c251947a9c46c8f2762a344dd5d897454dd628a9305192cd4e9f))) (k 6 11 0x55c58ced2d5049ca4a7ecc44ec3ba9e72a090d58b0413f3b44d4e5dc645e8b13bc2429eafac46b23c899fc893b8899dc995d93ad1)))))))
(br 107
(br 94
(k 6 15 0x11926e638a3a7b195352da2b0423d5fab95f27d8e5d8b92c4c13654d5067f250934ba06cb29e53c6f23c4face378ea9291e9fcf47924aa7a7eb124e2e5192152ebfa3a424652124e8f5fc90cfd771b)
(br 88
(br 95 (k 5 8 0xad49c365a71d4873fc6c8d95a126add5d6f030858d91e97) (br 167 (k 5 12 0x3648d9b3154b531063ab2a9ace90d245b4b637011154b5318d95b03080c9ca9316366096f0d) (k 7 15 0x5b95a8da4b032ae4f136a891355e8626d43bf84de3eee5b84c8eb8f2ae4e2078f2166e8f2ae10dacacaa69fd4755e064058e534b74e64e0ff0358d4749c5e51d5731c55c9cde55cc72fd7cb2a36172639529bce5433051b8a8b2932a3ce468b2f1b2b612968559531b3061a5064b3f)))
(br 82 (k 7 14 0x5c95ac112aa49125cb64d118e4dc9d2e6060f25196eb3d3d7f27e362dca69571b5f8c789c043f9365b96553602898d98dc845153f31e762ed562b4c132d43af8b2c05324f42fe3765b89154f501acc64454bb4069a26e93c04acc54518be9faee370d) (br 76 (br 160 (k 5 12 0x236a8a06a2a5a90a1b4f17c8f2026c98a9f0bba8975a39b33f) (br 178 (k 5 7 0x1827f26ebfb5e9f2874f4fc90a729695780a134d) (br 184 (k 5 10 0x344bb24d794855b4f4d924aabc0440d7f49d3e9fa9f4d) (br 190 (k 5 11 0x10944c8f2ceafa4e9f2133f5fd4f28e35881d1d5749c63a3c9faf88fbf9094b5219f90d4b69f59) (k 7 13 0x1514f490a12d940490a025d1a2609b280a34a497290a7296a4a8495f2074f80d349ea1a35ed94f91e4b6fe4f67e49c8f206afa4e9f21b7f21290a7b3fa6ee4a8a7a495b28091b55d253a8d94051a365394b525424afc069ba121296a1a8c9254654f4352d80a439521a96a4a909214e52d4950929eabc069b89))))) (k 6 12 0x1318d9969cb64c13152d455252be5fa27012121b268a1cab4eeb236509ba8d13657e484bf2a2558eaa6a761374d21c93ab73b2be8432caba39278b12e534ab8d976c520d0341)))))
(br 95
(br 143 (k 6 11 0x2a701514d13649f8812bca3ab9254e54d81d042dd96afa762dd6da69faa50fdab8f64795a65880a62fd4b8a34fc73a38eebd1723d91e5b95ab1) (br 163 (k 6 14 0x2aefd0435edfa3ddfc8f2b4cb19621c9c7eac6569412f64e4f1b23f99c73149848d94f5393f519b3a4a66a8a364d11a2671fc97163bf2dccd93c6c424b95e94aa3) (k 7 12 0x1b29ee5c8711b237975894a5715721f2e579ac24a8db6562529fc6caca9ea2a364c54651546da7516ae55d25bbeac2b93e338bd4ec572129f4b943496ef6f0d95146295e81a0827c9765c04ad314fd141405fad95e815e5b9ac9f24d962dda30111b338e6578ff155285ba36d10e24f509505fa9cb656327)))
(br 99
(br 143 (k 7 12 0x16f3b5b4cd05c9a34d5b9460bd58dbccd56856ac4bd92c242c4bda89822a2b12f64b132825e8cd4d8b3ce49baf85be9b094c496d3c4e5314b54a147394c5254b562b8d8d6f0105ca76b1989b22c4a584844d5d9ca5698d36024e5454f6ca4c4ad5ebf419b57a09827e97b19) (br 159 (k 7 13 0x8c88d4649da389b2748db78a6a82c142490a2643ae4ff1514d13e59e5c4351c7f4c91b424fd4654a23292e5d475be8251c435eb64519252830d36509456de2e45cb653d25a9eab4fe28c7ed5d1ba3ac486a1256a32ab846c551942672365572f6362c64abb) (br 155 (k 7 15 0x9dadc17a5f5d88d2c4360bebb21b2e10edeadd7c378fcbd9625d90a9d9b21774921458b64b2ceebe7f2028aab65d90a51e9251c58aed7a8f1b2366de364fe364bd5da7c524d92f6361b31544d014c6af4f0d18a8938bc9390e0224e2f10db209921d5a59c04c14f4d93f962af) (br 167 (k 6 11 0x3f496a62a2d3563202a4a331b11b1ca2aab8a4c04d9ac91a21cab57d62464c13f4a4c6e822b71b5e949505212931544e9b27) (br 171 (k 6 13 0x424a1c548aa134717523313a3915147472eede8f2de8a94d49d395149cc95313f42c4ee6c97a66c04a1c6cacacb19a3d7c406de6c9625beb6af) (k 7 13 0x5dab76733e29b27970f28999f58d4658eced78ce8d93b5bd1c28d4359e7650d155365a5e8a32dd3e4548acb53b132d92f41fa26e385629943b396e9f93dbca38a1aed97162a089a454fd5e90a2ed1596d1f1e29aa3cb4a3af6de8f0b1166d9456de2dd6b50d39adabc5169a405199ca362c45891a6f0912cd624c93cbd13d2c5b24f6929d97a5f2c65e93e8de5caca7a428b12ed7a8f2369dd9e8f5f))))))
(br 91 (br 143 (k 6 10 0x13d15e5197681ac4849093f6ea40f22173393f5254b6ce9ed3484a2a3357513243accbb1dd6728eae29a4ca8acd3460741) (br 163 (k 5 9 0xb1d249cc0d3b32c514ee286995355f4790321ab3bfa9e535414f53f27) (br 167 (k 4 6 0x46c5054d4f941b391b4656727) (k 7 12 0x265714ec9dcdca521aa296349e6eaf0b15ca8a405159bdfcbf945536b6a1a76256af24aa6c0ca1ceccb9bdbc6593b2067f1763f13e4e0bb52a9aa0c9d3e29b0d213375795bbfd9c80901274bb4548093a5da2b374c8bb456e249d01b2901454bb5293b2bc9c9fa8dc9d635f11e3bace4555e2ec21d5a32a567f05c9fcd1628fcb78fe359766f1764ba3c40d3b80a2b7f22a84abe6f57)))) (k 7 14 0xa697b0358c8ccfc5ea1c8ccf44fe12b7a0367068d34bd9fc4c2273f2cc89d4d455bc47ab87ea333f58d53282a9d5d6fb38b3cfd0361c32d3b572ef6f1cd4523d2e3b901345034249320684ac468a13150d1315fa505965055a9d084a076f7e881a2add60881d048d2955b65aac44d754f5fa81d143469a52862bf5630d9394d15b4320684ce42c76f8a98acb080a64a52c4fe32cad4695262909b6c7e6eaf)))))))))
(br 132
(br 88
(br 98 (k 7 15 0xa23c91adf41c94a365598ea313728c53ae5be5991541da60769294f1b17d295fa14246c8cdd1b4a4890caa0a52b96f89726ca96b8df41d1b4958e990b329cab2fcc709475154f25a521645291eaa226e99e44b9288bf50a82fd) (k 7 15 0x4c94983b5cb3152df292bf132c71524de15793f44d83da4683b5cbf1a69b208225992320e91e94d2a3569146b5bc8d331e9217eb4b7cbb27c9911e4c8a6c744c9446d2509747c1dae5997e41c55639a634c69a0e478c69f29cab2ccbf3d9467ea8412e636b8b3669276386398cbf24e6a194511c84d547b4b2250cbc8722a93698a3a76c72ccd37e936b9))
(br 80
(br 93 (br 79 (k 4 6 0x92b1d2318a69cbc93a0f211ba79) (br 73 (k 4 7 0x659f48f1cca5334669fad7) (br 85 (k 3 5 0x97adc8f3f4a3) (k 6 15 0x35ca347c8f8771ac7d25ca597834a3c9d29c832647d13315294973c9072964237546b706f5bd1f6391e32c8f6b92f3f52128d6f23)))) (br 138 (k 5 10 0xdacf4495e4b913ea18f631c81564355b94654d97611a663a64ce8cb102a998e9bb4e7b4d) (k 7 15 0xcd2fc91b5c4b8ce7e93223727464a93f596598cb28d6e156cb5f98ea71ae559ba5987ea9d9663a2416ed728e7a2ccc76682cd6e9a8568c9533d65a74584352645197efd2a5276586b5b9ba13b2327cb729d8e1036154d45694455e5a71f1a6638c75196e24cb76583b8f3073748924a4631cb728cc0893438d651b2e4a34cb731ca318e2116e794c8978c7a396ec2a5cb2a8290c1c4be8f5b17e65c8dfac5)))
(br 72
(br 105 (k 5 10 0x1359ba362bcdf5c98ec50b9204a54991f1f09762a7a92a9a5996a3694b29) (br 110 (k 5 10 0xcb28cab2bcb314649a36659662e49357b153326c8a94748d8ac7) (br 99 (k 4 7 0x2251527611b252653e4556e49646c5) (br 101 (k 5 7 0xc518a5f8c5c89444e89d1cd8b4123e9e835ae47362c64b5) (k 6 15 0x22493093455071724ea6f235188d10e972253e48c9f13a9359851a748524692c6cada4b295f8484a32b9724eacc35146419262493a5f1ed234548da52bf5bb14b5)))))
(br 144
(k 7 13 0x27a64569b0b149e9692d6c26515b2b723628834918f566c2253275448d26d3310ac56e84cb147ed44a7a4862a6aab57d3b9ea244da7a4c9fa42ada8125e44a6e5853a26430a9341628316d232d841139d24ec2a2a9add50652b9)
(br 160 (br 92 (k 6 12 0xc2b6a3e9bb150cd4ec7d2916e4fa9c69952930a23ca96c514bb093242a9a5b6ea534f26698428cbf1e4cd4994e81) (br 102 (k 0 0 0x0) (br 64 (k 2 2 0x7d132dd) (k 6 15 0x314fd0c5b086a28e25cb332d6e9da46c5208468a2c52c8614fd628b8b16da412b2a392761329613f4c299048ca2993f58b4910a7e863b153d18a9d4cc6418e53926874c86f9045b94e49a6546dd)))) (br 64 (br 92 (k 4 7 0x659ae6ea4d290dd545be1ac871e5ae63a9d15) (br 140 (k 4 5 0x34c7d2a29e93a991966f98e47d7e89) (k 6 15 0x6518e2c33d144fa9916ab49691448d2d64a89093d44ab5da4a9ea660bb5b9ae6fd857994a3e8a829498294295160431d4e8ad85a916532152874f454cbd12dd))) (k 7 15 0x1127ea4a79264629128d2a497899438f24bd725153354b740c54c95244cbc99d2d3d6e8dd1e8992e7226692f21ccd2a51a18a4e8df32d12274832f0df32d3b4b0ab29dbe639ae65afc4e95ea318e55b3424a65a24dd97a7a66984628bf33512691a615f2f28d8a11e993f63228dbab90978ca468a86b28dba5aaa4a351)))))))
(br 140
(br 96
(k 7 12 0x12f28d1353a1e83b2cb708944e528f9761ac23d2611d6e7944ccd2bd4e334bb65b7c3352f47a2611239d84df99889ccd655468a19b33a99539e824d1ea9cbcb748d7615f2f22647a7cb725e9ea26932ec97882294f2899c652d70894f9568994628e3e5ba46c7)
(br 92 (br 98 (k 6 11 0x2b691cbcadc4ca309f6f96648d5e32d6e48d076390769a442b29741d23438f237e5e56e26810794b8a334cc783a46a1133b0b129293341) (br 83 (k 5 11 0x9a9eccd9da5e335565bb7c9f2822dd654be6225d31a89414c652d713ec7) (k 7 14 0x10ecb0e24cb5c37d0e4f8f248b1ca0887abb85196622244d4952256c51e4a7ec8cb30d738a943350a7ecc6669d09799a713f499da81c4855f94697b2c91b1c28d6e97b4eda34c91b34ca052e757e35a5ecb246c7334651f51232cdf09232cd3334e2428ca9d3ac7c4ba4e49c1c652ccc3d9666887cc4a50fd55d432de6291ccdae838cb4bc83887e442565afd673363e93))) (br 80 (k 7 13 0x51afcb709d4592e5192229d0f398a7584bb2ad4a89b2c47d7e32e0e28a4eaa6cb5395659976cd0b798a46528a51fa87a5f3153879335135d84ca5cb741d2362891c94a2a65319eb5c38a4a9992f2dc9f8f97641d8ad31faaba0e918cb2645196e9748d07628fd4e89f2acb75d94ec7) (br 72 (k 5 10 0x47d96669368910239b145b9a6658e24d839b156627caf26cd64788323cb31c53a99) (br 68 (k 6 13 0x6599a63a64659ae7e8538567eaecaf37c9b314c74ca045a52341dae6597166832a26d713acd4c9c40a794bf507215ae1353d6599b31) (br 64 (k 6 10 0x53b5c9b1076b9961959d69a7a7117e699f432e0e4ba46c51072947d5da3e4d94e1c4a74e89796e970d3438f297c1ca0c8d8a99) (k 7 13 0x49544a93347d1d44cb144c889a65076b99a528c535c8f31cfa5114e4c851952931672f18a63c8cab289644c9413f432966991353a3a835d3251629a4428bf3164a7e8c54c9e4274623353db4923a886bc8c4ea950747c4f5254e9d5292eca7548f27109d29cbb28733d89292af3a0df999c52db0853a52d732dfb31)))))))
(br 144
(br 96 (k 7 15 0x4a5150d72d4b331d6e938934d8b51e5133d22a9ed8448d3d449c45ddb44553d448793ecc44ee2a45551ac8b0c5491ad64996f3d54692b489ec3c5c5536373a16f3749ec3151571394b742dd515d98e31d27999592662aa1) (br 92 (br 138 (k 6 11 0x16e4d9a79d052c51f4baa9ac88af9aeb754cabb08cb98a84269a634d8a79175bc8fb4116e224490b1a7a56449c455d85be2dc9f2ae0edd) (br 153 (k 4 9 0x12d644a15e5612053126e97c6d13) (br 148 (k 5 11 0xc89347d315a54b4d29948dda5410a9cdd4349dfa87de487a26dd) (br 168 (k 4 6 0xdf16b1351362c3c57ca7cbd8afd) (k 6 15 0x3f5716c46ab0cb59d644a16e5495a449da92976910f8ddceda5b7224494b49c93bf6c249e935b246a189f57e0e89a1e6fde441eb6898fd43d07639662c32d675916e5495a5bf6f))))) (br 76 (k 6 11 0x9b2cc439224d91b41dae48d3b63b142dd51645795b57609f83a26bb2c67a998c71f48116f618a83c9fa5db5c7344c89a6d8aa1) (k 7 14 0x4a44289da5e918e2df28d8b4918e276794a48962d845e5493cdb41c4f2949295a51b2d5133d292668d731cdf3f51331049d847144d0f6fa36246df34e0e4a546dd1ae8796183a5e41e9a14b07bc9fa314146c2a68a35894da0b12493f69222a4569249ac883aa2bb0715dcf47eccc544fda4a75153484fa4655c1d2f1ec234926286acb18a5396299bf512a1))))
(br 148
(br 96 (k 6 13 0xc726c1ec9f585ae599366391365a2444ad26586fa4c895aa833d0936b9664d996638cb44c945391e674b4a824d1f5256b93d659c4519366b8af26cb1878792c4a38a8932054726cc72ae26dd) (br 88 (k 7 14 0x9f25c3510c5f4544fa24b309f2ad274387149d7257b7421c9b3753e49d5e1ac578f6b91dcb36fb4c7e89398a8727655abc495fab49525058a912e5be37d253f5a6bf2ec3144e8d4498844922ad89c5756f897c3d321570f40e4a50d278db5c3f51b62a7a92a6212d2250f4718a25a7d72c7) (br 76 (k 5 11 0x9714edd29515051a068ad86d20c88ab7525526a24b4dd309220c2b4aa34b5d453926a8a8e82b9) (br 72 (k 5 8 0x32cd326cc54b48d06fb14c73c8928de9d24cc5a083eb2cd331e5ab9) (br 68 (k 6 13 0x586a32d3744b4dda8ae3691ba6398a790c2a88d732879a1937312667e96a1ba5ad8471494fd408205fb61d08cb308979c45ad857519725186e249549a88cb07ed757932ed25ab5e62a9) (br 64 (k 6 11 0x1251ae9ba4e8fa1e43d4e8ab744ba2ac50e2a686526cd75e52532cdd498a925632b5cdd26cc75383ca26973751526d8ab9) (k 7 12 0x3744953a62aa252904b49ba5a8c5496827e842a913a490a8a62b94e976629a46e9fa3744994f2d13a53927415c98418a851f43287a9db4941314325a5915052d3747da88c21ae5acc4a52368790f35d26dd45552711ae698a76e8fd31c498b094ad7539c42a5ae1952524d15699ba63cc450d256b8936998f415c86f9ae549c58a79)))))))
(br 98 (k 0 0 0x0) (br 92 (br 138 (k 6 15 0x286cbaf74754ca3e253b1be8dd7d511426e896b3575566c2b734c639ba69a6ca93223e8612c6821e87d3cb3a29dba850a250879334a1141c4ac3cd268792873a3e9ba71) (k 7 14 0xbf3f4dd226d731ca897e12747698a3b4e1e4d9075865a10fb4a5b4707ba3b1cb30a14b68ed37eac43f5635b2a24ed951b10f5f8a16e569a599a8989b3f56232d122dc9b2fcc7538cb1968dc3d273320696a1e2dc7e922878f65b946bf6f85893a53bf5352dd8e24abf24d071fa548e22a47a96a25964bc54adc2bcbf7ea5a99a1e93126b1699bb1f)) (br 152 (br 84 (k 6 13 0x37c9b34c21cab245bebf23638a0ed7083c95ae21ed72451269a14fd1965796e23cfd43d8f1fb5346c7311497a365b4ddae4b5335bd3743d1b2adbec1) (br 80 (k 5 9 0xb48f28f1c45da8cfd09bb5cc73c8d231c9b3f512226d21ae63ed692c1) (k 7 15 0x1591fa8aaa28f977491766906bad52da191a35cc77e8cd4da243c8535595e686a8a6a4db5c7e966df448af0448f2932edbe97a0e8db5c6b966c109b449663c976cd0f2d3389591e437d1f81a5a8794779525bab1))) (k 5 10 0x26cd70bb11ea2a4dae63a844f4796b98e7d14e499762662da6e8db5cb32ed6231d46dd)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 0 := hmem (92, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x420040002000000000000000000000000, 0x209ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x400020040010000000000000000000000000, 0x8249ffb2400000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 143
(br 141
(br 99
(br 169 (k 5 13 0x12d1fa7534e10901c6aae9f97c9ed9ccd27a9fdf4a0abf8f1364393f7edac9fa7ac915a2f4fb35) (k 7 14 0x1012fa64d9493aaa9ea97290b733565abd04abac64f96b350b9252d1324d90a3092530193941c49a72dca5b692142484ca5fa58d6d2d66b6b27e9ea320d993b2e53eda66a136ba09279ae3c29284d1460c85159b95b16a404bb2d56ebe993459485ed254d958a7e4ccd60c4266e4d90ab724e90a9e84e3ca7b02c5ada66a12c1dae826449f2d66b5f))
(br 91
(br 151 (k 6 12 0xbb8ada68cb599416ec2413a5da5c40726959fece40eaeaf95f55e974532ec9826e4dab4aecee9ad65a99356cfecfaaf4f) (br 181 (k 5 10 0x14919b6526a4053593937849744dec647121525661d8eeb3a5651d3cb5) (br 175 (k 5 10 0x12b4d460e8aa7ac67f17140e8aa6945a0a6e9ac9c5065694a4f6f0a6983374d54b81a5757) (br 199 (k 4 6 0x49c9ea3377127a5ab6a7d0535) (br 205 (k 4 10 0x4dc6169aa2a32b8cf5494d41deae95d054f) (br 211 (k 4 6 0x4dd272dead983abd0493ca54f) (k 7 15 0x55d275bd5b4dd6332e9bc0c9ba6a94d9cb396b2b26e9f15b55d4da29199aa7a49d2ba09359bddd4f26e9ea124f5714ad194064e56d094ad6f52d499494549e6aa7f2c4b577ab92e4064e9aa52a7efcad927a5a569ba9fb3)))))))
(br 83 (k 7 13 0x584b124f01232264c984ada58c847eabe2bec1ca5019386092280d16da525018985f8a2a51c4b11bac92449384d9c58a0248458a434964901659096e9d44b64260a828088cc84712c541848a54d57d426da254c1406265f152589192a58264a4e898ad464dd32612cd) (k 7 15 0x59ccda6912d78c088f4d3d967b49538aab69fd5cb3b0e6599a2d8e6870daba935af94556f07272c6a7ade9f8c1b44d3b38c95bca2a42a0aee9fa27355b66e4fd375349ba9b5f504a0cd4afe3ca6a83839393522ac943a7c3b906345124a9664dcd15c9a62d7670ae43d5d27152751124ea1254b357e97))))
(br 126
(br 78
(k 7 15 0x12946509212a90a58ca5228db184a444a5092457229452c65926ca7a56d841748caf29e9bb234d5b2122dd46593510dd94a3a84ac44fcb3534a515add5c8dd588b92b532294a7a56dd2fd1964c841355bcbec729cbf18e4914e1094a1ca5252d4940ca2909224dadd3b5c8c7589272f55331)
(br 99
(br 108 (k 5 9 0x25a94dac9ea1296a522e5578cc8c589baa532496a2f35) (br 88 (k 5 8 0x11d484c1325091615cca42e54a5ba462e65a5aa6b31) (k 7 15 0xa4a3284ac228a62b92462e94a5bb0425c9f5bafa9ab443054ac91315ca1260992a70c1324d1b78d1288c93e92144e2e23298ae5093043eb254e611352de62608b78ca12649a26b192689d45c88ca132368a62bb)))
(br 92 (k 7 14 0x2762fa066c8fe5da5d6717647c9c9894a304b16c9924ac412b5baa72ce53a4e4653149ca529e0669946197674bafcb293b58cbb909b3171092125692a2098379269213065221521306ca12e699fd03308d65394b49ca340d62b7) (br 148 (k 6 10 0x2c414aa748c9360a12cb0a7b594a91a6ad90b356ccb29cbf8c89dcfca548692c90b748c9360992304a56c8b723c9729d62dd) (br 71 (br 169 (k 4 7 0xaf0d92ed5e9715e81a1c9f1626ca4317) (br 176 (k 3 5 0x1194c4d12c4ad) (k 7 15 0x169544992628ea5658d2b9ea969fc2468d24c927a9694ad91b2648ad848bbb45518c89fc658298d14909499891942531a2e9c98a92264c1364c9a2a6b991324896260a42649b21ccc128c64aeca73668b8b1a26e95a464952f4a52b68b7d))) (k 7 13 0x10327da74fcbb52c9745c245a24c85db45525e8912a59214f194c5823248497f234d5b221c97182a70cb8cc5d273986cafc498d626abcb707368aec48ac260a62a71d85da1d5749d17192bf192b7248d13049194a9ab6460b24af45))))))
(br 151
(br 129 (k 7 14 0x1bab126469b44c13657d262a09a26c9414c4d947d144789353123326a25496e324d92dd41afa6a2bca72dc762da5bc24c9364933708d2a4d384945425b2609cc3761226295424dd64941585096ca746ca5a2a612608b734d4947662b90c95b8c9366a2af8bbaa73125da729) (br 105 (k 6 12 0x2fcb92de54e8aa8a5a9089f2be964a54527721c3a9c485875390a3dd9c24284cad4e2fa9aa9cc629ecf570bbd152195b1e4f96fb3adc54c7390a5b17) (br 165 (k 6 13 0x871a2b729c544c9464b7479192a4b34eabc2dd5e23d2b5fd4e4314e4f26e2bcb74e9725b0eedba2e9b9cc2755224d6ba889d5ba329715223c9d1949f2d56ebb) (k 7 13 0x356c9a3d372429d3262dae48b854d150995a8c45ebe5155264ca35b8b7276a9a47456acb59cca3a889b9fc8d26f6d2de42545774756d2de5a2ce8b8a395d1495d844c549a2a5a908b7534dc4ae1254e429dababc45ea23193745ebe4b56e549310ad305655392e5bd152dab8b9d15094670ebb))))
(br 101
(br 171 (k 7 15 0x294872a49ba9c21d3a53adc13a5f4bf5cac31913a5ca6ea923b2e05bada971713b035ba5c0b93253a4c91ab721c5ba3c5ad6e37a5c47a9e067f05cdad5f81acea5c9c5c94e45d5f48d7e2073548f6eb1a6ea32c2504a0a6a9da9913056a5d4c4f49d1e54e6eaf) (br 181 (br 81 (k 0 0 0x0) (k 7 15 0x1294ddb2908ff2704309d67cfe5b5987616acff0cc6a5adc5b92f6f043acd8f2d4ff632cebf54c9392729d3a243279b9279489d29d37a592714ea5d7ede5dda74dca75bea624f9367d876ac5b54f965bd53d19295f53726f4bb3abc5791e544af4b8479fcb90fe5aa756e3654f03)) (br 186 (k 5 7 0xb094db1abd8726a4d69b032325b9534b15ba6b1eb1a965867727) (k 7 15 0x4dc399674dcb7b1b56cf95157cb7585632db2d427265870eaf094c64b7b08e6464a951d2c326a2af96e9a97d32453adc324e298cd6c30307faf961b194d0e75fad89f2de9658c7352da30a7598af4fe4e77271532ce5bd8d875785bd847328e964b5351929ad8606584b0d7dd772dbf6cc81e9d9b63ca2dde4f891674dcb7b18971cca3a593525a9ad860656d8f58d4b2ced1cee4f7f))))
(br 96
(br 171 (k 6 13 0x29eb748c5192e8ba5681864c5d2b4fe8a8f16e64d84192af29d1f53192918c940d6f3712740d6eb92a6af92726c2e96b5f6fd67546d6d095f1d62e1fc96c04b15b9199192146592c7) (br 84 (k 0 0 0x0) (br 181 (k 6 12 0xd93246396e49194b49cc63a639916f8b16eb927e98a033754c29c7747a6e569366892e5c85cb44c95b86cb4496ae4ad26e95c058f61) (br 186 (k 5 8 0x4694d93a32a509f2bda26ea4c689728ca02668995a4b9a6add23) (br 191 (k 6 10 0x639925ccc56936449d4a4996f4125b01096ae4ad334d1528d12e501464cd5b84b96ed14988ca259361) (br 196 (k 6 11 0x648b45b8c9639245be2d99202651cca095abcada98d14af8c9a88f753202b90689eca35292626c80a7ad13356e2259361) (k 7 14 0x52ca725d034652719a1fd274649b648a7498de91a3c514c719361a89365b51a8ca8c2c499406f2b49925c894b4481ae51929ccd326c2b711a4d8c78c8c727e4e1fcaf2eca597727173035be9c90ad26ca020cd47946a524c80a3266adc44b26c39d246499924d91a1fc9b236be5a4c92e5035b931484b99381ee4eb6a32a524c689728c94e66adc465124db26c393)))))))
(br 91
(br 176
(k 6 11 0x322a4a8a425499bb4484ab4b18b631d2e51a964850969ae49dac70128a98a6aa796a45567b28b9405193262e456bebbd5d29)
(br 148
(k 0 0 0x0)
(br 181
(k 7 13 0x3b96681864c0d2d4aeae544992a5413450132dbcb7e2c58d2152d276894e56b1eb3967370fe90aaea58b7a5b2b51a06b90f2525622c855cfe5db45014c89acc54925b2124f015c84d69b2149d9261468a5651356c9ac65ddbe12c7)
(br 186 (k 6 13 0xa8ae2b4a42d15253104c962ad63c24b19214264ea5ae4b1c044d6e681a56a5884a9ed3aca5ab1c9a96ab2e8c5ac0f0628b2b40c77bb9312a52b8b9194064757) (br 191 (k 6 11 0x2575f5059b22ea0e0d770b8cc4dd56e8a9ba83652d4a2ade9bc8c4cad2a4a6229693cc5695257252592344ad26e12516034d) (br 196 (k 7 14 0x109404c92022b4dd4057dabb329d149544992a54134501b7a5a651034ee2c3754d648c9848bb688d1425534528a96a969394f45d7757d232469aa4ec922eddabae464a625c96384a9296a024b42ea9f414d56528a8aa5b1708e514bab2d7c96c8eaec7) (br 201 (k 7 11 0x4d4a5d7c8ac8ca2a2aa0a969ea5b17232849926891e505729bc0cb2a2e91d9c4f54937612989315253d242dd6494924298a12a4b1c84a9337192b4a1296d15a25a54980884b1d4b49c52e2eb3b4d734d) (br 206 (k 6 9 0x2923268a8f27a9aa8a9d145af9198b92d91b1ca2a9693a5ab9247371724c57184932b490940d2da4884b1c9d5144dae642516034d) (br 211 (k 6 11 0x53d1760d2313db9a564de47b12bec1a2e91a6493a9eb2aee95abe8ba46ad28a9bad2346125c93d648a2b2463c24b9989b9614b590a922e6034d) (br 216 (k 6 12 0x28b3b48c2e642aeaa284a5b6328a2e6c695c9c9bc0c98aca5a95f5954f6ad91b186ea635fb996f2e6565cd2b8b88ccac5cc0c77bb8a4a134540d154b64757) (k 7 12 0x17d4dd4f25b232ca295153762e4d565bb8b5af880cdd2d91a648b919b2a9e5a937918b52df23b998353d2337ab44f54937612989314f4818e349292dd649491baada936f62d7d212a0a93372f2c8d15a255531325692bb09137212c6b7d25722e549132a4d8e034d)))))))))))
(k 6 12 0xc72fc44951226d226569bcc0434e026ea82b92f25ccc45aca54d52363880a655ed114a4d9a615340c9fafa942946f47e3c939a757cb56391aa8dacafc8ede4997f09)))))))
(br 139
(br 128
(br 141 (k 7 14 0x4f4b4cbd2148c4bd6e4794e3357e2ff3a25c8f2ff1e4bd39c093e930c13768aa094f9c85fc9e7a2de5e9093991b2c4f44564e69df5a12a58f2e853d658f2592650c47c9c8d2a54a50e46d909ba7c8f2fd2f15269d9e7aa0a42bd) (br 156 (k 7 11 0xab8d3b9a4cb78e6b1a96518b728c9969cecc719a55847ab45395a2754a992c431e464996ec16e97eaf052a9c5594edd2e5825490d14a5397f754f4af5194d4d51548c4794e5594add2a532d911e0af5729d6f4b8b63995716eb0dbd5e172b7d5ca95193557c9aabe96cb) (br 138 (k 5 8 0x53c9f2bc63ab42e553a1aaeb0b049b98e57adc93adea6aae5189d2ad5ecb) (br 147 (k 7 12 0xaf1dc0e20cd5d21a2a7698a7ac111eb797227c732268f0b94bafc5babec2cb0b747b3ea79235fc91d3d3e16edd5dd3148d5f4327aa29826e90d172c14c526305313756e1735b514dd4c66a2f447982d92a4b91c49ec654b2f) (k 7 12 0x49a7657adcabb042bd5d546c625698d15532e6ae69d0c2a25191ed92f5761525cd16af2f09097e2b9722dd1e9716c6728aafabb2c486864ad826cda163d7d4d65e152a8a1a8c95f2f504a2973354f5974b)))))
(br 108
(br 140 (k 6 10 0x24252a83390c9a8acb2f093324a55390d4a9a25cb049589eb44b99194a64bf425e4eab94648d5e4d606cb) (br 134 (k 5 9 0x1231b32c3248d50d8254962acce493ab296a4751) (br 110 (k 7 14 0x13d5297238d847ea364cac491926468b9a1b044bd3723ccb46d4a1d45f5b53d59e6b411434ad3d4554193a7691a6e13b93cf4a2d0448cd5fa24e46b04fd9c8c1345975908d4dc4deb2a295f5cd0d822bd965be3721) (br 92 (k 6 9 0x2f3451233512260cb434e3649d9697983215a464e3665a5e9dace5352d60d04afaca5a54d48cc1bca2b39) (br 74 (k 6 10 0x2de9bd34a6d45852869bc85151fa29491a6b0b411436096224cab9fb45a88c11a24898377182852a248b1eb22569bd66833d1a21ed15498d1529936d) (k 7 14 0x12620ab264a475124452d048d82f8eb934ed675293d9a86d1d4791fa7d047c6ccb52a1452a34910caa929a9ea5ac1ac85365a93d6447a4c9ec8c9ecd6a24b47d2148d33abea5ac12c642d126a4de42536a22447d19291d14344bf24636a899660d64b0982a8ce67a89))))))
(br 138 (br 152 (k 6 10 0x2beb92a463972224b9b0b04529824485892681add72548b937593390dd34cd12e6c264a6e326a74308d8195e2e64ecb) (br 104 (k 6 14 0x1fd5b236ab99643134571ac2a56eb12eca6aae9e8b993a76934d4a9a9aa1d444c92d4dd355cad25e569a8d8460aaab096154e869b99721) (k 7 15 0x585554dc639844f6b25495ab097249d3b4ddba2e657a5a9d99a7f19aa31ba66d5c5b94ec79cb0417256d853d9cac49e95ab0d4460ada08f31eb2919265bb04916e8fa55ca1a733b2f439946cb5cc8444ae29e972196dd90aa2c9))) (br 158 (br 104 (k 5 10 0x304973746095a2c99254913510ea5bcc497c641536da8a3a5293f4b662b1) (k 7 15 0x254adac96ea72b2a29628924c26cb76eaec1cab2448d214a5ba473922563312a45f893538a32dc29dba868d3448fb39565512fd5e2753165a76c90991a42da6f592a58341139a291e55a1a3f4a8a64913253a304b74e58e31d7719)) (br 93 (k 7 15 0x4f25e7f5fd3f40cb6a1a98cb4bd0fd6895a0af4554c56aac9d11ec7ab8c950491b447ec66065e89bb45614e49c953314365b5108f6be5a3b9268197acfabe67d3e1fad12b55f790bd9099255d2f9884cab291b450d225391829796e9ccc4ab97b212c4a9326a36f27e98ab22dd59a0a32344894e49b94e66b049c96eb12a6a365) (k 5 9 0x9ca6a649533126289123325357e8a95bb444e4bf91a6a5bab49ca8268a470d))))))
(br 107
(br 128
(br 151 (k 7 14 0x464bac9c8649c9fc9927b7a5c2e49d27cc1939965bdec5b0b94650d4bd2c1ec8f32c4324ca793ade7314e49d192f4934c91e5baec8c8434c68c91a5bded9f5db26b793e43696a30a72ed5b48e4e518a748cbb53e3232d6f1b) (k 7 14 0x2a663c8c91c6d3b23690a776f2fc2a67f6ac5bd6cbdaa6b5dbe36c195734e774f0b7aba76a5a2665d7c608feb78de30557af8c150d3e57cf60933950d1e5f8934b56e1fcc7a3c9f6589f2fc5fdacb72d78f32c63e7acb9765fa73238dc9c45491b652d4ed8251891a5b272de918ff438d96f37))
(br 138
(br 101 (k 4 7 0x2da93b052129e93c650911952972d9) (br 141 (k 7 15 0x2533f53ca0cdc9aa6e939570c15db56ad94f3f5bc94a334f3a9775bd274df26466fa55d3753d6f6b09cac571304fed5937ad8b1304b75dc8ca1a6a5b841b4236b64beaf64e2fa5ba3c9aa4ebf5beaf83) (k 7 13 0x1612acbedbc91cfc9da474f096cd5239faf61d8d14fcdc5c8a548e6e27f2b44c94a42639732717252cdec258d23162c74dcb9abb04a78485b244aa2d12b2a0ae5834d0b93756210add4f53126e94a24b9465833917a9692755c90d349bce4afd0f264a521464a197b09346a21728c983391a7439dab44dd4613b27d0a969263bc9cfe585294dd76699230b9aba9a9ccde06b7)))
(br 108
(br 151 (k 6 12 0x1acbb066a724e5261a4254950cfdbea325d2ae69a4e29cbf2c4ab218d629cab5d9bc9e84cb4e422ee268689993889306329313a9ba361464cb4e428ca946ea92a8a7a8ccd432e4e51a7e5da3723) (br 101 (k 5 6 0x5bc91d3d5f23691cdc29c933f93e69d5f27d1f27) (br 126 (k 5 8 0x9fc6d3b25b1346489d7c68a7a89a32466be9dc9c5ad778da6b4f) (br 141 (k 7 15 0x252919fd6f56c5beeec79654f5354a475a996591cfc96ade60d232f96f248bb52d6f3a94f4fd6fb3d5c4da465653f48e864fd3d9acdc4d53f09d6f53f7e5f8dd304de295354f86f27f6627cbfd385fefda727f3664d6711eb793f83c784f9fd5b2ee4727) (br 96 (k 6 10 0x49b74d10856ea5ab918e949439e9a25cc8c93a4694c4c499274dcde2e8a8ac290c9d374ae9a91c349fa864f6722e6af19) (br 81 (k 6 15 0x2333b4ad1350d8f5fd2360d775bc90a32a1a4689d7cafaa24b51348e873722691919486735721b4d) (k 3 5 0x1511c4b148541)))))))
(br 148 (br 151 (k 6 12 0x24e69886359766f09f4fe867ea325d92b4fd6727da611e5fcfc7727e4e93051a4c8929ce2dd9761a25eb4c65c9cfd9086597a4fae4912c53a9ba94939768d996b7) (k 7 14 0x40cc75bda766c305af3fced2318e91a3c9db36cf839d0d1b91a7c48e36989fabf24e48d27a193b48e7212719305097e8b12ef0354d2360565526373f27a4c5fa4ed039c99623284bf52321a9ece5439fd7c5c922272b94492327e93609a227265a3691ae45ca24914e89dd0c96ce51b58d3c4ee865ba062a3039c95340d9737)) (br 158 (k 7 14 0x93a6a8ed445ed045ea444d5325196e0ccb756ac42b4b758cc4505331915a86832d4e95194dd2b6729885b58e324c5194488f498819273950562c11034c9822655a16e56c248ea65624bcc14494544d0d4993ed1) (br 168 (k 6 15 0x7e95ad110d4d92a4b9325196ec125e4fc5f1fd5f53cbf4be46212ad272b4b04de9a88f4356eb118239a1a0fe51a3d0d58a4c2468ece499425628ca741bcb760a125a499525411372142562a7) (k 6 10 0x12344d375bd675fd5f11e5babeb7c9c9ca9244932505315c85bc8531505a20ee932f6132f2364865eb5a4e44ebf3f)))))))
(br 151
(br 91
(br 128 (k 6 8 0x935cc5dd24a7891b464f2d24e51cec48d196893aaf24291aae252af4ee4e49e36dd04c923b791e7f9395b5bc9329c7f8d8992a55ecb) (br 148 (k 7 13 0x20657a945ccc4275215ca5c989820a9868ea84c0cb114e9b91e7f2071b59b2452ad249d3bad966988d32bc3064ea59a77326260a8d262553130576d10d31fc972ed263b8c92649d2c55e2bca734d279d9213f69215a931dcb128b498db742367f1af1ab99262a54ecb) (k 6 12 0x6ea4d494b46ea8a4654e9b860a9e1a304ca4c50958858c2491325194ecf45d8fe4994e4653a48519b089d248ca0cabb2768a2753d29d2d9bd44b9)))
(br 95 (br 128 (k 5 10 0x3993f2715b4c52327e4ecb17247d5cab9225c962ad0b9aba8c898a9a7a8a56d23939631b) (br 102 (k 0 0 0x0) (k 7 15 0x2a48d8e2c93449e857a36c94795ab109721d722b5622955223ca3688a71bc936588da3cfd07b53a8d932914553eceab8b348caf9ec2b1b64e2141d5381cd663d8d13694d57c9c3dd5c69ddc434ba9aa5d1e4f5492e2a8a8319236d129294ae5fa2376924ea8d3425c9f93a375b15f2365a760cf5712144922a71269aa4615a5d46d9))) (br 87 (br 128 (k 7 14 0xdd29cad26463d824a966538d129ce22ccf63355a48d96176772cd1f271a15f64295a5293854a7293a958f899372a293c86d64b5395353791dbc54535909294364e8cd2c2323b63c4f4ad3a9b8919dc3b4ad1f57) (br 148 (k 7 14 0x12753c688c16ec74b79769bc25191a221add36519609fa518d965865a9c425135390e93a6e7f2ef6632cdd364d1d09bc60e4e3b92e9b89d2c4774dcd64dcfe244c1365194349d53976a5166374b359d0e364dd53919304fd4b89fa62609323291ed134e4e930479470d4648e983315387f50d273f5ba2c4a368853c9d96c9) (br 108 (k 7 14 0x49c1f6c28c9a286eac939669321a466a2a71824c9fabb0d1909094d62654cab8ca1b972dab0a3286e3455cd389a1295a4e86e0c1ba6899cbb89a324661a95a473d08f9e9a212a5da9ccb27a84b74d189a56375770e36d4ecaac9cd190921345099183464f21585695261b6f) (k 7 13 0x28ccb3f54ec921248a82992a519119649bac13449ca92a0a42146ab585534dd0d688654354eb110d689ba568ad25458b747e90a56a6e47b46a2344dd59cad139479569bd472e3771a3452d4252b49d2143706344ad08f4dda25694f51b7847a6e86b449511a699fadd2b6cabb)))) (k 7 15 0x324515713f58248ac284a82326633d2c4588ca39957486de4ea8b51122a2a422f4a512dba29493658d31827ececcb2630364ca4479774c5966e973012028c8fd0b669976304fd3388f3f4cb1993f5eed77d237674ec9ea3351af90143484cf48927a44e4d3b544da4049ea824492b0912b212031b25290c3532d9))))
(br 95
(br 147 (k 7 14 0xb129cb912d5c93b1523a9cca5011920bc9090c689ac4b9127f94929498c92a54e23c9356c974c52327e0248c6d0ac36edd5f2bdb21b4af48d3b8ab2c9ea021edb723db24e5795bd4127eb1ca468aae9ac5501af814f5f6cd3515cd93d3449cac5019189ed6c6cd349ec57071b1434e6529ea028a85aca51540491a2aa92e596123014259aad13d6496268848a83190dad12bf3d2e5b2fd) (k 6 11 0xabaeed929c9cc5491a73290b1ad8fe2445d1c5264b88528c755accd53aae29c438af5b48c94acb5fb3c6c2c5924252324719122b96c895b653d24da2fd1a6ad))
(br 91
(br 99
(k 7 14 0x14b4ad3b27a1a2af8a97680d34428eea495ea5a562be469dce458976fd13f1b2361f64e21692b9845656919fc9196243578b14dd159dd7c06b9bc54bb2c50a23c6b1fc808ae454ff5f202bb04f17c8fb7901afac4ee07f2ee6f5f2d8454fe2b8d6d14049d2023593aad57d5c55d191acb12bd2d12d5c962a49929ccde2a2c5199e891cb5732bd494ee52214af2453a2ae55e4e7725a5b5248aa3291abe034f)
(br 167
(k 7 14 0x31e63cee8ea5691d5c8aa52359634b2f64a6564fabc5262a4ea031b0549669cd45622bcb119669a4da715e96e0c4996248c8e52257571a269cb4af166bdb2c4ae5a57997b3257a72fa8de6c4ea6ebea378f25aabc8d5f8a8935cd2d2bc57b74cb57c4fc8e0327)
(br 171 (br 87 (k 5 10 0x5bda30ed2b51447a7423cb14f5012ed7b3b901276ce4f65737) (k 7 15 0x3fa74b92831b0cb24d034e9728d8ef5f0fe32cc61d96f13cd33ba5681a3c8aa021060f94e1da148d83fb4546339767740ccbb780ee7f46c6725d03b7c553d4047e5bd232f83b87695a7693a07151498aa061dd2b40cfebb23a4ecf41bcef01af82d4ad5d9dc3b4ac9714e5dc0d1f37)) (br 175 (k 7 13 0x4e427d454e4cbb190159f26bdabc5ed5ee7a92cfb26b1aed03101216924560665c6c9d95e8196a0fe5d9a6934ed031baaf9c98d2d54522aaf17703a68dd345fa8d82653d3f91e9d152a71234c535375613fa37012bd9727) (br 179 (k 6 11 0x25a65a06c7a776f123949768092d24d0332d9b63c80ceedf27065a74c7a9c6e9a70193923525734b4935da7c4849bb0509325ba4a4a6cdda240596af) (br 183 (br 155 (k 6 9 0x13d176bbd2429abb68cb4b1a973b0d12b6f64571e344ad4fa56af29a48e3694c0c40cfe35af6909612b53d4e94ecb) (k 6 15 0x9f40c3baee57a07a35cdaf5fc6595e2bd2d32ca75dd3ed1863236659dca7c7d0c80a2b2b07748d9b19d6346c636594596af68193ebbd6c59a0627d034aefe53929514ef3b)) (br 187 (k 5 9 0x33e14e8088f4e9779f93a7c4eccb40e4f7f0ee0eebb479452748fc18c78ef4322b4d32e6eaf) (k 7 12 0x3bae64999681c9c2973b53b362e51b58f1e479151033fca50129cbb13a53a029de3e6e236809773791a7c95a969d8374cbb0a3c9dc371e0c95db74a6891aec3ba1b44cb17691e7e6eaf06ba594e40d764550da8a020912d5635115b3746f2bed63f539919032be77292d68ca47011295854dc6922bdc564f7f))))))))
(br 99
(br 155
(br 141 (k 6 12 0x9cd7d274d6b65395b5fc9fc1b645ed276cd942f612968a7a4a731513e1274d5b3594e5499fa9f3d08a8e2d92f6be27aa0b64bd4b64f01) (k 7 15 0x1414c501123479463653b2f7265ed6d57efe5f5593246cd36ea080e3c6f2c77757ec32708995e8ed864f7b5b45850d6ca3496a7e47a6ed611ea5ac7275ec8ad444551d4ed23938e2469bcacd7eaec10d92b2378af569fc631c480ab29baf8ab95ea49b323435294b6a209986a2691b64203591f87637d5c5986f53abc8ecb45665a57ab64f39))
(br 167 (k 7 14 0xb12b67695ce48aadeadaa28ca7a94962c11b258bf45ad533f8beb64bd5acb1adc6c4c440477b589f47901c7abf6107f2bcae37b1e91a0258d5d825cd2d1375713e43a3c80e3cad2e6add7e72232a0b65297e84db65572f4141d5dadb2ab98f3ba5a7f57cd393eafd6e3727) (br 171 (k 7 12 0x13d2bc11e27dbd7f57c91abd333913d5bdb2246b1b66a2ad9414ed9352d7b8a8478ff595aca5d7d23808ad58b044251948db258976adbf447a46afc6c2329ace48c91ac146e2a4ed23a88b2a9b1346e7a4eeb73f) (br 175 (k 7 13 0x1194548aab4465299ca8c565cf9ccac2529ece6576b2b25dadf2313d538fe565b258a0221a8ca46d914eaf13a58cee72404b14e55b2704f46d48d83276ca934d1299096f918bd2c48cafeb5a46d917abb93bf422b595146ad833f8ae588d146585ad8995d93559d4f276c8dd2e5015e95b4a6931b) (br 179 (k 6 12 0xb78de4f90948d3b9fce449d2b44d23465b22d7275451994927234ad5896b80b04b592956efe4f53e19d6b5dd3d544b5c8e7e5dbf4aab1e48d8f4f852652a72ed5b1b25dddccbc8e7f1b) (br 183 (k 6 13 0xbb4f50104b4af4fd336b63d234ee4f3913b485239ca8c1d4495458f60c366d691ce53b1b28ad364e2c493b651a24727236dac122636529919299095b4ee4efd) (br 187 (k 6 11 0x2bc479bc9f0d94f5292c45864e89a32a760cfcada7657ad63d835b64b11274ae7aa8a9e7efd13ec782265f6c8ee3a99aa70cd53af45eaee7f1b) (k 7 12 0xc2a62a6a2b7f2aaa8a9a4f50127351c78ad5793f63176cf94e4f846ad6c157d2c21da79683f21db25e97f23d4d46d3f5b2b723058a2ac13f6fe4f860a2b7f3dcec9ca9a7e8248ead919abd8d893ce4a32fe95ab6c1242fd13d24f5b29db25b6925ec6ed614e29cb17e92b9cca460946b59fad9534545194d673159d8d9274b158d3b2727ea367f2ee473f))))))))
(br 79
(br 83 (br 157 (k 4 7 0xfe39a72c13f43385669d0ccb) (k 7 15 0x14347976bfaea3652da6a06c13f45f5356cade648eb1b1fa1b499cf89e56ede81b2c0ce3fe4c5e8ad82a695a7e8d91fabd4788cb64bd1d63610a609526713a329fd975f1828d9967e91bafe6c609fa9c8d92f52d13c5b2b4d3a19978f05db64c90dc4f1fd036095a7e8c11d63783)) (br 101 (k 3 4 0x655056d2c315) (br 126 (k 1 1 0xbb) (br 86 (k 3 6 0x2253d4e49d53515) (k 5 15 0x3f8d61f86b33afebab754d4e512345393b97f1ac9341b04286dd4e43f60a545854d24d82b3)))))
(br 75
(k 7 15 0x571ed7f66d3b2d78f50d393f51b1fa8d9bccb19632ea232d9a8f0b9aca7e52a6a23cfd32f1e193608fcfd32e761676feb91b379fc5894e365669188a9b25d926d129cac983258571d4bb29cdedd20258a2acd608dd28a49976d17e9770fc8089e1d84edad3b48d664a501bda06570779da9d96af)
(br 71
(br 77 (k 0 0 0x0) (br 83 (br 102 (k 3 4 0x3f9231515f01) (k 7 15 0x435190ce3facc3b07f609fa69cfd0306f24ca5374c9609967e83f9fa28d846ca2b2114a49992c12c43b7d07f59876304fd34e7e81887173d1a575f14b4fda34aebfb366d8f1b25797a969977729aade0d01beea46e9922cc3fa038f40d96750acb646f24cc96083247faf8ae516eeb30fe31e3d036595b51)) (k 6 11 0x4fc4f3249fc8d036eb04648d99ca9ab3182545a266ab46ca7afd02baee91acc278ef8fb798f358b32275f3fa06cb)))
(br 87
(br 126 (k 5 8 0x28ab0cf4a2a329e976650d141a323e92a65aac569216ea6329) (br 101 (k 7 11 0x3fabeb7e65af0b6652129095264a74a287f48652a70770ecd62be919dcb33f92144d3d4650d53889acd67166b3a763b13eded910d2aca7ac8a720c6b528dd57d3b4c5779a92943647010559dc272771ed196715) (k 7 15 0xd922509505012c49fa9c6ea546c99290acc418fe21889489294c8aca462ea44852942a4ee3fa649368851537a1945b5a9add0774ae6f574a86528a731bb2906cd86fea68f6a1c354e5a86e99c7b10a4c91a49d8458652399619bdac435b28ad3566c1090a12dd20226576d133515a19374f515276ae1236e96701424c12a4cd9c8d14569aad)))
(br 159 (br 141 (k 5 9 0x2c4c12b694a324a6ef67129b38ff9b1b24a6ce3757b5f1d4cd) (br 161 (k 4 5 0x7e8fc9695c5ea5a6f1fb8f) (br 126 (k 2 2 0x5ad7f) (br 156 (k 4 9 0x90a336b66d8f4ecad242569ed7f) (k 6 15 0x206c91bdcb6fdb3b0aea3fb369d826e6f339768192d1dcfe64d7b52c5ea5ab9aed031fd86d63654b1cd031fcf622b7763efec1))))) (k 7 13 0x4a51b19252c34b9206adebc40ed79f4ec305431f95a7e96f65e3c95a1c1ccbb1fd825bd5a4f5fa305434e4fd9d8958f6abb04bdd0d1b3f6ee304a1dbcfdc79bc1265e99c3f1ed4d55cbb60957366363269db653d7e807c73609fad91dc4e8adb264e6e7511d53b3996b44d939b8871dc3ecb12b505b2658eaabc6cff5f)))))))))))))
  · exact (br 99
(br 83
(br 85 (k 6 10 0x1fd251ecfd41c2a9bd0f0c11ed124e92abf11292a268c879608bb839fabd0cd44c954c9fa1333e94a8aafd213f47ec4d82a1) (br 97 (k 6 12 0x10f08ca8c7b8fa8e93ce4879332514344d0f2d86f47cee49d1928d5ec11821835f69c2763d5e8f3f51b) (br 157 (k 7 15 0x7320cd307e3f8df998772f494a327eabd0922ab9162cd5189921f5328c7eaf43f84eaf398772bd661faaf27d067b133132b320cf66992c45906698df19b0f27cbf1be5f8fa5b1fa60883234b6589343f1be1f8be5f9dc9e9631f3d98c305073f4f669a266f) (k 5 8 0x11a8f3f436906c12644f4bf44e8e262609e5192febebd2d6a9a0f1f))))
(br 93
(br 94 (k 4 10 0x5596ea120ea387e8f91e2ba264388744d3e9b) (br 143 (k 6 11 0x28d1327acf88128cdf494a8ada92a32fd43c8c7ea8f5324a5188948ca57e8a383a7c41d363e89b3750e21d46a596266adc5ba4a295fac3) (br 80 (k 6 9 0xcd13cb128c93afc4c91e929fa50d2383a7c479326f2369287f48c99838997e9193f546ab136264fab7) (br 164 (k 7 12 0x28c5329a55c1c8f2dc5d1565bbf4618dd2ccc22ad29988dd2cca20c643ae5628511b3f68e48cc39389f2acb7838fc21cab2de7241c8f64cb7a69fa21c6f27cc32dcab429349392395a262de0e5b2463796e6195677) (br 171 (k 7 15 0x51a1c6f30cb717eab06328d0e378dd6196e55a142150ea99865b95615085919565b9862310ea98de6196e558c449ebe5f9232dcab6fa0e3f0fe46cfd43aa6379865b9564d10ea98de5b9865b232688fd43aa6379563756e69) (k 4 7 0x4647d2cc98b7421c3f2664637986b9))))))
(br 88
(br 95 (k 5 10 0x6315344dbe47a367ea1c478c6398962b9821fa87144633dc8c9da3e509fa9f0c1938fe319faab) (br 80 (k 6 11 0x272918de55a8c519569193f1b13f0713950509a384fce5098fbf428e463793e8f08f20d3b5c8aa2462d0fd5e08543d66358865794641d650eb7) (k 7 13 0x5bd596153d3f4246ae9d8b255c942b2871450a2dd2541e3e10e84adcd29512734cd2145593bc34a3a465baa22e8b737ca31465ba0e7e9a676494fd063a4a52b748c32a568707ea1d5c56c7fa1a0f3b4292741d5e41c6fa4a83e6c41d6e61a464fdbe3eb90c32dcee37d392dd073f46f9fa5b9d8fd5781daaeb0add0737c9ca6aaeac2a8bf63ed1)))
(br 78
(br 95 (br 85 (k 4 5 0x37d1b24631c1c31a8cfd) (k 5 15 0x3c9163e93e49d1e3b9023f98c4b0639195c6b1bc871fa83aae93a2a998df43a769b)) (br 80 (k 5 9 0x871073f646bd4ecaf1bc2560e519faab10e359364550f41d4645523a3833a8cd38fa66b7) (k 7 13 0x4f60e52c644847944d56439868925257c345596e579f426cb75e90a579212ea42a73315b62a26292a42bd06290a1493abe521f43eadf4b2ded8a8ccd263138fae45787d5b9861134866694af48522666c7caf5ca3c48d6e6185b5a86915c7b4a54647c6908718a3ea0a1572950a308aa8e3ea39ee72479237e8919a71f838ab6fa36d1)))
(br 138
(br 53 (k 5 11 0x13e3786fa6d5661d0c23e86aba728f9be83d448d2373510751d1b37d564396e699867f) (br 48 (k 4 7 0x8719ab93442acbd6fa362ad3b3360e4f58289) (br 43 (k 5 9 0x17a87a3e83a6c8da0f350a5a4a5268c9c98a3449d6e27b2760a36304bf8f8ab6fa0e7f) (br 38 (k 6 14 0x304df46d071314a68ead88623a674310747d37511826e9a25504ab0692949a32710a9ccd428692c2af298a345593e14255a1ccd5b8ab6f82fe9284a45313445fa863628531375827f) (br 33 (k 5 10 0x4d9ecab1bc8730c60c9d35234668a14a8285a2b746cdf4397e7f) (br 28 (k 5 9 0x1334e4df46d0727ac10c32dc52cf52a304df41e4246cdf438a52859a2e49b2bca148d7e7f) (br 23 (k 5 9 0xcd236872fc8d98222cbf28d3e3789b4d5563051b6190e89) (k 7 15 0x23452529609a2988c1a8a6a93860d24d14c4aa46d1c2366333131614bf4da6a93c7c618824694a11e57a52dd14ad12e84d91e4fa151f284774a81dadc42a62265431b156df438b92859a21c50aad7e7f1473486f96e4c9833b3fa662fc6fa0e60a263e5797a25))))))))
(br 143 (br 53 (k 5 10 0x20e3fd4c519064f55320cf6318ff3b1be8730cb7) (k 7 15 0x4e561424df3f5071e46f8df84a0f3d16e83b3431afc8ca4a839fa1833937d0744cfd4ce46226a391991bf4df0fd59972a3a8d0e4cd13226632268b0bf295fa60a8c834f860a4e9ac3d1961a24518a344d3322c831fcd34f89f37ea63d82651260ce4df0c64fc1c9ac4c6fccd0911944a26fd918fd618cd5b95c166fd23d2537d3d438f227e26669861be2cdfa87334fe61)) (k 6 14 0x17ea8a4298a6c959f4a52455649d868523293a869ca4a7e90f37d2713c6f9ed2b2dcec87a4eaf079374bf4f90e37556bd)))))))
(br 95
(br 131
(br 143 (k 7 12 0x51e0cb0e4c24b67b0dccaf8a39dd8c5b96197c0d2316e97dbcb32465b9264f9033f5962ae9aa5f030f668c3d035328e9796e918b7b790fa9a3c5797627d46218c64ec5199687adc9fb1aa663d2b62d5327e4624d2f144cb2eca3141ae87e55d02b99475f2f606b9) (br 138 (k 7 12 0x1be81cad5b2ce59c6c59c9c6cd638d8af55d0346c7ba1a1f531318da4e46ea69f07f0d195c0d27af91b43f1ea9adcab931b285bdbd53a48b721d4d2d8932dcab534875094d659315ed1ca893163c84cad674f4b3c593d2dab9be99358d572eb0352ca4c3ea73b) (br 93 (k 7 13 0x18db30fc9b1374d5dc8d9cc21a63b196687093d6e3619d9f21d63a3a7c2335f536a251d3d27a6fa1e368694d1265952b5ca068698edf2320640d3e4353d51d0f2f212ab951316421cc878da4e10ebba5693284af51c4e24caf28c762e76f151cfaef2b6dd4761c9cb17572a3273192728d3e1433398251d4606ab) (br 98 (k 7 11 0x484b0adb394643d9562ad6b8d91ba9d6c9cab24d632a0de4a69414952752d394beb76f0ab435533587e485392bd0248e373d156b79fa3f5bea5941879652f4d14e6374729aafa7615e3ea4c7b5f502b786fa4c31a8d3a4850f55d03256af28d5751) (br 88 (k 7 13 0xfd3989f030712de067f25e9dc3c9da46df1562ae5e256894e67691abca59be93a373d0ab81a96879be9e895876a9a06ab57dbc4293a6093b578c137caf9ed943f95e1a2811ae068d9575b0a73461eab8932af1b4ecfe26d3b2968da4dbf47) (k 7 14 0x2c66352c7324d1b1819d87695a5ea3063559464d839956a99be6328d4e43d4b55d1b37cae28c5b8c69d3586328c1cc635593651a74fe0e6ab28c9f08532d564f9469d4490f2367f1cc4894aa32bcdf0ab245be57946a749cf4b3))))))
(br 111
(br 145 (br 147 (k 3 6 0x5ca8a4d63686a2c77) (br 91 (k 5 8 0x1169d08b4e98c6b236499eca921aa32662fa2aab) (k 7 15 0x57d8f27b5340d1f4bc8fa6623e99a1ea654cabd3913b785050f1f3168a86881a4cab256871bd5c2bb5318b454350e4708f498f6315334f68a869dc2ec8b438f65599d1b17a9d87e4ecbd32d562e5455251b4358f1fb5317639b572b43886a92630ed534acae2a4a554ccf47))) (br 91 (k 6 11 0x48cc54e4c4814e8872e491589b44c54e62962499567b0a99568da5662122a7136b1275729e89b42491629a3152661caa29e89b94a3e8a962c1) (br 85 (k 7 12 0x2ae854ecbd32c95898ccd2926b1581a1c95a669da1e25687a3aee27076ab92945606958dca98af95a0640d2fbb91928f2b4395c4553a35976671294560646448a6cfd498fd155195ea9c53593455161d89e319434ce5727) (br 151 (k 6 12 0x7755d4749c4cd135388b33a4e3b9ec3d92c4acf6572625894a4e8a5305315387fab865d4f036dc16d4f8f54d572b85753e8e2964e93093448af29cf6548d14854a4d4a94666287) (br 157 (k 7 11 0x9b1cc89a2c99953398775183ba9c8755e267b22a5898a3f15721e26a1a064b115458e6454952959618a8ca4f29146b9514b7a1e29f0eabd4cf6630ce3b87332d0e6f28a4e94a2bca5438a2a1f0e1dd45ab8bbb8eb3d7d0f55d4e252a2a9e8e4564e93) (k 6 15 0x43c44d0f43d5ca89fa81a1e43eaf8759c4c51546d33afa1e8fa9ca993346d1f53a4e0bbb1c7d0d5cc734cc8dd4da311ba98ec47e2aa6d9c8aa628b2625cce699cad0f47))))))
(br 135
(br 138 (k 5 10 0x2fb4759ca730c5e956346eab74a45baa694d342af16bea52cb252c1) (br 98 (k 5 7 0x670bb1b1c43198655a8c54dfa869478d84f9950d2ad6e2dd46b3) (br 143 (k 6 10 0xc32cc49a2661bf4a30a6d1d5749d86cb1337ed4c24e7ba6a622c47f59adca996ec115b2954d659833b) (br 148 (k 7 13 0x1ec3facc81b049d0892ccc192a9e306925754718292d266268d444eaa45e946539476096e2c34725e9ea9cb765865b04b392c642d681d6d96598cba696e5ad4d60c9c54ca898258cbd1214b5b614c12ce322c54d29572fd) (k 7 14 0xa5952cb28697a9a4da8d1b49493adc2dca4d1e9a25e61d1ccb2dd1b9894a1459eced1b2ad825252f54c9da4ea5a12a0a6347ad8cb2dcfd306a2a7131a893b54e7a46c7251cab60d2f54c86277414648c98252a9c9a32d032b8a530531359534ecfe2771934512276aecc498a94894eccc2dca3a6727544fda68b746cfd43855d0a81c951b3f4c1558b330676b1)))))
(br 143
(br 148 (k 6 12 0xa551e7c5193c8999c29d7751e1d6f1fc61b0e49aee43ac6af33ec3ac6bb07f2a4fd3165ea9986534338feb33056f030b17e98327) (br 92 (k 6 13 0x52d0305791a5e61d5c274931766315e5d9fd962732327c3f30dfa47a1cab8ce55d76a5d1c52986518f6a713bada9a92c9c9182f4db03989273dadc57cbd5b8a4ade9a28c81ade7315) (k 7 13 0x25314a4a72894f444a7a60a3262860c0d13426c2be8c1b7a04504c146513455035315330eae338a32ee8e9396e28d272ec7e126a3318af49c674397a8f1276892a21cbd144ab8ee5bdbd8b283531b6463f4d110f391fb1944897a465bc0c4bcb781d4e622ce9db2ca33f54a534cb54e2a9d)))
(br 163
(br 147 (br 154 (k 3 5 0x2c5fa84d6d15) (br 149 (k 4 8 0x292a096eafa76c15348d98315) (br 134 (k 3 4 0xb732c8ca52c118323) (br 204 (k 4 8 0x605654ec166abd35238d94d504c17ed2515) (br 214 (k 3 5 0x4948ca83572f581) (k 7 15 0x29b431cd7348d33141aba525eb0250eca50c735cd6348cc3a4949139491d92330c9e53d2522a7ed24c7b71196597ab2a769287367c4f18a672ec8da2a5b29afda4a7ca781629167f66b7ac71b23715a4acca194dab97a4656dc0a760bd59a464fc6d1929a60bf693a3)))))) (k 6 10 0x5dd5cb2ae65e88760d292f4ceb7aaf3317619d4d398bb439874b16e534b348db365d8a525fa4266b1b))
(br 167
(k 7 12 0x2b6c132c8d9827ec8c609fad3a7cada662867e9fd1b19e46b718a94a2acb9154a526b7b0c5d98a94ab76b24661e0c464d14f55124e4864652a748ca1a68a428999886ccc8dcf56211e8d9217ea1da710d586669ed3493a3254aad765dd672dc3056e7ec6cadc9e5216691bf459a8c59add8b2f)
(br 171
(k 7 12 0x5393a8dcf5232762cc9d5b90d91ccc5b9fa8db14b2a4665a3660c5446e46bb1fa9391b49cb32c67a060ac61a9ece4b3a0659c2445b6ec7acea99671921b219993313dafa4e0da4c2d48c2cea232e7aada1c44cfda8a7a59eb6ab5d892a252323691d6c55acd8b2f)
(br 147
(br 138 (k 4 6 0x8b1fd75246cb304506460ff494aebf1b) (br 145 (k 5 8 0x15bb7a36bb4348da6a86a8a90cf459d2f8ca7a86ccc22d6e465fac5) (k 7 15 0x2dc5db2c553f51b14ea8a6629cfe46cfd588fd1871b628932c47713c634af5e26649cbd3bd09331fc7eb17264cd292c4c5bb9ecad993af91bc19835cd3327d03978cb61a762b72f4eeee890934ccbb659fa2cebea07298da9423e669e855bf4b74358a16f4d4e461a32fd948c557cad9a2b5a7b298d91b5dacc4353d5447f276899990d21a7f25e26c855593e8994894c35622d699aac539564fcbd76c1)))
(br 91 (k 5 13 0x33ca4c510e2932932d871b0274b11fc43a8a87312ccc19498b0307b2cd0e2ce7733) (br 83 (k 6 13 0x62a96fd1fccb2529ea8c51aec609fa59c571bd47330a18fe54a8ca5304fd949629998b03133afa6a7e98b1b) (br 67 (k 5 8 0xcb10a6186e659fb1b14b3d93d52a638707eabe6633b26c3a0777) (br 59 (br 195 (k 4 6 0x1331135da6618303498f777) (br 165 (k 4 9 0x1263712d6b4ec49ad69d87c7b2bc67) (k 6 15 0x2741cd13b2996b9a762d8ce578ff3315edb8ce3fe4c19cc7a27b799a8c53493bb9131f95694aec1fca950cfd949623f523629094e66703))) (k 4 6 0x27499b0ec52ec60a4661c0c4f5871b)))))))))))))
(br 111
(br 145
(br 98 (k 7 11 0x14923f0913d44e8a4bd5944d72a9d448ca0421d764f893d1553435375792f5bb44869722be7a55d49264bdacd042656e6597a32cbb5c8b727d6a4dd4654d0d4dd4557c8440d3b4f9265789dd1d5d1ac9dcdd46b1) (br 101 (k 6 10 0x4e4a3a4e3f9129bccc9794622c5f64d259e9934966654ea2bb12744d72abaa68d9279bc54898ce40e8aa9aae83a6f1f) (br 110 (k 5 8 0x146a8a7a99aec5587740cfe46d7649c54a3a4e2e62a8989f2bc7781a36b11464994d5d96f1f) (k 7 15 0x4c481a7655916438ab16d1e4f9035b95e4de66b126e2a29ad3e925652195b0abc94944c54546ca8aa6610e85ab9514555ebb16f519771f0c9a4d514ee66448b7aa7514cd3d588714d5278a87b2dec2952a324e3e2369eac51f4556e21289a4c4f68a86a6ea49dc54ea299a2aaf47d76d1))))
(br 91
(br 96
(k 6 8 0x236819f52512f3e93666c649e99a5d93340d4f0d093216364f47f2ee1a950492ad36348615451f3e95edd)
(br 110 (k 6 10 0x17a3ba3ea71215cb14932b29b881214995c83d564531fe522549955c54459464d92915d270f0a4b150ab9a6650d73595261a4b95ec6c6294f0d) (br 138 (k 6 12 0xab4dd248d90e5894646e7aaca42c50a4a6cab1754f5373b21d2b3129210a9d206a747d3610a4aac49d1fc2990655864998fe8f89c8f97e9e28d936bc2717cb29ee56b915640a364844aac572d1) (br 54 (k 5 10 0x14e8fae53d1dc4e8b5274b123255a44cd2065ea3e8cae54f3129a588b15ca54588af26576d1) (br 61 (br 180 (k 5 7 0xc54348325433ab2b9102a707d539064ecab4a8a747d7331) (br 187 (k 5 9 0xb91dc7d1369512198a9cd10d13190eb12365eb1493) (br 194 (k 5 8 0x206c54950d16253ae446b44165363e9062ad2a2c5295c9a331) (k 7 15 0x11f18a539376f0a7b78946293a5399c3f94f592765ea4c24d363e9064ec872ad2a2de338fa9d29cb7ab2b15c9a3310c5346de29cce29eb24ecbd498589269b23eb934663bd13b57ede33ab247e6249ebc53a3e2e47726cc5254d1436de128ceac9261f49320c9513a8f96249a6cd198e84948b917329a690e5e95793)))) (k 3 6 0x4989394a3f034851b))))))
(br 85
(br 138 (k 7 15 0x2774320d3316353c73a3894d1e4e1cd4fa992b694a1e267649eda294cd2e45ea9ebe55d0f49ea2631a3351129892768a6a551a21ac79254874485d255622253a2754e9b272608b93448920ca9a9e062e4a79d84384ddb6b233ae53d10edd4292128c87659267f) (br 148 (k 6 13 0x1512a290bf42434944a7a868bd5c9a21fc553f4db4d05590a824889368a9427733a3a6f31126588ce26d1940cbd53996c112f49e3686962dd) (br 153 (k 5 10 0xcb869fa50d2581a773914a6e982a9a774109332e1a7ea772110346ea69dcc49d98319) (k 7 15 0x1515d4438e72b4e5354bc319fa932cf3b19abd32c9d86b95a5e238ae9388da4f4919ab3cec4d87f4d4fd26d724ac0c7ea168e109a1a6d353f4939367ea4d4e10a8195f071fa570fe7ea9d37b7842ae44d95295344818da4aa4e8db76cab10af24e0e525573449329cbda3aec8c8fa4492a4c5a24ecaf2156221257b75195d883197434d5190867f26c8da6a97a4e8ca4d4f3d))))
(br 151
(br 73 (k 6 14 0x8c952a712946d0d1dd1953cc4a55349391a8c9fa89182548a94654e9510d46d4a4494798b4486aaea38a9438ce2a4892354edd0af32c9927cb128d1254431244812c5216ea32c5) (br 55 (k 6 13 0x131578a55ca74bb0a527d723bac4c11625c93e8909f5d946dd2541dc875d912cb06749d5e65827a26438d639916af32cbb2c51220c8732c81a26af2edbac5) (br 61 (k 6 11 0x25258a3eb93742e489a8e9a16289a8dbac51468b34c589ba2449d204aba6f4d49c89b758aaf23e3758a3fb2c234fd49e9a2c5216e94a1fd82236a91fd3598a32a7) (br 43 (k 6 10 0x31434cfd94a7b3719c1ce0665a9c39a6669c9c938e7470a3448b93454a28ed31fd19988c1a8dba87) (br 37 (k 5 8 0x99abd0311353b2cd322c2953146e26999a6bb03baed964dd723758a32d4e9f) (br 31 (k 6 12 0x47d330b480c671f5126e94b831ba52a62331fa1cd1340dba47d4a98dac2e546698a31472b1acd3539973b1ba529822c4a7b5860a9c6629e76113c18732eed69db758a9f) (br 25 (k 5 8 0x1463f889a1d76dd10ea38fe5da3f31172308fe8f93a68a94c1) (k 7 14 0xbd0d340e5264f063157a374c14cdac459a651cec4eccb53a6ea3b2753169448ce3e9526e94a196bb27c3748232a5644a9c21abea6196dd5dc94abf31176a3a3ea5b588fa7aa527b3137676871ba2bccba9881ca53bb583c4485d9468921a62226bb32dba2eca334f262f88910653b75313053e1b1825294747d3311228dba52e0d0e0d328d4e218d63fca49d4cd1f3167629caf2ec43b4ea627))))))))
(br 157
(br 73
(k 7 14 0x87a9c43d9d07167588f22cf3347e269099a112a719d07a9844a32a734477b7a0451cc53994d32d141dd7f2334f196bfc3d1fbb87732d4f47c6e3384dac29ea335f47d4e57d1947ece52d754f467a3a4f290fa4a93627b074558a9d)
(br 79
(k 7 13 0x2529ecdd0726e9388acdd2790915b39fc93a6e59d3741cd7831513458a8a87ee15432a563470a191aaf9a7153153d9b8449dc67bb8b391c67a3dbca2919b388e1f4a959d0e2527719e1e11e8e93ccc318b92da8616e2616c7b3997a28e83d2d138185b0fd034589548432c4c332053365915295a6a7)
(br 55
(k 4 7 0x49d0719cf6af0a923a0e3b8a943a8ccb)
(br 49
(k 7 14 0x3d515193057a0e6232f5138181da0f034dc7e0fab91943e9ccb6304a5334ee7b0a553839a26a743b2c2947d2a54ed320e2391f0fc5b154cd538a53b85ca74b13744a4fe60ccda38a755e679b0d3465725e98b852a50ea3152a1889c0d2113a43946a18ce399dc409723f16d4e9b)
(br 37
(k 5 14 0x399ec43916d30f62f44f134409dc5b1ac9b1ce261ec6b1ce66a187d2a5a6a7069a9d0ecb)
(br 31
(k 6 10 0x28c6722caf32c5c9155152941e068992999a9c32ca3408762c4af32a8a206a726c5332c5389b8a98a8f95f3f5193170aa318ad35c8a32bce687)
(br 25 (k 6 14 0x32caf4c84c91aa722cd314e62a8ccb5e89c1cc5d49d4e4dddc3f84e1b94e4d9a665d1c0365a87623c0d5344c73539a61a6a76589d336298be539fcc51ba6598a3be14a95193687) (br 19 (br 67 (k 6 10 0x22639996a734c34d1941d0353a668fabc9b14e6285c96a7f29c7614eb92d4c5288a719a9dd8952a3) (br 87 (k 3 6 0x146a719d0749d1f) (br 101 (k 0 0 0x0) (br 105 (k 0 0 0x0) (k 5 15 0x2348963d2b5e89a8f8b6a713c519dc7f051af51f16c7753a2c53a6c67))))) (br 13 (k 5 10 0x11353d7c29d8f13d4665d1c65936698a781a56a98b3a06a32bc6b32c76548ce87) (k 7 13 0x103a38fe470fe5497b071dc9585ed1d77818eea70ee3f889946bd1cd4e8b34c53b2c0ad3349cd3bb933146a7afabc538774ca6c8183d88f030d71353828a9c6154e8b19ce60a539a9da614e998cea39cc5794cd36586eaa4674d8689969d2c4dd14e59ccda3b0699e6c29ebe7ea32628fd464c528868bf4c546477852a54687))))))))))
(br 79
(br 163 (k 7 11 0x18a6e95350ca99ccd30f683a1a9ba8cd349236b9a4e319494269a49ca39489b1f6ca932965192928c6e9388da4e631725334c5660eb5a8d0ecb087a0e634cc7334d0e2e4f22e546bd153838b0a9a5ecc52987907df86eac4c5455334a6fa21d4b28d1703) (br 181 (k 5 8 0x4a593206492530f5bc89a6f3d10793a275113d8393d2be6f53) (br 187 (k 6 11 0x1675bca727b074dc94a2a62962d58d31cca326e8d98d535d889a0683a86770f32749892cdede49d1346d372529ea2a466ce92aa2bd226cb538a8a336528a8cdcc8cc0e675f) (br 193 (k 6 10 0x24d4f41d3715343d8b10ec5c6ece2665546c814966ec38a8a7b4d3749ec564e59d0f495514f60f5f) (br 199 (k 5 10 0xa19263da376715ca1a66a71ba8ac9d070c3c3d4e17a9329e0f53) (br 211 (k 5 10 0xf2bd2bc43b2d81525031af9ba1ec3a4e8398c5953740e662f4cb53ade7b103538af9ba0f53) (br 217 (k 5 11 0x1074dc83b0ab49ba2f4af8aadea89734c67a26f6599a075f) (k 7 15 0x11326f3340c524bd22d259b90e93a06c395140e0e6313740e66b7889af4cb539ec899155ccaf2f4cb99a364cd875393d5460e4550793a4c44c874cd0fb38cb65d035389eb2cbd5248aa7a99abe6e5453d83d4c93a6683a0646d3349d2641d2731967317074dea7bf))))))))
(br 163
(br 61
(k 6 13 0x18a5f18a2e5626e9a2651626e98a549c46e98a8fa242327eae4b52a6064c4715ea9c8f05f53a4e930a95192642a6c49b4c266a723d0ecb)
(br 55 (k 5 7 0x4cc47a8d0309551a4c49a069b0a54db4c52952cb) (br 49 (br 67 (k 6 15 0x8f8b929d0d8190a14f0318a852f7362f70a214bdac952a308941d1953a4c16c9353a6c42a4e8d8a35e92654d3d8fa66bb1192330353b4c172a9ce4a9c560e81935496363764ecb) (k 5 12 0x2947d2f846c5907464e65351593a9cd30be33aeccb0651248119a73538cd3391e9b)) (br 43 (k 5 11 0xa723cbb19640c4f22d59c1836b5a8c13211ddc83b16730e28ca1d2753976315a654d9693) (br 31 (k 5 9 0x8b32cbb036a31cc5194e65a3e818e6332076b14e41c7628cd32791b1cd1610e20536a728e0693) (br 25 (k 6 9 0x11e538ce93a6451ca4519530ec8b4989b3745ca8d0a126a38f8518d649a9c4ad4ed38183b34d8f23e83d4c8b40d9687) (br 19 (k 6 13 0x81a8ca72eccb1462991622ccb819a78310f4a51f1971b0cf33b39a6c78a334c9e47cd350d1b49d161193990e4da9c7f34c6781a4c0d381926a732c8faed0e32e5353) (k 7 13 0x1161b88627952a34cc5334c08e0669876458e6299965dd4c6992b43d4632ca381dac225195385296a5da655f4a53617aa71b97360d5343cd3136659a71b07733119539a703438659376710e6597b532630383a4e9317610b592a43b5ad7b40d466582f93c4a99b535ec21d4e51c0d261b))))))))
(k 6 11 0x46d034cccea8a81c7d0f10e4d88757d9c44d3340d0f43d5c4f6aea2ace8d89546d45999158184d90f6755e1e2263ea72a28fa7b07))))))))
(br 97
(br 135
(br 83 (br 140 (k 4 6 0x59a45412048fa52d0b045451fb0a5331) (br 77 (k 4 6 0xc13f44fc7c4fa4cab182929fb03) (br 68 (k 5 8 0x8d4d460c9d151831f22a183612ad6f98d448ac8440d153f91a32e4f29) (br 50 (k 6 15 0x43a4d223fb526695eb3167971512c567730ba65a1a7b094a93615045bac5662c4813d891144b13f6d3850c2409628faa294b74252a8c0d1f24d6e578a8a530324caf51a373119715) (k 6 10 0x6e98a3e94a1468f4343a9318a3887f28ca94543acb166af11e94c7c183618f93152493cf4dd3144e98b73455962e4dd3160641))))) (br 91 (k 6 15 0x11e5c83c90e9092a54acc4ab047b3323db7652930b924eae60a86a6c544dd0d23d66194415c8b528d3668ac440d533d89b4f62a9d29a9e996a1832936852bdba19c6f1e4329fd66c5) (k 7 14 0x59926b114993aca9bca51522a4989e59b2c59c7c4994b5ad962146e9969319668a74599bac529b1547c455968f926818931cd030dcbe57a388facc89294c1375159389d0fe3594351b2d1f9ba7c44a068f8b137459a4d1f47a2a8718a334b19392f3f50e454b3ab8c52a7152cc2cd9660c7e6eaf)))
(br 143
(br 91 (k 7 13 0x28ca9a58dc2edfa8adbc5dd5ccfaae5b1155daae7f18a4191e6e94b65abc3e9155d8b63355f271724e87b48cb3306ce59c634a73e28a5cad6a9d5c67d26548dd6f2be960db4d4c4b33065e2cd9b031723d90398a2ad3) (br 87 (k 6 12 0x15c810dd81b0e5d88c94767b191e8708981903c38a35ad2f32ecea709aacd674ae8ab08fda9919344cb315020fda9b46874ad3b571ba9ea965899b270dd346123062b37) (br 71 (k 4 6 0x958fd5da9d2714ed31465da4e3e9967f) (br 67 (k 5 10 0x892a5030a951a4a28d967ea9c40d4ec9a6ec3aae499fc5193e9290a7eaec5da2b27) (br 63 (k 4 8 0x10359d2716f2a546929fa65982a7) (k 6 15 0x54926b7aae13a995347e98a8cca60628cfd3057669a9c278cb0935be06b387627a56a3539a657177371972712b40cbb34d4e1b8ae9ba4e6f069a054e2b8a35bc3d946a714ebb34d2794a6e77))))))
(br 147 (br 87 (k 6 10 0x15b534dd539633d10e2dd3d6e9a2bb04d6596e7eb14539ba6293a14eb322444d34dd438fd58ca46598315) (br 79 (k 5 8 0x3042e4ff152ecc527456d12529826e91b8a8819268aa4566a7) (k 7 15 0x34c5642550d622d7292df3b0fc874996a305325493a7f166608b320c775883facd233758a5d93b2f136629764e9bc81a2a65839956ab9dc3fa36cb1669340e5e29b2f13cad8fd1529a93b78c12cc65a767f07f335666093cdd456be30489294b3236dd454dea71624e9766983f93a33b2d4e8f))) (br 87 (br 151 (br 158 (k 4 9 0xb496a89a333934d570b384a2751212ab9a745) (br 148 (k 6 15 0x13105190f7b2ed033bb8e375319591253569374c54c70ea70c52ccd181943314fdb7d9c6e996b727289cdd19) (k 5 10 0x2ec264c13f576a70b75db44cb2cc4385a1fa764e69a559253f7062dede157571dca72dea2c5))) (k 3 4 0x4549d314cb)) (k 7 13 0x52cd307f10cbb19e3669a12850772ee2a69a37572973b32c98ab69e8930dd2cd27652427ed245da967718b0332e9a4f4c5274bb4c89352c958831b34c314fd8d97669d2449a923f9dc68a4a6287f1b4b132e3da9cd198886a44a9599830316698a06a5b2e523144c4c181ca55b4f43db4e772f)))))
(br 105
(br 131
(br 91 (br 94 (k 3 6 0x46c8f275152e4b3) (br 76 (k 4 7 0xfe874f51f19b151375799abb1729d) (k 7 15 0x2445f2e48aa7aaf3345d87f2eebe498bb4f6d653e8e3f19ab58b929ccd2447d19b3d13158d2753e971f19abbaf83772e8e4553d2ed1f2b79b2b69be3cc5d4d47dc91f51f4e16251a42b9242913347dca98c548d3abf591f4a923c932768e32caf23ca7545760aa51a4ca6d64a98a95957e7a87))) (br 151 (k 6 13 0x2a69307360d9f49d0349932a71fc2d9322e4c549b4eaf2f495884a634b4e68e1cca6f0c9d23db505cacf0695abf7d54ea24e5279e95352d275eeb68718a58857ac4c54391e7b) (br 61 (k 4 7 0xaf0b354d031670f23d0f47) (br 163 (k 6 15 0x1cd4f1467f0aff1d8b67d0927284b3f5733f1b1676340cfec783fa841d124818fc6f1033fefc5db3551a78c7a9ebb12715142a747881a9c98c54b13161e87) (k 4 7 0x2d4bd2bc87c543f95ec547c3f95eb1)))))
(br 91
(br 89 (k 6 9 0x196818ee4ed295364e4f52b1de6e23ccd2e63ea72728dc54669728692f0d93747c7e04a1dae50d9d842ab2b99485ca3694a1b592a50eb1) (br 138 (k 4 6 0x4ad72254bb68cdc65c3c9c9971f) (br 61 (k 5 7 0x4399a21cfa1951947d729d0ca21da221d4350ac49d95e9397a93) (br 54 (br 173 (k 4 6 0x4c53751c53c3d1f24327) (br 180 (k 2 2 0xb923f31) (k 7 15 0x26281cecaba6e8fabc8749c4c67647d5e4391b93f2c9394f49e5e9d93747e622714d55e5e9ba4e5f242948af51d274ec8646d214cd4f4dd1f989274bd3b1392949d1f2fef4688b1274a75ca1a4dd1f98ebc97857a9f2f49c9eae73b24f6b0d25c99a21d1e9ba11628f9762e6539326629e52a38a72761e8fe1497a1e8f8b14a51f2ec9d32c8fa12a733458a3e53ae69b77))) (k 3 4 0x2f5294dd1f)))))
(br 87 (k 6 12 0x21c9f13d54e3eb591f29e7643cdc4ed964991e92c9c65a622194a3d98a598a55a5314ac5daceae27a8facd3113e599ee6e294b32c64e4ad3102aa1d662ceb62fa6265166ada631924d4f2f) (k 7 15 0x4547f2a63f9672f1253f45896662a2b0fa39254381a31ba39fa92ac49d3155324a7ea731f9b88fcdc571266721e5e93a7c1fa9f8f90f28e76ab89b1fa9fa390e1971f9b852a7c572068724c65cf498c6489a764f8ae49c7e5e26452d6c978de8d91eb34564ea7))))
(br 91
(br 93 (br 131 (k 7 14 0x4dc3f2ac62af44e93746c8faf95f27c8f47d03d3921ca88f5e84997d4f1fc8f40d567d2c691a4e819372783749c4f97853d7cfe49c4f1fe9e20d1e49c7f23e3e872369ba9e1f93e4788f8fa6c4c899435231f9034388740d565eabc9094e47dbacd) (br 151 (k 6 11 0x17aafa5240ca3438865799b310d14c9093369a212d10faa15597a264bd21ccd36c8c9599a15ebd15f2921c9094e2791b95aa6ab84929534873361add1423495ec1) (br 143 (k 5 8 0x6ea1c6eac443936a30a6d4e2a94a133d2127e9535362b4b1318aa128c9bacd) (k 7 15 0x13711593e3c7f0afbb8a39ba7c3e96b4dd9f578ff6705dd3650c9d822ef276ea62b3dbc4dd5e29a5ec9edf232664cc7fc789b17aaf4fd4c84aba9893332e362329ec8cc13751593d7c50e2a7ead6c79154f6beb78c156cdd4556b48e4f5709f51b1ebba663f49f4ae4663d654cea636eb38bd4fc8d8f5ae4f4f040d0e5f6ed4b1bc8f29ebe4cd23a78c1374a7c8ede2969b1f53e262bd5948a9fb4932e6f47)))) (br 87 (k 5 11 0x419ac2ac873d8da989bb3310f4c4f66eca462c5435c7c9191f97ab29090e7f) (br 67 (k 6 11 0x1474cd1f02f8f853ace5e37a2c22d669191548d0749824c6f42a1a55acc6d999fca791e1fc5b97a6e57d8f83c6c6144d19c612634b8f92f53a2b03) (k 7 15 0x879ac4ea548f97b2f484375071b47f2d54e2d58a4993141d3a7d21e218b63383f5764e456368192c0da3f96a83a9c9316ac53e95493a9633a065f09d94929628a7545334a450a1515126538ce42204558de40a9c36a741ed667f4a84f42f195190fa71598da83a9c4a9a230c5414d074a8ca9d2ea444592a2553a4cc6d122409a2953f84aa74822e90f4cc59ca51590897a2cd6b9))))
(br 93
(br 131
(br 145 (k 7 13 0x29e2c53e9791e21cb157d4427e06b191eabd1c58a831f15948541ada7a4268f370878f9479be9c24f2fada8e103279ec3429e93d6d3d51d3ed783f49ec3a4e9fc78285254f97b5b51ebe28e9f6bd5f3f91f1b12b0ecb34788f558932bcee24c55abcfe2b8c76f) (br 151 (k 7 15 0x51ce693dcd9328d4340c5994681e0c2e566a19465451f81a6f5f20639dacbd0a627d2b29ce6172af2f47729d2b419460655b52b5794f5151e06ab25659a4e534bd4f85e93d5e9313dbd867c7f19ef78366d46399514f49be4d6649921b99732ce4e2a4fd0c5afb8357d725593b511724ec7e0687) (br 85 (k 6 14 0x57d03040ca30ed372f99c85afa1c24f5f95a3c93abe46d37287273994681a7c8190e9b93eaf20657adea78a1a7ca7af8a93f51f7708194ea7926399fd0e21d4f4797340d3f47) (br 87 (k 0 0 0x0) (br 73 (k 6 13 0x3f144992f40c5aef83ada2aa3c6c92c0d27af97a9f03b151c1ad698d3d1f2750d8191f5ce9653e3687) (k 7 14 0x263032f51b29e13d573197c429968daae03366d73394ad3146d0d819fc19ad639a3c5857331967818b959c7c65a3e8189ea65a7534bd31881d8c9bdec92aa22fa92c09425e8872845f4c6079f10327e3f064dc9ba968d8bea324ec5a370350c59a064b1032854347d7250ec23985f2852749531486361477b46c92d8d439b98ebe46cb1d1d732e6b29cd4340ed69f))))))
(br 87
(br 143 (k 6 13 0x13314e9bd4c2954e9b88523d0e331663754edbb2ebb86e3beccafdac218a62da878192c4bf6640eee2ced62273721d77a9a7c226fd4393e93a4c5e8ee54d45212a0a63374392723) (k 7 15 0xb11fa60aac5890e7e90d65c8c284d12cd320bab356ca548cab7e9822655f2f4628ceabab8bd1fa6091eab0ba5ea7cee14acb166fd0a565835a25235c94f59d66991527ea3d0e2ac659fa4c91e87182b118223c993f4ca1caae5d9385994a993f4c113290902988e2479fa8753cbc576462427eaaea5d6c7ea86a5ca484cf65f37))
(br 143 (br 79 (br 147 (k 2 2 0x52d67) (br 96 (k 2 2 0x11e9b) (br 151 (br 67 (k 5 15 0x26faf65da75b4bd33dedcf6ad9313c81e1ca9ccd4b) (k 4 7 0x266b697b6751d37226a7)) (k 5 9 0x40d2344ca594d4e626cb0c619c7749aee51d67b596f91a8c84a072514b439232954658a26fd)))) (k 5 7 0xa9c4d6b2d632c97dac66166cba9a1ca9a664b1fa63)) (k 5 9 0x99a0632d43c7ade172b31cd33afa7c3b96b60d3350d034f8cb40d0f2f1824c91eab))))
(br 131 (k 7 13 0x2a454a4eaf2a68d94615697c3d1b10ea3a3aa2a70a349d4e9315649946488a90fe8da06912e45ca8d3e48d3b51c97d2d5713e5969e9ea8f1b25e91c9d0e20651aad3b4f55ec510349d3ec791b49e9e8793b54d5f1514e4993e5494a4ed2fb092f48d5e0ce37a7691ace49a8c49d2caf4bd7227a97abea71f) (br 135 (br 87 (k 5 7 0xc51294ecba359ec2873749e7649ebe9f07f3f53a8a98aab) (br 71 (k 6 11 0x146348fa775ecb311328c95a38d64989160d4e51ed69f14eab24e9b8a313c9f22d4e4e89d29e672f) (k 7 14 0x254fa8b242599cc948a3afb7e378399ac9522aa3a3a4c1da36374e6528a5378962b87d424a53dcbc93a6a8c9fa62aac037291868e2b8549569d9989d3589d1846b15d3749e3e2e62a116b928cab3742d946b34558a15c950dc0fa76671dd27498a92cc609524bc5b07c3b46d6655a4459c244893a59a954e9f2422cc6f12e5e3d84a8d62992f59a0649a44549f4b928d3e7f))) (br 87 (k 7 12 0x55d0315262ccca5d6d3d2cf292065ed032bac48aa48d03674393d4beee4beaf1f1192250366c131334392ccd8966f97a9c44d3d91a7697cdc4854b9d8c5274a797a462751522b2155891ae6c54549d47c59a06a711291a050f27) (br 143 (k 6 15 0x1475199c4f61c5194aa74dc3154624d4e87089d1d2f51a3c5e90e53a6f3310e999b761ca34fd8c4994757266ab91e7f09d2cd0e3f9612251953c0c9ea8f27) (k 6 9 0x4fa969ed1c4cc8b1fd3f3b27658d33559334f88749d7c458862ace62ccab15719b9a8649a36536072f))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
