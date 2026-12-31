import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 0), (98, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 1), (152, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 1), (152, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 0), (98, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 0), (98, 1), (92, 1), (86, 1), (101, 1), (95, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 1), (152, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 0), (140, 1), (143, 1), (152, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 0), (98, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 1), (113, 1), (110, 1), (131, 1), (101, 1), (140, 0), (98, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x420040000400000000000000000000000, 0x209ffb2412082000000000000000000000) ∧
    ClosedState 115 238 (0x80020040002000000000000000000000000, 0x249ffb2410000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 139
(br 108 (k 6 11 0x63c6471032b0452bf5078cb5c51a0e7ea3632afc182d78c9a65fa2426ec16b890b5e365198e6991b4ed7f010acb4e0e2fe361a70746dae2330763848d152d4d4b17eae4242d31c4a983a3631d82dd) (br 128 (k 7 11 0xd329ccd35c173612b75750e4ea585cced354c642cb0d7b0996564a99b84ca9c71464b163b044fcbb2325cc9dae28cad5f8bb2c254ade5cc9d972f12756d374be824fd374be421af59624895a46b997431c4d32a67b1b) (br 140 (k 7 14 0xa125e5290e3f48b50d3f4f5ae6695e5f93d63a9c19a43a4c43a0d231cc27e9653a8c53c0d9657897a0eb92747708927572bf27da627c5c902489427ea746b63c7c274a240a4220ed73354213ea144851493a8a7ad73349f60952bb) (k 7 13 0x224a9049d77311534de62b14f5156b931668d7294cd6598ec108ab4cc735e0e2259697ae4197313751f1a6569bab1449223c88950951ac9320cd8397ed3374c71a6cb3f426aa0c1da66b98eab8d365c557321))))
(br 145
(br 111 (k 7 14 0x49abc9129582908dd28cbf32d521133184ca448848946a95b4fd84a3260c7c50929204a146cc78ca13151ae4c8553f5195093128519548af35c6329582bb112b493254921a48551af31246522b612b11194c9425891910b31286129d) (br 99 (k 7 12 0x5c4b94a64e24f01424a14e88549db249c8d5888f27d771b0b9425192853a2849f5db2c98a42509024c84c612aaa26ad25290ae490a856226290a84b15d8b96cbf4908d726db28f8b4ccd3d524d95897707) (br 107 (k 7 12 0x6cd14adcdc2c64e49d82ab8ad5797f57d3f18d774310151e7e26e6327f195d86cae4bb5164f2f12f5da06cb0d6c19675b543a384e9ed2e5f84243a2494266d1c4fe0d3640515275964bc6f10e8f5dc6c6c96249ab6a397707) (k 7 12 0xbb7eb2cd90b930521659ba6cc1c0d6259065691f434bd076e99aaf2364ed27838a8c64b11718c962a8a6b55194897e899a2a1162798d3a49a072726681c7c5ca43076587b24c4592e81b2ca322a93c6d4341d9abf))))
(br 151
(br 111
(br 140 (k 5 11 0x13d4cc54d1c224712a6a24092250df456d764ea3f610c19e97699a3f1b13248856a458329) (br 96 (k 4 7 0x569ba46ca4992876914aa9) (br 144 (k 5 8 0xdd52529137989ba56ac422562912da58a643f63e5da66a1) (k 6 15 0x81244569bab12524a64e8ecc5412844687e902891947d2a662245814c4a95067a6e849b4ca93f63e11a89204a92854e262b49fa8908144a647ea85762a28926f31524a158842cc53d2853b09))))
(br 107
(br 73
(k 7 14 0x4c4dd4f4252bb22d573193122ce22c4d9699fb2141c4fcb9b69292e662a78d941d4f4c64227ebb4f4d984c64a894ea38972ecd394a7b1d232ab95e16c809cc4e91abb9fc4c274b95146ca42a2a3c852b4fd9f82b4a1b0a6aa8adaaac849dad8fd274714866223c90ca5456088cb653d4c60f27)
(br 79
(k 6 13 0x106b9a2651d3539c9c9394b935eca394b6f0e6a1a4e971824bab6a394a9ac6c4b88dc4d53a394b3f0d69a94aaf089375b24e962d3)
(br 67
(k 5 11 0x44c7352c8b29ccb1fa234fd89aed931964ba0c8d86344c8d5ddcc4e962d3)
(br 49
(k 6 11 0xbf25ca745b6f271214bcfc485370fd4f1b34c5f82648d53a4f431dc97099408ca835d8d92c5a66f)
(br 43
(br 95 (k 0 0 0x0) (br 93 (k 3 3 0x374a5106c1) (br 101 (k 2 3 0x42652d3) (br 105 (k 3 4 0x11e7eb64b1) (br 65 (k 0 0 0x0) (br 57 (k 2 2 0x1167b) (k 5 15 0x4fd1b899ec03f53d21dbd5d49d4b14efab5a6aaf22cf743)))))))
(br 31 (k 5 8 0x2bd1b1cc8f08a2da42bb32cd30d94b8a7364bf3395e399a67b) (br 25 (k 5 9 0x3642e53a80abccb13f0ed534acf665916a711b49ce63f506899a6bb) (br 19 (k 6 9 0x226bb22c8315e5f90647916d3176898af698a741dac218d653cec3652e6593557841cfd1b539271cc57a4f1334d1610d1320cee27aa39ce567b) (k 7 15 0x8334c6ca026e98298901529699a8d32fccba394e83d4c1fb5360d435da2625c8f699076b1066997e6594f3b10136469ac52e24f016585d295351b258a026b578811bd53296938a59fd0c4d516b38a59fc4c478de83539ec3989d6993d4066a34e8e2b4a9a56a7404ba1a639a8641da490a6e38b747e95a65cc4c141cde1b)))))))))
(br 105 (k 7 13 0x2364ea5c89d1c2063e948a54cca35c8875488fae53a12f134ec42abe99c9c51ae5b20975cab562bf11e518466d3294fd3347d315c8a28e2892c4b923ca36e85760cb94cd1f274bb5984bca51f1322baed5aaf0998c84993b1f5c9621726ec9c43a4e59d3db307) (br 95 (k 6 15 0x2cd3f5a42bd663d9164ba3c4b966a30e22c57244bf493c1cada0e28699d6d3141e4e21839c9cb6ab92e519698d8b981b2c46e3e2e4a92db099989324ecb28c89a9e93c6e02cd) (br 87 (k 3 5 0x40460a0e47b74cd) (k 6 15 0x13b9b90e0934c64e9ac2484a8489a63012a54ecb196c10878f90130576cd12744d4ed90a124f012e596608a142479304b12e59a226a76cacc2e5966e9b307))))))
(br 79
(br 157
(br 131 (k 4 7 0x63c64b130449d726395e599aed9) (br 111 (br 78 (k 3 4 0x232992a4b1) (k 5 15 0x5791a893746560a12548c14262a5393524d632916337162699ccc7)) (k 6 13 0x80ae4a112e5194e2c58e6c8d96984857329365aefd0ca2b98e31c6965966c116f58cb92525c93ac7c9d5f53dae518d71ad5e5f881b5caf28e6f43)))
(br 163
(br 131 (k 2 3 0xb94c4d9) (br 111 (k 4 6 0xa49bb0923b191ae8e94ac124e54a328494331) (br 161 (k 6 13 0xa8a5a24c7393af632c73b78b92752e3f6269b89d2c6c66984e9b253a2c609164909e4babab7d9c58a8636d71b265946bf) (k 7 14 0x18ea2a7a9fc4c63c9d3747ca32ccbb050ac4a73658e5d893c651d4dd136b8d769bf423e99bf5726093150551284c1142439325cd863280b2c58982848d731ece49d372ecc132c56acec715a80aced7248b92c49b29c53a02d73046b9468fb64bf24c80982cb2ed16162d724d1f2fcb32ec5db1d431b))))
(br 187
(br 169 (k 6 10 0xd737d0722646cdf84df48d9be47e0e35d3737d07be92c6face37e6e83d6431cd77ea868d9332ec9d6fa0f350d331cbb365fa47cd78da866f8a9304d947e0ea5) (br 82 (k 7 13 0x244a1305011be83a36818fd2a4d340ca23650146cd3c52366fa0f5914e37cd940e6634e3e27577b3176b7ab6538df998d341e3f9b1ae838dd8fe0c41cbe404c1be8a9244c1458a7224bb5098c46cc7538df998d946e3e7b) (k 7 11 0xbb1be83e8499a3e5d949465011097450d4ead8df99a3e7b14e5d9ae286a74cd1f2ecba4fd334f499a7ba126690e244e976210a98cb08c17ea868da0e4b119585be365337e8bfa1a3683cd4236a794a668aa023f51b6c8df2bcc741d7759)))
(br 193
(k 6 13 0x6f9faa1cdd3346c31dfa60a371f1314758e5997e8d9be6bc1c63a3e35dfa519961429ec9d4b465032928cc4c8cccdbe37d278d8d72fe8618f272e53135e0f5f)
(br 199
(br 169 (k 5 9 0x11b6b94e63cfc8da4299b7c539828dc7d372628e95e6f9af07) (br 73 (k 4 9 0x2e596699b3272fca729e93996d72c25ca3707) (br 49 (k 5 8 0x2ec31d4e2b9775920e6b9bc56d07459072f8bb5086ba0f89bea94a19be8391b41d6335) (br 205 (k 6 9 0x83c7d4329d5b4cc6fa0e8d8bb5bd5b29d33ac92c6fa0e8d9012ec6fa0ea7ac97431e3eb7ab69989d31d7631d4ea5) (k 7 12 0x13d1774113b1d0bba0dc43f682872668f94e5d9bc5da3b591762e6fa29cbba0974a19be31e368391b50d074749eac28d8bba08892ec9d8eecd4a32cdf50cd741c9e93d41d43c4a96fa46cfd41c80d048da0ea19494f7677d2e8b946c8aa366ca034117e41d768a8b931d4f1dac92c4cd1f46e8335)))))
(br 205
(br 175 (k 7 15 0x41cd71b280880a2b31575455253db894337cfda0863aecd24c5331be7eca498a66212629e944808c75da3e999a78aa50d38d8d97e8b3839be3d8d741d261b249bf56126e93c6c59c1c961a71b41cdf3f46ba0e932ee84465616f9697e9374ce8644d278da0f3524e14f29545154cdbe4f60f59) (k 6 9 0x44c6fc25012868d9be83cd4898df84a0247d1b1af079a92c6face9ba0f590bb7e9961a71f35e36a19be83a948f9ae35e0e93))
(br 211
(k 7 14 0x1332025d0c17ea36a1a0e3f54341d625153d50d07d692c90a3a46cdf41f4240499a7aa1a0f89be860a9c9d2ec6917741d9a948e9334c46ca03412668a94f1d25d6441d433f683351ae83ade31d4e13a58b7cc799853b2d078f9ec197276f82e64ecb3763e5f94e27a81b7d4f32cfd50dae37cd783a4c6b91b3f4bf50cd74dc6bc1cdf52899bf54346c8da66df1af079a8d74dc6cc1eb353)
(br 217
(br 169 (k 4 7 0x6b98f3f2371f4dc639662e5966bc1c90a12df) (br 73 (k 4 6 0x1b32765d671bf0720ed7) (br 154 (k 5 11 0x1012868d9fb41063a9e2a9e9b2809074057641e3e3f6664f4d940483c7ca1cccf7bf) (k 7 15 0x18f3316689a9c6ec7c63aec99a3e44d095397627b09364c12e519404422eee227501226a73d97463a0e6b89144c9b35cb91fb092e98c8fa662c2a1c652142501b293d525624b2026c8bf1ccc737d4e27576a52026ca6631d075d9332ee3b59))))
(br 169 (k 6 12 0x10935d131ae9b9be8392c609faa19ae9b9be274d983909406faa51ae3660e41cd7bea4c44dfaa18d78d9096f93135e0f3511b50cfd9f9beb385db7e6e3660f59) (br 73 (k 5 8 0x4e8cb93b7c49d966ec7c93afc5fa9c6fa9e13adf939fa65b5c6f9af07) (br 61 (k 6 10 0xa1a9d972275b1bf3320f1f13a2e54e4cd1f3792c46cb94493a6c8bf31d4e18e6fa9efaa520e46cc7539078f8df9993347e833514e56cb9a9e525cd1540e66809b359) (br 154 (k 5 7 0x101364a1544a19be83efc6394e83a066b91b41c96b1) (br 172 (k 5 8 0xd737d0711353a664c5765d1b28088d951a2c9d314cf121075de263a4b) (br 208 (k 5 8 0x6bbf4df46d070c17e915306368392c8d9be8386cbf4c146d0737cc6a5) (br 25 (k 6 11 0xdf50cd741c8da86839745f98e6ba0e17263a9c9d2ecba29cbb1765d1222127aa1a67890a98c90921e291b37d4341f126263a2eca4a629ef148fa665d9751d1be6ba0f890be50cdfbea3b2931a82a5) (k 7 11 0x31d0735c4254e2e53a5d9745397635cb92e9332ed321bf334871229cbbd68548da867ea0e35d2746d1f41cde4b242406fab39420f28b59ca12891b37d4341f1248501527a28ea8241c6b9be8b1245da84a4a7a4f4d24cf124049130652404a1d6df4c6a5))))))))))))))))
(br 73
(br 157 (k 7 11 0x127183070d97e93f53ca79bd8283996d720eb30fd32dae8fb4c57a4e3268ac9d33659469fa0ebf0c18f962204992a509306a6424c151d3d4ce8a1ae48ac5211bb09232988a5569bac12a6524248c95284a853adf) (br 175 (k 6 13 0x14656a3a66996a1afcbb0a77ea8665b5c464b14a50993a06376664a51d98b7c19d96819ba699771f18217e626cc1c40d3359d576f91d4852b6ba3e1b2d329cb332cd737e0f53) (br 181 (k 6 12 0xdf0dd305be5f9572ed971f226d70d9699668f9be659af070cb28d7e5d8819a65ddbd4f4fcbf6ba3e1bb092a4b13048fa4f314a5be4c4d95f60f47) (br 193 (k 5 10 0x578ce53c7c6fd3c163316994e599966fc1cd70fd304cb6ba3e8386bc6493c25bf47) (br 199 (k 6 11 0x4cd0e4ba36df59c6facf4f26a4a67eb3a9e90a56d70df53c7c32d728ea626bc1c5fa4e5d889bf449d1e23e86abb04cb6b866ac4a123a8da4f093044a68235d1a8ec65be2e4d94c60f47) (br 205 (k 7 12 0x2fca729eabacedf08ab4d5e539666f9970725a94a42aba9e83a56d705729e3e26caf839ae1ae6f95c394a7ae152dface9c5791f59d576f9ae4ccd983a1c1b30733483b2d7e5d94e2569fa0e8f53cbf6b866ac4a130449d9a439226bc6494a6a8ea3693c25bf47) (k 7 14 0x56a3ebf27e57a9c4ea52c38875391f29c87b3921306aedf1314b5299fa9e90a56d7015e3e8aae45c95aa92c5a6609ba0878fa66b96594f6c9af0723eb78a32b543236cd24ecb5f9763f426cbb16d1e55e7ea7b04cb6b9192fad32c458b5cc13748cb660e19ab128454a52c10cd35e82b2a3b192529aa7e4d63693c25bf47)))))))
(br 157
(br 55
(k 5 12 0x12e4db04fd41c83a6639b1cb314663b4c2ce0ebf0d7284b34493adf14e80b2c839be87)
(br 49
(k 5 8 0x839ae5f0ad6396665c7c65afc304a95393a58b7c6594e8f97e2c5be3660e87)
(br 43
(k 6 11 0x7eabc5f41c569621ccad7ea0ec72cc25d5751cd77eb4c538ee639ae27b2c65afc4853248942608a14e962df18e5395e699662fd962249d17eb16f8b13660e87)
(br 37
(k 6 11 0xaf4fc5398e3593adf14ebf12734dbe49ede37e7e8f86b41d7f7717ecba0e56c861296fc4c8326f4353a3e31cfd37d1f99d7c29dbe41d7f470a7658a74cccb34dbe37e0e87)
(br 25 (br 67 (k 3 4 0x6bb2c4e8dd58b7d07) (br 187 (k 6 10 0xbf47d0737d0117ea1a0e29c9d6fa047e8a745483b649d40503c50df5388635ab68fdac175be56996a1a0f3520e9fa3e5f9bea5) (k 7 14 0x13f2fc30447538d6df1124ea02404839bea7a986fa9d5b10d3347d0247cad9be8f976d6102a70bd5b4cc8aa0341ac8d30bcd72bcbf37d4a4cd1f404d920eb19ad7c5f8a76f9371ae6597ea71be27a0e431be6b97e83d6c83c7d33afefc5f9be8385fa9c6b27ed9406b2224a726653d4c6597e6fa8683a044eb362fcdf4089c6fb12afd66fa41cdf12753a668f90758d7e6a0f))) (br 67 (k 5 8 0x31ca72bcd32cc5f94e6bb2c449522853a2124ea533514669a0562df1ae589b307) (br 163 (k 4 7 0x20f1f2fc44a625095260962df) (br 187 (k 6 11 0x2fd1f37d071ae8f996285576f8d77ea8683a048397e37e7e8fdac2c5bea1a0f3523e5f89d305bea5) (br 7 (k 6 13 0x37c6fbf5071965f9bea1a0e365011fa839bf532e921305011bf292039b0bf538c2359b24ea020b2a7184d927501afa044f7d2be8389e9f97e6fd642fd4e99a3e41d6241c54b7c4f35) (k 7 13 0xdf2fd0720248509405037d17e6f91f40dac5f9156fd649f97e284c16fa94839bf3522a6c93a808d9406a635c9b32ca194641a9c6f90d3320f1f4091f08653a3e5db59334545fa0ed94048aa0341ac91f1be6b97e63972a7275013654a47d1518483a250136483ac66b5f))))))))))
(br 131 (k 4 8 0x5c94254a748c966a72ec6ba3eb11aed9) (k 7 15 0x3db1cb32026eace66b4c1b2bf5fc4f3d8a147b5c6b966a72ec29db26397631da6fd0fd6392e699765994e990a13758ea31765397e599baad089264d78088fc64bf4dcc735d424c4a118e8fc04d722572cb1315894246d2734e1220699946a72ee32df))))))))
  · exact (br 88
(br 144
(br 91
(br 87 (k 5 15 0x774b51f4ab74584c0ab252ca4c29064baa69b866696e88d669328f31c94a7481102c5) (br 143 (k 4 6 0x4dc9923c5692a41b1c3f98e51ae44e6c729) (br 157 (k 4 7 0x265534dca098a6ea5a3150ab927a56a1ec7) (br 150 (k 4 7 0x99544c530ab0961bcaaa9bca494a633d) (br 73 (k 7 15 0x1531a6b917687a3d1b0f2b7a36476524793a31573651724793d8da53c719a6ba3a23c9d474b998ee4566364797294eac2de97aed0f478dd5c93a94e745bd725963647e3c4086ea2abb49d0f4793a5ca538103b94adea993a314dd5c91f73) (k 6 14 0x11b23c4a55a928994a98a2fd7234436ab4772ff8e26ebcac3654c53d4777231d292e75625cbf0f4949447915a8dce8794e4992e4c5c78d1494714a4c52e70225ca331ee685))))))
(br 145
(k 6 11 0x18a669fc8d97cb7a362e5265dcfc6897a8f304a7a7e478969fd3f23d5a25d72c71824ee728db5c4e5597e8fd6e98aaf2364ed5abf)
(br 154
(br 141 (k 4 6 0x17f5b17eb2b64b4932bc9b33d2c729) (br 155 (k 4 8 0x3649eb022d63e9d9b3254b4ada3f2f) (br 148 (k 3 4 0x47c56d0d391bafd) (k 7 15 0x1ba6ca3c4e4fd4787c7e8d72ed1e3b0d74792492a727e95c17743479cc4c599aa955148d7b4a5a6ea821baa0a5cd72ff8637419cb541daae46e85f8a5390f479234d92d4ddb0a7464d1549ca72eec2ab2025454356a722b5fa234b592939497864e5255052ddab1c638ad9c95727a80a3e8f9289dc051f4f5fa3150147e5f8b))))
(br 82
(k 6 11 0x4a52d3651f1a625d724da8c8f8c728e7696aae9793ba1ab4968d36cc6c6b99a6cb042528fa5c8f252af6e98efd)
(br 172
(br 46 (k 5 10 0x5e87f29caf62d6c4bd2e8791e11ebd2d4dd6b98f0111ea1ac223ea663c5463a6f511bad9) (br 28 (k 5 8 0x272b4a2a9918a5ca8c629724aa14172c59f9bafd1ae53936c1) (k 7 14 0x3f46ca02c5ac28f2e66c897c9943b3aa287ca44a95a6eae42e5b25dc6c35d73498d3234fd5e8ad304a39d9299690a5791b2bcfd2b58a6ca0459d5143e525c89b8d91e26c552bcfd34cc54080c5851e64d675450f948fd2b4dd5c8c5366362b47eb74cd2fcd715a7e946d31fa56b146eb65021509b62c6cd851e59d5143e522fcbb43cd98d8c5375721a67eb16571b447a0c6ec7456b14af3650227)))
(br 199 (br 46 (k 6 11 0x1ae6694ec5a3c971ae5394f2252eb946c34cfdb4898aca5ea3a89bc88eb74ad314f2315019c85311e9b224ad215722e5b281) (br 28 (k 5 7 0x1fa92ae43b97f1b06c9ee36254dd36582519fa81) (br 19 (k 6 11 0x9d1cc4b91e53a1e5fae51b26219b8944a3a226f2314f25348de25834bc3cdc51d50672146bd134694b48547d722e5b281) (br 10 (k 6 15 0x2e54146c8d1724e4895a5312e4cd366cadc8609fa6cd97428122a3f4c1b2e544c6cb892f47e9831d) (k 7 12 0xaf28cbb2965de2c2451db0a747309e374626889d154ad2c8793748a4aae43b97e47c6c585ba26e97c053113669a26d223a89bc88aab501314f24c4693343cdc51d506721fa8db4c5eb5cc5375722e5b281))))) (br 46 (k 5 9 0xa9d0ca32744bae51b12726cfd4793a25d728d9015e462ce4475ba891bab936503a1) (br 28 (k 5 8 0xb94bd1b2f45ca371d1fa609468d8dd5c91b4e525214c13f503a1) (k 7 12 0x17249e528ecbc978fc579762e64e87d0c44e524e972a30bf969b31b1fa49cfd26ccd478993653a15a7e8f47e9e4dd5c93d5bd5b2ec9cc04d98d844a3b691e48da4b7915a629fa8e99b390c53cae28e8ad476826eae437572d9408b946c9c9fa81272baa36609fb652f4609fb1d0a87ea3a9d15a7e9bab91fb1b1bab4a3a3c925bc8cd9c8fd314dd5c8dd6ca044fa1)))))))))
(br 128
(br 143
(k 6 12 0x1255052f28e9daba4de9a53e529a96f48d034ee83390b931d619ca829ad5c57d8931d419caba94a4b4b29ab093b26f4d4d5419ca4a60c544e98eb0a6aa9a4a52d774be52fd)
(br 87
(k 7 13 0x1fad3132518cd4356e535357eb4452926072919273924532274ab4d56110f52927297e8a1aaf2324d824e5150cfd654d9cc35612c69897393a1f292728acdc9d5bb7421e81ca56e389564554654b14bf)
(br 129
(br 95 (k 5 8 0xd12085648ca5af98ab708ac95ae8f0b76994aad) (k 7 15 0x6e99aa735c4e9721794eb70b72353549dae18275125ba66a3cc5933af2539f0dd5391e26227c6d25305af6f18226f2356d15294c15bd7c23c952e4c54b97f53cbc4e51e608c123d674bd3c28d4e6088ab74d1479ae334d13156f0f))
(br 94 (k 6 10 0x4bcbf146569830f0d32a67aa68389728f2fe4a264a955e82596531b21e2f88d4797f1518e69982fd) (br 99 (k 0 0 0x0) (br 157 (k 6 11 0x15749c93dbcb79aea5d3c25cd7a585b1ce4f2f1474b9262b8be3f8b7439ae54c86aa65b2ad4f0f09369a5e43d273156ebf) (br 73 (br 185 (k 5 6 0x55d1528c5fd2ca7a630f0fd9493a2fcd78697327) (br 192 (k 4 8 0xa9d35714d443e525b8bf8d8cd478a98697365) (k 7 15 0x1274c447972bc90f592628adc4a9d3456ec2c5a633505a5289729ccd374c58d9314550fa984e50ebcd65952953194927575758689728d73651318db32c591e4eac25c87f16a51a3c93a972f12e5aafc93a630fb2ee42fc2d8d8e657d8b4091e868c55c892a7a376631babeac6949aa1d79536b234d152530f989ae89e74244b9196c24e91e34f1625eb723cbf43e365d61b8f))) (k 4 6 0x7f4bc972fc1fe364bdbc8d9324b97e8f))))))))
(br 148
(br 126
(br 142 (k 5 7 0x29aada4ab924aada54a38972df2692851c2b14c1) (br 147 (k 5 7 0x2e4bd2bca38975b8912e646c5364879612e56e5399516f5929ca503493d1e53cd55edd) (br 177 (k 5 7 0x1a7252b45c95b614345ba3e23ca757b745ba46c5) (br 187 (k 3 4 0x8148d350af6e98b59) (br 192 (k 5 9 0x9b2e487b746eb14435721fcd947d0f2bc87a3dba3758b4f) (k 7 15 0x374bf2b4c897ea5a5ee2b069597ab9244694b64b4af364bd40d0e2f52d40e9a4b48d0c157b76f35915aa78955a91a23ca73649fabd1f6ea83a91235c895374832bd4a4886ede453e7eb48d96ea1eb39f2ea628869ba6d1b28fa0caf2cac5a7e542cb3d6149b6e95ab9ace374adb09725361a5e64a4fcaf43c8f95ec1965a0a56dd17ed90bf2b56e8db4e9f8b))))))
(br 134 (k 7 15 0x8f3044550f585bab748cc716e6892a6297e22b4b34c60c9c92a8f3f15a60a4b0f4985d5475672a4fd23a694a93349272bcee282c534cc742dcc9f91ad295e3289cabd4b4fd8d43dbb9d1826e9274556e50d55376b291d9451932608a3264c1a3a46d90acc54c13753f9c8a52dd5997a472d) (br 142 (br 91 (k 7 12 0xc514f87a4e314d12e4bcd66ca18b65c0a4c1fca35cd2677024ce50f455ba68abc4c5ae5c9a262c0ca78c8d351b4e5a24e70a5357f4e6f256cdd2e4c534d51b08d1584b93166f2d0c1374b55a67263897ac2d35465b1f) (br 82 (k 2 3 0x5ca8cc1) (br 163 (k 4 5 0x5446eb0496a071b49543) (k 6 15 0x851a2a330421d324294647af24e451ee69a1a26e93b2f069d35a516c9d97a8d2550d1b23c4558a47a17663758293)))) (k 7 13 0xdd2b46095a2b49d374af5bd0c314d1b09ba40cd92f662aac6c2aab96565a4693a6e8ddc092dacce425a81acaad19456d66c252f3a10fc8a972d67565aad348f9693754d9a97347c6ecd50231e4618b0331d1f5b88aabc8aaf44558b031bad9ac8ada073520759bb88797eaca4c6467ea1cd487a3e9fd1c8195e63a2a8dadd23988499cc472d5230b991a6a2feb2bb95998c0c375399aa46d96b92340e2725))))
(br 152
(br 134 (k 6 12 0x22b0f4e5274fca090f31d1a6ed94a8a2a31e733b1baaf3129e97192982b085698e5196b599ccb45182ea3ca3216b228ee2b29821c8c14968e4b646d9) (br 138 (k 7 13 0x2e45cb4ea993b9bab43c9575857254adc5caae638d12b2b9518c1d94cad655b39157585396e8c74e55a4aa6ec11266c92d2f8bf0ccad3048f26ea717ac7c986c90a51cd454a044ea94ea55c9326ea7cb5035b99b1b0c75d672d4952b488d574ad28e9da86dd336b23351b5e83cd64a936439ae68325) (br 146 (k 7 12 0x12d2bc23d0f5ea762e5592fe5a224a92e67e1a65fb2b5725ac72771d9cd1c34cb931d53ac90331d0f8ea6b511ba638c72d67e9cc7c6468e29c8323c96a54b9376b291832a9cb9375739a991a694d23c951c447c6d7ed9) (k 6 13 0x2dca3534c10d12068f275372e4c75b88f274ab4dcc726ed12a2b9518dd60ce4a1aa212681adcc1a3c3c544c897eb2a3eb79cac22de9a60cb45c959224a94e4852b6a7c0cbd9ea5b1b))))
(br 108
(br 134 (k 6 13 0x468bf5ad345c91b4bcb93465a3284ad35154696a11e53a4afd6ed64374b5a68fd264a346e5a3f6a28adc41faddacd84104b93769a2e68e374692e6b339) (br 138 (k 5 9 0xacaba5d1b44b53992ada9518211e4cc9cd3928a7d0636dd23642946b90998d946d1) (br 150 (k 6 13 0xb694a8fb0aa68da72dd1c4bf095ac895b6b444092aa896d20eb2b932a6eb22b0ada5c8a7305231fa69b74bf254b9ac85cc9c7134e9b25) (k 7 14 0x8f31cbf29c0a547d849d46dbb3518e478ab46d4e5fcf49ca6a71153275ba564a59ea541456114edd9caa2b926a255232c2bf123b1a4e9db742754d2f473429ba3751e51a46b9a096d3f48fb749a9fa919bb413067206d48cc11167aae97a65246368a232a82b92a69b8156c2aea732750c9ebf51e5cb76b325))))
(br 96 (k 7 13 0x2b68fc94475ba3292a991aea927a96a9aa090d2af3d8eaca28d5731d3b4762a8fce447e4a7eda43763ab28ad376836127a5862a4f46ec56722b495375396265a1379cb763a7ed6425a9cc95614750d6b90d2b59b51) (br 160 (k 7 12 0x3751f1baa6c548a9ba96c7449c348d9574e51f17254c9d1b8aa6a615614f49caa30d969615d45b97252d344de2aa69bb3926a4ae5a56e071b8e89cad254e04548f2b493d4377ad49a428f692a56596a736d2725453986b32b09396ed651d7eb44bd) (br 104 (br 172 (k 5 10 0x1619e98aa8ce51b4344fe7aa397286a9a21a9c972a6bf6a32d4d49eaca6eaa31d) (k 7 13 0x8db29ba31551a6a1b3921a66aa2b2cf432b397ea364e69b2d4d47e93d2a29eadcc8a5a8fa074727aa528edd9cc74aba6a8ea9a969912776d54455f22bad34a6e55892aa969bb654d67213d96b4ac89bb39b8c548aa1a7e83752d8eb2a296e2b2c54fd43673612722734d5c51b8a91b9a94d29e9d94da8adafd96935296c369)) (k 6 13 0xb726aa6a46629bb1f2ec6ea5b472ab5125a81961112c78f9ba3758aa8c746e9714763ea8c94b0aa2376ca10a819b4ad58cdd116b264569375a558c9d50d378e9593169b1525b0d)))))))))
(br 96
(br 142
(br 138 (k 6 14 0x1374849c8b3314a498a2490a7b6105d8f4294c8b09fd2728b22968f24495294b44486c248662b908d1e4599c9394493294972dd) (br 143 (k 6 13 0xa8dbc8cace66aa36316331d139cd5c272bb2e4a75b93654863ce6322d4c7536a34b2a231e332d07723c892bda2669bb0314e65a269797654571585a2fd) (br 93 (k 6 13 0x29caf20697abe3f91e2867ee344a952449324792f4b5855e2832d2bd3ed10bd40d2d4f9562432750c9b5395e1e4495bb74278bd978fed7) (br 148 (k 7 13 0x6ea045792d472f4b7294578a54b90343d276b8a344c95658b750c9b6ea4c5e94a344af37526570a74a88231cf2899842ad964298e6e92732c4ab44853752675126579fc2552116aa31e48d2f4721214c91a9544c792588c9d7424b48d51efa28c95264bd498953063da565393663a8d0289) (k 6 14 0x27daf1caaed2ad31913eafce487a5a9ccc4b48f23895257e725a5399092146e621c6333d0719ea724f6622de436f0dd9ea86b09724f52d989fa4f6322de436523298a435b262558c716c832ae7b51)))))
(br 148
(br 137 (k 6 11 0xd1136afdbc4f91e539ae53d2d3392d47d7650d192a55f4b232a1b1c978a5868cb8093950ef2a68cb3655f5ce432724a8c93703) (br 81 (k 7 14 0x25d1f22a8ccb503126af04695e3919523245128a88f4988124c8cd653153b2c8c89f23c91abd9621a5757d72564bd4c54ed90da2bb024c91a50cfd235196c85491b6f43d1b6588ca64571b65a23292d2d3726e91ddc8cac29ee053181936d70af44a023a8815396ec7) (br 74 (br 82 (k 4 6 0x93206d710f53926cb23e57b1c98a32d9) (br 76 (k 5 11 0x92a7a6e912688af40e028cd6480a33810fd2d92db1a9a40643450cab9) (br 70 (k 6 13 0x578dac59aeba9835d6c6bb883951ae51f0697aea20e04364a9be8af5ba8e91d1457a5a81893659b35913fa1a36c1a5f31) (k 7 14 0x163695794dc714845693186a428a9fb4d0b7c5b4240ebe418ad2455f7d2428cd945395e1e5195b9525c9d462caf3f69a2d4ddbe8933a8845b92616b5f2bc83408b45787ed6581514b9246fa2bc8316921b288c8645b4dd212a5454c4912e4ea3907148526539195147d244a92e4ea51)))) (br 60 (k 6 11 0x8792eb2a4c7ea2b2d0e2bd47c879764565a1270f46cbb5e88c9fb5959d3d81b5c1dcd723e028f856a9481539262f49348c8d44b2c2d5ba92a624dd215ca3238b642f52d47d4e3a9b244a02c7) (k 7 14 0x35c4045399641a32688e6b249e940723497b59d29a5e28ace9743d12dc3f52635d6f4d16e71172568fd49d261f54f26c772b53d4086cb74cb406462bd6e2f56532cd94b446a945797a659b2968d952df44e64e366867eaa32323eb72084d95a139035915e93a4d232dcb29966ca5a13a465b9046721)))))
(br 94
(br 108 (k 5 9 0x29490a6280989506322cb192a87d22481389faa713e2a8723891add) (k 7 14 0xf266d051f15750e1e4f932af9311576395727283254be7a35d764f4cb3352f8fc64505258c87d4c8d7375768fc848c97690a3efd1121e5416e8391649b2266254c544f5514c91928ad2349213345199a9b1544ca3463c64fdac93b4df4256433513aca2463abb192a72a0e22dcf51548531c482ecf5514c51527663a6e9ea632128ccdb2889234713f69b01))
(br 82
(br 160
(k 6 14 0xfd484272d12b4b93f89a1fd272b8c2344b93a8992e54f1512e5793ebb1a2b09279e91a98a5a1475d4f6327eb648ca628aa5b1f)
(br 166 (k 6 13 0x264d913b80a7a8f88d6cc854503353701af91a5ba4f3915980aaa5acc52d0f24d91a5b9014868693c548094e5dac298c34fd) (br 184 (k 5 10 0x484b9344d915a66abb314e52d2629ea026895b153f50d) (br 190 (k 6 10 0x9e92a66c6521069909464a8a9669213f490d1446aab394f6b30119abb0b9aca4315202255154b64e468958c9fad9) (br 202 (k 5 10 0x2bb196352d3f50d455211394560290b342b4fd809b25862b59) (br 208 (k 5 12 0x899599e99b191fb211195667ac695a31dfa86c048c9fb1f19abb243152bad9) (br 214 (k 5 12 0x163484953345b931a3ee48f9766ca02c69fa8aa1a66a647ea1a690ad3f6025e67a5d9b22e62b59) (br 220 (k 5 7 0x1391e5311fa8ac849ca5a90a6286b342e5618aa028c9fb59) (k 7 15 0x119585392732133490a728ca5acea2ac69fa8699a9920296a427ea1a690a78ca1a8aa42365153f4f266a04634fd809014b4fd9e976485b20b6bccf55d2726ccb62b591a28a9b2266029ca623648ca2a86a5479335023f521456b3c5)))))))))
(br 160
(br 70 (k 5 10 0x3747f25a81aae6695e6eaec6b99a6e8a91e62a4546da3a4c90a3263c7c3452a989bad9) (br 58 (k 5 12 0x27ad11f5610cd4cb74b927a6ec953113d93b12389524953d1c6a32d1ba68a7b214645d9b2fd) (br 52 (k 5 9 0x1ba65972991466695c611ba90a5a98a4a7eaec92c7c519fad9) (br 46 (br 108 (k 4 7 0x1f67afd2e5191a293c5531) (k 6 15 0x4b49eaa2fd484334dd29c254c85e0f2a721872268994e4792b8c31511b4362a9325a4c62b1f1ba96a62868d7375fabb)) (br 40 (k 5 10 0x4652114e5c89a2b8c3151218aa4c8aa7a6b9ba66aec8ca8a9dc7c8c8f290946d9) (br 28 (k 5 9 0x4a9ba32972a72ed1f3645daa28f8cd4862a465b243521242cdb28d94553d484568daa3336fa81) (k 7 15 0x5451f19a90c54d92b22dccd5d8cd4f526a8a8e254151e4375329cb35218aa3e3f4dd6cd948fa2a6ceb43362a265699ea3e12a689ba36a05233f5b34d2a2a38c24952d465219e9754853d28c32b34158a896a5521545193f4a36cdf48a9b22433d19b15366fa454d9d68d947c5699b15434fda68846c897374b9498bb47cd99191f16c8aa546cc84329564ba8c56a5a369fa79335022d)))))))
(br 76 (br 178 (k 5 9 0x4e5213343753d80a5a1fb01544d990880df480bf52d2ed3d8c8b94b4dd3362b59) (br 184 (k 5 9 0x3125cc0569584d92026cc853909ba9b3d456024b5a29c8a69fb012e64359) (br 190 (k 6 14 0x6067a86a4a5caf2a2c045cd856915180a2a96ce5213340dd31e734d243453f5254660211ba6a6f014b5199e8fd35ccd5d8cb234dd33466c862a4552d4843ea9a968da1c8aa3f9bb253f5b359) (br 196 (k 5 9 0x202bccf52d514bc97996bf49ea031948486a5a7e875255392e51543602406434d) (br 208 (k 6 9 0x1394849e9bb0119a90c54d91766c87ea42d996a2a405156e99a4513d90a72374fd6c89b18c6eb4ab73f6034d) (k 7 14 0xd9405152426ca028a9d480a7266a5a908d954501335218aa325d2028a9b28d22a4950d455b24553d366424852d9c87e91ac89bb59514acea45babea8ce4b91bad980d34365fa8a8fd495ba668d94688ac04546028aa5b391b321a6ee47e8aa4d9215b939a387e9bb012324069abccf48ca426b99abb2431512dd28722aaa2469257eb66b3ad)))))) (k 5 8 0x45712890abc06428ad6455e0296a1a8ace457847997211e55657caf5196ad9)))))))
(br 108
(br 76
(br 134
(br 148 (k 5 12 0x3235106eaca8758d4dacd84518fa2ab44611a4710ca468a253a5a91) (br 178 (k 4 14 0x1bafd96aea65ac2a19619ea3630a02a8a2b59) (k 7 15 0x24d8f12a9ed1d2316a3156d9691a6e862cb4dd64522534628823291251246a22d4a2a9a8ab76022a45494428ee46528a8d27eb48ba91cb457b75a35908acb591374bcd45011bad1ace2412f96a4a9ca9a4e515534c36125a9ca7ad1ac8a6ce53d8096d4b4fd0893454dacce6a37d2da488b0a3644cb551615454e42551a5ad356948c53596af98a9cc549cb76b371)))
(br 128
(br 166 (k 6 13 0x344da4e9fa790a7294f2290f45298a4e9fba50e217475295a24a87714a892554e65892d0d514d4fd1498b7d24612ec5a292a3f54b412b2a38c59aa468d1395053d539235783cbf56d50d355297add) (br 94 (k 3 4 0x454d7314dd) (br 154 (k 6 15 0x694ea5c5d2344b9aefd1b489112a525eba95e6998e87a96b18a531eaea18ab7e87362d6123cab31e72dd121be98e9bc8c65a6f15) (br 160 (k 6 15 0x18a3693a3a91a258ba27526adb0a9704ac9ca9bb9fac2a9423d4e5789552b745d5fa92a7b231594f4fa3691a6e94b15) (k 6 12 0x469fa9c8d19e98e97225230fa46b1a1e67b1524eab9a6595755b67229dfa0975393e5796b39a2a2add28608a2d93b3d939524f5fa06b255ba51ce68a90a2aa50a8d667aa2a2b71)))))
(br 146
(br 160 (k 6 11 0x6b67b592b3854ac9fdb4539064787b3f46d48d2a6b92b62848cf457a1dbb7912a629796ee445649353902478911ec55c558a6b88a922a935cca11e5e95f59515bb61) (br 144 (k 4 9 0x256fa49a8a34adb4d1135911335) (br 168 (k 5 8 0x18a9748c8912a1752d62d3462af43296b2912335) (br 72 (k 6 13 0xee5eb76f205d0d4939a6652154e5e95eddb086ed85a13e98b5907d214752adba5e885a6961628e391) (br 40 (k 3 4 0x5154d32244d6539) (br 156 (k 4 5 0x2b296a047e9ba34ab335) (br 64 (k 6 15 0x1631f5a144d45023dbaa28fa44c9c551fca9316c210449cc51fdbb615b78230a5eadaa698a3fa6b613f743592b25656da6afa34a3e8aab698a54d66c391) (k 0 0 0x0))))))))
(br 144 (k 6 11 0x1e48d478ee1fd2734c8d3e8a52ed06d107d5b5a2712369c9965aa5a1452d235a28911a9694d46d399eaf2295155654d1b4b54b48db6a5444a2a274ab4ba1e225236b84ba2a774f54ec5) (k 7 12 0xa76a4951c49ca821c4a24e4f691b144d48227a43e44295e6824f5414d52238b743756d44c218956390a6ecf4314953767aa5d16b22466ed667220d673756d4ac6ecf539a08653753d9ab444a4b0d058a4492a6e91b26aa6a7b394a5a315)))))
(br 94
(br 126 (k 7 15 0x8ca9cc535cbf2525f8ee4191e185015388126b015ca5c948e262a825048d809b45464a8ca03850e28ca03690911c6529aa4a24ac553e82545418ccfc62929c2a6ab6a034d18a3893544e02202bf44e32418c75cc8ca5) (br 81 (k 6 13 0x3d9c4972a57f25455011254057e97c645fa367d11a38a3c2632548515af8d30e3432bae492a4280a2a4947b61515b089d2e6ae2352da6832a5c7b9791519c8727e36c5) (k 7 14 0x1011c480a35314b52915f190b924c9d48c8927c916288124c91274e21129f1c493244972ecb969840a9c7721cbf27d521124ea9cb92fca3a6a34a522ecb5214dd409c42feb6b488938c651f250a240a62908a727cbf8aa0213e5ac85013885fa5f27202712351f1b)))
(br 82
(br 126 (k 6 12 0x611063e91e282411f54f01061094412067a97863d652d4a4f24e626dd1225c49158e524ad3d80a544a4b23e92b1914b1751328ec24d602b9) (br 141 (k 5 12 0x23c9528ca6a7ab28d14f66a0eea732c851e4a3469a7214b49eca44b48d518f2174a31e67b15) (k 7 15 0x46b46eaaf95e7d1016b95e8923d5712d68b3aaba5444a034d34248519afae43444ab7446a869393149e1f0147a5a9488f8c92128d0b2f0fa4a9a25c8a2a3e5166a8ad84354e57508346abea1d360296a5211f614e4398dd1452d57946550791adba3e92a28caf809a28d0e65198e4251553103612dba16544b6dac2a7a4adf49c92b712daaea7b414a632cb)))
(br 148
(br 70
(k 5 11 0x11565d84712148f21a8ad348ace423d3186a325190daccbc6ea2a98c6c6e92afd)
(br 58
(k 6 11 0x242ac8b5214912549d92a3c4291e4892a548a6a1b5f15d724358aa315949d134c523869254344d4b6328ab2c90c6c4e89d11f62abcab488c53752a4650d58552fd)
(br 40
(k 7 14 0x2a4b52745b1c4428e2454845a90a489a34d59448d64214a92d491485277d0934e8fa6898a429525a92225d1c535469c91565a362442c8e2c5374b97ea43230a75c9a25195e5348548919434dd1f5452453a2149d549255aa4281)
(br 34 (k 6 11 0x10efd46d4e4f946b9122375029d03dbf4cb1c502c509a4e9235c5611843da45fa464d196a2aa90814853165a36b5) (br 28 (k 6 9 0xa34e52f46cbec9448aa22095230a82fd2b21ed158d892a5c7b2372337596254b92a5fa2bc974554681) (br 22 (k 6 11 0x91184d14845ad3468a622d69b475943753d4652549df49ca4a8d8dd2e5fb2323335092a5c6ba267b48cdd658af3451e274a91e5fa454972bd4681) (br 16 (k 6 12 0x4950d0c2489a290df46e8da4ea42152fd18a5c96add2744e9a26dbea04b0891275a224a852549d5c8815446127b215aa634d0c0ab25ca04915453192a2a8c9fb35) (br 10 (k 6 11 0x2d4a916a54a4d650d1184916b527a109149df49ca4a8d9fb231fa2d69b471a290cd48d90d375962e495a32b5478b9244952bc9d2a5fa15e9e9ec974554681) (br 4 (k 5 11 0x1025190a4aae4913449d2d48aa327ecd45496a3f6462d78a3f66b65) (br 64 (k 7 13 0x4ab145ca145c9b491344c0a82a29229d0c546f5ecca5669ad489a3617c54a5cdd658b9244b5478912a49d7e85395e7b4549751df44892d2d4d1aca8a6f5855a47ed344e90a519fa971fa6d37515bef1428d724884ab75191958a214fd5496a4ea421724e8f4929e46893add4b4b5a6e544b5725a93a62a7a6e9a28ccd4256b9274a97ea428ca2b65) (k 6 11 0x12c184d12468e90df440d968d861245fa46cfd25c8c48a82309a2908b5a6891504613452116b4dd68d14872a931a246cfd918fdacd942464a8aa4268a3335)))))))))))
(br 70
(br 160 (k 5 11 0x808ca68a626e8dd7e8d190a749512a96a0298a2aa919696a4228d2142a32c5) (k 7 15 0x21a988dd346427ea747ea548da2a96a42c521a98a5ab518a56d4d48e026e92198a5a2ac7315663d0d2f4e6324c50a2d48c96a80cc4dd3451e8a9218d8dd2a5fb351765189aa8c9ca6a90a14869029ab2d8a146c54b5355a95359))
(br 154
(br 52 (k 6 12 0x172478f64ba746d3752d152fd1212434509f2e8dab94dd968aa362a4af2d43da75462e4a9275fa12e42946b92bd1e81) (br 46 (k 7 15 0x928dd80a32b522485244d11fa96aa451a36909fa92a74a69bac50dd8094b4f632968b99089ec652142a723753d4052d46485224913451e1ec8916a54a5a9ea5d464f4d13752d8d825c5f48cca3c9a26ea02b92bc5caa49d7ea2a81) (br 34 (k 5 13 0x80a2a96a32172a2c05694e45cc852d13a9ec6502cb25aa32149293a0f265154855c9bafd) (br 28 (k 5 11 0x4e9a213a7124c795a97254b2c2053a9ea8c274a92e5028a8da851522466537572fd) (br 22 (k 6 10 0x2a4912e45b5253753a62953411221b526212028ca2a7edc425c9327c7ea5aa35c8713753a164653756a45552232cb2158a81) (br 16 (k 6 12 0x236b528c85244d12e4a927454bf462972930a76e832ae4dd1d4a97e88dad4a7244fd368809fa412453a81) (k 7 15 0x28c8ac6cfd13a5c479565136590a8d9fa4b13a5ca4c244b5344a92e45a8aa5cc852d0b0904914ea7b196589d1b50a24a5ca026ea5a8cad485244d1478b69229d518584ca3c9a2809bab94f45c8eaa9275fa81122314d12a4fdac89d2a4c5a08969bab91bab5314a9101209229d13a54bf50215)))))))
(br 71 (k 4 9 0xaf2fcbb27ca3455192144064e3fa32b9) (k 6 15 0x54848a9c9724c9f2549d2a64a3753d2764218eb68ea9d2e632850794e53f628c654a5a15ec52e4639093f48d3d8cb2c4e92f2555e27a9d2448ca554e246955d8974fd2354bf44e952af95ea3))))))))
(br 128
(br 94
(br 76
(br 110 (k 3 6 0x25263c9d0f4551b) (br 138 (k 4 6 0xcb46c518f46994469d048d) (br 82 (k 3 5 0xa731ca31ac63976d7) (br 145 (k 4 7 0x11ec725c5f1769f47caf) (br 166 (k 5 11 0x2b2b69723d99483234a09725117c242832347b1dd8a639a69705d3497289) (k 6 15 0x24ca32bc25e92a367d1fa89a0c7b1dd8a6389790e90947554a5136591e32cc753823d9727234fd34cc5c2a5c89))))))
(br 68 (k 6 9 0x2349792750c669c48d47c6c669a72521e4f91963a5e235baad19a25ccd2b51a0e633a74b5334e227c9720d52cb) (br 84 (k 5 9 0x9f9389f818bf8d8bf87b2cba91562a8c44e46b494a6bbf4ad) (br 92 (k 5 12 0x9728c4a5fa25e329d093204911f47b28d2e53b144eb5c46cad90a2651b1c7e95ad3) (k 7 13 0x46d2528ccb26aa6bf4611a67e8639ac613145d8c262a06b23f43150359c492532cfdbc9a4b48fa2a94a9888f26c7d314ad4894d37491248490da4b94a912c87eb2cc218b4d2b4fd494b491a9134ca432ca32da48bf4694b8972f8ad5292591c644086e9a4a54c491a62234da46cfd28cad31d4a919484899aa548e3271)))))
(br 148
(br 143
(br 152 (k 1 1 0x12f) (br 137 (k 4 6 0x1ed7f0a59ca8c8f32d2f) (br 167 (k 5 6 0xa59cd8c5368a90dbd2f1fa9c9ba3f5195554b4b) (br 187 (k 3 5 0x81ac69a9a745) (k 7 15 0x91246b927251dfa6ea949a8a5375fa3756e5bd9657c62abeaad2cb1adea5cae725349792a5f4514da295b60d2b58efa5356e9a8cb529214bdba91ea43f535529ba91e7ca2a4ab09962ea5fd15477ea7297a43952c612f4529547a5976516062dda78b29ab4a46529bb81)))))
(br 129
(k 6 12 0x225312728da947eae452a6244aa45dd4a51527566b6294ad226d2635355de469895f2dcfda6b2c52aeead851ce646a6b4498b4c4d55b4b8fd2746d1fa7ba68a32fe46c5)
(br 101
(br 135 (k 6 12 0x53d6f57caca4e98a9f7368d9b0a7a5e4ca3e2c58696a3a9e98e0c3764e5869e98deca69126ea631b) (k 7 14 0xfd2de8996fa78a6a042a51935a425fa955f4b0a94f91e4d4b72265fa9468b75234c55e3745f94e478f2a54c4e62bd2f2fc3c8af5f90e75126a3add2f27169534a0a969691a62a3093a5ca55369698893a5cd7bbb1a6e851a94b9314ddc094518b5927b274c46ee0772264dd224b92b4a92d6ca28c98aa73b1b))
(br 178 (br 59 (k 5 12 0x49d1b29ad328ab4a969089191e5bb754b4d6724e6c252d39a1a9a314a92fdfaaf) (br 52 (k 4 7 0xdd25cd134c6e97e5498a68a9aaf) (br 45 (k 5 8 0xc5344a91a2752949916e5192357cbf9ca9a2b2d1979faaf) (br 38 (k 3 5 0x15948d35234a5) (k 7 15 0x15a87152448bc714845691438a42512b66ea46991528d21e8da954d18a16edd9caea4e6c22b4b728d39a1923a68a92fdfaaf09728d023c8e2449a2548a95351a5287f17d324bc51a6f43534fd5788c4694a344a93f55e310d3534dd4c8d14c4b92894a4684cb74bf34c4cb44c52a55e3f))))) (br 185 (br 59 (k 5 9 0x28cd357c50d4f44e72ae8b494b39a594f16f2f50e4e2a5faaf) (k 7 15 0x4e49ca872712322522316b252a62af0d343c7ea1eafac8a1abe4e89a639d24ea594b5dd2744d315794bb90dd2bd3252e0497a4a375fa3114a3f4ea52d0f302af11357e75323f25e9296e3f4ea5293493927698b750d2f21ea3494fd0a56e94e3e922c0a65315796c98899a5a1e4e64e3144498add3455e69)) (k 3 7 0x3f532dd244a92fcc5))))))
(br 154
(br 99
(k 5 8 0x2648f1d4a52d444d32dd29c1bb635153190a271f)
(br 155
(k 4 6 0x2e525206549728fcbc2a55f43)
(br 92
(k 7 13 0x5a98a9340c44a4698a9acb1234554d3f4ad49a0648c6d534ad65a6498a465569ada9231974dbe899536c25d15aa68797e824995414653225c6d225154c76a53531a29a41e44d1b62a44a4698a9a75036932a31cc97659a2a5)
(br 85 (k 5 10 0x1fa2647b23ca36897e62abc2d4a98792e56d5e51b2c4bdbb03) (br 162 (k 6 12 0x32d2f3f4344a9aba867ed6c6d1a256a5e9ca245e55b6595b6ba94a58ada1d63486b23f6f205d449aeacb7a9914ad19cb7489a9615a52a04d19c8c514a62b7465acd3531) (br 71 (k 5 7 0x993448909d6886bd6c4cb756a568b71270f4654b61) (br 197 (k 6 13 0x992fca90896ea2a91ce57946456489265396eab68aa9a4549232cfd2b90f4553932d84bfa5e43d9673) (br 204 (k 5 9 0x2daca9224694bb90a9b694b9d1ba8a94b8112e44893ac6994e5ba8a8dd528dd294e761) (br 57 (k 5 10 0x3e92252af2991a4891faa94641ba7d245322e91a454dd4094b61) (br 50 (k 5 11 0x22515534dd0377027d5b48ca4456912690fa3491948f0c43eda48ed532264893451a9d) (k 7 13 0x1d43a9f49117ea514d37502374912753252d8454af23ca7248e322d1395e532314bf2b491349120f5528c85364251a7a99174750dd22712bc9272ed03456b28ca7281b087c2a519264fa22522374d21029cb75155348aa9a99b091a4912b2fcad34672bc9128c82aa64488aa52de45da068ad646ece5191396ea9a8a926c23b1794c869244a544a322f28ca72811d444a728ca96c257)))))))))))
(br 82
(br 166
(br 92 (k 3 4 0x1fa8796ecb) (k 7 15 0x3f51520416c9720cbf19add1fa4a95a7921a8a8a50369034a06d2590d2188dd48af23083246c4de1e8dc354545531149614dd4531cf3591362b4fd2dd966b98f3916e485034f6b2bc89b2de72d113b90a2aa2a1a2423594663adc6e9aefd18e47a6e7216e2bc9531cd77eabf39d487ea765babf3943515bca644ca364d865d7ca34693b2668689))
(br 172
(k 7 15 0x81a3cab2e4c70b931cd63c8ad5f99a5a57756d1515b31464c7c79148ca2a15e36a98813768a32c9da061a638763991546cc7d296c5164e86a2a9da5698de43f55e3f6763f607630aac8cdd45672a992f2bd27a588d9facb2bd57a18cb55d65a2a6254cb9515159dc845793681abf37)
(br 184
(k 5 10 0x4855515537732b4cf51945531079b48bab2cb728cfd5489e9faa927a97947994c9638c97341)
(br 190
(br 178 (k 7 15 0xc7504939fa31e46de8a9e1726d08d744d3bb4a2a812724e6827e8c2c8a42bc9a26918e68c6447d85375159cbb216a6ea2b39dc891b42c2a2b39d4913486f24e4618ca6424f236f44de85854567290ad231e32890bf3350286aa46598eb9) (k 5 10 0x713f4612a499464b91753f6d24caf2516322468aa04a99c972691753f55231))
(br 202 (k 6 11 0x58575262b0a32ad091b43555a59b3927286a42fd155204f22cb32689615d4fd5487e9a47925e91a2aa99c9458c97341) (br 208 (k 6 11 0x1752b4cb2632f152aa972bca2b6119a568d749c9b2ddbb3927ab6c645a4dd9ca1a264a99ea42fd06ec9d1fab8baaa4992e5274665e19b0355c93b2e3637672375fb41) (br 214 (k 6 10 0xb92728d9fa3173b43ccda396fb91a24bd12691199eaaa4670abb93955579435ba8aa64166728c8fd4652228a87b2cfd2dca35492f2338527add455322b57341) (br 220 (k 6 12 0x1153753124245672224b998f149e9699ca328aa634709bc4d759caf28ca1a9091b6bd6d4ae7a98c8c4e54346eda48c9531dfa869ba277995a5199e93946d9a2e66341) (br 226 (k 6 12 0x334dd435854545851b28d525c9341728cab4713f4486da9ea62b499a8ace5025a47921a55aa4b9a09191528ccf44ee464df0b394545ac853365) (br 160 (k 6 14 0x3f45699a639e44bd43b48ba7eac3a9664d112268c641c8b23f523455023cce45845d157754e5960fa6ba756e518bf26c957eaa47e9ba24e9cadab1a3f8f48d47b288ace579464d29921ab9) (k 7 12 0x232892e49c9525ca322b43691a5699b393f71e23f393f6464e4fd0bfafade8e81172549554e519c7840973399191511a6ece519a39a49e8b72e57990a1aa28aae15939ca2a465394568e11f89946bace5154850d23295cf64699)))))))))))
(br 76
(br 160
(k 7 12 0x4e94e9748d4d45425d9681ae4a93741732356d15374ba5dd6316f452e69a1bb5951d1bb9246545394ba9a8a831e7224b45ba535233758a48d155155240ccb5cd9452d755650d4f62aa685798f5923f674f6462968fb448f31cb94b897ab24aa7ab72adba69)
(br 84
(k 0 0 0x0)
(br 178 (k 6 11 0x1a253cf48ca7a86c8c4ed3790a8a8694f63e7b5b0454dedec08c7ab93731e724e68a86b7515179b68822ab02a29734d) (br 184 (k 5 11 0x16d604552e57918e314b52e54b31d2e314d14f69a10c9b31e468a9bb59) (br 190 (k 7 14 0x2450d314ad3745158a515ba10545688d1154c5c0ce411a6eb14c72b4d19cac3a9146c8a2779139455218f96744d2149996b903ab4446ad4d329c86a72c531d2e2375b448a2a1a90922d12e44952ec5a68579658d5dc9b31e4655d99515811455ace50d6e84b922c52ec8f31cdd2be2b59) (br 196 (k 5 7 0x5ca5c56a2486a7a63c8d1527add10d6293a5695747ccb645722b339435bb4d) (br 172 (br 110 (k 5 10 0x1550699caae3acf575272b0d342354d9cd14a6c3515) (br 138 (k 2 3 0x181554b9) (k 6 15 0xca3ab0a4698a419964794e5a90d5ca5c56a24659ae4b93e5790d4690d3a98f2327290a8a86846a5c7b3f50d6295a32d734d))) (k 5 9 0x4951508ddb58112e3dd158a5155a2376d515a3392768f9964bccab9))))))))
(br 160
(br 58
(k 4 7 0x9d314a9196b9374136b7274ab689528d)
(br 52 (br 64 (br 110 (k 3 4 0xbb4e92369) (br 75 (k 2 2 0xe2d1) (br 152 (k 1 1 0xa9) (k 5 15 0x47cc70cd09b5699a6db486a62b129c9721b4862fd342c93663a3f2324aa6a7b15)))) (k 3 4 0x4653922a9895aa9)) (br 46 (k 5 8 0xf28cb4498abea90c53c84157cc5548c52c862a4d03146cb5c863c8e3281) (br 40 (k 5 9 0x46965336d2790cb29d9a4e95a6ece491c6449996b9) (k 7 15 0x314f291464918a32b662a90bf918be2e52e2762a9883d8daad314952e6ca18b231525195a2cc55311b51a56d691b42b4fdb2c8c8da4b150bb54ab28c8c6fa16f454542dd234555b690ab39272c4ad2592e69a6ea0433456d34f2235525c8844c5528c92317c3c8b25cd34548b25ccc451c546d409ba2d1a26e98a139464f636a04dd5683151a795a5194893145456d957d2628d5497239)))))
(k 6 11 0x314dd2b4d10adac9a27915e658b732d8a5695919a4e965a33918923e3e32d1b2ec9b28d9a6b9ba4e9a289)))))))
(br 104
(br 148
(br 140 (k 5 9 0x21f6513f97abc4fd69498fe5dcb51f40c93a1e81a3ecb) (br 134 (k 5 8 0x4fd2716e97a9b651135696e43e5e37672af24e69aa23152f5b959244a5b0cb487a2acb) (k 7 15 0x13d25ea6d945ba5ea1abc6998a9a95a58d755856e97c7ca88c55b9358d8a5b08c511a6ba8ab72965f2d0f6488a349a3e1c45118c8d4eb2cb0a8228b22968aa468b2a6449b42a394aa350c328ea4694a62976b746c5796ecba68911eca524ecb121a59764864f2f46d43ad84a91a52adc449269946ccb6ea631d17e9091d4c5961465fd94cba192d40ca597e909974f35cb2a0665a6f1d9c9034b63715)))
(br 138
(br 142 (br 141 (k 4 5 0xcb4b53920696d8465a5b31) (br 101 (k 4 7 0x18c2768296aa4932dd27) (br 91 (br 84 (k 0 0 0x0) (k 5 15 0x13966946a5a7ab0aa290a64613144ca5aa524448532489e4a5a42b9)) (k 5 9 0x932bc24e86bf8954dcb9518af4b503338bf3dce44dd3d9cd348f)))) (br 82 (k 6 13 0x916059927adab5286da4b92a428cad265a64d96e52ccd35d3ba09556756db28b931d1b9ace4c8aeaa5a9a9ed84348a2264b94e682586ca5a5395066b2125a2a4b9a0a6b31) (k 7 15 0x4e51b0b95b8ad335359c83c9729cd05318d8b4d0539224a0a72b9a6a045a4654b69a0cbb6cf4b91565ca37359cac22dcb907a3ccd6422a4376f23eef4535694e69ecd242b911b5359a4d697a911ba78a6d3d554f44a398b287e2c29b797669e635794b76ad49bac2a7b811977710d5b9554367265aae48e873b196a1a36b0c9e8299)))
(br 98 (k 6 14 0x9dae69986d04a0a1b3909fa46991e469a0a9a9ccb48d1325bab321041a26994b89950d399189ca667e4bd3946c643a9458ccd47e90d5b83dcb5038d899484a3ce559a693946d131d) (br 143 (k 7 15 0x32c2bc9f2e5325b99627ad332cb7a68a537452adf0b3954465aa33106595b3524cb74c8cb2b4932dd1a34d352b52f32cb752c8465a5e27298d45358ecb42e66aa0a3a23c9cb1cb9246bb5b8a556857d5d3f12e57c0d9697c649aa7a4d4759c9394d51ab093590a324b53b4d5615363afd) (k 7 14 0x10d083376829ca8a24c5d90a1a8ca6448532a8912548ba40a625f4c78ccd490a62435719c9524e52f4d632a528298919ada9b1d091ce5324684cabe1a0974e5326ebf48d5365a988b2a642665b4129b3d908832e4abc8c64d575fd434e647412353f4c6321325ca5c353743a889b2a7b211394bc666a206991e4b913d145324e8925cd3456e5e8da728916f313763abb)))))
(br 84
(br 140 (br 98 (k 6 12 0x48abd0328cbf2c297aeaa1a4a9c844c87ada04a0984917e89151a5c2b4a3ada249794747e82205412457a24da112f40aa35951e521969ca5e56a04911866b3f2865064a2f44093b417ea7323) (k 7 13 0x1594cabf3f4c486891d0498c7492af5354ecf428cb752a624964644892de5bb15e81a1e9d1bbac959be953a3a6a5ba9c4b94687a4d962b4b7495a72916e9793f2965cd5c4f96e53c0ca3658ad4e52f66c7c4e4b79894a91ab6bb)) (br 102 (k 0 0 0x0) (br 152 (k 6 9 0xbb32c8ec7c4a9471521a8a9474d51d2f64a40e362269d24d0d4745f92a51c559624a9eb2c92ab5af29) (br 148 (br 105 (k 3 5 0x125474a55dc51a1f15) (br 107 (k 4 5 0x2fc86a9465a1b232248d96e928a343d9715) (k 7 15 0x294972dc4a97286a4a25ca58ea745e45955471434954b9259fa9c9e889a049192a24546b293a3b151511593a932868d4408ea5107b40ef47ea3ba110e40ab29ae4d2e28d254351251c4f52f4085ea5d22a0bf4b1c95359f8a0de4a0c950d918bd17e8143e2ac5))) (k 3 3 0x45486a951d)))))
(br 92
(br 148
(br 101
(br 98 (k 5 8 0x408e2288a34ca5c4fd2f47d2e8704aa04bd4ba7c23e87254791452eb7) (br 68 (k 4 7 0x91274328f64897a7115a5513e63) (br 138 (k 2 3 0x9d484a3) (br 143 (k 3 7 0x3f55146696b7a5d3f) (br 58 (k 3 4 0x2fc8727cb7) (k 7 15 0x4cd6d47038c7443a4289a652e1b88744cce21c9735ce62955f265469312e4991e24d7e2956e4316e8e94a2951d62d264d126b7a4e399465353187a065724652890a263c97e9710e8994a671cd26611ae5f90e4f96e6b))))))
(br 129
(k 5 7 0x2fc98adc48d3f92a727eb5c92ac25ba728da5ec5)
(br 143 (k 5 7 0x2c25bc85192969fc942dda663a426ebf42dcbf6994f62d81516972f) (br 94 (k 6 13 0x31469a32ad161556421d62b1b09d44d8e519a662ae62055150531dc8bf2f70f4ff5617e814c73b2506ea1c5362d26316b252cbc6b98e53840a429735c9f48d8afd) (br 150 (br 52 (k 3 5 0x1212f286bf51923715) (k 7 15 0x484464dd31d4ed591b2dd8a5da04978e48d9d463a94488e22dcd30ca388f2c54089518a569ba816ec17d0e898d62f1c4a246cea52a4c7e881186725f4b75665e8d91b1c94a288c44853212238a652624e3a2894a3f09bc756e28f1d8da5e315fa3f4a24bd4a4d)) (br 192 (k 5 9 0xdd3158b126374c51ba9318a499350228d948c94d274dd49a646294d4e6ca69) (br 52 (k 3 4 0x9962cc52327ea4365) (br 38 (k 4 7 0x294b2b162b98a52a4c216ca75) (k 7 15 0x18a810ea450dd4096f1d28298a42a528290a6462a3a3a94a34cc51ba992950a54440d854123b314846123a511ae6996a6ea64699baa5b285731462dcd1ddc961545314847123ac598b7313a51051a88e2b0a42992973a9318a4c9615c5214c43149d5bc76ca274a224298a4d4a3113212238b3a9905ad949567532389444c495cea95263f)))))))))
(br 140 (k 7 13 0x2ac98a7ed3226c7146a5a7e4fce681939264ad17a9fbf498a82b76992152cb73f58f1f23e4b51f639aebb0a0a4ca74d51f12221d6340a429aa8224f2f47c9f5ed6d2e13e5ed6cd744850448af52e4fd6cacae2a0d451f9f9352f646c5) (br 152 (k 6 9 0x12543431ccb4b63a10b351d4bd90c7c8e94abb23a5ea6a488d332d7e4a935474bd29442ac29ca4a45272928beb22f51d4d64315) (br 160 (k 6 13 0xdd0b09bb4fa59aec0a765f92d376b31525a9d9970d11542aa23155196c744da9eb28a6d3eb62ae9cd5456a7379375258a9572b52d5d8ad2fc9ca5f4f1babccee3f21) (br 144 (k 7 14 0x15527e3a97ac2a3a2de9a12e991d4bd91d942f45aa66c21323a93f40cb4b53769e27c7f44d6caba9a6597a50d5b4dd85586d20f7225664a2f4cb494f22b291b42beaca9baf6aa6ec54628f249885abb0255cd22a335474a596aec5b89796ed332cdd528b74bccb12f2698a4299681196391ba32d021c9747ea5e929966916e979d40fd6a2d5a662996999a8c5374c734d7b1f) (k 6 12 0x11fa694a81435354946ec74476e36523a92d84aca9a8682fe5a8f92681b0c54bcaaa86a2a92a6a10228c563b51))))))
(br 98 (k 6 12 0x519561fb4f27cc793a90cbcb1c7eb625f5bc2a5c20461486b6879ae891032f8b528c9d242a8a82ab43497ca52e87947225ae0fa3b90697144894fcfc4a6a23368249d03488ab62e4323) (br 75 (k 5 8 0x931131f2263c92128e8ed44bb47d9a504814857aa7) (br 145 (k 3 4 0x6baec659fb291fb1f) (k 7 15 0x2f4539268fb346b9964e91f568935a93524d9a7b04858f2532d7aad9452c290d655a28e8f96cd366a2416e54e5e7ea733d1215067b6518e559075b5387f4bcaf5d82ed8e0f6c723d4553ce4a32b5613f52f32e3e50d7f5d5412456114e4a9af2f20651b2e52a5)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, false), (100, false), (94, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, true), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x420040000002000000000000000000000, 0x209ffb2402080000000000000000000000) ∧
    ClosedState 115 238 (0x80000020040010000000000000000000000000, 0x48249ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x20040010000000000000000000000000, 0x8048249ffb2400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 111
(br 151
(br 128 (k 6 11 0x1ae9b98e8646a6b2121a9895329252c4a72998991e499ca499ce643270c12859a15acd344c12d52225d5e6bc64a284cdcd83939af1b) (br 93 (k 6 9 0x9320d331824a662a524694a428c84f99c5793abc1f5a24492a5f94f1d0be5f85e3466e53c24344c69a91a4851d4a5fa48e32d7) (br 88 (k 6 15 0x3f47f4752714990a5b5b46c8da3b334a42fc254b5434dd6f91a528ea36410cd3055a688c94a83468982669d43fa6a7ea4e8db7449d7e66966a9) (br 78 (k 6 10 0xa1b063196719152529ba6b96a5e848943192a4fd64cf432cbd848fd64953290cd4763228672a0a5333) (k 7 15 0x5153b2bc54a1c67282b389e319672705e425453768e9994721d2735d262fcbd324c12189a1bb27464fd2b86e99654af4c92fc5295ac1308cb374ad2fcd7358b5374c9304d72fcea32cb5324bf304ff2917a6e92a5296665942489321962fd27274d4fd4659224ca140c4ee32cd29582a7)))))
(br 145
(br 138 (k 6 12 0x3f9091964e9ab7490982ad28450962608a164db41fe869ad253d0a4a5a65d0cc65452993b44688fa60922579ae5dd9b19) (br 93 (k 7 14 0x934b4bd155436a29c921a4a329e85fc9e52af15327d5f3109324e9ba7aaf6892d2bc9ca7aa3d257f1d1929495260a94638a9a8493524bda3ade4a67e9bc241ba4aac4d13185518e6a468abd948d47632d7) (br 88 (br 148 (k 3 4 0x424d12b4dd) (br 158 (k 3 6 0x23a579af314e549) (k 7 15 0x15a6e9fca7b1693927cc93fa9a4c49e62a4a5a526734727284e5c98a5a9aa124de438d10962cc7664a195337a8e0c938954dc4997a5f29287849274d48d6b95357de42a59a488d1556136f25a9ca9290a13650c72f612488d12b59a6bd6c49d5e284d12b59a48a3b33))) (k 6 12 0x19719caf21d0717b3491a8ec9c49cae138c12fc8e4268e4392e6b8d72b646c9d47498ff290a910a569fa46a84818ca7224ea1a6ac92a66215e52aa652376129d))))
(br 157
(br 138 (br 140 (k 5 11 0x24f3315d5b0d2b28ae46a4c9cd1c669825edf4a3e6499a736f0fe538e63189d59946c729329) (k 7 15 0x4c501137aba4263947534a9d5d3741cff512aa52501b6a344d91b890a32468e4866e4deae83858b34c9244a5424fe55d3741c2c59a52a127f1c94755d4f41c659fc8e55d212443e9fcaa40d5327d36405094a51b431629ea929ca52526120a527cb15acfea16486593ec49fc6b2c49368a03351554dd4384982aca82908d137652225594ce0327)) (br 128 (k 5 9 0x9fce453acf214dc53a8f334c49bcb529166c78b358e7e29d7360cada4d434ce4327) (k 7 15 0x9ec7541292d11629e9fa53e6731162162a19273d63d474fe4e9aa63094b47ea6e93849d9689112dd3461329292245315043390e26caf8396793a4c659828999849e862656633607471363068accafab7ccd4e1aea727f4932d5b2b69fc9d4f94c64938954dcdd524a4ccd6252498a32a4a4f3353824d926086958b749ba9e9ade49fa6ed15265321)))
(br 169
(br 141 (k 6 15 0x94d1d774fd071364e52d5a4b52468e9fa0f4362441d47a1a3447507a1b12849fc58a0290a136d12e43a7e66a1283aa46ba1335) (k 7 15 0x31c404bb90a5226acd4c62a45457ca61226ca93f63b375bc4d62a86a42263214f50d13159d0da89fb1d99d5c1fb338ea529a9355462a84d1c54539a495e658d73365a436caabd0c26a7ecce4294a2a84cfc5447f4d6625793f26d354a61286898ace1cc9b5de87472874f8ec0ca7926ad94e2dacd5642c4c14dcc62a6ba1aa2931504c1345214de3b07))
(br 187
(br 163 (k 7 14 0x8b2d5672124b6369f865d0d8b9392d46e0e46d2741f066324e9fdcc8aa1a213434d5198d865d0e4e9f92d8382fd4234a3a9697a65c9ee673115988a1c652d4351b6692d2f63a1ce4e232cd2951d49c8623b2d55d492f4c7331965393a46d6249d374a493c6d1980acc4ce3a84a329f91983a8c324a130509538a2c652d4a666424752262a474a94a5094e91b4256303) (br 129 (k 2 3 0x13f46d57) (br 141 (k 2 3 0x6320d63) (br 131 (k 4 9 0x31acf4356d5753d3764cb3) (k 6 15 0x2fe2c5014566e5dd8d6f152a35cc939076724ed19475b06309cbd97613e3d5b9385dc9d7bb3d0c939275d8b353adf3f55d4f)))))
(br 193
(br 163 (k 6 11 0x8ca36cd424d749c2964e464d1669ae4dd2984a34939ae9f11966a526ba123764f4112984ac483a369b89ccde92465513357a334d765a0617694b465b1d) (br 129 (k 0 0 0x0) (br 141 (k 3 5 0x4dd6356d732ce93) (br 161 (k 3 7 0x1875ec6353d3728c4f) (k 6 15 0x5ec9d8b26d666387531947375bc20c5ecdeb393d9c2ce4ec7d6c20c6393d5c2cf1f4f15b53d67419374f56707)))))
(br 199
(br 163 (k 7 13 0x27d01244b14a51526a96a628682ce83334e5318cb34a50738db5c4a6370908b0fa969ccc593293b9a3617a6593e1998cb3b19314554d72db7264254cbc6aae7e89ca6dec8b04e4ca7e8629b154366727) (br 141 (k 4 7 0x24c6320cb368c5da92b7d8d03) (k 6 15 0xd753c31f56cb9764197f71d8b6fe7e1965ea5a8398c4f4fc3189f99436861fc3359843756639674f29d67c9849aed93b9c9d03)))
(br 205
(br 163 (k 7 13 0x4a4488d14d94a66a134309ca86cd8ca524c54f8a94353c59c663b3309acc56d53c2f6070935e2a8692d2f4cb8ecdc8c9ae86a5a5ed672ce3b071354659a4d53f4a61214db18e6a7d0d6d8e9434d5196bc6c8caae6597a10d50dcd2d2f4cb3997b4fd1d4988aa9a98a537b17a65a7e86594a12f4c727e6727) (br 67 (k 4 8 0x13f24e9320da358d0740ca3) (br 211 (k 2 2 0x11b2e727) (k 5 15 0x35926270ed3f18d7ba198eb1c9c59c1d1b40c9a9fa4fd9331e4e8d8b383a0657))))
(br 211 (k 7 13 0x196b3b1c9d6f59c49d66b3d3d57049a5b27c9b46b1cfc29d6759cdca340c207374cd0d4752d4d9334c52d54866c1d1b09cd059b3347632405314b499c666a7e8a15cd2d2f4cb142286e65e91965acc5997345a7e931016393e59cce4f47) (br 163 (br 142 (k 7 13 0x49997394f450da260cb486af64990db994da1c9c5b4fdb18a4c55394b509a1967370b6d24cb2f52d318a61965ed0d6d49ce65984896b435ad271b1672cd264c5196597aaba5b3329e8c8c145453b754da192d5b63703) (k 7 13 0x93c652925309127489274d903848bd6ba7c4a445c6662464d1405314b49bc559a4a46093959a7f1946e4e6b89346d4355d494dd0384d042cc934cd4321e4e20264c550d46d9a46dae2e6b1a872746e1365152beac6a1a52425034fc46a6b332faa1ac280a53278a93928654c24a1c9c2d686d78d93135e0eb1)) (br 67 (k 5 14 0x29e4e8ccfc4f31c938fd1fce61d9761cc9ebda4c24e7e27af663c6da320c63a7f6340ca3) (k 7 15 0x5998e9fa376324ca368cd1d0d0320eb1ab68d97b1659f8c62baf74327f632ce4eab8d710d6328cb315e6fbf17320cc9ae6b32022ed7b1d89e20f6531d0c59d8e4eb7a368180ae93d59772725cc75bcb7c1e7e1cc8ea0c6598d930e611b1657a8c524cb3fadeb39b93740eae6f))))))))))))
(br 107
(br 126
(br 108 (k 6 11 0xaf4fc5061297a7727272a8cb52b27e23cbf27d3fa393fb58bd5065f1b25a9aa7a6e8d1a08a1205419c8d1a8c5ca0ac2a49225e891294955cca42e67e52ad319) (k 7 12 0x236b92d4cb31c5c9a251c44ae444b4484907a39bb6597893cbd171a22857347479471425cb45095f95e45d39097c75a25aa72994644751397a6f09a8aec0815d95e65b7519509224c9194c5a33d121204914c49329cbb5c85aabc4c48344972bd32e1329))
(br 77
(k 5 10 0xa394ec707b6392e339324794f1b18ead1628c93307)
(br 140
(br 131 (k 4 6 0x99224a12e53d139a3a7715) (k 7 15 0x2464e68e203394f4bb8b8bbaba8c319154a572b694ead1160b5364a39fa3abb228992b53a176a323d0e2ecd98485d91f0136642242992428f93cbc0a550d1cbd59576538852856511a2e4814291ebd8094f24ea7c8c4e693478a8bd2b6521cd3f31c5c98e8514a8a99c43692ba906a310e90a3db31b0d929d15ab8ce8b8e655d2f8d88f27e4e27d8e2ee98a2b6f1122a9ad5ecb))
(br 70
(br 131 (k 3 4 0x891e5470bf5d926d1) (br 101 (k 4 8 0x264a119c7331c2ba2aaf4c529) (br 86 (k 3 5 0x2bc24994a4d1) (br 141 (k 5 10 0x295762850d5f96a5eb644894984ac45d97e5a97b014a4265b225d7680a52d1) (br 151 (k 5 15 0x12eabaecaf1135152b45d0d4a67e57adeaba8c519ec51a15270975d99a99) (k 4 5 0x2eccd17e4066a2fcb52de5faee86a3))))))
(br 147
(br 42 (k 5 11 0xd9a68f64288f2171e4a6432f0dd849721765a97ed94267268a531b1b28a92653b2c68a4307) (br 28 (k 5 11 0xbf29e1fa7e9797e8516a668a6ae4bb3349d978a18da6431a9e97a7e1f97ead0b957b2c8aa7b07) (br 21 (k 6 11 0xd929e4f95e9919c5f9ed2f0e6ad32d071475cd63286b1dbc8648ca52b83320f2f2fd7615a65d0c8315a65c4d4e63) (br 14 (k 5 11 0x1424845cd349d97a64426368523ca3aa2449264e94e1b62a16b4346e52ad17231b2c8aa7b07) (br 7 (k 5 10 0xd91269da5e992b50732c126b9a272f4c92f2fc9f5688b478bb8399663) (k 7 13 0x2eccd0d942c6c6713e5f9ec4ccbc2fc86298e619cbb1bcbf49ab44f95ecb2a28aa7b070c72d4cd2ec535765c96a66cbd323647713e8519c7b26e8f8d8b1454930de5faeca7569964f5158398c41c86658660ce6b56d472ee46334bb41cad32d2623697a647b32e264fc9f19c7b2fc45a3c5d91647a372f14e5dab4cb22a9ec1cc601))))))
(br 168 (k 5 9 0x15717a5acfc4fd4637ade4fc85978bf56a0ebb109406724fd57979964860f35) (br 154 (br 35 (k 5 9 0x55c51a0f3f196c725f1b0b15f8be37aec334bb4e54617b3f1bcbf8da5e4853d8399655) (br 28 (k 6 10 0xa72129ca3665c54659424c9a2d92133d4a4a3a7a80aae4bd3917b1b2b5079f8de18e83cfd57a78a32b57e63) (br 21 (k 6 11 0x4f458c55290bf6c8d91d67a94a0212c275889fa8d1b31cae632369f98eabd1caba72839392b5079f8de18d7e5797b55d474065ebb12fa18663992f41a26a7) (br 14 (k 6 11 0x115515414248a9973148529143519165daae6388ba7c94cfe3651c9fb653d4065e28d0131d96455474f60e63) (k 7 11 0x4c4adb64344d929e368bd1c9f9498da9a9c92183997151435352b454cb84a633d4a4a3a2e9baae1625a99aa341e7e32d07638d14849cb644b93e9fc55298d850866668fc4f25e8397c6f20e5895abf5d98c20e4cd6d7641c7b32e2a176ae924999ea522531b0cd2d5464bcfc808ae53b1c9789e2f8de5faecc60f))))) (k 7 13 0x11753c478ce45afe5fa9f5728e55c9727f1e3794e55efe26e22a9a658cb4f8df4741ede197475be9f1b049ae4b533546334754bcfc404b191aa68ba0e48d3f45c68963075f828c5d91a0f3f2f8de20294c855d5152d0992b64291a2e83cfe5ebb))))))))
(br 99
(br 126
(k 7 14 0x324990a13464684a5628f234ae328d941584c12848da12a0b44a397f199385fc4c3fabc4aa962ed904164561525196c95b2924283a12304d989b06418d930566a70fa3254a49e12439134248741d3e242a142446a4e83b44d95faec848a14a55e2bca3265a244c2fcd239c255ab1)
(br 131
(k 6 11 0x1271429892ac92729895ac1192264c99aa4ed10b39dc64142c9a98cd49ee6599315145f92d9fcee66a708e95ea1245158c88318d7348ca329c9dccd929d10d2b59a3449557ac448d176694abb)
(br 101
(k 7 14 0x4399b515ec29531474cd9cafeb0a371909f89a769899b352663190614ad9b196615e4394ad91b230a621fc8d4748350a744fa37019189f48eee19a439fc44cfebbdbc3f226b9a46af2fca7b588ed3d6f0fc6cafc9fa3c9c274a718ea213ed91429d29e4e364d19acdc2bca56c93a8094f17)
(br 141 (br 140 (k 5 11 0x2fc9f51489cfccd28f6755c9faaf771093368f4f0bb8499b232265998927d8f53d3f91aef27) (br 154 (k 4 6 0xa4946a113e5f8f6d124268ab4dd) (br 147 (br 139 (k 1 1 0x123) (br 145 (k 4 7 0x999ea5b0127f294e509) (k 5 15 0x56c0cc635ccb33f973218d6add3cc7a26b1d1c89ad73f28e89afc9f60d77))) (k 5 11 0x454d921289a9e2793e2147b5fa2ecba6c142ad1ee1254e267f22f89)))) (br 96 (k 7 13 0x1134743b97eaf2f66c8bf53853e72b0d46029b09fa669b59d5753ea389089b64a7405376d1325b4bf1955537489b457b6ca5258a3445441967613d94748ca61ba86b653129cb115eb1b062bd634196689d86d60a18094e9b474a516b4cc5350962af9c8c9142529365fb64a72c6af270b34e5b294a0214a7b53852936d913f9990689a9eaf19) (k 7 15 0x89962ac976d1133010ee49c8d26d4309049d371f941c8a852d8089d84884aae3d9fc634d48d5885395a365375117b45d37891b258a428d17f1ecfe24659dac531b27b9f947a793e26d5f271452be02a49014a4c96ecd422ea7405423b95f194cce41bb3514256c6672a3))))))
(br 95
(br 108
(br 139 (k 6 8 0x3d9cc7f11e65a1d8b14649d033985dbf4cb43c4c4554644d6d7e8b14058265abc2c64689a064fd032ecae304cbc58cb3f55eb9) (br 147 (br 141 (k 6 10 0x11324489d1d8348d2f16651491424b997b062e50132e4658d8344e8fa116689a065d8a394e7313c672ecdbb7) (k 6 15 0x2e4af0808e627a0647086552347f4886d1053340c379fd361752d1942e8cb335c8b944d5ec109f5c90e818872e4fe57b2cb58931676b8c93f898c15353fa384fe8b194e5094a646fd)) (k 6 13 0x4bd13109978cbbba768707b32d3b3065ea722684a761129198257c4cb914681c253b97d5c97d9c8d92b97ace659093b90f4f172438518bb43933398875cc4e5ea78519772f849094da7747)))
(br 101 (br 139 (k 4 8 0x13a54a8689c9c8aa02a340caf) (br 131 (k 4 7 0x9995357a3693c546495290a74a7) (k 6 15 0xee81af68769c80a477727cbb93f3b0773993e113db9cd7b18c9f9392721aae8da064055e55d472f157518998ff7b18c4327cbeaa2bd9ce4f47))) (br 104 (k 7 12 0x524b925457c065ea1a3c4ee4e45493aeeae5851b2f2b1966a6c9e8e15f012ee5e40454c562ec112fa38bb456ae172bb4062ea312d24c6692aa12bd762371d266abced278a9630712a6091e51933504449832f10e2864f471825cc5c5c95f075d962fd) (br 100 (br 131 (k 6 9 0x29d152422ee2a51e67311764e94ecd0bb90f575d95e486371d1664f93f2ce5e4f6d7271314352399a4f3b) (k 7 14 0x8cbf43f6ee87183671191fc9b6083d9832f7ea9c46ea6b5a760cda8aec2a62651cf48495140ca989a773397d5c27515ab8ceb390f4f119609358d9fa23699c644e6265c93d84a8afd267432a47f53e5f47044cc45da528a913192530d6088ea147b3063651cb1232aaccd292321961294cf5fb2718d5e53d5458f40caf5d8c15884997681b051b53a2b17)) (k 7 15 0x4e48aaa3490ad60a046918291176528ea8a91a11abb274a711b151768aa94bd508d229d151d49d48c6408b4292681942c12b54e18283946631546086a2f9fd350852bd033a8d3195d87d2b483a629ca04bd8aae40f71b28cad508d240c244eaa4524a99782964e8c93646952c19c89ba689b183192a5278d88d2a546273274655b01)))))
(br 89 (k 4 6 0x13c9723c609927f27c4ba4f07) (br 87 (br 101 (br 131 (k 4 8 0x50ccd210a98ef195b53599a4f15) (k 7 15 0x286899fc4f0ec3f9dd7b5bd030772c6a7a869fb78159069f1dcfe15c7b2351d0f6b6a2a9f9996721a072332e99ddc99b2e63c6b15c9e1d880ccc7f3bb6e1faa6ccc571fc334fcec50a8298933286329091949c7f9489695357286b9a2691c9c21a5c876c87f46491c9c9721e032f2c62669f59c999dd0391a764a65f3726217bd59ac91a4e8c9524683648c5f6f6c8a98a8939536f1ae0317)) (br 131 (k 6 14 0x505174be86c1ae63f5192a52791b444dd6168b044191ecd09f91a5edd15193a8a1dc9f24e47331435ce7e99c553d) (br 126 (k 6 15 0x6ca7a94c8c4ad555251922487649724a97a4649090f512333d68923465b32f13d918c94e4b9525414c4aead6a9a7b094ad214a51d97cdc345414e4a1464b2ae5b2284c1474d9256a317) (k 7 12 0x3345c9122a5a26c99a0da919ba449fd1910e374bd285926caa48d47cbc265926ea143b90659e860ee83c1ae649a064f5192e48e93ed19189eaaf23bb9372475729a0ca4264c9ca9226809b25c9a3192365e44c89a02d1324cd1433f9434551a45552dd2e62ec1)))) (br 131 (k 6 13 0x4551913f594c5724bc47dbe3a52b2464b0424f2f5be3a2c43fa4f2d55c9791e4ba4d72d11724bc439fc5f539234b9192ee8ca4e43a347f47b341fe2a49d334f89f53b2c9b) (k 7 15 0x931f52d1dc3ba3c6697228d0ed12f45eb745c94ad91ba1dca1688b96ca7c54c8744d2740c9f6c8d94993a0a94bc9f23e4e9728e02cb26c3f48f265b229582142a8a426ca648f3059227e4665ec146c99132ad6694340c218c6b98e681cbc7f2873f23ed6206cd11ec91725290ed98b90346cc7a8e438cda8e7321ccd2126693c3f26689a067f22627a0697978a533487478874fc9d96a7))))))))
  · exact (br 148
(br 111
(br 132 (br 110 (br 137 (k 2 2 0x49cc5) (br 161 (k 3 6 0x15e9dadd274dd47) (br 169 (k 4 8 0x2bd1f4ec57a778759ca74dd47) (k 6 15 0x344538e2579a2658aa2f8515c94aa30a55190c530c529ccb519cc2f4af518c2952a38f9968319614a5166ca95183ba1ca52bd2783)))) (k 7 12 0xa9539073d04e97aa7989f49fa9a29a5e9966213b313e907250af538af4185b9a6a781c348687198a4acb0b2d369e5fa562f4bb275750f69f94b5db09614fd2b92a1ab90b7498559fcaf2a48d4e94d64438cf48d58976d120640d5314ebb8d19ba4e8da8f5b3da864353f36a9ec5)) (k 7 15 0xcb46452d3f5355d81a930d048a253f4c4c18ca4217e629bb4932e1a32e372724a594cb4ed4f4c63290a3e466364951b4fe0686ae417e689bb2760434e4ecb2e5038690d90a3e8da9469a66575334ee7e18d408d3aec9c93cc61a4ed2753d0d7ea4a1bb4f13f305032790a3ea29252942de6299c353b81abc60b0ebb8a71dd61b3852662cf903275a50333e40ccd398693114e5fb063313))
(br 95
(br 91 (k 6 13 0x61a9ea2a125c9032fd34214a9878c354e365355d2c2a6b4aa1c344ea9b2510d4390c498fe8d97e0640d434664f311311064e4c49640cbe3e9462557f4961216c48a1a479fc58aa46761accc1) (br 147 (k 7 15 0x13f1246c8d42361a3fd353914d9893952912cb14a56c656594c21d312949f2259637974579b25e99c32e327113f579523f91606c354e5967b1b265a668c9315354959e1e89a0690a1422e6229ba922d674a972629a21b33f8ca8b1b0899f4238fe469269106b312961aa284894b0d90b0443e7a43cb1629723063284a421834912290982a72e61a534b13054350606fd) (br 163 (k 5 10 0x8cb0c7e9b22e57a8fc254523e86a33312674f233131099998743) (br 83 (k 6 14 0x1124688d315262e4ae0361aa733f232cbcc4de1262da3e3bb0d1303d46a7239912af2e4f6a3294a8a861092461a9292b3f4c5523893144d778cb2c54b0451a8a56586434b949612fd) (br 179 (k 7 15 0xa29453baeec32e42a47f519fa658c31ecce18649abc0f09206a1a333b2328dd3c57881a36676197227109465468d86d294897e996608dc6197232c7b27c938490350d1932e76a791c24e125c95c8d9454254f7e99687) (br 187 (br 51 (k 4 5 0x2ecab1ecc323240dfa30d1e87) (k 7 15 0xbf0906d2ce12559cc87976a51963d8964cd56af2b649a3ec344c62a322ed1e30d037e99687176818a544ede2ee7e21e1e1711f2ec4b5798623ccb4389c848fd52a2628c4b5791f61861bf4cb438dc898e65295e6188f32d5b439038f91c52a3298a9e898fd32d0e57)) (k 4 6 0x13b4651323290c6c8c9528f29efd)))))))
(br 91
(br 93 (br 96 (k 0 0 0x0) (br 110 (k 5 15 0x5ed4ca64187d49a66518a349d0e2bd870915e58a92fd0cb84c94a2c84519871f24f1b) (k 4 7 0xaf5143461221986578db31))) (br 105 (k 5 8 0x1734d32ca72d2a58a7938932c4a7849278ca4b310cb538b153cfe8f97ab3) (br 97 (br 129 (k 6 14 0x1275140ee93a930d4954e659a331027a1c771ec2b27d2229cb60eea733849e1a7ea44fe3c8fd54acc3e92ac1) (br 141 (k 5 10 0x28e568ca4c8c94e5b2422cd4d306b293a8a98d242d9454c4fecfadf1f1bacb) (k 6 15 0x53449aca2da765a9970d0b186bf486c84849fa92a42af13a5392157d2c24d3b2bd4918321a5a8d1f0b33064f190219462d93c8ca574b184245664fc9c6092aa94982ddec9f428b31ed9632d5f0f))) (k 6 13 0x24f4d0a7346064190f46c7f49cc498a124313181a365f2121223da9c8b0aa9092a939389649c7f4c6762f88b2367f4388b16d72b310e2751f43d5edd))))
(br 135
(br 101 (k 7 12 0x9d3153715c4e966d1af6619563149315d3f270e64893e7709f938ae3bace9b9fc8c93798a76a28ab30e4e4351989886a4ab31eca8a42dd24e9bcc6122743552a9c3166ebb92144e4e06ca330d4e4dd270f6258aea74e9a2af) (br 89 (k 6 11 0x57b5e2fa1d3751d270871ec9f6c95e3fa3c578994ecfd6ca062593ea70fe449263044adb2990c127a4d0353849cfd466e6d90fc3fa4d1e14e3fa1d1357b0c77) (br 87 (k 6 13 0x4dd2713251952a714ecbaee9b8f693a3cd131423293a2690a6458bf4a5a06a35389faa695a96a74dd7749d1e3f48914ea36286b68b0c8b) (br 85 (k 3 5 0x5392ad92148f) (br 83 (br 94 (k 0 0 0x0) (br 59 (k 0 0 0x0) (k 7 15 0x2329db0c49dfa469ba256c39d8c43158630677b9212a2a6289a4e27e45a8cfd9de747e98a306778163c18251952c349d9454d869385198254a4ec349d245195249cfd6984fd86c7a8c7b306764d07e9a69398a54cf4469949dcad1961b64619fb03))) (k 4 8 0x1726ca3c6e972689274dcdd594d13651ec3))))))
(br 87 (br 101 (k 7 15 0x2458a3f8c534d0e3146998b254f66e274bb3164e314dd4c54f090d95491a3f9766290e1b2bdd6c571b3331fcc52ee4e4e4d14f66e44d31146c315c7b21c61961aca26c88b298e149ca4f3d53c348490951606a590f1f04e98a5d9a3274dc69a4ea786a3f21053cee7e29c2ea7c572acc3133acb368744e4f19) (br 105 (k 7 14 0x5991c89a3d4f29a9f95b4fd724252140d135989968d9c849fa90a3e81a1b770d1316129ca428fa0689cdc515092e9094c90947d1944c5724d1e46531545335152147d134254b4e546a703dacc90cfd1f27) (br 97 (k 7 15 0x11e98a773f14e449ba688875551e24cb160c9c4fd8a6e9a24f4dd3451e374b34cc246e86eb147d23c9e8cac2a56a710eb386bf44fc8f53531374b384c9450c60c9c9cb161a21aa7375497ec84a5c7c629257ea1243509599a303053a3e4eb48dd28cd13161292c4caca4a436763164e49dfb19) (k 6 13 0x14a2c54186a4a90a3e81a32fd0d9599a29910e93a428fa268c8a949d268f226499bac12268c8a9479217e982a7)))) (br 143 (k 6 10 0x5bc7f0a330c59a7e1227d3946e268caec5454e629fb030a784a428cb2c44e6ea398630d4e226a74dd1ed3) (br 105 (k 4 6 0x44d0946d3b40c4390929526cb) (k 7 15 0x98a677350d031831346c892868994b194843f87f3b91213e322d9191e4ce18252c65fa908991ec9323ccb84a268d90d3f606c31197e846db249a06912a532465216091e11698a7b0d40d1346c890bd278371948596b32423f52143513465b22d8ee3f606336b5a1d96bb))))))))
(br 111
(br 143 (k 5 11 0xa4c0c55d471a2b7a2aa624ac55ca6f094cc2e268d14a2ae5375352584bf499adf19) (br 88 (k 5 11 0x53c7725443b44bfa8925a398b092729ea1292c4d1b) (br 98 (k 6 15 0x1415cc351b1774d573192869bb16a98aca830d1cca2ae58b54d1bb297755d37b7937ad88724c9f2ecbfa3c244f54d345214261aa2a37272ae4faee93a6f13) (k 6 12 0x3f5092134746c5797319212424fd4e68e8d91b8cd942fe8f6f44c147b2997454dd5384a33511394e89153d59336365153f869fa92cf4334b9c5ade55466d24d15a466c85418692581a3733))))
(br 95 (br 134 (k 6 10 0xc32bd4944ca6895186cb52513b2b64a524e60a625dd095d909629315244d615634724e66a8a8c8b4d352159d2546612a0ccca094da48a32ed96524d14c6273d) (k 7 15 0xb14d6268fa0f39504336661225299b2718b592af13b78892ed3547d7229f334fd39a986c98a5dc9cb93342f541428b34f8dc642e64e8dcc4a08bba2a6a1766cdbca39b34598a3628abb47c8dac5a25053528e5bd151b628b2adac1abe5edbd8b46d358cc2429b0930d3144ede4c513a98a32dcb896eaea8eaba9aacc24c12af13a2c94628cd426de7e8bb2c5722dea6a28bb314d954e0e4c5452de3721)) (br 97 (k 6 13 0x40d1927a92a629b8a0cf45cd4f3364f5b8689ba4ec52c4d98498b8ca0626f093f5198fabd1b12746d032076f62aa2206a6b168e425214351b588a0c35194967a424fd4663eb7) (br 91 (k 7 14 0x464bd4944ce4e219168da06c551c8ca6657a4b3d21a516428491b5ca629320e81c7c32d0386a364aca3a3e3452bbda365f6cc435073751f99d3c8da1b2723e81a6693a368784890aba93d6d3d4cc53ea299c251f21a479569bc1c62c0c86c655e4359abb) (br 131 (k 6 11 0x99c254f4c498dbc4f89e218b681c9c49e72a0a928ca4292921232535258499b3317bad9b22e3495554d99a7b2786951594af147536137b9b855abccd15edebb) (k 7 14 0x3ba9e659a2b7c2513212a7bf51928ac5ccc84a8a9394f21b19629124650d9e899c348953d0924e43c65b2425198f953434bd8a28197b370dccb19658c9c2897a7724a988994cd3f49e1281a3223d25264cb86a1c7e8ba448a1225824c91e17433a648f5c88f265a23f58aab2f66689e588b19388f43a4d76af)))))))
  · exact (br 154
(br 148
(br 126 (k 7 14 0xa4a7a6ec9d3f1715869e958b3225510cb4da494b564b16e93f276893767b0f1869dc945172228b1b546923e9ba1669fad27d3767a92c7c9ea4b23112a88b92b3712c6f2b093b92c0d210af58838d4487a8f716464a3ea42242489f67b09) (br 140 (k 6 11 0x87a7b4747c9f93f4c61e27b3117f458fc6c47d478dadc9e93148d15ce93146f6248d1546d324f55d59d0fba931b0b7c98a469e8df9fa8f4328e87a7f25) (br 138 (k 7 14 0x2eac0a4432cbd5f55d1329d48ae571302d893a4697ac691b4489d58ae2a8d2450d1b09a44dd41a8b244a157a2241d194494e91b31063b7d271bf0fce98a322cb5cc62b6349a694daeb44a1a362e5594ca72dd) (br 132 (br 146 (k 5 9 0x4dd0f51d3f09d2352238e44be986b489d28dc487a7e9bcc42e53a1c51a62ac53d) (k 7 15 0x10f0d14f491b1438962351a25398a49ceb7c4c5696fadc4c73a1c5814858a5c9a31b1474dd0b431be9897aa18e3b128e68856e7a46b4451e7ac697b3148dbe2f59637d37a1dd45ca640cb38e745919662aaa7a13acb5cda34d0cea74715754dbc98a5f54d53eab39)) (k 7 13 0x3e9530f30628f7560cbf0a681d2e1f310df98c8cb8a0637d0f33f1f98c6c30d3187a46266a9c3e061870f9bd64262a69bb470a681d2d5387a4658d51187034e63e57d1f48dbf134ecbe9ba65a6ea18dd48c551ac6ea05be27a6eb2cdf878a996f1f37d3f5646ed163721)))))
(br 143 (k 6 13 0x157292a0a32df53466a773917e66d1466a8a9bc0d1341d31067e62b1d4d8b4de0689c942ec4fd8eb3ce4d989a0efd) (br 131 (k 7 13 0x23721465250465738b5f9be426a68d9094958f3313b334bf49d314ea242b254cdd53a88fd4955346d7e5996e564bf24a90ccd8e9eac45eb02a49092e57923365ccaa29ea6212b506a30921293bf5215953d9b977335814f5274c636bb09baa2df2fe12929532e6329e8a9c2519a79379d858ae53746e4ec5) (br 111 (br 138 (k 6 10 0x29eb75dd272928ca7a6ea4e2825eae4d1226ddd3b1cbb8aed3d8e4f67eabd4c5253f4264f1b089d2521424a29e93d33a8737) (k 6 15 0x2cb272e57754d3d4dd8a8dc853340c2bd135d98a9ec644e626fd18e93a6e2e4732752754d1b4dd8a4dcc5516a309)) (k 6 11 0x1571dc334c38dd9c6c91b8a92546d455da66c718eaf27262cc746e1232cc73f4b7908c72b35718f5fc58ae268afe92a0a131b8ac9c899fa618a6a8715494fd46d095b9092aea1a371544d8f37)))))
(br 157
(br 148
(br 111
(br 140 (k 6 11 0xc128e44d4b98a747d36260860d973a52d13c9a86b0a4abd24a9f9825d513bb8acc553f3053eb2892c55754fcc1a0df4594f646a8252d419fa46fd282a3a633d) (br 126 (k 5 8 0x15b1125ca9458ab29eb744fd236294b565216e8b1928dd2c4a59ec242964703) (br 144 (k 4 7 0x17d454bd0858a9829cac2dd0d61ae1f3d) (br 146 (k 6 12 0x585412629f9316e846afd6717abed662a91d7c5062ad32d2b1a72a2a7b43115afa7e91c0d1f0a7af9a6a195fbb95fb398f13) (k 7 12 0x14b9898a9d28e52d4e4998add18abd1136ead252a7f7d5d4ce94b59ec217b3148cada1ec5ba99f374c79cd74a8a874514a5acb750e626ecf4a18b1a390244e622ea42932b92a2a9902a0b157a3151a564acac493d9d136e8556a218f37af8b934579939837515157eeaace4ebb15)))))
(br 135 (br 126 (k 7 13 0x14749c58a7abf8dd305463393d21d3ea713d53a4eaf0b329cb9a590d2e6ea304a7366b256cb33767a4f562c70a8962dd5a4c161adc2e6b2224c5588b79eb4c1ad4a6194630cb9a3aee9b8c30f29f9384fa95273b8fe1ccc328d595796ecb) (k 7 15 0x112485368992744d7f0d21add17e6ecf45dc372bd6334ca34f9275dcbf2df46c7a7e464dd18a5fa325ba8ebba4f0d14b86a433d27aa5d76c232e8cd84b095f274dd77121b0adf2651d272dd3724249cc18690d8cd86ea4fc2de1a6ed86fecb)) (br 143 (k 6 10 0x4e5250fe519315553db0afe5f4dd51465d767252cc74fcc534e4a242a5d84dd297251bb3d7ec24305517eac319) (br 95 (k 6 14 0x232c12be162a5b2f0940d0d929458caa249539545824cc8697a92c652142515545973f2dc4fd234849194b0d455969c832ec2a1a730d484aea47034558327) (br 99 (br 137 (k 2 3 0x27e8747) (br 140 (k 4 6 0x2167e93bf54314b9fa7b25) (k 7 15 0x27ea7aa2a1a4e91ce4852dc9396ea1b049e9725884f4a3538a361305412c4b9868a0c353d91bf48490952cd39f9092154b9bc947e8fd34c1ec997e9b26096f2753c7ead66ccde1b212dea58b152e7e52e6e5b9592dea34854f49e863750d1a6a8cfe7315))) (k 7 13 0x6e9195393efd50c2c61a8aa32c127e424fe2828ac84c326686a328aa1d5e4cc8b2127f2429ea96af4fb2c2bd96d31194564e52c92c0c305093fa328aa0627d0357c9d864552769893b0ccb1a777a3a9eb7))))))
(br 111 (br 73 (k 5 8 0x5dd872dd4719c83a128aacaa0962ab23e81a2745) (br 85 (k 5 8 0x66c65033f5091724deca49d373d86b226ee49c7fa093f1524e549fa83a06b1) (br 101 (k 4 6 0x4fc9f1773ba8f6f2268fd14628af8aa3f37) (br 81 (k 7 13 0x2e5454dc9b9dc9bc1c44962c70fc0d6471fe6ec3aee3ba0e63a7c4553322b213f50918a58b170347d721724899b153f50947e6ea28b163adc4851347c7634f8344ca247e8a266a2ae6b20865f4cc28c7c776395287) (k 7 13 0x50ae452972a2a7c938ce2e4cd5ba2ca29454f89fc5a1c23f37205453d9724f4b1275334f88b43abc1ecb718c6b5c9034868abf09d2c4a14593347cfd465130be4316c5f98d0e18d6e4fb1c1ed3e5f98e73))))) (br 99 (k 7 14 0x1070fd8ca62928c190a722b2fd496124fe2683b6453e0f3324e849fa4ce0e89ac45b93eafa4a2ae99d7c99a7c60a66bfa394d51e9e119b78fe60ce4a8d34b6c967e5acb750e4f1515157cb74962a988b3add2557e124255183889ce5514953d7e9392ce9ebf6331f) (k 7 15 0x18a9ec9c26e7f93b0c2dcc12cedd8663649e43b2e4eaf53d3f2de9fa665bc7c4ccaf5ca1a9baae57caf93c1caba4a4ccaf659824354d40c675ac315174321abba12cb316854e429b494661aa2b064e49c2ae931fc89366665898a9ea8f0d0b199933a3ae60e4fd6f5163ebf))))
(br 160
(br 145
(br 111
(br 102 (k 5 10 0x142938cccd21495091728498e508ab2bd272dd3d6ec545ca3298a4a8ac7c53d2b5c942b1) (br 132 (k 6 14 0x11531424e2a948c546457d0c94a4c62aa706a309d534b92f50d2862a5363e4365246d0d4a58abf1558aaa255d8b59165628bd24d4da8a532114d5c94262a62b1) (k 7 15 0xfd5baae9ba0e8193740d1fa2abc3762aa6a528ca1a3750d2f6b2496da21b59b18c547e8ab914950d8e53f169b88d5b4bd5663231d379e93d94a721baa6a7b15908c77e9373f60e162acc5424cb148ab252cf5394a6372721a9e929baab258a4b31)))
(br 99
(k 7 15 0x8da431941d31434fd4949fa9e53e6e3054d17e5ec6e4e28f4f4fc5fc9d254ec544e50746d3f4eccc4293f5797b290fd4550742883a145b1a69228d3f2fc8f1565fa7cb75085f27d3f23cdd5eaec28c43adcab5085cc5531494fd41d0a1570757ac450d393f5258ca4229a4cc9d258aa120dd90a728cc9d094c52583b6498976b39621ba2c6aa4cc25459ca522de9a609094c60e9282deaf4f4962b1f)
(br 131 (k 7 15 0x1727f24e5ca7cac9469e9b2af47cb3a564369ec78a7c249e16f46d270949cb94acab47a3e14309494b94c498a4e92c6c40e1298c353e27b0d12543a429e92b55cdc95a0649dbd5ebb07f998c557a068f8b795e81a66a8a3f094c48dc9d76b70c546ca12e4a6c3612172a9ccd5746ca3a366cc24536669ec352598847dbc90962b946e4ebf) (br 95 (br 143 (k 5 10 0x262a9a8b57304aba1266ce54d4a51516660a2b25) (br 147 (br 126 (k 4 10 0x176948e3194f4cb5b52142503) (br 132 (k 4 8 0x206b732d19284c54c465b4f6d) (br 144 (k 2 3 0x11930539) (k 6 15 0x14305898ab7b7d5d4d2338b3054519660a33294e5310a6a14cb284bd8a9625358a6c97b3667a9c8bd3645ec665298c6c6ca5303)))) (k 4 6 0x12524a6590f6722ab2a66a8d5c7ea2a8da1347))) (k 6 12 0x4ad876f2368ca7b2717661a3c9386ec9d095d92751d869f2ae454fd1770946e4f4f26684a068a85dc651540c5b5493451990ab29eb2e4eaf08765cfcaba9a424cd9c9099494f8a94527ccb4564b1f)))))
(br 97
(k 7 13 0x21281a373f53cb70b9314dd84a0616698a1e322926cc6d4332cc18a8cb305393f643272ca53692594cb8692781cdc86949515032bca7b2e9a212cbb0961608a732cd9526365a49f96660c6432caf5396249a9f0d0bf2c566c57e8af32c5fc0c8199657ea47d2e4819b2a4abea6cc54592c3ca28afa8ab734cc729e366c49e9ba5cd35611bacb30ab0ce612305618c8a2a347d2629d5f4dd4f64b1f)
(br 91
(br 147 (k 7 15 0x4c54d45498a2aa6f14579153750e4c7a36522b71182989ba5962b6b121b1b2669a6681903558b334d4347d03b5efc989826e94d42491524af8a915304dd18e5faced7b322a7ea32b8a9290a07a72be454b330526245523ea878f15da6a32989826ea2b8314d376128c9192fe2a2057390ddc2874932e2b47) (k 6 15 0x11f43c87a3286ae499881a92579974b4ac86a2b3387a9e2c30f4ad03a39254366e63569297198fcc487a8e5d6324857257d14242cb2c3039ba8e5f98e29b314f4c529690a7add8f931314a3ace1f09))
(br 85
(br 147 (br 163 (k 3 4 0x1fabf2c53d) (k 7 15 0x9ea43632cd7350d0313d486c649915b991599a075f2e6819734cd03aff2c48567b196799a06a1efc3f4c1485155fa1e6393350dbfb321e305155f9764cd43639bf9b21e639bf8f18e5997e465bf83196375fa60a3777)) (k 5 8 0x13151d6753cb3a9eaf14eb395e598a751d970f2625997737212c7))
(br 163 (br 73 (k 4 7 0xa721d2729e3f64ebf34c1fabf93aec93a12df) (br 61 (k 4 5 0xa1cc48ca067ec9c6ca3eb9a0709) (br 55 (k 5 8 0x24b3149c81c24b90fd84972a7939939259899687) (k 7 13 0x127305311be8797e614bf58927425314fdaca291f8492598d4c3f61293a62207094c459c9d3e1b262425314681e58881c24b924e40e125c9321b4f8a1cc509a989c183159397550d2598903848cc37d393f6123764e988c12cc40e1298a4e1b2625ca1233167528da609ba59dad3e3f12550e623651f40e122c54b9395c3052550e62454fd938d947d7340e1263)))) (br 79 (br 181 (k 4 7 0x10f46d4324b1f40d371038493798a8b53) (br 187 (k 5 8 0x14d5d5612431b212a2bf543494a2ac64f66240e1353) (k 7 15 0x8da07272bcb9207095154f23e47d8e9b93946cdf9398c4de62c5ac6a28df34d03939ec206bf34d0f2bcdf93b2e37d4e9318eb194e9b9038494f37d3798d4c47d0384967a2a623f4df4e51b93e6c6397e8f91f4de62b1a9e4551b40e4f8f0c78face6fa9e23f092e5319b8d337e4f83))) (k 3 4 0xb3b7d0f1098fa1ea7)))))))
(br 163
(br 148
(br 97
(br 99 (k 6 9 0x4c5130da6e91b15464fd1fa770e23e9431371b4e52a4250d43d1544dba49d5146566d913192a268ca131f) (br 95 (k 6 11 0xa4c8d3932cc0a4a84c6c26325a49fa8d8fdc088f46cfd6c9193f4b765c3ca1a728d90f545b21dc8adec8aaa33f21e9f65c9c46c9ec3a7e1671b212a2a633f3f8fd87a4f1f) (br 91 (k 6 12 0xbdc3d4348d2b0bda36b5aa69387d24a49dc3f61f0314b4f46b87b2c819973711b34c7ec0c6e2131b2ecd340cfe27aa5a7c6e9a75340cb387a4f1f) (br 135 (br 71 (k 5 8 0xa4c9449bf51b60434d1992a367eb64a5a4f1f0f24aa264fd46cb) (k 7 15 0xf6358cb399a651a9c6084f2719651a361fb0354cf659851a377734cb34f91c29d4629a36938f64f15d49e3e14c9b429b281851a7d965708aa8cae9b8a323e6cc6c22546cb5397c2a4c128c790f235946a7658cbc091328e92428fd8188dc4db26719619d4619ca340c8f86acb539bc1973d3c91b4a8a7519627f08fa06a35386ca9e3687)) (k 6 14 0x2133d0df132c4659d43f606658fdb9925511a681951c3a7e27c4f40cbb34d4e4fc5d9a627a9cde938ee59c8ccf4b13f881bf519236899772543951495092c51347c7d37)))))
(br 88
(k 6 13 0x2dcd30bf5b9670f14d304dd93a62928689372749636496262dc60c9e1b4910f9899d4e49ec954d849fb1f1094c57e31d76699bad922a7ea1b03)
(br 169
(k 6 13 0xfd1fa92886b7d370fd5e9be81c3cc7ac91543545b19154369eb90d33f63e87891c7d036f87eb651f63c2492ad6b0a869ecc4545432a34963a3e31d1b3161f13)
(br 79
(br 214
(br 137 (k 5 11 0x24a8da447d87b2cbb24ebf4dc34e4b1f23e42a1ac7) (br 132 (k 4 6 0x24461246639a71f0c734e4a7eb6503) (k 6 15 0xbd455234351940c988a590acb364bd40d2223e81a2c6fc3cb7208fd1168198e912f837d1bacb0687254aa40ce63f4fb2721a7e9ba496626fa6c939fa87a36246df2dd0f659268f90f47d272ee06b9)))
(br 205 (k 6 15 0x1729385ca8c3789c3c8d853a4c77236bd364cb878c13f4cb93afd1f09347d7eb30cb18265afcfd93a6e59d0344e3ebb0cb3f61e8fb4c69a263057a2a30949db244d0ac7206498d62950951acedf) (br 232 (k 7 14 0x1b30d182dd574fd08547d034891f89a8a1f49b9886896ecb47d7284887aa327425b25d0b94257e3c9468988fc4d3142481ae4ba451223762621e6284a345f97546c48bf4c187931244c1458df306cea5) (br 187 (br 99 (k 4 7 0x899a6539764eaf4a2a12d9) (k 7 15 0x24e8993a275723ec3d3734428cc132e1ea190f304cb93afc49d1365c7c8f9465facc499468f8bf2e45f1f596b711b93a6e8f96ebb11921d96a1a6e7ea3e5bb4c31499a9d7a49851ae5276594542606df)) (br 85 (k 4 5 0x24e65afc81b7c5e9b2c7) (br 145 (k 4 7 0x2fd3f0892757a6cb1c81c7cdf) (br 181 (k 5 9 0x84973635154f0cb59a8669a072744c9eace8997e59a1c5fa3e6f8d337e1e44ecea5) (k 7 15 0x92a866fcc44392aa58df50cd39e97f2723686a068fae434e3e81c24698bd47d8f1310d14cb34cd4334d039388ad2cbf4f6625cc7736503a291f40e1232cd3899ec34cbb2fd6649e7e17ebb1ccc72f8b912a9e97f312070910e34e964a97f27197133d86c53d7344d966c8d344e3e818c747cb32dcd340cdf103938be89b2cf633))))))))
(br 70 (k 6 10 0x14652afc599a6a737c4247ec9ec2a88c5489a234ccb98a1c1466eaf58e65a3e6fc8c2fc5fa1e4e244fa23e81c9d454d9032f612b7) (br 34 (k 6 13 0xcb5fa36379a70f24e5cb7c14eb94c50944d2747d7e2f4cb40c936f9a67b1ba6cb1c84a4e2fc15eeea34f5be8f8d947d8f23) (br 187 (br 25 (k 6 10 0x8fb2e4ebf2ecd307b5f8de599a643c3c989968f8b92950981b7c48a9e4d91f454c529d7284adc98a2650d1b1bc7b48db2c7) (br 16 (k 6 11 0x11f31d0f2fc5fa1f8317e87996819036faac659bc5f9766fa4c9397240e12b717e63c8cc0ac26896130551938fd4968a585434954d988c7848bf34e267b) (br 7 (k 6 11 0x126cdad637b7cbf43cc70a35fa6e87931425276f9a63658e7b1be59a3e2f58f2313649e4617e2ac9c7d14eb92070926cf6b7) (k 7 15 0x51a06df4dd1f31d0f166bf21e8f97e65e0c6391e5fa1e2fd96818bd32d036faac7e88e629366f0a33f4cb50d7e5d9276fa4c40dbe8f98f2306e8fa8aa78aa126b92f8fa4d8799391f40e12b70316b2df29d1f22a86a3ebf17ac75c8488e2a8a1d4b18e9521a919438aa1e8f966bf9397558481d0d4d496621b2a1afcb334cc784893a3ebf34e267b)))) (k 6 13 0x32d729890f84a268f90d2373f93afc10e51c0ccb47d235c91f8491998a4edf10e47a2693a3ed310d47e4ea2a12c7))))))))
(br 131
(br 101 (k 1 1 0x14f) (k 7 15 0xb919ccd2dea355d1b2324951b435375be1252919545494f69e2070d11f6f9890d23d9abb04f9ce668d85890ebf1dc439fd4f23c9f5daac4350e4f8bb28d1b5facc0952c6df0933576b714d4351984a9e52a7a4250d4653d98892ac4bf47d9adf))
(br 111 (k 7 14 0x465514e4d12c48ca7aa8a727ea1b2722a9e8b98caa34f0b93063292aa34529293a7a7ea4a27b2747e32a2a44284932f62a8fa062e49d47e322761acd0a122e4e66a7a9ca8a7ea9419b0d99aa29ca065da3e92963311725f892a62a158a065e8bf374d12c5262fcaaa4ab14e9032f49310a5eafc9f6282c5564fa845fa4cbd5d89be0ccd31cbb2fe3f09) (br 99 (br 134 (k 5 9 0x29a92a85195a4b2d65312365b982929433bd248da4a7e96260a62d9) (k 7 14 0x139364a4a86ac95760a4a6c8b2ae54d4f4265425bb34a891aa1c4e731529e546271f05fa7a68c9d4fa49495de4aa2a731b15d9ca9aaaa8a55e4a17f258f8bb5e9256cc242dd534ae13312868da4a4cc60c7cd94697a2249d364bd47f5a494c146c92af7422dcc150d1bca8c1236a1cf56744eca1765ec6cc149543acc6447d85364dd9c9715664a9ea36176a155cbd27b1f13692b6632fd)) (br 95 (br 143 (k 5 8 0x14757051c2519a2d8d3f29a278ce45af78b17753) (br 147 (br 126 (k 4 7 0x5967aacc654d4248ca2739) (k 6 15 0x4e9629155c509967f366365cd24624858d9715b982a1c655128b394c432c5296e66b0692688c1364cb988c18cc3498a1aa18ce5363646e7309)) (k 5 8 0x305255149cc64fd4344364a9cc248499ac0a8b1b))) (k 5 8 0x30c3f8ce4fa0653c8f12a9e9629f5dc9c464869768acf64ecb0cbb196661a7e8190355d6f1f))))))
(br 145
(br 111
(br 148
(k 7 14 0x4c47ed3d1f4fc2c60668868a8cb1486129e8fd5469e28c83149b88a660a7c7b89a6337226988fd5469e4cd494f48dd3eee4663e2950965d1b9fa1c425311629eb755e2bc57a925ed3d72425319b8bf4653d8fadc4653144d0a2fd7a3f5198fb1c989a25350d52626ba889d3cf25751b3f67a3f44253ebb8b52951a3de7c8190863a7e7b14a8d5f91b262936048aa2698d256327)
(br 178
(br 132 (k 6 9 0x55dbcc76d55324ebba9e838bd27f4554ea2bb23686a7e50d2b4fe8a90b14a68cd44e7218ebbd14cd9fc7c5dcc72a757a1a4e4e65649e7f15) (k 7 14 0x3345da7a2e58b1346c5b48db169bc9d13a4ab22e4d1909732fc8944d599cc548996e8dcc4aba0e456ee44f1a28698ae489dbd1b428bb4f51544d8e4c53d8fc6418f1313789c7d039c9594f52744e322e49ec4d1990bf418b21346ee45549ac9778c9332ee6244d332748cc54c5c68bb638accc5bb0d))
(br 172
(k 7 13 0xfd485092729b93144c9eb69315e92528aa9c2519a8aec46d0993a72839073466ea7909466a24e53fb7b148c98a58cf4a4a36909fa49d5731cbb8cccc5b913639434f6eeb7899d4d6f121606870dab88712186d5cc79f85358186a374332f3f4ce4f15)
(br 166
(k 6 12 0x4550708190c9d6326e9ea8693c4c999535262a8f88dc867b4f5149ba4ea7a8a81a42fd09e93f2751746639bb0d49444e42243334f61b31286a9a6e2a3815cccb2f5764dd394fe2a26f8344e3f09)
(br 202
(k 7 12 0x4dd3923266919baa42ae93b5117598aa29c9fa8c99a90ccca4a4a8ca1290aba9cc54525394c62644d471f2724e5314866624b31345393f5094e8bba89092e513629278a8a54254f212cd293134c63f89)
(br 208
(br 184 (k 6 11 0x4555b4ccc747c634c7939398499a8d4f4989132dd076e9458498e9f21298a42a4ac4516429291f4ce3284945a4a637713940aba8da6353) (k 7 14 0x66cf533454495453f521a8af244d8a4e551486662933f4cd398a8cb5267b5f242a8a2a9295f41d1f53e7a959279ca13830cd2debe348ae1f8b528ca9439155593227319485313a8629a49ca42989d433263531313aac45a22aab0fc992ba752289cc7d154cd1ba7))
(br 214 (k 7 12 0x263195a5214253924aa898a46d03999398a898dcc86b2e7b5f27aaaa2a86a4ab4a42a8a13832a23f53954521999272967a49e2aab060d54fd24f3d516429293d4cc89c7d1b40d214567218f2718f132e4cd47e32274b14f51f98953226c1c7cb109da8b14929539cc561371) (br 220 (br 196 (br 82 (k 4 8 0x12119a3fa7315424a947cfd) (k 7 15 0x2dc9f20ea9866ac4c625893a0e932b8c706c273d94549d6f47d6e13a58c9d3f5bd3f7113e3f0b166a26988632dc364cd153145a3147f5f27a8aaac9ea4266a6490aa2335219989144e7a3362a3355d3f53d58913628630fc63aa6872663e5d1514fd45849458c90d4f6624c5575164275)) (br 88 (k 3 6 0x2da3699b093f521) (br 169 (k 3 4 0x4e52119b0923f31) (k 7 15 0x62a1c4b2ac31d1b439565711350e3292a12a2a42989d498a42bd1faa523e8a98a46c572f5265b8cc4653148666449495d9198fa2a629145453a49d8a49e2a8498e44d3d8f8c557c632ac4490962af43157a4522aa5e89ec909152634940cba4c5095e9094554a9f)))) (br 184 (k 7 15 0x54515424c747c6ea1263a3e45509374c718e5cc7cea315153750947cc73d851952872ac8f98a7b2e91f4554b8922a5166644d378fa34989ba89913d18a2d45158498e9f14547d3d49692334b944d153151f8c862cf5555164228a9bd451f4561213b3d47e637718155d4590a4a456929c933485134f66245503849314f63f5324a4955553d3f50e122e64242662335254c692b1) (k 7 15 0x13d455331fa4c4fd486a244d8a2df3f50d398a931485519988aa277321a83b2c52d267b5f0ba485312950e485394689e931a9a1cea4cd3d4555645531243332929ca633dafe9c99ad27ea7292a123f533909215891362ade42525486a24ad3349e2a1214355f4ce92a8c9d6f41c8caa34f9e925173194263f83))))))))))
(br 131
(br 101
(k 6 11 0x10e7f27cbf28c46cb999857cdd6fa8aec42666a4a6e5269e1469097a4969b3398a749895986a922be6e9cb642e52790a1a4264aa69099cb142371948421c364e46d53436633d262a9a7b1f)
(br 99 (br 143 (k 5 8 0xcd67e4b3153c9caa64e69aa795398a5709272fd) (br 108 (k 5 7 0x2fc7f24eaf295090a24c97a9f1ba3f966525254257e63) (k 7 15 0x8f1fc5196eaf27cbf1425e8cdb2895436633d2ee4f9313f41c8cd27a852bb283f98cab27ee609e51a84ee334a52e5311430d496921fcabab89f3757abb2120da4699a93adb3155539525253f6a213a6694d86c9c8d292b7998fd4967ab1))) (br 91 (k 6 14 0xa4ccc49d264f8fe438b358ab70346d3d3151f23ea314f47d36207335451f8490923c9d24258a7b0d2ad5e4359abb) (br 89 (k 6 11 0xb94345c93d3352557d5143a3c84a624791b5c8a14961a9f47c3366e86926b7abc4993d8d9493152b4f61a212b13146755849a3e57cc6a6bf) (br 87 (k 6 11 0x98ac666e3c1eee2d3b061697b770fc9e98aab2068713e13ea6ccd2b50c4fcf61ad38871629ea429f9b813b4ebb92558aaedebb) (br 85 (k 5 10 0x212939274987346c7f58ccc3f86915d7708742982b15f91e4faec17abf93a9e98cf44257ec5) (k 7 15 0x18f49d2b2e41a4b12f869234b13f83be3d7b2e52b47a3e87066c0cc60fd69d3626ce6b91830d21a875da361723f91e6393881cc4a8a87091728d9828691f27498672e4cd2cf273dafc279729391f274ce4dc495219bc249d2944966f3124e5293150e130d0998194249a3eb95da7c4c4cd2e45c936629fc8f47d0e23eb94f84eab22eebb47c7b5c93d8698c9327d7ea3)))))))
(br 143
(br 140 (k 6 15 0xcd0cd59ebe4c89b1b2c718e66adda126707395fd6b28aa993d60cbd63b044e57e9eb2c2fcc753f06b38c39ebf49c9837e99ab3e549fa925be729ea637113d7ea6329) (br 138 (k 6 10 0xc132d2536492aaeaaaca4969a534cb9b94d99a570913a314a1469baa68c730cbf6696f4dec62fc4db1e2739) (br 132 (k 7 13 0xabdbd8bb2ce462d6f4de735d2bb2905b5335b98f395f93289d144c56e31f062db39b3a264cd3427d762ed6e16251d9d133358e16f6f10e3156f4516f29146c75fc94aba7eaaa6e44c6296ebfa28d137555a68b8a26c1d155317f3f17f334de4a1f4c52cedd94bf489a9e6891e5f96ecb) (k 6 12 0x54cb94a57f3105cadd7f453345c4d952539ab9395b58e5367f1302c48730d8e515374f843b1d7f39366260a2dc5839cc4e4a51652fd))))
(br 155 (k 7 14 0x242fd30444a9e9ea26cb196c32ae8d894a2a628ee7f27e06578a4a7a68a530d48481bf47ec6c619299399b1511b81c25760cb852128ad3cd14f596b727a3f525948c1494fd6c83f542b14a4bb1fad9848b8ab6c1b65654f45bcce36284579425e9b3090d14f6372716ec7a9a8dd3e2a09f519827e9b36f2727eaee26c7) (br 147 (br 99 (k 7 14 0x2869ea66b5c548ad5d0915f1fc9f5dc641422fe874955e2a58a5298943364b14c529868a1b6632c116e58a5284ce44fd3da489d2f4bb366329ca62292a19b3152f6524544cb661a84c6c2be7a58939425b213f86a32af1bad92f652fd) (br 95 (br 126 (k 6 14 0x3649d46d0d9e8d94cc4d97b655668aa1a7f195344296281ce49cc2453666a1a7e2750d9ec8458a06608c18c9434ce1a4367b29) (k 7 15 0x5150d4fc5da1b3d252a2a6281859868d94ce134d266a2d5ca49a22e2acacb3d516321a3492e268c6652988989eccb868a6a533f84c6c1f88b24cbbbb8674f89f69e37431968496294a4339252a198a315298c9294ce1a4f445d0d578a88aa527f8d9192530d818469864fa74ceb72524a64246d298a8bb29b33292d90ab6ccc455c645bca61ac1)) (br 79 (k 6 12 0xc13f421642cb13c65c4c2735b4ccbb65a1c32e269090ec32c4275332ed154a8b293b0d263092671590824d971943465c54bb22aaf1769b3767a2bd62b7) (k 7 13 0x4988b4393d4e52951586fd0a155886b7586c122a232849ecc390845a075b2b33311a34aed0e22cab2ee26cb10e59d3a1fcaf53d8a53cd18a8af9e977114b119a7f05f3b8c645d3c8695694a8ad183baff0dbd87745a06af06595c7f4584390cee8f5d8671dc3bafe22ab359e9e7f091264eebda06af1665da3d86b7)))) (br 87 (k 6 11 0x1672cec324c99976b3996a6a728716586b4e2ee8b572128a828e7260a4b151465fca486a12b122a9ca26d9b7a66c7) (k 7 14 0x3656f4ccbb0929fa65ddc7b8485757d7761a26771fa6597632eee8732ed59625d913628a2c2539b28acc6d539985dd16a35708dc56ae455396c886a12d94a48da9e8499b153f88497e24626d922a589b2a113a6caf6de2528aa1a4e6325fa8c8ca1451a3c6c94258c948aaae5ec6d76424424d98cabf1b30666c7081c24c344cee177774386cdbc5e90992a36bb10a7f4cd8e9f)))))))
(br 97
(br 147
(br 193
(k 7 15 0x131454dd2bc5789e97f0d486928f90d81a8b4d0d98691f3917f53c8f27cb743c932bd0386a2a8cb0481881cc4c18ca2b1b14b5153d10343a4566529ba6094b50d620a748962389734d5f886abc8547e42fd)
(br 187
(k 7 13 0x22698aaa9fc351918786a2a17f0d43d1f515094556f4d16e57a265fd0c8a9822fcd11a2a8c2515a68bf44efe15e9143cb5516ea44d19b08a72dcafa1b2c2fe1a436428f88fd8d735ad4b5161e5354581891205614fca530632fd0b3b658113ecb47d035391f5b89eb658f1b)
(br 205
(k 6 11 0x21ecb4546ea9ea69199fa8a24a1efd2a33917e4f98f1b07b664a745596a1853a1f0d485196090343d197e8a7262bf31e376b)
(br 211
(k 7 12 0x7eb1ca5a7a89962af1fa9cafc60a265891b4557e3f58e7511b40cf646d4d4c4c14891b464ca699494dcaf8aadca6996a294b2c5fb0f2862bcbf2dd0f329032bc5bafcc743cf621a87b2d4330486a1efd18f1b28b034891b8a9a76b)
(br 217 (k 7 14 0xcb15d7f47d4f23c6fe2658abd0f2fc53dfa8d8fd23ccb5f98e87a1c53972529666e91943caf6091e8d9bc24c77b290f658bb8f95e81adc10d58d0fa4a3e81ade9a29c7721c6eadc90abcbf5fd752268ca0761658bf3052121a8fa3287cf5453273f7e8fd4851f40e725eca747cbdafd0317f3f31e375f) (br 223 (k 7 15 0xbf89bc5509434af47d035bd35752f63c97e8990f40d13a6b2c9f91f64cbfa5ac681bf4b1a428fa073927e8c8bf2c5fa8ac6c9f8c12dd5e46d393f48ca367ea9c53a7caf43cbf6c889abc44d5e9f232a795eb72fd0f6593f818a92fe3f6b) (br 229 (k 7 14 0xc710f5ecaf40d965fa869ca367ea7c43d4f2fc77b297f53d0f2fd964c63e57a06b71197ea36819bc206b7a68792fc5fab74d40c2bd4e8fa0713658516e6b5a9658c3d1940dfa4352147d0334e72163932fd0344e375f) (br 181 (br 91 (k 5 11 0x40cc721a81d348ca368fa0663accc121add2065d4c1b8af73134d15) (br 135 (k 2 3 0x131514fd) (br 95 (k 4 7 0x14e5c93dadbf48f27e4fb2ca8a8731) (k 6 15 0x12144d15465516c8b6b98c11ecfd3b90d4644fc4d968f91981a9c48596a1962609197eabc7ea36c7)))) (k 7 12 0x1bb2146489a1a8a8b1d251f40d6f4d10da6a0687a268f8adcf5553034d5d6428cb2c5f99337484d6e7aa7903a6a96a28cb64d1940e7efd0b12fe1a7e8d990a3e2fe073909b2251934d6353865a3f9334d035b97e47d8f1b)))))))))
(br 135
(br 155
(k 5 11 0x5ad6e54aa2cb0d36c9615c57d5753f5355954e065463f25)
(br 99
(k 6 11 0x15f3f6df496057324a29dfa8db643f54e599a2af14bc2aba428763f4fa57d7f3f561b796f217363f7063f6d71f)
(br 91 (k 7 15 0xb340c32eafc954d98a924954da288fcc55f4276e40c4f2de8fa7ccba137b04f27d5f98a13b7b5915314a69970329247decb3bbd2ca5c6c52efe20657d2eeec3ade4f5594c509af898d255142545b5cac435ba989828a97332d8347c19d268fddd674f28a28a93a482a4b74558d4f34e3e57a0753) (br 67 (k 6 9 0x8ca4cd947d675dc514e23154da497252dba1bb1f60ece52d3f5ad4efd183bb94569d318f88f18351d9d4f25) (br 187 (k 2 3 0xaf60cbf) (br 195 (k 3 4 0x11f8d9faa7) (br 203 (k 5 13 0x14b46d3f0b9b0284a8acb262c1a4c51962af44d1b15f2bafad6a7) (br 83 (br 169 (k 3 3 0x19c8f2cf1b) (k 6 15 0x4ac95a3647c8cc6e8aaca275f27ea693aa2a6229679254b127e57a8dbb1467e95e9daf865b02b29b257d7e2657e364c5135cd6b4fe3e47d5f95e9c2cf5f6de7e95e6c8facf83)) (k 3 4 0x52cbf5bd83)))))))))
(br 155 (k 5 9 0x9cc54a1a730d4946cc242be2a9099692a062deaf95f0332e12b713932e1260e6290a271f) (br 143 (k 7 14 0x14565cb731c8da7e9eddccbaee63cc4bb98f131455b952628b769aa211b312ccdd4f53f9286ed7e72314b765c24306bbadf2e53d395f5555debe2735f3168a8991b2dda6a8a13210c7a486394b539ea7ebb9712fc913068a1539fa72a2b153d0c79f96725242dd8492531606fd16660aee9f860a7efd9e95d5953d98848b42a8bf4c132c7edfe8b19) (k 6 10 0x9ca4ab58e2a721c65963515fb032beb795b43b2e29265d7d4e496a71b1827ea4a909258aa32455253f50aa486ea32d952636c7)))))
(br 91
(br 169
(k 6 9 0x53d454c5092131b40c2e519a2a7a52d83206bf46662374a59a663accb0a9a9e9633184c7c23edd454b3848af32cbd4269e21286a2b4b56663371595c94d374b33068a37cd32ce130f)
(br 181
(br 178 (k 5 12 0x2128ca4286a2b2740c2e49b2be4f434ac426631f2130f1318a9fa8fa1b37) (k 7 15 0x2bc7d26cb30cb2bd032fe4e958819a657879253f5214350f9ba3e27aa2c9d2b1828a98b0f4dd1f10857ae68197f274dd2b0d32b92b498d662c3d1f19ddc8f8c2358fe539272fd4346d2b31cdf18a53cdd1fbb9ec2ef31488fa4da1257a348fa0653c9ba491f3f50f40d5eb1))
(br 193
(br 187 (br 147 (k 5 7 0x8aaeadf166609bafd28aa48aa40d0f47e634d0af86a422fe2a8cd0c8fa071b) (k 6 15 0x2fcaf92a9b31425454f55b4ad1b26232d0384cdca69967ea874f212a7c7c47d72b1a8a47d0345612df)) (k 7 13 0x1271be9b2bc8ac244c5363e8bf5c8cb40d158492128d5eac9092bc57a344897257977a29f0912e49b2bd3e5711584a624249ecc4bf56463a1e6fa6fd14f9ec4c53649d4f37d3727d72484a3579312627b43d9446d6340d72aca622bd03154515757317c8da873126e81c5612b1))
(br 199
(k 7 15 0x4c50924c81a3e4c509468b106cafad18cab26229b094c527589ec34d5e3d849ae48ac24af2122f6624c7a27bd6a7c1bb275c93d9893d236a1cc56927add456136512556d6198a7a95a364ae1218e5d95f4314f4b29a7ecce4e4cece46c49a67276f86e9670926cb0c9c8acc66e8f91946d3747e9f77)
(br 211
(br 187 (k 7 14 0x28a911a65dc9c9b18a53962b90d358a42af16618b3356d1f1846b2eca71992753cdf43ca7c7d63b30a35facea790f49dbe53d5b49e3e931369390923eb94f89b21cb9177271090f49c662448fae48fa07095898c56c5724c6fcce4eb3a5624ca2ccd1b4ae1e4266e4de3e7b) (k 6 11 0x93ae49b2bc40e4e639318f8af87a6e7b15e424af3d9094c7662bd268d127425225c93617d2726cf62e5212fca3498935789b2beca9f11593937214df4551b47e6223f3145612b1))
(br 217 (br 88 (k 5 8 0x10d2068da2b2723e81ae49ba3e9b29eaf15e818a25951f40e628a96709) (k 7 15 0x98ae49b2bc8fa8aa788fb74b3246121be93c545f47c6d374b35c9363055f7715e4d90f49d694561298890a1281a2b2750d1b31d2b2633717f1f1214e89b2bd270fbb9ec5dd6587a3e375151237784869a062eeee8724c5f90e90a464e28d5e8d)) (br 223 (k 7 13 0x1725fa7caf21257a3493a12b121e8fa6e4cd03939ec515222464e4d8b15c841ac521578818aa8dc9d2b213371ba58a2b0f47cf62668f94e5dcc44dc6c6b5cc4c45546e4e8f96f47d151ae1e7b19ddc5c93693837d3a35a3e32d4e62ddcf61670917c48c9c375763598a9b23eb94f88540c4dc7d62630bf4f66235a364dcf6ab) (br 187 (br 61 (k 5 9 0x874564ecb266a1a5651afc4e962c721e84a364ccd393b7c8a9159893329e13371a66597f1f) (br 70 (k 5 10 0x19641a129126caf1211e4951564ea78fa8495e93) (k 7 15 0x4ea449b2bc4891f5c91f4da4e29d15184b91ac9b3144daed3e26e8fa9d152ecc51098c998d68f91f5397626c6597e6fa3ea71acc52ecc6332e68dab69585fa7e4eb38bfafa9e2bc51a7dbe425318fa4c3061e4864eab10d31522a7859c0d4f0cd1f4d91f5c91f848d3578bf2ed4f212df47d26b1))) (k 7 15 0x4c5092066371498a127b24c212cb2f52229d724d95e40d6226260a2b2743cdf499032bc5c9365fa4cb106c4d962632b956255212fc37d263f94f5921298f4481ac4f7ad0af15e93d6891424375158491f98eb4f68d093a3e9bcc5362631f4dc6ec9d72212b1484a324cab5790913d989ec98a350f65)))))))))
(br 85
(br 169 (k 5 10 0x4fd1b4ad1353d672ce89a9cc71316fa27370fd639bf0f) (br 187 (k 6 12 0x1ccaf43c43d1960a36519fac724ea7aec3f612a2a625accb93a9e53e1ebf2b649946a7a7ea1a1e8d8a2d9666818b1c9d4f43d1b40ed6df) (br 88 (k 4 9 0x1832759d4f43c57a06df2cc6faec6892ac7) (br 79 (k 7 14 0x44caf24ec737d4f27f0f227371464de7ab3a265fd7c215036f844d966fc9d5e2ce1e21533424af5cca344d8e49d7fbf13340dbe878af6397fad0dd9394e49d7e59860c9d375d868abd136393340dbf9b0d92158e59996878cb214af40dbe5fe3c37d032ee4e9ba1e119609467ea36c740cb32fccb27a51a06df43ebf83) (k 7 12 0xc737d4f43d3721e639bc5397e6f93f87a6e5711b63a1e27f0f5f8b198ca340dbe7b07eafe4eb394e63a9e2c699c9cc759dbe32cdf879139b844e4eaf65d3729c93a62c7127448fe4e94edf11b32e4e6fafcf75f)))))
(br 79
(br 181
(k 7 13 0x4c4b94245398e5d182599ba2d21a7ea1ea50cb3650393865c9d4e9ba1e4de3e364af47d8e31d7fbf26e8f92750d134dd0347c924dcc747f2644d1fa8a4a4fe1f9b1678f8c734e1e59d251fb1f43e6f53)
(br 187
(br 169 (k 5 9 0x13f40c5daccaf34cb3a9e40e6edf43c9fa1ebf10f5eae66c95ec7) (br 73 (k 5 9 0xb30b13bb7caf47cbf1fa2c5be8dc9c524b16f92a599968f97ea7) (br 61 (k 4 9 0x1036f98e5fccc266bd6f9b25f96665a9d1f) (br 49 (k 5 14 0xd30a74ccbb6ad7ac08bb65925a4a06df47c93a3ea7afd0f13a5d9b2a490ac7) (k 6 15 0x8994681b7cc72fd1f43c8f9666995e32e1e17aa49971358d3334c7340dbe6397e2269fa6632e3681b7e864b21e8f8fd4945fa1ecb22699a06df2671b0a76fd0c979b)))))
(br 193
(k 6 11 0x9b91363c7cbf14f44e6eaea36df17e6fc3c59dbe5f91f2fd4e47d434cd8e2bcb313db3a62cb14ec787884902df47e6e1fabf09358d034e57f1b106b9a66c734c1e52646d7a57b7e4f5f)
(br 199
(k 7 13 0x14346c37cd39398e9bd94b38cb46cdf34e4e9b8af424a36397f9b0cb34e3e9f88547d8e32ecb879af40dbe5f98c47c8dc9d8e5990f29d964cd6f1fca76f97e7b0bf538df34e4e9311343cdf63ace47d0f5391f43e6f53)
(br 205 (k 7 13 0x1138f9bec71be5fe3ea71fa898a2c7ea2cb9bea1d9c659136fcdc0936f8af1b4fece162df53858a9d2165c89d9e3e5f91b3f441a0689b2caf1fabb34c58d33a793668a32df93889a0692b7cb347e6e24ed952469c7c68936af2158f5f) (br 211 (k 7 15 0x15e65c7d3f43c32e2699a06df10393a86b3a7ebf31c899335bc7f6fa1e53a3e5998743d27699331fca747d8e5f9ec34e4e9f9be87b2e27e99b7d1f2fd4e2ecd92151f63892b7d1f9b98c25489966d1a06bf938ee2fd4e9311944d0f37ece19649a7e99a06df1be8c9665fc3c5f9a68cc7d4e4cd1326289c7cdf638fd226df43e6f53) (br 169 (k 6 10 0xdf14f8da269991b3f61e6fb1c63a66a79092be1f872368ca262fe1ea191350d3346dbf6710314e5dc4dbe4f521534fd305138fa1f37) (br 73 (k 5 9 0x47c46d7e579a62fd962c5bf2721e6f99c2c5be8f92a598792559647d7ea7) (br 49 (k 6 12 0xbf37c40d965f9a6879bf270cb34cb19397e237279fa1e32dbea765c425036fa3f3714e4e9762fdb2a49622376356d7334e3e26d0ac7) (br 61 (br 95 (k 2 2 0x29d1f) (k 6 15 0x1f62d6f1fc81c7d968d963274dd3f0d911c7f65c7765c3ca711340eb659503998fe2f4cb53b7c366663f8a38f94ec7)) (k 5 12 0x47e4ecbb2d3753d3f2bc49d6765a370f0a756d974de2629d5b46d37a192799a06df27ea1afcc7)))))))))))
(k 6 10 0xf2df13344dbe57ace2be3e2fd672bcb337e1e8713d262a2d0d334fd676f9032e531465098f884b7cb32fe1ea7))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, true), (97, false), (91, false), (85, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 92 = 1 := hmem (92, 1) (by decide)
        simp [hcell]
      · have hcell : c 86 = 0 := hmem (86, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, false), (151, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 0 := hmem (152, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, false), (142, false), (151, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 152 = 1 := hmem (152, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x80020040010000000000000000000000000, 0x249ffb2400000000000000000000000000) ∧
    ClosedState 115 238 (0x80020040000000000000000000000000000, 0x249ffb2412000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 108
(br 95 (k 5 10 0x2ac51956af4ec7d18c872ec60837a35471315727) (br 110 (k 6 15 0xa72bcbb2ac39938af05d9e8f2993f8aa3890b2514b1b12161a7630e4e5e9215591a5095e89b042bcc32967aa58f289bf507) (k 7 14 0x262651824c8b30d08d22d5e28d2744d22438c152a845e91a21d42710a54c41fa86a6586c141d4e439f42449f60886b053251a0e182af2451350a0c3590e5190d0791b5864fb0452c6cfd41ca353a244549aa2a46a24aca530d4c519618de112c32c53e1acb1528af1fca52ed428f04346d618fa52a6447c6d1907f23c7361b04a353a0e95)))
(br 143
(br 126 (br 148 (k 4 6 0x375194953d2a34514a60a9b1d) (k 7 15 0x227354f45891d1a4b1509a25b555a688d1a4b12fe7e2353b2c4c3918b12fe0e2c56d274a11f4896154a6e8c3625459ece42b689374a530626b693d4d69e294dd30cb730677210c14fd71a597e90a7b19)) (br 131 (k 6 11 0x1234d8fa48cc4a52bc29ab8c853f4666295d8c4dae691898a34b12dd46cd22b3b0853066220c52da33193e5ba76a334e731d) (br 96 (k 5 9 0x89c851253a6c224a72b962a31213f8611fd366eb0cb70ff19) (br 91 (k 5 9 0x9e9bb2552c4ee82b586ec753b9ca4a4e52598c542e4d18a9bb2127aada42b0a9719) (br 81 (br 166 (k 5 9 0x13d454a2cc52947430cb127e42a0830ec689d166291a2b25) (k 7 15 0x13148d150cd9f93f48e3298a4253d3b4c62a949314563b391a638a3393123504a297b3192a2a8e9238ce2498a7e94ad290a2a4853b4fd5b4564b7f24a9484da6b398edac475219893192d848c919989698e9718a97d2c5414764b57)) (k 6 12 0xd346444d337f2825051d24292a2aa09258ece5335712310ca54d8d65ddac4192320cd39299c4e4dd4564a68915989454c6528c9c4454af618a89c45fa34619fc4f8c62ed8644e469b10691c564a8f))))))
(br 148
(br 74 (k 0 0 0x0) (k 7 15 0x1364690e55a8c7111a55962c12648f2dc4c4634117e44ca3538fd28cb7358ea8a8dd5d93a28d1b14e8d66d411465bc771e28c90bf4b7146c1dc86995689274bbd5af45b9822e5fa272a31129194a6ebf45fa2a3f962c12dd5e3743054e5fabcb781262a7a4e8995b16e6b17e7f24f152c428d8625a9d5f730814e912345621564fa249d2ed7a2fcb91fd152ecb1c083751335ab63fabee685))
(br 93
(br 94 (k 4 7 0x55b34a516e2ba7e4fa6c55a9cdd) (br 52 (k 5 9 0x1fb3d60d795bc5b9fb5151c37c54388ab4fc3f1bd464796ea1) (k 7 14 0x4548e9724da8c8f21a90c6c28e3b07232adaa29ebf4b710e2648d2aca53f85e21c4712cb7478ab378bf9fd5f4fc51afc519bc8f2dd422c64d98d23136a344c8730c7e1fc8f1bcbf22623d9a2c57252a849b5711e3797e2fca312c8f1466f27cb75096c8c93d60e42b78fda8a8e8a8a722d4f07f3f1fa7f23c8d9466f146ab2dd42454fd4647e89b5191e5ba849a2fc7ea0e5ba84b78f)))
(br 138
(br 94
(k 5 8 0x374b9495550b9377122166b31263592aa98d445c91e5294e2e53b41)
(br 87
(br 156 (k 6 10 0x186459a6ab9fcc79ac5ba6a4d9a630cd33f8ae1868ea775721e0c3f9363056e3751a2e5a76f0ae34d86a7) (br 152 (k 4 5 0xab0e2b710b0723a2fe1a6eb046e93a8693f25) (k 6 15 0x5ba0f3d5b4b95355530aaa97286d04aaa832523b7924b712aaa0a4b6924a375552e50d49683590b7504719e97292d442c47f4856e4ee0ed1)))
(br 157 (k 7 14 0xa3494a1c1c4dadc52b04ad907494b735939a387334cfe850d33fa8e218c23590f2fcc15894e2309b5b8a160a0e3104fd0ca751a4a5b982838fc83a4a609a254cb9474cd9ca424d16e2dcc1ca81e30e87d0cd349d512e93f43c86183315468e5b14f1fe86a687f9c93f8398269) (br 185 (k 5 13 0x35b0d27107305714d66208d589125390ea346cab26507668993064ea1) (br 52 (k 4 6 0xdab9374d111e0d5395b8b138982a1) (br 80 (br 199 (k 4 9 0x17243a0c732ac66a3abb8e65c90ea348cd3) (k 7 15 0x474dd4356d53cb949cba90a9ccc451b042c4a751a463f0a3c18a3c997753e864e489a9a4648e4f57132a69598d93129e7260851e0ca750d5348eafc70c149662474a533673b91164757721c9b2e54639a4669eac26cb98e9315293166a4f9d)) (k 4 6 0xb929444a7a6ec7491c9c485726e9a2c3)))))))
(br 88 (br 163 (k 5 10 0x474bf3f4d10a392a3a8d96e7ea849ca82282a18ea6a98a7f81089254d153ca7304bf9caa33b) (br 173 (k 6 14 0x1272de7ab692a68972aac848dcd460a373117227d234f54150a772514a23aa5c86a2ac8a12951da0bf50d) (k 7 15 0xb911655a847ea0e60cec68ab29891d4dea3ab0d5abd573fa76430851c4c13f8c15795c2848f2fcb95787ed46e66047edcd0a24260d4676182af2be5c12261cf4575789ea8d42a70bf29d5eab8d142e349eaaa41d1b3063a27aa12fd5534483a46b97e97355d414ee1b8316e93a3655c854ee4a23b51565417ea1b7915e42851a0e47842a0c6b28d6eaf334a55092a23afd2af255c8618aeaf4ed4f6f))) (br 158 (br 68 (k 5 9 0x136af20f3b156a12f423ccd28d4254c3998247946c31bd5e1cc6f2ad7aa7) (k 7 15 0x1a2b9a144d97eaf0ab5191e5f89b28cd35ba8450af41828da2c8328c7134cfd5088b12241b0ca51bd5e09f60a36839469b1c57aa70bf579079d8431b4dd5097a1faa12bcbd539ac29cbf28495908fd68943574a79c8b7989414e64a869d42fd5e3494241e762769399aa130c1accd61abd4e7f)) (k 5 8 0xc154531052a26c1559a623466a6260d0546a1146bd))))))))
(br 105
(br 91
(br 131 (k 6 11 0x11f2442469e22a48a85034f4fe97a1c4ea1a435a2af24a9087f8a94e25e9ad3d634c63e1fd4f5bd1fa3ae453a7acd) (br 138 (k 6 12 0x24d472767f47e9e9590d68ae52721a9ca4a29b4f4344ea43394957265abc81a368692946da247d035cb0c4ad723b90346d2acd) (k 7 15 0xaaa7b210af2453768973294340cd86a428ea9c53942b19e8a15d8a72e4af2f4cb949218f9254768e1b4509a265cf46695ebb15e5e9972923b4713b1f21cc486a8e4c5214a4fd434db6909da9ca1989a22a293a4a90cc56220690cc63e2e49523ea732e524f51f4a6d25f)))
(br 131
(br 87 (k 7 13 0x5850d2e43453a5ca1a26f5126f154f50f8322a8f8cb989722431f5be9e6686ca2a6b1fc52a7e97a9d0f532c2beaa69eade8a9b36b1025ca1a17653893371cd53434b9438cc4dc7343915868bb5c8fc5ca422e48566846c548ab14d94f50e4b1a262a1a4e8c5a78b14850d4557293) (k 7 12 0xbbac71d1cc17c6f17351976539fd2f8ea1c4989d8f9030ff1d43a6c53a8e6ca3ea5051a4c819fe2a5458a1324e94acb55d7653c7f4fe8e5cd574550347d4eb90a140c85589762323fa5ea12330347d4ecd))
(br 83
(br 126 (k 6 13 0x15750d2f46c9da8ccb226619195c9b42e4db694741025092290cbc8d579624f88d28b3946521898b151d72890e244a528c9295ca1aa5) (br 101 (k 6 11 0x10d8986d57cfc23f1d4a5252091d484ee2be33310fa48846c955e8ca2425642949128ca1aa51035795315) (k 7 13 0x5cc552922b1d46423286cc6724769a0d99cc8529465123683fce56b21b4d25371136958aa8c9d9b2c1a8262a52336424c46d27a5ca3e94a263223e94a43318e89ac651d4ccbca8a4238942b48b98aa3a515134ec2a6c2b99454a4824dcc466d344e4cd6191a435628913a949731551c94519424f6ae186a36ca071b)))
(br 67 (k 7 13 0xc526cd132c51997471193147d194408caa5a2596688cb3f4ee4daec369fc65867264629c4a329a35b2d774484f52914576cb9f82529d23576cb9886cb2ca15282b8fe49a8c369762b946cb8aabc2e4d14bd5f0f) (br 63 (k 6 13 0x2840db152d58648b149b0891b4a523a85137449064d9425ca4b150ae619264db35461a25cc546d295321726d0ae89295faaf) (br 59 (k 6 10 0x2b8d6af18a4a8a327d372505730c9f51ce436a6448846dac2648d2b8cd3b12c44cae5da7d5ecb0c33689dabd12fd) (br 135 (k 5 11 0x454d9b5921334969de5dbf1fa51e0cc3115519324da4c629a24d99626ca132d264fe8e9f) (br 55 (k 6 10 0xa55db2c953149b048bf5155c844a2ab94c829ae483519211ac98a1ad915252aed1565824cbf3f13f7e9968910b15628a33f536af) (br 79 (k 7 12 0x41a8d1b0af2c512fd0b17e8892f47345532a114a8d96a58942951123e9b20894650d4aa95135d8894842dc4ca3242898b6225465f1128357b2c8f9294343ec64da10638a4a5190aaf13f5190ac31f51210aaf8ab14224a57e9329b) (k 6 10 0x89364c5062cdd67b59ac5f22a509a24c4a5455960cd532f9cc3f5252149944a6223ea38aa6c4fc7122467295fa2e49b4c88949444a2ab951a4c4986d4558a28c99448fa39906c3))))))))))
(br 101
(br 87
(br 138
(k 7 14 0x2bb147121eb70c35490da1a6a9390f2449d5b9414e58b3d234ab9065dae652d8639a469fa4e81a1c9385730c6f2ad8a23d374a51a1869d2ed6f2110d469729395238afc43535469414e5214a4a0a53775b5592531d629294c53b434e2a3)
(br 108
(br 126 (k 6 12 0x14f253454ed270892e88aa6a6a332b2a6a829a904418e65daae9f89f9393c9fa4e8724e61afc2aea66190d46c4c449425291a2967220e4493d391cedea3) (k 7 13 0x14d4f493ce446a4e54cc44d5314e67a30d4baea1a5b49d4353da292f2fd2344e4e30e1f1927a49d3943e1b29286a885bd1add9394db696d9a84ed356d2db3562935988a0afab6d16321123ea8ac51a67b21091d156d4ed1341d8a27cc5938558c889a625f3752341d5325))
(br 98 (br 148 (k 5 8 0x2044109ec1c8471244559122192729ca33f2429ca8a89a4e81c8c274a7908e2dd) (k 7 15 0x10709e42a4e44d7656d0748f0618651d6ede1025a90b6d1f4915167a4ec5344ca3106c38fc849eaf2a8ce449e7a5191f506722ed2790bf4176a9d6d5141e42a09bb1d27e9cc346195623faf0e557664914489ea3f3f369134f51f9192340e0f19)) (br 93 (br 143 (k 4 6 0x1fa5ba0c97c0d232a63f46643a4713) (br 158 (k 4 7 0x44d270833790e4f9c44faa410e8683a46b7) (br 148 (k 3 5 0x49c92a33453f521) (k 7 15 0x91a069d22441d318e903929137e8a9a468d2dcfd63e435111328b235f537a8eacaba4681a27a12d6306a241aa64be0689e5c41a46a9a0647535494fd24721a8e34305239c9fa868a8a359f2dd4b90e0ca587ea1c8ca3b1352ea37912320c7360e4297a063f6276f)))) (br 83 (k 7 13 0x1ba6b145554844850f4fe329aa4e505fa54cf4939861f8de25dbcb583630c9ea9820586fd2a67a30c8b28d031f890b0c7354c9640d0f5b2aa989314d4a9495213f67b512261fb835ad3b51986438971f) (k 7 13 0x1498698d6c4f8af6f0e65064e50e7227c8715cc31cbf420c7343d564faa461a8691adc294dd10e9097e60c368908d44986b660c6f2dc860c35bcca52d276bc9e1c4fdc1a24ae2a4b70e2475fa893588d246988a2529ba9d3aca42971d4bd214f632242650e490d5d1a4c49ea5f193884ed4690a276f55c5fa27037e82253e8d08142a7244e06fd2a4b74e9191529d4a494bf4eb1f))))))
(br 91
(k 7 14 0x1265f29c91a7c5389f6282f8d6a3d3c61dbca72469f1bccf1b22a6e8b98d9153744d52243c8c8393a2c1268ecf5299889150d830b6c38a84eb0ca96ec3c47d074553a30d275398b030839ba8740d2750e3abb)
(br 131
(br 92 (k 6 14 0x5753f4ed318f93fa3a2aa329649ab6a3a2a316069f18a7ec6c730fd46d034551f08951a469f4fd2f438e6bb146399bc1cd764d62abf) (k 6 15 0x4fa5e8fa8c23681ad69f20d2f47d0e25aec731034fd21989318da448d93d4551f8ea9405192761438d2528e69baed1b8ed3ca5a7f3b))
(br 95
(br 93 (k 7 12 0x13f11236873ad9829fa467d227274548a8e623686c8c7393840a76264991349d4e871294a8fa436fa43726436ce3a9271cd0d50a943f50e278ae205150de43a253e4792613f2706d4ec64554a890c55421bc6b2a6899ccb39429f5283708c8da7e7344d46b9) (br 143 (k 5 11 0x30e1ba7c8714f44d47abb0ebd8472265298c9f1be069fa76a311381a76bda968b) (br 108 (k 6 11 0x10f40c22515518e62aca987a06c321c3994b519173b053a8e735591e4f9261cc3743c9c498aea58e645a0713) (br 138 (k 6 11 0x13b1294354639b0e86631534a63ab6aa29d9c44754645a34a90429b58b2351d3989f23c872d9514751727) (br 148 (k 6 11 0x5188b178875b27e87d1ca39848795c6197213cae46d0f4c63a6b0a5ba88bc5abe2b9d493a1e28e7e6090f40cc152a9c9395f4595f5184f183278e91d878ae93) (k 7 15 0x27ea99cd1b10e8b18648a8c98a462333113ec110e4ea954e43f0643c8b3090f46cae1cd2352d3f46c8b3595f15cea1464598d271c4fd44849d4b43ce645c6423bf45290e631c5273d0fd2a7195c5691fb615648ecc5419ed6c5187ed842763b7d54e7b51))))))
(br 83
(br 97 (br 143 (k 2 3 0x1194fd3d) (br 81 (k 5 11 0x23644887234892629d2f83f3f1190ce779f93c1c447a1a6a469fa52e328f0ca44a330f21f2f) (br 129 (k 4 7 0x2273f63d7f22b6f43d2f) (br 141 (k 5 9 0x1611c425597614e6244a9339049ea42438bc8aa3a6526a3891a89) (k 7 15 0x13a3cb753590a2615a969f0bc8993ea59264f0a52249d1b626908f28f0f23591990893a58178d620d2d192785d1ac793044c6e69da324f21c3c5150d8796c36a968aa764a55105f3d9783e0da6510489464fd1c51e24465225190ca254c68c9fa9d2a61e73))))) (k 7 15 0x24c5b19d0f40ca38e97c49e2ca99031ba8ab170f8e9cc13d0314649a07578ea1c21e7328c87d5e3a43cec18d220ab2f15ce6c9897a869149a061169343c9c40d8249d0398a7e2969aa7d0322ca34882ad4d93946818ab9fcbc81c74e64c5270a9aed1a9793f3f43c4c2f8632ae4e9d92f15d93398bb0c71b4eea61ac87498734fc4fa3ebb89887a3f1945606a5))
(br 67 (k 7 15 0x1032145b0891b43652d032ba8c8b08d4ec54245151857228c792f49d1849e9f98645c7c6b27e186a32f4b98da4e49d16c53642b231a253f2951548d035ca6217b2642bc1b260da068da8c8198c8fa07538e95159c8b40d4b938a999c92a1b3f49d4b2530328e26bb) (br 79 (br 93 (k 6 12 0x10349c6e912369fb1322a59c359248b949278d93a49e1aa510d464da91a2a528ccb07131fa4b246372979f1fb8b5dd1549d12b9) (k 7 15 0x2a44988aa8e5f2374f51a3e81c748ecec49c9c274c11b4236528947d150c14a912d910a4691238b154628c81c8d3118b1530552c327e22c5b938c581c4c31552559f44ea1a54889454d9878b61128a9b2c38d88924e4e819162757a46c8b36582a51121fa2a8fa8948ca54583f6969aa25463f53a1474d1473f48d8a20663116c5146458f27149e2a3144494a68bf51918a8cc0c89cfe3eb9)) (k 5 10 0x24c16f5194ac33191a54a74398a32ad865cc54498a53044f2ad86d9))))))))
(br 97
(br 87
(br 95 (k 6 14 0x1794c498d85191f4890a1a252529cfe52922434aa214916291aa308d4647311a81519c44349a9c8328fa44835a25027f4664a89891c94e28f10a3147d4348d3694547d8b4a50d9194afd) (br 98 (k 7 14 0x15d14f151239ba2653ce4489021228910a489dca751c9456d469f8da6ecbc92a1a7124292a1a434da4dd294349d8a89d6eadc2e90a4f9464acd947d0d4852936890c4ca7c28539b6ee28ca78ba869b6b63265355ca293ab7252a2a1a4ea8e462c4916ea3afd) (br 104 (k 6 12 0x4a50d4648caa253543949198fa2a992145ed355b55b50c4d3f8a5434e28ca8c4369a6ea2a10a8f28d6254922b7122a28fa375760d2accf562246b12eea23763efd) (br 83 (k 7 14 0x44a7252c65152c2a09230d0ca235128ac94dd10d4a632204b129483244fe4349320d52c1232928932949160aae7114a588da1947512d024c444c950d3887f4c4a5305390ec4f8c847cd94a51220a5686a332f1bb2546a3c2428a8cd92a6aa1a24fe1028946881cc42ea3a6691b25388b69fc8d869434e53130632a30912c5ba388dd0fa32b064a4a61a252c129632fd) (k 7 15 0xc1214b7182529220b27521c7358921184c12c460962651821d5624cd851a22a8d09e66a74992c56e11d58964cd1b4fe8f0488cafd2dd1e6b12247cd94a4369951e7104894ad91c48d11a3fca51f0d94a51a42aecb6a6b154785890a4ca3c9f5b9dc4e92550531485b2274d9183819489ac94fd8f9f4aba2a4888d608e21c50a1c53289)))))
(br 95
(br 91
(k 6 15 0x98824ca79898a5c9a31b8aa475718a691dc4554b51a1f3b262233299198a2772517268cc62b0322a48d1581a971f)
(br 126
(k 5 10 0x146d90713f8b68dd5d030852c58a68972869b421aa346d276c92954606aba3f2321aa5)
(br 71
(k 6 11 0xa311b236a38a8ee1fd63570a31cc912749f449272362a36b640864672691ce51561d4b0ae8c8db3f51a5f1f)
(br 141
(k 5 8 0x10a68c552113d1f64a90a1ad91314d62a6c898a7f2594c0c71)
(br 56 (k 4 7 0x2e5290be2525ca8cb14485ca8e4725) (br 151 (k 4 6 0x17c891b29e94aada3ea3) (br 161 (k 5 10 0xb08d29d2acb9516ae21a894c523455b251c372c2a29735761c62c3e76a3) (br 81 (br 166 (k 4 7 0xb94a54547531434488d0a3a8940921314a325) (br 171 (k 4 7 0x2c2cca4a9d0893164b4524aab22ab9) (br 176 (k 3 4 0x11298c94a5) (k 6 15 0x1239cc7c86b648690d9ccfca8a8a58e739f61c6cdec8a95b4fe4b4b1995f64b03125a29565ca1b931254c5214768a5597286e250f206b1a1f7f28a94a1b75)))) (k 4 6 0x4c50f52d271565cd5c3f)))))))))
(br 91
(br 143 (k 6 12 0x1364f8d63b8b1c85776f091a8ec63707e454475723f51d5c26ea3495578a892dbd9f55dba28d834b06e27553ab96c368b94de2a919823f521455575d9fc98a468a98303) (br 129 (k 5 9 0x2628a877919fc4aa9651a7c55cc5534d18aa3260c3c929726898b2f) (br 157 (k 5 8 0x205454bc9ea8e629575362b0f14e4f82787d8c609bb4b123304fe97a1f27) (br 155 (k 0 0 0x0) (br 171 (br 59 (k 3 4 0x27a5dd1458a2a8f) (k 7 15 0x53d3148636539fc4d87f49c3c5385f26d0aa309b29d1e9781e3149b27aecc5aa643d218d9722321ea5a363394623d2f03c4f5d8c4454a73155b48636454a74783f8da6ec55723f09ac54fd24f25a085cc552598a324d2a617c9b29d3a455218d96c2748f2e62aa89a21a25caa715989397e915344b990a3269)) (k 4 6 0x9d335ba29d830f18327))))))
(br 83 (br 71 (k 7 15 0x3051b03599a8cd5c87389faa31cc98a720e633977272b25192a589fc7192a6a4965214a7f4c56d24a58a97274d48d8a93d0e68d976518dd3fa2535236424943053932b75fa2253112ac129632d91579ca2a7e88c9fb576dd7628e960f851a34fdb7836a8e7e36495ac6bb19a9ecfcff1f) (br 126 (k 6 13 0x236a916246a8cb92429d038a44b162a1a5c9b4364ca90929585553e9455f4ab4a63286b04304fa3897286a9450e4a97a9aa2a6a86925274bb19cc14348dcf6829ca4294a3edd) (br 96 (k 6 13 0x10f54c204572acef572aea58774bd46878b73b1315153b624fe434aa38894c5455a532193aa24f47d29632d924a54aaa6ea2a8cc0c4a537518815d951466071f) (k 7 13 0x365571fd3b43caba864ed030b16ca067f18a94a3a8cc7d46364465464fa4d033390d38ce44c91f8c92947e421294cb661b2f28643cbe274bb205126e90d2de0f9212c4fe87a242087f43d121fca928cc44ed0f9ba525ca1b155184ea243b846cc4b12f91f43d128aa8cba17c893743151581a766ca8cce28cd933451a25772835b53427a1f3138c9443498a8c716c925456071b)))) (k 7 12 0x9b162a38c18ad5c58a2a6906558932d92528a8da43d272158a3f51522a8cb143f6fe8da6cdd8181b546c53049c8a392983159d90358d4b4fc17d195c8ee4652f305122e4c14a8a5a7f393f5a2a316d505155da3e3e27e5f454891b436bf481892b04fd5da1e52b75b29f)))))
(br 91
(br 95 (br 81 (k 5 9 0x16353c8a98a8fcec4ec68c749f8aa3e4be52b914e4348d8aa3ecd15761d0fd3a369b) (br 77 (k 5 10 0xa12f410c5b0b6a78a98a304a794a3f0310347e2a60a2c49a0624d830f) (br 85 (k 5 6 0x3051548c4997a91c6c8a9830f05c9a31d8a98b03) (k 7 15 0x244b92790a6099a13c6f030b14891d41d72669fc122669b526b1a864c6062072756c863269358d4317266c0e2a49c4fae4cd919828b10350d22a794f0fe5f49a7623b1b58d0343849a07311f5159389314d0347d9a5b08a9828b8e99a206a5a2d726311548d166b)))) (br 102 (k 6 10 0x40c8ea328688ea3686b06624769a2361a9c4954362a83a6c9e8a9a4d6328eadd0d23ab89529e3edd) (br 87 (k 7 13 0xdd234c521aa11629b11f6e9828a91f22a8fd5e62485395bd1fa7d4c20e424a421d4d6243d8c20d8f49d579085da5a5e4852f2d74b12f50916833596b55d5358d0c49cb121c94c8702aba3f230c54393610ad126d62931424d98b03) (k 6 11 0x9348d030dd498c68190347ec647d6350d53a7a4e23e83a0cab97ad1a4ca340d0f1d15358c5feaf4348d1e207af374de58d0748e3e307af3750748e9e21a4f662c137503a29231bd0327e4e9b))))
(br 87
(br 90
(k 0 0 0x0)
(br 93
(br 131
(k 6 10 0x4851509fc1a8691a074f13747d23a7d8c498e60bfabaac93a1ac64be071d10e91b1686ade50d264653d55cc440d56cd)
(br 126
(br 82 (k 3 4 0x12123ea129cbf) (br 110 (k 4 9 0x4bcb158d594a4b925327273130d721) (br 96 (k 4 7 0xb115694a7a86afc90a84a7) (br 145 (k 6 12 0x173270d92b87e43c4c439564fa2455e2693a9e19068972815751e1f8ce51686271594854fa9aee5893e35099a187e3391e6d129486a64a6ee5893e51) (br 173 (k 4 8 0x5536464d6b55d6340d0e21d5689) (br 187 (k 3 4 0xa6d0c44a4d03) (br 68 (k 6 15 0x12f2c51db48661f89649956430d989a8a8ea9a5389ca1b3e44f0eaba4e81ebc6ca7ba12c286ad2b7ab29e9b28ca524bd4f9323e6ca7b85) (k 3 7 0x5667a9491a81154d9))))))))
(br 96 (k 7 15 0x24c41aa43358163d03a18cd6058f47ed62328154d1f4550daba6c22acd2c51f9291d4658111d98cf52947e269b826d265493dba33454b7441259568f0d92324f9089f2ae261bcab66a848a9514f4d9246b1c7d03928498e6571deb626c7310dab8723989e932ae26bf2864188b23cae8187e50c96a7) (k 7 11 0x49d0d21a50a34a90899fa73190aba1b072125286a329fa2a9194a2434d56c90cfca597a648ca422849b4ca142488d47e42224fe454dd0ab44a7a6e8c5cc5278ad5cd909b2a47f49c7d1e0fe909b2894553325))))
(br 81
(br 85 (k 4 5 0x3f5292b6c50e6d923abb98b15) (br 55 (k 5 10 0x434295154ea8a49513949724561a57053a4d835af6e4552940f364a6c7a714e73) (br 31 (k 3 5 0x49ca4d9454c5) (br 25 (k 5 7 0x4951f2528a98b5b22ab929c3f9b79fa0629e1e93) (br 19 (k 5 12 0x8f06c9fc8c979435cd1348c8ca1b4b61d7bdba062250d87a5693) (br 13 (k 5 10 0xb63f8dc1729d0f11260a2a5290f21a7e098c129515cda4657) (br 7 (k 5 11 0xb0a8a5ca52890d44318a6d304a5125a289a899155ca1b23) (k 7 15 0x22a60a6cfd3142748f514b94a512314da4a58252dac272a0a331f484d94f68a40d3f94a1b231fa49557435bf4688dc48cd1cd0397a3a5dd2f5052322a86d2d9f1314550d9fe4c3f5299fe1d7b13a989728ea1a8ad5c62a2b03db94b454fd9592929e1e93))))))))
(br 96 (k 6 14 0x2c5294547f29c4d91a3f8d92c51547b16be830c7ca7a291329c8994a1a931bc2b87e4f453ca4d9455267308c896468fe8111a734352647a2c8a9b294a26ab) (br 131 (k 5 11 0x23aaca624e9155c8a6869fa1733147a4c0e73f4291e21606ab) (br 126 (k 6 11 0x47d7247cd98994e26ce22ea2424d0344d6ccb91e4bc890da8f4985f4dcfc23d264f489c7d3655c8ca5) (br 56 (k 4 8 0x226939486b408e64d87322d1f25) (k 6 15 0x9322c54cb94a523a191348eae22e5e1292c51255a2a9b464a90e643a351e23c7e207232523797c9211e28c545f2988926c8b136458e643a3cbb25))))))))
(br 95
(br 81
(br 77 (br 55 (k 4 7 0x4745393f8f98b07176a514ec114e2b86e5f) (br 31 (k 4 8 0x4542c69595d131f2068faec2ba9cc5) (br 25 (k 5 12 0x9ea2a62a85730bb98283d8d6b6cd234fcaf1f2f53b) (k 7 15 0x4f51b315150ae609129e98a8aa85730454a53195c34a3a03b1ae61fa62a2a5729c7fc18929fb454a6471f12914a27c7cc64a647032d6bd4ec40d1f2f4ae47cc5434d22ae9dc1c348fe8797a438e86c81ae65ea7627)))) (br 102 (k 5 9 0x2833d20f191258fa8e8aae48a9155caaca3a3e9e9418e89dc7d3d90d1446a7254a431b22b0d) (k 7 13 0x24b2946d2123715434988aa2fa521769f9cd1a1ccbb4fa5e17673434d31317628a4a61eab87353e3686a4c5ea7681a3e9f14e629bcab48c7444c4eaf6524c53b4362a40d762753b8fa9429eada26a3d5d035d84e63a90a636325f4f27292a6290c4d3b8f889c7ccf8fdbba270312653af6521574ee869298c3456d8e9c46652946e3a2b9fe2ab9)))
(br 96 (br 85 (k 5 10 0x29d15176284935382a4fa52aee275724e45ac62c6ae8ddcc87cec949628ac0c93a26d9) (k 7 15 0x28a9d99a9306ca84b1498de319fc3fc9c1367e96c7f499426cc6c2c4a526e524a55b36637030b9c6d4b21a50c9d269d83f52729456062c5136c9cc031a36389fb1d3e8ea1d52266a9cb14989126d3e8b0932850347ca74d84990a94a068fa6e2611ea2a369b34881c6d0d5290d3f515364e623686a4c0de8faba3686a858f21aa529c498cb1f40d9abb)) (br 126 (k 7 12 0xa8a8e949391268fca68a2150324253af6b2b90715b4b991b2648eee4a521ad8bd40cd99f9572f50352c9c2e4d1314389a290d6ca894290da5122c71f23eadc0d1b838a152c7447cd95da9a9194a398d993a7e56d4d2960713) (br 131 (k 7 12 0x854dac210b1556c4299b1f175730304ec555b819b27316242a8e215213646ccc5271b2362e492c551931606ab23227c930fa8726d211ce3a28eb95851b9891b66855e3a66ae498a4a669b31b38aec364e6558aba4d1f365768f) (br 141 (k 6 15 0x4c50d48417292a162a45521ad94e49e5262dcc8a852973154750a90d5c2e50abd22a62c0c93a8ad91032f50a6c9743362aa2915989b236525948c54942162a9ecc4d10b4a15265da07294e63a71) (br 146 (k 7 15 0x8948c919135713f43ea65c91d94d0c2e529448bf2f1131cc93093ab9b23f8e6bb448cd2e5278a8bb91a3c94972176892531548d1e3f2464eccd8a85cd0ca9b32b0973574bcbe4924e1b3273353b8a9312fa46531b25ea3e2251517c399450a5d1139497224d1e224d94557671) (k 4 8 0x49c3f9175752d0f2273f0fe8923ea5)))))))
(br 131 (br 102 (k 4 8 0x2468f2ac6321c464ab51a46bd0c691c7d03) (br 92 (br 83 (k 0 0 0x0) (k 6 15 0x8a8dc4b26c5dc9baba4cab47c4792326cfe9f939505374c42b339495318e9624e525b384dc5531cf9fd3f1fb2f819411418eac52f485318fa1c90936478793f4b128d2f8190348e3e9f)) (k 6 14 0x27ca70a74be068fa1c47942690a348c93126bd24687478873f94e4f89f81a3e9b1366c9cc509ba1cd4ea5))) (br 71 (k 6 12 0x12c73226454dd4389628d9a39af427e872e626669471f08723626518e6d904c90a44c4d826e94e234449ba8aa6d425c889ae4918a69b8f9b29f) (br 67 (k 6 13 0x81cbc40e5ea30d9449bb2546c89946fd0470bca7254853749b8192f0294769bae42345512628eea38f9b29f) (k 7 14 0x60d5c81afe6757c3f2067f47c3fd0c6697247c96364e72f0ab449b240cd947d83252ae819b31b226529365c8fe8fbf40c6c110c894d8d939a26a31394d5194f5517e844c4cb926d154c98214aa129cc511b908d614e269b1f57a226fd136991693f536c103708d135ca8e0644d311137ea5e9291351ae4a5304409729b8f8c128db29f)))))))))))
  · exact (br 88
(br 91
(br 107
(br 148
(br 129 (k 6 12 0x5dc8c50f1a56abaa6cc4c14f4ae98a5cd64494c5a6ad251e622e54a315831d15d5664a68a3a2d3435753751e631529aae95d9e93a2bd0f51e6226260cf48d5750f4d64f01) (br 150 (k 5 12 0x49d2c6114abb0d8d3539aa9bac294bb0ab69bc54a9946345a69bc749ca470d) (br 178 (k 6 12 0x34cbb28c2a62a80a4243e1aaf10f49972868fc879345189d3da465490d274554c5265b21e90a2a4ae7258d272d6866911e28d262bc991d93a869dd1b) (br 185 (k 4 8 0x1a73958c498b6869474b12669c9c97c3d1b) (k 7 15 0x24f8324bc3296adecc87a8cc5b0695b4c5346d2350651d8c8ea9e93a62b1d0c5aa4e87ab64d2de456c6aeaa2a5a4e34d5326ca9a4ca38791d5352f90e04c194664d8b60d2b698dd28c9d262b5d36c6a9a47d52c64e55ba59639094356e4e54d4d87f1c908a9d355db19439392b50e3a98a47b93065ad254bd2b6996bb194f58cc7b7e97c9e8691eac52d6f90a1e98a479d)))))
(br 128 (k 7 12 0x14f139b7abc9310d5bd5eaeacabb0b2cc672ae9bad313b699635bd5e5dc549b94d9aa6260851dbe5e92c3c23ec24e8cd5ca1b270a78f6416a44790250cf5612fc9bb28a134c9bb9c6c614d14f66e494a9b7ac21068f27cbf8d93a4c97303) (br 144 (k 7 10 0x1694e45d863b7a3c3ca724ca74578fe5952d5d84ccf5a75325e544c5ac93259673370831ad5ea5926878509271522a50abd0f5182754257a771569ae4b28a120d8a69936302b99659c932a12a669cb67b1b) (br 104 (k 6 14 0x141272349525ca942f739a3c1d5b4c447973510bb51e72545a628e52a7b39a5a4e8da1f0d081a76495bc48e5a81c6c8f434868e67246cd221a669fc8e99aa323a4a9b57246d0d54a1f15) (br 152 (k 7 11 0x4eac228d0343d73512a6272a140e366ecf45eda68193796d1c49d5d4b420d0796c6d399e90f49d654b6a2a3c3426aa6c0c41eb32da8a764ee8f2514353e36b093b436b25849d4351b4dd524ad3b23ab2a6f4314281c6d255c903159caa4b691a65da077b2b2b2a3a92a8e7315) (k 6 10 0x1263590620f3e7f23ab29654d51d8aa9a52a46a32063036d555615062a92da454d374ee4a8d8a0c965a147398a89dce61ac1))))))
(br 95
(k 7 14 0x2e54b46c5f1729311f4ba6c41d4d438b94a501c5883a3eb9b1851d1f5ca5c47d7315a791b2750d4a52510d1b50e2848524e9e455014a4beb998887a4247cdab99d947252a3a4a90cc4974564e1b44317c5c9ec80a43690f69741d2212d4ed038acc4d113a5ca5a34c845caa64ea367ed1c4ec7b5c93b1f2068fca54ad33048792310c531ac7b9390f22c974d881a3f29485014891d24676c5)
(br 93
(br 102 (k 5 11 0x9312e3b91a49946d110149521429268fa5a81ab48f9032c92d47c6d3ca6c47a3a86a4a4d98299) (k 7 15 0x2523ba1a4e89d4349950abc4355e1a479265431d15f27106238ee8721a93ab42428f2050d0d32913986a5280a43595792915f0d989294dd0d2524c952af21a8da52ac852548dc4111e2055e5526e4554394a36698e91d4c52713f1b13f0d23a252dd05d0398a3d36d11371250d57a3a21aaf93b0426293a849528d4ac7))
(br 77
(k 0 0 0x0)
(br 105
(br 92
(br 128 (k 5 11 0x5652133420c992be7290a3681a5d27103568756693a9ac541ec6514ebe24ead435064355f31) (br 148 (k 6 15 0x53d27098dc69e4749920d0ec5a4e931ba8aac63763a93a62af2c6568a6b0b793f52134426a9457926dd2c2a6c569eaaa1b2d40c3769ea6ac692a631f) (br 163 (k 6 12 0x9d90e2df1d47d3ba78bc9bb4f4dd1f96a4f3929e37a1e8f94f47d2b55e5b411918e96f40d1583a56afa4f3115731d279cc9453e72fd) (br 143 (k 6 14 0xa8a9b634df229da5f390dd9cd2d03282505559cac2a6c549ca772514d4ec68c7672fd0cdb19612c3c369cc754e9e6ad5e52d634e67721) (br 178 (k 5 10 0xb0aab213f50d0cea15892b56146e624ecaf9ca4315) (k 7 15 0x7f28d0f48496a07bf1a2909faaa8fd48483c341db12a6d8426d4d27511268a9ac839218aeac2767f40e2aa720e2069dce53148496a1e579ac81a9e2b9711529d2f98a438d20e988b1ce52127681d058927681cd62ab8e0c7ea4ab488b49d0d989071ed3149e43790fd83a4ab48b1a77398a868c758953525554acc56636f))))))
(br 72 (k 3 4 0xad4350114e95) (br 102 (k 5 8 0x2433743480c6c4b916529264cab48d93246c9956b744c61aa7) (br 87 (k 7 15 0xc95224ca4498818ea4e2985492e43152931fd061243b19480a04c7358993bb4424d8929f6b50c87cbd274c4fd9496d4c53a24e98ca51586847492b4a9a4ba628a90280ca494932c723f3768a54435212433126f1f263511a315405279c939124694952140515ac932a1) (k 7 12 0x28f31345150d6dd25ea7139988f2aca4e548791a581344a927b39869fa45527566424b50347e52a512d16d0324d1f688ee4a4a543494ab2349524a53731d0ed14a83fce463a3686cc498a2a1fc3fcc50fa3a1c13f392667aa8c85424ed272368692d94a1c94c854f1d)))))
(br 81 (k 6 12 0x2bc3591d26507968369ac5f4287908c489024591c7b1ae3e0d66f57ae41d437a15728311f4ed724888fab68306c459ad5e2659ac505f07c3f106359bd0f10635c7d7210d1f1ad5ea1) (k 7 15 0x22caf47c2148f8fe37a2d724798a23da26305b9d95f4307f4ecaf47cf6218a62b4d12d88b23cd1314c723284284d2404d19ca524a58a16396e3c2310a07847572ae11a8435ac698abc62ab73b07692c7d724b53b29e20a56a109523c863f8d656529496b6af938a116f65ea28aa52ada3eb92b7438e91d4ecae91a4785eaf0da4b9ac1b55e37e5d1f43921404ad15e96a768fae52283)))))))
(br 105 (br 108 (k 6 13 0x147acaa224d47a0c95654f5350a0ae4dd226639ae4fab471929473115935d2f5064b2d0b9374af35d1392ca424aa35ca7a6e93235d5b151722e49141c9f56a82fd) (br 128 (k 6 13 0xee43a6cc725c9f24c09732a83255c98a2e686850cd8d9c46b972498d792a6446d7243d1b21d3650a8c4886f5c9368794f49d136393ead092a6a290f451285729da26fd) (br 152 (k 6 10 0x11524a51ce22ec1c4951b5f9064484893a49c952f46d728512790976a3a7a44cd79484bae49b8aab44957225d0f31d4226c775693ea3) (k 7 14 0x2e58915aaa9ba92c54bb20f7917214d2f9da2666c7c4c9ae44cf41aeb92452744d5a8da5e46d794f4dd8e8dd23656b5c40e9a6ec75139281ea5ab92b525475fb290b2a2ab9226c2a99599b985454893f4ad27f2524b5594d448aa3e9e9271768fb074f1749351e5341)))) (br 95 (k 6 11 0x17243e53251363dc6cad41c51d5b47e46898d649493a3a89bf4e63f556c722a24f1b4bd075c86d2b4949c5072a64a24a94ae5fad92364d8fd2b6523f5132b602c5) (br 107 (br 128 (k 6 11 0x52d2143c0d29b49c8d479525cc945d94d51d2392a644d94e6397642956234c53dc6c31289265294d89b2ec939389946952c1) (k 7 14 0xe254a77254b4a8a8e2255920ea98acc4388aab9172388b08ca83932a91519ab127192b64638c58da9a375824acad21e4e9595a9229b1228d2623898248aa4c592ca421e5aaa579989724c88dcc5252e4c594c7463c418a689cd46b0f6d9aa67348cbb1326c97294a4ce21139a8ba409ed2324caa2473d20e89265594546e93256ca5362bd8b21)) (k 7 13 0x99504a10c14955e26e4091ec125d3643a3656a0edd15e4fb64262af44a025599a48c404aa3f4d31304793a2646a455a15b2155d1546d072429493b4d62a7115996a4a546428e8790f51d4b5259482944c3d14602fd2b62475b3dc9d722e5514951d5050149c90a7693a3aa0bf48d5091d4ec7e8d3132bc92a361ee0e0f2fd46d2594ae494d044ad4f5ca4e89c058ac7)))))
(br 85
(br 91
(br 99 (k 6 13 0x1fda251a64c1142284af68851abc9b60b142149932d8a5eca426ca12f4cb218cd178a133466946bd32e8e3358a20c79344d62bcff0109b3157a51901509329d13268942bb) (br 101 (br 129 (k 3 5 0x101274c551ca7) (k 7 15 0xd62fd3c49a464552318c8350e9f271bc46c432f85ea1823a9a4629aae14f8db469310d43978de47a5c27450b1422b93b7aae6b16fd5b0eabd6e4655dc35ed97a1aa6af0436884365d478093a6294e09f151b497499070f)) (br 107 (k 7 15 0x22d0f2bca321c042bc7780ca42bd1b49d0f21b142a6b69d15e9193ab78bc87851a152743caf2f60248e2a404a94e9ac51a4f4704aa426690d875ed5e45946287151b55387a4c20c9333a3618c9324516a705792a27c84a350a524b51954891af4932bca11e4998086f2a72d24c4aabda2bb) (k 7 13 0x93ac69bb441326b175210994a4866ea55a2af15ebd1ba404d13055ec50af6897a15a46b45ba54a1c15e49a069931a6ea548d6897a11a5e9f48f16546a3add29d822f602cd12aa51398a9524e98b5d55f80851a0715405a2305012848726d8abf))))
(br 99 (k 7 13 0xcb18b1b09b4494a5797e46626fd28c6e996568bf28cad8c8b9c6cad4da4452a263164a18ad7235272963635caf295137e946d941c2eca78ca623f602a1080a25153642053652a9e421fb01364a7898d93c946c1) (br 107 (k 7 12 0x5da1f194c421e8b24caf94a2a62ae48c889b2cfd94aa45c95226c8d314a98d8a946c9b47973236879775320c9311b90d0c5da33137e84f53d2f23c9f0de39c6d0f65c04459764c5354b529495218d82d49f92aa54d46c8d478c52351956887079a1ae6a9cbc9fafc9fc4dfad9) (br 93 (k 5 11 0x2949f2bc5690215e3ea3582508aa54a0edd20250b14cd) (br 87 (k 3 5 0x405fa51b64cd) (k 7 15 0x26c69234a98d9470129c464a912230a02fd5c8a39d8734ed0e23c7e95a732064f9388b40e26d93142a5128793e27d822e4a1305218a93a1a11b42b8c851cfc8f43dfa1042b2755246a5c46a1c274a944e4e8786b81afc98a7693a269f80824e87a37214bca34bae44045f4bc4c77049a269728d7250a1d8a44ccd2327eb0460a854ecb))))))
(br 82
(br 91
(br 128 (br 99 (k 6 14 0x1454c4cd13257d0d63116a988a4f8f64da3e3349a4e8fe5dc8c5d9428f8791accd348a147e823d8a147d3e631364e976a3) (br 95 (k 5 7 0x18ccb12f2315b65a3e538ff0319aba90d235a2a3) (br 93 (k 6 12 0x1fc9f15e2a7211e431a1d9625f2121ca35ea042bc9f65c344c8fa5393651a7447d025097add3044e5028693a204d23ca32cd) (k 7 12 0x8dd0c4a99a2987b2dc0d230531ee063ba765098c6b086484951e4fe03a8ca46af2f4429a31b358414654e8311e4ea6c266764a49d57a06a313a43d214bd32af8cd5785793f2711e46abe4fc6e4646ea623c9d21c43cbc4e9727913a53b360608b47833aa50243c675ca3e6b054ab28f204d64393506cb)))) (br 104 (k 7 14 0x13d2fe3aaba8a66a42d30b9335a7031a681a8c4353d1f6822e469485291e8a250863a524c8d25cb4c6997ea31464aa0cfe0a320d1b2498e7f0fe98ae4a91a42fcff2926939264b94a4a9094cb4a12bd1f6998e7f358512849ca4234a52549fcc315) (br 96 (k 5 9 0x27a2bc8b28cfe3090326c8aa0d4e464a146d0d5db5cc7) (br 92 (k 7 11 0x8ea324ed3990b4cc70d75e8bf10d9681890b4c90b1cdd8f92128cbf35cddad9294c68e9d13a48531698d35f890a75ae285314849d638b0a8d3113b69c842431d1eda651afcc73fc545652947d4b4852f6997a47c635f9baa7) (k 7 15 0x2d4850d72f67a6e9a6bb136c723c578ad6997e658bb63c546e98e47c7c5f99a2842bd2721d02cb35ccd0659e49550946c75d8d347cbb2f4bf35ccd23d4e32c8f1f4a74ec6429e324ea2a9125f2908ca1a3eb2c8ca1a3eb4cd73753a4650d21a3eb4c7eb7494a36955da2aa9)))))
(br 108
(k 6 13 0x831ad1340c931fa8b24e3f6069f06f4bdae6ea3e4bd1f5392e4faec3f5ae6eabca32364ca4e41e3244dfa3f47d23d46c704f95e8344d5a4c5193e91228697a5cc735cfd5c84f926ad4bc7d46dbad3)
(br 128 (br 99 (k 5 8 0x50c9aa321ce4ecb17250e4e6ba26fd1fa9395b2ec9f91c6c89b04389224c982a3) (br 95 (k 5 11 0x282348f7272a4e649d193f4a94b9132d946cb2064da36d7) (br 107 (k 6 14 0x49f06b9aa689cbd7515f6105d97a2666d0d4d26c4a536548cd93c6c8ca829a919ceadac2bf48d91ec1) (k 6 15 0x97a825191f2b8f627490942b946d3e23254a5cde27cee49cfd27c714389722ca14785c91e5d28e1e24c9aa53134ed3153b2c53b34af)))) (br 96 (k 5 11 0x45936465273f596a72363ca4ca32bc4f91b205aebb0cb2ee32cd11353946c7) (br 84 (k 5 12 0x13a40a25966693619729265076b8cb5dc645f9ba6bae515282fd) (br 92 (k 6 15 0xc7214dd18ebf35c5f90ed3121464fd4a52e4f91e484fd4a57e6e9ae931a663a3a7e8aac86529d1311031994929204a17ed1c1cd13639aea71ae65865d56422fc6b1e52128e6315) (k 6 15 0x99224bb0d34cc7c47ec219b1f2d6a1a6b3d908c754d4341c4fa5ebb25e56cf46997e5d8a72ed8e66c7d43191474f6335923e47c8f9273d1d438a7633411429113256c5447cbb2b6328acc4a092329)))))))
(br 79
(br 94
(br 108
(br 93 (k 2 2 0x29ca3) (br 105 (k 5 10 0x1fac1b564bc79b792550d1b3f68e27526d71476ba4e495ba870ad3f4a32b926af15f1f) (k 7 15 0x1419da62315195f52390ab2b912141a7ab9a8648a47270ac8de9ab1d060f283a1a4631d23939231fa7b39835d2c870f73d0dc738187350c9aa0c358f243c0d161cc8b49b5c1cd2390935464c59e8ad3f50e2e54620c90a4daeaf02f29d1f39a4620eb90e6d74981e55a83951405fa47ae449b5d160972babe83ae546bf)))
(br 96 (k 6 15 0x90a6c20ca3a2d1246d031ec5b26cac896a3a2d4e8a87324e8b49b5c24d156babc24daeb705d48d12284ea106891d51f898f20992e9cd1d1e447c4d4ec728c8aa3e4985751d1529c936b976cb) (br 128 (br 107 (k 6 12 0x2ecf51321d2117254933251724cd3490a27431325487b3590e5f8d390a471b0d65fadc29d35227475ac57a4e7e123295069afd24e9fa372f) (br 92 (k 6 14 0x21f2746444942fd2449d2a49890639a463f49b4391956e26c715249a8ca71faaf0a363adc5190344c5724ca365afc233214bc8744d96195195194e5796ec5) (br 87 (k 2 2 0x374c5) (k 6 15 0x8334c8d8ae32d3a4796e6e9a663a44730d3439f45194e5f97609d81a447d65903465fa3765f1318e6e869bf6269b046b2cd326e522449b44953311134e8e73b)))) (br 144 (br 92 (k 7 15 0x584891123ab1d1f24e4dc548ca9c6394eb72bc17526a189722d0689a4620d3550d1348d8e0fa97455465391b43c4ba2a83a46c75b95ec516edd22a63a3e53afc45512498c746d4e24c5531d1b2bd8ad7) (k 5 11 0x1ae4eb151f22a49976539ba21d9622d2326d19628c56ba8450a4529)) (k 7 13 0x8798e6e8932dd47150af288c734cd738865aed1f3154218a9d1cc93488d73155247c489425395e5b9aec55cc64224e2488898ca4eb2c3f51291a2ad7122c53755225c7ea251522ac729c6394eb72bc7e88923a2ba4d96bf1133da463f5128a8c7538af49b5c328a9a0922c53757329)))))
(br 142 (k 7 13 0x8cb14dd2452904ba626eca5264e4a12662a4a461465394550725d8a41c57b749b5db44659766995e6e9aea9081ca51926d8a8f94e0a340d2794a4c7f11f150b63fa9dae1375358d4318d0328d7647ca31fd8ec118a3159628d2d40ccb8a8c54e94e8f9362547f2751f28c65d658e197152751f29d7eb9) (br 148 (k 7 13 0x206659a2639a72708aa54b52b5a2488d12d4dd4c8bb34d5214c7712ac760abc49d769897e9b05fc543f95edd549329086d8c849abca5a8d1b18a8a8c24985b53c0d822bd2d68b5c28d5e49a0625d234553165851abccb47d8e1049357c6d29d7eb9) (br 76 (k 5 10 0x1ad1f65ae4a32bc8fa6c3585e3f93a53b5c28d5e6bb4c34d5ebb) (k 7 15 0x304a91a2809bad71a2549f46293a54a446295a6e8bb68a029b1266598a53a02b90d10a5018c8d1548f24bc7928cc72fd721e46293a53a02b91ae57aa45a26caf15d3762a808dd28d8a4e94eb9228a91e462a024eae4a22448095e68aa462a02b92e84eabc9b35c8aa3e62ae4d335091484c1b48d135d279c91f405724047924268a6280ae66b4d0c16b8d14d891304a95789cb0521244d11e69a8d)))))
(br 76
(br 91
(br 107 (k 7 14 0x1214a49d29cb90a326c8640c6320ca35d85e28c8b2ed293f92f17286d95292f60220c6328c9b538479e4a149b04279192b4fe58d27579651468d54ebe50d4d24286c6c90a3363a7c8c07f4993aa99494215e93608a2aa6a0cf434a5487a1d2f80b7453e36818af1fc91a3c23e42549a31b4357621abb4985d8cb50e7b192e53b07) (br 105 (k 7 14 0x2e45db4453e5e3fa4e578518c235ae4cd2be3e252b94e8832b4a15da0297063b455e9d8d166d2154c5692d68ac341141a79a2455c863a365cb44485725792b292f4a98e8ad4ac1d5729bb451b2a59b151fa2e6524548aa4f293f5a20d6af1e53d80b7454887689224659a0fe30c549327443a9d7307) (br 93 (k 7 14 0x81b44a7314cb4bc12e8723f1508f4350f07689520e23ea5c431b5698c850d3d2760c740dec522ad18ea6c1ac819269712681c5481c1cab93da2a4f23689520ca95405825eabc8ea1a46c8aab61a92e60a0eacaa31d0c1a0a5e8ec35a226cc512632d8e24a6e8db464223c5ea6a4ea1b2321b0730632cd) (br 101 (k 6 12 0x49ca78ca5240e0268a1c80a3a549a29109713cc740d0e25d2718a80c6d1f23e4eb1d0f9092a1268fa06971b65eb911f24ca78c823f2146526975c849c55a2cd0949ad3a4a50107721a7686a9a06af) (k 7 15 0x3442845b2f4865bc21abe5f41916c511d2158b291273348b62d6c26d8a9494621d1c68890ae44d94b51c748cb358b1f0b9464c162860b15069498447e424a8ea518831d541938a357c045c91f24434ae5067f1469d)))))
(br 105
(k 7 15 0x2e4d913f12637c84a7a7651c7c94a428fcbd7223eb92a501365221773f53c1fb3580a531f4be26143194863a2e59a9743c2529ba26d946501568486528941c25e529d4547ea4b015c9baaf1426c90136480a269a11243a4c49abc57aee7e464b93660e365016eb5c43d3f2bcae60c5e3647b0bede10e51a270136519a39134763ec7)
(br 101
(br 128 (k 6 10 0x9723cc70f64990343b5c47a453b28c8c93a9aa52485ae63c4c49c7b4b926518de0f6c5439ae126552251eb9) (br 96 (k 4 8 0x90a32a747d151848caec3363289) (k 7 15 0x2ec8d47cc50e2242cd21c9fb5d4e35d1d44c4793acd1cd7635d1347469629224763f1945435d1d336334107123d1213a596428ea829724251a3a89b1c49b5d8a8aae462912388a38aa4a1ae28d72815854113a918c8891614ba1e6bb164329122669aea9)))
(br 99 (br 67 (k 5 10 0x2424e9762ee32809b32528c5087b62a3e20c731ed124e9766cbf4809b31b) (br 61 (k 5 9 0x9d364c50e6a714e3347c4057262936a318279232cd) (br 37 (k 4 8 0x106b189e3995c13cdf131e4cd) (br 31 (k 4 5 0x971ccbb28c6c946335766f) (br 25 (k 5 9 0x4d99a51c3d3f1132783f1f1465f146af116298b63995e518a3539766f) (k 7 15 0x1ae8ea0c9b10c4f1e4cd28d132961cc9e50e263c99a2bcbbaca8e1cd132ec8337d4c3151f8c9215c89da0837a9d15609b33b039936b9908a3609b215e572eca380dac459465dc8c26cbb90886278f2669468985cc84c13648994701b59192e541304d99d9472ee4627)))))) (k 7 15 0x24e9194eaf14f131134752ec508f27632cd1826e90e2246099a730f23599a673d9032da73498378970141c389fa3351a7b1233286541cd64f451114ba6e99a935787ec04c10938094e62c8445a1ccd4d8d956c1268980d3450a324992f50d1b4486d46ca33f0818f26fa99022ea8e336d614d0344c9649b045048d37927231826cc1d76d7)))))
(br 94
(br 108
(br 93 (k 7 12 0xde4987ea9d0e2a98f13226629a47320e19443916a19cc570e620e52930a921d262ea3d5a1cc89a1c4b1bd4e2b50762abc21d2156823d5a5d21c79499253f483a1c4b10e935486f2344b25e875396ad7) (br 107 (k 7 15 0x22c3993a43d1693097a42b94a52624d3ad315a5f91ea92d417481225232748b0830bd6f1ace22aa3cada34f609d218467b116530c3535bc6b1ccd32b88ca032f22b430ad3895262c9490a2b0717e89bf42eb0526af11e2b88723c44d0a8b4e88b21c8f56b1ca9a068991a43879224908f27344c89c0d3d62c873d91b23244bf445b05064bc819171311f210e6819166b1167921d26a7) (br 105 (k 7 15 0x11b31c872a49d3744852f29e97a3ea32a49d4ba1e07347c6b3da5c83a4c9d2a4b1a76a7a8d7e25c8120c8b2248723251a4490a758eb90c5a5262a5d0f1dc8331d5b271fa4c4775190e639bb132628a892a5f831225191b9722697dbcb78bd1f16b4fd723989194a4d5a28b21455594c60e226971cdfaaf) (br 87 (k 7 15 0xc53d93a46c844e91f3d0ba46902918e611aa73787ea344c3592c5195c519fa872528a97360d5344e5e26aa0a42ad4a515a18398a68985492e479cd1315a467b24cc59292349d1309e4ba4c879267309e5492e8b7e87b1bc90c8c92a2a7ea4e0e09ea8a5b19404fd52c7345546bf) (br 83 (k 5 10 0xc71211e506458e615d411ed468983793aa32be83a4c39a26519268b5fae41ece645a2687) (k 7 15 0x10645a8691ae5130874857248e4e89ab447a7645a261234598e7b1bc4391f549cc6b15d7222d130a93da0eb915d2e24447c4c8392e2bae5265a8b94ed2744d3abf20263a0e4b9064791548c8a89e399ec4987b454aebf0de3f57f070fd2a57e971268f5c88dae50e21c314f657cc5499312bafe26a3))))))
(br 128
(br 99
(br 61 (k 6 12 0x1273342fd7244a4e66d6c3d15a4e9365799a530891a64e668938a4515ce749095b48e4e578a71c48966c643f53a4f4cd1ad4e57b5c98946c1) (k 7 15 0xad15e6f12c710e256a84c11ae98a26668cb2b419a26fd4383310d4c2bc875689728c9d658c51be3650c22497c4af2accd51924e8cca5fa608c1259a45a49112cd29486947cd756d7248e334112989913a197719a6bd4e4a8d841a84b5274a7658bf137592bd272b293a5c9aa3e93a33137e99b60d6b5185d44ca36095c26321b28ba2e4d69e946cd9272e6824a4b9a999ab7))
(br 107
(br 96 (k 5 10 0xb70de348f69196f211272351234a3254b343e90a106a74495248975130ba4799a93) (k 7 13 0x1c5190ac50a34a906d1467e146622a5592e62a2ee461728f3dc942ec872fca722c83478299068f2b8a12e4bf3dc6c8aa462e69ab088334d2353cbf43e364868646e5eb708151c8f4e90e275265d89d5b96a464895389d3352f52d1324d52cb1591a4b9284a914251172509b67e17335123295069a16b5908d20972274d248ca42e67e10491285595569b3525e9fc6512fd))
(br 105 (br 91 (k 4 7 0x316afae527172cd07b5cabcdd) (br 87 (k 5 9 0x45448952b79729baaead26a46541a7a7689bf42e529c4a8325) (k 7 15 0x172bf26e8f88d9a48d94d195f9ec279133363e1ed6328c9b4ec8db35135f95c4b9fa518f65f29e67146499362e481334a32a49d4b9bc5f9dc51c6b2ee7e2f8cb3788513a2b92e4996acb172fd5fa1c4d9164990f0f))) (br 95 (k 6 10 0x2b2fd2dca917243cc45ccec51d0e539292e52646c8791a0727152485315ca531313a42972a68b95b9462ae87d4d595364a2244ad2f5ba4eb92a636cd09340e4e9da26c5) (br 91 (k 5 9 0x57b74cd12345531489529d9212072f5c8a924ca19269729d9acb) (br 87 (k 3 4 0x12511360b74cd) (k 6 15 0x47a44498de5365e4a6265f53549d19274a190ae454b352e1fa62ae4912048da4ea1262b543b2c62a6c03691a269d9269721d96a323224c3d8ae4fe5e3e90f1308d2a6a64ea36cd6598a6e972a7)))))))
(br 96
(br 99 (k 5 11 0x8cc84ba47546898f21f89637a9c106a72e8f2899211e4de89) (k 7 14 0x12790abc12e47ca49390a6c57c4c12f194da0e1466f1754ecd0fd2a67b538408962e8dea74182b6532151ccd4d84a6327e974793354749894c862a29c9b2854717454d23176423c9196698354e5e6f24a485baad94e8992c978ba668f2935db5c48536242284f22eaec81a9c3ca4dae1763a94f1966adc3352e8a9768388cc4c54d458cb354e09637a9c5091a56952bb21e5d8734554256a4daecb))
(br 84 (k 7 12 0x11d19a51c54a71126288dad361505ba9884bb269fb4c5ba1edd23a2dd7289b2c43cc56eb5e4a2f65b1969143ca38a82457293b2c58512d77eca42b4a317307176b76993f13a62ae462a459610f3f2dc9ea5e56cc492c8c5d98b076b8a76745d47d9b19) (br 92 (br 148 (br 101 (k 6 12 0x5f8d71d1218e8f697b144750e498ae24541a5ace97a265548ed851b90a746390e08746522c54ba8c4b88349946ad) (k 7 13 0x4e926a309d4ba42fd12e45926ad46d0f09743dfa8da1c066918f6a3a19218d9511844e98b217e8a9d664a89b1c29a8aa62d34e88ea5c7b455260ead36e9215658a53adc2754656a367e8970f693127150a34962a7525e8d8f68969afc274835b91e274b723d2646cfd2dd4e29cd31a648a4d5ad7)) (br 140 (k 7 12 0xc741cb735c28d2352c49cfd031d4896589fbf42752e98cbc448eb071217eabcb7698909fa9d20ea763c7c24aa110e90a8d2e50d23242fd2472541d8e41d135395e49d0f40d070f683b1d235b88fcfc872bc8fadea3c1da648daec5) (br 144 (k 7 15 0x929a6a308ab1d460f6a34b93653c6f43ccb5b95e455a66bb148a95a89083a5d464d95e41d235b9ae28c83adc9b2bcc5374d335e2a93342494d2a083962a746b8d78a96e5fa9c1eab6a2b422fa5bd155ba994556d6522aee56c5ba6b453d831502d39787126c9d2dc75348a695b452aab4af34f4ee831f) (k 5 9 0x28232cc79a8d331e3b1f10f32c9b34c4eb1d7e1d49d26aa1ab2cb34d465559d4959b15)))) (br 152 (k 6 11 0xbb454e27908a9a5764994f591a61c91b4da2489a5e5d8b741c63cf46598e6996e97c7c91a0e36aece22ecc75846a2ed5b19) (k 7 15 0x314a72ed1f33712891224488e99a89c4de444d6521c9b62aa223b614962b5904d99abbb49123363e375258aab26924234cb7928c738832c724691d1b50738aa2cd19a46b1cb735d4e44c83b5c6bb2cd3335764749b10f1320e91b5c63a458a196979fa38c743890790a5ea8b363f190cd5da3e35d1d3cab249c83c74d728697b363341)))))))
(br 142
(br 92
(br 46
(br 98 (k 4 5 0x41cdd10a57a3ec720ecb) (br 83 (k 4 7 0x1b55b1a7071ecc1374d7) (k 6 15 0x4892ad331c465316999612ed356d311a6dd344c12fc505211c490a147d2a52e98b2e5234cc1334cba88dd47e8e9326ca6a622069734cbf35cc71b465cc6529d)))
(br 52 (k 6 11 0x4599ad331c4e5194c5a6658dd344c12fccb949369318e1c6529899a90a7423ab665a3e35ccb49921334c253cd14ac9b358c1344cd31cfe485294c53b1508f99ac79c99694a32c5) (br 34 (k 5 13 0x98b4ccb0ce19666cc539344cfc84ea1524d9d4c231cd332cd735c549d23ea714147d1963996c5) (br 28 (k 6 13 0x6583289a3e9a297304dd94a4c459293457b49c544b9224a93650b1462a9c2c315304dd948329bacd14f594be6241d31306324555159447274a74a64226da275) (br 22 (k 6 14 0x31c0fa68a5cc1376529312169982689ba6b98f15115699155f9826ea9c969ba50a32c5042a06a326caf32e2aa38794653a5094e1ba8ab4ccb31e3e4e51932d8a75) (br 16 (k 6 14 0x284a31822fccb8a8d721e54942cb334ddada4c1d62b470bf304d1334c78a9fc60a6234c4bb2d2631cff1f1a66e99a609071ecc15fa9c518a36389745596c523eb8a6290a529d) (br 10 (k 6 11 0x68a6290c548aa4293274a7314244d15a4f618491345218a982989bb2913a5398b711a6638609bb29499674849090a933744c672609bacd8a8972849b628dd304c52fd4e81) (k 7 15 0xbf31c535a6658659ec439a6688fa97304dd94a4c34d266e9a21a7395359a6088b0ca2fa4c6b5f98f1512f485a641d7e609baa7083638a0a5ca14650765b1424268a534f644949314a64268d94485a628d8f3911c50b2e2a4a53a4a494afd4e1413460e3da2a6eb4ccb31e3e4852924294b1d1932d8a75))))))))
(br 104 (br 98 (k 6 11 0x11b31cbf0af40886c64a11e52124895234a118c9b28d8ec109b2ed02868913294328d8e4346531d1a9709328e721e6b234a330704954502948d315) (br 138 (k 6 12 0x4098230926504493a8f2951a4194dd32d654b52b29252910248f339408d2a1131585398da522ec6124d1ea9) (k 7 15 0x66b4ca928ca99526591e25c9b28c48b4c54a62d712e54b2e52931ae57838982391babc9244090e4dc6479129565ba839a44a43957936bcab237507349752a1e5196694340c9328c8735c4098e479ba9b468494647912e469266928c9b35d6a2346923e9b0d2af5084990e46b7447b0552bb))) (k 7 15 0x13d1a5515644f5768ab74204f24567246b146994e5d9ae6384e9028698f0725d8b1911f23d36248811d6522050d8c86ea6ca128cd24a4694655e1a5196684b50394a728cb1457a5a8194650aec47a1a40a9c94c55ae122538c6458d2811028da6ccd2530d23c4da2ad75f857a3294ab290b147f63b0429d9620e9d29da65d9ae32cbf454bb196dd071205316ea2ad794840d7653a2ad72bcbf33582a9)))
(br 148
(br 70
(k 6 10 0x13134cd73745d89b24c3794697abdae262af49c57b5dba15ec54c4611fd8ec10831830332d2d6b8d748820c936b9a665a548757aa425ca921e4e4d881c050d4b5aed1)
(br 58
(br 61 (k 5 11 0x18a5f9a665ae4dd1454c5729d2d42bdae63b04989aed1196609a6a9) (br 151 (k 4 7 0x12d6b9a2c128a97172dd182689bb31) (k 7 15 0x1315cc98b2d0347d2d0c734cdd26d726296a0b96ea1b89688d3548af6092d47c65a5a8fc8c699064b25a65a3e63df8639a66e936b9314a92d4a6aea8db4457b075a691825ca8a98890ae501374c52d46ea9ad1304d36529eb1a8a6ba6353)))
(br 46
(br 52 (k 6 12 0x163564485772735cb51fcc50d11fd5e375aea9244689ba6ba8a98c046b922c10fe20d8b1a260abd26262d31a6bf0f698b2cc74e98ab9) (k 7 13 0x196d74c457936b1a4e40cdd32dae2fd3d988ad274912a4d1438d74c48fc8c98d4c1f412622e5275153118a68a1c6283e83890cb6b95e0c74b484870da2bc660fa0d942e5012a68a14eb9245012a541938bf4f6622bc57d96b27b172344c14895e3747b604af32daf2f))
(br 40
(k 7 15 0x4c4d71ba4b90d988c13469b2f4d42bcd797d949892735d31152608c732d72196b907d946741081ae64e484a35784eabc771470332dae7b126243274c5154a96a629ae23e5f9966e98e9d0dd31d3a7f315723c92735cc52b6a6a4698ae60225ad71a2af0feb954982314a93052269)
(br 28
(br 52 (k 7 14 0x48d3c9b115a7ae44e9224dd1490a5f2717f3121a9692ddf890ae479122a9304d1d686598ab924501344c1978b48a890a74c55c922344b980849b5c8531cbb60d343068a5c94f6054549c92ae6822e54549d5935f7e2e75a49c60b5e5f7d056b4cbf32cd7374c55c8f25a95250d2f5d54d6898365) (k 6 11 0x1312634d0b935e9e2e64e4868a989012fd314f521a6d046b95e9899560490ae5454c45ca620fa0d94242b9a28c12e4a95064e4f6622bc57d9457df54dac9ec93952608cb5c95e2fc5f262af32daf2f))
(br 22 (k 7 14 0x15f27515311824d9225cd2d53dae404d13064e3449d2a68a40d1f989a4565315c8c7609a254901374952ec98a74c52d46597ea918e62b04374b5a68a32fe86d134d946898240ccb12db1a9e696b85f996314d35914390937ac97f4f5c93d98d4c49d45689524898234cc532cc15c8919886eabccb4b5af2f) (br 16 (k 7 14 0x5cd05311ae98d4c5c9af2f060cbc95484a357898b05012e53615e62ae4d12a50e1bac51b6b3651a2609224d88ad3d725752da28c14be4e4bcbf988456be6e98ab92d46baa486a5e62996d1176c1b28a918ab915260c9d451833118b374c55c982304cb5d5a365d69a434a8a93972172609a269b294b28d2128ab929e96b02a2b5c8a98327a095b374c197df44855eba98a13a6e98ab92d4a9346cb35) (br 52 (br 96 (k 3 4 0x126d731cbb) (br 84 (k 5 9 0x34ccb2fc9135c32c8734d5e455af651a25cac6ac9222fe4e375156bdf44b9ba8a8f735) (br 72 (k 3 3 0x314628fed1) (k 6 15 0x3e93134cc735cdd4e9318a86e92eaf454833585693a45b4cd731cfe20cbf35cdd1baaf49ae428cacb1ccb5ca32c52d44999524c7d4aac6ac849abe8a989462ed1b24d366b851a4d015c8d75a98ad1)))) (k 7 14 0x37481cc4579af651ba6086d4d1a26e8da1af4f49e2a60a62172dd978af12665ae4d14069a375154c4909a280d3498f148a9ba97df7129a94b2fd211a24e952871724d9ae5783c60cbeca331311ae98d34660cb5c8cb6b95e33b2d4c35c9b18254abe8a304a92e64e4bcbf4f54d4d66235c6296a609a254d9457d4eb27b)))))))))
(br 70
(br 166 (k 6 12 0x4c4d13f4b3c0435c9b2b4a11e602375272bcc716ad7608cd68ce42bd276292653a2a314cd2b6023c901489314e582484fd405a359) (k 7 13 0x456824b9bb014c42b6827919a9120234b442062a9691e638c590a1a23cc73c892c1181628c556d1f68922808c547d83191ae0dd97b5cd328cbf33602146d71d4932fd1f33582435a2a9152a8a2a808a8b0443aa496a363051992a1ac529c609531518a669ba68c068359))
(br 154 (br 52 (k 6 9 0x2d2acc8490a4b314e463c644f48f8caa4345414c62a455264e98ab923225d151fa97e2d7249d3163897d35313768a4be6f01) (br 151 (k 4 7 0xb93463f21494989bb0126319) (br 160 (k 7 14 0x96ae4dd334d12a480a7a518f29099a81123454dd8088aa3e80ae662688c52b4d74c46d4f4cd8ca42210ad37602689fa4c632908cc232c5207155c85fc8d154c4dd8091449572689522e4a92631948502511015c952689212ecfd454989bb01345025d) (k 7 14 0x139464a92728cdc417eb9809538908aae6627ea32809a254d948c901275514551f909a251a7a5499a0dd33662b94e454973193f429cc55cc8415ab94de464ba2a989bb01b288a943394945ccc51927a5197f014871281)))) (br 92 (k 6 12 0x22caf23c833449b04aa427b1ac8b0cd5f9aea38a9fc10683b5e2a5f996a3a4caf931535a62bca9285ae43d9628d8f0122a6b97e609baa714e4a94220c692bca163826aaa972bd96c5) (br 144 (k 4 6 0x2b2c51ae63b04dd33491) (k 7 15 0x43456c042bd9a568b260da4304f3311ba144dd568590b23cbf5835911562891a9a8ab352f4e91556866afa3ac950d60ce4629baa11ae66837a3e5f95acd13b8aa46d737602a90793760298a5a4c49899accb12798a9fa4046ba77159c90d4b5394c4569bb01acb44176d132cc7578bb4d9ae4e94e35d8a48891b5d5247cc7608a9c8e0319)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, true), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 0 := hmem (101, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, false), (112, false), (109, false), (130, false), (100, false), (139, true), (97, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
