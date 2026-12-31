import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x10040060000000000000000000000000000, 0x80043ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x9000080060000000000000000000000000000, 0x7ff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060100000000000000000000000000, 0x100017ff80010000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 135
(br 149 (k 6 11 0x15e5597a638af55db63e8db43cc41beb12ac7d356626e932a517aa6a522ad4d0dda6b132998929bb8a9266dac314f30d4398855d54c515731a08dd4c5535465309) (br 128 (br 147 (k 5 10 0x5b5531635d17b59ccbacd554f2daae8a5284b13c912549b33129f2d1a554d47aeafa96acb29) (k 7 15 0x4ba64af62d4d14d99a862c4db54e5a29767a0d3ca0a5a97abb5556c354b166571a7839b0e4b98e439368bae86f5768232cb136cd5998fa157a6a86a788f33cafd394f52f2e6761d7711e2a57e578af4716255a5ca7a5e9998717c934ce9aa5a8e872526cb1d8731)) (br 167 (k 6 11 0xa9dfcdd132a6b0ca5354bd2e24eb0e30f6725299e8ca6d746ddc50636d4b5c4be2ee63b6d9636d5d294b16eab731) (br 170 (k 6 11 0x29a68a82aec9d69545450469a263a549957d4d589ab092ceae9672b35ba5a9a5b55b6268a5054b537061345f614cb3768f31) (br 173 (k 6 15 0x212c515e84b44dd25a25ecf6b4bd36edaba8dfa69415374653541cc86fd371ea28b3b1eb7d05295ad4d4bd275dd87ae91d534bd36ee331) (k 7 12 0x54545424133793663aa2a12c525aa08c1a17914a91d4b6f2516da52d96d115955d8693a5add152b48c1246b28494b5154d504848d530769665536d389455054d0bd354db548794b5224bcd568db4be16bb3abb572daaea3b4b16765e973318a50adb4d212b4a9aa5aba94a67454182b5865e9e4b395ebb9679398ebf296a2a82db6594d4a45652f48b3caeac484b6dbb31))))))
(br 111
(br 140 (k 7 13 0x5f98e48adc9f2ac4aa5e5fabd1d1555064ea58991ceb224ebf52e8a9d897a6e918e88d2fd5ebd0c749d2f4dc5517c732bd7b130a157a3ad5097abcb72cd8a27cb32ad7a274c5635654a4a5a7299cbc4a98b47548c52f462cbc97d1d32c3) (br 134 (k 5 9 0x33cbf25a998cfa6a532716e4499f4516e67cc5130832354d2accf54a52254c529532c3) (br 152 (br 151 (k 6 11 0x62d412a74b4dca9aeaaed6c5a5122c673b526e4ad37adeac54a73a1282a5a6eade5c5c55da5aa69be342f8e26ea6f47) (k 7 13 0x30c2851d1cd7a619e4548a12a57a67986872b6378f255942688c52f8974b5411bc479e4a1388af47450a949154d599b8794e58f5752b4a5bab11526e98a07b549c4655e9aa2f5121554b512b5d6c44cdc5910e3a97a949c494b75620a54247619ad75b15663aa73732d42bf2ee32eb14b8b11625098ebd356ae52c5c4cfadce545939575e55954e6f13)) (br 137 (k 7 15 0x17eb135449d866785147ac8aaa96ac454aee4e93e57b0d2e2c4bb2f5a60aa4bae6b112725d5248b0d7ec518e699765fa8a57945349392a5792457a6aa84a5093b1497a6ebf29a9db0d624dcc767b740d296a8aa112d4b942c5589aad1) (br 149 (k 6 15 0xb7264d52f42be3aa52b1629ba688a937532559ab09294629bac30c5b697530eaa6896d346433b2a2a0b0a9694b4bda31d) (k 5 10 0x91264a90911bd622dd7e5eb14578c52aca984a84a516e4eca558b745153b49d1d58a5ed1))))))
(br 103
(br 155
(br 144 (k 6 10 0x2cd431398e8a2b2b222737964682c504ad054f93a2684d54164c550d554b8f255966d111346d62a0a5edd) (br 189 (k 6 13 0x1275950b47456a023452e14d06559bab109718e832acdd58e0c40563752ea504d14ce4e346765d63a952728da4e49ef2c3a3a99b6c4592e93afc8498ea8a4f13) (br 199 (k 5 9 0x32cb3a54abad6bfa868dac4a7a6654533b3b6ca7afd13) (br 204 (k 6 13 0x162c51f49537519404375624aa2697b445047322d9350e4e49d9331d09b7ad24253bab9a64754799aa367) (br 209 (k 5 10 0x151acad294d3d7911d62a626ec24aba4e8db4498a8aa8acb3313bab8733875764e4ea8a6767) (br 214 (k 6 10 0x1523ed3c58ccc55d295458a989bb0912ac1a5e89b445e55b93aae69aa242d3b32e12b595955d475466767) (br 219 (k 5 9 0x89dac93a365f9bb4f0b162a626ec24abade93a36d11655ad31acb233313bab87393a6767) (k 7 15 0x13349c0afc8d5d435897e978d389a7c89a5e34c834ed62c71275bd1ba7a66db2deba9094eeae2aebab866596cab9968b04eedebae6db35cd6e733379393aa2326c6d655f55d4754667670dbb79a68d8db998b39395149cacabea3aa333b3f2c938af34d1b4cd3e49d66294bd2c58e4cdb661d1d27757039dbd935d682c395556e1256ef327544abaa2a3ccecfc1))))))))
(br 167
(br 95 (k 4 7 0xc32951d1966ecc493c048dad66dc3513) (br 110 (k 5 10 0x711e481224d125ea0a770116252a765bc7357879cca53431a23ca533142513) (br 89 (k 0 0 0x0) (br 60 (k 5 9 0x1b684936c713e731fc63a2d3308356ccb989414b60289a1a97) (br 55 (k 5 12 0x52d2716265982618c38d8c36393a5b96d2454a57a5d33) (k 7 14 0x98d5cbd2629d93b4c52f5512eac83491297b4a522af6752d0d54cb480a622b24ca5c612a61b4127631e629993386a26252951c4cb276a0c0436d27579870d2aa59e833144d2e3d0a1a5b6d0c7b3a434113e914ba66470c1ac8924c8bd44a5254a12510895e5294cd2f41996ad94b1746b4bcdb8089736cc764cc349d1b4ce1a52e265b08b5793e5e96e1a26aabcc31368da96c131cb72b52e65))))))
(br 151
(k 6 13 0x1395064f192bca52cec2c050d15da0a8ea18c33455da5cc498a874515d3463298c74639a7130a5c763333)
(br 171 (k 6 14 0x86a3299cec99cc5454242ad294cd3b52eceb9836f46b9a0ca3db458b766228eb13552d0bf61aca6ac66b651ca0c66aa51d3b504bf8085592e99314af36cbfa190b242d1265794ce1b27) (br 175 (k 5 8 0x1315942fe3298c750944c44d31ae8872bd136891d594d54c50d99a1327) (br 179 (k 7 14 0x4c5095052f4b13142501a5a2c26c4b2accbb7abc84b4c32e6286ccc99a72a098e52c6e9626acc5014356e565394ed4d56d5514d0143776282a5a9b3129713435965554d44d0dc9852d2a36eb680996971665288b58b74474af33aac6dafe8727) (br 183 (k 5 9 0x14331cadcec6da1b331454ee1a2bab8d654b8c94b4ee26297a714cb732e624868747) (br 191 (k 4 7 0x1194050d44caf1714ee3289d2d33) (br 195 (k 6 10 0x98d2d39535412b686ccd734ec5592e578a51fcaf59b1e505b74310d4c543acaea5c531a5a4231e2747) (br 199 (k 5 10 0x17198af2c99974b2131b24248513a3a7617b55a5ae7274cd6b) (k 7 15 0x17e6d9014a565cfdeca0ebc68a839362c96868b5f7b36e86a2d6c566877331669d5b40543c1b2618faf2825bbda434b0d3d2d45536b6b9a1b334ec639a6c988cdb5134c521a5847a868b25caf34d1b1deb6554e7c053121a98e2c9097f43bd8c75eee74709d91b1fe86b313cdb9398e6997ba5ad797)))))))))))
(br 99
(br 151 (k 7 11 0xbb53c53e26870bda7a9485abc5295e859b68b2622f62622d5e2be176b0a5939b657d044f95e859a75158389b442b4a5304d9b88b1dc8dd2347e46483ca89ca5689a9edd20c8c9ba8d4c84cc04a52b57ac3) (br 155 (k 7 15 0xc14045793eaf8f367132b39673caa7590e69da3a4d93e57c84af97ea7845d3d5f27c43a9a94afc4a91a5f12b4eede2fd5fbda4e73848d14c63a4ac6755e2642caba868b578a095b312550152ac45bd5f2fed6c38a52bcbfa095749d1ba7af489845abc9ba089b55ccb46e9edb) (br 167 (k 6 11 0x5ddbc2b14c8f17695a6280adc4acc329e4ccb2031b1865e894af283374cb988b12dac38692d5060289c9d6b) (k 7 15 0x14318652a1630d7a4656750ede8f16750d3bb79fc5b99626ccba1a76af0eeb38a512a90adc80a263c91ab1132a0986bd478a592a90adcbb294b12f4be17ac3226b1202b74f84ad3b509a6b130cbd57d1c6d8af45ad629a94d1e12bf11993a7698a3a2655ec394750e1210f27425a2b5d7c61943c78bd30ede4adaf17d5eaf97e14a5e89b42ede8f1ba41abc579a284d7ca094a84afe4f57))))
(br 147
(br 95
(br 97 (k 7 15 0x2acbd17b1923298ca4464ad53d0d4c50ea69194c566a92320cf31549c4156a92f4d58c95a296626e9e46e98598a27091194c52d5ea5212e871c4b354c042546da750e37495a688d35652559134c5015eb641ac7b4390d9487b10c4f2bd564057ab1) (br 132 (k 4 9 0x94b1456ccb989ba89b6ca526e6eadcd5) (br 160 (br 144 (k 1 1 0x139) (br 174 (k 4 6 0x465550872cdb3314054d) (k 6 15 0x202439669baacbaaf54d52c6d95665a9767266baaaea5f0452ecfb726280a9ea1a6e8eeb480e8ca698bb3e64aa8dd98a022694d54e6f7b))) (br 153 (br 82 (k 2 2 0x32cbd) (k 6 15 0xab2c4bd1146f12f6d9ba65a2cd508b6d96e6a9a43796e4f1565e9aa7f2ec1ed2f6d97a5b9ba6a9cc6a9f4439565897aaf0db2f4d58ca9f1d)) (k 6 10 0x10e8d8fedb52cbb1296d9265e9aa534dd32cd5ae8d52af2a2c51d574932f4abbca2c53d0e3d94f4756e4994a559aa7d)))))
(br 75
(br 87 (k 7 14 0x4ad0555285a26098ab1294cb29e4c84ad9cb15ed21138c9d9c9e344c6b717560d675f52a90b542648b42576255136090965b6c8ca028988340762227013150d22719be8a2c34d150d314051d22926c3) (k 6 15 0x1014c4bd890d05b7371194354d4c59fb3a6e2f8c659aa67f23298a3c6d93221da284d7c56ccb98898b6cb3252afaeac9d4e6e59e034f))
(br 71 (k 6 12 0x20ecebd8c6599cc4a966909fcbb1864994a5b97a1864cac4854249b5598d2ae3230ccb469092654230c9926c6318a61936ab2948caddbaaf) (br 67 (k 7 15 0x54cbb13c4191bd1ace730c5254cb67dafb3b6e31966a99fc2a737405315d89e399093fd7c6e9422a6dd20e622cd539b95359e034f16717cce3f8e65dcbc5896e434b361861add8a5e996234db264c3294bd5686b22cbb42e5e2f4b729433a6e8ea3436c8b4c94add22926af) (br 63 (k 6 11 0x12fb3b1e45929264aba9966c319661b6c50b54bd2fea795360c56d9cb34a8952ccd6504c39792d514a11433134a22967196d8b343642b7) (br 59 (k 6 12 0x2eca09a261cbc3f1bc4c6125890a4d89526644c351a2544daae322cc891b617e865ba5e89aacde202b1485134bd0626431562ab294cb16e849324e996db25ec36e858b44d531542af) (br 87 (br 110 (k 5 9 0x344c131458adc5b966990d1304c558aaca5053589325996e65b6c4bcad34499c28662cccec3) (k 7 15 0x4f17cdb09c6319cdf85b37a669b24c9ba023e92a8b06a9869517ccb86865c36269b9135691332d2f2c6622c6028d0bd6da5e8992f55c64589766294a6586f09e674bd86364675e8271b2635ba0c5b996529a2345624e4a96a98aa1)) (k 6 13 0x98a32671336d89f3717cbb083406cea99b65992620c59cdd013986f36d774f26e1ce32869762cd0d4069f7f0b1212db399775f0c548976529872f))))))))
(br 95 (br 155 (k 6 15 0x13314d99a9eb494f8da733106accc6f1f54f98a942be662be82a794b450fa5bd6926739989458cc746995ea7c4c0b74391bafa52c536562468b14f94a559966e9ab09) (k 6 11 0x34d23314ccb7a66a7abcb7aae3f95e998af1f96f1fcc9abd335e956c30d32eca5a2d6b30e32a7a5698c7422eae5d9a713)) (br 151 (br 79 (k 5 9 0x5db0c858c52f556459b644d5753d762ed0b69a66af) (br 87 (br 153 (k 2 2 0x23b19) (k 7 15 0x2ac42d565087741a2c6a97a61a725b0dda7ab2a2a2661aec6d986559435fd375d8c35ace76f26ea993157551504c35dd45564509baaed3eafab28e5ba6e344c329fab137558c346a2eaf9f25685ad66d95d5046da16c32629bd154fab8a7d5d779312b42cdbc99434dd764c5452174fabe1ca08b142da2d3)) (k 5 8 0x5da9f31345330d38ca9e9ba6268c74375198d8fe153715d8809bb1b2ed32c3))) (k 7 13 0x50490a36d146495856a54b1578b3abcfe4a53e236b12cf59afc242bd0e27caf589336dcc44c612485a33b062abcb327d62ac96f4cdb74512ac190e588aae6d5b27d1b4ed1d908ababc9b475b659931a98849526ce0cbd4eca547484d5e574f))))))))
(br 135
(br 149
(br 97 (br 166 (k 5 7 0x2a4c52945fd2494a9232983310b16ca524ca92dd2cea4966a1af25266301) (k 7 15 0x604a952c9712b273fc53eda8490953cff4b919528ff60da45884250e4c97b414a535213495981ed0e4cd05294d5494b9355254b77286978b3294c1a4e144250e525354c933524ff42652dd29ea4a969aa5e52d4f2aa506baa5a9e87c18c1a6680a1ca22a54940454ab4c54657a297835ac80cbccb559575ac97aead29bac8d265331)) (br 127 (k 7 13 0x26484898ccd4112e9bd3d82db1626eb64df14a26582d70ea60b5421c751bb2958902498b34c9414cc9955b1436cd5164df196624c48115491295422c4a336d5a2ad8abd26aaa95e59859d0531525562c5494c9aad1) (br 151 (k 5 12 0x6155bb6af4db354529aa68ddc0c5a0a86a4b5caf5e8a0af54a69c8955943589b731) (k 7 14 0x2bd274249915e4264eb129e84927295095897b531335f98e12e19e4e6f1827d1825ea655e55c3ea5c99afcc712737aae55cfaaf9886454fa09846397a57956599bc245825e98a99182629f5ae2c4ab10e94956bf1562a4932ac7b5f95e59b5cd532cc784b6c5897a6a9b63e860ac4a31323eb6d5e528db356122f45eac262b6daf0b))))
(br 140
(br 97 (br 152 (k 6 14 0x60eae63aeecbacf4b2aeacae6aac9d2f0ddaeca421ca7a5ccc0aeb3db4c54769621cbf52e67472ceae9a260d14aca8e5fa5f43) (br 150 (k 4 6 0x14736d2f46ca9aa33325f43) (k 7 15 0x304dda5d1d631564c8a2aa37766d5329d662a454afd9e2a58249dbb331ae28f5954d832fd4b93d0c28f27608abacca525eee59d7f35ca5c9c939af4367a3633e3b4111d6156652d6336d1b5aeeeb48b33d8acb5ad1a3aaed2d1b678a949d4b608aea934b1ecdb46dbb2f2a626693d256397a36abaa24bd63a59275e68e2ff6714a62d250114a993068b29))) (br 109 (k 7 14 0x46d4b15169d974de3a2bcdd33e4e33dae515375666333067ccdae8e8bd2a4a193e1ca8a62a5aab792968d93333d1b6b8c132c7b33cb39389f2ab7b40e6297d04939ae4d95e659454c5415e8c76c9bb5d067cdd2f18262ccdae25d5d31e4e99) (br 106 (k 6 14 0x19f1d1426ca62bf16b34450d05695452d8ea8a98b04cb2d6bd8b633eb655996af0c11ecd39992f4c6823057153a9467a5e55a36d7) (k 7 15 0x10e5197e21cbf28cf74706f9eeb6b5a9635e372f065cc522404a15293657a7c59a82a1a6e9681bd7a5498a91304d198851cc53628d754bd5e1aca52bca5a1c348f695133bb866348f6bf2b6576972f938bf1be4caf457b1431682c115e59b463a21ca314a99afc8da8641cbdaecf1225295e4d8bf6b94b1ae4f9bc4493e8b1366ba9c6bb7d7aab))))
(br 128
(br 147
(k 7 15 0x156608af639a2b11ae6597e58af497a16448d23c991949b2d5097cc42dddcdd304529664c9ac4be626ea2e96564b159cbf3d95366ca5b37774d9854c5562964a90e97d255553e161babf65b0ca0a86c18d530444a54a1ab64f14a5d26ea19acbdac94742d0356cacd0d622929bc2c9b1bf5b4390b56e5e59c5296254b7cd12b2a1d7498a6b79292b0a865ed069628253acf4b56d7ecf)
(br 107
(k 6 11 0x5797e6397b4f29f3150c305b661ccc6d859b6e6e94a671b1866797e5186199ea9284bd6dcb4b78a1364e616461ddc98cd5522fcc74ccd1429bf2f)
(br 97
(br 151 (k 5 9 0x1452b2a2d0c308e6c29be344c12968b492c6b9854a93a337d414d69652e8731) (br 150 (k 4 8 0x17e9994d2f6a6a3b074f4c543) (br 154 (k 5 10 0xa6d3d610d95244394ea097aa9a5854d2e8ea1cc533) (br 148 (k 5 12 0x304a937232afb45167a2a8ea4989144b2358fac5af34f2365dd4fa5a66a3cc4a3a9361) (br 169 (k 0 0 0x0) (k 6 15 0x29c12f8f31d9710f772d66daee5e6e2a6d9ccbb46c7aceaaa9aa2d1e961525ad82a2d2eae28b4ba79875dd6b65ca5d9d632ef4f8d858d1ca3a9e8729c53d0edb99945535472c68731))))))
(br 152 (br 77 (k 4 7 0xcf19ea30a76797a60ac4ab11632cc7a7a66db) (br 87 (k 4 6 0x22d5d53ca79f421d376dccca7) (br 67 (k 4 6 0x2acad2cc45af4c117a6a8df67956a5) (k 6 15 0xcf57d2f2acc71a4db0c649956d3b66c1abe37e5e6d97c49b06b58b1af853ac5565ad4137e5e349b7632666fddc6dd3ca3941574df678a737e5e4dc976d9cc979b67d)))) (k 5 8 0x4a50b2529786fa82cf18e67982b13554a46d3745)))))
(br 152
(br 88
(br 110 (k 6 13 0x12d5554f13353d43bda9a2b6b1d36ce236aaaed64b48a7da59914760ed389bab1a96abaaa9756b4a5b5aa1ded8d59d5d556b2791fe9794d21d86d92f69aabb29) (br 173 (k 6 12 0x9b674aea5aad284c5174aaab2a694d556ba8910eb5926a39b703366c18dfa3abe4995f558a3abf554cd414755d7f9376ddeca39b629adf346f7bd1fe6dabb4f) (br 83 (k 6 13 0x5e4d92ad590e5090f3292d256841934adc8b4aaa9859691a8909b46c8b27b0e235125910eaf84fab59e2d3b5675a55048d3a956d1116258b667503a592f8d9367115ea1) (k 7 14 0x237872d2aeb0b4519e629a66c9b7034bc57d8f57567a5a9e97863d2d2fb58c327d4f4bd5f8d94f8192799860d2ca5d3d274bd03daa0c4ccbaab31b52d9e15a50e7587515034f97b52c57dad8315ecf55851ab34b5acacd0d337f94f50457ccdb64a65f37))))
(br 109
(br 153 (k 6 12 0xcb23db346caea376b2be2f4c1bb97756541db8c1cb9dda753c26a9e5054f534e22f977a4b4e87167a58bfb7a0657cdc598bd4759e4758a618a929f0360b5c3db4e338af2fd9727) (br 97 (k 5 9 0xa49ba5e69f1b13e43894ab2a93052e63d2d2f29727) (k 7 15 0x2b583196c19f43ee5d2956c629b2da8536b74fd58d9cab42c6891694dd94a2ca5a06ad879224d91aac117a29182568dc452965315a599869e18262d3cfb790a92448d2b4dd285163ed74d08cb22cafb2e7d6c949628d91f583c6834ab49d354bd3145e9aaa115a3eb66f26f4cb2f73753d2fadd04ada9e2fccf2aac5a58d533ccb28cb331e3709)))
(br 97 (br 95 (k 6 10 0x591a4c54a43895a1c7421c88d9496d20ca5d258aa915a6a94a6e98b092522b5a10e529549ba7907db689f539961c49120d8a275bad9) (br 151 (k 5 11 0x35a8f4b16c7b22c29c8751e96b5ac6c8aac36746c7b2e52563b3c6c2a4e6374832ee0c526bb29) (br 67 (k 6 11 0xddbbd2c5decf3349cb7ac699d3c59ca7376974717754983910ab62e968de0ca596753e668ddd452edaa49bb59) (k 7 15 0xb327cdf31c679435597a94828d1c60b3d7914e93a8e65aac5495abd4a6962f26bb3cbd2ad29dd97910665aacbd4a75a0faa52f4dd2b4813072250d635554753c6798f2cd4e63d2f063044e91ad12f6ea33cbd4a460a522b5565ed2ece79)))) (br 127 (k 7 14 0x1432878b1ec9b17e2baa7afe877b5cc59d2f566876b28e5a56fac8d755d3749d4753d7e5748997d6c304b3234d527cbdac96b0cf549825091a529aa7b1165b1aa6b06542b7284ac2ce966ab5fccc5694a5098255850afca96a9be35453b04dd2b59e26e978baab29cd56882b54e4f9364cd56d928ccf37d7a2fca32b49b28256a5eab2049323acf2f58b4b) (br 103 (k 7 14 0x2949d2b47b166aa8cad509795e9d6e869114812955a175a09baaac24aad2529629aa554c52b52d5057a911665e896a444fa82534d309212d72957e292bf57ca093ec54b95e2bc97b1556a90c3a25292b59553af24b66609a3ae357931682c113a3ea3a2a4c52138313b595d54649d334389b355094769627e5ed1) (k 7 13 0xaf32c49af6b58a52469665936318de13663a1ca33daf459887564bf28d7a9f12960851d2956d176b2b75d142ac9526c8d95698b412b62da96df5ecbc225426095e699a22fd965989f17e37e5e8917e1228997946a13157aab))))))
(br 164 (br 155 (k 6 12 0x14b4bd29169535564c94aff0bf52e125d5ae2175921d4b2fe4e564bf52e3a314d794a5ecf2965f96b37d419794646d2f5689162af49ab4ab7957197335054f938acb765297a3adb) (k 6 15 0x1fea0aa6b2ab75915baca5467e44add9ca0d2caea9661d6bc28a5d16d26eab72f1417fa8e16da5b755b97ccc5fa9697a831d28a8e9baa6cd51b)) (br 167 (k 6 14 0x18362d164d9972d52d3346ca9a8f2742c424a53568e18a6c9aa6894eb127ca532cbd858d74a54546cab8a665aa727475b62b32d17a9aca5ff37) (br 170 (k 6 11 0x183322516b2a5c9c539be68a8a424a737cb1aa6a1d052d5164f3714b2fcdb93cd46c96d58ed2ac85aed26cbfc6faa2a0ab26cb5e6f2f10956484d166f1b) (br 173 (k 6 10 0x29a96c9c628d996c751b24e35dff3318a6ecbc848cb33c96db55a4cc7d28a99504df1630962893cb54132251f0a81d15a24a4a6a5b27425bb37) (br 176 (k 6 10 0xa68cf53682a2c9d6946c2c552448ddbc9b32d4d453a6615327a0a1237d4136467c258a224a9425422ac616b254a12cf5a5a218a68bfcdb425bb37) (br 110 (k 5 8 0x18667963275452d4d44d59ea99b61bf2d4bd297fa1337) (k 7 15 0x4cca5997274bc999be8492746d1d4b46ca3a8dd0509546f337282b4b0a5666e25ec2d0e668d8bcd0e5aa892746d2d4bc32ad21a5692a68296aa2a2a13376292d1b65eb15436d25eb68af53897d6496de59e564d95e5825170a1af2d46c9799735b48abaa6549b2d4d05655a464ecea9ad3594b4559fe81d1496a8b6d28ab4aca96e166ed1)))))))))))
(br 127
(br 110
(br 149
(k 7 15 0x1294ccab1295053358abc949494a556c12cc52d274cd82db14e25562d9095848d24c9025894b2bd274cd821f4c51e52f2c5b256adca509107da0a6653b05563056e2454a21c451846f4cd2958afc9782652e6c90a3ca666fd2d2f2556e5989ca62af37c9ca6a98a9c57adcb358b4493a966f8a725cdf558abca8972a2a4e350b4c8db44cbfa6845ac74b37e52c3)
(br 137
(k 6 11 0x2fc345633930d350cf689861e5be5e4d9ae85895ad12867331055b04d3459860d2b133cc36fcb41e489264d94e4ee29696d5cce40f0e5857361caf57e8e344a6ded8f6166f33)
(br 134
(k 7 11 0x143099a094b30d5da4cbd3b0c32fe5ea1ce44ee926ca723665b330a4d2d5d4e65e36589525399d858b6460d253999cc434d33588c54c93b4bca5abb3360ca4588a730cb1608c36c8a6a92c12856e2c4c3264df62850d163c93a4bac59e4e555535a21566da97331624ea2ca730d7f27)
(br 152
(br 153 (k 7 14 0x68942609d49deb4a512737d03ac9b2848cf4ee921874bb8dd45e4f25d5b284a53950f22c8a12956da4a1294e346d8c5304d95fd34ba9b65dd572a727a5b222aeb15dd53afa835d15a2b4f21e5826c9432d) (br 147 (k 6 13 0x1554d55d4dcbd9355ef46dd8311775e22cdfc5a6e636cf4b18f5ed67a5dccaea9a96d0c6c99e6898b0329b53) (k 7 15 0x5dd575bd4716220657aba9cac5a260d666d856cf2349559cac59e4258a2c4db2dcaf1635760a533b08d27caca52b154e9629b7960d29ab8a737e5a162509b36d535559ccdca9a963154760e062b6d9565494a6ba556732f)))
(br 65 (k 0 0 0x0) (br 164 (k 6 13 0x6297e2654d618792255d3459e52c9d3b4e462895608b3314a76d97e5453997cdc52da717ea59a2cf534a6cde4f334d45955dac94b29) (br 167 (k 4 6 0x297374ecab9bf2926ebaccc37e6f2f) (br 170 (k 5 11 0x2a63237b54d2fa0abb274e4b2a829ca5f371279bcd43066e8194e619bf2d) (br 173 (k 5 8 0x14d29b375cd352beb49a69d9675954d4d66eaeca452e6f2f) (br 176 (k 5 9 0x18b2d0d996a25895a496d64969e509143575623151329) (k 7 13 0xa6aa6aeb6b414e42732751f0aa6ca5352aea394154e4f2d1a293a8f2f2124258a388c1599a2508b2ca52d5d535ce894a5ab367535d48acd35354e4999bf2d30aa6ab29aca6f33726e0d9426877b40e82ae9379ca5e55c3658554e66539bf3796db4a0a725acc3969392d62c4c56fcb66e127bccdd919a884c9d3b2d653a12315bf37949271bececde5f67)))))))))))
(br 105
(br 134
(k 6 10 0x44cb7976a5a73330b12466685de44a55558d74629695097958d04599766798adf15a57966498b325d624cd6ed1)
(br 137
(k 6 14 0xbdae33357458b7c651bea11f46faba3ed549913337d424cd24ae99e4c95b33e66ad09f25d624bd322c44ca7e66c5156469325695e22462a5c27cf21e94246cc562d1)
(br 152 (br 151 (k 5 9 0xa5abac3a2c6288928f454e54256d2294b7c2cd564f96ed127741) (br 157 (k 5 9 0x15952d754cc99ab34760c94a5aa0cdc509a3490a0d5d5d4e6cebaab35b) (br 129 (k 2 2 0x34537) (br 161 (k 4 5 0x52d093454117eaca9733) (br 163 (k 4 8 0x14914d555674d69652d39adaa737) (br 165 (k 5 15 0x2e7575dcbbaaf5b023a8b34706c6af36b56d29536f63466ab3aa737) (k 5 9 0x5fab35b4a4ae96f2ed39575ad5f95f4dd414b6b24deeb33))))))) (k 7 15 0x4dd09121425339ba5a4cd0957541b0ab49785e9323ea12a0da44cacc94a5acf5366e243374a52fadb1425d4d52c142b1615774b8da44967219b82c51259cde5ed10df17c6d504b31323150e56d4b5597a2fcd567c854d9ba5b5519e26ea556e5e284d18e8c55765349))))
(br 95
(br 155
(br 98 (k 5 11 0x1b243976144654b4b1308a9508872ec4e9848b33206999f44ba4e3e96237d044b9465797709) (br 80 (k 5 7 0x2ec2ad5a5897adb0756d96e52b0498ac2a497ad5) (br 164 (k 5 8 0x1123292ad52f499a9ea094e84941425aea928253a624cc8b29d5ac1) (k 7 15 0xdb35cd9212213694b5411a9795a4a742541b69692370a28235215852c889364bd354c13288d2dcab33cd5304a53e9854cc5e94b6d4d52d56cc43ca5aa0b0ab68a9294b1424cf1124bb655a2b4d9294d53ed8453d412ccc1424d733d5a13ed93ed54528c1366aa95))))
(br 137 (k 6 11 0x1394bcaba5aa5a2caba8f4f14657a06a712e57b0c22e8e6baeeab8b5d1cc318757a59315154f55d511825298667d2f0e52efa2af5fb98c133d315365b33) (br 149 (k 7 14 0x1b2d52c4ab162a0a5a51c3f69ebe294c157858aed2e51dbc53916629314e56751d4384986305772bec6a8f315368230e5b2714a5b941525aa505b25398b0332aa6898dd4d194eade7c435ae6ce46be2dd4796ccc2a63190ed514edb162c530d2ea69311636956c4bb0d4d2f8d52a4b12f4ab5345eb64c5448c1b544bb6d820c643b554b4b) (br 134 (k 6 11 0x2622cccf4c65a28f3164d772954da58a94e683330a094ec114f3129696506672f2aa50d4e61898a9a52d2e6727) (br 164 (k 5 8 0x212a09872753d4729e618aba0cbc5b55d5656b54e6226290d368333) (br 167 (k 4 6 0x2be96ccd4725a9aa6299a5f43) (br 170 (k 4 6 0x49c93a0ca714f471415764e9aa5f43) (br 152 (k 7 15 0x4b4a5a82af97340d0640d4e2855fadc9d47143a588996a82186b9a874b4b541388891662a491329c4524b449e874bda9731d94b57cc7dcd062bb4b28f2d5054e54cae9434b506b7330c3b9b16ada832f) (k 3 4 0x2daad266a0a12c5)))))))))
(br 150
(br 80
(k 5 9 0x2f45eb5cdf2dc2cd7ad510d3c8d52ad1243552c11be1624996e5eb7d41b4952c5)
(br 70
(k 6 13 0x2ecbd30c2f4d72ccb7304c3568c1354a7448a52acc130cfb310a730d5a304893ed54a6a546d9aa4a58618713255830d)
(br 65
(k 5 9 0x16e618c535cdf30d57311636912aaad344b922cf)
(br 60 (k 5 12 0x182244a9364d72ccb74bab433d626a97a891c4950ab609626a96f0d) (br 55 (k 6 10 0x1394a4495a4892ccd92442fa6e53b04348c39ca5253c7d29c629aadf449411a4c34a52226ebb26252a9b4b49db297) (br 50 (k 4 6 0x22461b14952b46c97a30d8a5692aab) (br 45 (k 5 7 0x1bea098650556c53228994e4a8b35a4cf4bc3422589bca8e1f461b155731) (br 40 (k 4 5 0x9895aa912e52a9ad90b2c1) (br 35 (k 5 7 0x6fa247d0d2ad0a661b143e8e244aaa37d4130d8a2955a97) (br 30 (k 5 9 0x98aa489186c114d99986d919e4c68233d163158615294b14a5067966b127d8a6ba25be97) (k 7 15 0x1f4949b2ad1ae6fa24951413e986c515a62854609522a4d924485294fa38912aa8609670d4a8b11a55a504b10a95893e5ba52df30d8a97162389124a8df504c33658a568a4536663e8956194e6f898d04435825695e59976a721a9898ac337d2e33)))))))))))
(br 85
(br 155
(br 98 (k 6 9 0x2c51d296818b193b44689f41847daba976b2ca4f965474a2474ca50ccc565994cad2a49b24ad534112e28d9e9896709) (br 94 (k 3 5 0xd94cca135cdf) (br 96 (k 5 7 0x149554b3113311f442e9652e5e89a42d112144da2a1) (br 103 (k 3 5 0x59b446892ab1294ad) (k 6 15 0x9c9122e93eb1988974c55ed153498a9adf0fa9790eb329417662344955db6436497534a9294bdcc576d70a926495689b2b7)))))
(br 170
(k 6 11 0x973054d29a5653997a765664f3116f98d24b4a9b0d2571324e97adeabd0c97a6aad859d6ca4b054d95a1a4ee6341)
(br 175
(k 6 11 0x36d675649892b7529a5e982628519bf2b283274ee622d32b40d3b42e9212ed12f4cf31626304df2dcc586a874b)
(br 180
(k 6 10 0x2732b18d6e65f0d25f430a5978aedb4a7524ab90e5ba8f2f989314e5354762616d56ef6b2d1d6795a874b)
(br 185 (k 6 10 0x504a5ab655e66a3a4e5b55b9dcc449cab92eb3a4f4b98d2455e62a6993534a3a5d0c4f8974d6065d94713) (br 190 (k 5 9 0x95284c55854925f0d15b60a26a19434bb264ad13a699f4b) (br 195 (k 6 13 0x86ac34d2dab3b058533c508b3cad5751d0b4753ba0d6ca699ec2d24a3a5693ace979335bdbb6bd2f51d272df2b56d67a5cc425e62c9959ad99f13) (br 200 (k 6 14 0x12b5355b285613154924e95a5f3113197c342429acacc544d0d5258250d2b44d2e37d4a206a19be4ba27572dc62c9d6798895a63272dd5759e9a2af435250b44d9f4b) (br 160 (k 6 14 0x4edb495ab44d0471753950da2651f468a5460a842ce56c52576114d9593f490fa2ce8714262a6ab12aeadcbc2c47d6898a5dd38c54f94728f4959da32cd3556ef73114795a66304a52ce5e5e6630d) (br 80 (k 3 5 0xc5534bcad653b04a5) (br 70 (k 4 7 0x14d294226625dac4b72f498887a496ec1) (k 5 15 0xd09e460825d62d137cdb30cb72f4f228cc4a516d29e62a4a26cf5355b))))))))))))
(br 174
(k 0 0 0x0)
(br 155
(br 70
(k 6 9 0x27e62d935c505b652932c1182d52dc4a9555e53150d626a93ed114a6f96237d7a6a8458c349224992a58212ab72649f2c5a2a1)
(br 65
(k 6 11 0x1ae689aa891626d9aa288f7311b74d294294d55d8db629032564fa06d109568aecdf18ad923a98b556e24eb12bcdf2dd9e97)
(br 60 (k 6 12 0x13ed136cd9354a4a6268b04b30d956adc264a91f56e5284b8d6b3224a52a5aa6d8a4b5499295822866ab44db5886d2957aa1) (br 55 (k 6 11 0x544688b1629774b2bc689aa5299f2718a68c0c554954c4b3589aa6b86322d4b28d9e52b7c2edae6f8992c44caf58a166b1689aa264bd29582a1) (br 50 (k 6 12 0xb3354db1526d932c1089bc9524caf45195e53899274d1314ad4759e599aa4f86299e9918a5499edf0f64ab456e97) (br 45 (k 6 13 0xa72cc891c45ba544259153d555046158859add321dd9e505b6c510e4c8994ec8758a2644d9ed11b61be3ea6653addaa554996084aadcbb2cc990994b8da3da6259ac5a2132b72a4bd36d8aa1) (br 40 (k 6 12 0x2b45695e992cca5354cf132529526a9b2b718a56b0490a964aa26d11be688b727cd5294d234512182c5345325a5b9245522f4a926732344d52f67229612a1) (br 35 (k 6 10 0xc52b4d115a26454b7d0962829688c5052d10ada43164e68a26264cf90a62314d10ad5456ab26d93b90d0457cbd6a89960898966b1688991bf694245897a672a58aa1) (br 30 (k 6 10 0x4c4ad1294cb1458a42d10df90a4e36cd598d54475274258a22d5a4a92144da37d2568ea434117a29582424df2f44492e993058a2549f2049928633ac5a214ab72c4c12f5aaa1) (k 7 13 0x7d1be84b14ad16290b446d89933c87908d19394798d546884ac8527aadf4314ad5890e519036dab24ee434114a6f962152d737d7a524a92f5aa354752dcbd294996084ee42a59029792ab727c990994b8da3548544a6259ac5a22dc81112b136cbd12e993058aa1))))))))))
(k 6 15 0x18a972ed69534b335c59b6c59b54c12941aeb727cdb2ecc131552bc8b1294db14ac13c8c535e13312be9d9b66a94aa68aaced5f53663490a995a729da66122b32965e5a6630d099295825898b43))))))))
(br 129
(br 107
(k 7 14 0x18adb27ca52ce49ca795e4fcdd5f6d86f95eafadcdb51a26a133c3159e4994a4f91a898976d88728c3069e93b6d1350cb4439264f8b321d9e4ec9ba1c832856e27ccf898b724c9f12ecf518c133c5b9765395e4b941af93f376dc644f93156d4d17c4995a54b044dd27458fa976d93329f1b44d276792b46c304cf6da56a9ccd6e6fafc344a72ecb3438d65f8af89a16d3)
(br 111
(br 142 (k 4 6 0x4ad6153d4925f311ab19) (k 7 15 0x4349ba1a99a528ca56af12b4d5594cd294bd492574f17b372ce9baeb1957cec5b9626998aa79969b0cf1172fbb92f4aec6314a59da9e2fcc52dd01344be2fcc5344cb3492f2fce62fcfa2f4cb3442f52997a66bf43899d1d2b4dc4a5a69b9bb2f2fd5e276a7a6ed12dc37562c532d373125e629a65e94a5f9966a93309796d3d311ba53cbd9f13))
(br 103 (br 167 (k 6 13 0x29ca52a4ad32c9da86af3144be369992f60e4e4ce268eafc21aa1ac4bf314b3938fa2c4ad32cb32654a9d93b4d5334c4af9b72f5789934626dd) (br 151 (k 6 12 0xa74cc529574117e8eaaaa1d2ca1cb44889d91d9b0cd6b20cab578913466234626dd056a2686ac54e3ea8244cc547532d3) (k 7 15 0x23a528c13162657c648c95f410b157a26ab28689b4c98a3689b74988bbe1c599bd611135796e62a5cb0aac838c843aea6da2719aa8a3a5c832ac89b45419689121d13286af15acb10e58accc56e899a45132837769ca0e0d7f272668ea262644396289b444ed478c9566ea27331738c8bf376aaa4d064ea1d7c98a8a374bf2c459682911335fa1e4f57))) (br 147 (br 95 (k 6 12 0x998fa53aad771168d97b2f28244897cc4be2269a1634f26e8cccc43a9b41608c1d3d4129d2e2b4a7274c515e48ac5badb131534c12cd1d294532627da0977304a52ce663054eb7) (br 91 (k 6 11 0x2ad414b4466ce2675f17caf9b8a796a1cae98a6887f65a549994e3054d4c68296b6c96a6eb125b2f) (br 75 (k 5 15 0x50c676d926558a64794a859666a8db42ca52ad966898aaf) (k 6 11 0xc16e9b25eac4db1aa508355b685a866e419414c4a54b55636e323142ba9960996db295baaf06eabd6252a325e9aa8f)))) (k 7 14 0x68cecbb94a589334f8fe3455f310d907d699833152a3a284bd36cc514aab16653b4c9595669976629b652b755f2f0db50583294ab17799d4c6dabca5a8aae95e52cbe6229c99aa73789a3a0be43cc421e633713397c4eae22657b6c5993e8ea62354a75297a6dcbe9ebf)))))
(br 133
(br 110
(br 111 (k 5 9 0x2c4d134ccb31c58a6a94a5ac30d1849565296261cac6598a61c344ad27589966398713) (k 7 15 0x12f186588ab609960e66f16c2ad0e8494a7f29252cbd6e458398feb74783aa5210ec130cde2fadc7f23d5f4bc9d4344c699410f2aca5337282ae9a3492930d9392d50d0d4bd864bca334e262968da5289cde12cf09b92eaea96b72964e0a74364ecf4d92746d2b50e12899415751329d096d8c7a3c6f4ed6f157b988ec3943a5cbc52e5eabb3c47a5e4fd1d86c7))
(br 105
(k 6 12 0x9f2bc7f15eb710e89a4244ebed72264a5674b54162aaaa4a02cf256898d72dcaf9bd1c55d3589aa68694925d4d29656a3b7c5990d5254a2f5ae35cb3296562f4c5346272f)
(br 85
(k 6 12 0x15ed733ca0a6f2f28f631ae2a55968947bc9014ad4e0cf84abc8b15ed129e6e534c1162cf0b14bd9f01a0c9c97a6ea3067a3c8719e979396f4b24e9495b97a9649d4b86a925e8b7354c32f656df)
(br 150
(br 80 (k 5 7 0x1392a4639af6b1f493d045b93e5a562d10d58994a80a1adf) (br 65 (k 4 6 0x1274bcd737c5b94b44d9e9b9be97) (br 60 (k 4 6 0x26e93b5cc737c2c54ea0947619be97) (k 7 15 0x37c939be4718e6f9a35f52d37186a0852e1a95a0262b0d4193a8e19e6aa254743458c05be29e6e9710152a9a608c7504c3226a3a1a80b7d2e5b166449be49d5f51d3737d2e65252449be12961916a0c9d3720286b7d2e6f))))
(br 155 (br 70 (k 4 7 0x1494046b98e44ca33f95e2953e2965ea1) (br 65 (k 5 10 0xb727d2f35caf13e16252c9d134759e22d5e539ae97) (br 60 (k 5 7 0xb32dc7d2c459996609aead18e5bc04b7a9e3f9139793ea1) (br 55 (k 6 12 0x1626ad5444d24a0c04a5a56162204b34ca12b71ee4ec51826598e538a5d3c7f5fcaf4bd6e4f94a14ac72bcb736c97b156249daaa1) (k 7 13 0x1626ac2501058c258a80da46b90929d4f93a2631e57550a4b3cc15364e9aa3a95d0452d6e6b8b136d5744c6da272757843adcd51ad1328cfe31cdb2bcd744d3e55d6f28d1b52e5ea10a11869e45893a3adb564a34be8218a52b3cd584897adc9927da25114f15b0929c8ed059e2f8fe18b2757844e4eaf1fd2f5096c4c93e4757a6a86295acf0ad4759e57a649f3544cadd2e65))))) (k 4 9 0x1be63854d34c193a8e97cac97d0d0d))))))
(br 147
(br 137
(br 155 (k 5 9 0xbd2cec798ecf5dc32d5e5fd4c29ef22caaf29cbf5dccf998dd2a74d31ca733e9edb) (br 110 (k 6 14 0x1e5626c8bece5314d58751d5357b0c5fcbc6099661899986b1305095f9394d4994bb6c4c94ac70875345895e9961b7c2655a6283b18cdb5597e26496a454a2963c9129c98c99b6d62cf) (br 140 (k 6 11 0x133345ab4726252cbc25f336aaac31481244d1988af2fd4a4b92f60b0ca4a6616e8adb0aba495f9886bd25319998f60d5fa29459c8972bd8f31e8ecf) (br 150 (k 5 8 0x5154b19f4f07d2ad9f7912e6093952e6267a9ac31866a956afa5e67b44df) (br 95 (br 165 (k 3 5 0xbd2ac29d2e52b0ccf) (br 185 (k 4 6 0xb1294bd2a6ab30cbd956cf) (k 7 14 0x4cd4551c6d94a559625ea3437e9254a12a12126f97b618c3a68a3c255d37e622a6db51ca6b0d2e6097b67d54a9a9e5266aa686fcc54d304cfaae944254f4cdb6a3a5e2ed56678bca9c6a99ea3c244b99ec353cdfaae6c4beeea996261956a699e2eeb2aa658b6d2f2aca5212d533ebf910cf426926fa66a7aa62b7335754f37e8a51461cc49716255b04cfaae1ca68c34b9825ed9f7d))) (k 3 4 0x31ecf5fd53))))))
(br 95 (br 151 (k 5 11 0x36c98a335d1165998e6dd3c55d674c5478ca1a296a980962375b2c30dd29531a4a6b41) (k 7 13 0x10ec1212b12f429cf62132b1dcb34992b2cf6624d091bf4e23a84d7cbdcd8deb2286af75fc1adc848348f6a9212b14589ba2f46424d727966cf25a8ca82a5852a5b4d3768e15258a2cb367b0c35e9ab889135d096797a949af1879f5fd7b5bc44a8686d5d6714d5fe8337c1884b3cb721f665552d46537d385ed9b665359b931958cf3ed04678faa72534f426bedb)) (br 103 (br 110 (k 4 5 0x9ad2c63cbcdb1354ca52b1) (k 7 15 0x10d404c790ea58a76d96236ef69a8db527a6305af3704c9b75d63d49a5abe9b8a52dc6b21d4b36d2e2f663966c8aea7921d2f36c8e1e4872552f36ca21866a9a25e9e44ba1c4598f2f36cb617a489e4ca29cb32f4872934b36cdf19)) (br 107 (k 5 8 0x25f2d25c5b9864b966988b36dc6425ca753db737) (k 7 14 0x12f0c36da5f2d0a72865a285068725a97a9f4b0a16dcdc32d412655d3456e5e89929db614e379072f61c6453d2f26d6e245625284c90f2f53d8614b2f0993056edb3fb7410e84b75195b8b15297a375868f07f619371ba5d9a261b5e6f1b67f5b863212db21c9330d47a784252a35adc99294b147a5c2be3fd055d4bc97a52a3d3cd15b97a2835f53db6374a52c5378494f4bc479b697c658653d36c7)))))
(br 137
(br 111
(br 97 (k 6 11 0x4cc95a675758a12489334d532dd1bb2f0d23c879808aba5d2f235532d0ddabafe2a4bfbb8a94c4cf354dd2f6cf19) (br 103 (k 6 14 0x16b60d7b16c7b32c6398a98aab3b57d5b52c26ebd3ca5f191015884b66eb1628a323d7a29e5ed313a4884ee429aa6698cdc47d3c4492b2f5893b2c49b5299625eb16298edd) (k 7 14 0x8724c50a7c1429f9b9bc9b94b2f1e48d12657d3e146c524c9f97b749da6e22c9f29e5ed325e439374bda6bb26e97b1caf8f6374a54c65ebf0489ae7b97926a99574cd4b26eadcec9354c2feaaafa6e8ccbe624ee9a12d4fa5ea152af45d869cc57a1314394a319272f1ed7ed5)))
(br 107 (k 7 14 0x51cabd7d2f30c55986678a4aaa98a771b58c5d8ab67983339792faf84b93e5fb0cab1864caee60af6af1927661cd1a98cf30cd12a333978999a357afcb4304ab2bcc7b58c530666538d11b6c16a83055f6b5e4991566daee52983335e85fc6d3358d9f3713e2465e1229f4be6637932d3) (br 103 (br 167 (k 6 9 0x1b72d47436e5ac7052dad3b56e5b4b0bcded499b93790a771b15e13ea325c6dc6d622454a1b6aa9648f56b7432d3e319b6bf) (br 151 (k 5 8 0x20c6198e8d94799b74b19469b94eab0e63f946bf14e3e85591e8da7c3b4c98ed3) (br 175 (k 5 8 0x296b1cc45f9a66eccc2fcdd8d8d1426f6b18a76994d5155159e6737) (k 7 13 0x97296bf17f69266c3ae6dd2635507d23cc599a629cc646e95d8cb1c609626e932848c1689455ed353e8d65154d2122acd3999a3492d6a5a76a6decb1a9ab0cd6622d7194752113243ccc0fb1b52caf4b956d117d4ed5151d3ebb96309628ab15a62952315626ac2490a6a419566ea66ab371311ce9663ac669a3a297394c6323766632c63dac29c73a598ed1424a5a92a88cbac9b68ea8ebbcce6f67)))) (br 99 (k 6 14 0x534bd29627da64c4c15ed1c0974c4a59ba7caf53d2d58cec9317e4652d5e8d34655d34662609bb2f23627d16465325394f29e5e84b6c23c9f2ecc12bdba0b65da36dd97a5ac3) (br 151 (k 7 14 0xaf0c35fd1cab9a62ad7e670b19b68b57a9e374c168cdc609aa6897a6188b5bd3330d7e771ba69861d5d7e9b9fc999a65d94649932529565e8ab4653323699afd86871ba969a64cc8b53cc35fa3c6e8c39894a53d3330d7e9f1426985ec6d5b4ccd330c7b1aa4f8c63a9565e986a50bb6ab057ea7) (k 6 9 0x14298ac4a518a6e8a56aa7c2253e52af426b316a8a72957ac1933afaaca7d4c2a63657a721bb1b2ed57a78abcc54e18b4d3749caeeacaaea4cc666db))))))
(br 107 (br 105 (k 4 7 0x51c9925f331bc265333465ea3adc97) (br 140 (k 6 12 0x36cbf1464b97ecf1864784b9e59e5ad7f572aaab8c6acb5d4ae825066e0a560966ba99eb49236d1575999f59a4cbc2de7925eb2518509bd3797816552cf3057f47) (br 95 (k 7 14 0x13560c33cbd6d9354aed60ba86cc70741307672baa79595a4d926aa931cbba0cbc30ccf2f6834710d4ad3350d6f59da76d96e67901435215668e4365f2d176564d9308db33d79458cf3e86f17a6da2c7da785993edb2dd479984896e5495acf3561337) (k 7 14 0x26f3b51ca317a9bcbcdb0a7cddb63d9324f94aa38c528c9f29ca514a62ab59e4a5869713ba79374ecde47a8e97860966b74c93e528a92644be82549e48759d215e8a9344b32f5aa4ec4ccbc9f276b8b542a499a0af6aa2d254a6edb4be5aa1)))) (br 151 (k 7 14 0x16734d375242950e17a6dd0716a784f90d48d0448d754f5b9a214153d22bf374d33459e63cc43754a1ba4fa94d36798f3b05bd2c9f29c5b90e5396c989bc4f94a838c8b31ec731bc2656e771fc0aab72ce96870de2aa9e8f102529624c98ea76e9314ecdd678cf2950d15262a533153d4514943696b79530125686ac44a6626eb657ec31314dd7e688d169a5b1d) (br 155 (br 95 (k 6 12 0x11d14faf95f10e25dac756aa7cbd096424f642736c1adc9889f504d518ab13663712c5f8490921e3a2826a963092951da7b3c9994ea7b3e32ed396ec1a1e3adb) (k 7 12 0x4c42968ea0cecdb26213f875057b9d9b76f090ced3e7f133989a225cdd849678ea775f29acd932ca97aaf8bddbd019d931375b74f14690977a58bba769b14f1d15a539625bc2458a952e25e5a425ba4ed318cb3c4c8cf2dd4a1a6cf2dd3657d6b51d8312e6eb3e12c7)) (k 6 12 0x5652152c52d8684b74282a592f871666dd5c80adf1e2b7314cd09476be1baadcc50129ed6bf23a5e93684890a96dd4649f61861a97191754654b9da9edd34d1d4259e252a7a428ea6a84b3d7f47)))))))))))
  · exact (br 145
(br 131
(br 94
(br 90 (k 3 4 0x264d5364c9) (k 6 15 0x5353d35442d1d699066091a183555353d9989ede746caa64555354f6667d166559bc99e1c34cc135450912cf99a2c558ab2ccbb5084d194711f4aaa6aa14c5825c992df))
(br 108
(k 6 11 0x4baf625cd63d8d18586320c974dadc6893234562af192a09aac796213250936b7354b119c872becebb)
(br 87 (k 6 12 0x1711d45ae0c4b8de49a64628c1314ee66868decd363cc634516ab1a235a16559724d9766098ab70b1aab86c086b4c4ad688d131b3c67b06a68d134868a84d325d32849095a972d5) (br 73 (k 5 10 0x6f98262aac9b3545a98acf15ba4acab75cc85936b3) (br 80 (br 185 (k 3 4 0x15b37c6faacbb) (br 171 (k 4 6 0x33c45941b3aacb325cbb) (br 164 (k 5 8 0xc7a16bbd4d2f52c516f6d189e3baa75b175a0a1367) (br 199 (k 2 2 0x4dd53) (k 6 15 0xb92ecdf344d521a9eb242ecabb38c6458cf5c54da990b2ed664dd012e40e13c8b54c7e2dc972ccef652b69ea6fc71aa689924743bac4d5326cbb92a6a8eac8e9aa6484cb44d5327039d))))) (k 7 14 0x182ab2e4b1354b337c569726099a4759e55541588976a8df648b937cb72ccee2acb7324b91566a96e771f8d1425411dc9a1924daccbb262b92dd24848c2378fa4593219f65689bec7b0252553b9899aad952ecdf346ae85))))))
(br 155 (k 6 11 0x55484a3a54d555b509475bf7564cb2a6a689793454117aad30adf3562a5549d3356d84a8b5732a94aae654cd346ca9e93d5263b39) (br 158 (k 6 14 0x264c3204bd2762caa49a35b4eece85a969fadc32549b3afa64ede266a0a7ea8aaab96a58932549bab542bd735256519389ada769fa962cb5b4cd3b4fe9adf045e8c5baccdfad91d5e517b3a7f39) (br 128 (k 7 11 0x4d49aaa73352c94d253b2522f49d5b66a43676992b4aaa622aa56a63579aa7e9d9354eefed5153297a361b0e1b2abd4d5114b61db54943666355a32f1654a57a4e99a2cf55be965b6979302b2965beaf2d695759581b6d566b39) (k 7 14 0x37cd51bf4d0b2d35936256e534bd2e5826f9aaba8d59cc5c5355a589be6ac2461899b2529276a2ab6aaa6698d356e4a4c913bad8c34a8e34d609316a812aa164a3b454a53f4c5be5fd7359d312975b4ce5f0d29a848add3450992df25e6f95b30f674fe9ac31628ec257986a7349)))))
(br 135
(br 149
(k 6 10 0x524c9a0b2b4d14db298730d09505b25eb54a99535fe966157733e8219341224a4b0d59a6c44a2a922ee67d8e822e69aa9c94a08ee5e94d2ce22a4a6e29359444679666ad36b62b62da9cb330ea6df)
(br 133
(br 158 (k 5 7 0x51d411434d5948ab7ca3a9a5a8af2f572b2992d5) (br 146 (k 6 15 0x88b12be9aa6497a60ab2a88bda6d1c5bd61a3ac6abab2a9aa260911a699f352b2a6d24b9aaea999e1ccb5566b6a6d14526c659aaea3aa741) (k 4 7 0xaad1d675256d25e6ad1535)))
(br 169
(k 6 10 0x889ab930c38897adf55c4def61ed2f507162f697c46b62f4af555b7250cfada2aa6a6f492c26faae92a5f01157a3a92a692f5368b0d)
(br 165
(br 160 (k 1 1 0xdf) (k 6 15 0x2ca9ab46619a35769c4d51dd1e4d895fccaafed50a762582bb99e98886b06fedf14e5fef2849bf112b6bfa7b4d0c336cbfd1915565315272b2f))
(br 185 (k 5 11 0x23c7b37d2f59b464f4df8bd6c6b2226fb368ba6d8b) (br 189 (k 6 13 0x18305fa4a6ac5585abaff37293014354714d6255992860b0e929bf4d2cb555666280a52495011beabcc51da4a6f5b) (br 193 (k 6 12 0x4dd8b09333d668b8a6a5e8bd5d65445165fd2f1d8a733caf2586fa4a97a22b32f2849dc98b0ebcd9d575b2aebf93d51ec6db) (br 197 (k 5 8 0x1475250d4f49ea5edb2928894992a5e2e34798aa217adf4967b5b) (br 173 (br 109 (k 4 8 0x6ac5d092fe298f6ab94da4c951115f2f) (br 139 (k 5 8 0x14d1ccb50d95e8df6496233dab3128b010ab6fa4b3d) (k 7 15 0x435554c4a124caf1bebd4441272926449ac4bd6f9aa55caf52457d664a524734de22494d197acc4948f14c7b474d559a5e630a3d5caf5255992a22979be77222aba9a535115e6ee97d9c31b368e888a9b576ed2f37d17a3))) (k 5 9 0x1014f59b2ce59cdc2ff254f492b0b37ab84f6af25437264dd7f3da5edb))))))))))
(br 160
(br 146 (k 7 12 0x64a939123e57a2eb54e4498aba48a6aecdb0baa6afeab88d8c8aade8fdec8ba7e5aaf6839764553f41ea77327ea69669e85fdec5d1ce2a8fcec4594d6bd7fbd847c8915535072ea722776d5f53d5356a344b9166b133da65c53b4548fb3cc164c2c648a9e4d855dccf536232b) (br 158 (k 6 12 0x364a1559b661a65291152e96a4ecb3d2c8fcac95c2e9ab751c45e9a59a2a67aaed512b5454b55e9abbae659a2adf1b60e767544a4d8ca6d955769e962ad4b998b93261707) (br 149 (k 6 9 0xbfb128eb7cca985aaaee5b57d149b2ab4cd6796d644a9d25858ec44345b2d4972c49334fd53a49934d0b6c44cdaaa9aa28b3d54b95363f39) (k 7 13 0x14d2b4b2db57961441d39b6b224e5355caf2535a31f29c99aeeb9acea3aa629c6db7242e9a67d8cb1dcccdccc4a9b6538b5b6d4e0f5522a54e9aab86dd8c5db5655ccd4b0bb5383d24ab8b3a7e59aec83e6cabb6ec658f262af63516f615763b9975445574e6a655e7737))))
(br 155
(br 157
(k 6 10 0x24b11404bd28a9ea5237d57b2e145864a32444cd54588a7a4955780acb5b24a6f98556eaecf1536f94929cd534622aba4b15)
(br 149
(k 6 11 0x4e5752f5251a2ca9be56da15dccf656ca2b6b1d564b1108895e6cd6d33aaaff092cb532c2c09be6c8c2d26231d)
(br 165
(k 7 13 0x64cb70b53458242a1254d594cd5cad1678e959abb5484a3adf1828adfc398dbaaada5cd812b3579a845aae6fa6759b2862af365171c3af6bbd55356ed9355ea616a84a846b1bec58ec1cb68a730caaaa694ab2b0c25335696170c6fa1355509532c50930d3337d8a5dccf454bcc1e924a5532cabce6c94956619927d31a66adaa2a3b59355a311)
(br 169
(br 109 (k 3 3 0x33c88d5c5999f07) (br 93 (k 5 7 0x19516a2d64a596229cadc5e9426496adf1955c4bd8a9662f66357) (br 173 (k 6 12 0x25c8734cbf2229ca4a33c5ecdadc6199e5994cbc901345555098b0716633d36df0af2cd426497e4b17a6fa0e8b222d5ae6b299e7b) (k 6 15 0xb5326970b71fc6f29cce5a9be162b55786721ccf4b85a92f7121c50a3f9533cf633d7e5b51d33479234bd17a3dad4bf2ddecbd9ac83888e4c67967571aa4b96b0737ef68b))))
(br 153
(k 5 10 0x36eae9cd645255188d94a4ae2adafa92c55552aa8486fd562b294f42cd63ac98b1d)
(br 185
(k 4 6 0x1672ed3f5ec98aae55cdf59af660d874a67f5b)
(br 189
(k 6 11 0xabd556d22365495354fd1d25284d24aaa725e48897ec33549f963719a93551539bb91161eca2aab2d5d3f4e6525163b5b)
(br 193 (k 5 8 0x2ae83eac8b16e83e6c456ae83b6c55cd99a883d66ca515514e6224553d9483167e6dc1e3b5b) (br 201 (k 5 8 0x1154765255e6a2f5a72cf11366b2cdd6c9f91659b369b) (br 205 (k 5 8 0x12555cb741c446aa988aba2f46b2888b7d7555ece19f0755db75b) (br 173 (br 171 (k 2 2 0x4d57d) (br 178 (k 4 7 0x30ed9ac73f22c83b6c88b6767) (br 108 (k 3 5 0x4e4d9aee889b707) (k 6 15 0x4a51d0d1e1d976159f6344e97a2edd6b29aae2566a22fab3d64c9a296d5e5719cc448e8226ab11585394951daca5381)))) (k 4 4 0x5fd572ce59aecaba0edb))))))))))))
(br 165
(br 95
(k 7 14 0x10912e1b2c4a5248ad4bdc269a536fe2674db0adc23e67c991e475494cd6e456fe277094ceaed523e29b7f2de662dd4ebc886a3e80ccd79abb0499a2a6091d5365633d1fa484a666c15e49730e1b1121ab9ac22d4c3a6ab6a4a632f)
(br 100
(br 106 (k 5 12 0x134a10c137cdb22cb150a229da9c619a298d244252e2c60e43582950da8aa62b9) (br 172 (k 4 8 0x2daaaa925554d998bb97c1c8acc52b) (k 7 15 0x4bcb0ada20f1112e60932a2a853b86861a670da48df41e7a8fa62304974551f41d314f73667060c44a14ee1a12e61c369255c97455079ea3e989074bcc1cd9445952960ac24ba7e4451d3472f838df5dd3f95a3e0dfb2a67079ea627d)))
(br 105 (k 7 13 0x47b2a45898adda299ab24cd34acaca174ad15e33eae999a8ab4d4cfa69954263a2a7331b2a6ad57b071724ee122ef5363c8b99b54b3945adaaa41e925361b11133a991686ab6a4a632f1554fcacd15332cb3d838a2a7e9ea3b07a4855c1c6acfccf80a1a2f5494be62df) (br 80 (k 7 14 0x13d41cb94046fa7ea693f22d6736e0e9ea036529a88e44888a72e44783a6280dec6f9352f4b1476f62925cc1d2b404a6c26cac88c420ca724c7d838df95a028916e56a226f9830d162406b2405594c838906b72c4db29cbb6c935bc8ad84972b5) (br 75 (k 7 12 0x222cd364cf29a4ad49889114d60eabb44889594d51183de44fcdb8396e95a2309222a6aaec323e42d1f435828e95a23cad29cb95fcd123f87655aa23c99212ad2b6539726db569a2644cadca72ecdb2ae0eb5) (br 70 (k 7 13 0x8b59e229f926d131483a2a17c4d60c34aaaf2b38c15dd3f4550786d24292c1536232b0aaca5152f6c2979352f60f014c437d829f99e224475b2bcb061a2af092649aaae4cde4d92f60e536623554d958bd3563eb5) (br 65 (k 5 9 0x4bcb716ebb2129990c4f22c5babc569725eb7c5b8d933cd183907979beb5) (br 60 (k 6 13 0x14e67a4cd947d3b2f42f58283a5e88886a3ac12d4b72e4cf2f4c36f86cadcc55d8679543918d16ab) (br 90 (k 6 13 0x4057a86a3ac110d4c5834d132ad0b9566629f8d92e4996099ed5062abd731ab5747e121b7094caf224c7329cdb2edb25cc1c60ab62aebbae6b8aab295661a364b983a632f1292e55e4a5265ea76df) (k 7 12 0x1294248920491404c1364a6a224c65e4454dc8886c2c889bf1d4bc98a7aacac77265172b3a56b0967a49074be021b3915967a23ac12c4db364c3868df36459f0ec321a94ccd95424a37d2aebf860ab2ada7e58c35319795955d654d4bd839292f69a3054d41ca6cae2355))))))))))
(br 100
(br 170 (br 149 (k 5 10 0x29aa4b4f11222c12225ec94d51825350988a4a8f1aa92a9a88adc5ea22df) (br 133 (k 5 11 0x12525c2f53992acccf4553f11592d24a3a7267c7c9fc1ca39ab3d) (br 169 (k 6 10 0x1b2c7acab9a230d19533e1b492232509766d73bd8a725d73ad9b70720eb0a9a6ed9b5d9255351141db71f) (k 7 13 0x62cc5aacdb61d7f2934722e6ca12594a3a8b1186899c36925f4bd565494464a4e67a4bd331a297cfe0f5b28ec79312232545c9ca22444bd92a0eab24baf129a497a41eca88e1c444bd92a72bfada3f7b2628aa0e514a3a8a99ded3f45d314f507addcc2af0d9caca999654967ea8925a48bb36e0e5ed338f86ad367b63)))) (k 5 9 0x23cab26c7720e9fa62b713655a7a99a169db7c88a0e4c93b68a5d17))
(br 105
(br 190 (k 7 15 0xcdd5cc5d8c5e92e5ca2a444bdc599b5dd4c4353d569254b9336c892c052fa3d6cbc9722c5012e64a4f61251dbf0b10b25e479be5bd6c88a5f7764d662cd125252f58cc5ab7338390720f254b93d5462a9fa2f73) (br 195 (k 6 10 0x13f51e165c5362eab8a6f3753156ddccc3554da494db294788a535b088acc838f7534fd29adb162cf454a52f51e16454a9d6d3f4be7773) (br 200 (k 6 12 0x59d3f1324c4b34fdbed1a12bcd6c94aca97d8cad9176a99f532533313f4c5764f4df85929445564252545dab73) (br 205 (k 6 9 0x26b6351d3313329288e8d16b28df68d09b3d6cb1aceb6aeab8d4c3552f8a96354e0e988a396ecfd4eb773) (br 210 (k 6 12 0x1291b2a4aca59c664d51a1f9a342579bba535b27263c7f53175c5a533318f55b765d855a52b32f294cfeb64fc3db56bbd6c9b62ea64d52f51d3d8591556d3f4a67773) (br 170 (k 7 13 0x55c8b97a25b176318bb1aad932677337e5da6cceb665352ab888beed77531cb4593633c77222b3213674fcf619e4c9ec5b22d3f318c9e7d9727377166a65344ca52679ec5ea529318d1a58d675fc5992e3b2ec9b19880acd3f2ef6755d6c4e511bc9494053d435be272b1273012e64a16e9922294ac5a25351f525294f6130b) (k 7 11 0x13d4749dab67320e97d95a71ab0d514435be58d0bd18b351c59ceda363e668ba342ea1a6a89ea8a58d6739ef48ee9d0ddc99441d314f50d6f8df5e5a368a122765dacda363e668ba844967e449668f95b4ce6254e0eb5)))))))
(br 85 (k 6 12 0xb362daf0b92264a9ca029ed6d675cc458b65796f631475353959e225ecac4c962949092e52919e5ca64db57857b3ac0d6d7b5cd0b4ad260c1949630d4ad31405b23657ab5) (br 80 (k 5 9 0x5899e5eccd115e517424364b96a8b92553245d625657ab5) (br 75 (k 7 15 0x2128aa2e88d6c6d962bb2b68fded8b1174a6b6c58d65ddcc8b96f5319ea6cac599325ed861175b72d9b36c86ded262aeceaca83d6c9b36d5e56d296ca3e2ae83d6d174a6e60fad519ea6c94ad2dd07858d929b1fa991f59656b5) (br 70 (k 5 11 0x84d35172f4404ad2555e8f97a9917ad917b794a4406b6446564ad29578b13051645cb14a576bf) (k 7 14 0x41ccf2ce95a524a6cace899c09296c8b0c04b15ea3f871334ad5edcb3a3b9352c5298f8994a5b254d634ad7a30ccf2ef366f0b96a8d54c962216d95657a2f62e94dcc494c14bc3931562162b9c951f4ae224bcd94052b44480a3d7a22f5b5cc57977534acbd917adae6a9a566322e396a8731ac5ecad6ebf2225896e19e99252b12023e9126faf56a83))))))))))))
  · exact (br 135
(br 129
(k 7 15 0x894747519b110af29cd74784baccd329cab6f9691e50a2e52956ac437cc12b5115595e6ba0440a228e8b325c895a454cc4dd58a1c10ea92b4975993621c8b26d4e69887254b144ccd55a3423c975993649d0b26d4e6984db74d325d5e2248f226970b689a9caf55a64434b528a8ee45ad67ca1a1693d65835895960d2a374ab2d67a5651d4fd5389b3ca085a657419e8b597a26d5)
(br 136
(br 102 (k 5 8 0x1ba874a51725694a2ec314e579ae69a643da7c4795b30515a79154f9852bc99454baab) (br 151 (k 5 9 0x2bc858f6b5a5694b0cd516698a2a21ca744aac6e98a599869f) (br 172 (k 6 15 0x5a55b1ec399a6894c51a268d32155a235414ea3a56d816eac457c3f45d621bab12753247499275566a86ea62b156855a74b1619e45899e9515ab69bac1) (k 6 12 0xae9ba94afab0ad22ae8a19ead2751d37722424992a541d68b4a3a692554528ea2e0f3e515814c55d274dd476eab1))))
(br 87 (k 7 15 0xdd60ca25a4ea42e52b120487115b18cd2da1643aac33497ac95928858a3d0d2cd5221ab14f4953357d4753519a97d0686990c34c9029a90b22d628510e4c99ec11294f89734d32ad16a4f557a0a62152b125612d5) (br 66 (k 7 13 0x1693ab42d68cd1b4adcab120a9a49a686d66fa0d28b42d2b5ce6ab120456d2f58a3419b35a489e9124e8d750ebabad26b29916655d866989ed5d9e2ccabc2c9b22d3e34ca71669fc789f216c333ee729) (br 185 (k 5 11 0x264d533c37cad4f94e29d322b4c16798634cc31f8c1268b130cb749) (br 59 (br 192 (k 5 10 0xa0ac48d4d4acaaccf304a0a64d50d7588cd2e4b329d324f99e33dbe2ad8349) (k 7 15 0x19aab07b375629b34c25d2719a43d5d62b32d49f062348475548f162d725eb319a97b169219b4123a6697262d277299252468c64389f25cd72ceae67b7c33556c119e4fb54599a6538cd2d4c1558a4aacd32cca74c913679abab0abacc9f588955596a4d559167294c8b11d529474cf6f9826ae7412eb149d665393e19a972055d0b16b92f5998b494c866aad1d608b327dab8f)) (k 5 9 0x2b29a89758ab46d0b34c98667b749ab34aca828d08f58899599515c889aad831d)))))))
(br 105
(br 88
(br 90
(k 4 7 0x1dc8ea4d032bc4695e4992ab741c8b)
(br 153
(k 5 11 0xad1af1316e4295f0715f0d137ad846acc6db4912235375a662838b76ec4488a731d2764d9171f)
(br 54 (br 147 (k 2 2 0x50545) (br 132 (k 3 6 0x8d5f529474aab353d) (k 6 15 0x1410c1ab634dec97b3a89b49070e644c46928ea62a088ba9f6912653451414c5114a60757129475328390b51292a890d4be52be94911b514c63a4be833f))) (br 45 (k 6 10 0x6711c4f15c6f93242a1c939bc7707b499565993688b5c4fd3288abc598711acb94995e374b34c92ab7) (br 36 (k 6 11 0x10925284dcd312b426f226eaab4528bb1206848dda2e7c88a5281a12554dda2e349ca0684879505553768b7b09d5b4ddcaa82889099a8eb69) (br 180 (k 5 10 0x88ab2a0a34a0e54751ba9ea62568ad33606a8a129f84e95b9513b7d1d68a37) (br 189 (k 6 12 0x3758556d312b7034253f12991a7e3c959a083ca74adbeaaa5f51d6e81e5326f95aab282bb23e8895a8b26c4a47d3b2630320e98c44af0086691a6ea6433c1cdf1164a9262291aad2dc2745) (k 7 13 0x449ba990e3072765db7c3c862ad176b71be5b9072db2356d319c8dd11331819915f55584a7e48c6eaaaa090327d175b2fa3acecaaaee8a2b6c2ce52740d3f1569d97745d88aac255117727177454ff3e2faaac25034fc89a465067645ab65dd171a37))))))))
(br 91 (k 6 14 0x141444ea514b4a3b3f949414a51da89334462b2f0b921c251044f1746b4bc953a885a46954be522e4912d495a8d64949152d6829a8368ba79504dd2d63b3d) (k 7 14 0x1225aa264a89544cad558ab3d8853aca41224ed250355c7427e5e40e2627c9d2159b112528e8a92149d88a1c569524896a16a7711f0322627d9b114ecad55a345595a2553d5a9729308a92e69215765692213685c7d435788759869107224fe4f9ae4bb144aabc4795e6baec4baaa6bae43c8d697acd5699)))
(br 110
(br 88 (k 7 15 0x5b1b4b516e47d1494a9241d1347e7220f392b51145d5c89a928e90744e8aa8a22df23e8888f27ca7458ce23d1141cb7579136fccc9d8d2a495e8e93b8f9335658988c9c4751341d5e50529226afab8b3435299d91da4cfc5594e579362349b42d1e504922bca655cb52e8af33885a3cf633d51474e250d312cd376f95a4cc85da5596262303) (br 137 (k 4 5 0x4a5394448ea229acc51f) (br 102 (k 6 14 0x671ed56a9304b9214890ab29d224495e60c74559831111e48d824fa34564b95593a22281aad5a8106342c5c974ad2748d55a644451f938939169bc455747e669f8994d5111294cc755ec3) (br 151 (k 5 12 0x6096a8f2449d2a4b70876093a4895a5ba344ad3b9fa8a476069316e9915e9f26693a6ec3) (br 60 (k 2 2 0x4d511) (k 7 15 0x16e5c96a40c748ad05354a426503a091f42e529aa3a6b12e23a569b8df214bf9ae86207434786b0af56e868fe09034ed0b8f85c949034a6829a89937cb72e4b58e89442539516522e4b78e8cc4ca529aa3a2de3e411094e54594a6a2063a4f145609669e99e2bd321bf3d5b93e87))))))
(br 145
(br 153 (k 5 10 0xaf47d1d2ae5596a37e7657a3b5911a4c95e61956cd4f447cc537e932f) (br 159 (k 5 13 0x307095449d95f29525414351d0bb84a1a8ee7c9d97657b34a8a72b4a2e94cf4a4a73132932f) (k 7 14 0x5653120e8fa77391075892a66c251518f68d7b27d565a8cd19b1f43494a731330616eb266c25154b8c88b12af06aca2a89a5d17571132d4cd4bd3d8fa761aa971bc835791f156afb78aad5c791246d428b5336128aaec33513aba76a49732535713d8ed2483cee8a23a8d2ac5a4b62c495a2923591564191a4fb36124a62adf)))
(br 90
(k 7 15 0xd526227d6e6fa0eb123e9e9e4819ae8fa552f1622c6723c972544a91a5312627917460a56b242d0747e5e49d519ed045065e41c9ed0563691aaa089ed04d53c93123ab737d07252b4ab29ed056247caca7b414ad7c4492997834ca52a1bf3b2ae4da4c86912af47c6958d5513)
(br 85
(br 137 (k 0 0 0x0) (br 170 (k 5 12 0x55c2ee12a2a4f3b2b30316297ab3110949a5352358111b755259a515395890d5154397ab341) (br 175 (k 6 13 0x58a3a85c453b2bc44a734313388a7ed74c4a29154e493a7e48aae9ca8b9128ab4eed9a4a56953d3927295ba90349c86d16b255d514556953e7b41) (br 180 (k 6 12 0x1110af33903ac952c510b4e59a4456297d0c4ce229cb5caea5f310a6c55515153f4d65e58a724e6b212f1e532be8ea4fc567b41) (br 160 (br 158 (k 4 7 0x17248952c4a93152c2a8915abb221752327) (br 151 (k 3 5 0x42d514d4a6c9d45) (k 6 15 0x1454e41bca4ac3758aaa21754d5464e5267e9c95149d75525225dd35aba8acd13f4549126b575153966e44ad9454e6ea253574e545c8ac493a725468b59))) (k 6 12 0x42c49d434d545669622873349d45aca5f110da999325654d4be8662a63030cdbdac68aa8a93cec58a5e988b2be98aaf))))))
(k 6 14 0x10328e794748e8d740c9155eb2950f24acf48e8bb4746e28a9fa737d6b4236236d1355d4f51d2d8ad27e9ca137d274447076d4753d36ac459a3e515394fd622453ecd)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, true), (143, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 0 := hmem (148, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x40062000000000000000000000000000, 0x124bff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x4000180060000000000000000000000000000, 0x100007ff80010000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060000000000000000000000000000, 0x100017ff80110000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 87
(br 135
(br 66 (k 4 5 0xc7a7c0492942285279ac251d) (br 147 (k 5 7 0x1336c963310c12c67a37663290d598a529aa3b090e294a6341) (br 57 (k 5 9 0x12f9888f69d7fa7a27010c347aff09186638ce4765ebfb6447aff29) (br 84 (k 6 12 0x2fccf30cbd8714593a488b60389f1386f471094cece2277b6aeae67125535c36ad961472d8d64db2f26bf83891280914adab9452650930cce970ce4a6ae2f51e849454aefa87) (br 75 (k 7 15 0x13245b04b330c2bbb1114adc9b864590126c449426caba8ba3b2c675fc4c4cac193142522b6e9c4052942597b7101424c34797157cab65ddc95a8a89adaaaa1a1c4cb44d6d55460ab6aec04235824e963252295b57) (k 3 5 0x1314a4bda662d8fed9))))))
(br 147
(br 142 (k 3 4 0x282c128a9c92aa1) (br 132 (k 5 9 0x252dd152589ba505424a5133115b2cb47a695959d559d8b8d366637652356630d1ab19) (br 134 (k 4 9 0x1ba58ca4895653128498a52d916d6aab319) (br 140 (br 80 (k 3 3 0x13341282d5) (k 6 15 0x37513255324694a5eb0448532711a465a04890a52f4894a5829117a6a889be87d264be97aa45297ad9)) (k 3 4 0x5acc53919721)))))
(br 151 (k 5 10 0x2de54cc53950431d4f89a7f014cc4ce9e98c844fd6f4de2698c642cca18c9b258a4230e631d) (br 155 (k 5 7 0xaba534f4eca0a629dc64638cb67c4c50582909b258a4b1d) (br 95 (k 6 13 0x8b2156f5ec4651d4052e89824b09bd98699a3c339cc478e69991c97a382c55192c25212b489c06ae1cd8f3f) (k 7 13 0xa0d74732142734d47612a091da7a8428672278b739ad4464854c94260b745bace43a6629e99162b54248ca128ecce8e15ab553cdd63880a4253d456089e42c34a92aa92a622c4dd2d69e63c26aecf29ea191353d194f543476ce5fe8e4756e2b543ab9194745b9012df2673109504d9485194ed1d508b15ace446a158f3f))))))
(br 103
(br 132 (k 6 9 0x12eb120262a26928a53161a852d44b8fe2dcb38d98e495139fa0e93cec40682628b531525436529aa3acb) (br 128 (k 5 8 0x1578798e22c7d48cc49925a5ea7226676a529f13) (br 140 (k 5 8 0x1414744d8a544c9b54af4638b55e9126917aafa0e979dc49d3b549368990ecb) (br 84 (k 5 9 0xa560c6c26d25295830f44d392144c61e92a6f29) (br 76 (k 2 3 0x89c8539) (br 144 (k 3 5 0x94a448747513) (br 148 (k 2 2 0x10f1630d) (k 6 15 0x8eb051309b4751360d6498a4e89a042b48b2547d60a4415a4d51d134fb31554c5254a0c35824082b56331475227922539))))))))
(br 131
(br 67 (k 6 14 0x32d6e5988e8b74f57c8f6097a338e74b1825e91d425964fc6c5be268e93b36612bb132848a6459094ef3e4c5214269e53ebe2dccb2f4be182b72b4b32acbd37c9c2ad823657b0f) (br 132 (k 7 13 0x364be3f877284d94faec1a68258b14558de4f98acb0a793f4b5bd2e3993b3f8d94ee4e1b29d9fc9f5dadc2653b57c9f5a9b227c5092ab75298a285760d26ca7c5f2956287b1c2a4a52dc9b3149150aae8f) (k 7 13 0x4ab048c98290a844792e4f890cd51d354fb1314f55c8f4b8fe17c8f16a7f27d8e53cc71fe4e0b55597ac1264d90c798c061e9b2628c8b9dc54d2acbd13f3ba08c113f4145854b04ac9130103a9f48b98a7ad9a79194e50136532464c15aa941f4b5265574b8fe16aa097b314ed1d8d8d94061e262909fc7326290a329722e4e91)))
(br 135
(br 128 (k 7 13 0x2ee43ccc63a6c569b22a4949328f51cc75ea5ab6b0c15cc74b4bd10255d37414ce62a518e439361e4a9364bd0a54bb2d874f0fa4b4d92f58617b354f533130ab364a15f850afd5228562598d92c5862c58f09) (br 132 (k 6 10 0x49c8726cc524a6e9aa4a51d62a14c714a2c57e2958e4a51d62b645494a6288692a62a4a44a5d6a63b2c23d625f99662a3aa1) (k 7 12 0x5897a9aa3a17ab1286d22f4cb44935294d52f45eac55331093ae2589532d2f4bcae2cb98d64608cb449424cd449ea6a8ea4a868a7a2cbc9aa7d27aa3a2665b0cadccd2598892cc54f17f1324aa7c76a256465ab7314952ba0b6465a4a5698a6ea1a95a8a10692ab652b6455c6711e5fd1d52294bf6098ecb17e63af6621b2968a0b04d965cf4c7054a5cc7659b25ecc64f29)))
(br 99
(br 151 (k 5 6 0x3e8d3135044ca82464dd5aa94969015e90a8c9b2c3) (br 155 (k 4 8 0x4ca949b2624c58290c74b123290c6d012af13) (br 147 (k 6 11 0x8730c8326c732125f2ce9da864769e899bc849b21cd824751319709a791d4254fc79fc8490986a7a286335f1678ca9e26c7ba1a273f142849b24251d29562bf) (k 7 12 0x1b26597d671134271e8f237af1b2509962f52d32d1f6f23a84a26bf1199da3a366268092b4eccb162b7b66133f276988c34fd3b32e135f1134251e2128fb7abe17b135f892c250146e7f5719625ccb23cb644d165d889dcd3b32ede4251d8d8399b31346caeb4ab78e7094767f4f))))
(br 147 (br 75 (k 6 12 0x1090be98a6e6f13d466ceddb16adb3e28b192433dbf9fc86a4284a6e8ed3c8ca9e9bcfc9ca42a08c127a98ca6362850d3161232ca1366324663abf) (k 7 14 0x1314ecc1284d94a44c94a364cb6193f4dc649894130e324c6531b0afc64fe4ecd937a7ea795798c244fd2f8ca9f1d1824c6524a4c12861a9085498255b2ca1142bd35632464c12c50d529192c539484d930d4f898b12159d604d90692ad6252a84cb8485292b198eafc4e95a339764645f4c53d3f91b426be505214251da7884a35195052929450a4289af42849529632a7c757e87)) (br 151 (k 5 8 0x2bb1b2eca3aae4b56ec31874f21b450c327e3246e6292c7513) (br 155 (k 5 15 0x4392e4fcc521263194ec5356e43976a793ec39164baf624ad9486369fc749b27f13) (k 4 8 0x3f85f29b4f4b8e70912584a32c324b1d28f13)))))))))
(br 148
(br 129
(br 142 (k 5 9 0x35ca0c9ca0cfe32a493f51d2f98b044fcb760a5f2514198a4ab1) (br 141 (br 151 (k 1 1 0x131) (k 6 15 0x1314ec9f94313f315f9124c5224cafe80b5c9da8b1959d5f4b46ba825ad1c33e322fd41a189fd066327)) (br 134 (k 5 13 0x28e99c3d430a74895f2f0b094a4dad53315eb1879b28ca5b2724f3b096c9d474cd3b60a02d7) (br 146 (k 4 7 0x13f5149b09723caf988c16bc3d2f) (k 7 15 0x4c4bf12e5a86aa8253aa4993067ed72d26b4d55067e98a77372ca6a93fa094e245414c97f283611aba326d826cc9c62d8356e7a62a929b86097eba9625e9012c72aa6d0458d74a3a9b33136578c558ad6622654917f012c53da285aa82aecf49bd24b18cf93a8b192823dcc45fc05af0f)))))
(br 156
(k 0 0 0x0)
(br 147
(br 144
(k 0 0 0x0)
(br 135
(br 169 (k 5 8 0x1193756156c54a6661af2a0d242f4f6a08a65055dabcdd4f) (br 153 (k 4 8 0xcb0a633996979baaf2fc33a5ed7) (br 173 (br 151 (k 0 0 0x0) (br 175 (k 3 4 0x354b11eccb) (br 163 (k 4 5 0x2127b19d5729eae9b2cb) (k 5 15 0xabb2665d3c4dd82b0a62409128c92213962b5264a7a1caeb3d09)))) (br 189 (k 5 10 0x4dc57b2c3b99553d5f575fcab98a3394f5059651d7e378a3afd0e4dd9e2c58f4b) (k 7 15 0x5fc65d7c4dda31dc87212d7c7d5cafe9cc387b55f1f632828ca62a5cbc526c6afb0ea7d1c5f571ab8b8d5ece53ebed38c1534ddbfa5e535a729eb3b12beae3574bec6c3e6c50465ac69798fa39ea9e58d0d366922f4af524cb37662525472f34b8ce4ca4a9e3dafe2bd96979575fd9317ecb14d2fa5e2cc79373d9314deae55cd92f69783)))))
(k 6 10 0xdd13b5a95da09ba374b13665b3d1ba4c8dda19b3491528496227ea7d052f5f8cb5252e29c97506be6ecc40a34b19fa3584dd215521a49321467d943298abd4c8a7295b319)))
(br 135
(br 142
(k 5 12 0x29454d1b4b86ca92a09225ee8c5129389a5b042bcc598ac509)
(br 132 (k 7 13 0x4dad4970a32d58e6b88f35cd533cbf2d6ae9310d49d94354c3ab93d406ca851aa638bf30cc7958c7a38bf31e9e35cd531ea699abc4a9aa4c98a52b645f9565a95e26caf24a86e5c86aafb7257a74b854d5d3f3646e55d013648e55cce55cee27aa927a86ad4c5b398ecb) (br 107 (k 7 14 0xbd26225ca5224ab2b4b333d2696889112a55e95ea917e204996198e4c4a562d8153d595e8bd6ac045a84fea74f4dd2b25b1b4b9594c44ba669b25b3515f6154834d240e906931063796abd1265ee243b94696c1) (br 152 (br 87 (k 4 5 0xb13422c5baa91b254d741a65697) (br 97 (k 6 12 0x4799cab9b29f1264f91f4721c30467a5883495b214b4ba488caa50120491314c12d59652567182cb8da5c589b2c7) (k 7 14 0x16355c672c7474dc245932a6c66928e9bd3c52e8e5f31c5a92297065a33672c4d94b8ee2d497a389f9b98e730a92445047b52b04d5659266c9f448a1c169c5a9f4bab94bb3a6e504b553e8e297671dba5d5d7b4fd37c7ae633c58a5cc7b58cb24d492f45297a449228c8974f5525a9a4d91ec6796ab1ad93721e669b))) (br 97 (br 177 (k 4 4 0x5fd1c6ea1c6e86113d82c7) (k 7 15 0xa940459a7e91101478b686ace4369a59a948ca4a5fd5759ea6576e6b58c721d5751e9621e6759296998c721d013069fa912252925436b39f24a86858952629672543501a7e549fa5e46e9eb9ad62af4fa5a578b296b5a5ea6a361ba52a9a59c6d732aebc96643ace63d2c96abb53a7e04304ddbc90e59a9b45)) (k 5 9 0xa9304b12cc21d5254c65cad2e398d93045faa44deb6b9ad6971376097a63d4c54e1e9eaf))))))
(br 107 (k 6 12 0x1a4772f5214244893e5292a44a023b852912a94857abf2763ba5ca493ba382d97b3b9fc649e85faa4bd80a332d) (k 7 15 0x5ab0d3b475092320be2f49339cc55953c2a662aca8a53d4148a428c9b2c32caab8d5659b3092931d5fcfc2c5ba5f96a565658c8731bb4f9884c98add2d5478490951d2d8eb3c16a9114e63d0519376621ba63a96761324aadd4723c9f29cc761a3b2f))))))
(br 142
(br 132
(k 5 9 0x494224a1366929293f33c5467e67cec5098b394963307292a7a7e9a9622c64b0f)
(br 88
(k 6 15 0x187855b434c944124a59b489b30c916287913459cc8b4c3d4b44903226b3310aea673789a073909b30d3962907315122bd432110798a7250ab2d9)
(br 144
(k 6 15 0x1513154904dc1e924c4bca830734a72a1050693071a4af2fc83e254291137508a183a253320f2f29244a632b14262949306832729e0d240a866e2852313)
(br 108
(br 146 (k 5 7 0x5597b514c54121e4c5415f9569d0d243cab4097ac1) (br 140 (k 6 11 0x53cbcc713145a5a27caf999474cd37a09870f18f2b2832724ea38bd49e1f0318262a823797a45859a94bd2454f07) (k 7 15 0x2741828b4ce1e891074cd2b46e5a8797e4890f4e9f443cb68da21cfb4152b12294425045a1b535662a51c8b3304a54cca26456953460d1653d25793223eaf341544a0dd51a2e34f4e5333a902a111681a2640c9744d7e2f49f879422dd56c5)))
(br 140 (br 72 (k 5 9 0x449d53b0b55fa94513148d16e839165aaf440eba2a239564815a89fa4f0344e66a0986c1) (br 68 (k 6 11 0x2d46d18440872348a2412669b937bc90e59eb45add45ea627915eb591692a665d93f4ed252fe064964e1565eccd258788b2cc6b97a4dad4408725ec960ec1) (br 64 (k 6 11 0x6643ca1ca098695cec4d9465de0c26af44acfaab0b18a24397a39a8b1a20ebd268b51f4ea2d58aa1) (br 60 (k 5 10 0x2544d094392f4750e36531452a765e9826a89a31c693098a226b529ceaa1) (br 56 (k 5 8 0x2ec195753aa764aad4bd107a8925d0aca20f51073a114212e344d288cf09b8d54682c1) (br 52 (k 4 7 0x10341c5d4ea9d97ab516a5e89a62d0498a7f33) (k 7 15 0xb50b5506a2268ea41cb5d0959626ca7d166294b72d4b34acc23544a268611371a1ed2b3aa546b9360e52a28b14ae94ea0a721f4a79fa861165aa830f9b93f9d937254cb998a74ccaf9787f4fd2f2670f93a5627e9bccc529aaa70ea9d97ab58997d14a5597b7908b2d54a3e96cbad8c87a1e06a1))))))) (k 6 13 0x26881a1e3ce352a256da12a4b4931551151284393485a9a4490e4a16284d09a8d2d4c3574575427549551142c5a484d544751e45a902c5ac81f69e5656a5264a99c3c4cd2587afcdcab2a4cdd1331))))))
(br 157
(br 129
(k 7 12 0xcf4bd334b5252bc8da5b0d13d2c6364de2686cc53925a6e8dd89a1a92c044894e2ecc152850ad450a9d334957a2d4bd30457e369c93698c1c609765ec9c5793f37a082954260912b518244a027d2656b4cdab1911993a1a97a2624a62c660ed9)
(br 131
(br 140 (br 106 (k 5 9 0x57e369690967e4e7f52ca89478da5a93cfc5a9962d49944d769f17689a4f2f) (br 94 (k 4 9 0x4cd0452936a70c144c9b2456bb2a82b51af25) (br 160 (br 70 (k 3 5 0x2026caa497aed27) (k 6 15 0x4045a85a9fccf4fd2f27d322d19e97d946bdf460a02549b2451ae5118a27d325d19652d9e639766912f5d9826593963a9657e362b33d684613659719ec79b383939514067ea5)) (k 5 11 0x30f652acb32dccb33d4e19f658487f33d2f27d6aa5)))) (k 6 14 0x316824fdba2929ed049ea9add8da729a8cf4f66289a4b090b192867c9d2f4c52d56c6ba7b255448da6297a5b0da0b0417660b763655a6a96a5e4264b0127298a5e9b96b1f5414965ad9))
(br 147 (k 5 12 0x67cf5250dd4fe82b0912504bd488c34958250c64b12bea6a7e639416794d6ec245098ed9) (br 149 (k 3 4 0x26e53cbcd7) (br 151 (k 6 11 0xa3679263fa9452a7c33d4aa70a54fe329896a265bac31b290a62c71415bd3d4ce325be624ce422831928602d71ba5c5653563235672588af27cc3304cf809b313) (k 7 13 0x32d7b53d6b25a8cb1c17ebea78dd24260a03414b45297b190dd52e9f57679314951317b193068c90a51d25a5acac79fc6c55e5a8c850a7f415542d583312a50120290a8f2d0c349462a03412f67f198db5c4658e31d8732d9e04c6831967a9498b1c262972029f29d9f13119378be18262a5d9e4053ed78dcdc578fea785797633c652d6b9414644fd6f2ee3237b5e3733))))))
(br 160
(br 151 (br 129 (k 5 9 0x33d3d98c6d070c11f6630f1b283a1f2749487a4a93a72af) (br 131 (k 5 12 0xa15263296a4a868a1908a12a539406b6a1b5c4f63298a1a96a8aa7a9416e9133ec66ba9727) (br 156 (k 0 0 0x0) (k 7 15 0x1523cab2a4cc433e7aa2959526631b1832b4b45fa5a14a61cc61ed9292618a14b5ae35e7e0fb3117e63b5cb5a66a5b0e1e58d3327d5e2be57011af25182488c32bd32509630d16527f2b2976b2933317a2f6931b27f636b9495ccbdac8a956d5e46e631914258c849891b6ca9ea4a4a1b2af94958d5db2c6e32a5833e334963cb136666a1a4327)))) (br 144 (k 1 1 0x109) (br 132 (k 3 4 0x4c459c05071431b) (k 7 15 0x4ca92c10b198a8a524bd6bc6d2d04b4c3795944ccf4b160c9c57a62588614f4b193a572506bb06369690f4c4b192c0c46d4f26c2c47d5953d3769662e0629265de4b1a9c9c939af2560c1c6193130e1e46cc392a06d9054b5d2d87a6695c0539))))
(br 163
(br 154 (br 141 (k 2 2 0x42545) (br 129 (k 3 6 0x2629c9b3134b527) (br 131 (k 3 5 0x4dcdd44c84c3d2d) (br 144 (k 3 3 0x5a4dd17737) (br 132 (k 5 10 0x4c563089b9a926c9422c4d992c3c87a9733142be8b12861ea5c9d2b) (k 6 15 0x2921cc618b12a56b0f2ec5a97653d8c5a9866ccfe631306ec0626a4a87334e42c4d998a929ca026bc952d4ac186589b2a7a970f98a7327)))))) (k 7 15 0x29aac90f9e90d96a4b0125a92d25512d254854a4ea5ac70f618d5b5a9e43d0d41e4b3106ec04d989a4f3910189a4e265865c5514c501ac8d758c2857eb988e55a6f131832715e61c3d074c57a2eec690b1346d076ac6521))
(br 166
(k 7 14 0x109044c255b98d54236c198a72651b33d262dd0a94e4d996a0e98a122670f95c0450a62809ba96c8421a5eac42d50fb7ab68953eb254a9244d454c52d4ad0320655a970d41c31d870f8084de031349e7224e30e630f0bf2352d619429394b1b41db225ad730d272be432f)
(br 169
(br 154 (k 6 13 0x2bab5987134952b26e96b6539096cfd3741e263754b93a6697c844fe2695a6692c04a5a570912798a026cc0c52959939864bd2b49602286130f) (k 6 15 0xd72632749463a026c901366b246531305014dd7a588989af274dd076ac4c89a4e92c0c9fa5ab4a1aaea4a9ea8a2f4915c492c06b22ba57987194f525516a258830e32a2a4abda49276cc3d21))
(br 172
(br 151 (k 7 15 0x21eb530cc516a5295eae986b154487cf55b2a46e9334f53187a0683a1a1870f41e4a29f315153d8dc04b88915c57a30a6211232af58217ac16a85ea4461684498b65797ac115e5edc5514c887a276b4ccaf494c380c642bc9f878b124e81a36bd5f8af29556d90dd264a94b4d989a4f3911b6b9869395f21) (k 6 13 0xa4ab7132ae58c9c58c0cc6903bca7a58c6c5464a58c1cc6a7a6e962a926696832ad30f4de4a30e3681b653922699a4e8d9332142435d3753d3387a0e1af3389a4301))
(br 154
(br 132 (k 6 11 0x31cd78d8589434b46e4e99a5628626b527e5f64e17198d54b335d3f8dafc2a4a5354d998895a25554f499496a218f2b496022cb012256249cbf0ea55b2d430f) (br 144 (k 5 9 0x35c53e6e83ab64dd2d9fa67131554de27271871b) (br 141 (k 5 11 0x30cd562439bc949c68929a58944a7a16a53a94c3589b331) (k 7 15 0x13d30d4540d250bcaa33756cb99966ccfe261626cc3cd7959133664e2c551306a8b64a8c4e4a0b187c95273660731256a794f9390f49db23652d81a4b494e4b1986caa664fd5b30c87a7f2f1bb3389933364a794e99a6e9fc4e5a1ae9bc4d2d81889986162c31f6630f4de5615f3130c54982d792c048993d2c64e226695c52f2c64a226a794f2f0a756d2f4fe266bcb52580a7307))))
(br 106 (k 6 12 0x1495152d296a1aaa5c69224f495553750efa52d3750f2b19099c65aea7a8a81d4489967391514f56a53971ae86ca32bf61a9f311869395f21) (br 94 (br 178 (k 5 11 0x5251b6b95e838cf4b55541d5b899495764f19514404d989a0f3920e9395f21) (br 196 (k 4 8 0xa7a4b01202b7cc5392ba92aaa9ca9698c6521) (br 202 (k 4 9 0x1138ca0751495452b680cc45c62683ce521) (br 214 (k 4 7 0x92a43515744062693a433951531) (k 6 15 0x695c6926cad281a0e87a4b011ae4894a57a0e555514de2693c642d6deada333122683ce521139485ae4895e61a4ea2a63b9))))) (k 6 11 0x4b41ae89d767aa1c6450a0260d2444e32a2d44d91012a4d989a4e81ce46265a9ea4a2a6626caa29ca42b1)))))))))))))
  · exact (br 150
(br 136 (br 188 (k 4 8 0xf2b11f4911622cb04952b4bd) (br 68 (k 4 6 0x20e18783b4ac4bf17f2f) (k 7 15 0x1b69797ec11c491334beaaab11ae41f161d566868b4b359f36d2f21855abe9797e43c68bf36d2f17495429364c44bc9a6697b696e43a97a7125562a925e50531c49415154ddc92f11a86b36d25a4d25910b505b69793e5b97e61902488c3588bf30d5a2342d5c595668408eaa9254ad2473279))) (br 166 (k 5 8 0x156519b62e4a928da65faf4103614c48554834aa471204b2334952f4c12a5128d) (br 94 (k 6 15 0x14334913692d2ae962b966591584519b65fce579032a6240a149b2c561548a92493133561cc961bc8cd4bcbf4484d9470f30d73711154c5522fd124c4b72b5075c91541efb89) (k 6 12 0x5e4c8d04589415ca722d16921552bc8ada09145cb72a0944125723c9521e4cd2e6f22c4b94e6825d0b12289cac4ba690a9224b8b2ab94e5627525e15b6943448cf3792a6e37d19a97ad28d))))
(br 136
(br 135
(br 84 (k 6 9 0x13a5ea82b1266ada5667afc9897e6b8ad6099e5eb6c2cc2ea18b333cc158945534b2cd28aa1969a8a829aa632f) (br 148 (k 5 9 0x28ea6d7ca39aeaba9a9ba2ed325f0b32a3ea6335) (br 76 (k 5 8 0x25e58946bd08d6754d2f6b2c108d59912ad99e60b446097b99) (br 68 (k 7 15 0xdb2c4bf2872f1824f93a569a25e8bd4d8d142ac2234ad0cabd58d646d97e97aa25848d546b3c91336d9625f951978a6da51529b8129b45546b3b9392dea8aa88c13549d286bd2c4d1b4ea436d7a2f46d235625a48d569a389) (k 7 14 0x6daf49533446ac467b4466b0415a476454f608e2409a25f45d1b55527562354a7af6c8b04d12c752244cd2c4d1c48cd2aab1322c1bc9a4669662fcc3588ba92fb4acd15688472b34f608ad2ccd130732334b319a6196698ac446b06f279)))))
(br 153 (k 6 12 0x2349f12766ab2c3286b116eacaa2938cd2dc44a6ad5afafc4a59a69479acaea4c54d457222c575be886a357d56c6d225314554daf9531625ed64bf08e86b345edd6d2d3) (br 147 (k 5 10 0x455074c4cf17d676b25e8a966cdcc48ada0e67d14bd55eb266b4c33e764dd55ada56bf) (br 95 (k 4 10 0x2dca9a2ced4f51ca2cdd2f5452b) (k 6 15 0xa3a5f455444bb0e57a8a2b3454d5be13154ab345ab8cd2f6a33704dd91b493294ac451cd79daa683a2e9ba87595d43cb322c55294b368a2a5594a555abaa2d3)))))
(br 94
(br 135
(br 171 (k 5 8 0xa79175b5ed6b27a51da65a91b0b0b59ea6c5494f4697edb) (br 185 (k 5 7 0x5fd2f50d6b28c58946609869b12f28d1a4197edb) (br 206 (k 6 12 0x1aa51962609224c8993047b550a930c7b7d0cd44946588d31a4a32c6b26093228d72510d3335125490a609aa152db2c53251a344c952b5) (br 213 (k 5 9 0x97a86635a5972876b2d25acfd292865a57d2d71249d862cd5a5366381) (br 220 (k 6 10 0x234a19a7151a685b344a51aa949cb522e938b9337125ad5f50d862165cacd7955543a388f2cd5a4a66381) (br 227 (k 5 9 0x286635a5971a65acfd2915fc5936bd97d5a4b5ad89b919895e4b94a61650e5781) (k 7 15 0x2e4b4848d56b29495550eba40a628516299286ad1565ab041457d2e96a4fa8c63d174ff161fca96d89fa3c536ed2f5feb62ff5bbd92f4dd31b594f49d478593d4bd3f91834ac56d4bca33368624eb362d7950e57810b531ad250f2e5a49928cc130d31aaa7e948b555497a6ea1b0c9fe24554b5c4af2ac95294d1c59a86ad4c703d5)))))))
(br 133 (k 3 4 0x24ea6b4d23) (k 6 15 0x67a62d31a655982a31462ad9a6dcfc69c9c1226694658aea9eccca9ce5276993e122b128d2f5a82c58f69ccd5791c1c236462a57e54d7d354891c451a7a992a5a715)))
(br 157
(br 145 (k 6 13 0x2f6cfce465e136f0b1354cf1a6bf3347f2be13571aa66c5453d5735cc3a6aabc1eb266ccc4a54166cfd3d) (br 105 (k 7 15 0x169455310991c56a5b9225693f4a57254a8c5c9a254a1c565aa94a829519eb4a628b90d2b5bb8495b93a669f95b4c5334ff5a4249d4351749d3f4cf3eb111a535418693949e2e8aafc654451748d5888da08b921a8bac491505aa33d0d4fe52cd2128ba2b3d) (k 7 15 0x49c45dbe56b34a2a4f2f20edb4f46f89ec26ae19e55d64b8a82cd4f64e5054d8acdc6f976aca824a8d54a55937cb92ecc135d415190b97a7a41d1719e9ec266eb50b749eaab4abe57d4d86a828ba2abf)))
(br 87
(br 192
(k 7 15 0x304a921ea2a124250dbea6a3a85a5a90f424a3295545693a5496a609220db56a249d2d4c1ac8c12a66a8d08d4aa5e43946304bb2e4ab6da6451486d651aaab422b28d6875a2772ac4884a353d1b50dbe8cd436e249d394fd0f41e6ab10b94b9063051a43c8d918b9245a62c4a35a97ed5)
(br 185
(br 160 (k 3 5 0x50d0b217454d527) (k 7 15 0x25cd32d448cd32fc9d17ec1152cda6a3427d0e979466d97f350cadcb42b496aaa8b5d690d4690f2ad3f4dcbfca99523712be97d5748d4f4a93066ab127e4697b27d235552e166bdc2d5b36e1e244b96996a10248c24b95fb54698bf2d4d3848db87859cdd634bd435161729))
(br 206
(k 6 11 0x15d0db4b8b13361e2c556378b1335a64557e511aa264d5be8689825cab2d5aa8d5b48f487a465f9596257d4d5624e9525e529625592c59a424996aa3458902468b14bcbf9a8a32fdaab5)
(br 213
(k 6 10 0xc3a4f0f2d455af64496b3726ea1a4e85b4c97a6e69afcbba0f230cd4bc839189730c8d87845936b1254a35a8cf27a66b545ecee5dac5a62ed7e2fdb757)
(br 220 (k 6 12 0x49e82ab1aa30c4fb351a559434bc3cada16d324eb52d6b19a6bf2ee83c8c46a8656d0b50cbda62a1ac7375052e42c66a5d0f9189ba8e93c2c9ed6c9b2eda62726fac49528d6a48d154357f57) (br 227 (k 7 11 0x4d529144849825cb54a0a469927ab121e28d6a56d0b6992b5f8c4a0a6a408a0c353158909305aa4d24e9b8a1a5cab28e1e43c8d9190b6990f5f9a487abe919a65f9594a51ab4a144be4627a46d6d4348e1e56c86a4f0b2eda621645ac49528d6a4357f57) (br 234 (br 171 (k 5 15 0x50c4f537d2b22c3943afad2975554120c5daf723147858d64d976d3176435b6bf11ab5) (k 6 11 0x8a28b2b294d49ea1ab1282919a6991915a5414ba466997ed5132b50d34dd235569a304996a9622c4bf9a8a9a08cd2fe528d)) (br 171 (br 66 (k 3 5 0x46c3d2311a58b4cbf) (br 52 (k 5 12 0x9bb0e4defaafad2aaa829709f87a346691a879072313751d27858b64dab65db4c84a1abf) (k 6 15 0x304ca8ea9aac45fa04a69529aa8294a341c4d184b549a9594d54146828cee1d93f0b5ed6b1829b1acbb36cbf5890916ab94e5aa31))) (k 7 12 0x235414a45fa0446a7a4e8da6f99a6dac42d4b1346122fd72d520e9b8ad10d4b906d528e1e41e465ac9b56d0b699234357e693125351a2c4d12a66a43d695668224669425aa61c874dcb79493413e6da5c8d879569190b6997e85)))))))))
(br 149
(k 0 0 0x0)
(br 66
(k 7 13 0x27ccf2b6c589635a164db4c9fa1693a2aab24ebf1a3231722746d43449d0bac9755568469aaa8797f95588b14698d4f55d19b5527e8d19a3e95b951725f9b6609d65236c8797e65246879825f9b679181aeaa2b0adac6a345897e6da5f559a90f16ebf0994f99e85b4e9b57)
(br 93
(k 0 0 0x0)
(br 73
(br 192
(k 6 13 0x1591474bdb6334d733eb64d55d5ed4f49e1656e870f2ac2aee624f73ada16d324e97afc8785890e66a9a97c2d5b5ecadce5154feaf23)
(br 199
(k 6 13 0x28c8593667ab66d9470f19eab0cd28d5741156a9936ada16d32fcbda0f2310b56d538794356d0b699154fe4636d7f57)
(br 206
(k 5 11 0x1591826a846ac59a678995c8d533d6b0f2ac5a99e669725596e85b4c93afc4e5154feaf23)
(br 213 (k 5 13 0xcf1592c4cd26ef6ad92f54db650e170f2ac22e4ea1a2ed324e97afc43d154feaf23) (br 220 (k 7 15 0x49d3f28c2cccf27eb685a870f2ac5ad041624caa28ac5cb751ef65ed9b55ab685b4c51afc9fc8c2fd2334c919a69f96c9bad97368d9727f6350c9b56ef613f0f34d2385885a1293b4f1619a8ac3db757) (br 227 (k 5 11 0x33cd7ad89957c8b56e8650d7385c3cbd91616c8bada16d3216ab116559b6bf21e4e5154feaf23) (br 234 (k 6 11 0xa9b6ca1c2c4f93667d6cada164db4c5cd042c50b69aaca8a1226e1eb52fc9fc8c53535506b657c9956575bd84fc3cd348e1621693b4f1619a8ac3db757) (br 24 (br 109 (k 3 5 0x2c628ee6a9a170f) (br 133 (k 3 4 0x13f0f24e5bb4d23) (k 5 15 0x1752af2350c545454fcb7af8b741aea83975abd6c48cf79b17e4b2b625a478b2ea6b21e919a69b))) (k 7 12 0x6099e51c3cab2534119ad3166bf21f2304fc2c9b56ccf8795b26c8b4fe462c458b35a656d7e43db75727e938b330c9f28ccf87858b34cf2e4b76992f28d7e4fe4619a3299e469070f1726795b5bb4c6dafeae69)))))))))
(br 109 (k 3 3 0x5cc3c45a66bf) (br 133 (k 5 12 0x27aa093e669ae67a5cdf28c4f99f0f06b5cc9759939bcaaa27e8e93b4ca1a1e9ca5f23) (k 7 15 0x10f455234cc5067a4d6ea978cf2dcc345d3f2d8974ccdf43c365d52f158baa7a979ec762fc9627ad55052f30d165d4a0cf5375b1375aa1e698b12fe464552345858ab27b234992dcc360ec626b75addec51d234cd5b12c9b699334589b879476b))))))))))))
  · exact (br 132
(br 88
(br 135
(br 136 (k 5 10 0x2ad9a6a97e9761466d6cc1b4e33652254c5558d335cdb315323aacc9aa523aabf3113132aaacf) (br 87 (k 5 12 0x17269d0cb4afa628a2112cd1b57d4349daa91a8517e5c92ad511a6296a5f9b66a99a8f262a3) (br 164 (k 6 15 0xad4f59d27a690cf5ad3fc899a6d9539eb723c93db491b1d27a9f8cf9adf4634d7254bf4750dc891d6d9695559abadc44692329d866d9ae2cda65f90d2b59f59) (br 66 (k 6 13 0x36c5749d2869fb353d2e9514f75a46b42ca93f5a53dbe8b4c2d7358d4315a2e93a669a466dc5539a826a1a4ae4489236b357) (br 171 (br 52 (k 4 7 0x6aab2bec349aab2cd4f4ad) (k 7 15 0x1432878156c868da9e95b6691a4e9dc9eab29a8cdb8f544988dae886a5f02b793d2748d549be5659b9d12e6f90e4f97e0d79aab33d2b6cd234ee152524388f5584eb54a1b7ca33b88c66a7ad093dbe9aa256b22366a568c4cdaf633e16b5a86adaa63f0cd28ee26a8cfac8d79a934bda1691a86adaa65b)) (k 3 5 0x11e6fd6c9b17edb))))))
(br 145
(br 172 (k 6 14 0x85af6459be57a66434ad5f4655a42235d0d20862a1a7724f82545374cef35707754d5e49dcc8695a5750d4489d2b6f33b28ac3a9e5f535aba6749) (br 200 (k 6 12 0xa9907c7abd810a7a871d6f85bc767e4fd7b6a93fbea6a4d57d99d24245694a5a65bd695da671f0334a2aa974869d6e25c48dd6b4213a56a1b71be899a34cd274ad9a90d4d5ab57) (k 7 15 0x5ed2b22d332bcbb276a485b15a46b4eae26ed333d16314bf2ae45a56cf2f64fb4d5e13b551947919e8d2adbe2b4df2e4d535e7e514b55de0cae95d9a9552d75adcb4257535c48a2ca549be849df58d2aabec34ab8924895b5db8867c7c9337d736063b752522ae9da9257cd42d474d55d6d22f65b4cf4a34c552869cc2d8918a56b3f35356aa2e355d6844cd5894a51acd)))
(br 105
(br 180 (k 6 15 0xadd5cb723aa986aaa75b2ad7b81931578c19aa5ad6d6b54eaf3753d0730aac9ab0b29ea4a62a19439ec7cbe8bee0d7556b3a4dc4fa9f5766abaaca7b3b27a27d9a475594f57733) (br 170 (k 5 9 0x76a9916c9b3c42f06869575ed3366911ba90dacd6c55d1f99c1cb68adced1f49ebb31) (br 175 (k 5 9 0x35c972769390354cb562851c2d3b26e3ecf0d586ada3695a4696b31176adaa707) (k 7 14 0x6d224972b7a166d074c42b53d43522998cf4c50751907cde9499971685074c4f25123a5d65225ccf41d31dc89128f4a47d8f54d7b40f368d20e98ad45ae6e9393767894accb5c28ad436622d6a9dce0f912662b50d0a4a9a06cf41d31c88599ae86d6cb6a1b3141cf241c67d6481ca51d469075ae1c5ecbb5ae6e939594f58b5e4d7436b62ccb5c29354de0e2064ce6f29206a99165a8dd9f7d))))
(br 155 (br 90 (k 5 8 0x159306ba91b6d0bf5f4e2ac92a9d1295658a8fcf462a3f1d) (br 95 (k 5 8 0x2bc819034b95257b145db5c4ece21c96ed5116cf) (k 7 14 0x2aca1ab23349d1b52f5513a12e62b349daa96c5593b47eaa6f183b4862df67aaca6218acd566aa42d2bc88b925489559032acde5119e5d972669ae2c693a7ecf2ccd524ecd23ec32ed2e651ae62842b146aae4d730cbb3352e791274fd9e5c9766199a1459b24f592a58a40d3f6b8c535d56830e24492a40d464468a19d43144da262c52b52237ccf2ecd7335568d))) (br 95 (k 7 15 0x98a34bde94989aa5bad4576b65999e98911469592a9332bd8a5bd5449d2b6793340e6259e4420627ccd2767a6215ec52deab8715535eb649c889aa5b95b03678bb59df498ab6679274ccaf2eeab732662b46d2260623cd55797769) (k 4 7 0x2345652946df45d2746aa52be91b0d))))))
(br 92
(br 106 (k 6 13 0x20531244d343c1e42db697121d8d5f55a0f25d0f44995eadaea3a15e41a692345531d6afc9512315f0f408e2b895510369a89551c75acd21edb) (k 7 15 0x9e99a6d9c45a59a36c61a6d44914c4bf1866b88fa0657a7c66c2cc39481529f669b661ca6e28116a38855a1e3cb34bf2dcdf30d02988eb350db30cb7264e21bb1f2146dabd03408bf2552220681d08559126d8fa38882dd114911b65120443d03692d6a31d))
(br 72 (k 7 14 0x11d18a6b8b3699565b9aa09aad354c53c881444d54ad6434caf67834d0f4fc4434d0d43d3f294758a558c534cab2756e6aa8c2693a5aaaa0b746b1495156ad2d45d94854ca50216e69ab4955d44f8fa4e95a46b143295a3e91aa9888adb14b52ae3a0f627a5645ab43896e46a74956aafc5b98a5ab422dcb52649d8e91da89022669a32269ab469ad461451c8aa6533d) (br 76 (br 136 (k 6 13 0x43c2dcbb0976eaacd343d8a54a8c6e9e41562adbaa362987751371e4ad558cf8789f28ca72acc312918c8f55b15bacd19a95093acca962abeaa8c52cccf55976db) (k 7 15 0xf2beb4c99a6eab18a6ad545698b0f18add1b64a5baaa8ca33cd54f46b986628af5a8b544d64535badb0455ba4992e69a249529d5e20649aaca947d8acd28d4443cdd518b4a5c8d1e4d343ca6b759a4dd359e8af5246299add6d94d2d46ea9a66b2b3743c9eaea6ddf5710af5a99b1d35549b09c45496e13a2e8f25692b555a956918c315e3cb345796c772161e335ba81)) (br 64 (k 7 14 0x2ec46926879763065c75a4eeb2d55f956b5254df3746e96ac30566aa28a1ed54a51d41d6a6eb6c6197656b340ca51e94989468d5f8bf4c4894347d1e5561356793ebf30cd536d6a33488e95b91e4b5878792d64636cb5335baa9) (br 60 (k 6 11 0x3552921e5f96ad091a2b6b23aa3b6117e61a1e69843afcbb2acc35685fcdc5bb4cadc3d526ec44868ea186a936d1a1b6a93762331) (br 56 (k 7 12 0x2d4bb043a7c4e92ecf6292a5a4dd2355a11a9d2b5aa30d6abf18a5a9badb21e6aad2a6a6a6e8d546ac2cd0bf4f4db0dbb8a9a9eb76521467b2dc1957eba99b371b630c8727d7e66c3c3299ad38892334d7d2d5aaa9) (br 152 (k 6 13 0x2a5714a5113546e8cf30c9d2d494b8a4a75acab12a9468a9274b5a6846ab446aa622274b56aafc21b29c8b2ac496ab88ea889bb751295a952879badb) (k 7 15 0x548a92ddba56a34c511a28952d547416b290bf334db28aa42565262e5494e2453512c894d314c3594686693a8d2a4b59a828c3c28b74b58e85129cc32ec91a1ea92d5ab5104f91e274ba33b148d1ed7e11a63da92fd56c55186184a46afc559ba46a8d5a2fca311a43ab5aa354ad4a85194e57986dd2545fb55b60cabe91a09d28994692357f3717e66b4c224cd52591328bf28efa2fcd530ccd46c3d5311)))))))))
(br 136
(br 84
(br 135
(br 77 (k 5 8 0x5e93ab10892c586699e46098a9517aa30c34ba66558f2db) (br 88 (k 6 12 0x1839119e6097b4913a5ecc466afa9693a5e9c46693a5e8d44b97e5999e6093133cbd3893466a5a3a89a5e93a469641765a0db3ca5b312457a46a249525abe97a2ea52c5) (br 154 (k 5 9 0x8d5b44b8f659982679f4b48f660a9a690cf4ea5213f695058acd25e6da5331) (br 44 (k 6 11 0xbd3548718aa318b619ae51982629aa950af25d865e99e62b6c619154c57a629832f09720cab254a21e8bd328ab2f4f246a5acd) (k 7 12 0x1b64c99eb32a2d72b7311129892e5fb1435d7e6799a2daa2d045689a3ada57d0f4558eb2d62859a63150fb290a26b682bea5ac500d842d34154d3351cfaa2a625257d5a52d62931224b4afaa0b149899a282b4b352d62d842f8d1ae6990e679464a895b0c87234bd1863d91aab27d7e23460a62bd2ac988f69f978469546929ea89f5b685)))))
(br 105
(br 138 (k 5 7 0x25e3c99127d9a33d7f6909f66aea33d7e54d4397ccc47d3e2e912a3) (br 147 (k 7 13 0x8d64458df5375044df2247cb1be8b196a824bcbfc68dcad8a9a87914368a1311a9b8b196a8249276a1ab62c4bf4bd5bab941ea92f2ff864dd7d507624ed8b42d5bcf8cd2ff1a5b0bf2c65a46a8291086df591b9a6f33) (br 129 (k 5 12 0x5052d1314a5623c8b75f99b3719b0b19f171625f99b432771316e26ea0d5e632f) (br 150 (k 6 10 0x1126290c97d440117e4ee2697e34aca5e8999a5922697a1451a269b20e98871224c5b4bb2194c526289e485533772196b2b1) (br 168 (k 4 7 0x2247d29a869135652f99da444e942ca5f41) (br 171 (k 6 11 0x8693e8d12f85a879130aaddf4b8ab33725eacd04a6a5ead93554d3b53543b4b0e50d69be94dafa6f33) (k 7 15 0x15f29aadabf875f494ab337664ad95f1ab87468afb0ea9ccd43c890745d2fbe95f56c8bd666f45322469bdbedd4add046149733f22bea836f09bf251268d6f47c9b4e8895887d62a52336e219eb71dcaca6aa9c1cd72eb37536676914741ee6536be9b8c54a58d2f66a9771f11262d848698ab1a2d8c57d1a57f2241ca6d7e6620eb9d16fa23fb54bc4da74b14a46bcced35d)))))))
(br 95
(br 150 (k 6 10 0x11551c62b065352fa8a2b610db2ed434ee2a62804454fa1355a4498a1748d1a4878d2623d9824498a6788b2bd2761a14c299e6094563792dcad2b1) (br 160 (k 5 8 0x55cb7c0cbbac28f95e2ad771513581a2b5113bab93ba292327) (br 180 (k 6 10 0xcda8cdca72eea996255d772296e538b6a9b9133498dd4bb963599bccca997b2bd332ee6f151712eebf45) (br 185 (k 5 9 0x6d9473755d6f25c28adb3355b9bc0c62abf2713729db6bb) (k 7 15 0x12a44a52336be4cca322549dcb5e24e5dcdc9dcd8228fad73370e8d0a6ab2b0e65c96c5759995750d5993a8a575271b655ad757312871b65898abbaf9438ae444a465262a6d7c989128d1e666b7abaa89512775f8ae9422a872ef12a996128aadd64c6e65294566f7d)))))
(br 150 (br 75 (k 6 11 0x48c554732e66adea8931c1a27616346288d3159a1a59e5b964629869b0df5190733c89cc6ae4c4b63150d44c8d335221866698a4d236d2b1) (br 65 (k 4 7 0x455071ec9f4348921a8aa9a2c6623d9128d) (k 7 14 0xdb17a6099a58a6244d7c5692a5891337136137152278d544fa17a7d30d8a1d50d314b14a8cf30d12ab1122627d186c516297a26895591c454a35699a4a912314952255651161a883ed862a30cc14499130cb722459c69624289b0b2429367d0c261b146296295186895596cc690a2256217a58872594c48955994584592162a186609f459c6912588988b2651f4952255679))) (k 7 15 0x25ea3a634529a9ad4466ac24dc54a68cd2ec9c93a6655d5145533b48ad1749d28aa89be93b3430d276292aab2896d3354d254b1a4ea8a2a81a5e82304bd334d719a4a95e55e8a6f8cd93a0697328952b294ad28a9be81946973c91541c7b27c8906d92b0337d276295e589aa37d865ba5d0628ac12dcc32bcdf49d030cd1f5664192a44aad1b37)))))
(br 76
(br 110
(br 147 (br 204 (k 4 7 0x2acad2f46d99a631b78119a8f09dac99a79) (k 7 15 0x11d60c2ad1e318f2cd19a34b02db07919aa0a9a7fbd987277a70c15897a6299a43ded0d489374be1e1e48f99848aa28f1626de042eb22869e6af591b64359a434d298c8f556b3a914e1865eb6cb721cc65d455d5d58d6455b3487478588ea4ea2b5917a91474cd3c843eea8ad66ab49)) (br 129 (k 6 11 0x23d5acd11e3891ab126c58b4c69acc4d94e2ac8f36e1631b044dd1725d565189760966c51731ac44aa35d204fa2f3a918b59168c5147a956482c091321d1748a3abd) (k 7 14 0xdb33427d7a559665b94f22582678a766a8c8b16eafb0e4bedeaf2b22de5e2b59ad31136293a29d070f285c9885308791cc61b78d3153aca92a336ca1cbe2a28d131a67936cb128641246ba15fabb227761d0729d4720ea394f7318a5694e948f33766ccc34cc13c8c334cc53590e678bd314c15195d17a67d6469605b66056f574608d2975888f14e358e247d0c7d3159b0f)))
(br 105 (k 7 12 0x20e8aaf44f89f4742d9172f5ea1c22abd2de5e6b0fa790975597aa310733d7b130f66793617a29076a18d2710ca595988d6286d12e2aa3512b10ba2f4f20de93accb741c8928ac8a4e9733d6233d3389ab411e9f12e83ac4cf568b23e855a4e9722e3bc1ccf2c58acd) (br 135 (br 102 (k 6 15 0x20cab05431515b4ab29494495a06ada869790637ad62b55918a951f75a35cc51c495c08c5318ab27d1f410fa94a34568fa4a98279) (k 7 13 0xdb166b10b36daf45e946d712e112359668d1b45915e519567d255b66bb042acbd2b4b3305b611e49accc1ba8ad4392a14655accc197846a3a9730562c5029006aa55487238471e847a08a22c4b62f4c1328b11632941956cf)) (br 85 (k 7 15 0x51d4d4a53511b510bb3352b6f57599aa28ba07590bb18d1a566fa328f3450c55657536d2f8a862974db2af9118a6ddee4e28d6f2ecaf49d03a2d04506062b4898a8db99da41ef3685a3a22adb28e835f21a565275058a569273156355) (k 6 9 0x1551e46d8d257ab2bb55c6d8f256557305455899b2718a608a7668468baa6b14cf335471509d2b4b32c58a5b98303)))))
(br 96
(br 148
(k 6 12 0x455514cca18b181a8a99afc858ad1347d3148e3177a4a97b314956f462534bd2351228a98e0ccd2a359a7c3c5195e6f9474dca72de6619ab119a97b0c97af61edd)
(br 164 (k 7 15 0x1275445da4f45455335a466844aacbd30d22368b1dcd5f556ae5745b9b77361c9ada666476a2224ad1448d10eafa76b11569310e93b6e0624f4353d1f4ed3361d558ab74ab9758a83f922ab2fe4f4118a17edd25c9b2bca725ead19ec515a62ef48e17a791d495c88b130c24b3c62334bf2a2db5669e2fcdb4bc98a2aa2d65130f) (br 172 (br 44 (k 6 10 0x16285aa72d554a78b142d2f96aaaab0ab1e65a9b95a8ed043f8aba66ab29e4e37d1549cdb30e16146b1146ab628a349d335bb745ed4f8a9151551211c89bc92750c35adf0b588dd506a30f) (br 68 (k 7 13 0x5155140c235aa5e99e1348d5884aa34de428f32d20628adf33cc59690b476be29b2daaaac5684716c979689b2f47a1354d2f4ca354b126cf21bcb15bd1b0f24e6291abf16256936116b15194e2c48d0ee459a422eae51917b493d562bcad11aab29d7a1a586dd) (k 7 15 0x314dd2b4b112d628dd5b52d8a9756752d6156d474ad58cc48a8bf3758a21563911622075715a914cc58c3c8e2b4351f4c5de8ab2fd0f08d5595e569865bb746a8c55b4eab1bd897374e779087d0d334b5534ed411436e8ca56cc62a1274697b311275b55d2f662650d498ab56214ebd87a6697a3752265075155ba668d44108ead1f49512245546999cef279))) (br 68 (br 212 (k 5 8 0x2fc952c4a1a66a6a62db44c6da5e99842b6d2f879336e86ecbe5a2357f69) (br 220 (k 6 10 0x21eb125487956db11abf44c2c702dd12d40d0f375622357e17f0310b0f4cdb643cbf3765e3762769) (k 7 13 0x4b51a08dc1cb5566ea1eb12545899e6aafc55a1e604696eb6c4ed4d96c4c81a664bc58a628d968235632d4b8c523b352357e16357575335452d6e82352e8190ab111abf26629b554b93342b6c54d4329e0642cbcdf87da45892a3557e655316da2630248a3a98a5f0f5748ed449bccc53f02caa62a8cb6d3c9))) (k 7 14 0xc68ea5899185941bccb423a9e86d5c2fcca3e98a208b35112f2c65a235352dd7e2ddbb3311a5fd1413475c88b136ccdbda9f0f0caa3a5e91a9acc44dab49a965620b798b7441164ea1b4cd2f4411647d1865eab49519a26db62a6dd1f6ea8991c334ad2f48d589555762a3a92b9111a4b95550dba732aaa992da0c36f279)))))
(br 68
(br 88 (br 150 (k 7 14 0x187143c1a26c8b3d0732a34b74aaada248f33125653d336bdbac98c5a67935997b45e0e24663591932cd07acf6433d07a2b2a545bd34899b3cdd41eb21e663c920ec28aa374b341eb298ee4a9abeab8c5a28c599a8650c62a8733cb943c69312aec555543b7897d14911a56d566a22073716638ced4385da420e98a57599d83492b3baa9594c55d2636da39474dea260dad6468779) (br 110 (k 6 13 0x16f545576055d0c599b7c9730e48a3a348bda1eabe055d546b256436e044147772d495947469a48c1a5e911a7132728699a6a3889babc690da91629a62b57e4757b03) (k 7 14 0x1316855b41da6791a791043accc0cc5a68d079235a699df446897afa5e95b4515b5d11b5754483ccda76928abe933514f22ee5eafa56a3b4555d514ced294cdc0df2b57a9da2e9490d67d15516981eca32b68ad355957514554d4c52357f55031245ad56955be84bcab48ab2a2a63555e8bd36a3a34cdb2fcc33c861c746d2f4ca28d1b0f))) (k 7 13 0x1a6bf678bf44d86ad1ba34d2d13b4ad5e56956dd978dd33d0e25ad3266dd8992757ccf13ed35faf44e90e27cbf578bf21c975995a2ccad498dd6193717e419372d43c5f90e89936dd5eb14538ad25c95274a75f946d5))
(br 64
(k 7 15 0x12d4dc4b5628a99a4ea5c15ab1669866296edd19a26c8d58c3c2b49d314ddbc8ab25cdd2c8ad314d59890f5544b8c5126632d09b314ba22a3add11d878d5abaa299a5b69589a4569ba668b72ac752757a4c5771b432a5c5f96e6693661b7451a67070911b4ab5064eae93187a5a83a678919a26d31328b22dd5b69589e45f9622c66631467ac61e25dbb29)
(br 60
(br 88 (br 110 (k 5 12 0x9f21c43d33568ce47887474e2bf0979d8d34393e8bb34a4ab22f92748af4b717ac30d297a6729) (br 131 (k 4 5 0xa2b4d374ccbd91a38a1b2d) (br 152 (k 6 12 0x166d32ecbd36cc30ad1ed1d698914696e1486abf21e50487a6769699be6d9865a50fc490f5069243d37949c4a0a5b0d) (k 7 15 0x17e5bb4ca2aecdf55d0343c3290f4b86a26ac22c8a2a4e87a5ce25050f36a1b5b087a5d7f7719334265bca5226696de6d25a6c228b692b3bd68411a482dd4932da5bd1489f19b491a856eb236b42ad2c369145b496956893d0d249a25cab4d48d2c834d355eb4ec1897afda4b4e24b4ced494a4e215969d6e1a17b0f2fd411d6eeb3)))) (k 6 9 0x87a4e18b0c5f8d356af451842e2abd34d5a4eb7429d8624c69234bf558690c4875697acd19a5eb1a4e8ead5))
(br 56
(k 7 14 0x33cc32dcd52b5753344993a2272d4cd0f13abf376f651557c894556d513990fa79174fac443cc3468ca21e8d5e8248d26528a8d2a2dd58ca424aa205246b4ed25a5a549d5f5f4654892f334650ca94afa4a51ab187a8349)
(br 52
(br 88 (br 148 (k 3 5 0x1553346d434dd) (br 164 (k 6 11 0xd3544194c52eda7690cf32c3d5515f33e1e3364f4121e99833d232755d694cd0f47933b589ac9eaadd) (k 7 14 0x25d7741f7ac2887892754cdba0ca75374ad276d2e4e44968d547535b4cc440d2dc086ea82aaf06eaa299d5d591d886695a6e98a911d591276d2a8964baadeab94687848b76666468aa889d3346996ead31499a1eddb4ea4aaa5a245bac89339897d4d49d21591b4e2411e2c974656e98a226dd434ea4b55a2fadd4e9bd6152a15a911ba96a3a75276d379))) (k 7 13 0xc52b4d519a6a9642354143d15628ad6e82eb755f29b412359a6ad2415e4da7cc32dd8a5655a6acc427cc32dd8a3292a1664197e4aaaca3668bf254a314d6ea8296b355a2ab596ade417e9f30cb76289f2ac55b0d9a6a8cd18a8aa635956da45f8c356a1a4a8bce9446da59b29))
(br 148
(k 6 12 0x29abf34d0d18a67986228baad0ab1647d46ad2cd1a615abf34c6d46af40b23ab4c494dcbf3285170a6166698ad2d32ae99aa3371669892e41c3d1a0b24a8930faa897a668d1d5bab1)
(br 180
(k 6 9 0x17eb1354bd0ea4297add091ab9aec54345104ed652f3357a6a8652350f55423e06dd5042458a56866b5291328c53a9454ed656259)
(br 44 (br 72 (br 188 (k 5 11 0x16b23d5558873435464ad644cd626297b7506e8dc8f58986559aa4697acd25b13) (br 196 (k 5 11 0x25e3364e81a2add504545154b44dc3d330c74e2c44d18515544c5bd86297a61b74e64ce9f59) (br 204 (k 3 5 0x5e8badd5052d) (br 212 (k 5 10 0x99a2add25f0f50493ac6aba66a298a375555062a9686b5979ba82dd4b6a359) (br 172 (k 6 15 0x354bd0ca868ad69a864d8cf8596e2a91346ac430d626e97a2c59a4d17a669845e8ab30c8d2f59a6ac54a0a2a455ba2dd9d96b141cc5d5ef822f59596a8351) (k 4 8 0x5f45d64e81a2a66b74ba8ab97c3d41)))))) (k 5 9 0x10f5f5552badd504a28c4aa92b510aa2498a434c52a2c0b75314695a3753a4b52b59)) (k 6 13 0x6997eb1354bd0cf11ebf30d6223c46a449d1b59a4285fa5e914757add1626a99b0d0afb755548b14950cf6297a4a9aa510bf588b1669765e86eaaaa0ac61a2aab16292a61))))))))))))
(br 96
(br 148
(br 95 (k 6 11 0x2342a61ea2a2a43606c5374a1a6a5485ac3d8ab122a47d55506064ee66314a94d61ecf133a1abe24c97628b1548548dab19ab6c8a8ab81a66b7) (br 135 (br 94 (k 6 10 0x79374b5103af9523366a85e8d5126a3361637552371123895a6e959599513ea628513658a5ea8a6b55) (br 129 (k 5 11 0x4fd1d4bc56a3a189128692e2251a5aac4999125aa1aab2569fa66cf) (k 7 14 0x66a4689aaca0a2697b6c5ab3c6da7e97a46ad93685897b6c58aac9b44c5593667d6ca2a5f0baba4c9fa5e25eab264dd36c9b21689a46c333eae850cd5892f8e8a93a861b428546857156518de679be6719a6db3ebaa6a85aa29715667a1ca7b5cd257d514d46dded233bd245a891a5f575dc335128696b4cef747216a88db2c6f7372d4d22264aa5d931325ce046e98462a16cd4574236ccf26eab2d70eaf))) (br 110 (k 7 12 0x44d3911f4b91744e7225d17572268ea1aaf21a8ea265ea7625f0b45d13a2b7c2acc366a2608dab94e5ba4cbd51889a5f57634a3578cd4bd136fc543599a6da5e4be1a91947899738eccc21a8eaad9a5890d2d4c550d514765e4dd476d80fe6feb55653b362f3f) (k 7 15 0x4553f1b70356446aee97a72a891737e8a9986d963035453f4ce6eb515189a1a19a9cc0c6dc55172731d9baacb09172070d5351d6d9395f475476ea4fd515165e36cb14bd6a2d4cd4691d2d456a3b75272a2b352f4106695a2b35d534ad3368a86a5eae5155e5251328b17435be0cdaba5caf19a89b7e2a335830bb3361ab19f90d2d66723))))
(br 156
(br 95 (k 6 13 0x751b73512d2b50d2272a548eabeab20d24483220952acb755d2b66ab123ea4c7429c392c447939461f66a40d274cd6ed5) (br 110 (br 94 (k 5 6 0x145163590b7ace845190758a277d0fb3534258aa31d) (k 7 15 0x187155445baa661cd45a8faac99a3ad0457cb72a4cd60541d68328aa56916b23a90d40d13be82ad234489749cf254954050b52a95a1a8643696a69206b0d64abad2acef4daac2cd9aac444b42a88a34cd51818b12dcdb8f8cd546931d)) (br 90 (k 6 12 0xe286a829aa3a436eaacac496a8245eb2ba92d6ba8c9baba26a8296a1a8e95adb1324dd038ea5491a5b13) (k 7 13 0x4d59aacd5d030ad8a962be8eb3b2b24ca828e8cd2b48fc752f372b2b48ea0b4cd36d595a5aa2a41d6e2be9c4acadc34afaa0ab26696c19b712db42beab39f2826a90a6695b6919a448e23a95aa358854936b48da51ac458b22acafa3ad05572d11d6f95e5891566a2626a58b345c55950444b35632d2928fc74ad4ba6723))))
(br 164
(br 160 (k 7 14 0x4fd2323b0f34a87c9ccab0234cb42361e234994354f5589fa4e8d265badb23a47d0d235353551dc8972bf23e39a1a091c551d5598a8d23a8fac44ab5499c8b342ab156e90fbe8bc92a62a344565491b557d96a3b5921e50cd596a7e93cbc9a850cc59899a48e351a22a55e4e9fa35356e8c5be88aa7edd5f4eb75) (k 6 15 0x48ccacb4ad3746e9d46eaf449c2d164ad3165aba90f6eaba4b4dd5ed644bd5946ae34d16f48d475461e93cd45461eae8dd9fc744690d5fa3ad5))
(br 168
(br 160 (k 7 13 0x4bccd04692acd1f7522c4e22caa5751ba86ada51581165b6968d25f88d3549921a4c9a59a3348fa06ddbade45a8a69a4991665e1c45941eeb69034cb4ddbc91d06b41f5acacb4b35903365aab30c5a36d59288d2228dba6a6a8e9aab9) (k 6 12 0xa905a5a9ba122dd2d57a124692151a839076ad64b4962bc97a2a6ba2b2a96ecd42f48d5bc25409aa0d6815bef25dcc34bcd5acd340cf8195e5eda4b587a466ec742d63a0b47d475aab9))
(br 172
(br 152 (k 7 13 0x2ed475bd232bcdf54c2ecdf9daa71328e8ea0f332f2ada668ec0c968dd4b76a4b5754d6f226b692351d2b5752268191b2d58c3cad94308d2d563756652d87a0f27195555ba6465a50cab43d7a4b50f505ab15) (k 7 15 0x264c545428b17ab95e91a0e2ae6f95e51b74ad5f62a5b61e22add8183e9142d18a3e9a57d1d441d17d1936589528d3565b7917996afab69075151562a3a5687d6e84685a1a89b2d5b51d2b4dd1c8ad3749231533610bcc0c4cc5458d15ba35adaafac50746537462a04d5968d6a5a812bd35569038e96424edd2b56d32b2d2dcc3408cd5b5326aa3ab9))
(br 160 (br 180 (k 5 9 0x23ec50958d11fbd96ab1058c0d4543e168fab72f2068e90355e1ea2a3f75) (br 92 (k 6 14 0x4d52d1146953d23474475565f9273156aa7b6c6e979c088a5e499374cd634c51bb155f4d211d232f335634c51ba91c5491e57723aa3b750995597e879aa9196d6853549cc55aa9f2f) (br 188 (k 7 14 0x939950d169e48d374ad16218a811f50d55822aacf29a86e92a39aa51a6ab34314afc8afc18acd2b47d1cd0215a588b4968fa455f4f212d1f4ad549157d34a6a5ed910bb868e65a9e51a2d446aa5aadb0f23e99a1b47d4d4d2634569e4cd5b51a3a88d4d5bb7511a23f6d53459314456f6de96aa2b747d434628fb916d81deae9db14956688d3147d2546292acd5b6ea99) (k 6 11 0x4bc5912747d8a3ae448ad8498a8a878a343e2a628ea22a58822a8ab1628e2cd2fc8f8b29898a588d58ab6c6a895588ea3562a62cbf52a9)))) (br 142 (k 3 4 0x40d3f27e81a1f69) (br 166 (k 4 8 0x18d31443d2d376265f8896dde4b9) (k 7 15 0x44d6910d1b4add690d374ad3172a3a97a25b950e2752f6d208a791d4923152744ac4195696544d6e8ab0a758a5edd5eaa4b90bf2c44da4f716b5122c90d2355257572d514f8fa26aa8a1da5798782c6d289b753743c87a2487aa4b99fa4f35)))))))))
(br 92
(br 148
(br 143 (k 5 7 0x669b66ed5c5f9516ed8c28d625b96ad312e59a6303) (br 156 (k 6 12 0x85ac551204b8b42b0aa28993585a2b570b36ea7a2c4815e8dd2cd0a34d2644d5f8122b3b15169aab032eb41) (br 129 (k 6 12 0x1622cd56cd2ecdf1be3c956c5504d718aa0a5c9fa622b4bd2df4e4def62b512d319a699465bafc6295a6b97e699beb5) (br 153 (k 6 13 0x5eb4cabb7454932669be2a441d74cda4937c7ae6574cd2a55f0f48cb706eaf5951d6631519a37593334dfc785ea14611b7b764ccd2eee71d) (k 7 13 0xa8a62dd2e2d0a6337504b50d34997b1748d3b1864ec56a9f41558bd4bd5944cdb30c34b35ba25caf2ed3f506462bcbb5f8752f5a715216898831f5326f8d726489a56a349861932184bf6d8bf58d5d0a53c85a7c8a99a990d2df1554c4d2ad0f2aa87a6ea169216248a146f9225d1565393e531be9599c6f9c44899a9926258ab42ce9e9893ea35e86d9ba851a6992b55f0f)))))
(br 160
(k 6 10 0x3748a9bab6a9a96a04878a3d665ab129ad547428d628a89d37483aacbf6d8690dd34c0c6ee052dac82fcd3030d33b606eb39)
(br 164
(k 7 14 0x42c6ed8448efa41d3f968699565fb4ab1b49036edc45c5a66d9ba751a66697a6eaaa990d319b233748fa175558aa238cd42bb69699565f9bab0aa31d162aaa5a2c4bf91b54c695a1765a6e88fda5b92f262cb4dd5e8dd25a676aa6eaf6b22dd0725ace93a5e9bb593aa9a2270f40e6a34cb4c3d23272dd8e84bcb52326b69555ab31)
(br 168
(k 7 12 0x123266d323a4770edd2b26e97aca9ab372d448d155e923455ab2d2463032334cb53766b551ba1bab11a66a375691691b8c689d657a2f69a574bd1b6accb54d6a8d3113b4c3d23312d08c262522ac8a240d1f40962dd2d63b31)
(br 152
(br 142
(k 5 9 0x36d5f3f574aeaf4b49ba5a95d37d7b334e51f1ba4fe1f03)
(br 106
(k 6 11 0x2b59d24687d754d17e60d62ac89fa9ad343cbf899b72d10f588db44d15c4ae243c752c6b29ada49393669b4234d3526cb758d54534eadab42b5)
(br 166
(k 3 4 0x2aa998c354e5abd)
(br 154
(k 5 9 0x2d4dd5a55544c83cfd2328ec1ae691a266dc3d27)
(br 94
(br 196 (k 4 6 0x9cc4c97c3d0712d8aa2687a0f59) (br 202 (k 5 9 0x23f694b5395e46998ab6a863153e57d395b5433156261a5f59) (br 208 (k 4 5 0x2b29cd546998a5ba4edd) (k 7 15 0x6645e76add7045d4db4bed39d6156d16dccd552d21e8a9992be91ed4c55c5792c59d6e893e656d5c45b9639daa861e65792c65b591595b6d221e9ca5b716ef1436e1e81a3e8994351eb3b927e8a99d2c49cdc5ba28e8fdc65a566abad))))
(br 196
(k 5 10 0x429b662ab32d35aad21e9cab2dd27444d4336d5996b1a4cd595690f6353a5d159569ba45)
(br 202
(k 4 7 0x1ba96da496ce44e9bab6a865bd64c5)
(br 208
(k 3 6 0x43d276eeb49d1ba75)
(br 214 (k 6 11 0xdd574a1a8eb0abb2d0db3c98a3a879604dab69ba56ee436d9f28e5a568a36eadb3928eb69ba56ab759) (br 34 (k 4 8 0x1595573ac695a6e975c5) (br 46 (br 220 (br 192 (k 3 4 0x23f5d3752d) (br 48 (k 3 5 0xaede585634dd) (br 198 (k 2 2 0x2dcc5) (k 5 15 0x48d1faeb8adaa1e3693ae695aaab7a6e8879ba96dc73a79)))) (k 5 9 0xc6cb4c6922dd0db44e5a28dbb395544b4ad2755dd2aea1bad32dd43ceb0b59)) (k 3 4 0x12d5749d17edd))))))))))))
(br 88 (k 7 14 0x5651d4d46997f715848992385a3a48e3e4751fe191f47762374bfcf96c6e9565f91f919715865a247353551d24696dc78617e66a7a89dc4d5477624b46696edd16ebfcf9b44b469af6fa246b4a5a6ee0c6eadacd36c34e1713b898367cbf36e6a2ccd721743acd5c2cd854fd074dda6aa8839aed39691f40dba23a83b4d0b55a8c8fa3a81ad640d7689aab33) (k 6 12 0x25cab1a5b8ab28ecdc6aa3a9aad5552e2accb42fcb55552d6a9ba408dd5ea6a8ed84227716e9a6c490248e6a40e3a71)))))))
(br 76
(br 88 (br 135 (k 7 15 0x21ca74dcd719a2a4cdea8a95749ab369233606428b53757a35079818c223c896690a4b8dd2f50d335522a5ad2f5691d7a218430d158d206abda78212eb31866b17ad723ccd16a6eb1702314cda0aa2690cf818b62d52642844aa35d0a46dd1cad5e86b4348f57e1c6197a4d9a62f55221455c0e2e40c9734d2683) (k 7 13 0xb65196a2dcd751d17a2b4c3763e5ea7619e59ab6d32168ea2657a2edd5068b631b6b1ad6555412bb39859695cd6b48d5b8b85dc8d556f55b4e6263757756c6ece6a286d5c5596a9ba8224c852f62e9da461772386cfc35da691a6e63c858eccc4fd1350d174bc67c7da636c44b4d6a314db3366f03)) (k 7 14 0x154cd37421e8d434a2144ca3347d6e90db496b5124687aa26e85ea1f7127a89a5edda2b7aca8aa3e8b53747db09c43c8651f55633646604cd6e9592b56a8111a2dcc33296a910dd47f22b0a923751f58549978b5375b6336ea1f4cd3767b41))
(br 156
(br 88
(br 152
(br 142
(k 4 8 0x1469996a86b4cdd23f2323f37)
(br 106
(k 4 8 0x12d50d3b47d2356454c4c5a8b52b5a70d)
(br 94 (k 5 8 0xd349d474eca99b69dc1d030d391c4c28e2e89a0f59) (br 196 (k 4 8 0x869ba5d16b2d25a455a496e5555) (br 202 (k 5 15 0x1462289226ab23a8b24495b2d05b67ca3969746d27434d5996c3555) (br 208 (k 4 6 0x36cb436b76e3ad24e21add1656e75) (br 214 (k 5 9 0x4dc86b4c47cad2e8db23051b4ca9b8b7455d5f50c93a878351d1fb8cb555) (br 34 (k 4 8 0x22657a9286a3ec334ccf) (br 226 (k 4 9 0x16b7196974b88b46d0a9b8b756d2b30d) (k 7 15 0x1034b491a6e428654dc919e53a56a1a5756a4ddba2f6afa879d227cd724a3a3e24b3e36947a56058596dc5550c1a4683a268fcb496c3436a8addb8ee430d56919ba6d9762dd7e7525a085ae9949d2b50d1a6dd17e249d6e22d))))))))))
(k 6 12 0x27ead8cd2f51db4844da53f56cf25ab4c85a3a33cbf8f96b3710b2d57a57a269d9518fc8c4d59abe8cdaea1a5797ace9239dd5424e2e8695e4757a436762b4b728cd38fb74548dd2b722ba99b41))
(k 5 12 0x4f4dd348ea208fab0b2a715445a57e5a8cd4f646810d26d99aba8eb41))
(br 160
(br 72 (k 7 15 0x57c91abeaaaa6b5d25a96257521a6eaeaa95a457d75bcab6d4eb486cbc51e5a93d648f8c33165e1a51f2359a15f155453fba91d21a91a2f3f23f511635d6922b4a34995f0f19e6697e97c0d622070f5d433ccd81d5e7b29) (br 148 (k 7 14 0x174cd12fa2a2add19b0d4f497a6247cdd4bc5166a7b4d15b5a7029f82c9378187a2a5d68b7d0df30cdd978a2a7f310c57dba8df30d9a8d2ea9e9d44c4cdab91db491f32236df51d256dd1bacd36d2fa291f19b03a88cd206a4c752329e48ee66dab681c5e7e32297a7abaac7492b6bda1691a569317f032be1eb112f86a3a2fccd8192342caf17f03878bf5d4219ba9db362a81) (k 6 13 0x56c5c56b5b55f69713914bd7524ea292350c3c91fd2d4d6d5ad5fc885691a6ed5d47586eb7924e48d0750d0343c83a1f274ff2297903376eb4925ebada496aea87a4ea3ab759)))
(br 88
(br 164
(br 148 (br 129 (k 4 7 0xafb4c5de66314cd34e7eaba5f0f) (br 159 (k 4 7 0x12357c5bb746b99e2a58a6999b0f0df6ea1f1d) (k 7 15 0x58c6f9575ecaf919a70b0df91c4d1d1be668f64b855e8ea8d6d0b2b72f4ad661a5715155b42d2f4adba30cbf34cd7c295b2b74755d9e51d7b53e621beba8dfdd99a5ceb289d5c2fd2e3bddc1ed0e33aef8735e470f1baae97666829f4a852b4df574cd8797733d7d5562733))) (br 142 (k 4 6 0xdd2b6a1a9ea3c3c56ed2879bb3f) (br 154 (k 3 6 0x147a1a4689c3d27) (br 106 (k 4 7 0xd325c89afc34e5ab997e91c355d) (k 7 15 0xbf8f9a69195350e8e44cdbafcb4174ca3a8da34d139d21e9fa0634f1a56a7487abe91b7248d5f96c346996e47c9d54b746e95a5e481a1f7162489b0f956f5c56d4af96e69e75559690fae955bad6447ed221f69c08a995a44e15955565a6e8aec3d7541eb2bd)))))
(br 168
(br 148 (k 7 10 0x1be51af4cd21655cdb8fb74b9c745195e2a4612157a3750dab845a5655a16bd6fc3c3747b28e1e2bccd86a3b3f0ae9bebd87a1a8988f58ca32f4b7b98cd44d35abccc57cb737da6214d31a65f99462945918795d334bd9b91d26ebd336d303) (k 7 13 0x206a9207791a5690cf9693a2beba5e861cb483a344d2f5124b4bd274b24b45d574bd629032e6b5991ce947bcaba236db2d2d61a17a8f1ecdf2ddbb590a9cb50d277124b5952d535bc8a9cb49d5b535b490dacb548fa06628b4c3d2344ab31d))
(br 172
(k 7 13 0x55d7b173abc2d1d1be5d946abc5c48eae247574289b2a5355ed7a23ca357c3c679ba2f63a918bd87ccc45d2f69a1e2266f030d337c8697f6f9daaa44d23a9a6e4ed3741e8e36d471a696c1d4317b1d999435a53329f2d4de065546e93a4695a57d43cea3b6915ba529e5e583a1d749bcb61e43d0341d0d26f5d4b64f31)
(br 148
(br 129 (br 135 (k 5 12 0x698c526cd3aecfd2b4bd314cc5767f352aeadcf44dabe69a1745) (k 6 15 0x214b711755cd723a56aded25a51a5a9172badf2d2b7d28ad2173651563587222bf3fc392f4fefa4fd43516e6d32ba9e85aad35750e3e55e1737)) (br 135 (k 7 15 0x34ca312e25cd76f91e5189bb7cbf18a5fa3cee2fc8b226df20ca32d93d28d0d12ead34d5c8585d483adb4cc33155f44d232e291cd49ea5f0baba144c4915499a34c8d315be256df388a2a3add33d312cd462cd313148d5550a13dc09cc8537c48a635d56af486aaa25d8720d1e314d333546af) (k 7 12 0x2168b96f5709dd5d132bd1d6ea8c45d5233d2e668cd1a49345cbd569175bb4c69aec539aeab8bd2e2bdd5d3b858bd2ae938ba3adf1439b8d34dc851a7578b9572ecbd91a763752386cfc5f9a66eaae2c2d3574dd19b5586a6e919732163b33)))
(br 142 (k 4 7 0x1374ccaf2a71f2d257c3d032d29fa0689) (br 106 (k 6 14 0x24f2d5744b4df4fd0f49f13816a493a44c1a7eadae29998989a1ecaa6b691355aa460b52694750d4f32e24b0eb5955e65a145bcac32d2e92dae93a625a95761aa9) (br 84 (br 196 (k 5 12 0x6b4429532297a62ad2b0cb58d1463d8bd6f96edd25a5aa476d2745a59141e7e87a4735) (br 180 (k 5 8 0x10f17b2d3145ed758d0ea5ea742293a5a97add21f35) (k 7 15 0x32247d0f5ad75ad10f2e97add21e5e9ba9d13f43cd2cea8a2d6ba28aa3ad6af994b53165a4b471314eab6887d750714750d5d5875ab6a8ac2cb57a674bd3753b791379f9615e6069197987cd45e6e250d4551ca3b765b95))) (k 7 14 0x1c65a869748695a18b2d48914c0af418a919696a24d1f40d2748d0f0d3452778d2869398b2d24e96af4f37913f49cb0c3ef3350c51856765a713a8dd634ad4b72a18a4dc3d1f41d7a0df87a3e83af4721d49218a4daf45eab51226e83cfc9faaabcc3e6b69))))))))
(br 64
(k 5 8 0xdd2d5234dc5f92e4cdba91c5419add8ba1a91cfc37cb79bc0c4990a314cd818dd26c855e95f0f)
(br 58
(k 5 10 0x652d48d0d23eb2a488f228dc43e85d2d48d48d8430cdb8793391cc46f9b661)
(br 70 (k 6 14 0xcd17a3d96e37481d646ee54cd28d448786197b0f4fc87c0ea38114e499565996e29cb522d9e5d8412dcb5699ae2dd86226acb3c9f2dc5bb0ca21ecb730cc44288fb3cb730d5a30e1a47cfa91) (br 40 (k 5 13 0x374c884d2b6925dd1f214590f4cda88e26e8ad376634d29a6ea7a66cd46e9237d) (br 72 (k 5 12 0x534cd2b50d2d41be4d2b4cd2d5b15469b6903b7d2f45b96a6697a5d) (br 152 (br 46 (k 5 10 0x1e4e21ee444fa5e4bd59455334fcd2dd12f5ead46e9849789f1b6694bdba3774a41) (br 90 (k 4 8 0x1c4be679124d5ba30af4349134d) (br 94 (k 6 15 0x67c3d2311310abc8e43d134651e4714f8d230b1297b7491b3aae90f45d1f6e8bf28d755dd2f30c8369) (k 4 6 0x35a9a96edd43499a8a189bb4d)))) (k 6 14 0xb496a6e89f9126eaf46e9143757a5db88869bb5140c2f6e345151348825dc08aa2f5516b43c9143c974fadeb2a7122a99ab2a899b61)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, false), (128, false), (104, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x40060000000000000000000000000000, 0x124bff82400000000000000000000000000) ∧
    ClosedState 115 238 (0x401000080060000000000000000000000000000, 0x800207ff80204000000000000000000000000) ∧
    ClosedState 115 238 (0x4000080060010000000000000000000000000, 0x100007ff80000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 103
(br 142
(br 104
(br 88
(k 6 13 0x5d96d44b523479585215044953ba0a429917d57a8281a5a25aa0abcc35589d91655abd6b3917d2d64693a0e87a822d45d2548d9688781d644dd7912e5be163f09)
(br 76
(k 6 12 0x9b5b94e4e93e6192f1271f5995f1914b89a4e244af50606ab276b2a3e57c8c2cd4725ca72acc5818d22ac9757a3f0f)
(br 52
(k 7 15 0x1462552eb727c2455651b2cc70951c84ac68951c49ab289520cea62abc7d25a23eaf4a98e146ab62a24518fe4f91663a345e5252f251cc512485414dc8199616cc525ac94b0893152a910baa38de5bb5c96a82afa484f8e2a492246c4c794bc1c6a232a54a396ea315132d66321e52184ad43e8519564d494989f51a2d48d62512c1)
(br 70
(br 132 (k 2 2 0x24d1f) (br 68 (k 3 4 0x156c12cc564fab5) (br 44 (k 3 5 0x32c7930c9d0f2b5) (br 164 (k 4 8 0x32615047105291144390c12696a1cd2a79) (br 188 (k 2 2 0x24479) (br 140 (br 60 (k 3 7 0xc1274b3674b51f495) (k 5 15 0x17108aca2693aa0872912d45aa541cb04609c459944308e22882429)) (k 2 3 0xc8cb565)))))))
(br 40 (k 5 10 0x1753aaf28c55acc24a7212e87a5aaf448f251a543e92a1644952490a25091e4eab50975796ac1) (br 34 (k 5 9 0x12d4644e884a329c9d56a3921e1ae84d2d235a8b58ce24465229692f1e4a35a9837110e35a4341) (br 28 (k 6 10 0x4652d1944498a609e456459425223c91958539424fab50955796e5998a16e59c6479489822cd1225c9f273131267915e3ea732f4856a75) (br 22 (k 5 7 0x2c852328f3890ea3e9822d4c13c919164794ed644ecf243a4341) (br 16 (k 5 9 0x504488e2608b3191194e44189a1290ad496842556aca44c13163205319564594256a5d) (br 160 (k 4 7 0x1242d5262449d25487819e459) (br 196 (k 5 8 0x93caac9721291ad4aca92848f30f1033c8b2254131927284891a74aea463371) (k 7 15 0x87a5b49665511493aaf2b2849256a21e4fa6284ac8d8f5a97d4ec645f53548d3b3914709112207313aa92244521d6728485aa24411647a244753043a966322325aa469315687c0cf20b23ca44b52565a464cb089328b28cabd2d04881a5a794e5091642b5910fa4a5a918798ca12126819e52d0f30916a60c66b3a1))))))))))))
(br 88
(br 74 (k 5 11 0x8fa829b825a8e5bc7d1b16f0392ca53925a9dc849d) (br 98 (k 6 12 0x113592dc89a862ae0e93a3779615612062ded248da151c5d448b0cb4af15f03ac8b54b503564b79ccc498a824cb0497a4e81a361befaac8ba5bca457a3624b4b5ec7b0f29b8fa7709) (k 7 15 0x5acdd5b16a7100a9c8d294b224691329cbd235138514748ed2cc8bf1bf239c8ab13b52923578a548ad5136d2069d89d95e34922894a5595aa82352da4696db496d48e725b6b2948891a4c35046a411369c8d29490f48d2d174bd235124d0e21545d2349dc29234d5394a559268b55046a59044a6b69565399886f2374720759948516963da764dc7caf84c94b7)))
(br 132
(k 6 10 0x69235191222d4526a2891e4d22eb144895117e915ac949285b96a91605515058a90a64ceb0a23f51184cea4585448894c8faa5)
(br 144
(k 5 9 0x44d474dd414bd0749c524ea4cb142d4a74cd594498b31)
(br 96
(br 140
(br 56 (k 6 11 0x5e91a92d444d184989d492e842d5233a8c2a89a15454a5ed04a1a7699a6e9397a978b58fca44cd4a5e95e51) (br 67 (k 5 8 0x1d4529327d14a4b9365794e950832fd4e8915ec5) (br 155 (k 4 6 0x10f49caea671f133a394b1312a5fa5e89a7723) (br 199 (k 5 11 0x27693a0ea725c9b29432d4a4d95e5396e950832f54e469324d94a57c4c5396ebf17e45) (br 74 (k 0 0 0x0) (br 23 (k 5 10 0x1225b26585494342919d5514a4612d9f42c97a4d0b64884596c7747d32c5) (k 7 15 0x395052914489a06992f4a515d4cc99b684ca0c8797c99c4c36a9cfa35e4a11f3aa2451294bd0e9a54a48914875224bd1a89294e7d209291d492a24511b444a34bd2685a9413e9d4512cac2a94992c85196e579567514489a658a5b)))))))
(br 152 (br 98 (k 4 6 0x1226915e558b54b4d289146578e45d) (br 56 (k 4 8 0x1d459184391e5512240dc6b87a3729) (br 44 (k 5 11 0x5a8ba34a82268b5a8923591e40fadaa4ab51e4ea2287d0f4ba1c8d289) (br 38 (k 3 5 0x1b51465654e894a4bd) (k 6 15 0xb599544616d452ad23491ba0ca47906a296b54cd4f57525ac84f1ed1a2d48d2287d234ba5e8daa5a579d45d234724dd23664d22f65289))))) (k 5 8 0xacc95610c5e344d6852a43d8b491373898a18b0f14b5aa1e5fc7c5fc6e4b29)))
(k 6 10 0x911e48917a5996e55b1448a94b294ab514a6115e105915c4795e9472956a7112a254590a2209f54a275295e98b41))))))
(br 148
(br 129
(br 107 (k 7 12 0xb52f4c523e5244fa9d258c93d255254368252d5b282bfa7e93c6d7e245419689892e8b16c52d1fb59ae1ea923e28cb2d2d3d8c90da091b47e5a52c6b2b36b1ed5b8788b56c9fa4f1b21aa55fb04a389ecfd3b15f458c93d2564e9685adb3aba4f1b5f8bf57e4a8687b2f4a094a5396a5997b4b49e1f01) (br 87 (k 5 11 0xa3a6697c3cb547cd346432e1ea0a3e1acab8cc9c58a328fd14a09a64f6333b) (br 82 (k 7 13 0x5054716b5893f4cd530f47c69c6d190afc6e821bda347e332723218258c3d1b47d1998ddca085b2c4a9878aec3e4e8f85fabf278dd8c2bb7768e32968549830f46cd346663591415490f46e024f54347d634525a6989ed04d38695927b2751e333b) (k 6 13 0x34ac896aa0a9a9eabb0f25e69a831b46487a828ca5a57ca4a630f10e4a97e5967b191331f48846932913ec9c2a6028c9334652d5064e3ed144664e92a1b3b))))
(br 135
(br 132 (br 101 (k 6 10 0x28c790e2a08c248a9428d525ac045498a80944809222454a6297452a241ae961ae7a0f2b52bcba29d4681) (k 7 15 0xb521ab1314409325898a85162628b13150a2317e629625a8c43b8fc21562569024d09b5897e6198a5b1524bb26a59be4f50a69089529ba5698a409524f5329310abc8b335d79499124f4b5b093d6e98a2149386d9452c915694a29a9bcc4912ce48a34a5549024f53216b253153d2b50d58c7c202baab3570fc6758858d6e7a4cd46af)) (br 88 (k 6 9 0x4950d28e2398f1f15eb3a02ada7a47d4b4513630c9b8f9572450a11a5aa44a09529b5e95d214a925c33c8d3357cc4be90d969534bc67578c55e89b52e3f27) (br 128 (k 7 15 0x2f259a1a932c6cb4b4bd0a5498a0a96924288d30c9b658a22d4c12e8a9224c13483c8ba51b2d02244a526d7b310a398abc24c852f52fa599651d2f17ab396655d2f160853cd2ca3ab26b254bfbd95d4bd9561ee624cbda98df576b64c53d56e47270df1bc89529ba30c9b294af548af4c96532c894c583450995989297535294895f95e5acc3494a72bd82156969dcaf5a8872fd7ad7) (br 96 (k 7 12 0x24cbd5de962fd5246d2ed72bcb0aceada929ba7a5295f59165224cb8ca4a9ed144f52f5495b46d2e504c34bc30d96ad935a494f8917a2e96a5287429692659ae9731091d06ae22ca72ad5b3395b4ccf615e52ad413e9691b0d414cd9652e5f27) (br 84 (k 7 15 0xa71220fb194353d52b2a47cbd2ce86a5e9ed8f02d725e43abc97919102b2a9a52cf5225253db8881186999be48a96c24f537a0c9c605b1194895847d254ad15a3ecf45e9af25488c335d03590ca9691ad08dd4f6e2a0d14ca93d22885a6897b0c91a44d724caf468dd464792d457a34ba18a9347ccb2bd02089aea6b370b5505969b9f45f92e5796a7116a5995edd528529e54146444a345f8f251ad57b31) (k 4 6 0x16a6297ad7514529ba6297b27))))))
(br 143
(br 140 (k 6 10 0x61aba6fc9c48ac33b13d65a6e6ecc437e63451274c6ba2bcbd2956a2ae48ace9792aa52f586c1069d2d1b4fe765468a2969bb22913064e99) (k 7 15 0x24f2d4ed23264dd34c9398652ac452962584a524a65cc4b15cd7eb4891204b19682b586b1295ba6993290830ca55ad2c65cb5831b24a86a7a23461484911e55a2e902242ad6e82fe626ea1a895298a296b52349bafd23171348612bd4a40b7552322dd5d4ad4950d4f5214c8d3089c2af29ea1b9117c288bf4694b5ac94436477f2baa694b9286962a7a56cdd6309))
(br 147
(br 141 (k 7 15 0x63d474ec34cf462975592029ecbc952c498a7e9ea8ebf2e6a7a8214a61982bf506935f14156d43808bf564b1988cb4ee7b230b59e95fa798a4bd3da4a872d0a526d52448854c9314ee1258b7424489529ba5e81865b2fd16bda7fbb14e8763d792cd5224ccb2f58216a5ba4c692f53319) (k 7 13 0x15b2b3434f54f1be25591564a0cf4bf499013482fd8652936a9305962ce954f55e52cbf5ec643890244a329089b1bcc7609571953213696a775758c3450557296a3a775b4de02628abced4d51d3f53e1a29a65d2cbf2c66309))
(br 151 (k 6 11 0x4f4d32933b05eaa56a458d2398fa14ebf374d343cc431cb15a9ba09652aa4b15fb0c8c919a591a4653d96833a7ea93057ed7) (br 141 (br 107 (k 6 9 0x13f27caba8e7728f49296bd0b5d2eaea7a8e4fd471e4895eafc4fcbf1a6ae2b33ba48872fd7a4f4bd4ed49a3c648ca02405434869f2d) (br 163 (k 6 10 0x244faa198b3b0c550d524ca424ed2d58923162b5609595153d2fe32c32c24847d316b6375419ea9f09) (br 171 (k 5 8 0x186974ec8534c9eaea9dd7430e629de94acb225ed815267a90898dc549a58bf6b4b9cf6bb4f) (br 175 (k 5 9 0xbb963315644c51949696accecae94b4f1625f8b12fe7ec326309) (br 187 (k 4 8 0xa530c50591a796290b74d327719) (k 6 15 0xc5add9f61cc7c7937315650930d232e65b98e5f5875c57b59521cbcec9faf6c893130d0912f3bc38b14258e61d975ad4e1633126c58aca65c256f4f0424bd91e1e9f7f)))))) (k 7 12 0x1ce9eaf29e9db0c4eca598f4f4fc57a77378098a34d331974b2764295eb12ae65afe6221c9d8d24295eb12fe4b090d5ad6add3eae999016989dd5cc332292d04d39f9bf0d1579b9be143aca7f5718f8137d861bf3b4f55e2fd3d2834737e8a4de6319)))))))
(br 154
(br 145 (br 132 (k 7 13 0xb109d3e95a11a54eb4b52975344835554429345b136af2b563315e41f50211b1321cbf549322623eace47a04892655a21e8729f4b306ccc4cbf528852ad3b2b655936af58c048997e1dc850e24dabd6325152429125a8775cd6524c854688716b134083b89b572bcaba1456f1457e0d62d1) (br 128 (k 7 14 0x9e962578cb439372734c3c953314ec9b8d593621d4e4e4baf626f832f67e25cbda594b26d8e53da71327229f2744d3b0b357ad45eaaec3ac8aca65392270298c8465868c1c7721c9765cc789955565135e5734f64e15eabaa4acaf279226630f) (k 7 12 0x4c96227c4cc3151496b2565621e6f26252f16ab144844a34a52f45a9126eac552162565024f186578e457902652368fa0f5768cc492a0e8da8a19649c3caf2f4b198d0456d2f13e27390ad899ba9e90798a3721))) (k 7 15 0x17e588bf2ac56d5e5290eb144cc4206b155d1f989e45466349262186579566ecc562a92644b4af87a4e4c58b56e2630e368fb45390a98f76b2acb58ee5ea834b878af49e06186579570f40e4a2ab0f3752d5cd5f4dcbf1a2b5986ab2faafa5a5597f5b89c0483a3721))
(br 157
(br 145
(br 94
(k 5 9 0x10150539264a9262a0b042b2994e60289a6262c84304a9438c13c8cb37e263064319)
(br 88
(br 160 (k 5 8 0x13f16663b1f07484548a5485599fa0f0d21a9b95b9893f52d2726cb32b60309) (br 178 (k 5 9 0x25b012868fce4b6a6e5998a9ea3686c843167290a8b09) (br 184 (k 6 12 0x6ead33130521404868e268a42a29e5892429911b98ab2a92ea576624950daaab24358521ad4b0a689c501a6aa24950d5568a4c4c590c24839254c612aea8739) (br 190 (k 4 8 0x38c369b094e4c1404a19594261b21) (br 196 (k 6 13 0x49cad92aa29cc2e9655d30426cd2ad956a29822d20284a34ad98280a12a511a8689d5a90d6ea8a96eb41d4a567495514e6aea7c22495345394256a80ad2a293151509469014c5ba4065b4d) (br 208 (k 5 9 0x344ba731674fce67524298a7280a134d2122ea9b5d26284a34c1) (k 7 14 0x5a5014c498ad2a91756351a606aab4c24b6ad2aead739242868af4cecebd98e9f8cc96748ada69e6d3f26ea79869fdaccc92269a7eb6ecf9611398a7290a12809746ea5aa2d34a51226e952a2f453f5924a9eababa921405093aa8a245751d45a24284a025d4f8c14050952898a36b524284da5451529cb7480cb69bb921246cc14853916a92c0492c26b3ad)))))))
(br 82 (k 6 12 0x54449e7a86a9a96c0493a6e9f94b8089fc0523411339eb62a293fa091944d3d53602a9203392033128265886a9b01ac931a590d4053189c24197658ca02c1) (br 160 (br 70 (k 5 12 0x4250d152c19664da3665a1c4fcdfac9ac60a4b75152609a2baa5492d2d21) (br 58 (k 4 7 0x11b435012a521424426969092a424f299) (br 52 (k 5 7 0x4050d2634b0c33c89f3d15a549828715280a9a9521321) (br 40 (k 5 8 0x2a5012cc86a02c318280a4531202af2b2a5a4309) (k 7 15 0x972549f27aa6a7e6fa9ec30f24a90e2a4c12d44b98e619825a9dc90abc6624243d954d2bcae30caf4fa64426ca52d216043ba1257d95324269a210a93050eba9314954fa58995367a43509908b454921169b960d7552c95485814c9095d54b486fa4269a39119304a9438f2ba9194c67a4264245))))) (k 7 14 0x405692a45ac2484a0292a9a90909405214f92120260a425d23284a0292a428d202abd342036dac92149522abe55864052130480982751beabb0c60aa290a3480a134dc49392a280982344c121b2146d648ca0290a7c404c1aca42c3be92121260a4280a9ac323290a7d89b891321a9ca7b6d1678ca8a9ea44a1a8a9cd5cd32429ed36ca99)))))
(br 105 (k 3 7 0xaca9b1346d1f46521) (k 7 15 0x1014e4d1484a51692f54d80ab29ca432d0a4c9d6a86835e02609a2b58da434123696a4292a3e83cdc49e7246a92a089cac489d654198829c9328d4a61c6d5949c40d3fb3aee9bc4d0780a42dd0589830793a62163079292d4de2690aac266b235ca5aee63a94dd8da4e29663a960e8f8c546c8349c63a670715260c7d7a49d39544c752c4fa1ab28a952d2731d6a6ec6e8319)))
(br 160
(br 145 (br 132 (k 6 11 0x56c5898a6396e9b202c32962790ec7b029097eb9a4c374c59087131562af087485022634b2fd52cb) (br 152 (k 6 12 0x1630f41d0d23686d642bd0d58a048da442c6b30127a9796224b446194a43d79295222b60221a80cb5625e9e45597a4697e24d734b4af2f6021bb2d2f4af588b168aa4ab9965784daa57a2bda319) (br 162 (k 6 12 0x304cb5297a57c65254342bd5d4fe322bd2a86861a4f1953e9697a6486a6eb14e493b06979624bd5ed1) (k 7 15 0x8dd1cc72bd335bd6724b571218cb7c809830f232aacfc50eaed198b576024bcbfb9901aa90128f739e8ab9be979564dc644d9570720260c3d5e183194e52115b010954f6329c982a5659552b4c55e93d96c9c4feca96ae64fd732944daf680a1eaf0bf2cc9b8ca6ea1aaa5698abd1555e6329c94acb4b64f6d19668aa62f4b13452d8d8c390a1a434c14855f4f)))) (br 129 (k 5 9 0x149494306368393187a9417f012c4c14c63655c9c55ad6af) (br 131 (k 4 8 0x3ddacab149939494c63292aba90d2c485af5b) (br 147 (k 5 8 0x292aed2c5a97e4fc8d2fd262c4c14c57a96c6d21) (k 7 15 0xbd564938da93313452d4e44c6926ea7e2f46baee2958d23555536634987a5a57c04a4c94589a230d499890f3452d24dae57c348d861d6692564b75e8d72f54a11b6baf6da5788da97572f4af98c6521)))))
(br 163
(br 151 (k 7 15 0x4c569545014849083b90ac35148dc4cd740c42ab645abeb299091a6f3d515514b54b4e4a79bf4d8094b5ae6249d134c632a5081c9caf30d13808af688d1a8927908c337d874054f6e539206b49239cdc481d6662b121e2c7132030f48507ad9011d889a9b5b2023bcd95b3d8d623ec3295452432735e964e489a6319486d6182b89494b55980c654d2c52151636bd) (br 94 (k 5 12 0x7960d132fe4ea2c654d4b539044c9d398098a44e3321046987596090744d624e69b31) (k 7 13 0x11a22d3e618c3dc95bceabc2bd22429a765232a1a4b5724280a1248498c046896b0946d34a292d80aa29c8b2c65012b50d516129889bcc58229f0126309a6a949094518642ab33127327ab9073750f23451531448c1629014aaac6fe6c4490737d16258b75b1392a60e5ba6d5e2b6a5a0ea6cc51b405214e65a424c14c63eb1)))
(br 166
(br 145 (k 7 15 0x1215a50110198aa417e44cc545549a25ac244da8a618accc569404b4c8498a4280ce45a91b09578b2aaf555a484a350a2266ecc569485394065a227315a53921b098fac46055955e4211f89b46721214355e49c4e021530d406129925a375594b50198a72032d7e8990e9120662dd40498a7e99c361260a9422562608ca44cc3266022c58abd) (k 5 10 0xa516a6ece5592dd633110d44d86a79bf011564351a4cb444c4d335e3683a4f21))
(br 94
(br 145 (k 7 14 0x97a7f192b50f25f014b5391019ca5e5496260a4296a4b130c148632568a1b0d5d8085ac04c5242b8c667296c9c0b5aca5ab4c0480a24c590a4b4f5149caf23c84fa246913ab1ac8628aa9646980a43594884b46544a1e5a8b23cd6582202bf2b2b5548619be4696aaaaa5458c856ab2b146501d08acc05213072b31) (k 6 14 0x605711c430eb3012e2c08c35ad5953e03491138ca068fd4423641eb2d749d138c95ac12a240e0260c94b15148cce446d8652e4f212b260a420894e56a5fd66021a65ad6487a6e69a056331))
(br 88
(br 172 (k 7 12 0x46e7a92c0446d4b8190f46eaf310d315eab89a4f3948484a1a9e891294c310e4c53652a8a619deae37c49f56ab66c9ea637b10f9793dd898f6b10624516b989620cc52d90d4f545b2d6cab96e249214c9829b57886a2683a1e6fcc4c14fc61a27214e65b23) (br 169 (k 5 9 0x98da4994e5652437d2dca5139b995151539b293959527516ae2a5399685b61289cc63f23) (br 145 (br 190 (k 5 11 0xa291f2b5134967286955436cb09304a5a72aeaaa92c0489a5b21) (br 196 (k 6 11 0x4c5514fd454e440612549329cabc0a2c52b4dd98aa215b099cc7c3750d314ad5a66290aa29ccb48692d90a72a8a8a4861365) (k 7 15 0x296a1cc551485391864e551a29dc54899d153f84a72af05b51384af254d2cc2af254a6e62424c1a88929a25a95b099cc7c1ba62aa662516d290aa29ccb496a42b4aa244e72a283984aaece4b4d161365084ad3315155148539ab9454f551406e627a5a68b31544929a24a9ba89ce63e0dfa1a96b4a73312458149d459696957521545395149cc26cbad14b98aa2486722d34554539849514e545426cba1))) (br 190 (k 2 2 0x54521) (k 5 15 0x53d4544cd261dac9922640aa539272909d48d15e489744e602a8a43652dc44ca998aa25c672a5)))))
(br 172 (br 76 (k 7 14 0x43d032972744d1b2a5513043760254c3446d0735d13499132d8eeab91357c64206a8b74a94de2669ce469c84465014e5256196d28aa8a1290a44d327297d5c489a653d09abe044be3280a7284dcd26425014850a1a7194053942521087b6919405094852269d9487916bd8b655937b9166359654589555eac9089b8986656c8b4392b9d2a260a029ca13732d62d93655d5d5f23) (k 6 14 0x4c5812456105b95e51a465e989235461aa28699e93d5450d46503014e42265b21d379187d2543e92b2f8c919525311a54580b044067ea2a7309)) (k 6 13 0x46545232b4a65511bab49278ca8a4061b4912343519516024097148ac240571a4aa44be32b0aa2a4b041872380953391019ca7e86a8b09)))))))))))
(br 97
(br 148
(br 145
(br 111 (k 7 15 0x1524897e3590f315d455c9332e626ed6465aca96cf4992629297247dba96ac46e8b92a6629289e2650e2b4c5374a52e57e494ad24a87b149dae562acc25210c525cb3a589f25d720f28fae6ea13e8f97ab9438a097a46aa57e2a5419e89dd2c794f533191414c5528c902909330d) (br 143 (k 6 14 0x52ca2d5d774fd3b09f2fd2e2d8e63fb0e579761fe7e4fd6763c244267e579766393f9dc345f8bf1676717f770b198d5d2e17f4f4f509514b58a647b4f4b438abd2ca7b2e8e52d8f0f) (br 135 (k 7 13 0x46d6b26ccb52c57996c0a5a9394ba7c354509f2fc85ab8b9375b218f9117e4fc04b95e88b2ad5e1e43654db39475353ebf65cc45cd2625c9f2fdb22374f515279695e4fd47514b3b472765cf457996564a2a7f735fd4f2b298a9e57ab8ab9965e95f7905e57eeca5a7a579c45ba381eeeed92bc52e9f57438bd2bd8f252cea5996ab96710e63d2e9e52cbf27f572828731e1255cbd32e8b2b) (br 147 (k 7 15 0x56cb3176435314f4ff5f1968f0b38dd3c86a9e8ccfc36662a182f4e22293143966a92e63253c5cc660290857eae6c997311970184896ac4d986afc9ea9e4b49d93c5aa5a911961a28e9fa870d16331848952ce49a1cbf8cabc8ca368490da78bd9f95ec7) (k 5 9 0x14b92c24549b30d2b3191454c50d426be5793b24b095167e4069ec7)))))
(br 141 (k 5 11 0x2e4b13667ebf31c5fcbd2724f410ce98ad951e9e65860cc692b2c3d2d) (br 144 (k 0 0 0x0) (br 147 (k 4 10 0xb317d2dd47a59965da771f50d5b) (br 149 (k 3 5 0x14b25d5f2c4bf) (k 7 15 0x2c52d12e438994ac6458afc585494968e51d738fa9e26292a934b9f84787ed3afe595be65d2d73af9590cb9892a62a92264c18c93f92d2ed62f319584c55254f28f25a9c3ca590e58cec1774b37e329697e14e629af7359c60d24526973187cbc60a9ea69475ccaf32e6333))))))
(br 145
(br 143
(br 140 (k 5 10 0xae8b737cc750e9652d3f66ece31cb72bcdf2a3339797f1d0c7a59319797ebd) (br 132 (br 142 (k 5 9 0x1636d07151cb958a965fc94a3ace5fb14a5aced1) (br 178 (k 4 8 0x5e54d4353b58d143456339172a5) (br 82 (k 3 5 0x364b1989734d) (br 76 (k 3 5 0x712b5392e46e9734d) (k 6 15 0x9295d175552350d54525289ad2628d439692d5313a8bf2d6722d569a69474cd3f4ec989d5395371227745555510a25ace50d536fab1))))) (br 156 (k 5 15 0xc75351d0ca5e8a5a5e5a97f6d715990c540994bd8eae45896a928b5374b189a64a923ad923ad1) (k 7 12 0x4d54d2e44cc745ea9a4963a5361ad914b2d64dc3c2a61f4d4ed6236456ac54a364b910e63c3c5c90248983955e843aae63c3e6a2265897ea58bf2d65eb912f5ca44c1344638bfa587b32e1e99b663b31))))
(br 111
(br 140 (k 6 10 0x5653b5956a2449dd058a2d2a0ad63a164b33157a991714ec9d95e9920682244711945f922c55eaa49daae244b327cab2657a25f514c63ab9) (br 132 (k 6 10 0xad26256a951d31462ab2908c589a1a990ea439569daaa22695a5cbf62857dc5354ecab536624ed5ab1055a9a855893255d4a8e931494dd9d996b9) (br 134 (k 0 0 0x0) (br 144 (k 4 7 0xa7ae44bd73311ba4a95a5c9222e53313) (k 7 15 0x5a4596255914a588aca74b32c4ad27cab5eae4226a55cd341e5552d57aa694a911593c8c713e55cb53b32d731d13b5ca4a535271969d89f5eae626475434f533390ee2c96626b31204915caa487adaad9bb41)))))
(br 135
(br 132
(br 142 (k 2 2 0x34525) (k 7 15 0x5ec975ac9aab24069b57504b6aaa6e98a42d942e66a2c54d98a4aa08fe438a54f8b15fb6449d4731c8718f6b1139398e4bead9b18f8b458962d88725d275593550656af07944c954085c92a9749d4acb))
(br 128 (br 147 (k 5 10 0x2645fa26bd0ec5796c6b11e4ba6cbd91e5e95eab1b2ab97b4b2825eb1ecb) (br 137 (k 5 10 0x5344bb2e63cd54717731e6b2b4bc6cc3465cf4c398f2d) (br 152 (k 6 13 0x2a457a5a8129a8d28e1e4bf4b98ea50a92e54d9695eb108d2449f5dd475f8de3f95e478bf2bc8f4398ebd) (k 7 15 0x2f682a8a446391e86a944c97ab925e59ca7d5e6aa694349555a0a1a365652bccb9ed6431c8792a7a21d2d2f69fa914a5897a9294f65e6a4d55196e7c4a9475f94353525436b297e542350d494a54d5b2c7ae62cab9d3d255e8a54d4bd65a5b8b0ab98f4f9aa9a32e7a86a5b810a56ca9eb9aae5792b6594f5eddca0a5a2fd4d4b57b6d)))) (br 160 (k 6 11 0x56412f254f495acb0425d5960da42ac872f5825f93ea9264b4ab2548ab4ad5e65b4495afe658688fb59475319292549d2ad9) (br 152 (br 142 (k 4 8 0x43b0ea398ed9304d112d4b90e2fe8ec398eb9) (k 7 15 0xb93045790e3a83aa5c6f21c68972c71268f2bee20d28f364af55ac421d270f2c75c922408872bd522a4b95656260af44391e17e58d5d2ebba4e365736385ea574b51543bc9575174257cab18e3f93e47af72e364b12acbdc68ab172bda888715eab9ecd4548dd32d0d315b218ea512e63ac44b57e63af5734d)) (k 5 11 0xb94749914a5ea9a14a4c8cb3d4b431d9954d329a97b2525a46a9b0daca3ad9)))))
(br 95 (br 159 (k 6 11 0x5351d4d4a50d98d8e657ac415184c75594e51928d7c6c92258a427511d46521579723faac8ca3a93a26bd) (k 7 13 0x7b28e13ed94b42cc9f98a32bd33c6ca3acec98576ce678d856e631b4ad2546513aba2c1dcb78d9fca3919abb2699abc5ea829a8f22942698a5047180af632466724c642535358488d254c51418ca26bd6c88da74932b4ab12e3faa6a55c8ab156a6c254f50d3d1014d54f4589655c4c45b36a5c3498a82849416cc6d621731953e3b27)) (br 99 (br 151 (k 6 13 0x2bcad256029920292a1a4aac4b917a608f62f4b9264d13062627aa0c05318d9258ea1a8323686b74589326ca342af592bd3255d714c4d9a08d98e847a6460c04d92e57b19) (k 7 13 0x17a7b12cbb52c4997a96a3c32adaa097ad794b4eede9f16e29a8627b26236932f52d47c9cc993b12e4eb7abc1e6b2234b5588af27d1bb38b746e969e9194c458acaa6c353d93d7c8ca12b7abe579094644c6b2a5d7c89dbc98a8647a7c9dabe8f571165d90157636c993bb79354745ec85414c64f4f1595351d4a919ba90da59194364246c4b6b26cc35629e8abcac3b16c9b4ee273f)) (br 147 (br 75 (k 6 10 0x955fc09ece599fd3f23b4f23c4aade44d2118ab121f622c458a94abcd51d2290153d4347519434c5be926af) (k 7 14 0x5cd3b57c771672784e598cb4846b2ecee7f056ece7f8cdfc13cb6d5886398765d9678d953a5cbc90a329ecfc80a3b4f17a599329c89aa8e9ec04589a2549b331156535ba5ace521898954854326b132833184812b59265ba6898ab12961a4bc5aa648992aa50a52150662af63225f1953e3aaf1766589f887bdaac1dc4f559ac4b66c2d4dd20d175b1091dd1a6eaec68b2d5e8f)) (k 6 11 0x15b4ad4b2025654553d01abb026ca5b1b1b2bb23a8696751e262b71953d0d5151d9982c6626c9a280c4c2835b6858954662acc66ae4acb75ae7eaf)))))))
(br 141
(k 6 15 0xc74252735c6ba4e97cb42d2b9244c129e59e96d9604a1cb4cb98897abebcb1b3130495a4a82166d932da284c3c0d7989c47d315b2042af4cb4e8516c96296cc57290a12bf)
(br 135
(br 132 (k 4 10 0x24a99ace8ca9232e3f3f15ea4a3eb32954d) (br 104 (k 5 12 0x23db22d8b9a4a3e57997311ec58a629715ec109d314c1244b1265b28f95eb3) (br 140 (k 6 14 0x262b2a4aa0aa29d2048d166bd0faa5147988ab9f9022ad4a28e529c48116652d457ab910e9394e2e4952d52e5994a910a52449526c8729caba589521d2e2552f93b04a09419f982496d299) (br 160 (k 3 6 0xbf92a9262962d9) (br 108 (br 98 (k 2 3 0x5e8bb31) (br 164 (k 4 7 0x9130448b02a893260c945e93a4294ab9) (k 6 15 0xa507547c28c8ad296af4a5b69696952d1a8825ad472d335269691e48d2c81c8a2b9329713ecc45e68627485695694b47d196635926260b22d28cabe931b493f2c4c125eb7da6a325))) (k 6 14 0x5297a0c5a5916bd2acf20fcab2e8ab359694b4512050e2757e17b4b5acab2d65eb925a23f4b147caac79d0d513496d2494abbc92dac8b26295eb1))))))
(br 160 (k 0 0 0x0) (br 147 (k 4 9 0xb325cc14fe96ba85b95ec143c646c962bf) (br 143 (k 7 15 0xb91626292a7952491162d9304d11a2b0a924aa340cba5cc4815c93260a12b527eae8c125c4ba1ece264d130426d8e4592e6f9e44118e6b9be4f27e60a625d16e6f9ac6096687a58a596e9997657b046f95e63acc6fcc65f19131534a6a945293ebd5c8b31fd3f1724891a972bdb222692ce459116b918abca4b0936562bf) (k 5 10 0x13331cbfa963389dc652d63cfcaf53c4658f2f172489329093f4c632df098b7d7248a4237d62bf))))))))
(br 96
(k 7 12 0x4648c8d4226324d156133192ce142ac798ca436d08913632469576116a14e58922792346bad4ab44cc46c89b0f2d932d13252328796a9199671242c2834ae2a0d266229d4110e4ce5e89b5e3246596a1)
(br 108
(br 88
(k 6 12 0x299894e12242cc43a2ce14538d438934b48f296a66539576d264146d206d98a1c36a52b93cc9541)
(br 160 (k 4 5 0xbf2965197f192b25197ec5) (br 76 (k 4 9 0x1c6a240994794dd232248d) (br 83 (k 5 9 0x25a891644ec9fd0a524bd3bb89c425e55a8f0f98a5a4698435d438ca4a81) (br 146 (k 6 10 0x4a722253815b57951632910e24490248d44ae89195ebf16d5d5594eb4c97c3cabb48af2443c93a4898b594a72331) (br 153 (k 6 9 0x1194a456d238caf351091246718caf37112238828903195b52da8b145f95e8f9ae5b88c86b9d25ac51948a27c87aac57c8d173118a61) (br 167 (k 6 15 0x245512a3492240a5214de20da4a39c5a647d1bafa6e1e64648d472fe1e5665a3223c9c51b3110f98923b891a61) (br 188 (k 3 4 0x2e27124461) (k 7 15 0x57a24aeb7eb92ba28cf2ba9c45c89348d2938e442266262e04412622ad72629843898a9691a13c7340e32911125c8c2810c55248a46465236bb5108d4b662c2a92184814b4911e58a144715c4918cec446522466e246549a88d343c83234ab98e8c5b441136629c89cdb44d8c8ab6151262e54144792352d19662322b4cc481245514b5720c2654b479628b90f271104812463387)))))))))
(br 88
(br 144 (k 5 10 0x5fae4351347112d5cb4c63a8483a56286268d9794a76a5a4df507522873a22c614ccdf98ac2c5) (k 7 15 0x5a8d6639d1342970f06a2cafc8d98e141beb91044d5fdb463d8431d395cc947109b348f217e639e42acf3390933c8524cda5514b572d317e4f8ae94e4cae48763a849c86f9e46fcb4a15c8ca852bcabb31494dfb48b9b08b9a06b4a5b31ac850ab29c91331a8932c51422cab34117269887a5ab96381e5121e541989670f2ad8b29))
(br 92
(br 144
(k 5 9 0x1a696c1d3314f2f4ad2717e69c6c2146149e9e245be34ca14c850cde6723)
(br 148 (k 5 7 0xd751c5fa5b2f1a62bca55fc7d272e2496a22d28cd1ca5a06adcbe630f0915f93187a5b1b) (br 140 (k 7 15 0x3158d112348da4c94a2952340d4440d842fc796b881585a6659c43c8b7699965fa44a5a069c95b5458dae827596bf35e6628cb3224c7865db4355f916c68a238a74ab0f29f6f8c72fd4f3129681a721e66622c71244791beba53932a1) (br 164 (k 5 9 0x285512722fd0fa7af22b28bae8a3c3cbf2ac916f94e5a64b31) (br 168 (k 5 8 0x8fc8d1358525102388ab48ca21e88117e711236fa4a51b485fa2d3329d4243c614ccdf29e5b31) (br 172 (k 6 12 0x315612fc5f848914295a66124a9d134c53c8539e469294a3214811e8559a6612045132812a24853146fa7431b49793165b31) (br 176 (k 4 7 0x1132ac55cb44e696c8aea89b4c13aa14b662bf) (br 152 (k 7 15 0x18952d714d5792e35d06f8c46995687af261246e204939408ab43cbfc4e44ae9894e55d5b7225105fa271a2dedf494711be6164a514e8d3144812ad8a1a6f36927252d034e5794597911628986ba2fe6653a845a512c69133090f53d3337d8b2d) (k 4 6 0x4edc5a103cb154230de525)))))))))
(br 148 (k 3 4 0xe2b329489) (k 7 15 0x59692b4a72bcac262c1d2b49c9ba5b132d32321e839ae35c823c90f41f620e20922479ae8a3bc8b735ccb998d721cbf28ccb31c898b36b997333785197e6f0f28ba08a544c6526c9797e89b5cc7146cb5a889b5cc753c6441d8a2a2b291262a05710814e91235ea2710d7a89121e45562a8413ed320c79628e29116d1953a62d063299))))))))
  · exact (br 146
(br 135 (k 6 14 0x679a2850f4a693c23556cd1116d8f6cd9cc55b36c595e9717bc91b6cdb165ee4d6f0975bcdf4db363d8c9d5ccd445b75307321497304cd155d299b536d8df4ddcc5fd5f13) (br 160 (k 4 7 0xadd5d812bc4def25fc451f22353) (k 7 15 0xdf15b8ba1283a9ea3a5e99d5c6dabc6dc7c58af455d9533c426af5b4b95e2b6972edbe2af5b2f67e0b4aed5788ae657a3e97b194758d5737e77372b699a265797a55c6fc44bc8d6e9a6259dcd3b9baac58a2280a728497255cc65b95b64c5d95e5bd8e6ebf)))
(br 158
(k 7 13 0x14152cbf15a689134ce962dd7e3173f2bc8bb4f3352e46879474d58491ad29fac62dd3f9b8db8794b2d3371726cafc36ec6a5c3eae52c8bc3e9a4c4bf2c6abcdd0fb0b54165abd6d139b956a094d29b5b91a1e19ea12bcbd59487a6757a595b55d4b29ea8a9aa5c8e76df0a12f56555e962f299aaf4bb48b2d2ca9d5e6e52d374cd53a08d71aedf172cd202cf91a3f07)
(br 128
(br 150 (k 5 7 0x30cdf304b08c36b69b290c130ccf44e2460a46b0a9ad92c291a0f79) (br 145 (k 7 12 0x1737d5b4618c356d3453e664b95e9f8c9a5d332bc6ba62619b2bbabadc5eafa564a7a66bd734ad2aab3a6f7dab8d9424b92669ad534662f2a352acd6d8b5fd735b66652e9f2f15e5596e5d97a609336b94b67c1c3036f564abb06c0db579596aa345170bba5a7f79b38af2ae9dcccb52cbb12cad15e6b739) (br 135 (k 5 8 0x14d4bcdf10937eaea69a397d2caba9a55a963465f632c2a69bf13) (br 130 (k 5 8 0x9d8b399adc8ba673929e2b4b7619ae365a32f1b667c1c55caf535a267986df) (k 7 15 0xc133cbd30c344bd83a349b2724bd072369652c9ac88fa41c6ad55914e95b2ecab25ea7af241e674b6457a55d3b364a16b55a56d2f59cab87d2755e5097a6cd553bbe9091f49d252bd5b453e5eab8bd83d2ee6b51764cdaa5194d6093344c99a62a7cbe965bafc2f6c2579619fa96424c3186bd2b46aa137dab9530cf5fef2849a34b1a357838a352e5e15e9d8bb7d10a50ab5bf37)))))
(br 152
(k 7 15 0x5daaad524682d34a9c1cadcbc5be76a320aa3a5e17a6caec2ee2ed2d6c55c24adabe4634509a99095a5059d9475715741e6e558d589a0a9dcfcb995e5e883a2aa3a76ad2f56dab8c3344abb02b9d3e5e15b91a7709a6d2c6aa5e2b4bd5b54d1a32fa594d89c3c3ea3a15ac12d2b1344b4de4d219ea1344f226e60a9aa155523186b543d722aead53612df)
(br 143
(k 6 13 0x4b429b3344e5b61675911635154796de429b6196933b492dbcab4bdadaabcdd4114d4bd07b78a6ae45f20e662ed33898b72ef7bb1d549ba2625f37556c64deae28666d1)
(br 131
(br 176 (k 5 7 0x1be36e7eab89fde6b7370aca84b9adc142e6672d) (br 92 (k 6 12 0xb30c9dcd65bea3a6695a48d055e85ed2d3f4993344ca5cde5b7907d6886a5e99a6d8b55052d6b9676d) (br 182 (k 6 11 0x33c66ac49c9128ab05092462ac9757959b9ad22bd6a2bcb5a08af82a6ed10cd5885aa25825050533cb2aaf372d5a355) (k 7 15 0x69ac8f2445b5185799c888de5514c8b584a84426f26688d33466a133711b1329d422dc6a212a12349a334b2424cab12a256b04132cd2f4b72d4d5509827d17a609234b505668af2ae96ccd9e8915a4ca7256ed25aa8282a6e1825695eba8ef7360456d949fa4c53d4154d4b9b8cd82c46f2424994e457a47792d505ce84990a8897c6d5a9a5959ada0c66a9cb2a22abcdeaad1))))
(br 155 (br 104 (br 151 (k 3 5 0xb1aecdf43d4b) (br 171 (k 5 8 0x1551693ed84606aac8a2aad27459982aab34b4a12b2ab36d) (k 6 15 0x6aaed3f43d4b0bedceea5d55e5d54bb28c695ead5f4cd5b54b58676df306828cf9f4a135cb3554b699adfada2637e7637d5e69d7f15a8eadcafb1963879555b4a10fa2dac1cdafe6ade69711))) (br 92 (k 6 10 0x14b20b574bca7b2a8b9be89917ada776109ddd5beab8a59b74f43d955065f6d1329d97a56c5096b3b52d2d64dbe276df554ad2dc56b06c379) (k 7 14 0x9930497aaf59365091b21628ab72a8a655936542284fb612c2212ad888a5d3d9597a2456caf43d4b88aea23a99125691e4d90d9a9a8e9da5aaca8a66ab423a99509f6c20ada976d56c451379165508b1364c12f22c8d2dcb5284a8622212a1aba5e5ec6cd4ec2285093e8bca122bd5756c45614bd1355))) (k 7 14 0x2726ca846cea4b4a52605659c8c1a68a137e23551424ca53911b2711f4569559c8ad88a24303659ca8e88de433d4d5a4894a4d996899d557e37e1f6105eab4df3549da6837ecb559caea1572d2fc6a9bf0fb0ae45595356c67b7cd553646b0a1ed1))))))))
  · exact (br 94
(br 136
(br 102 (k 5 10 0x29ca310a51acd4d20c9d23acf41d1508d215464c88fc555271) (br 137 (k 4 5 0x67983452be6eccc67a9a54e632d) (br 109 (k 5 8 0x2a493a9ca32ac9d21e93a069b24e8b9cc4c6a611b311f485c493749e3a87) (br 95 (k 6 11 0x25655ccd455ed6f0e247a2c2de0655d5c5396655c9c5396655c3c59a2a679ba3293b16d2b43ce6a3) (k 7 13 0x23c9b21cb6a3a37cdd4895315d1d4395145529d6d3c8e90e1b0c13751a8e947859cc859225d1669f08d398912e93f9f23a33cc1a2e444555743d27988b33068a43d378e9315b460d1482474599834527731398b320cdd274ada1695b1441d565993a894888f34cbb2dc40d0f4facc5ba642351294aa2a72a4fb2f)))))
(br 152
(br 109 (k 5 11 0xbb136559670f0a2628c55ca8c879365990345d4d4a51d43d467149c51952c127296a265da4f07) (br 95 (k 5 11 0x23d6b2e49f1acb329c93aacb70b9b58b655a8c2de0699a3f3b) (br 137 (k 6 14 0x136bb2e4b52449d10ea32ac47a0e6f1dc23d765590f2e54683a7c5493e51b7c4db3c4695641d36a7) (br 151 (k 5 11 0x19b62c5b1ac8b28b6b1762d917531174348cb4aae18aab16e1e91a3b5b26eaba0e8fa9b3b) (br 186 (k 6 12 0x8d27d1d17799a6e5dc9f2ae1e83a2e8e97645d1d8189f9da8c488374d248d67122ba52b893e51d3940e3a87) (br 67 (k 5 10 0x11f4756b40d0f206489174dd2341ea641d0f2b8c10c491469034e5498e93f59) (br 53 (k 5 12 0x9f2aebba6e8ba068fa0e8e9732ad6b50ca1d675a23b3927c73cf8c51647137722a3) (k 7 15 0x4faed3b22cab136b5976559899d947535954a51d2090f21e8eb744d9224fae448b16b214e5aa6cab2a73beb98927caca9b53477921769f0e3392d473dd848862a2b7a9c8e69b1376b0be39aecabd689b13f3b2ef3ea311662c5ad5cbb0e28b18a6e922ab51e444f9431a53b13f55536b5a765dd4c5597645a7d465d))))))))
(br 156 (br 96 (k 4 5 0x44cacd4cac9a451c2c899471d) (k 7 15 0x8ea24dd70451ae48ed242469db126b19b5d2463f22747b895d456fa94a3a7128a55cb52dcdfa8984b4aaaa984226cb52a4a3274d21f5bd336168ea042fa969acbed754738aaa13eb96556d56545474c24750361)) (br 168 (k 7 13 0x38ae4cd24685dcca9b1297a166b5754719aa38cdc4e84a3e545ce8a93c7444cdb335325b9476f85fd141af22b0ababac743e90ab938846a5e85a3a6b0e25c8fa44a3f5d51d223348fcbc8d42c6ec750242c919acac99a54a155560ca56d) (br 172 (k 6 11 0x51c26d1262d25612c2510c443d474888aabe97a454394dc446aa697a3a14654a34b750d1d4be52b6b048ea1e81) (k 7 13 0x17323f4721e455ba2fd1242c9b62d2427d0b4be8a5c885d75454f5474887919aa924e516e621d0735a8e91a4dc41acc567c8994aba42d4517244a4442cd62087f49b881fdc4a2c4da4b8a04beaeaa6aaae08aeb0ba1a4b222ee85ca6f242cca99a1d68b495b6e247444af329b4b0442d6657d275163e62a3a277034fe5361))))))
(br 143
(br 93
(br 137 (k 6 12 0xbf07e3a9329ca52bbb0e9da5c9d82e47a5e519515b57b2f75fabb4e2229cd5f2e28d2e871695553130523a2a5a9ea729dc5d47) (br 151 (k 5 8 0x314b7292a0a642dee27524699a8eb1d3491e9c6dced29) (br 109 (k 5 10 0xa2d5d4725b3715f2bf5743aee27d399bccc3f957a9a0f274a48aa6260c0c9ea825893f3b) (br 158 (k 5 9 0x127afa5a91d2499a3a57e468bce4a8973a9abb0950529) (br 102 (k 6 12 0x51a675112e4c93a51d7c631464f96628ebe7f162d349c5f8b33f8b32251a69a4fbb4ec4cea269a4f9f) (br 150 (k 0 0 0x0) (k 6 15 0xb70b749e3aceafaae93a86b4e875c44ea1a7523a46a1b174a423a4e9a68a2d89d27c5a13e71314a91b89f2a4822a49fd694616334a7681d145b5a4a3258a927ca32a8a925c99a7c9d3e972bf)))))))
(br 105 (k 7 13 0x11312e4f946589725993dcda2d2f0b92dd2e16ecfac53d3352f598b167c3ecf4cd44d9e4e52d426464e4cd4bd2783c2ca292a9ca2a9399a3d9299ea2697cecbda7267a7625d0327d623448f4a53b9ea269b) (br 129 (k 7 15 0x3fa6ea35ed0b06b0ed462d8f645a26970f6c5b36859169f04a487c18f77b42c7f51a264fa6c2cd6266a26cf1368589b5af0697adc2a54312c51952c1354c52ded6bf1315c9525a9626794d4a4874f97edb) (br 147 (k 5 10 0x2cd7b1ec599868b19d3b10b4ce92aea773d186cd0f69dafc2869b136c3952b33f8bf33ccedb) (br 75 (k 7 13 0x22a96dad8b16ca993ec3afaaa87727e7296c2c4df0666a7b3b1464c8fe28c8d1fd6d2dca98c64faf67bb58b62275f0948d0631ed7e4f96b7b1824c90a4fe2d16153a2a5ab12d73d44d3628294a72cfaa284ac52d18667b34a0cf488c4e1757) (k 7 14 0x9d9b6b323c6da6c9bb0c9daf6b70af93757137ab9aed657d3726f435ac9bccdb62a73716ca9d7e169d9334ed1345f0e50d132fc66a3aafa7689ccef6a30c3af73362d464da7685dbc44c7f16e4393745c772dcd76b62d462d84df0666a7a97a8e7627e17632d68583ba0c4396ca9ac737ab84fcdc6f16dafbd8672357e42d45c3ade48cb59b6c5d5c5f93e47143ab99d8705bc3a1c5ad7e6d99a9ecde668b))))))
(br 136
(br 137
(k 7 15 0x15353c61d176f9311369729c54e1d76698d355553a3d1442e76a9a5ea795b26260d568b570b4b1438a939d29355a2d4467a0e2daa8af77321bb528b8930c8ecc6d2314d3be987256b8d1d7755ebe5454f53545969bb330a99ab693755557eae21c6f37ccf26297c38cf25eee5152925b318b9515554f03)
(br 151
(br 148 (k 4 7 0x10d3748d22a869bba9286cd4c4ae99b45) (br 157 (k 6 10 0x4cc81a668aa4e91133b990b50cd628d33c49731ad23a922a93a66abdb45893a8ab3460d1437d6f8a96d34eaf31) (k 7 14 0xa3274a719aa914585adc516c298adab4a92959454c4ccdb6e24c4551f772d39d45cd0362d335d8629a771b5933ada5656d2bd3a1c93a1e545a95251d0bb59983453377251486db4cdb8899a9cbbd3a643169ec8a1a574a4882911ba20923a91666ea0e4ea2acd24ea1cc498d14bae28a0db469524a1a4e91282a4ea460d14a1cc4ea2e661b13a90d2915b545be90f4de3aab)))
(br 109
(br 81 (k 6 14 0x45ca88ea62b1abca1642e8a282a1aab378aa136319abca1619b374ed178a91753ea24ee8a84d5c26d29a1aaa2a6624dd8a86c0c4394ec38554c66f3331623d296293759a630f) (br 135 (k 6 9 0x4ba6c25d36a9182cf0c55493abf15258a7c1df5a4b86e1ec533ca5255d8721d1eb3316478ce60932ab) (k 7 14 0x96a8b3b54d374ac9d90b2774527683a165b4b8ab2ec4f19c5b1262a45cab2ecfe5151516cbb4594384d5c1245b1fca7a1a5aa9a9e8591761ca79d866a6249263459bc0c589665584596655d5c7721ccf2d95733c925389726ca9274bb32622686a72acfe07b12499306aa9bd6d0b112a9d468b27157438a1d5cce3b83f9160fd7d7f19d8753853da55fbb931176c52aeb350e6e4dc5dd7e4f33)))
(br 102
(br 186
(k 6 15 0x95374a8a9cbf28aa4af2388524746a2089a2c92a6ea3c69a4e49d7e1948d25552b3072bca524e92924485264ba13e614a51a7d28ea2a926ead30d)
(br 193 (br 134 (k 3 4 0x5152d5a529) (br 167 (k 4 8 0x5da06aba1eb362c95a3d43) (k 6 15 0x14516b28c2f41c839bc771fd665f9495151ea18fb7b143afa6e878a3264a92c4e21c479214b1265ba50d51514fa5d1474ed6647a8673))) (br 200 (k 6 10 0x992a43290d4a9ba3ea741f53a4ade44e92a4d0b323cbbaf89d2159e375568bac4a1a1681a12a2ca44694d2c9826e9414e92b15) (br 221 (k 6 11 0x13e86a9c86afc549767d15740d63456d657dc33c9695dacca1a9a0e751585459694369b0e5161e132dd2c561a0a6fad) (br 228 (k 6 11 0xe2b367425567791664725aa0a3c9ba827d33b454354306ed451528ab4ac4e22089bd456912a6e8e34dbc88693d8731686d4ec39f) (br 235 (k 6 13 0x9491e5de9c59dec5da169f2d30d026d4529585459b9bad2b0e53545879531bb4d96867de5455356d58683ad) (k 7 15 0x13349d4550d0d1f4832c2b8aa68a95118515a6cb496a16a1b74a78dda6a86a2c3c2ad4d4a51d59951bc91da1cdcbcb461371a265ba588b13896d37482b0d04a4a9a2a4992549d116a711eb12ec599765397e3e92a1b0e26e92a31d384b94647accbb166dd152bf1f49ba5a87a56f61527d20e51ad65dacc95a3c81a6669d0ce61f4dd2553e28b5f3752d5a61b9f)))))))
(br 95
(br 200 (k 6 10 0x29a94abf3321f5340c4cd163161e51ae6214a32de06ab0a2cdd278195f5a666bb15f176c550e668b93353d17506064cca93161f6b1695f4dd4de664ce4e50e1f2b) (br 193 (k 6 12 0x51ceca9ae6b5a7695aed6f051aec8b2dcab9ba922dca9b14a9524d59d8b795c0c57eae65c8f4885dd7d37a2c9c29ca9ad8c355a570f) (br 214 (k 5 7 0x5da56c5176572e29499e65e9b3347451eb6b58dd99941958a2c5ea775) (br 221 (k 6 11 0x5ec8b55c959165bc0c2ccb645ccc316d6cba530f0f645a56bd90f39a8c99ae628e6eb4aec5059d55549be851b15512dd276e84fa3595b685d28d3a54e3a28b555a61b75) (br 228 (k 6 9 0x2ba96a8b0317695a8f6f2be2ed8a8ec9c8ec3ca395f50e6e2a64e5396f3322a48a8ab78a8e1c675be665ed8d5153393a1f75) (br 235 (k 6 12 0x45d6c3d91e51cac51cec4ea3a868fabb13e5055570561526fa13e8d656da455314e8819475523dba5a52b86a3b75) (k 7 15 0x459673340c5154393a8e9badeab94343d378188b99d6c28d5b22e66a9a86aba068bdac4de1e2a49d29e668190f51cac146c51475f526063164e99cec5195728ebe55ca3aa92bb4aec4ed538aade8b8abad21a546a2cec2496e37546a2cde0695854e1adeaf6a7d7cabda48acde664eca9d5c9db2e9127745176cba6f33938c549e1f75)))))))
(br 88
(br 200 (k 6 13 0x1311094c45f0be2daf9095150e5a6525162e8d262425335150e255563459f1d1a24aa744c6bea4a8681843d7cbba2afaaaa830d1032ae62d494134a3add) (br 207 (k 6 14 0x1a75757d5b49f0a94aa7451553afafa516ab0d32a81a62dd2a31d103514e623a4e98345de97725a4ea3b6956d310d4c137507bd8911757d5b4a2a1e51b52b6a34dd19f1d449451a72d40e1b83) (br 214 (k 6 10 0x4288543c750d3744c62e8d4a43751d9ba564b50d305073762e4b438b750d678dd4757d558dd4365383) (br 221 (k 6 10 0x256de9cc87e9c2552e6e98259a0f7b23aa28ba1c557206a343d1a245ba8928b0d2628693e5255327d7b434764370a435524362f75) (k 7 14 0xaeb3aa7933b68bedec5d53e8a849228d19e3da0e515a22dca94aa748b903516bebe97daac34609274897d34b744c56faf8d35599f1d169b6a624895b4b5692d33b50d0b262b4cde8a25a6e93b374ae062bebea5a9bd143ca464e20e8d2751d8494750d3111a4ed161f8312287a66a8a063489d5f4aac368a84898d7cab33e3a2869dd752d25b5155433ec254e62a8a534528aa1da707c9)))))
(br 81 (br 200 (k 5 11 0x14322f4515695c3c9ba56a4c0c9ba9aa4c5428a98d7d174a51a869ba8e93b75) (br 207 (k 6 15 0x13a6eef458c8b4ed0b9bb5ecba568391ea1dec4593226d825398a5da24a2a070d37a614672a517bd8b34fa1b75) (br 214 (k 5 13 0x2349891add4750d12d58cab9ba8a4dd7322e2e87ad611655cde0625b3785a5643e8783) (br 221 (k 5 9 0x5345998a5d9568928e9da86730c54c66ea3a56a1deca2a070d21a4770a27ede8b95375) (br 228 (k 6 11 0x17694acd8b1bb5528aa6a3ac523c87cc4a2a070d50ca289fc6aba51d95505316e9314ea3a5161b75) (br 186 (k 6 12 0xc5256f65f4ba2ccc1675315769e45c992cd3e8d18a2c92a9d0cec2ade4ce62dd13b1d14753d8954d1d999695568b0d) (k 6 15 0x54d2b58cd337c9da169ba87452a64de1658577a2d5cb6a8b5102ed3b598bb62a5c2ad2e6f9ad734c66e958c58bc0c29f535dcd59b93753d4985a2ea1c5494a8a98a8e95a8709256558ab448e70f))))))) (k 6 12 0xaaa9329454a8a82bca2a0a9413ab2b6d12e67a0e8aada9d12220ada84d74306a24ec74293794a6ab0d))))))))
(br 129
(br 152
(br 91 (k 6 13 0x4dc9dab6bba66a1a4e9bd64b693a3ea1a8edd4aca3ac1a1c4ea1a84a3ab121a8ecbc2d884cec96b5956bf) (br 111 (k 6 12 0x22cab156549a66293b22cab51d64ac8f645e445593e51a766b2768713a96a3a848dd27722b12a699a7e9d917132772f) (br 96 (k 5 9 0x53aa45a90ecb95253a6c18d7e6794f4311ab788d8ea5ea688d94aab5114d87a1b27) (br 61 (k 5 9 0x44d2f14365d0f5392e4384397eae4a5415654d43e6ea3) (br 56 (k 5 12 0x9da7ca926c4b62e152b6a87534bd17b8a9aa090d9491750cdd5063aa3) (br 51 (k 5 7 0x33cd325c9f2ec9b11a548892458a112b124536a3) (k 7 15 0x163572ae3f17e58d0c43a6e93cbc468b929cb32368629c4f17cdb12c6f1dc7f21d36434dd5482448a5a8de9713f50eee9daae774dca691a4ea3b1762a8c4f88d50c8b8ee4bb1546530bf21d132c6ae2c4a6a1a5e224412345514e378ee3f90e9b1096ea1aa909b87831146aa535599bb15465d)))))))
(br 160
(k 7 15 0x45d791bb432cd0d22e29d0b21d3749d17b991749f122e502cd08eb0438a8cb7c8afc3a9435893a4e545ad86ed152dbc96d6b4cd4b4dda892d334dd21a6eafb4342c96c5d0f8ad64374cf23a7b264c12fcd61831d374cda18dd5b460b36aa24f1d5b4dd335663edd41c692188b56090b2764f973435550d519552e57956d15565aadb14d4a61a28cdf2dcc18585994e9bc2d5150cd32de2b2f)
(br 132
(br 88 (k 5 7 0x21b5b23a66da4628d666a1b3f08d62a1a53b3c8ea1ab3) (br 104 (k 3 6 0x599ba5550e3592b59) (k 7 15 0xabb34bf36c2ccc51f4ddc888ee44b25c9441bab6a9a86dc59f5197e6d951668cd2be94a6f51c89c41ba9d2a4b520af2389722869cb6c9cdd49ba9a9ce0d59a8951d0a044fd2754487c18bfc892a4cd430fb790a45a686a7a8a9be449baf351aca44264b930902488234b538902a316ad537c9a18a711d555184912050b61)))
(br 148
(br 102 (k 4 6 0x3ea34a926ea2c2cd31694df7743) (br 142 (k 4 7 0x545453634d162519b73f4bc9fabf2b2bf43) (br 134 (k 5 10 0x42d4397a265f962910d1a1a9aa4a1e89a5e9dd649da7e7d) (k 7 15 0x1a291041b4a2a608aa1c522a2df4292b331579ac85ade85998b59d4a8a45d735d2f2a18f410f5998b5910455ae9342a29ca8b0b43eba12238982851434e582c8ee6fa7d17e898bf44d1a3d9435453e97a8b4d))))
(br 156 (k 6 12 0x12d4dc689835513a6ea5b430b12fe5a6eacc5f589afa762fa4ae54d1624aa25b71348dd5a4b4d6d15ac969a2c3444d0244d8238aa27d12754d0b53d3f45d43afad31d) (br 90 (k 0 0 0x0) (br 164 (br 104 (k 3 4 0x15923ab14bd13) (br 168 (k 5 10 0xc4a275f287534bc57cd59faa693a5697a871d2bf71) (k 7 13 0xcd2e44eb1a62a164fe2a6a83da17732ae439ac89a5ee22ccc507b42ee6359134bdc7621ac97089598d662e47429112f4ef124be3aac8951acb31ba8eb150dd095f4b46e8f3a15a7826149fb744be3b69c88dd436e2b130697a26383952a9a9348a1af2c3abebeaaadd4b6b249d9a2d2b16d5a1224618eb046996b2ed3f59861122a2a3a66ac49fe361a19eb4e5c6312ebbdad3f2ed8b61))) (k 3 4 0x62ac48ecbd13))))))))
(br 150
(br 160
(br 151 (k 4 7 0x48c91a86ab287a7292871598aa0e85ced4d) (br 158 (br 38 (k 4 7 0xb52929512266b74591f487acd43) (k 7 15 0x8bd5caba44a35a451c3cb505d1cd4f48cb5479233c9765b03dbe8dd3348a2e9aa071aa6698a33d2a5a85455d0f3e9234a895335625a88c2e87a2c98a6e99a312d2aba1e5196a3f256a1a7641cf291ad677)) (br 109 (k 6 10 0x54d274acb1a77171770d27693a871528e9da4f0724e3199f0b28e53e1e4553b5d9794567e93f244aef2a892743e2a49e1759) (k 7 14 0x5c57954454972488fadd172b158445eae5e67645ccf4eea6526162d2a2b14306f2a4a54b958898982b1664609623be54b498258df5452c93b5ad0742c9898283ac4de25685a8d07354c127695a8e85a0e938fc312c6aba4e4dd190742c95de6c255cdf276a3515bb592c22a31748d1543eb2bf))))
(br 152
(br 137 (k 6 9 0x37c9cab2a895160cd5a6d5c356aeaaa9b3b1579da9b3309f22eae519575aede2776f454a76fd4c26cb4decdbaf8d53126ad7d6155e7660ea73f) (br 109 (k 4 5 0x2ec6acfc8aa1b3350c8aa9b53) (br 95 (k 4 7 0x1332ed3749d2324f17286c19570f) (br 88 (br 207 (k 4 4 0x10f41ca9c5cc49a6436b33b) (k 6 15 0x182a2976b591635459304d242c5c62b42c485dc36b33b50d332b32327631667072870f18348ea6a1a67ad)) (k 6 11 0xa6cecc486986a9b5317163d0dcdb126a94f31251c1d0f9994f49c629471724f0da997937d3343e475917b55cd337cb8a928aa1f3310dc4c8c20cc58ba4649ca4dbd4786d4eb287)))))
(br 168 (k 6 15 0x2beb8a8c5d9a77b55cb51f5a11156d0fe16af25c8bcb34b9b88fb9521e8998942d2f838cd8ab72e29074551ad091548d71cad2448d15a4b5445566e0d654d) (br 172 (k 6 14 0xaa812d5d6928cb544ac4839bb61112b0b04839895e6466e952314454cd374850e86ede555d282562a44a9186e225e86c1d4db0889112b312b7922b55164b0952a2b758349) (br 176 (k 5 7 0x12f54c6290d48df54d17966a7ab6859ae56dbeb4339) (br 96 (k 5 9 0x19a0b50d356da3e96b7115fb68fb7d171d4b2a5359a5f68b49) (br 164 (br 72 (k 5 15 0x1895f449d154a882869125c98a6e99a0ba6ec2c9ea6c62334ee745953349a18b0f50d0b71) (k 5 8 0x15348d5d4bf63895f4214955cb2a2c59a2568b71)) (k 5 8 0x3464d9bb791465aad33d19a336a715071226da2e22e9c4356e242a259a50cb35cac433563a1))))))))
(br 157
(br 66
(k 7 14 0x1290566bac6974dd23663151315a49128e2b4913155e2a918a6cc60f330e227ac51444f98555206c211a4fd8481d08a1cf4956888d335621625fd754d98c242c4536f77184c9c3aafa48d7d2e8fa2c4713059a28dbb39)
(br 52
(br 160 (k 6 12 0x515bd1f56d37486ada6ed646eafab6a1ab1334bf0dd8aa0e93a8b2f1278394686b6c6f97693aaf3d) (br 156 (k 5 11 0x2625d21a75355c1175514cd5b6be6e8d5b4dc43ab13a13044e8fa309837d) (k 6 15 0xbee84488e24fc5496f1518471a4dc499a2a204611049eac45984d64bea9ac113d516920dd5356e6f9ab09acb449f9a66fadeb4b8adcaae3137536e665d555849aa13f3adc7424359daca9b31)))
(br 38
(br 45 (br 160 (k 4 8 0x1276e8b237937154e53f) (br 145 (k 3 4 0xdd2268d16e60ac4d5) (k 7 15 0xa4dc561685394a4aeaeb312c242cd59ca925d56d5766242e535f1761775fb19be5b489d7e6693e6cbaa7a89931aab4c29b091c48952539b8939609a260c58dd52f989a7872eab8b7498a5241d57336128b86acc5a13462a4c5094a67e1d4d59cda46fac641d0999837cdbc4a5e6acc5094a67e1ab314a62a5c64f73))) (k 7 11 0x2e2688a384d8c6fdbc4f612d3262689be162a334cdf84d5ca08aaa82a31feae505be44da7392ea41d9f4256266939898ab97cfc9baaa2d6829ca932711351a4e69a524695548d3e4350919a6fca56211b5fc4a5f33))
(br 31 (br 59 (k 6 14 0x97cfd3309d4f4cd5891a4c561345aa3461709083ac6bec4a1657daa0f59d2747dbe844a747db49896ea4739226588df85a5f2914641d0d5899a5f9276d8df97a7b412663f91542d1351d4749) (k 6 15 0x4c4c1113688e240a6260a3427eb719c711ecc186a268bac45898268a725750d53662d524f2f2f631a570b48c41d0b4a515ba8ad8c6b297a7a49e9341)) (br 24 (k 7 14 0x12927e376137121359127588c238d24374b9225a1588e339145a486eb7e521fe72d122a94a72c12524fa9ac491a6aa5f3110d5b6b25f99a49e5e6da7b4110b84a929493f45d271125cce509213a15890d50d393150214ea1a13712135919a46b4329489490b14f61359217291bb39689454a56928b594e5824a5895349fa3484b552f988b699b7528b2f22b594f6825b) (br 17 (k 7 13 0x13f25268b4258ae30910d42d29a2a7e8ad0486ada6ece4a6cc49fa8a374711ba38982d0ac44a6aaafad3610ddacadad19c8bcb525c8e23356371163a11624aa7ad184846983151bb394253f4bd4d98ee41c612aca524a52f688235be69977092ae6f97669ce56260897a533f21a6ec54b8b133998e742d9a6519691fcb93367e5f5691fe7229d4744d0799885b077b635339390b3468b49) (br 10 (k 7 14 0x13f1aa30b42489624f5a30927e99cc46aaaab699a6ead291ce43350daa90b6e93f4e6beb4a47490cd5b6ea49db649e5e9ed044354d374cd526e265d3f44d69556c24cd824f48aa8b496896121260a26b14bcab9a6a2c2e52159afb0e69c34dd9c8acb4294d756d1a691c34dd53662564a2cbc49dd56e99ab6dd4abcf6825b) (br 164 (k 6 12 0x37cd328e8386f3f5a47f25e89a8e83ccc5f5463fce44350742c9b4891599c9c89d144fdba9c8c15c6aaafa825a49ed7d4f1b73f1a3278aa4625f3f37d33283274e60e57cd3898bdc9d454e6165b) (br 160 (k 0 0 0x0) (k 7 15 0x1290b1334cedd4db84dc484a4e42773591592c53d84b44c15842c73a388b121c9544da257d69b0982377ab3922a455be698d327d893567244d754be7e2fcdb99cc435672374d52170918466b3a33612b14bee21622cc26b213ab14f5222c43547b84a1699d653d44d2f688b1375821ab555a6c233ab13552f6843767e699be99e2437e2a3766759536626e486a26b14bc5b97babac669c2e525b))))))))))
(br 66
(br 185
(k 7 14 0x15953499a2ad4ad24cd0faca9b315f45c517879234567e4554334e67290dd1ba6697475b8b2a2d6bdb4459586b24cd3f4f6fa62d554c69b0926251e3a8390b28e9fade97e2c4f48d58ae268b14adad73150e1e27b0f27e9eabb1da898b50d0f42d0793836e8e5ed5143a4f0f48caaaa298c1e6617e6d946dd2755d2e2689734d4f62b49)
(br 199
(k 7 13 0x27a8ba8645d159f91550e67291295f5599baa6a7a9a9e8b0aa47d9f88ad66870925e54d13ac897b747d5751394909a6cc416f1d44d079f90744e662635f5555723a7f4ce4e4fc59a62a1d5c91f1ca192fb732fa721c238b29884759ddc4397e33e1c98c9e1f49)
(br 206
(br 171 (k 7 14 0x57487a128d0a89761e93a135906ece527ac9d457484d64ba5651bb92bac889bce527426b3ad159468eba12d268d8552509ace541e892b689d3348ab74305316eada1c59bad229094e45c8b9226629d63448a62dd1f440b34ba272dd5b49d3adc468ab24fe5298a134d09eda692cca4e8aab22c67256e137d) (br 156 (k 3 3 0x5f569262a3) (br 138 (k 4 10 0xea6ea45a153529155952e531) (br 147 (k 4 10 0x2a23c9a260a630f41d0b5f555) (k 6 15 0x51cb4a46bec75072569f9a56357b5d4cd574a6dbd7da389fd1c77db9430b6e3d1c67d3963438cd5746751eee152ac97e870dcd595c675df0f0f)))))
(br 213
(br 164 (k 6 15 0x5bcfd2716f11ccdbb8ae338b350d31abb0e4c497439434c64f0f13d878bf50e46b4c5459a865ba7293c2c21cd348d8a47a631326691a6307) (k 6 9 0x2cd4312350e7e50e2a99ca49193d4fd8a4ff82c595f65529a1c248397d57d33a1937e08a1b2aacd7f17391756e91ad690941ebac6889a5edd576524be9b31))
(br 220
(br 171 (k 7 15 0x669991f5752755d336b25d1bad6b1a9eada4e9d48499a0f4694bcc1aca3498b1ab693a216bdd651a3ea2fa1149585696e8fa66868b748d12adea74cdace544253113398a735d1f49d634cd2e898b758d5b49d3adc4565a2aa982b8a928490998d3485a2699a2a2870f4cca1c2d07a4943555951f672346137d) (k 6 8 0x13f23b274548ae34a8a168ada5331595487725d66474b962a622a34716327a1c3c98ac222d6243ce2a3))
(br 227
(br 164 (k 7 12 0x41e7e50d319c87f6349155d3193d7d3317b5ad5b55d079fa668aa876909755e7e99c8ca7a7e5ed6fa3859a6297bbb0e2fc85aa6a1a5eae28698a5e4e23c99a473150cce27e68acc8f172c54c468d0cee44c8f62d3125da7246a9d5d0f0f) (k 6 12 0x14d28e9ea869fa672926648d4f4cd3f4f58a4f53f4cf824cf1635b5d4f529a1c246eafa36d5b42e865f71739115685516e91a5b53a48d3356ebac688ba7edd576524269b31))
(br 171 (br 148 (k 6 10 0x4cd2350c9fb32374cd2c6e2aec2448e7e27b435ad239cc5c69abee98ab26d8a56ed698a470f22f1318baeb32bd891c3e930b) (br 190 (k 5 8 0x2870f4cc93aaaa1c2d0713db09a258b16aac244e8faa1aab39) (br 166 (k 4 6 0x1592e4b320e87d250921331) (br 202 (k 5 10 0xaaab254662a49a2dd1828d131426b2468ea345badea74c5aaaa4b358d) (k 7 15 0x84915316b24c509bab0add6356d4f4a8b32c298743d994deba3e9312c53a669616667a2629ced4a4d5585266ad991666129cd747d1174e66284a74cd2938db89748aaa284909b699a8d1611bab699b718492362d559c8ad9ba3edc5852e36d63663ad272988dd6356d4f4ea4c5494251ba1))))) (br 45 (k 6 11 0x288cea1cfcafa872712e93927598672a4bf6295b48e6249d5f2bf47a1c3c48dba4eaba305713469a5667b1527e9c8ee43a8f1314787a7293c2caaa6307) (k 7 12 0x41d1309b238ae3397749cb34b93125d2743c3c4aa7a669fc43e62b09432a4e258a8c41c3728e7e9c90b4757d9390744e6623aaca625c99b472b68727a3346a4e9a37707b5998aa1a6327879dc41d1d42cfe474b94c46b2628f50c3b90eb38785bac5463f)))))))))
(br 185
(br 59 (br 164 (k 7 15 0x1274cd3d4551d48d1324e99a86919234d933898950443d6cc5b936c15147f2d90f44d634fd332dd0751cd77b1134566655d7729e1e1d8d3259134ddac34cdf48a1e3f97b4fcb32d927515331370f0d85616c7621e5b2589743cf75b1275152e3353d3f91551aac6997560d3d4be4e8a92f87c2c3361e8aa66db) (k 7 15 0xbdd654d12726e9fa5f8d515155a6e22674354537aca9b315f442d23b886697e93dc491d757b436b256561be8d14c69b0927e2cccf2fe1e999a636ce24fc674ccd33d9822c57727d2f5196f2914356e2e85943615319ba46979be2ad2326d6b56d2f9f90ba290b41e4f41)) (k 6 14 0x14148d134752ea396e83cfc4f63b5123a2b357898d385d14558cd5d4bfbd93d3f90b41d0dab90ba2c9c93aa29894d86a268accc4f97d174871d4599be619a75f5351e2a58237d470f))
(br 59
(br 199
(k 7 12 0x50ee249e9b3158499a63595f489937879438a94348e7e44e67290ab36d8b99959a1ab6143accdd2785a470922e85a6e97a466f9434dd2f48db54c61e56e8a9f94393d04afa466995b4752344d079f91d41ea24fd135a5238a8a0d8d434ae4e455135a5239993f27e97d5c871a2a71326f983771826fc9e1f49)
(br 206
(br 164 (k 7 15 0x16957d2334c5ac66d6d2baf8a31fd562264495686d7da66eafaaaa473f246a3ce4286add7cdd4a67eb4a47151b663491516b685a56aaafb271625595258d434ad4655ca75dd276f89125e89b45514c88d5351d5dd830f) (k 7 13 0x12798d357966443d8d5d52745663715a42266dc3e62a2d657d0cd8ba1e85abab8a1a50e2a56d6b48e7f292b6aca8e938b8abaadaf73751e1657d29566862fd3f91c245c5295ed0baf9592fe464a4b699b95b4aaa1bab1226d1306fb39))
(br 213
(br 164 (k 6 12 0x42ca6a168eda4d322a51aae83ad651616a1a575f1be41e669fc8c58d434ae4e4bd2b9fd0495a2691a7e4ad3d48eee439434bc8691a6ea9b31ab869a3c9937e4e0aa68e5d4f0f) (br 152 (k 4 7 0x10728297d6ca32b3332e2aca52a0d0d13) (br 160 (k 6 15 0x13f49c62a2e93a869fa4697272bd96686ad685a46a1862290ab42ec6b5ab691a863f1b697954b5923a19ac51a1e9ca8a93ed493a16c3) (k 6 10 0x14326e9e9239f93d8795d33543a2ca4859434cebe699ba5e543bea6e50e473926687a4e9bab68595fa195921cb12fe4709))))
(br 220
(k 7 13 0x17113f4355d87a2a99951a2ca413743af943b4a6e919295f6ab391597048699b71247a15886a6da5497238dc5a14096928e99d65752bb3d689715353d4fea3090a3a2a979d49c8fa869ba5d356e24cd4754537ac95d949134be9b3121644d0baa9a6286adcfd472b6a2c9d2baf88eae2b5a9a97cfd4545533b491534c3fcfd3391855a9a6912c7321ccd14edf2a298a8c68a6446b061f49)
(br 227
(br 164 (k 6 13 0x1a35fada56a1c9c4aebf3f0fea1b4c56d6b9fa8695a728ada493a7f411a69fc8c91ccc91a7e4ad5f4feee435315390e25f234fd43ab97b42cb7ccd43a38479826fd6ca6ccd0b4ae4f0f) (br 52 (k 6 15 0x21a6eb6ac6a8b71262ac99a9ea72a89746ea729e9d484a1a66a34636e2d527284eb4336e3a126284d349cdf48aa1a4f6b683ad65c4cf85a4741) (k 7 14 0x131316e2dd2f298b174d50d6d27ec2cf49ca8684a82cd2b26aa82a6c34aea462b2c197f23bda26999334bd13c5923b59332cc9f96c9986c8999a2b12ca0a6eb650d6b4cd136d8c55c494d74bcb1785436163127e60ae255937bd9b64253927b4125f69adad6425074de662fd2f91a2631543436164d)))
(br 164 (br 147 (k 6 11 0x15541d0b4551d34cc595936d3d1fd45ad8d15c51d546c695d7c25685acc9b2acd34792f475826fc3c476c6a1a5741) (k 7 15 0x12b286ad85199a9ed7d695063a9197b0dc7334ca38995b83cfcb48d391a5e95a7e57d238ea274515f5067e8982da5c7322cdf34e471511341eaa536d22af1541e47332469f868d74cd37eee4fc9fddf6e43889c8d2f2b343ab855952ae99a8f2d689a16a1a8ca1aa2c1a3943435312cd4f0f)) (br 52 (br 160 (k 5 10 0x36c4fea25b9a75b2a2a3ab77b15b9fa5e83dac57e1e9ca4f4325eadc8cb899f0b) (br 190 (k 4 8 0x1094ea1a6eac491304d1) (k 6 15 0x27268a63710e21f5556f445b766268aa29e974b4ab26e90d1f4c1376729e9d48d10d636e2d5086d666248d559c8db62e13ad0cd4f75a4f4ea6a91ba1171346126095b4be634d))) (br 38 (k 7 15 0x4f499aad8321f6348d132829b9592fe462fd7556583b1a277b21e25917558d34dd079198b41e6643e276b10d5753d94aeeb5a2e97a8e6aa9aa0d6c87a72848fe93a6651b6ca8a4e16759654551f4cd9c9474f6130b) (br 24 (k 7 15 0x13336660a678b60d2344c48d625197e66975566c64e53f89dec698f6488aa6690e61836154cd1589643d3344d376b17e4ba1e598a0cfd172d8df0d87b15896505375b24e51a8689a66db252276e25070a4a6ba4a61b0b) (k 6 14 0x515092448d355592834d11742d43a0ad2b0ab22c4dd5567284b356d30a9fcf4ac9aaa0a9b0d21a245bb31))))))))))
(br 160 (k 5 13 0x48c589565c88751d1e25c6721d4660c3d070ab2eccf22cdbb1aa695a165363a83c9cbaa5f3f) (br 135 (k 6 10 0x27ca6ae468aacbe8ba438b13a89b34c9d2a6be1d57d474cd558914c69a8f0754b94d3390ea319a3a91ac1) (k 7 14 0x11d305713450724f0b10b9393f50f1a3f946ab889cfd71a89312b73f53d438a883cc4dd334c48ff1d4f57d9c92750d0b53c98aaf13a2d7c8690dac9aa344c1469272ed39be915304d14c69b5510d4550bb88558ce6796f3f4e63a34515a6da430edfa2aa2515a64554dab87f34d579c96b2beb5e254d5c5579f915998a6ab298cce0f23))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, true), (130, false), (136, false), (127, false), (133, false), (109, false), (106, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, true), (147, false), (98, false), (105, false), (133, false), (154, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 148 = 1 := hmem (148, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 155 = 0 := hmem (155, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, true), (144, false), (146, true), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
