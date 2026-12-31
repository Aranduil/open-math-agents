import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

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
    ClosedState 115 238 (0x4000a0040000000000000000000000000000, 0x400001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x12000a0040000000000000000000000000000, 0x440001ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x202004000a000000000000000000000000, 0x9ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 96
(br 152
(br 143
(k 7 12 0x6dd5d875ec64b32a49725bb1c6a95741d92bb057d5db626c8d2dd8e5dcb45e864c145b91a549d4bd8aa9ab4d2cb8b0660cbf52ebe5469a44cc38bce46a8752c4589fcb763882b24d15d95731d376dccd29)
(br 148
(k 6 10 0x50ca5cdcdf2ca53d37a69895ed51979bf0f286a68c736cbb37d61578d736d43216e6134356147d171b0a9add5eccc536ca2dd87286c735e922a5432dd7b1b)
(br 138
(br 84 (k 6 9 0x504a10955db2482942d1374234a13a895374c62857a8bb5c4d8ea4488952cbd83b6c648fa689b6bf) (br 91 (k 6 11 0x1ae6e9e449a5a578d550956484bf148dd34ce42c4bf8da1e9bd2434666ad8d13f9052b8c22acd645d052ad2653ae44a9bac9) (br 77 (k 6 14 0xa12ec930d5428ee499425785b5f292c48a1af85b711a26e942ab037ef739664c99ba66c49592e6da4b4af2859954e86a8c14d29723899290a6f1725a82942ac9ba2eca737592bd) (br 70 (k 4 8 0x63afcbb30cc91124ab5c64a84a7ac2dd) (br 63 (br 168 (k 4 6 0x14744ca4b32c7a430f19317) (k 6 15 0x63d37324df415172ac50992374c90e8aa38d7c64a5bc110fa4a5bb32b2ba8b1374c7afe945794296e5c526878922e5594221493286bf7b1426495682905326bf6d)) (k 6 12 0x14752d4f43d1720a6e9925e95e2f5b66f8b9214bd294ab0ab3257ea11426117a509ac6b9a26e9566d9be9319250a9cc743))))))
(br 93 (k 7 13 0xa4b24b9344df2a689a566fcb54b20e8baa6afa9e6fa97390d53257a634892c551abae60a72ad6edf3565b330d12e4c9c691258852592619ae68c854b29248eae51ce6a36f2ae83a9e95a2e968a716137ebebdcdc5bab25897ad73466765165545735094e5f9121724ad3c892fdae112d7618a11a4bbd24af688c92fdab5b151ab946a48b2b24a535d42594df1265197a50dcca9d5e6613638952d537e5b47) (br 88 (br 163 (k 5 10 0x55cbd12655a2e3a90aa4ce54b1524d933a8a872d1b65f98f0f) (br 173 (k 4 4 0x1670f292acc846b97b33) (br 178 (k 5 9 0x1915259d5b445e72aca9264a54dd43435cb72fd1ee194b33) (k 7 15 0x2ac8babe7f242a5a1e9321e63a9c3a75f414ab50d51ab9052ad5e9697b3324263a1e2f52d0db389bb69564c94e6679712a6ea1a2f5595a4c999e3490a968798e35cc799e0c45d495a559969955d61e90882957572bd2d2f6676f)))) (k 7 13 0x18e5fb0f0f1b635dbe2948f5388537ca72b85b956df1529cb6c63a9c9a37ca71be579b663934d62ccaf2dcd71be63a9cc2564a94e4b91925ca72a7a885b8cea3b7cdb0df54b5c5fa9cea37d9761cb71bed70a99694257a9cfe37c5eb5c2adbe5998e6ba9d1333))))))
(br 104
(br 143
(k 6 12 0x48d132cd051274ccaf4991262afc94a728aa4e4bcfed8b1a99939525295b85fd0551415aabb12751682506a2948c1d5d1352d4512a3ca26c79ca5ec3)
(br 80 (k 6 14 0x9b31ca52668aa0aab2bc6b92654adcb30892a62a234b762afc152751e5265791e3fa0a468d24d8acacaa48d2579d490b141d4514c8923c8fe954f88d22e171a454a722d26e8b9bd56bb) (br 87 (k 6 11 0xc742cc51334fa4c859269918ea52cc498fe24cb58598ab71054493749ca4adca98a84a8fb41144ab2cc8f85b0c14930cb695a08a24a60abb0c55596abf) (br 59 (k 6 11 0x4e5891ba3fd25815cd65224c515649d214e62a9306badcb3294ab2fd261575926489456e7332266e9be234c51274994515243413769329) (br 171 (k 6 12 0x42ca08a26ec54d5294506a2c6aca20e8b8ff394845250758683278a92fa392316b2750e162fcdf0ed8f2cd5399851692b72a58a93) (br 178 (k 6 13 0x62a34dd2dca504d9524badcb32d5be455335f8970f282a7d762246ea92df2fd562acb52fd4a42c97aed8693) (br 192 (k 3 4 0x51d0b45539) (br 164 (k 7 14 0x4a5511d48931462afc90a8a3faec8aa72c68c54a5514564242cda37cdd48a8a93216448ea6297e5d8dd6348d9bf211b5454988c2832951d26449215d93943e165062a6e8c449a46899665f98e455295b9aa6194a3f0a2a4d232ec27cab34b151a1a49cd1d15314f26352143e826e9343153e469326a94a25e83aec7f22cdf46d265b) (k 6 12 0x8da9ab92a499a36a6a8ab6e2499a8b7111399d84a8d652f2a22dcd799a168ac842ef5b6969ab3a26a187d121adb144d44d43b0943ce927869bb29)))))))))
(br 148
(br 134
(k 7 15 0x28ebaccd0f4bd4349c5d55b2a3619994b4cd4f97a6e24cbf2c2c71b663ccca3a1d94a1a6e95a83814e41fcb142db65b943639765f9615445855b99d0eca286895849b4acbf2ef564ad372caa6aa22fe7343ce8a6ac3435454143d2bc0943b9abc489733f94d639614bd4d8794d18b2f4de4349)
(br 110
(br 164
(k 7 14 0x43d270575054649c9758972c313e4d8ee95a9cab1434ad86af2c251ad697a36b314658b3e97927b3adc4da561466d94c6d21ea7dc6c259e9a52e36c721e8da8ad7143ac943b3a8a16249d0d63a5a5edf)
(br 176 (k 7 13 0x11b52cc743d330c2b5e668db1e4e5be4ad47c0a4c2a6969caa297951a7a4e1865b9ae6fd2d4d53e6e0b64f0b63514f2dce497adc29a4c27a725ba16872d28697a6ea38a19525bcb569a5aa231e2a3425be14a7dc52b998c74cd8b93af43b89e4f966b3a2eb8899d0c7f5444bc9c428faa96d96e639374bd1549d336fa56af) (br 212 (br 194 (k 5 15 0x1b74d46d2f4e437e8a97a669ba5aa7afa47d5b53ecab8ab29ca24a2a728fa5a4112657a5ab9) (k 3 4 0x1372574d46c4da9f39)) (br 218 (k 5 11 0x26caf4ac5652f5457ab99455453930d2f37d5e96a251f23653e7271) (br 56 (k 4 7 0x4e51b2bcb32dc5c65ab2a565eb5ca7a56df) (br 92 (k 5 11 0x137044cb70b4356d4f11396dcc44936930dfa1a6eadae6af4ad1f) (br 224 (k 6 15 0x56c18e6f986af186932be82af44e70b2da192d35cc39b8af27cc331c5eb5eb64be3e89044a2a85962bd24c6f98eaf4b6864b4772f4af9ba6c5996e56daf7331f2b) (k 6 14 0x15168499dc4a7ce51b2cea7a56df159c99a52a5160aa6d62ece879454e6e21f5395f57156743850a2d0cc542ee2a8f64143b8a4f8547e72ada9e60539b4a8a6169a535695174237ea3cd))))))))
(br 176 (br 98 (k 6 11 0x147ada86b2b02930f2be95d6c683490ab36d7216eb9a1893aa285a86752a6922acb32dcd72ee6f2d17e5b8a958abc5f9b71f) (k 7 13 0x1b66b8743a8ba3694a074a521493283495970ab925a3c9922d4a51865aa4d730db492151f5c8d435c3a54455324791a88547d72410bd64a5a4688514396acaa4a94b706d1d65aa0a0adb0a59695ea4b7d724d06a36cd75c86d96eb9172c33249a7117a3c91a6b9be6d9856858d57592264b72bc85952db10adf35d727d)) (br 92 (k 6 12 0x24c1069ea1a6e4d9132d2bcd0a42b884c94a9b2a34f18a55986892fe5a2b2b8aa290cb47a4b4a250efa2574337e8349) (br 98 (k 7 12 0x6ddcd815952d47c53ca7ea65a8f90447d1a2c55d255371f65ab491f4c92d4dd566da246863627cb736e9a97a8631cb30ea9f264ab2c468636a59a190a2a79d294d514a7aa39d564589523ad742eec6aee14c2dc65a43caf2ed275152b3431b37d43be843e971b5346fc868349) (k 7 13 0x2368fb0d4312196992a190f6a52d22f02b8e1435e5a26d923c8d4428ee0db4d5c44297e5789e5bd0d8e6d9431dc936ba54214bd64a5a62c5346849224c7162290f4511e48d3252a4d0bf2f4c336cc9268bd3246a47cdb236d74a9c45b9926b83248d4496ec735e3636cd7978a735dbe7d))))))
(br 144
(br 134 (k 6 11 0x25ea0a6e524b1b2b14a0a4ea2a935115b5b4b1abaea224bb324a7a694d1635732565b094d2c557a0a73330b2d854d99a8a55e82a4949686730b) (br 98 (k 7 15 0x24aecc74ca8496a2457aca96942b9099538e25c8b95a527516b65952d9bd845c85b98ea14cf042e542a2912b2a5a6e4992e599b0ed444972968cadcd4555d2db0ea49ba5aa28b956cacad337b0e74449615c89bda5994ce442d4a15596e588b72c47d235a93cb32c492d25e9bd5caba5b89665321029f15e5996eab265736d16e2fd56588df4cabe4b52f4ded606c4f26e9f136b75da2749) (br 164 (k 7 14 0x12735cb704d959619c8afa9a559333918eb59bea6cac5ecb5121724dc6844b1cdb3ac2c91a569384d5b46f9f4715d95f4a97249c5bcbd4f512a6918b757e6e5864e2d7856254da0c5485aca676a28a9391ae991d52a254e2b1) (k 7 13 0x1765cd942dd72751762c8bb5cd4457942a8a9c4c9929c92b4cd414e5730b040a0b3348d72938a13266ea0c543aaca5392d63565686162e5418ae14324d75d94e44d5b85a2a2152d5ca246f98663a54b1))))
(br 156
(br 134 (k 6 10 0x2ae5da9250d44a710764d4da89512bd49da8b8a9a55d24afd08af58c2c44aa2ab98556d4958d1c5c4add46ae20ac2b7a6eab75758b4333) (br 110 (k 7 13 0x4b49b1dd0715e96a924b549a3951b2ab6b11864b5bea595e2bcab2ccb716ea5936c335eae126c32dcab284af2ccdb518b72266d9fc6b11aa8abe8929d8f150b6aa293b6cb735cc754eae23dc3b2cccc2a8a55d4b31e9e49d128395245db71f) (br 176 (k 7 15 0x55ac57130a23f3a991123aa2a1d515193510e4551a86a96e52b1cc93345c6168fb6c22592bb2684ca2447db65d9d45299266a0b6519b15c28acd9515546daa10db334c9509c44cb42b885fb243c97e5bb54d7509f485a8e8fa664cd1f26cb742f4242d474cd1f4490b2ed3347eca20a816855917daba5a8fd046f99a998a89696ab6a65a1206a2b9) (br 164 (br 88 (k 5 9 0x15d18e5997e1a9d426afa1aaac991524493264a543a91271) (k 7 15 0x2ec75dad1da128eb8d9441c839fca324e89a6d4b5dd44546be254b93aa9a4c86ad7d4d2a29944c7c6d883aed6322d1b36cdf1123a85a5cd5cb62ff3e44cdb67cfe534ab1d4a12e47d2545c8fa50a654611216a347f2dd8f152469ba9e5d9071323ae146397661932afa6d4fa58be8eb8553e265c475535b70b)) (k 5 8 0x23f5117e32255cb5572670b1505ddc60ec293765)))))
(br 90 (k 0 0 0x0) (br 160 (br 134 (k 4 8 0x4dc50d4d2bee6184b1546af3343d49) (br 110 (k 7 11 0x5a4c925a57aae8fae44158e6da8471236b5b0247d1e31ea42bd724c8a7ae55996b0264a3f91127b98a1c2d33969154cca92648fab993612c6b4aaec6ade4b55f686968d8caae32d4dd2326ec0e362a8fab749) (br 176 (k 7 12 0x23e2e576859d4332b95a4ea710b93a9f5c9266abb1e8fa5a284753ee341f57b53c9f5cc541d616ada3e4de2b492c42eb22564a92e4ada675a525373191f49d37cb9495bd4756d1fb58a34cc9f2921cadd76c5) (k 7 14 0x2bc6268695a9f2d47c9195b5b75212a66a64792a54229e5c6db2d214a1156af55d1f5c8a9534792e4e223e991e453e5a8fae722c51b52e49526f478a85b2a55f51d8a455710f2b5b7ea3b147158862aad4dd09234dd2bc68a6c54b1314bb4aede50d275353748c37cdb96a6e93c1d4f4ae165ed4b49e3e2fd4f41eb749)))) (k 5 10 0x15b47c5457685a3f2752cb143c4be8e58c6c6f94337471254a193a9e8f8b3254dd2866f15))))))))
(br 104
(br 143
(br 106
(br 99 (k 6 13 0x2c62164dacf0651509a9a464158749098acd5348d335898682a965fd6c4d9324f93a2dd4a5897e50a5498a6b13) (br 97 (k 4 9 0x1514d5270ac5b58c7352c4b91e4f898a556ebb) (br 91 (k 3 6 0x212a49925a952bb) (br 89 (k 4 8 0x15723d2f439274d52e1b9492e60ebb) (k 6 15 0x21d6221c995496a4e87111c839fd2622a36a1d3114d6b48d360ff155dd3148cde0ec2763c4f2632b45d1e22e93a6d7e1fc9b4d53349c83a4d3e4d5274baec7b)))))
(br 131
(k 7 14 0x49cc913e31a46b189cc8d92bb0c95dabc162a293ebba489a5cafeb30afadeb1c8d76b727295a4698aa6c1966c706697eb724c990bf52c7bab98e5aac4c99c8a4d2d574e553a09514e65e2c4bf4be6a4e662d3)
(br 91
(br 151 (k 5 9 0x9ca12bb28aa9b4d6f0c3e0d2cbd95e4e54554da6a595484a0aa6cccaba66a5a6373) (br 156 (br 133 (k 3 5 0x4ca94872cd23) (k 7 15 0x12ec7095910bde9da661ac60ead31d8d367cc32cd9a3c90e58c155a7339eace7f0c3b79528b97e48cc31d83d896d348cc32aac459d3d919a648cbea6a6227b234c4c34ccda34d234baecaba962cef691a6693)) (br 176 (k 4 6 0x4dd0934ea7d2531129ad9729ba934d) (br 181 (k 4 6 0x9ba6284d5d4b15761936b996727) (br 186 (k 5 9 0x27a95c24bcb323ca7a267796269a5cd053121329) (k 7 15 0x21298e7499abe93ae6648bcd05724f5452e537848bf4f652989274269285d344154ba0a7a9a94b49d334569a536e255e9294a64c8ab66e97294a1298a924cd354f4a5a0a9ed24a2c2531abe24a0a621a6b3a4d0b3169b7f))))))
(br 76 (br 156 (k 6 15 0x1234cc63438de508febb12e919a6b12941a65b1fd335d9625ca7c9192e499a6af176b31764b93e5791525d2358b1c25c2cabeae4f95b534dd48cb3a289b27c772aeaf1ed8ec3) (k 3 5 0xbb4cd4b30d29)) (k 3 4 0xbb1264fb4cc3)))))
(br 87
(br 131
(br 133 (k 5 8 0x1439cac4cd0c79ca6aa1a6f4b24e9bc54a9a469aa5721) (br 98 (k 4 6 0x504a096f5b16e7125537) (br 138 (k 5 6 0x4c49ca62a6d0c638c7a094b9ac9c3faae6f92337) (br 72 (k 0 0 0x0) (br 78 (k 3 3 0x2644f956bb) (k 6 15 0x7149ca921293b4cb7132c716adf13e4847f51557a88ab325124847f55d62485575174255f2e5053545d314ad37c68b1264932ac9fc18adad72758d5745d2b4def22c4932ac91adede326cabb))))))
(br 111 (k 7 14 0x484d62ac9bc1939486deb112758a4c36a62bb14aa68936ea63290bb24e464bb1491855d5c24eaf13a186d245219382b97757484919bc54a192791943bb9394269a50d278ac2c12d833366e43a5e4ae4e2629aa7d7bbb89ea572769c9ea6377c792765d77ce9274bd77b995309c3b1dcababccc4e98a5d9324992eb3) (br 91 (k 7 15 0x9ca1edd29531133231a75b2869c93922f434ad2749ca43da624994b332ae9ca9a54cfe4993321e99d0c54e673969c54c793e418ca6492726f4d14b5769c2cc526c264422671a2a81ae869390c35b4cc348e1642cfe254505054a96aa5284995898ac712f3686d9c991414c90d2a13169a2726d2a5299885453264953572169ba6694b23398a8694150907a82a64c52852ebb) (k 7 13 0x156b12749310e49992bb2cc9ea525db0c5994a49b4c9e8a8b0d1394a662ae9bc8d4d2671525ca8a2a27e1694b0e722ed6665c8f5fd371374be42248fe2eeaea2a6739698a5c2c7f4cd29274b163842eae69af6a2a67390958599a3fa669493a58b1e8699))))
(br 80
(br 106 (k 5 8 0xb52a4b71665893a167392561621641ac4b751692c71264da665889b4cc571ac752a96ebf) (br 76 (br 99 (k 7 14 0x16246ce5431bb0746c58a8e3f9122ccb78590746cb75d98b491174ceae4ae0ea19158d8b19cf1cab82ceaf47624979ca861628ad26364550b3160fb9123ab94948636a18d32ce0fab058d5e72a1951224b1454c583e748398a2ec9b5b96652e3c5453d45576254cd23562484a5334874498b81) (k 6 15 0x26c41c893f8de4b92f247074cd3ebb334c50de1fc9b47b2483a663f91eab176b32945994a3692e0f2328f42d1b48a9f44b8da919a49b5dadc25d0748d62559071fd0f5b94ad7)) (br 91 (k 7 14 0x2b2c4c854154482d24211768ac24c9176a931264852e269242cdd45552490648d5625da2a2c4bb24dd41e6b22ed158482d1a509a48bb2446b3159222a5dc24c914b4924d3418e7550481324938a869a66939fc9714ac7588d335e16121114b1324be4d8fd912357739) (k 6 13 0x418bb91aac9317663a7ca518a4f992272b1294c98d96655887ac4b5294ab6b9ec12f3fa164dac48d24c9f5d88da0ebb559072d4a5335a65249541d7e8f))))
(br 73
(br 178
(br 111 (k 6 11 0x20e4bad444936bb2cc4a8fa4092e6293148c973756a46adc35c510b6be13a795f4b53750e49e52455075857582ac45889eb391659aac3748d589562c56aa5) (k 7 14 0x2ec7f14ad312a62917174c55883ea5d232cd1a314a92e74a25d152cf2245efa1af154bd2325cb31734d8289ccc45dc8c975a82a49f999628aa2e85b4dbab70d3105698ff335b9ec27d7613942e42c6a8a9f2969624ebb5b9576b838ac50b295a707))
(br 185
(br 111 (k 6 12 0x131152849336d2868a94a838a998a5454b52b09122a39168d61bc89922642296127124ea890946d4b9aa8698a5ea3a8b4915955c6751e668da128ab744f97713) (br 141 (k 5 8 0x973544ba0ebb2acb306d2d652999234c49741d76b71324a55b2ecbdccd6e2c54a1ec4badd3ed3) (br 106 (k 5 8 0x4bd135dd154b1574bd7625ebb5996e25ebb5fc9c64d574bcb75d9af33) (k 7 15 0x54aec7f34c37427ca999a5f3169a4659a4e4a4b14b83698a46d353125d76b7027e66a9a168bb4caba5d6e7b1235d92e4cd1725da693ac224e69a672197a869928aab8b7a5827ea262b06bcade8aab6bb938b1216a2adda707))))
(br 192
(br 171 (br 133 (k 4 9 0xa5b4cb330d5351d2344d43) (k 6 15 0x2268d86eb27391fd0722cd349ea2adac42b73949d1b224b558d1c98889ad90744d7749ea244d1b9eaec6fa0ec52922c9214ca4644a122ee7315)) (k 6 12 0x1232249cabaa58d38aa4e8ddec42cd39caba8aa369395d54527c69fc49cbf8aa448598a9ea2b21176629bb45))
(br 199
(k 7 14 0x1ab4b5448aa728da4f7b127c6a166b9fc2ecb76f91583a3721129c691285a44cc8a59c8d258551549335c8dd848b6cd53d585314cd514271a132bb30d122133d3142fe624f513a69bb33ac8a5a5c6334c7f2ed6754c8b6b8d32ccc32b659ade1757)
(br 206
(br 171 (br 70 (k 4 7 0x10599a16b714adf46d07) (br 187 (k 4 6 0x4c484a2f7d212b52629ea6aace94dd) (br 161 (k 4 8 0x1bf1549d474f4c534645ccd0b) (br 31 (br 110 (k 2 2 0x2ccc3) (k 6 15 0x52c4b99a3f952b10b964d668a89b91ab683a2f7d0ea388da2e491328a4549564cd3158ee48da0e5116722ccd589aa559595ba46791311ec9741c9b5894ab526705)) (k 5 8 0x21691add2f13342d6e52b7c99a16d541cc9ace354b75a8a9cce0a2acb330dba25))))) (k 6 12 0x3742dd4742cd39ca4e8ddec42cd39c9395ee362ccb737e4e7f2366448d93a4423e5e839be8dc849498b45))
(br 213
(br 171 (k 7 15 0x27a6998a2a4691e57699a9242549c6ab2859aeb72364bd2e3f891adc7f5d8dd1eca5698792dd056ba6422d7b59d765996e619336bb54558ee599ae2c5a7071762c43fadca53b92f49d4742c77bd8ab35c3e912bb45913b393348d0744d66df) (k 6 12 0x7f236b78fe85adc6a96e9712ebf16f4b236839235baecbdb5c5ee3683b4c3748aa528596ef64e5273f8c5489275bd4b4be42df))
(br 220
(br 171 (k 7 14 0xbb2acb3166729950c5da7a62a2a9990952531c6ab22a6b3c8dae2ee16b707f2fc8f619664f5335b9565d9a71b1666b8bf5594b071050fe1b9724d8fc85d75775d93325dae2ed0b61b5425d6e5ed0d699364e9075494a2c5335593141d675d89eacf3949d215a93349d0748d135984badd8adf) (k 6 14 0x14d176459be4be4e69a362ecd33682ccb6df46c85b544a29a9cadcd51b8c32dc5b9b4937b0d39ca2a8d8df93893a134dc69fc3992ea59be41cd55454b5f9a69120ea9a4689a5697a3721))
(br 227
(br 164 (k 7 11 0x4159146c52a0a4686b8923649c6ea6b1bc497444eaea1a0e52d27978c8e3483d64898da64aeaae426f663509376374d23646ef65f492374da5753d2357d376ae6448d90a8b392165f50509541abb1a25d1b49cfe504da37d0b48a8ad5) (k 7 15 0x1395650d44d6750ca8ab36d2a28acc53d1454f6f2ac93352d355153d9097d27a511e48d376722735b50d674f6825654d35539988c41255f0bb55abe5d1c4849734d45d6e528b71c45d58869d0482d45324c5096a9a456521424ba338b7248f62dce2a686e91ab729672978b78d8ab83941415aa4d))
(br 164 (k 7 15 0x14b49cd527c8f1aa3565e4f89f8d92b27d1e83aec152a293ad52649f5daccab1158da4ea58762b6cdc8d2b247a36cd535d8bb85adc13757245456a9073d8bb478c6a2ccd25d6ebf08f2dd075d8bb25e96d714755e3661d574bd6e93a16216b724227ac47783b4c262bb25c38b4d624893e34c9f514915494a2c5566691b51c8dc9d075993d4a4d756493a970b5b846adca92c58adf) (br 38 (br 106 (k 4 8 0x792e2ada9a5ca72acd0505) (br 131 (k 3 4 0x1766fac4ab) (br 141 (k 1 1 0xb7) (br 151 (k 1 1 0xb7) (k 5 15 0x2c4bb314c4b32a6ac298ab2256724f531e687a1534135d39564f246a126ea0ab7))))) (k 7 15 0x20e425be8dac4375be8d97eab30c5aa0ad52166badc626a2546f2625a9146621ab5b132956a4dd346626b66eb52a9a08a9ccd0bac891a0ea1aba14df48aa7a512b2792344aab74137672414b537612311be1242ed56af9747117284d35175b94a37cb71c45d588a1972cca7a86b53415c55920b514c8b541531425aa69)))))))))))
(br 178
(k 6 13 0x43c7b23e86416d65d0b1314bb2f0b12ec1c5291a64a865ba0e712128a98b4d18608d23ca526eaeb14a4abc2cc55b84d91e4b98e59ac4a532431d62599155296e85d25be2c4892755b42d473160e77)
(br 59
(br 185
(k 6 12 0x21662ab63fadc972acb316e35956bf1628596ed330c2c5a634c9b5b84dac4cd294b76b9562dd7e354b734d8749)
(br 192 (k 7 12 0x55c1fea2c189ee5c988dd44ea383ab82aeaf3d48edeb108790734eaf5158d6c4ca5e6aa0f471a6355864f8d5598d741d565f8b1264a52456f151072dd8e2dd8610eb7698b72d5bf0b0a4a42998d9be30cb35ba0ec5) (br 199 (k 7 14 0x4c4dd5dc4c6da6ed4443ea35b186599525f87f1ad6f150d311ebf58913331a66b97e9d236649be5ba0ec51861669ba65715bc2c2a3832627f27b6f21e91a5e43ea35b588993249f294a9132479aac32fc1a71b43eb62b8d634cfe6bade2a2ccc72fc3f962b79484cc6cdf2dd8a2dcb330e1749) (br 206 (br 164 (k 6 13 0x48e0a28b226e8a93f8bf2b8c92fcd637d13151be6a9294f63637d4387a0e30e5e91ac42dd239cad6a6a86839aa2c5bf0b1be2cc7b48d6ec5) (k 6 15 0x4e497a6aa1a12878a548cdd9990f4ceb64cd35a3863ce4c94262a56e7ab115fa88b39e8df0950f8aa667f11551d3dada666ea249aae2b0ab28486b30e430b2f2a8ab241e12c5)) (br 213 (k 7 14 0xab1ba898b34c67a41d1badac483d1c57d05265235bccc4ca0e6f8a92c4915bc54839bf0b06743c7f5ba6e325be83b14354899a6619ac7f27b6f1aa356a35b588d541e8e13238c6c6bb5507166df123634552c6b66b8ae48cd6b78a84cc6c58966df2de5214361abac4add073545bb7e16132b0a9a2e8ce38c6cdf0ce3fadd8b49) (br 220 (k 7 14 0x50ede87aee0bc9d60c57af9273fa6f1522a97a0f472868dac29c9234e531a892f9e8c7a3ac48d9be5bca422a998d9be48d6ec5272839aaa19436fa1f0b0375319ee0c9ee5c9199b30cab9edbca09314e54145ea35b5892f41e8e0c73d8c719b0691956b1226662c4d513955966992726e9623fadd07166df8a8b334c99a6eb723d4321ed541c50d6e69b7e16132588e31b2465aadcdf41d8b57) (br 164 (k 7 15 0x3241ba93a9684a4351c18bbcf6de4bcd520e6ad46b6b10d541d634708b2de7b1c469a6636122bf6aa0e2c49f294c96f8488bc374ea268c24315c6b1a67f5bc542fcc78d838ac5be2c56f290c79ca9aa1a0e6a8b731dbf0b0639669919c718d8b33254d6f87b48d6ec5) (k 7 15 0x109a3ac4b6d445892244cf46f9128dccc5494b151929d314848ab2ccfe2b8c2359134f55b454839ab475886aac51224655ac4899984c90ea6956b741cd51a6df858b12d4c92fcab4e8c4a9b41585514258a3104a936b13156e2de362ae0e505056a934358491c45d2a2993556244884b1cd78a9594258a69))))))))
(br 106 (k 5 10 0x54493d1ca2cf4910c920a9911ea95d96e6b98e48c542dcb331cf2c8afa649230b) (br 166 (k 5 9 0x9ea5290a12bb0ab33adea196f151725296ea1a0e90a130b22ac5) (k 7 15 0x42c5496ebb3142acb32fd43478b92eca92ccc52348a98ac9294b16f862aac2d4a45d98a598fe875b85b92a549771551d0b2c60e5d12f5ba861ecb748e3612158c54a52cc85c8dbe2c60e712dea3891ac49b95991adca5ab89ba52a8a96a2a1e95b7ed616262b7cd335e861135b294dd27a62c8c9e9799aadb158d85b9aeb12ee91ab64aa96bb3165e20b5142d471ba90a0aa0c560e99)))))))))
(br 132
(br 110
(br 80 (k 6 12 0x20e5194ebd2945eaacaf0a362a2a8591f27b1542da6b7324b30c583a36859452ad393254614635c550b2ce51b156ec726697a7210aa724c1251f5190a38b160edb) (br 72 (k 5 15 0x324c336c28ea326c51acd7a648df28d5e46d86639b6c54cca496a63a9c2e2bd24dbf0b20f1f) (br 64 (br 143 (k 4 6 0x31d7f5ad2b2e3071a72f) (br 171 (k 4 6 0xdb19254973152944f56e6fab70b) (k 6 15 0x42ca70d734d524a986187295448dd05725aa4c18e5a9276194a7a99a2a37e16584ea2651246c8941f421465aa9d151329322702112990d589536e2bd))) (br 160 (k 6 9 0xc7292cd23ec52923155e4ae3eb90855c904690af47d727119a8f95e599b62dcb92cda662aa48f882c9) (br 56 (k 6 13 0x892ca6694a5b966265869322a498d3570df30d8a8aabc69c7c5c932648a894ab9326ca8fe445790a15e99a891f4550b649138114a334b9314b330d262cccd294b5314893491557883b4c8930e3f71) (k 7 14 0x30cb3132b5146bd17aa923e5eae4c8852216c25cb244c8825ca1abca92448c926431192850c7c7af442b126495244d944c9935708f4c8f252d26c214a648c93cd8442cc54a6c29ca242f6c2a9d0939324892e65e889b29a1a4d87222f49531431532528f3612c29ca24b0aea9caa7026122a858bd5ce52082a4a64a9266a68519ca26a371))))))
(br 134
(br 171 (k 5 10 0x4bd371ae35d2644ccd470a32dd5f2667a2cd2399a8eaeac449d3783a5e4c9be25d6ec5) (br 164 (k 5 9 0x4bd272c2a0d1cb728687a46b4a8a90d444e54d939a643ea33d16e49d41b0a86c5) (br 87 (k 7 14 0x36a9bcf4c512e59ca497ccc4ca0f5b27a5b93251a0e6fdcc9e98a2ce5250e66ad8df41ee7c70b72665e9c8c5839be50d0737ee7b915f5349a37e52528df5deacafa9a37e524c94341cdfb9e7434cb797a86518c531e0e4f5bf6527a2a4b194ab781) (k 6 12 0x544b9204a920eb120ea68cd354b1247225352f41d7229b474ceda41eb6286b92a4b1b28c51aa9cac70293069a3e5e36cd331e0e31d6e4ca7218e69cf4a6956bb31702a1))))
(br 98
(br 131
(br 176 (k 5 10 0x5455951457a972f50ca8aa6aba9f2149d412a62f656b3cf45995e6faae5b95737) (k 7 15 0x3229528650d63b3aa75b15e5ea9c5eaaf3716b2347958972649411c4b589ab11e4b92a50a2d63c89ab12f442b246a2495747cbd4c895d45354873a487136d16d485652cb595759d42a8a1771255d732f5835bd1547cb94ce14a8ae2908ba2c55f5c4c9624e379))
(br 111
(br 145 (k 4 9 0x5b5794ac4ad43506d6268f25dd2537) (br 138 (k 4 5 0x46ca4a87274a42c6925797b37) (br 89 (k 5 8 0x48af52911a54d842f52942ae39d624b8a5271176ab9264aedea3a5299) (br 61 (k 2 2 0x12697) (k 6 15 0x265610bd1a8a244a6e16d3bac4b92dc932bc48962bdb493d12258da77a132bd252932bf5e214216274260d6f42c93c99295970a97)))))
(br 141 (k 7 15 0xab266b656d6d9ea9e348ab49d5cd0b0238b62c4ac365162468b743dd92449ec8532248b1484ba388b92d6b148491d8843956b12473a27aa0d6cb3456c349085265618a8991447b91899448b12dd2ea110a4c8b18aab62c4992dd6635ca4c8491584b91625ca651226646bd) (br 91 (k 5 8 0x5e5494dc59cf4a99375264659cbc918f659a2b6b1668ad841754f8a8af49e4743) (br 151 (k 6 15 0x5845da1eabb42c98a1c2a5c6997e5dacd231765583ba56c327ca329cab4baee3da4643cbb5995764d854cc5da675b1ed236b84fa5c4bacda699) (k 2 3 0x99c5523))))))
(br 92
(br 164 (k 7 13 0xa0aa3152831f2430b169588c29092f17a8fe457d2894747e82216d734cdb50a0a8f142a0ac212658b4cc78f93937cd5858b1285415862a7910797a569c92b4de1626eada72b1a3861cdd398a8c78fdac5c48538a8224d71214754156236d4290a949aa160a2a0b550737cb637f1a334c335ca0b1a42926d537cfe47ca15195142d379098ebb) (br 188 (k 6 11 0x10746d4d2c290d94a8a6a9ca8453e66a3a869bd5c95ab683abca1a9a535be839615a591415aabd14d28e7293a529ba56a39394adaa147bdabaa6ae3394ae0f1f) (br 194 (k 5 8 0x15d505150c99485ec54a12ef1e53521b290b456af61) (br 200 (k 6 13 0xaf214a12f42f76b1f2436510a5097a4e63e456ca7d2529cb32b8a439d162b4a42b0abaa8a2a508db31d9d579612c5395042672b518f86facd5b48d075e935626cb6d) (br 206 (k 6 11 0xa3a4e99d458917da8dc537167a8b82b8ce53526a9bc84a1a729b937b3b5a4e529d19394df1eccae24a53742e4361) (br 212 (k 6 11 0x284bd5045a4792d505189425e9514e6ca7d1425e9398f91fab9945ed232d56549915ab86ddcc9cd95422168adac6faed5e4ad37504aece63e47d7b6d) (br 218 (k 6 15 0x4c97a55d457166589575412e2a0ce441eca42d07456ae545290a4cd294652d47941464a0a4d272a8d963e4e541485423257b61) (k 7 15 0xa9408a2a88c248c7ca10d58faf42e913732bb572729493982d9420a4d5790a5097a41cc74e63e6355dab93954521b29f45790a5097a4bc9928c51a5f378f90b47eae651923ca0a1b74f48cb55952642ca8c56ae0cab9a56d72fcd331cdb508db2fc4cb1c6faed5e14f332430b2bab15e9074bcbf2bcb3a0a97accb70a3635156ab0ca78ca4d8b1505278397ed327299a562a65edb20e95b1e3f6d))))))))
(br 176
(k 7 12 0x24ebd18e5997ea50e290b34be8f28aaa4548a726cbf648bd264b5334a9448bd334c932842b248938cf45a859a942657685af45dad5a634c8929d7e2ccbb17683946bd1765194e6b95e991765f966ab6684cc1d1b14a5aadca3638a715b4de0e52aed0b6485391249c1db6a1)
(br 182
(k 6 13 0x4560aa0ac47911aa0aa4a084ca72b11e48fb24a0aa52a0fac938cf413d59b4d625a95635d761a69928d7a34d7e6482ce7ab719c2f67a33c6ca3639b6a1)
(br 80
(br 188 (k 6 10 0x29d4d167d1b1ea9ce4712728da5441d1bba8e29ce45372365b8c733421e0eada46b19cab25669b49) (br 194 (k 6 15 0x24eaf96f1f13242c5436e730b10aa90d335d3228899c18ea525375ea0a33f07af95221658b4c5196ec70bed736cee5353946c851ec63adc5235c5b946c736d5634d233d) (br 200 (k 6 11 0x2dc8391252d0d2f1598da5ea1cd435e578f133533025ea6e8dc853917e529b6668a197eb136ccd42825d8e6bc1d1b0b12951f69cbd3214691ac4a551483df67349) (br 206 (k 6 10 0x4dcad8bdc0a6ea8d9c9bb638f20e4d637210c4c1d69d1a6f2b17617e5dac4a92f5ae132af97ab12cab4c550b699434e54d639b749) (k 7 11 0x51b1cd336c599b6455ae63a9c7122a605674ad21d1a54538994a8e22a253d9e73b5236246a650551342a8cbd439a91b90d6c55d35485a64e59a6bcdcc0b2a0ead3294db3350a31cb732abd25ebb0955894e85b5c9eb35321659e899184cabd16924a969a6855129a9ae059516557d5183df67349)))))
(br 62 (k 5 9 0x91122308e24094a32642326833d0d74298e9c932245aa89) (br 56 (k 6 13 0xaf2ecc30a9ce9aaa693426505ceed46b986350bf4859a650a8e44796a94a90887e4465415625494da0922950cd6f85496ad337ccd3252b3d2b620a3aac5214498125469549222267b79) (br 74 (br 188 (k 4 7 0x46d3953420ad5588f248a4349) (k 7 15 0xc9594908c2489642cf04aba3e412241a6a1ac5514860a14ac099b3918449265215351a654cd2e2992b6d55368349162a09229086755dbdb1a63a1eb1484912740e8990f6a2d533693910822c8558622ad62669aaa6d0452e824f702b8a652124692448b1274cd0994e562669ab49484892472247d9385)) (br 188 (k 5 7 0x33437d6240ce54d15b47d055888219505106a2d5) (k 7 15 0x82879235694173a31cbb26cbf328b4a0ad52153926ac4235055f4d55886a41184910b12f6a285a9b2105aa648529339537023097356db533a83a7349a88855352241d1b90cf49c84d83a5fac4914873a3349d2f41e45141562d52685e99a8519a638c290a64a48c3399ee4449d2b50d2f3433d588c24092f46e4385))))))))))))
(br 100
(br 164
(br 141
(br 52 (k 5 10 0x938d349eb65baecdd176d0861588a122cb798a4693a83151633d12748d7e5d9a6c5) (br 94 (k 4 8 0x9ea9cbb314b4952a122a4ea4434e7a94c8531) (br 45 (k 5 10 0x9ea2437cb7488c2a0a42c52742cd3194a0a43ac459a7a5b8b16998aa1) (br 38 (k 5 9 0x1431223156290d9c4e9625dadc62c3ccd093b1e2a58a7a698a3d7c5bd3454aad055d98aa1) (br 31 (k 6 11 0x94a8e9ea244c6be5ba4e69aec4a9129eac45f976699bec51629e96e698a3a8aa0a575f2dc63c9cd35d8d33758aa1) (k 7 12 0x1270c2bb27494ac44e89558aaf4712a2457244c54549a73d1272dd8648ebe48d5295b14dd12727293b1e2a2a67a698b7628a0a8e95d7cb71532734cc55da846e8a262895588612c682988c5909152c53d2951318a5398e5baec62afc5db4d42230b931562388c24f642a09ba4a4dd9881fd8f152fc891aab109dc89273991abb3154231))))))
(br 106
(k 7 14 0x15b48d0b4f48943551534a394e8f96ea8cc46396e5f8b1275a6a10d38f899858ab98f51535415d92321d63272624f5516857793d2c489312443ba9cbf448a8aecd328c91214695c8a72e4a90fe938cd49d8eb320ab7146bf50c545393a284b78597745)
(br 111
(br 83 (k 5 11 0x4bd45242256a350d134a9434acfe50d13978dda29dcab0c5908e2a8a62bd) (k 7 15 0x5888b57a24771f50d1519cb1238a9a41c9b246a5a4e90d7c5da3c85a52a1a8f2b4288753485962852d8bb4a50b5789d5eae42c50a2ed0b2c5360e2bb1fd0b2c47e215894e54d268bb2250b2c4b63ba548a95158461506164e56158b74a692950c9ec9d3721e5bd7d798a8612c5ba162b754646c5))
(br 131 (br 147 (k 6 12 0x50d2334c63ac639966282bb42e46a19a62dcbf34c69aec278914e8f951505762ad62552a2a0d745d9a773) (br 138 (k 5 9 0xa6b129895f53672a0c7c54576a08bb5be625f89ca849cd45a7471b669a8343121699b737) (br 165 (k 4 7 0x27b0b0d38faa69ba862ec9957e1739) (br 144 (k 5 15 0x12b2c73d0afac6bb36e569ea730b56d5754d4f34c69cbd37) (k 6 13 0x91b06335675995133567b1aec26f635de1c23f7b56d635ddbcb716259cb323d7757176bf1375d96eaf17b56e3e254a51e56223f7b56d575d8db2c616d311f42c6b41542b096298a9ea9a86c7))))) (br 91 (k 6 14 0x11f04358c4f3b8b68fc9c455474b2170f2bc2e4771f49ca54a14e962c724e62962bf22a59b4c55d6b5353991a6248d592a5395362abb) (k 7 15 0x4c50b4dd2351498c3ca38bd9ba98d7c875363e65696136bb2c75f13ad39ba864f64629c91d7cab85893cf5156c4d326e938c385c849ea9e711baada9f5115b3767aa8d8533391666e927a686a2a48d34d279c8a9234a1a8cba1630f29b39163273892734cdb3d8b11fc9d34c93a9690aed1f242a34291f1235a6a249cc590aec62b4d332f))))))
(br 94
(br 152 (k 5 9 0x8aa84b30a15b91a4d95256ce2a720e6fa2497a0e5b9be448b920451429529d) (k 6 15 0x374628b9374c299d845ca442c230b7cdb6ed442cca79eaa299a528a8df8593a4cd2942c9d3286fa373d4490737c83913616284de0e91b14a1b6885d857321))
(br 143
(br 148 (k 4 8 0x2b6a6a7a6ece5454bd31) (k 7 15 0x55d4b49d455fd6b58499a2aa2b5493a47072a2af98330cd344e2e10bd0a8442d43911f4892c70a132af95fb39078ba86c25e4ae895188c2b6d445facea16848bac45349a4a90765c9b2fedb9122e2891758e7483889b4a5e576b7615c8c76ece4a99b117444e75898394b31cd36a8a5a7b5f2f6a5a1ca5e3d4d1525b9a6a6e14af993544b7b598689c5e722a7572bebdce66731))
(br 87
(br 156 (br 192 (k 6 14 0x15107f42d4e5f93644ca7334a51b5420d383a265196ea1268b32fc53a84cb3d21645e7a711179edb451915839be5bcc417f0728cdf2de7a94a170d14e14edf589b6dd) (br 178 (k 5 6 0x5845cdb499ab66162b310b75090b448e33d0db58942a8a62dd) (br 206 (k 5 12 0x28c9923ca553a273d2a2bb27a98a4315242a8ca50b2a22ee7a4c62a57e1757) (br 213 (k 5 9 0x42cd330cbb37cb7217072fc5096126d075c97e599bb57) (k 7 15 0x2fc85a536117eb0db45f8b75b51326d42284ca389213ecf4a6ab6839670d1be8396e8bcc437d1730d6253b74a0aa2546c2586da5452f56e622c50b8687d284db2ccbf50e7a6ed5c5f95b868a1b686da84a72fe7a37cb7988a76e8a1cf51527aaeaed0babf1c85a66584b14867a4f72214244cf70ab696155d212c61a29d3d56d159886dac5154a5bbb9))))) (k 6 11 0x284b9315613748b8b7948ab2de624cd0c55a8a1ba9ed1515948c5908a798b7cb318a584c599aa22e459b14dd4f65216f2198cbc93886d0453cf52f4de4252d3d26ea5c566307))
(br 80
(br 185
(k 6 14 0x58952a323c9f162bf29cab1628591253acc5894e62a16b720e97aecdb2ce6996e4c9316a8dd5860f510c55ee360a75db165e246838d24daecb35b92f699b721)
(br 178
(br 144 (k 5 11 0x4f42fe9ab090b9cadc125612154d9ea6e26f3d2e67298c1c9998b2f176539629e98b1b) (br 168 (k 3 6 0x16d266c7a2a87cc52b) (k 7 15 0x46d0f2a6bdaeb152626eadab0897aad951629ea63832870514f4dc28dd4f7822753d4550bdb8dd5b5610db5590e82a9b85d19334f50bc78b7a9858cf56d2e561b3ce407dc2aceab9c88391e51ce7062668ace60b59)))
(br 199
(k 7 13 0x14b46c69ac6a5a4e87a822fe433d17b9ca1f512422ee626ec549ea428aaa2c527290c2c9e8d0cf4dd9c93d42cc5b086ece6a21c49b2a47f2dcb325e8da0e5baecdb9893d5450b29a9c9a44ca9a8bd6e8357)
(br 206
(br 152 (k 5 7 0x243512f25dcf428d079cd1c8918e87a428da9ca9aa2226af15) (k 6 15 0x15783a9b3d4ad370d39ec6d2f0a88fcb7235762cc7734c8f36cb785a2a2c458c2d511216155364576448c75396285cf56d27a58a170d22a58b770339))
(br 213 (k 7 14 0x4ad6d48d7b3750d1459e9bb391854ae7a8698b690cfa8b394ae7abc9ba62d64a3a7b6154434e7a4f6da869074bd8a85a2b210bb52e7290a368acc459d7b3774248cc537499c353da085da7ab3af685ce6c25ed17a889cd849ccf44cc342ed6f6d90844cf55b51cc2a428dccd152ee6357) (br 220 (br 144 (k 5 9 0x24f3d3151542c586722b2b12754d3149986a4757) (k 6 15 0x1151595a662e0b421b6b127abbb0824f615b4dda3ac5a1274a28c755d4530945148d34ccf49e9bb1521b0bc0ce4c527a4e50f4ce6227ab6ac33943d4549e2eb3a5751)) (br 227 (k 6 12 0x8690b49cd39ccf49edb4dd3155114b9ea8ea8a1e54d858acc449cd39e98a8aa17210dd4f54336d6223742314dd2670d4f682a8883b153d16e4cc364251ca98ff332251520e97a365baee6357) (br 171 (k 6 13 0x10d5ed2717f2315399a1e5ec898acc448e6297d449b8c55850d4f50b5b95197a37210c68b9324f4bdd1cbdd4489082956b12270a90ccc6396e5fc545d91e5bc2c7e1466a932c72dcd3a18b142db739) (br 144 (k 4 7 0x4c4939a73d5bc83912c54549c96f0b) (br 152 (k 5 7 0xd32ed5b2973d2a30f1539ec6cadaa2c28d32eea715) (k 7 15 0x224b142d45534a6b12918a2d9d4d45d539ccf46eb14147399e98a85c3445d854ae7a8698b6902dcd36457653a1658ce67abc863ce4b76e98b59162309274497659d539e979184b14f617611aa59c63d4d7b3767351)))))))))))
(br 171
(br 52 (k 6 14 0x4347d22458a5451afcdd3142ed0b27a85acd2a3e9122250b2c73a2757e22a588fb3116489c284e8ae35aba588fb31164989c6da26f2113a58cc49096285e75a927298e15415c98a4c5ba85) (br 45 (k 6 14 0x8a88b8fd5d234b75d8b358cc490a6685d844492a59ab73d374c51bab0a7b41162375124e8638598a77) (br 38 (k 6 10 0x4347d2248596295216dd2fcc512f90a7ac2a82224b117341b0933224a896e46aecb1162449515dace622a50b225ba4cc91a9ab0d058a85) (br 31 (k 6 11 0xdd4844a9bab12250b20e41e42c52429eb0aa08b9506c2136598ca5caec6f97699a241c4ab598715c912b1989ba49d2f4dcd49726e8e2b0d058a85) (br 24 (k 5 8 0x10d2e46288dcf5122fe1a2736d5cc8437d8a45dba3750b410952e53a45533448b72357731) (br 17 (k 6 11 0x9d1f489254dd2fc37e42c516644d7e4c4591c6da2c4bfb085f936449764ecc5615c9374bd41629ba85) (k 7 15 0x1665f92a6eac48912a6ec2c254ab2fe622c8fa44a7483886e0682c513990848ae4b32747d1c4288e28916eae91abb1565f917414ab5c912b1988414ab5cac458a250bb089d224bb176b31625dafe7a225ba4dd2f26e99a7a6e8e2b0d058a85)))))))
(br 98 (k 4 5 0x58499a6e37e7b2125351) (br 110 (k 3 4 0x7194a250b) (br 158 (k 4 7 0xe2989625fa24308e27d0fa95) (k 6 15 0x26e9cc845c8b9144815da5216eb9588548a2957356d4e8b92c46a2e5292ec512c4b3269152c894aec5cac4e24a4fa50c38a6d13311721c53144855ae48958a1761))))))))))
(br 144
(br 80
(br 109 (k 5 10 0x34e7a5253d54d4f4ae1628d4d214712e53d2258b070c55191e9c88f49e672f) (br 99 (k 7 12 0x45572acd344b94a59a645292434d2e59d84c0a92294b1236ae4cd175b8cf39115529724156217c97294b34e56e8522a4b9661a646ac4ab9ca8c69ac6518b1316464f55ba59491474b2c353858c3c2d5131656524b9246599a699166698fab793c1c4d4b7316b64d4c52745fac4a79e84c96ebb64ccd4e6671b) (br 105 (k 7 13 0x10b4cc8baec98a2a9ea934d1334554a5885994b3349c5dc5d0b5b91f3902cd633342e72a327a8a98a275153166e26aa098a98c55512d29ccf62e57d5b1675754d4f85c1cb589a23cb7107a8a657607f4ba0e9928d8a163613150d99cbca4a7255d072aebca929ccf5655d8bd2e53a2f49f62a671b) (k 7 15 0x2648983a7c41d1b4bd4a4f8bb1175dc1d1b4bd6213d58aec9f5a9071238da0eb127d8a46c8dc1d7ad709192a24e0e8a97a991e4be2a6b9a464e44f4ae66bb1062ed3999c6ca8a2a99a8d0f6b922b72bc83a36518935b8b72c45eb12790e3790975bd248962afcb310b2352f46d7653853c1ca34bd7a14983a5e8daecbd5284194f0746c8f35d5641d5e598c52f57ecd))))
(br 76
(br 92 (k 7 13 0x26b694e5b9694654146158a52d044e5ae5b9666199a69a4c314c7b4ae68d94d24d1b2168ac1e8231cca4a60b490c727cc35d94e31e662f2a4a2751628df4cd372a2a4cbe52296a4a570785cb4a4ada3e9795b65a2668598d134a4ca82af445cb36993e5a98eaf) (k 6 13 0xceb0a9eb5cc7334639496ba545e8932f54910891966df1492f67a99c6c5ea5a38c1cadcbcf22cd1b4be522f4935fca4c6e26c52744e5ae619666395f0d))
(br 72
(k 6 12 0x4344a88da25299ea1a98a149383cda48d4b4b5628899ea6286d857518e6697e698c5978c542d15838c52fcd3335338d8af5243caf5beb9)
(br 68
(k 7 14 0x4d52f15e6d90a5e95652a72df12d4ae1662c1c62a6b1b1ae31498a7a62d85be4785d98e62b7d952d546235274d4c5979354f6360dba492a98d4527314334bba492a5ca629eb7c5f9ae62c1c9aa7b1b3895142cc549ca8a6a85a4e62c1c4a98ac2a6395131caa8c3f92a9898a93a6b2f13d62a6b1b4289b20e6fc9ca496b0b4d672b1)
(br 92 (br 141 (k 5 10 0x25ea4a6a506b6c520a565355354196aae498cd5eccc968bdab32d52d39b0af234e9329) (br 111 (k 7 15 0xb0a1a7963d3110d4c4f3731b6628f43ee457d0fa655042ecd22ad295892952d24544ab5897658475655712ad4d8590b948b162cb46296e559a66dabc53d2b5e54985a524b562675b51f62a29a9727d8abd) (br 131 (k 6 10 0x4b5971a76b23c6998e529265593ebb2ae5e96b65cbbb295729b2d2d6b1a8b149ca4ea0a922f4851a6db3166f150afa0a925956153d499c834cd7b0a934b96a570b) (br 91 (br 156 (k 3 3 0x15752432936af) (br 151 (k 3 5 0x12929ccd4ccc5) (k 6 15 0x6698a6197e4d9c4a7ae6619365fa1453d5b434656150599a824169296a634d12b639a65fdacab9265e95f7525aa4a624550b316af61))) (k 5 11 0x2bd490388b518d1ed7336a23f8bb69a4e2cd8b2f))))) (k 7 12 0xe2bcce54111b30cdf388bf30d294297d4167349272ba90a4dd3d16f9d21499a2a9e9e4590dbab95e42ce441c59a8d24e3311499c89bd25592a6a7a6f3983a5f0d22a16a8aad3611be56db18da5eb0d24710bdb0de4f22375b1466facd159492912d2d6eec2ad2ada2a83d84b2c5))))))
(br 148
(br 84
(br 111 (k 6 13 0x25ab72c4b50492147114655ac5ba3757298af45ca62bb2cc2c46b42dba5cb4cdb17a2f52e204ceac2b126428caf38902bd6e834ac4992bd66c5) (k 7 14 0xdd4546bccd45266938925853133aea35cdd314ba5253d2932d5153349ce230cf63750b2f0d397899cbca56b9769912f5c966455ae12f5853d1dd268fa2a85b4dbab72620ca4da4c9d2ed7230cab186b31565897abf2ed8a1124b932bd4b5ae34ca72ac0d21857293455a6b72cdbb1b1866d9ae9e81c56e5a9332d562d36ea1b39))
(br 76
(br 88 (k 7 14 0xca8bb0a46e92d335c1bf9d614894ad72c725444cf4a4b0a2372d2f6d250cbdad86fd0cb746e2a8fb141c53734cb34ce5e4bdae286d75b8a4b4cbd17ad78d8b534cb91163696a46af4af6f86965ace926c32ccdf2e4d79c869973398fb750d) (br 143 (k 1 1 0x139) (k 6 15 0x12f46c30ad248830922acd8569b8a825c561a8cb4690615049196a141a65d9be6b98e61b0905a0922a8d2418f61308e20cad20e2dd6952d0fa38e44610e2ced26a248af4af06b98f6129b5196a1b39)))
(br 72
(k 6 10 0x11b28cbd0922cd151256e51ac41ed266185cadca358b4c95a862f42de5a5eae636c7055ae5465ab6c524af1258a98aea2bcc72f572df)
(br 68
(br 88 (br 156 (k 3 4 0x4f495434619bedd) (br 66 (k 3 4 0x9762b7c4f58b1b) (k 6 15 0xc7133a8b2ebda8693cbc2358a5997a5d827a63510c4795a498ad24916acaf5449e1d050d6c24b4badf0bd5a6c235ce31b))) (k 5 9 0x17a28a72df1468d8bd6f9c415e8fd850d9c8c28114351a72524af214db2f5bf5123731))
(br 64 (k 7 15 0x15e8fa5ab712d47d6f61214a317a9690b1b115628bd6eb7d391316ea0a0d33166693a1eb74bd1b4e5264acbf57879575695445a55db096557662a8a14a8a634d147536d2d2aba37465a89c57a2c34f4dd4316ec736cb8b7c0e589b0e14c52e2b3b0a5454145e9e5c5518986fd85719bb765a4e63eb9) (br 60 (k 7 12 0xb737d1f2f436d2d524ba52a3e428a73149d5e9c496a3f4122a46d26a48d35ea3f311be4b4bd47ec2594bd47e6233b31a4a7a2cd6907b8da875b4558a2964b65eb2a86aca939d1bea48c5968a35ed85ba5948fb753d9c8b7524a34e61ab1) (br 56 (k 7 13 0x6e9ae35e86b7286a314998a7a1258a2f5bb1b2c298a929e8af2f5badf06937cdb6e9aeb09768697f3920a294bdb0949b89654b4a3a831b2c2a5a1a98a6ea3cbc2d6c286d36d21469897e95cbd4d17e4c65ea6adc5e95e5757196a924da56dfa88195a66badc5eb7cc233a32b4cc335cdf15e8f9aedd43672b9) (br 88 (k 7 14 0x25ea1a36c50c597a868d99447a36954f5314344b533979694b4858d8c54f5312e5bf9d0496188f5e8b4aa230a14a55c8454620c842851444550a492b6590928d62899cbe1b6106f98497da5515ca1b7525ab295e214a5b085ca3e7516e691b48fa34d76e816ad335d6e47b74854aa7a3761b39) (k 6 10 0x13937c23c6badc5eb7ec20fa52d86e2610d731cdb37cc2b4aa228d048a8bd8785ec6cdf4bcc20c92f51ed237d2fa88a331)))))))))
(br 98
(k 0 0 0x0)
(br 152
(br 84
(br 88
(br 110 (k 4 7 0x8745c21d174156ed336cbd) (br 134 (k 3 5 0xb52ecbf354c3) (br 68 (k 5 11 0x6b92a599bebb2bca705ab5ca76a9bebd36cbf03ba8daec3) (br 50 (k 5 12 0x854e541235052d42cd175d95e5b9b66197a5397e57c7545d2d1be87a5e8da0ed4af5ae71) (br 44 (k 4 7 0x34cccaf2a4a736d25a4d1aa95) (br 38 (k 4 5 0x187691b661cb54116e6191a95) (br 74 (k 4 7 0x4b4b510ad330cdf36c5ba0ad5) (k 6 15 0x1869b20c26cdf5d96e579b68f2ccbf147cc97f55ca350cb72fe668d9692762a4cd1bbca921e4514b41ead6736d20a16b2d46d15b6ed461966ad91e5397f3d))))))))
(k 7 15 0x959368d92b26d4e3f8df2bd125fccc9d04f995076b9560cad741d6e5997e41db6579ba41c9d69c540c238a4ca8cb5496a97e46d8630da66f95e50aec22ea8aec41576b325daa5e95e5f96e2dd8615e6526c97a74bb699bb1f))
(br 80
(br 92 (br 93 (k 4 8 0x20ed324c8f28cc72ac9f) (k 7 15 0x13634cbf31c9b23c4db54b756e72b1051ce5612148f1a64db54b758cb51b0b734c9b588c73f8c72f4db4e93953ccc6a8db354bf18ecb97e3b1be724e6671f122518714d45393e7f2ddae579660a28bac4a51133fa2e44ca558b54bd699ba1064dadc58a8d8f15)) (br 156 (k 7 12 0x2dcab2bcb32fc545aa83889a8d1a28d6ec71568b98e5faec54d49af8498f287ca85650ed546c8518e1696aa3c1859add1b1eca335487b890734e2ab548528ca22a2aba7a8fadc7b214d3b5444d6aa346e2ed3) (k 7 14 0x46d074bc99a5a8ab54838f647897a0f692d2d2ee4dd36ce220f69d492f26779ba90a7916e1c879b08bb249610d73a429aa2dc8aad224b54d3590f66a90a890d34291555d4b56d1f12447d44a0c6dab49)))
(br 72
(k 6 11 0x21442dd46a9363fa2499a930d3742dd62ada362f4dd2fcdb37c711be3fb562a1624eb4cdd31cdb37e66355074be3eb9)
(br 68
(br 88 (br 154 (k 3 4 0x354695ab151ab1b) (br 70 (k 2 2 0x28cc7) (br 77 (k 5 15 0x5acb54924d5f6a9468daecaf1aabd0976aafcdb30c5d972579b6df) (br 161 (k 4 7 0x30c5c97a5797e619c455) (k 6 15 0x31cc347caf1b663986354952d4a72bcb32f44bdaa9ca0ebf37c5eb6cc3388bf31cab5118641c5ab56a231cab7b))))) (k 6 11 0x8f98e4295e30cdf16adb38d442fdaa6d9be1b6d537ea257a6c1028b5447515e7f1aa9b1ae6d95e6f9c62a2acdb2bcdf31e67431431e62a97a3735))
(br 64
(br 92 (br 143 (k 5 9 0x456998f07534a5b552f0b1699866d98f390d36a96f33) (br 93 (k 5 8 0xd530d512ac3193669a4cc98eaa8dcc356a26f95169cb4af) (br 138 (br 87 (k 1 1 0xdf) (br 94 (k 3 4 0x215893544286271) (k 6 15 0x354711aa9b88a389be8529e5ff1c5a5795465b9d163ab25b8f0752547f9696c34e5b731aa429635712d6a9a41fd0f26db626da693))) (k 6 11 0x35c2f4ab969ba9c85d1c48517ad54e6664cecab12675b034dab2d2a33943d634725a1f9265e95ea7)))) (k 6 13 0xc75ba36479bf3935441672850bd6a906479b66f9ae428d337cd79c9c455e730d1e430cbd3cab2dd))
(br 60
(k 7 13 0x41cb720ebf20c9b266a3b5cc337cdb16e2ddbe5391e599b646d494b51f6197add27299c3435cdb49893968a72c57a0e2525075bb5cbf16549a92d30b138af62a2af335854d50d394beb617a4994ea5a5a99a2c7543e8e24d2d5d89cadc62dbf1b5396997663a5b074be3eb9)
(br 92 (br 143 (k 6 9 0xa8a0ed353463adc53d6e5f8b74d92336e0f39272162d32f4bf1a6db8387f34ca36ac5434daa2fd6f33) (br 93 (k 5 8 0x133545651519ca374909b4d5aa69a4c6a9866f98e354c74d86f91e8b64d5169cb4af) (k 7 15 0x25aa586537434c9b6a96f2da88851164da4d2d0a9c5cab968a21572dc89bb519c84daa339b28b7ada36b11ba18f0726c87d3cbfa490fb989ca9e31e0aa09ba85ab8b0a0ea7b7a4d9fc4a8a52ad0ab10a2a7968d345c6ec6d1343d26294310e24dac49d5e8df57c541fe5ab9aae58455a15622154e35cb14e91b2dcdd26cb334c51b6d26274a7136b15e95f33))) (br 180 (k 6 14 0x1d41bf9d354922f4d720cdb23c5d96b28d1b4bd076996e6dacc8d96e838bb6b9b6bf374d22ccdf2ecbf36c6e89d59b4e7271) (br 172 (k 4 7 0x5d4d53492d644b59ca92952c29c97add) (br 156 (br 110 (k 4 7 0x1335ba3651b4cdb16e8d946c3) (k 7 15 0x1ae699b65f94e491a661cf496a0a5a8d3afc9b15496b5c92952da9e8479dc5b2145b96a694a8d70c9042bc935a832350512352a4d17e619b64a8bc9aa95828db4174a254c729cbf968e430eda26a7a2dc8f37cd54a9646f9b64b44f6a3054a8d38aa9525ad72486b9b6713492d414b52c9942fcb3ab95bc0a930d)) (k 5 9 0x82a550d10a38b32869ba434ddc0e7410e5ecb6a286b5459)))))))))))
(br 143
(br 110 (k 3 4 0xdb31c63c1c89) (br 182 (k 6 11 0x589049796307117589326526c51a0ecb8b11fe9e4db1c69aec24cbb2c5a6bf18e4db0c4d97e2fe0edb2b68a94da79155f936d5) (br 164 (k 6 10 0x5c5a6669c4d520e4d8d30eadb3373a25ebb44d6b328b89d48757c9a4aac44f96e5f9b6669aaa1107288c6c4ae26757d4cabf51) (br 200 (k 6 10 0x334d50db3360e5fed48a9365f9129515158e7418e5a99b0717f5b09b15da897ab73554571ce86aa24fb61) (k 7 13 0x34cb733444b54999a653cbf518cd24cdb838bf5b9326522a2c5365f912951b6669aa26569455072eabdabb5b328bf30cd53ed848a915b09152e297d84ca5f8a5a5ebcb4cbf36c589325bb360e1946d99b072feb691ed4587068b94156cb72643fa5eadd84ca354fba9246a7abeada9a2d57da8b4234ccd36d622fa3cc55072d56956ec39d)))))
(br 150
(br 133 (k 5 10 0x1432876d44c58b8241ee2a8d2445587c1b2655ae24dd53598ab9af4b49d3783ad361) (br 163 (k 6 11 0x1155e4a714969ada9a8a4b4c9b4d60e1a69a9376d8a8b6af2d326d27c29bab1149839baa6d44a1a2b41) (k 7 15 0x48c4091f072b22caaba96a9a04992db59b09490d350c3a566da9ad84a5ab2a49aa6e99a5292b915891348d4d0c7a7a96a9c5ea229f7948d432fb61a0c5454d174de2aa70a934c71b0962a090722ea5a92a9c5489c8d4da894db7acabb)))
(br 164
(br 168 (k 5 11 0x44cbf8aa4683a84839444c81d706afe7595574a228da55747b910b1296bb83df4dd) (br 184 (k 4 6 0xcd31cd5107cf8c73552ec49870b) (br 176 (k 6 13 0x2ed0b4994469a4e5da16a126aa996d57d4349e8e4d57b49f4220f951855dc1ade57d051e4dd51d95b295f50d272deb621c4b9878357cab85ac423d62b796d8a8a16461699) (k 7 14 0x11513ebb1ab0b24e20e66b4d4326d271b3415a655a6a93e868e6742ff6365169d8b6b951a6a196f855b62a6c616454af3630be8ac44e94d26d852fc518a869a869a97e939374728f6f33abea6b0b1b1c2b2a9ac556226a4dac4c22bace89a86ac4e391))))
(br 178 (k 6 14 0x17915bbc95bb6ac45a8510a11e50542ac4a50cd508f2818a99f10a6fb1cad977572d45aa4e8e51d1b142819985296ea185d842376199a177106eac5a1206c351) (br 171 (br 87 (k 3 7 0xb12dcc736cd32fcbb) (br 66 (k 5 13 0x117545c114760d6f56d625da66414529c46144882b5cc331cdb8a97d57ea3612a244c34dd) (br 52 (k 5 10 0x31cdb50e754d574a8db45094758adb85162a8c34dd) (k 7 15 0x1152dad0905376c24cd0bb88dda88c4bca2a206a22949558e74308d331cbf3a83292a3ab4cbf31c35b6d6241cb74e8d7334dd31e2a5da848a95142d151891514a4aac73a5455b1623ac2d150a323d6252aed423f2ba4155db0b3a2d361c28b15461ab69ba0a3699365bac47f1a65b9ae63c2c63c549d2ed424d22a6150d3756d268afd8499a1771544625e5155444c9b6b1ce86bccc6dc2c9d18f152ed425b)))) (k 4 7 0x2d689b1c32a0e4db4c42d46899bedb2fcbb))))))))))))))
  · exact (br 105
(br 153
(br 156 (k 4 6 0x4bca6ab294d3ca48bb6cd4c8f9b35f) (br 93 (k 5 11 0x49a3c5f1bcbf11e8719d7709b2b48f9f8ada9b5cc784e17ca5a9adc9f) (k 6 15 0x1dd07db84e1d99b6c566a9d5c18d67ab16630e948396e6b93cbb9ae83e7c8396e6be1c35c6ecfdec478be3788ebba0e3b9af3f)))
(br 93 (k 7 13 0xfe670ff175dc4d93ad719a5e8b150a5c8b8a51bc509fdae59c515f4a53350e2253f21d3e2b4d71624fa847517a8f98acd4b896a1d66990c34b8979f86c942bd18699385ae4fd57439664fa3c57d41534e245cce47d32478d956d1f5e99307162808528962fd85af4b501508694c507285a2284bd4b529405aeb7) (br 102 (k 6 11 0x12e25d663b9865f96f1f050a5c892963e9325a8b8978fac4525399e8ad9fc0441cb347c7735d62c5) (br 156 (k 7 15 0x54d1356d62a152420f6d534adad883d6f562b57dd095f54d2f18f5bcb98556f065b57d1c2adbc88ba9e9fa635315a5fd367ad92caa49b30117256d3f295b259ca450965505552ab35b6935ce8ade1db71dd072dca2d9d9716f5f4bcadd3e9a1675f5ed674befa53e7b1f) (br 75 (k 7 12 0xb72845f498ea132a117cb9449874bd5b16e59d5cff1f17a89a924984d2049b8f8815ad59adac45e8932f56e2dc8f2f8eb29262a284ca2ebd344b19e94952e529fc045e847d014c94656af5424e8bec5) (br 165 (k 7 12 0x13d2c4c54a5011bf635b2644b8a8aa9db5499e931809694fe52930508ee9f3d8c623d8659c6727d265bd6c639294b5014f69a4f5494bed256d3d5290198858cf4c556e0f830ee2fca36395313d871dd8f47898b1c774f883a4d6f1f) (k 7 14 0xa0a924494d9aa7a624815c53598c7c98909524c99eac4c50ba4695a5e8b9368ad63b649ea932927a98c0494a3eb5ace97cb453d2fdf96743f2e53f5632e871dd7735d07ad92f1b27f0998b90eb3a0e930599fc67a7eac24d0e3b8a16ba0f5bc98770a55fc1e3e22e43a0eb3abe9fa5e931ad1fdb91715b53e7a9aa5a97b6496a7ac51ae8bca42b67e9ea6296c0483c7f4a73)))))))
(br 107
(br 112 (k 7 11 0x16234a8a82d2499a7a4f6532d0fa4c55a5c98abd1a24d52d62962274a498a56a636518b2d4d666850abada2653d0756d7214641a0ab94a92d282a2a6a96db58a5f49dbc97d505054b69213a5ead4a6a8a79194a5cb6622c4bb17e5d95ac52f67ad9) (br 98 (k 6 11 0x14140b644fa852d5249694d6c9425345dc4b2a5152dac8d94b66a9904cd347d4f4ad6c9972665b2919a56a7a089b2ab53d50a924d65a94ac448c97428ad2eca13888925d325ba0ebd) (br 91 (k 6 13 0x55a573328d42609a2bb16f4be66a71422ee66b10a0a6abb28c9d509221764d946a1524ad589a33d2723c972275323aae240962ac949515398284cad25ca95233057b0125a5ea6acba7329) (k 7 14 0x5fac4a7131618c6399061cee651939c1b6454ca39fa46a2a621335348e5a9cc042f4c14296553541b7887265412c5769ccccab97a2aea5cc523534d294d9ca975b6c8b117a1fd42a738eb1a2eb6a26ada96d99e8589565eaec96b3539998aaa7ad94b65335272689814e5b25bd835e498a8a9c94691aae9fc0480a7480ac45eace95a9c27c632ad23398c14294f9cccd377b))))
(br 99
(br 98 (k 7 13 0x15729142609b28d0a11de4651936839825983ea34451ed56990b99a8d92e68212320db3414091f312a11b33525b594c8972eda594a7c4b6b24b45d4f4aa8493d4897225b351734166ac44d956284752dd2e56c6a25c86288b983a46bd) (br 154 (k 7 14 0x1572f42fcc8d55615e5725e54258cc344da22e4b198c7c2e63e2f498c7d6284d942e4d15d96147d79554d1c98b93459a9cccc29c89265425895784cf44b6aa9f8bd4b51f5caf29ea1268ca44c53eb28ba14a98cf51291b6e2273f4c54d13d23c085ca2450972a54c5235d8bf4b69656d4d48e72d9) (br 91 (br 196 (k 5 9 0x404295765893a2f602a110159a5432576358c94ea6c9ea5280962d1) (k 7 15 0x4044ce3e50ae65ee4c8094f58e04cd142589a24a931808bdad992bb23f390b18f97a998b14e82f94aa12c4d15d993604295424d9a2bb334acce6036d13a594c3808c95d962273011633d27333165a6a831fb6f0433eadacca38f9394ae0261c8fe5ca39992d4ce53b3051a84d13257645d624cd314f53980a53a53029c8a14cd3a949812b3393360255d49285622b4bd285775f)) (br 77 (br 196 (k 5 8 0x5f545131c8a92808cb4d262bd1421ed076c94b4e497609a36d) (k 7 13 0x948ff8317a94aec5c97a5cd53a4a62a71b3791064c6a654d325e8989f5871f14a948ea4090e4c95648d7b012eea0aca264bd5da733314e3f9769c939c19715355926460af6024c52d29ec893f414e63e14e80a2e99246bd17b7159455d067a1b23a8fe53a7cbd14f6cb525ca93b70a352a125eaed3999db4405761f5174050a53672364a521c571ecc9ddd412349922ec34e6db97)) (k 7 13 0x2acc30a15293258986ad14a4896a539862e5325595a5d0b2a16fac68992aeda7d14e534ad5b6729d29aa282c57642a72adaa91f5fda256d835e4b1272a2a831f4a69229261d34c92c4bd56662272b127450a1260d945d8c34c6b69cb064e6f2344bb4e666d92123eac2a494298c7eda262b6c7c4e509b6d94a0a72326635b28282a5b334a72e1f465614955e4a4db4a2adad129ab6cc7128d)))))
(br 97
(br 98 (k 7 15 0x5d9fc2142f912bb3f99c3652d3fc5c28ece2b4a33f9671d72ea598152eae669dd772b644e7e344992b4a33b8d92f52d8ba7c172852b4c936885274a30ee49a9239cfccd3d8cd32566a7089589a25c83e9d5934c9658799a6a50f334a6264812e5012e8ce2e4c999a87a64e22d291ac466c04b9518b1264d1204b93da5c4ca6aaca5245c994a56248e122c6024b49d5c89ea144f50aa596d92b7) (br 100 (k 4 6 0xb0a62d947d3d2625267a68972b7) (k 7 15 0x26abb2ae5296282c045b8a6adebf291824b97655e6aafc7c4e97658961405315397219c6f1dc9f0cebf20298a9d1a13db3898d7d674ad0fcb93dc4a9c28c4fbb93db39dc3b97f5712b50531429679cded3629cbf4c44eb44415414b54eaba2eb99ab646893d212ac909d2c044ce5d6e25ab7bdabe3466acd)))
(br 91
(br 93 (k 7 14 0x4fa5d264297a2f64641e1217e022351f60942c5212809014258a53b34ada02202995e559ab858a7a94a02c0a4cd22c5014a4709633d252589c269a487d26a58cf542405491835358c98cce3ed1107629a2538d2246af9f46926d422857ac9) (k 7 15 0xb32d9463394915b5bd2f4ad2691ca5094b8c216ca4a5c60a8d6354e96c50a52f60240901524ad4f672848a74057270b344ba7a2353d47e523848d27b296284ad3946d35054a53d8093d23562d114641d2356cb917d3a5894ec9))
(br 89
(k 6 14 0x974a416ca33bb0e8390e43d2ec50ee4ba0ed126a5591f70884b858acd1c221d8ac90937097a6698a55ca1264a5324bd2b93e047a5dc2d1314c927eeeb38b9132c51c262b250e4f49b324c58394ebb)
(br 85
(k 7 14 0xaba2e53b6453b3441ce63394666b142735b48d316c9a243c67604a33358b350a3ab849a2d0e4ccce83b8483aae8b89e9b2be509412c48baae5290e53a34636c8a76699255c53853ab4a13451a15aa717d5731b64cd9a8cd1326497a450cc4b8677710e8d14f2f10a5097a9f6288f27c364cd5694647a1d7725dc2bb)
(br 83
(k 6 12 0x4d42ba5e252ad2151a2b4859aa94c527c41ca36c88d41c9b315623148d44d3e52afc5d89962b049a96262b34235763f8a32647b62af6c9)
(br 81
(k 6 12 0xe1314c91c25e846963674d9923251741cbd62a1c26cc9439bc709928f18a9710745d67629924792a9f1b2669494c5794f5292ecab97733708b3b153e52862c1d5745d92bf)
(br 79 (k 7 12 0x4cc732476724c772a6b19931373999a46304b9acead9cc9aa2d27070c5c3a5c4a5c29a89358d236293624c9b48f571710721d176c8565326497b070e68993231a1c97127176288392e8bb448bb666a45dc2bb) (br 95 (br 100 (k 4 9 0x22e9b23c8b3045899a7b154e10f6c5) (br 82 (k 4 4 0x1c245d36d126a708f6cd) (br 94 (k 4 8 0x2b44991e732d49d20e9b0e24db14cd) (br 112 (k 6 15 0xd93446131422c8f4f5b21136ccf5334c52943d2662ab497049a1c8f44c9756aecb916a4b5729b17298a464f60e6288f235a24b496db57d41582b1) (k 5 9 0x8d26222f319ab657b1a248d31116d12ed1b5f10748db29b2624db0494a2e43936c5))))) (br 75 (k 4 5 0xe11492271f70b4470942c5) (k 7 15 0x2e4ad69d4a628c56499c7085c92ad926d4a64c5c5cb124d9a29a99262c1c1414a51aa526c226ad52cd458ae5b20899ab657a22ebca62ad2e5c211266ab42f99a9941d8a3844cb15928709b338d98b9a26484693170a2e66ab49b3250e6f1625095741d366891721cb9648fe3466a27a4d9a3172ae6721dc28f)))))))))))))
  · exact (br 96
(br 143
(br 157 (k 6 11 0xa26a8fa6b51c359364b8ea58a94c909f2bcd63f962b71ba598fe06915d364f9ac911fcb15b8e63f) (br 137 (k 6 15 0x514b897fa68a727c8f25d97b5d2ca5e1ca2d9d2316b9caa2a2cdcb5c9c2b88f28f4e4f62f574fc9c9b2689fa80a7f47) (br 147 (k 7 12 0x567f10c971473f92eb303f3fa6cb70ec16ea38868f5993e4d92e531665695e4f94e4d95c4d94e578b751d5b6bd3fb183f2df8623c8129457adcdbc98af23ca751c562dcaf219ac4fa8e2989f2cf4e14ca5bf82e1f829a7a6aa8e4b2951e73) (br 142 (k 6 12 0x505191291fda28ccb4226962e8853c875c18a71d546192a72ccd19e9b658ce457e52a0a3268c3cfd) (br 182 (k 5 9 0x5b99321405252c3194143243f48f2651cdb294c948d4658d234e497ab8610ad6f45) (br 192 (k 5 10 0x24a9fd2d9160d674f4b14144151e28e6b29d46404fd496ae1fd6f45) (br 197 (k 5 10 0x16ba6ae264c85014949ec65050b748d475752e25ede404c214ce65367345) (k 7 14 0x12914796a1e9fa441fe026895a53a9448e5252a0ab916636ca53252351d1e48c7e28e9193d5d1ba539cc52a469724b395195d52c80a4b3928e91a9297ab9392cc9b5bd1452a4648e92aba569ea7e9c85694ea31923f14a64a468f2724ba4757166b7a2ea491b1e2456e8ba8e34e3f2af172dc9cabb47a2e7c9c8a548d476ec39992a3a46aea73a71b65299291a8d572de8b95))))))))
(br 87
(k 7 14 0x102398fa4291e6b234529272391e8b9fc9497a890ba138752449640848cfd0f129b5aaf27214893787d0ec6b28c9122592254ad1574dd2a7f0e637a24b6a713755d1743d2a5187f0ed324492755d3f08d370ec5197c893791e414ca264a322556d122619c8f9f89529d2119cde4fd21ab891a3c6f93a1eb3)
(br 94
(k 6 11 0x9f538d71910f53a7e7d4048793e890812954e8f11e11e91c9d174f844c85294167e4a5013661edd1625394a2952e4d94748ca54f8a72c61ed7252809214950144a32ad)
(br 108
(k 7 13 0x814151920a9b08f3e89b4a86f43c9f10a9b06b37a3d7223c46a6da2a52244a9a251d1e4ad234debe4f890d2c4da5d3909f4cb3b159f88f44cb98ba8c1ccde414c94651e4152e0f2309128f11e7348d3227e8798d234dacc415134d90544d66ab21a3892514d0d4a946b1)
(br 66
(br 171 (k 6 12 0x32689dedab16c8c9af630a3d8d939c9129198f49519bd8754173e8f11e26e5b5393655d7c9da6e9187f17c6f25cb64b505bd85972721b1cfc495053f92e5588f1be976f) (br 157 (k 5 8 0xc99aaa6cfc6ac3c2e8de6487352d0f338a72ac577f22e87d0c35962b7) (br 150 (k 6 11 0x14d2fe5b93e5251d4951f270fe4f83f63d1e68cdc28e9bce54d4951e44efe4fc5cbf94d6a4754797d59ed6a1cfc90a3292a870f) (br 185 (k 4 7 0x2429cad692c9c93c5c49e4b0f) (br 192 (k 5 8 0x1392da68c550d475191b6a5a263c94e2acd64356349) (k 7 14 0x87d0c8f5acb7326d396e4fefe43ed658d1da69aa44d2735c8ea5286cdc92c3e923f27e0cea78788294aa72b53e27d2e5b96c95ab6a589f298ce4fd8743d4ba196e2327a51e566aa32a194721a8ca5691a273f2fe9290d4951e5bc9e93ab15994a7290a3250c89a2b3f35d4715f47b4ebf96f274de939d27a86a3a8ca4221e4f96e9924e92d7c93a87832ae938f))))))
(br 150
(br 45
(br 135 (k 3 7 0xc1a861f8a6b596e97) (br 159 (k 5 9 0x14155c8cc558116353aae8addc9ca2a8cdb490a331311945546374ceabced45) (br 171 (k 1 1 0x115) (k 5 15 0x18f61d476fc94ebdb716ec5a76a3afea1a4b9f9b8a2cdd23bdaceb19476ba7d17))))
(br 31 (k 6 10 0xd541436ec24769a7eca46ba1f214051911e5ad4d9f93f356ce4feae264db9b88f27dae224b18ba1e69) (br 24 (k 5 10 0x23e4e8ba7e87ca50148519129484fe808ae35499448dd3a96269) (br 17 (k 4 7 0x24e53a7c51aaea194f3f24f0f0869faf67f) (br 10 (k 5 9 0x2c6218e67f242892c423d174fc9dc3e524fd0f90893a2a7f68a324d) (k 6 15 0x5fd6f93a4687a7ea1a6e50e7729253012ae4ed579fa1f2110f6aa3a94c644a6926d89745473484fe808b93a8d54488f2ccad589a42c51e53849ec68f0acfe45d3e16226a3d4355e7e25d274561e07))))))
(k 6 11 0xa3b1e6ba7d6757d372528ca428ac3c19d1594a2e272a0a8d1590cfc4a5faa69aa9c9154a493c3422b3fa6a726ba4f210db93a2695a42fda49a490a027e88aa6e7e96c4dcb75f5bc95cfe7757)))))))
(br 146
(br 108 (k 7 14 0x4d427caf47af4c912a19572b126a5e9921668f47d6253172588b123d2a64889a76b132566324ab6e9745895e2bd927119ca69565e89526a6525cab3256648dae44c9d204ab6ea645c8ee4d8c947d0f599ba91bf447ec295a323b8dd479124a88f47d3657a8c5d9225195644c5140566d5) (br 128 (k 6 11 0x16f2475f0cda68cd56d2eb483f2d56691c7cab12743d6f47c9f4b8b92b4cd49d1242646bd246a2a825169b2d24659956af) (br 100 (k 6 11 0x11d44c4796f2711e9ba2f571366e9673b1364c847c9ebe51ede9d93b9b9dc23d4e5c8a70ee9ea8dba42529144b9245412c646224571dcb129c7f59c7c49d198a9fa4847144ccd59956af) (k 7 15 0x1623a932a88e240a15491322dcb4b8a829ac7c4ca6a1028925d155e91f43cb92b4d71ae87c548fa1eb358c84569666b887a6e91af51f4ed73292be2c4812357d474b7ca4d516e3e558449728113256a442b513211724495ab15e85697a8f12747b5d3717c6f162489135f0b14870a1d8b7b79ab1f3b8b12744cb35150bd4492291a2aad2cd5f09147af93e51efe578a1da5152ce1e1136956e2f19))))
(br 126
(br 104 (k 7 15 0x57aaf21272a5cb55d2af1f2732b11eaf95e4253d8f86ccb52b49e7e4351335d0f45d1dc990d45d2d4770abb91744d0f47ed227f2744d1747c9da831dad9b4478af55ca0b652d9f8aaa1a9ee4c9e9d56715eb7939474fd094e53d8fc8c9ea7686a8689a6a95a464d52ba3a2e879212653d27693cd63e26a9996b7442a769689d6c95e264b926c9d8f92d4761eb3) (br 100 (k 6 9 0x29c4c90ab323e3b90a1c54121532584511c51f22e8fc854add1ba9195e538b159c3426c5b8f8d2294b32c50ab9) (br 108 (k 6 11 0x14120493a1e2552b43d666bc0451887a6485255665d90113695d0444cc240d854add10213e792157a5849ac054a82ae46ab0230a02b0c3425b614ad724a8eeb1) (br 88 (k 6 8 0x2cc59a550d12d2f51f918a72dca323d4a2150f47d66ad0850fe728084d1a4852f65627f2d2f4a62955ab9) (k 7 14 0x14a59ab48fa92dd2f42bd1f84892ac8af9c856c7c3f8ae539dcaf2f53247caf2f4b257cd71331f524bd308d7354bd2b4d213257a9416d3257ad452966ad354bd3896f57cd72529ac7c34d242654a5acb4f3012c2a891f4ad024ec4fa7f2d2f44da5656c7e42585510a72f5614ae7e6b92b5863f21a489da928fc8494d8430a52812528ed467220a4087e2dc7cbd84834a6529295592f602b9)))))
(br 106
(br 108 (k 5 8 0x714dc64938994148759c0459c3426d1943e0246501274e24092295) (br 128 (br 94 (k 3 4 0x47d2752d0f) (k 6 15 0x4e54b514bfabe9cc9c3f8de544752dd1e0b7a4c9d354671e7716d0f2525a8524db394152b4a53517c3ca969a4b8ad2d4b729497ad8d159868933394dd05465294d6471f)) (k 7 15 0x11513b1d23ea895138ae243d1f16c854082ee7ea5a2b5750da31911913b1522b0568d24408a52cd231232dc7442c550d68ce44b5735253b47da32914a8f90a9108156840ab6761c4814ed2a54561a486b2ec6d2dcab146a52768f976ad275a24ed1f4897b0912244c21f1d2350d4493aa313abb2dcab68844a6cab2dca54a8a5255661499fa6ec7a4e77051c65123694a59c7d4ec9)))
(br 91
(br 161
(k 6 11 0x25a9db0f372deb19fca3a3d570b6478d6af13ed791e57c5c9b8338de4fe4c2725e76429199695f0f)
(br 156
(br 87 (k 4 10 0x14b011375bd570fe47c5d271bd4a91a2ad1) (k 7 15 0x1274dd1711942d5c3f91e4fcb44fa4f3b26e938fc4dda25693b49c8a92f174f96c29296cdede2955b48cb3939dc195a25ca122c42826993e469fc6d2d90ad10b6b9528654ac8edbc8cd5e460feb94b8433262b52d671f))
(br 176 (k 6 9 0x8ba332d4ec49d473ba3ca3a2e42dbc64565528909756552d671f11568abc808b325e3e47cb64850f4293b52d471a284a031f3b88ab45094055f4d) (br 181 (k 6 13 0x16f59c96a4284c9c5464eb1ad2a4a5290a1280c7c80c3c345094f64e87abc1a2a4a02774b4859ba8e19296a0327474a0a92b1a8e95a7b098f84064e8ea5b37c7863e6e8fb455f57) (br 186 (k 6 11 0x5bd0f1478490f8095b90c7c52e3e8796c49d4b8f9dc852128fa4287cec4251568abc8b8b2a16de216fe4845ca934529ac2966b4c251d1671948e3e14a8ab455f57) (br 191 (k 5 11 0x3451515e8fc248496701464525591772d4d529434b4a9294c55a247caf84a034d) (br 166 (k 7 13 0x2154b0d126e4f494ec80d1d170b12d6428ea521ba68dbd492e43b14612514cd5b50980c7c4b5294351568a4247e1280a7c5c8ad84a030f052922770ec8f08f588ea3fcdcb7efc2dc5c848ca91c7da2af) (br 87 (k 3 4 0x1010de8ab446894723) (br 199 (k 4 7 0x9bacf2752c93d1c47c5d3b) (k 6 15 0x14122a8ea5a42cdd3b2e29dd1d171496895a282a3ae3094b501485bab491d4645fad856ad30936895ae49b4b88e97464f0695d954b598a0a6f094b6471f))))))))))
(br 86
(br 156 (k 7 13 0x16d4327c6728c19e7ea3a4e6f1159a927379663f1154157268a028ccb4b7a6ea38de485192cd15af9194b5659f86750c3f1be767714a5c9a2598669451e5134d48cb32fa66a96025153b8c9415bc1969b0184c7c47e42689128c8378f2a51b4895ca1449d1f27e8bc653247e52908812950524e9914b1780852a2a6b1fc9d265a2af) (br 171 (k 6 10 0x11f5cab32122b41282a2a7a9da6a908b55be3f0924284c044267eb785daf4854b57d5451e2153b3795f43) (br 176 (k 6 13 0x4256d9f93ebd43c87abc87cb53b04c9ba8aae4af90a0a86a82435156891f21f2d2f6025cd3b47e134d) (br 181 (k 6 11 0x52c84cfcd72130f51c2253f43c8fae559908acb44b982a1a51d795660243c57a1ebd5cc80c7e134d) (br 186 (k 5 9 0x109202bd25228cb9908a548d3d51e131f59484a82908cf3b08cc3d1751e7651d0f4fd7a4255f43) (br 191 (k 4 6 0x82b4489ab293c0493a565ea3f0927f19) (br 161 (k 5 9 0x4267ea393e4651587af49fa1f2d11987cec43e1268a02af) (k 6 15 0x20284c7c4faf422eb990a8247caf68844e531f5bc6f27c772f4af5660215f01564bb45612a308fc850d5ca8247da215e94d15135660243d73202a3c7cbd84a3c8097a9d98135d0f51d734ee1267))))))))
(br 81
(br 166
(br 156 (k 6 13 0x86a92c2a24a2cac425294b67e1b337b7aae4debe56447a95358ba8e14aa3c753b485098fb4447d3f23c796884b8cb1f5be029b1729ea1a8092a4e99aa7) (br 135 (k 3 5 0x12d475152c509) (k 5 15 0x5bd8757c2f4af90a46a2a6e9ea6a28b2196915948d98694984cfc6caca9dc5d47)))
(br 171
(k 7 13 0xaea7ab2a6a96a2a84cfd6f23a96a02afcdd4708fc85512047164a12465b23360223a84a0337109296b6b4a471f14a8ac5c9aab296a128ccfda220a8aa8a84a769d1b49aab23edb49fa3f2d06f429238fc75721925c9633f56c589731525d4f39)
(br 176 (k 7 12 0x4b5154245e959a5992b28d157cfc57a7717276505652165a57c3d4715b8fabe8ba8eb492d4a5099f91d4254745e2a4ec9ba32c38b68bcb44b94a9fc7c4eb657223e47a959325c95cfd154d886a333f1728fa8e9bd6c974554f39) (br 181 (k 5 8 0x61c9694594a2a2be133f25a8ea1280c3c95d1c4f95ebf92356e3e47ebe58d099fa8f39) (br 186 (k 6 12 0x45587405091194a5b2c7a92b297b3f1155a4dd9d9374295e5ec3c58a02b29a24d97b1751c90aa2a0a0214a9ac7d4728f5b21b3f22ea39b3156884dced5f4754747d720b19fced4923caf47d4f39) (br 191 (k 6 11 0x11526b3f57c8ecdd1751c3448929c82a6e7e20b3f368a5c7d5f45d472573f11e9b52853c7d6f57d3fad8b6ab33f5bd5f13668d1c6cc5e2b39) (br 196 (k 6 13 0x25add2df150db6c929a497a2c65a424d157cfc87d1c9fa2a4bc5c15e2b90d33532a4b4440aa2b930e9b9f85ccfede0d94eda2a49722c4b953cfebe4048eb449723ab929e3e14f3f25cb7c562f39) (br 156 (br 83 (k 5 10 0xb112a869125c99a58cfc9fabea3a3f5b1723791e9710a4795f15) (k 7 15 0x27e8fb2e8922e9fc648fcaca5b7e21a990566c91aab4a4ad8eea5ced499f90d4a48ecdede162af524d94eebe57c47cfd158b93b3668e26b5b5a53f0ca95a83238fb4451d5f23d4ac992e91a2a1949bd04c5b0eb7cac8ba82a89a240c567e9b)) (k 6 15 0x11517b3f57c96d1d17203371292f67e8ba8e25cdd879c44d4acca67e4766ea391d4661e85084ca53556565344688be7e8ba8e2789d97ab908ed14f93b4b4692f61e27e87a6e3ba9d5e99)))))))))
(br 102 (k 5 10 0x27e8ba3ea2c64b143410eaf294b65d8f21dd56d114e5590e95176539569b) (br 157 (k 4 7 0x13f2bc9a9923f10d51d4e599ae6728f43) (br 168 (k 6 12 0x4f91d589668c91a69956d11628cad496abe9f91d0c4694663e4646534d0ab923a82b2436e1a94a0ad9) (br 58 (k 6 13 0x40509324b52b2224fa8e886b248ea1b4152b44849098f8478a6319363bd7c5793839d7c3f2166e2168eb32024e99242a9c2423f8f88f3490ab9) (br 201 (br 36 (k 5 9 0x2027d172539ae59a748d1726891b4d1a28c9ae5cc750d) (k 7 15 0x770a73fa14d90bc4f0b13ba2e6ca3c9ba4e8b94e59abc474a24670ab7a2e276031f15990a0a86a129a94143632948af365299b91d4d529465092db018f84f956d12e62e55d176b97c57a7e2e6468a87f0bcaf23d4a5996f57d4323f5710f3735c6c95f172f81c9fa465285719c875988ccfd6f48d4357c48d358fd5d3735c9fc5cbe1d)) (k 7 15 0x2bec789b8f9379f95f571b257a3c2069aad94a8adfc2e562295a240a0250c3391ea1cfd6f57d5735d1711e29aaf1f2f92726a919b7576eda750d6b038892cca51a25c94a5f0e89ad353f16a57c8c3467e9b9aea54549fa4e8facc67a9)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, true), (99, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
    ClosedState 115 238 (0x40000a0040010000000000000000000000000, 0x1ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x40000a0050000000000000000000000000000, 0x1ffa0010000000000000000000000000) ∧
    ClosedState 115 238 (0x40000a0040000000000000000000000000000, 0x1ffb0010000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 143
(br 93
(br 96
(k 6 11 0xfe9b28cb316651afc59abc40932a7053999466f29a26571386daae93349e3a5ea7c53adc49d36c3)
(br 131 (br 153 (k 4 5 0xbb93e6ad34b9adedbaf72f) (br 151 (k 0 0 0x0) (k 6 15 0x1675c527a8afb394855756c62521afd549ea36adad691d254d2e68dad6ada47410639c946a09a6b9d1c90a8f31))) (br 89 (k 6 12 0xaf0ed1e4294626daa504b138442a6c2f5497e8711e0b84e6a93285c9c4c946c713d47a36389aa5094623c71354a128d12a7) (br 68 (br 106 (k 3 3 0x4e489a5f31) (br 81 (k 4 7 0x1625097f51036319875f3150b) (k 6 15 0x5ac638de5790f5717e9e89b42ce189a4e9998669a3d2f11e4a98a5310e4fb0e29a66939a645446a5e85c85394a4a6b8532670e14c9c493870a349f30d331b13e998b62c4fe27d8e85))) (k 6 8 0x273132e4a6c852f09b9ca7a28d7e84a67232a2a4a72356622429b2fcc52e4862429b5cc84cf4bf15)))))
(br 105
(k 7 14 0x131163150fe57c1c44d295796a5e962891f4589124545bc1c89cb89f3189f89a842a55e5e93e5b8bd2bcc32a5368f09d5b9624da542534d44ab617a8958463a6e628a89b2bc51a3c9996e6398e0eb92ba575211466da429ece46121448942cd3f898dbd85354a98a8454af4749c3795f071dd2927ac74491d33562b32d2549412e62aada0e22ea341d5ec5)
(br 109
(br 147 (k 5 11 0x8722c8527c5ed5d0dc7918ebe9da3b33066b54a93facc26c7729c9f2fcafb5ab6c3) (br 99 (k 4 6 0x619fc4a9425fa348aa624558283a6c90a130b) (br 148 (k 0 0 0x0) (k 7 15 0x11e4ca9d971dc1dd67572ee9b9074dcc1a169995c6299c83a2ebd941475179c9bc35616629dc6aa8287aba8cbf10e27cbf29e668b11d9b850972599fc5997e8d1328ba6d972a45adb44dca959c2ce1ab88e94e43a6f33c38a32cca9a3a97ccef6af))))
(br 97 (k 7 13 0xdd2113c5b8ee3791f570b3314862d9464e515486c618a8bd5f26af2ce8b8ddb18c52a4a72cd5e7f077429321594e8b96e123dbaff574bd4665ca71477745ec76f11557539334862e4b61365cd5d461fc5523457eaea9a6c9ec2f2612a57932b329cb9b1b1c28f7356c862bea0a9b2108767c99214dd39b18d52a4b65f9212a4cd2c4bf57c9c2fc9b27c7f28d6ea38a353866d7d8e4e5315064f1b) (br 91 (k 7 15 0x2cc83a7a58a543b906318d64550b2c48551a842c4cd83ac294ae44cd314853a85a6c53b6e0c599dbd46028a74b1454c199a2cb31b8b13848a98aa3ab99f2724fa8c28d2f99ded572d933314ce28cb38d858a2d1b2ce4ebf) (br 89 (k 7 14 0x385271548d2849b21512af07746d121b90e8b1121128395d3654a8c26d5e51b14b10c68988d2a6cda3a6ab12bda6c6aa3b274486aa8c7b85883a350b19b275388d2aa94a1c790c63ca533d484cd3f846a44b933562c7) (br 87 (k 5 10 0x1eca323490a269b12389c2d270ae37863c8d3344cf62d89b358a74581ed128d1549b31546bf) (k 7 14 0x7721ca713b8394e2f689274a9282c5aba8c2256d29c9d2a448b154763226b195357e66384d64597b22c9f51c6c2768eccd168dc9c22ca30a3538b54698ea228c63bd846a8c63af88b1ecfe54ca0a76b9a8cb3a7b2313dafccc99c4c4f942308d65c9151853944d4e3fe2444ca3538ff6d266b3a277b4d939485098589b266835ce4ec7))))))))
(br 157
(br 105 (k 6 12 0x5b9fd425c8c22e5131510d519524f88d4353d5092a1756d4348d4d972b128e448b1505214d94750a745549bca44fc4d670b142b0a2e2e2b3456129091743682c5) (br 111 (k 7 14 0x24f153153351c6ea8260a430b133a4a62a090b9ca4641cdd535234c6129085c97aa30ee2697aa72aca1a729eade2a7913983a4642d3184941425394c62b5517518e8e99a4697cfc84a462dd0b315a98aca422ede97a7e584874fece27a5ea9c87c3931386ae1bb0b50d8f13) (br 109 (k 6 15 0x49c9f91793ac53d13a84ccc1466090ab1235530b934b5541af931486da48541938a0d5d27a1c5451e7eaba6641e4ec50c558982a19c297a8329) (br 91 (k 5 11 0x25e83ccd6f266add5c6749c18c4d5ad551fe2a2767a58a5220e9b374a12ce16c7) (br 99 (k 7 15 0x28e2aa71ac41e2a7f2249d266304a346ac44c509afd1d3d13a358fe448a32433344d4e9e86ad7e8e9b20e35612306429ca83271412836f64d278a9719ea8b43282a1a1289ca49094328c77282852f4f22b660aeb3948509cb94159eaa4555b2b2c1146b3524dd898b144d674f6530b) (k 6 8 0x11729d476314751d5c438d528d4e354a355e8e314af83ccc48545398c62931542507998aaac4af314755ad6727))))))
(br 164
(br 94
(br 93 (k 6 12 0x1071c44d9f483262a8982858e2708c14da2441946484a34da3c90a5e898e131d9a38546a126226d827094638942b30714496e5196691a2ac5) (br 98 (k 5 9 0xa329c2cc5f455234291551afc48e7ab0a56449b6df146d3) (k 7 15 0x5bd5d37ca9921243596554d5c446ca5131514626cdd2e4ab28d8e22651b1c8f5796e6d9a6598c73ac2c518a1a2c459cca36f95637d5e5b96622adf2650728db65fa9c454419897d2e64213669ae4bf1352228d232dd429d)))
(br 59
(br 95 (k 5 13 0x2369a2ea1a9e912308d71523a869826a88b30d6eb13429c8a35ba9c519b644a74918f643d6ec5) (br 105 (k 5 10 0x2c4a92dc3f88d33562b32169493a58a2442d2959a3c9530c235624ea6c4568ec5) (k 7 13 0x831cc8b23c609629b106358e645936af13a549624394e4fece83a8c26cf2aa91548e52b717326e8693a46536661ed89504d52c42c61ac6a7a4e89d509bb0bb889d2849b21ca30f651aac90b04b731b1c13d8a99aaec3c63ce68e9590f4865e22a89a174763d2f43d77998599e483d564edb2c6ab9234ad216385899a90a7b1515f139f8484c5254a7b99364fe7b151664da2a6ec2c47c764ec3)))
(br 52
(br 93 (k 7 14 0x5052127aa09278e921be8a0c74cd22895dad2354d0f5f14546d2b49e3a486fa1855923ab14857d43e0c4f4cd5f50f7112f908e2a098298ae24c50f4d16e5f93e3f9215450e534cdb898c5648d13b7d5746ad353615183afc8f2deee534b242962752165097e5b98aab15b4f63690a16e1) (k 7 14 0x9d2849f13ec513eb130442d726296260a8c4e9150a358a3c791633f6f98aab057ab90e938b142cc544dbeaf1aa3a907858ab41c5749c9f5898ab309b4ad3d3cadc2354d574cd8a90d3351d58886a3ab32861628ca6a6d8ad30fe559a62c4b31bcaeb3aee16255a3e4e314ce49d3e5791542d6ec31239985d2751d2670d588b7146579ed2748d8abf))
(br 87
(br 131 (k 5 11 0x58ccd6f56ca742d3d4549ea9a8ea828593397a564ce46bb5ac97a833f) (k 7 15 0x2ed274a5392664fd33ab98eb3c4c99c8453a666295d94c3c9f97717f2f4a52354e6658529316b70d2b624e9b29d8231d2759a470b10e63a4e54d43538dd29c824a5712ba66d6490ae34d73494ae2aca9bbb4488d374b96a4914c489d0c6396e69dbca6abb592a53627edd2358d574cdc29234cd275f89fa9a913367b15))
(br 45
(k 7 11 0x454b12744757648e164f62a4ea6c5da2a4e91d4f49d58afc485135d96e5348d4f62a1d562b30a6b093644a560ae7b4557ec5182a0a6230922dd13e314b15f94e5988f5ad6e29ccd49db629cb5a7e89c5489a7eb142d8e23c9e937132ddbe16e635c45b8c74d0bf5190a4556e609d466b0a1bcc72dcfa9938576a1)
(br 38
(br 80 (k 6 12 0xa313a55a16c72dcdb34c385be274b15f96e69a3c58a166289e99ac78adac51860ace9b42d8e31d666d9be69c4c639a634e2a655415898b3f29a9e94d234aa53662234fa4e55149e3a669c2bb) (k 6 15 0xe246ac46127a30c2cbb1d459156478de4fa247d2165da2a4ea6c58a2aa6976448bb27536952663351d5d871235624e9952762abf091186163a9124eb742a53626ec2146b348d155f8dd48e56c5))
(br 31
(k 7 13 0xc715c672461d5665c8c1505bb0b17e598fe6196e699bec51398e8c546a7a66aec1c51aa69724c5ba9ec54989132ad831442d21d298ea7a20c8f314714699ab110b29d8e628c55f96e69853962c736cd3b58c72ccdb34e7e162c721cdf1b6a759e264784ac354d2c51d18e478632654d399c28d22a9eaa2939a670b3576a1)
(br 24
(k 7 14 0x16258d5d546531d1d42ed345463aaccf44d8b262a345ca7460a62dd162cd3844f9a65b97e29c53accb736cbfb58df2fcb716e44b4d1e31cb31125898ad336e7e5cd3d14e3394663afe2614e8d27cb719a9921a988aa7538576a1)
(br 17
(k 7 14 0x650d4593347d2245193ab908959a54388c2609c29b0ce93a7a9589f44936c50c2a098298b7499a4251d338798e51afc4f50b639b6698b719a995c429d325bd7cc297f4d2c45f94e7524651aace15d90713e53aecbf36ed64ccd314183a1abb263153167e10e63afc3057ea759e26a1)
(br 10
(br 66 (k 6 12 0x593144c4c1ac9c2d08e1c4d748a85a1ed345598a5da16574ccabb1b546531d157545274e63a175233d27a1847585a522e51262b745c962cd) (br 110 (k 3 6 0x11a85b1cb7314df) (br 102 (k 3 5 0x46a9c63a2455aecb1) (br 158 (k 3 5 0x3a9aa8e88a3d) (br 142 (k 1 1 0xbb) (k 6 15 0x13138454982308aa6292a229aa6957546c34628b48a9aa4a8e162a8aba8f41688bbd0b186e7462a2a1e85b4d))))))
(br 3
(br 80 (br 93 (k 6 11 0x17d4349d4f48ea1a28d1a66a649e93a66dc43a91a588de5bd7c274eb4d14e6393e5b98c224fa4e99aab112e1) (br 159 (k 3 4 0x4eb1cd31a6df) (k 6 15 0x1365186ec736c4dace83b4c519163d9364f956918a63997e5b9a68f18e5b9a64798cb3ac2d791e538a731d7f13))) (k 6 12 0x2c49d0c15da168a91a4ea6c4549d4da548a9524e88d588e15dafc3e8ea4699ab314d4f4ba5f4fa4693a8eb143152260a62dd))
(br 80
(br 199 (k 5 10 0x2a29ea16c736cd31a65fa3c8da2b6b29aa0a4697966699b73f10ebbace638db2fd4f13) (br 171 (k 6 13 0x1154bd1d2c4c542c5351a8e9224e8fa669ba8913f1b68f5fd67b993f83ac2454bb315335fc3485a67230859f4b95153dbe889aed0b4f63a476633918ae1) (br 227 (k 6 11 0xa1a3ca1dad3f306919a6bb44c2348ddf54d474e15d89f54cdb4795b1c286d7d2f5054d48e7e1b6a731e261b73f46ed773) (k 7 11 0xb736cd317e41db65b9a68f246979b76b0c75fac250d36b3c4c50523639666dcfc9ea1a31c8f4c923a696e29cbf2dcc658d1348d07559c2bb0a36396e699b62aca736cd32dd1e31cb334cdb9f8db34cc7898cd2a315b58b719a8ea65710de5bd7d4d13a66aac4e88f2de1aa6a7a753857773))))
(br 199 (k 6 10 0x27a8e91a4cdba5cc2c4492a5f973152429895228a744699a5f86a4492a5cac434cab37cbf43aee5ba4ec5) (br 185 (br 110 (k 2 3 0x914c4c1) (br 98 (k 4 6 0x156ab99c4d97e95a1c9fc9cb7) (br 95 (k 4 5 0x23abb4549d18e4e91ab1) (br 77 (k 3 4 0x42d152349d) (k 5 15 0x23a9e91a66ac50b184bb0d4591d4891f4559325193a70ae47087d3356695))))) (br 227 (k 6 15 0x4cd437346e9378501ca465d8bec71fc8fd4b0a891839396999a46bf2a290cf4949769fcacc19a691a670712162a2a4eb9a2a29b3770a15cc719d12176b33760e455335f9415467b57) (k 7 13 0xb159cac952168ab74c51666e98b611234ad8a6ecf42ccdd639be478ce8924e85a269fa5699a869b18a5893a8a9159e90e91976bf2fa91a9a8e9c3071225c87d234dd3353dac951305318e8a19a7a727b912177b48e8230531a69c357))))))))))))))))
(br 171
(br 94
(k 6 10 0x23b0b2fcb0923a897b48d42c51425aa74a6aa69ba8a9ea5e85c845b9be45d2f5d90985b8451d5b15e51942b35d9ba2362b31)
(br 59
(br 98 (k 5 10 0x47471285615446e93b714fc5f9b66f9a65ee4e9fa1f410c3a6a829ec842ddbee1) (br 133 (k 6 10 0x24670c4c631864c8c655a4683a6c5053951d5d6396e28499132af6d891b1caf61acc6f927a0912dd) (k 7 15 0x9f8dd35a7a4c71a546f23753dcb8cd3753dc19174f6de2729196b51adac411d9cd456298a2434cc331cbf58d1c3da0e6e97e4753f41c476730d27f09485621a6a8ac52144ccc2c5365592a4395e2c446b758e66d41354a9599275b8a3ab74135446a7ab11ac6aa74895f8b728c58a6c83162b32fc3fa5489618c12bcdd6fc54e1)))
(br 87
(br 133 (k 5 13 0x2aab5a2683a465da6c831a68f2b691a2a83ae4c309b41caab98e1426ba61accc5) (k 7 14 0x5042ad174f4d62853d3749b3f91d4bd714f70645d3db7ab6b123a57d234bd59475623f886a42b1449c33316628307476a2cbb1a4bd2745d232cd07c191349d3fbc91741ede41e662ce7abb266a2a6e9fab69e891d6d3da09975553f848bb70b1490aa25b4c39c9392a73357460a27434f6b20d661ce509be846aa6aeccc33a2f3f4de9a45d372a32332eaad0ca1c9e8315))
(br 90
(k 0 0 0x0)
(br 52
(br 66 (k 6 15 0x44ac451205c11c59130417e83ac4898ecc509484236423898248a137d1a6165914c5563a93d3762e4f5555d5694e6bf4127a449098a98b4d18ae1) (k 6 13 0x59c8354c8b26c23d3616aee58889379076faec5dadcb31765996ed3146609526998a4395659b6c62962bf))
(br 45
(k 7 14 0x584469ba2c49d8ece42ee3b314849c88d90df490a634d0fe589766668e1767a859176657b48d39ad90b2c58297d0445d7685b8459883ab3415a50922b31263a71885fa7aadac53317f1522e83aec3da0f0b9c8a3aecc521247673332c283d6c9ca830b86856d765f967391628acc51241cdf2dcb317685a0ec7919c2a1)
(br 38 (k 7 15 0x1612c258ce4589128a93a6ecc52122a629bab4b329cd0498a134d38466a9a47559bdb32b499986a4617660ac2214ab25563596842c59ab68fa4e9bb7115fbcab2b6ad2b09831d2168ad06724e5514dd2f4fd414f4acd36422a299ab6bb13a6ec5442ac6622c51d53612315c2a1) (br 31 (k 7 13 0x474616d58d1d53d13fa0a4270b148927284a4270c2c42531574ba4e531225ba2a4a346c540c53918a5d2263a9e8c51c51a66ac45996e5f8c70fe54b4c8f2dcdf8593142d1222e4d9128d4f469b350d37562146bf2dcdf34d8a0aa6292a315730d0f54d3853d1824496670a3427ac2c74b142d719ca8270b3576a1) (br 24 (k 6 14 0x30551534acc84328e22cd045d8ea448dd2762b31384acad29e8cd5151d1bb591a7a748d0d5a68228e40a6c891a644e5c5998f07146bf4f6722c4c54754d8482f972bb07a4e9bb15989c2a1) (br 17 (k 7 13 0x4c4bea83911418a907ada177b0e23e92a5c97e6ece498c8c58a425f9be98a2466b84ada1618d6b44d3f182bb9c90b13a2fd9a3e9ba9ece722177152c4c50bb9ca1298a9b332e6b0a0f5b1619ca830b868bb18e43c1c9b2fe4622b590de5f9be439022ace531449c2a1) (br 10 (k 7 13 0xb32a4ab2dcbf18e6d9be4796f0b21a8e91a2fd9abb0c7668aa5d8c245ac45d92254b1458961ac85cac4891724796f0b1ba60c5466a3a3a9128ae5672133589131d37662908ad98a85c7515374cd4f682505594c509a69c285) (br 80 (br 112 (k 1 1 0xc5) (k 7 15 0x1ba5dd45473146ec550b2e241d6f56d332fd629e8b719abf8a8ada670717c8eb04b35d91519ac141cb385ce44e8b72fc93aee2a0bfb8ac28ea82bece509565622c33928321858b72fd0962c34329368397e8da7e31d07162bf37e728493398c8c4deb21bb596544147545334a2a3a668a4a28fa6690f9f15446a06722c66289)) (k 6 10 0x322bdd842e56260ce41ba5cd6673515342133d236fa4f52fa6c846e8b1236bb8e890b0ab7a2eacaee9b312866992f22b5921799bd95966722244b122a989bb5922adeda4ba918dd9cd044699ae1)))))))))))))
(br 94
(br 199 (k 7 14 0x12f0b348e668aa7f5122a85a5f7118e599b6c15849ba7e375152cc9f48cb5a882891ac51f5792448eb2abeab2a1c8951b893742ec309107999825553f4f5378aa17210c12ccb72fd4e37cdb62a16e1099b7ca949d4e1448941d294e959655295c62b31) (br 213 (k 7 15 0xa712356d0762a7a5d93b0914d9ec845668f312464bd125d93b292a290a5291c5484a5290c2c98ac2a8a42be9c2314bb2dc9d94929e89332d74750d23df9332ed15176629a712183335153f51d230b75d9a6ee4250743d219793d4cc9d2ed29305318e923247454bd4750e1773) (br 220 (k 7 14 0x544234991947d50902b89c30908936d8248dc3292168ac84c2a0e29cdf2ee52a39298acc49e98a85a8a45ea22eeb228a9fd4481246e1305159484552350b525c96b510bf50b53915c4e1849073049ec56425448eccd4714e5dca446c566373) (br 227 (k 7 15 0x46d7143d0b0db609c269a1e8da7e8aca41947d50ae2275021072fd46599a6c52752270c249ba7a8aa172122a41d77310db6297685837577a29728ea17515c485b84c194850e448eaa685d45713861256d334bd0b51485a2b3d909291a71514e59aee6373) (br 185 (k 7 15 0x2dcc71221bb13a2972bba3a85d4485a5f712669fd8428cb35d9b6c10b95e442d84c2b88822e5614089d4891542c3169c599cd2350c24306bb8d34d57e6693a5697a1642e8a42d159ec842cd4e2ccdb62927425135d84db04b348d0785b8420e9d9988529c9d9485ca2475275714a62a56513484899a4a3d4d1d4bd7731) (k 7 15 0x9fa2a910dda2a7e8ad446db0418a4e9a451264651f5421725ad450222a4ea04c5b885197e69b149d48c248dae2a890784b84a89539e9378a92b4be172106fa26524e89ba4f5151c60a8e599438518397225075d9714a62b31))))))
(br 87
(br 206
(k 7 12 0x70a42a71212b30943d1da8ac470b1447672a6aba42517a8a7e44e1f2927290a625dcbf94c54a9ab689a469790f49e6e43d37a1c2c6567e8aaaa5353d84a8a426b249c45e52a9cfd3da890f7092713da6cfd2f90883aec4be7e91a872928694c566373)
(br 213
(br 199 (br 133 (k 4 5 0x4dcaccf49ba5e91d0543) (k 7 15 0x204c32fd5d1824bcc12ad793589b3f913c185f9356b4fd13b7ac44497e5c9675b18261d2f9ea26ada9c36f2e47a7e89889b6c3360d4f3314356c9ab5a7e89b1462923c2891d05394867a44a0e2868f44d7f1514127672a8a129f993878892fe2b29)) (k 6 14 0x4f54d143b898258ca49fa9aa2d84a1d649397b99a5648e7e2ef3345d3f50e53510cbccd6b2ed13a6a8a5bcd4ade86d367e8ba5f2117685b849196245e525da2b3114334e2a31d7b93a8b41))
(br 220
(br 185 (br 112 (k 4 7 0xbb42d7d5b485c3485b353d) (br 152 (k 4 7 0x27ebb29aaca468eccc5b90a5dca4a8aa715) (br 148 (k 4 6 0x9fa86a2d449fa86c12669ea7f61) (k 5 15 0xa6ab25ad44a8e4485a2b7127ab11772ec6927d2f44d0f4ad17a6aa6455519fa8a4567b21)))) (br 133 (k 4 7 0x11348c9eaeea9ccd2f11541da65b9873724743) (br 98 (k 3 6 0xe2b89430938521) (br 138 (k 5 10 0xee6fa9cc2a84b32e49ca62894f48b9530711abf) (k 7 15 0x475832425f85fcc50748cc1375623f889ce51270ccc97ae22fe66bca9c284dd2fd623f8d3385125986f98e8397f3353d6c8b99a8e89d204b184a4270cf46e9174fd0f4487d359093a8fe212df2ccbf31d4e2046fcc53b29)))))
(br 227
(br 185 (k 7 13 0x2bb9122b7114d99a16a294d9ec844572258ae290d6437515476be2d706516e2a69592674d4ad451133d90d445da16e10b7ab73f50d2349e2a48e169ed0441d762ecb1476665c5418acc431d17c38362796e5048f09ec109eb7a8cb71896f4548f09ec12dc9a2eeaaccd2f25f3f50d414f50b29) (k 7 15 0x1ec91ddda761c53a1d6741d2708b508a3538a341d7228d2144d36c722643acc1ecab4ae66518a363aa6b70c7226a72429d4a66665eb6859858a94d4fd5d454dd9eb6c2847d1de0e4488e4788f41d724d89b41d66d30a723e2a8592b4848962966c326663a1ebf))
(br 185
(br 148 (k 6 9 0x5bca1c54a92ecb7282478dd4758213d6f5196e312de8a91e13d825b9342ed0ecb9833baee44d8e8b96e85) (br 152 (k 5 8 0x246bb09d2ee9aaca468eccc2e50d556b2b8a8315) (br 112 (k 2 2 0x314bb) (br 160 (k 4 7 0x4544f64263af7270a72ee2aadcfd45) (br 168 (k 5 8 0x535454cca2b525cdc4a6d6437515476be2d7062d52750d45b89232d69b09) (br 144 (k 5 15 0x22b3f4ac0f6c19b68d0cc6927d2f5dcb7a6ccd0b171afa2ea9909a6cf545) (k 4 6 0xa6e84ae915ac9639126685a2b7127a5da1761)))))))
(br 148 (k 6 13 0x2d4c518a8121e5518a6b4c48ba865497761d6721dbe5989b5b9a626d3d6397e311466091721c8f5f94311aa3639a65dd8721d676f96e4d1365996e628b3699be31d7e85) (br 133 (k 5 11 0x49c29cb326927b592747aab3916691c24a9ab6a8a8297a7b2120e60a46599a6e127313) (k 7 14 0x224dd2fc58d53a8927bc8dd26cfec18b9374bfb7ac42dd425f883a84dd2fd6259d6c609714bc7f9e93dada9c98a42898cba7e89a848f26cdd2fd6244d1d4ad5323a89b6cb320ea9b1c44cf6c1aa66dafd4f330df5391e50846952a7284b32e45994f0a4dca8ce53144859d05094867a4fd2745c50966d337e0e5055150ca95fc549ea7e4dd3f49d0fa087b2dc9e8fadf34cbf909c2c5))))))))
(br 112 (k 4 9 0x6fa9cb72fc892ccd342c44a1691966bb) (br 132 (k 6 10 0xcd474ca9454febe2cd562ed15a6dec5354550ef7a71ba468dd3ab2a4f559516fa8e8bb29d15a69cc2cd7658a2b0d27ea6a6323) (k 7 12 0x27c8da6a5e316b33342c62d143a96d516faa6cf44fd2350cacc9e2a27f1549d45a391548e7a34d211a72785d045169a515d1c494dac91d5351720e8ea2e7323a85dec8ba7d23a0d44a69aa8ead236d4e51d51475764cd515a521588bb27cacaeab4ae2a0c359d634a0aa29d3762b31)))))))))
  · exact (br 95
(br 93
(k 7 15 0x11293204ab12634a1294b15310de49b4cd72524485b4852e16d3335d219893946d094ce468510e234752d49f5992e212af25cad284ab6686d25dae8f12e4ad1791a6259a8c2726d4ce3ec094625c89a1a93ab8b956539968b11f4cd23692d50892e5594e4a9ab9390d25c9525890b1b436925250d51cc54ce5a4a494c5d5e2b54d097469264b4ea3e90a58d247915b392e4a922e9c8fa2dca63ec1)
(br 98
(br 148 (k 5 9 0x28d0a5ea3e5ac6c84946b1a2eaf2ceb1a3695ab62bd830f18259a4627b6e48ebb33) (br 132 (k 5 9 0x47c5196e8dacc39aae4b9575192f57a370710a4b8bbab48557a3687d6c57851d5d634ba3723) (br 164 (k 6 12 0x11ba3a3e99b046096e8dacc8da668fa7b4d2365bd6c89c8c24c711ecb11f496a25822ccd725d235196e2924628d1239226ab8ce8f95e879238da4e49) (br 52 (k 2 3 0x18950501) (k 7 15 0x10f46d7111b211214b8e61425ed6d6f51d018d87319d279984accc895195e28c519e45255cb528d2d237334847219d570a33ca271b49caf24d645e8af4ec772f51abe8ad50851a4d3b27a1e99aa12f4f379)))))
(br 128
(br 145 (k 4 6 0x2731b4cc4e55f8da66cd12ed7) (br 89 (k 5 10 0x23cad2dca325a1d4b11ecb78f8b184a1ad32724e5892263e685b74ce1286b54db) (br 152 (k 5 9 0x4bd174ec2d86b2c6f2224e2284af2f52d43959a6b4c57572bcab29cb5487a66db) (br 166 (k 6 13 0x3030f47d1b097d28a257da162542beaab0921234ea47925e335555766686a363cd64556123cde499a3e8dae4699af29) (k 6 15 0x9354c579b64cd2f43d1746c6dc7cf64cc4e334bd1a8af2f4862a649a1c4519a5e96c71267632889d9ecbe24c42539b6b3ac6929be91a9e99a7b3694749d2f4cca3a670f45c99c6d135b)))))
(br 83
(k 6 12 0x13345c1c7b19caf28c9743ca3a528f91f25aa49278f95557dc666c1139424e61729ca13334584b6668bb192e5190987b5457a624ba0edb)
(br 88
(br 96 (k 5 10 0x38db57d1135d11f51d33a49529c9214e53338cb412e42d24429a68e3c9524cc9794c349ca52ad) (br 107 (k 4 8 0x10f46c949ed855dc8daee972669dc1d23) (br 109 (k 5 7 0x224b325c87a3c1b46525c7bada146993d5464f07) (br 85 (k 0 0 0x0) (k 7 15 0xa88792852d44e668b2d4968b393a369743c5692d2f4ad0d443988be2523ccc4da17a268da86a5a85354ad64d85448914852e25299ab499b54adadd66282a9c7cb1a371749d2f56c46a1b51273470f2aacce0ed3)))))
(br 143
(br 58 (k 5 7 0x3044a9e449524b94a42a4b96989749cb96a8a49732d60a5289) (br 53 (k 5 9 0x18c19d2f5e9aa46b4d232369187b2e4b728e9726da62dc5b26c9f9995e93) (br 48 (k 5 12 0x60ce54912e57ae46d99b094a42f284a52ad254a92e5a62b59a29298b5a54a3529609aa89) (br 43 (k 6 11 0x9ea52971cc98a0e4bb4c698e73311eaf10959926126973348569ac63988f2145ccb5095786aacc7b26cad27e363366689) (br 38 (k 5 9 0x46c83a9ad3292af4a434d5a6a9824bcd56690a234ad214c154a5289) (br 33 (k 5 11 0x5453d4a425c9526c3792ab32a4b9698a92b59a15a949528d24d8212eb31ec9b2e5aa89) (k 7 15 0x1092e49ca133d26624c9f1ec85254bc88d84ab446aa4b96989315a694bc598e249a359a166999cc79166368e64d8b6489269715acd6a8af25c9b27cad2e4a960a24b1a728dca4848cdbc909c69399e8d336cc144a5239)))))))
(br 73 (br 153 (k 7 15 0x2857d4b4908d52d6121c8925450934a929c9345c8d328e0e1cca384a1e63051d5d3b5ce0e91a4219b578d8b9868a3dcd8f87a5a7929a565494e55183859ab4b58493187d542ce8e3b856b05ae43c4c6ba7329) (k 3 4 0x2925ec6d0f)) (k 4 9 0x16725d4546d825cd244bcad25e8f69af53b))))))))
(br 107
(br 94
(k 7 15 0x12b2925c8bba69b44f4ad36aab5b2363b8a63152956890ab4673548f9e93643d474ed134b51bc28c55fe9a1be6a91c6a9867e970ad99a8a9093387a3680cc4968bb44eae44dbe9fa664f63723252ccaf290ab2348f22c929484fa36d213887da4b042d49148533588df62a1707)
(br 157 (k 6 11 0x10142c9992d85a5280ae49994e435459483a963575bd634ce16c11139fadeb19469990144dbec521a25f3383a2e6fadc5a96ed3) (br 150 (k 7 15 0x48cc12c24da56bb2869329c9fa5ea6a473324648d4da8b14a694d99dbca4ab28ba9a6154d8dd1c97a8615b592e5494e49ce858229258a72c1c285ca5cdf314f6137571fd8758cdf4ce466985cb1551a6c2c59f12d49729c9b70116337d33919a6525214067f3d) (br 164 (k 6 12 0x86d548d5045067ebbab6a69436116162a16770ef85182aea9a91cac5896f070b762962549aa699773d) (br 171 (br 59 (k 5 10 0x97184854c89328c51aacb584923536b2c534ca6a62b718ac1) (br 80 (k 3 7 0x4b956c534cb72ecb9) (br 52 (k 4 6 0x49a6c5d9095898aad18a5ac1d3d) (k 7 15 0x10d5353d0ad2a5766995d5c96e62ee4a193f91e049ee742a4c1328a93060e4d85cab284ac58d3155a850f22891aaa98d536829e96a3128e998d3858672a57680855946c534c9f952bb20eb92dd263f058a7284952934d8a956a0e9e9343293683a7a5b)))) (k 4 8 0x5da6a6acf54d29a4d18a6996e5dab48d))))))
(br 109
(br 105 (k 7 15 0x28c47a5c54ab294ab458a6c498b198897d35854492922f474cd2144e7e24eb683ae49f2523aa1658ad44fd2e2029756889554974fd5e5e91e4ab3423d07137a2a4e90a6689186168fa829f91f4cd2927cdf3f8909469711f839fca958896b270b4cd3b27699c251f4fe02b3) (br 102 (k 7 13 0x217071469f92eaf2a4bd1122253d4051f57ab456a545895a8092aab089d1d5b4f533589332bc57c9e1612e438f647c250b80a3eb309724d661829fa0ea358942569071273b9269721d56c50954bb0e3f8a35ed45277214e52d6f8b35789ea2e83a8d454867e8f8932cd439393f2ce66a7) (br 96 (k 6 12 0x10f485134a4518fa4cd362255a0975797b2728c57ccd670b17a268bd4d8b2868bd26d1219496a1ab34792a4e4894a55ab10b393a1e51893d6579525294b8b925289acdbec513344cb3ab85eace4f1f) (br 92 (k 5 8 0x50b7c9915653a143691259a0ea314e4d8891b55e5196683af539) (br 90 (k 5 10 0x28c71166df097585274c8d22b70b45eb249e1294a3ec5) (k 7 15 0x2b294abca31219f95e15adf58d2722c792be8a41d455188928d3199a9c20eb1518a31c54ea110f4b8854cd1283a6c23cad4b8f229d46b3095599365094e0ee4da0ea727c96932b32ac55936bd13244a52ad4b8ab12ea741d0a26f0f55c87a434d3664a9123da424a62f3f21286a16b32ae85aa29093d9fc1d46c5))))))
(br 105
(br 89
(br 93 (k 5 9 0x5093e57ace5713e8fcdc4795e4fc9c284af4c899478bd6aa5c3497a2a55e87) (br 128 (k 6 13 0x5797b3755d532774749d3326ea2a7296aa655d2d4e6763548f93a670b4fc2677329b81509335ea5b1b26e5667657a5b0d129588f22b59b1f) (br 88 (k 7 12 0x2830d3346691a8695b6745b9feae2343dd5f0251d3f46ee67721290a1a25c9f136173b10944e8ead9854fd07255139ea164fe66a109128d2142d2e2453e28c7143af485a668da7e27b5789cb40dd551e5134b981554795b8734cd914fa531f) (br 133 (br 58 (k 5 7 0x953544ba8c3ba642aae64ba8faf12a6a9335b1428f97b07) (br 48 (k 3 5 0x157245214cc4393e7f) (k 6 15 0xb94f4a4aa22464e99933d1a422f6121ec9f8f85c9a4af37a252913e5e9323917a3f90c4793e13ccd3f9344690e4f85511f472b55d14257a5d1257))) (k 6 15 0xbd1aa3894219a39af46916d1e25cde3b9323d8995793e2264a8f24896a5099a8d17250adc9f3f8b905d1c5072bd7a3d9325097254a24eb1f)))))
(br 77
(k 7 14 0x13d4a4a3a6e8baed013261fcb12f4bb2f82faec4e2c46a55d1717a6d21cc49e8874de024de668f9ec1b50d6157223c855ea2494a3e5e9215da5c5c95a57890aed1f404935e91f08d36aed6b4d266a8858ad5419e8b12e4892f63f07)
(br 92 (k 7 12 0x24c5d9274d17c28e9a4b70a8929a3f9852b6ad2264251a5c2ec932a495b991f404bb25ab14a55a4a6c21298b916b12eca62432d5547944cc4a39474de669491b43d1780cfc4e61644921225674be3e4345d15ebd0ca41ab56307) (br 74 (k 5 9 0x1514a50b404612c45692ea68b183adc890932255acd) (br 71 (k 6 11 0x40529126669ec5f13e4c9525195e5da244a5011d57a2846f5d9294056e9711280a533120294cfc49a1707) (br 68 (k 5 9 0x972bca912e4995ead13e6f848a8a90a5c58a7caf56af44c90a25c671bcdf11aaf24d5abb) (br 65 (k 5 9 0xb1569ec5f0ee4a49ca8a90d6ca356a5c4a55b3103ca856249a1707) (br 62 (k 3 5 0xa94c47b17aa4cfd07) (br 59 (k 5 10 0x85a3e80af45eab4af1092b57ab1080ab52e439465495e5eb34a6a0eb7) (k 7 13 0x4c42f6b6972e74d2669bcfc2c52f28e629f8bc588975da16412625352e9feec98a7e3d8bd17a530ca414be5c2a66217a29d6d2e5469a272b12ee7f613665794d334f62bd2e8b8bb44e7f3d05ea1a9711766abcb758a162d5270715e4f89310cbb1469a24c8dadc90af4a9aecaca0234a534d4b85da6e971b67e16b394a4a99891f42c5eac60ead))))))))))
(br 111
(br 106
(k 6 13 0x10943507087a72a7668a49669ca9d5789a5f3316a5ba373d2a28d9464c4c187853aaf33898bd2de12b121a5ca12426ae2de77012462249741cc1539370b11342d1b1a65a2b4b349884ab57abb)
(br 102
(k 7 14 0xbca9c292aca9cad99985510a395e8d166609ed4e8914ea0cf424566358ee38951478bfacc931eca32bd1215184913b35fc9e9ecaf5091b4cd3d56ac42e85a22849956b3142b12dc518fea708950ab6122e6b32dd2d8da1f01057a5d4d41cc15385891aa728d123048d4a822b5a1697a4d1e51350c2c41d621eca30a4934fc491a449c254957883c25495384ae128da0e89a347b08949a9296ac5664256ec5)
(br 94
(k 6 10 0x12124287a0ea71294ce2683acc5195e28d2ead91216e5dc251b44e464d51b9f83cc2513598a71e484a8c9eace0ec5)
(br 93
(k 5 10 0x172a4a52bb9b456d6c93a6ead95bbba7e8948c49acc13e424992d24cf2359628da26c1)
(br 92
(k 5 8 0x2bd0b4a49d8755f54d968b129d0a42d0d41d5e4ac9b41d42c5)
(br 91 (k 4 9 0xa72c45cd2d8da1e34a9294a12c5) (br 98 (br 148 (k 3 6 0x10942d335149ed253b) (br 132 (k 5 8 0x5390157cfc4f95f0714e41d6c5795aadc8c2c4a34687abe890a34adaa8f2b3) (br 60 (k 4 7 0x4990a50a5aa72761deae96acc89) (br 52 (k 2 3 0x14950501) (br 68 (k 4 6 0x2b449acc41cb31b890c2d51aaa7eaf) (k 6 15 0x44c4ba5a6089357a921dc534ad0641d3f4d92341d3f51913598af4b45996349d488744ca32cf3241d23524b3c496428d492ccb2391815555e5092b4f69379)))))) (k 5 9 0x3ca265dd532932f53cccaea5a5395aadaa2b107d4354e4a8892a55b0b15f29))))))))
(br 106 (br 83 (k 5 9 0x2da7260c2d1744c2b59a9ea271f089a258526d3d8f89b4913351512bd) (br 92 (k 5 8 0xa890b44cb72d23651962b3933859233062693139899624ce5f1f) (br 86 (k 6 12 0x8fee4368c447d124d272690891b63f8113d9caf2ac952448622a489268d35704ba4d12268d32d152bd) (k 7 15 0x4692e11a4cacd0e4f96e650873296e590ca6b0934d8d70d25a5e8d2a4a1271292424795e9f45b8de4392e25d668302dd24831b52e21d32549464d8b324ca34f8693fa248491f4b6c20da3f994b55070a4250b47ee623f2715c5e47d274dca655d1f44e7a436562272d4f5454249ecfd368f)))) (br 102 (br 89 (k 6 15 0x8d1f4890a498ac14486d1f4795e9269ea5c7f21c4051a60abc1bd1260a9ca12569e912a31264795e2250ead) (k 7 14 0x10ea32dc5babc66539565094b9413698225d12ad0da44a3c9fab645e464dd174493f48d5e28d4142c572264b08945d32631a4299bcd6b2a9aac451a4c51af52ea10991425791e389468d22c47af51228c8322c631bcbd2ad2e22582a7)) (br 96 (k 7 15 0x2672d6055716d17214bd18a5c95a398c629d1b2de6617b174fd2b56c59c7d0b2792d2f4f32111f4cd59909ac3c89e4ce3e5252986cbc2ccad2b8aba7e8f3389b2a4c52b62e18b174f8499fc9fa725b273214b8bd25b2f53c4c4e48596c4d969265ea8c4352e9588d4d85ea6d0d4789726d122252911294a5d5ab1) (k 7 15 0x12144c349421e50b6b0891fd335710b2f13e5395e4923e498894297449d2e25caf9f96653029a5cb348d2b22532710854b8da224971b67e670974994225c9f42c6c24c874494e142992c289425294b84696a8726c97265664a4daad09f4b9124b5572f5664dc979182d55e7e8ba8ca491f49d1727d2f4b8adad93d4bcad4ae46b7)))))))))
  · exact (br 144
(br 94
(br 172
(br 138 (k 5 12 0xb1468b150afab4ced5530c34d895a6775314d6266749544aaad331) (br 128 (k 6 12 0x13755d1b4bd2b5a53b25e95a369da674d132509725aacc6999a63a3634cc749d355690a892669ba76c11b64497331) (k 6 15 0x4dd351795098258aa2bb4ec4bd4909137d1283a8483ae450b4ab48bf41f3ab6c26b6c5166488ad1748f37c8524499449135c846c1d6260883984c1168b1304b944d5e2a2a12e66333)))
(br 154
(br 92 (k 6 13 0x4ed3f5344495a1b68794c42a24bf2b42a225612fcad00d54606aa6fdf425da6429276d9aec09be651be8f93e99a167912e669be938df2cd3ea1) (k 7 12 0xadb49a4cd07d262c08b1669a449b4a841a542911312eccd4795a244cd4c57958a241f4cd9eaf2336a26289158a642ecb19e844d6d8abc927334bb9989fa639d3354da893b4cd2f3634d85c245454dc489f966992a6b127e9120612bc8b353492212d32fcc336da95e4d211ed32ecbf30c7131c992151301))
(br 190
(br 92 (k 4 10 0xa4aa70b4b53b4dd3f0d656ccc93c049ba7715) (br 132 (k 5 10 0x2748593342da62b4d342d8e6fa2453533011129fa4437cd228cdf289014ca844d8bf28692b1) (k 6 15 0x304b10d2489b6479be536021369158e24488fa4fd4d4f4d36908f98eb0b4cdb44b6a8a89da9b898096d245626096d24545bc8b7306d2990d24c88f37d121a45126533608a12456349)))
(br 196 (k 6 12 0x2a369262314df23cad50a24adaa2a2a64a888f44af24cc04a2c2419a8f2646dab4df448892dc99a88cd9e98a0d34790a89122998089ea845089b012b6134d) (br 202 (k 6 13 0x1016a450b4225b69665321af534bcc340ae4d09329694260d2480aa22e4a1b6901b089fc070309262ceada85a5a9dad2225628092d4ed4528aa8a77995a5325453b5ca1371) (br 208 (k 5 10 0x13d5150126569424b927aa2c2ca2cec569696056d8484491a48c2499808c327d734d) (br 214 (k 6 13 0x18a8aa85011314fee2c0aea4dd3bccae4cc9a45c962609e450a025ca2496a77a92c299a6296a7a8593d9dde4c0b32b0ae309) (br 220 (k 6 12 0x5ca1298e750b4b55f514bccf450982a2b523ca62454d2b3ac0decce8c5bd2a2c09746fa7d72a4846c04b928599606134d) (br 184 (k 7 14 0x8a98a97a850119166b0298da41a7696693dc0a8a98a2460912589e4449824893b4c5623cea448a8a8aa62609c5695b567491335324b55f44de425ccd37ea685abea68ccd54655e5693346c581e68c530db16078a4ef4b2d44896d450b239551be66da52d5e4ba37cd74f8b4d3537d3ae41e69a5a885e74a8d3531b4b2309) (k 7 12 0x404c1037a844dae4c1b4a9266581849a4455515cb5217369226026096967599606128113dc0aa222fa5305bdb4981a489ea5aa8ad2b6a844ec24c1cc85b70eaae6430ede2e46f49a2f695273a3153d524c14072299))))))))))
(br 88
(br 154
(br 143 (k 5 12 0x4693a244b9ad89cdb6d29eb4cbb30c2b48db6a725cb1cc525e22e28a26b6bba0e59b34b6b3b31) (br 157 (k 5 10 0x10b605130a1694b53c8db35f2e89d6c54e2656703692033f2b331) (br 192 (k 4 4 0x55cabcf55925eb1a270b) (br 171 (k 6 12 0x2724496a84a37332d2acb149ca12b4ab2a0aa687a5f0b2724e95abec044eab3510cdb49175b509337533d) (br 206 (k 3 7 0xb99436d5f45d2753d) (br 87 (k 5 11 0x274cd4f4aca726d71c8922ee3913692033f1268b97f074c4a8a72a0ab3ab) (k 6 15 0x2d2acaa6a0ab48b9568d4f49d0522891ab4b34a0aa29e8732259a4693aa12f25c4758495554d51ac934136dabe8ba4ea7a45d9a5b15a66a7a6f9b65f9866919a6f94156542771be4f9095654285)))))))
(br 184
(br 190
(k 6 11 0x27eb942499a029d9398f9595b542ad2029d93b1463e5d1532e5339caaaa0c34a08b99ca74dcaf2accb53d)
(br 58 (k 6 14 0x5f9329ca8495314b94245793950a830d6345d282a985dae46924531b4899d46b32d0a1426da544914c73ac6a753d) (br 46 (br 158 (k 0 0 0x0) (br 150 (k 3 4 0xa0c7d0b28351) (k 6 15 0x6349d6752f435334c41454166b5a34aaaa83ad5694186d5cd298e62b9aceb1a4e99a28ad2456825acec0caa0ae4c56693a5aabc5055b1f))) (br 202 (k 6 15 0xa11342e53954542a0aaa555415479a7348ab6b34565515559b9d6345658950a82aac34bcad298a0250ab227d7b5c9128689a225894a82d1344566cb44c85a9d) (br 214 (br 22 (k 6 15 0x9dcc58d4353d4b42850d3352d2d676aaa6ea8d65891614ed554b59a48b02434cd4b6b29913f96a7662b1a6695a86ae42e4af47f4a0f6ad50a822696a694a1504b58699a9ece4aa96b09) (k 5 14 0x15a65314291e5415544d6758d18b0d4f44fd3b4e542a0a12cd2b266b132d)) (k 4 6 0x5058109be96db5733b1f282abab32d))))))
(br 190
(k 6 14 0xd31ae991d485aac8fa2b954ec9d863994c0926b9a76a4a249518ea1468ba2770b404a0c561a55d7313389ced5a5053b4de5b59)
(br 196
(k 6 11 0xaddb450e0491334335326932b6922a8faa73927a8699b4913351045508a2b4a8252551504b5869495050d46866ced535a541b6850b4ab4ced81569335465b59)
(br 202
(br 172 (br 150 (k 3 4 0x5fa575120f0b) (br 134 (k 4 4 0x4c5552770b27687a4f15) (k 5 15 0x13750573226b5cec9caf757202a893457d5599a3693a56c0a5eb98c15a6769ba82a8a92cd))) (k 5 8 0x615070aa66b049c9729699b1f139c0b1aa9ad2bac5551))
(br 208 (k 6 13 0x96b6a9eb1b4115556a1a19a38a645693e86ae456a1b39a08ad4f4f25aa5a84eb4b6a725c941435494b6b27519a9c8bd96b6d67449d6f9dc3462b3549302a8cb6b28d) (br 214 (k 7 13 0x2db072ccc14fc428eab685d4352b6695a96ae4c2aeab6957c0b92992aac2aea47d55b6ce48b933b9b3a4deae1948d504b59d8652128d269374e49ca76a122b415559a4dd3122a98cee1a2675728298dcc0f260e6d011174a4682d11542a0ced5a6065b59) (br 220 (k 6 14 0x22aa8b350d4b53d1d4455512eeeac2a5a43551674ad4b4bb5909ca6ea8b0a84a62e2b3aaac34cd4b6b28d) (br 226 (k 5 10 0x334912dac09a47923e96ae5c91565c8f3a927b492db3915786937b6957ce98196a9359) (br 232 (k 5 9 0x2d2cd434b54b42d53126339b6a1a96a349699d6051a4511a2691586a5a75) (k 7 15 0x34ad8b936d6a4b9435390d2a4a1ad49496691f4b572335759c974429a5725c15e5b1508a18689a2a30dcea922179d6f5b56965a33a28aaaa0b34a0b3b0d2d4a8cb4bb5921a9699a4b6b24e549244b9142869a596d64ea452da6696d244cd4c96d3367213b264e655e72bd96a84db44ed494e73acd30ad8b52a0aab0d2aa5473ac0cb6b28d)))))))))))
(br 160
(br 92 (k 7 15 0xabbd92d618c536cc3869152767224d3e2d05a6561a284934f8e46190b456f6de8579b4ad2753e4555186d348fa2b7d0abbd8b72661a9c93e4513aa8a3e628838fa66b15025d2a221bad5357d8a9074ac654e9a45f98e618c334cd74c9d41d63e628ad85aa335) (k 6 11 0x4b6f2ac8db27d42790bb315834911547d8339046c551f5458269174629a69a93a751ae6da2a2b48d4fc7b4558a36d9a142391ae752f2c8ab68fa92c52faa699b156093a99))
(br 154
(br 92 (k 7 14 0x41c9962db4619325fd345790aad0caaa96a9d15622942cd08169418a0240c7d3b14afa328932bc31461a6a056a3c9742dcbb30cd7335326905db14d734cbf50a72448db264ab30d6a634f2214ba27f7d3e8c335d3a75) (k 7 13 0x4993dc090a5793f9da645d9a4791d48107562a446f98e499b61ae5dcf53218e6d912992355a1134d4f42c9128d204c0b2ab6ab2a68bb46a658a15e991a43491a9caac9166a8444932468db2ecc337c6396e559866da6481568246b69faf2990a14695a2e8eb0915b592b2d4d358b01))
(br 184
(k 7 12 0x2669da736d2d4c51741e55528445d6901beab49ba770d0db50aaacd2769b9334dea32d18e559b66b8b6a8aad4f50d628db668db30d7218a8ad650d66466da5824349dd6450b4a96e260236cd7336134d)
(br 190
(k 5 9 0x109274a1524a4b04569425c8acab4b969959454b9618b930cb56d9ae2b30129c30eb3152ed8299)
(br 196 (k 6 11 0x335334d09d4249931569a6c0419a62b6c9f44a92848db35c2342da6b14535b65db34a6ad53234a8416a669ae6d96ea14c84cab61281) (br 76 (br 202 (k 6 9 0x545374e46d22acd22b0d112a8cb454501455722dcbb35cd35093a4049d2e45659946a858a23e8ab6cb730d9b4d) (br 208 (k 5 9 0x2aa5aa1a66a5bad18280a34969d466a925258223e9d8f4652d572425914b6034d) (br 214 (k 6 11 0x22b815459d5545465a24d175bcb0b1ac0cb5424ed839914246aaa5a99a4f772a8b330926e5e515ab856a9a66d14aaccee64dd15c0899a2ac72dcc134ccd35e76605795465b59) (br 220 (k 6 11 0xc5454b9174cd2b52d15a46ab234a8a66886b147539aceb1b51275155c8acd4486b151560981544508a25a93b8556612285596756154509646034d) (br 166 (k 7 15 0x5a9b66b98a55104692b74515a55b3462a664bea28ad654918e6babe42c93cbd536d8d736d564f92b47d494b586b9112225c158585664723ab1a2350d62a2ac134ac2b3aaac045084eb1cbb34cd75a8c335d5a544a11448d5559b09) (k 6 10 0x435494b418280ceeda3161a3065a8d0c530cd75a61a2036d314fa2d51a515c55b5bd69599969d486a5a8aa025d)))))) (k 6 11 0x3149da5a244cd4c5590a6922aac3a5a4f98759448acb7cc334b042b2c8b14cd2c8d20ab20d8e6999a314836dd6512a1186112a16696b09)))))))))
(br 128
(br 94
(br 148
(k 6 12 0x2d2d35ecaf2ecc75bc5eed263d742d76f2d75da3a5e11b4d95c3c449669d98291a173306b9a697224b33068e988d7a18d32ce7b1b0ca25c656da5e5dd2f1eb225a91b3f)
(br 172
(br 132 (k 7 13 0xcd0b55994ecc8c2d5214ad0c2368c728c8f2eefa1468d1974ac896a9911e5ac8fb491a5aa4425c6d2251a288a9a6caf12eb7b496a8114650d3db589a479761695eb10bf2c4a36998a6b9b66685a18cbb2dcad334c2a1) (k 7 15 0x50d3d29aa3aa6abccc6d9af3b0732d542489622dd82284812c4d23049218cb123cb9d55322aa471749f5c92750c8d1829b1264c95a428854d55747b4d130f2872326a5b931698ab9a7434f53b8a8d34c4c193c5c49e8e95a9a988d7a18d32dc5b9a74349e7b1b))
(br 154
(br 132 (k 7 15 0xa8abaa1ddcabaa2aecc497d3523041175755fb22439316d8b9d5d5b4cd27978972cd4d9e98cc095a5b9aa4d29aad8c749e6229ad526485448c74ce47971336d9ae535a68f0a16d9664f5af3f18e99946bb) (k 6 10 0xc747cb34c45e6ee18f77448b95e69a2e66254c3d231669189125eb944953331124c48954899bc8a15ca473f))
(br 166 (k 7 13 0x31497a7a66a4459efe8ba84c10d530cd35f90b1744748d9a5553fb390b0add691c5d6da5eb90a72851b214c1668cd348cd4bcbf6a52298861b4d2f42c6aa6d728912f5caf29911268481164692ceb9246d22244d913691e8892889922491be8732b4b095a891b651a6497a451a35cdb3354309) (br 66 (k 0 0 0x0) (br 190 (k 6 13 0x286b3d4d57133a9895e05715e4c1a386d8dd6b18e765d56736e875d2776d2a697ad68b9793068e4ce7761312349526056db495384cf46049b224bfccb22b0981c4af355) (br 184 (br 92 (k 5 7 0x48c98a7f2d2629f944449365fac35519a5565a57ebb6913ea1) (br 132 (k 4 6 0x91912651524496298ad46751256aba5756369) (br 76 (k 4 6 0x51cb4b52db890dbb6b2a10703992db79) (k 7 15 0x2ae51a1f2d644b5262c099a304812847d33a96cc4cd349752fd2f4b555306c097f5d4f4522b4c11cda4454c15492425c6120475969821e9425ae6498b021465aa5d3113196c555389262c89425ade4605316d8d366898c3d1547daa3344d9a4e235636568cd608c12b55289)))) (k 6 14 0x32297e766369585515b57908d409724896958c24a8ac2992669d93119a5fd456144af2204b1848a3244a15c9320d2892667b89034d456145531c4af2237552857284eb49889b49d2b4cd314f713a1))))))))
(br 150
(br 88 (k 7 13 0x4c5816545cada9895758682d08a3a77571674feaeb6d04b6d8d55cade41569d97475b8b42216a1d4d3b4fd41282b6d5d55cada45a59acaadb390b9b08cd0a24c9744c973ad1142db8e24caa765e6e37d) (br 90 (k 0 0 0x0) (k 7 15 0x2ed1521ef2c4d9c5cb12db1af2f0cd30cc51686da464fae4491669a5f45c8b54d4bd3d4c899228a6ae4454e4629429c97297a7a99288b9172992a45fb34ba1145d2d34d0c56da7a99348c7314993ad044c552489325099a628cd2b434b046da5e992269a8d)))
(br 143
(br 148 (k 5 9 0xd316ebf1a65dac4c12dec328ac70d3a3a9a98a831b28e5a5a660ce434e72db) (br 154 (k 5 7 0xb91e45da645dde4a9322c1aeab3c9c99a76226b64b8bf30e4739) (br 106 (br 151 (k 1 1 0x133) (br 109 (k 4 6 0x10b2722668ad3272c72fabbae2a6a7733) (k 7 15 0xda9da6622509534a6e8722bf1762dcd32ed2a2e4822ecc7278b32e4ba31cd62b48928ea0dcd613c91556cc72ed624e4bb4394149d3b5fd9ca2b1251d0e514c64e5458b8d39d9895e591a68b9a0b34518bf264b12e4b56994e13e20c994bb4d6646d274cd5f34d6e24ebf334a3a8d8783))) (k 6 8 0x36c6da5e59cdb4be9a991b6624894269a8d2d45868e98a5e9b8db9d869ce4bed5cc899b1b22a98c9e82b1))))
(br 157
(br 111 (k 6 12 0x534d54cc60ce46a9829aa83270d52e5a65596e355892cc8d4fd715359a4fd6962c2413dacaba79505554fd625051aa698d55c6d2ba9e9e4371b69e98c4d4fdab15) (br 109 (k 6 11 0xc5059d645d1c562cd2645f8cd5cb54ab8b1b888da685f972d350daa55e83150afb1909aba72a288d34cc55352999c3458d469cad2aba8a3167f17) (k 7 14 0x28f3355c972bd270b749d359992755ebed51aacd1525a88aa7e972fc9f27a1e533ac9339493f9aa1498a668aa7ea35889fac5321673951497425175a54d4c446a82a6c556e132b32dcb91665ba1c952668a90dacac45997367161598a124d5a2456ecd22a8bcf44cd6757e128aa2ebf6ab4c8a858c550bab8aca9b15265a6a28d52c44a4d3c1a5f0d42e662c269d9d2f26e7ed7)))
(br 171
(br 106
(br 80 (k 6 14 0x13d16a5ecb548d0dac9e486a46692fe9886d9ec614c6b2890998dc999ac86b4eb3b9087ac8b28be6421f2ac196d4f6bed0923456faa09418ba6b392b29196a9cde45896a609b66ba641b6bf868fab9) (br 52 (k 5 9 0x449826f922630f21ea1c752aa3ca64265662cca35f8b3618bf28d822c4913056e77) (br 45 (k 5 12 0x4cacc9516260ab29cb5c84a72bf0d357eb22c6faa095fca889b88892e69a35cdb4393f3a93293) (br 38 (k 5 6 0xad13a56936890ea8b88f57d26b11593c9125b672c1) (br 31 (k 6 12 0x890dc631464692e4c92a6b936791124c9a68f1664dd553f0cd64469d653daf95fc185cd7ee22e26da837923d5f318b9a68b93a93293) (br 24 (k 5 7 0x109164c122444983392be369b75915f23d454386bd7d45318ea93) (br 17 (k 6 11 0x226bebca8a87112a298c9917ecb86e9f9d431a7e10e8b9e4609326324f6b1664d97f551366bcff72224c126702304991324aa273a77) (k 7 14 0x875c54d2648d09b3cb22beaaaa08ca21c995a91bb910e9aa825b6e2a683cee533d52d2aca722c98210eb3254bf4486149d154c9594e50916a59a24599ae99c084cb026322e6646125517c09e4a690e4c86f9722e4ca3c6f9af3fea9dc468db4d8a298c755fa7a5a4609623ad64991324aa24ef9d2bea693628d0e16a2e2cd324d541173711735f15a5cd342d2652615))))))))
(br 88 (br 154 (k 5 10 0x2e41a731438a24fd323a85fa746d2b6e30916691a63592469fa2f39) (br 184 (k 6 14 0x1696454121a2e4a2564b9169598b9325d33ab69598693b9526ea1a837d1d456569ca85a144ba3a9342e61a1757d1d44dae93a6696cb4a82506fa8b89fa8317264ba3a9a46697eaf2f2a1) (br 190 (k 4 6 0x21c9910eaf9324797759) (k 7 15 0x86de5694e4bda1aae8a3d757b61498a1cceb4b8328ea0c5c994688d0851e51b5d4f4ea16b5d5d53d67462c5c869d4992ed645c8a29c932266b2212c0d651a0ba46a1b593aee4aea822ba4cadb594689eaba4e51b593ae848bab69797bc69152861a12f3055b6d2728d1759d436b395)))) (k 7 11 0x2e4c511eb727a3166a17341a6995535b6811b61b6a94e559a095936c5922509a6a341dc852bd8e609ae6989cae428572c735c56b14a9305b6992b2578b244a12534692bd3208f2ecafaca66fa536e223571534752e49e95e99a084c9023495f0945d0f4e66ac3)))
(br 87
(br 192 (k 6 11 0x34cdf212c50b2bca12316528d0c546cd419b594fc9dca91a4e53dbe93f43e524fd3148e6ab10b142da6619824f49d2c58e99) (br 206 (k 6 11 0xbb19a5548a3a91abeac42a4b9b99124da5623d7e9ecd44251a4cd34314a930481b49622e4c1644a2304b1aa8c337d1b29) (br 213 (k 6 13 0x595e4bb5ad3f4249fd04699b69f97735186699b7292649eafab597694a6a2ee7ea0ac4434cd656b2be88f5ae825051a42541a68d323e6a31d324e50f94863b6e7f8f) (br 220 (k 6 9 0x5c9534118f351524091b292869ea7e236825f4cdb8ac46996e618b0d553f63a64224c12a51a2048da08a92ec8d949554fcbb4c95b5553f5056373) (br 227 (k 7 14 0xadacea8aab4162421d622c72a2c4eb595f49ba828d11b4d27e479bf351a65b956609b65f98f29156349665b9b660986992122a4b9a08db1d66a1a42d1146094461a048d948bea6ab5a53432533d4fd41588b72ecc118edb30d3373) (br 234 (k 6 9 0x4a48a81535352f2536b29c952a0a528d19a2b2cd2748a5651a2753d9aac46996e5d9862c5295558e99) (k 7 14 0x5c845549ad348eb412838908745d6221ab6ac72a2c4eb595f4a0a344fd794251b4d18e6fcd42c5a65b956609b65f98f291a65a96e63986991024257d665791154269b592a51a27ea2a048da086d9a46196e608b46091460972512048d948aeaaab5afa9aa534319b3d26b3f505622dcbb142c730d3373)))))))
(br 185
(br 66
(k 6 14 0x69304792646391a5b9b64cd0414279a389ac0ad6aa976a9a7a5a4a1a0ac45f9be2e4bf6d98f350c55f9824cdb729)
(br 59
(k 6 13 0xb12fcc1334d529cb72acb31622c59a609aadf1466f9a6db0d593946c30b72a51a31e6a4c8a1d65694bd3351d314d493d053f588795e460a656936daaa1)
(br 52 (k 6 10 0x25c9f2dcab2cc5d8de4f92ec310e4f92edb182629664bb7c60986669aa4b9b6bf13e599565b8cd314c16f8975d94117e9745db6a1) (br 45 (k 6 12 0xc3334db46c6d99adf12958b045ba8e3394e438d32febe57f1625cda6db54619b669a649a93e468db4c8acd1d3f19b3d5f4b4d05355893357d791e45f9b6b9265aaa1) (br 38 (k 6 11 0x51eb22b66ab11d42266a8d16949d634153461ca42256960962d511a17666d6571505620dbacb32891b6790cd3cde499da5aaa1) (br 31 (k 7 12 0x25cb73044cd5f2e5aabf3345b9766098adf1624c96ed30e65197669b0c879466f9a629e66db0c734cdb4c8db9a8ea468a1d65535a53f4f57d362b4a1b414d562224db1595e4f29fccc6397269a65aaa1) (br 24 (k 6 11 0x2344f6b29aa82b1069b475f4ccdbac83197e89c48cd5cb5446a829485bd7c8da7f1717e874a5620b3afb42c58da6da1c95a8a2febe631d5aa93) (br 17 (k 7 14 0x50535535292528d26431932d51aa6097e5b8b1668d528cbb618b7698d36d8b1504a94d5bfb90df9a8871d4996a93d51d552ed6230cdb94e74549435552f4c53551d6257cdb6a8d3304c336d33810db40941468c7304d336d3228619b59a3a7aa0a6a7913d505353ceb497a7a98a6b815acbb5886d98d6b4fc6da2eaf9e4669b6b9265aaa1) (br 80 (k 6 12 0x1033511254a828d18e609a66da6421b59a183cb03595ae8e9fa7abe95949d156c569a088d9aac499abe57d3336eb20d331a7f3327edb3135f448bf36d722cca72c4b5304b936d32d5) (k 7 15 0x13d5054d4d5292528d2642e4c63ca7e4cb544c8ad2e4a91d48da089e975a1625952357d2d3415893f9a85b98c5c9b6871727510e53a65aa2a4bb94ee44c855932c4975ad6548d5f56236cdf9a8871e46da9ab91d4996a8c336e539d1475653d5f5624fe6a36e524c8afa1cdb265ab81))))))))))
(k 7 15 0x22b595e509342be8a25155fb88bf5f4d220d8b36cb7d7eb2cc85949d59c4879566f257d179c972d513f2e5396acd436d5a3551a36d3536a6449eb2ad893a1f599ba5e5656da3a7e9e959b8a625666ab1))))))))
(br 132
(br 88
(br 80
(br 142 (k 6 13 0x75ca8a3c188d1e53241d855a6bed32f48f2ec598892cc975db3483a4699897ab97ad71565eb6c48cb32ec794ca0e57c875b97ec7) (br 154 (br 152 (k 3 5 0x2aea9a7f4718f51) (k 6 15 0xa25fc1c5facc2b33355e0e368bb59a469fa724fd2342f022753d2f6a26114399a8e2edc1adaa37f0cd6b9725a9665b9b6605ad698ab5f9ec1a6cd236b24e8d3a197eaf)) (k 6 13 0x611325191f495b4bfda423cbb5f51a5b73a268c736e1a604791357d9e97d1569d91a611662d1ed5a1a6628ad3144d3d84d57e54bf8c24533ab6a359a10769ada615454323d273149b5ed6531)))
(br 143
(br 148 (k 4 8 0xd3adced474f4c328e9eb14db) (br 142 (k 5 15 0x41d23ababaafab6a8a8f395a5530d3a4cbca9ccd3710b5de92a9b0b3d) (k 6 11 0x525912aa23ebabe88f5e93a2fcc33155b713343c8a2334ad5b5ad5744eabb71aa895c88ad2f49dbe85f97b6d2756ad5)))
(br 94
(br 90 (k 4 7 0x4d91e538a942daed5264a3) (br 70 (k 6 14 0x9fa0e91994949235ed3f456a2a49045f93683e4447de4294c451a0e47a624d179567428aa62ad1915f5329895a89) (br 50 (k 7 14 0x34d0b2a494a1634e662cd3f87883dfc2d2bd4642d0734d8fa52533128e85a52b6ab2ba93fae84dd24b918e89c0ba26f585e090b4cd3dd093d4a559d8df444a46479ae598ad26463a5ca3698972753769) (br 40 (k 6 12 0x10b2a4b32fc1245d41ca31bad626a7e146a48dd3f5aefa13411224f2c501d51295c2cc5b493f23efab9) (br 190 (k 2 3 0x3ab14ad) (k 7 15 0x926f415074250b46d56de5497349aae4d284898e99e96e234a47d093dd895d4f7665c5814f79a894c44297e4c93d56929545721d4214a724c992393b526fe796284cb143cae616354a335cc52b5376918a2fe23a5230b14f22526a9e42ecd50b26d5b91))))))
(br 87
(br 95 (k 4 7 0x34c21da66193a6da148f) (k 6 15 0x99b6d070cadf13251b1cb508d4289ea15a68398e5b81b89a94a7e1b6fa515548d6fb1437d8a9523cbb0cac4a529aafa274cd28866afa894d52baaae45c91e5b9766d9569b))
(br 157
(k 7 15 0x2cd352b4b88669449e9e5be46846b7f42c52d4b914e5c96ad52dc2ded0b627f326a34ce2a27ab3314b9adb0a334accf6d25a90d2d48d4d662d32ae9987726a852dda66d869c55336aafc6a512c2a562567a5f86297e1ec8756d6c7f15a4c946ab254ee146894ad3d2fc3990e2ccc5669dc462b6771fc951886ad6c7f146ab2e26aa54699465b1f8ada62772549ac7)
(br 164
(br 66 (k 6 10 0x55465234451d4d29a5b4abac2c741963a1951ba11858ee540cb8123cbb6463b7d23a50d59668c59e8bb556fb35) (br 52 (k 5 8 0x9d1345f9868f4fc62da4b8ab29ad546f9a666994334bf3293d4358a79) (br 45 (k 5 8 0x1314fc8aa7a9fae2511724a8ca46a1c6292a4793634d269927e75) (br 38 (k 5 9 0x2a25d931a3a169e8c516d7c314f22774ab48cd31ccaaa91a8727e75) (br 31 (k 5 8 0x18b0d27eaa9b43c85232b348ea3443489256b23366a25f0d5f6e26448d5a47923e3a77) (k 7 13 0x1354758313a4a8ca870c5434f232a646297eab234b890d3348d2749518e654388d18a869e4654c866a650723ca3558654fc8f3a9dc43ca3c08a95e4abe18ab21c6e20e5fd7d2b30eaa5d86511b6b0a246b86558ea3709d3366aacd544d8ca5f86162912793b88c0ef5f8eab29ab2ac185a336e2254b94c93f23cea31))))))
(br 66
(k 6 12 0x651e48d55569655316257d1a66dca45692a2551359133b491ac89919caa29889bda48d8e93d55539646fa18a5692b9117e4aa26b357)
(br 171
(br 52
(k 6 13 0x894c469a1cab112478f29923a0e244a64629d48757cab238449449f91e751ae9fd7c992acf6308753551d4aa6277)
(br 45 (k 5 8 0xb934c2fcb33ba7a511365f8d349a1c6292a479365ca646b49a9f86e75) (br 38 (k 5 10 0x619c4894c431e7e4d66216d7c24e6a16b2a42d336aab2469692363a8716a75) (br 31 (k 6 14 0x26283a7f5f1a68717244a646faac2be4c90e795aca3d548f4fc8e56d6b6b49a9ab551ab3f23cf6144b8ad62b66b553088f4fcd55552a6b5a14bc8d4d66277) (br 24 (k 4 5 0x14649a1c9918a4492a75) (br 17 (k 6 12 0x2ac871d42d569b8abe169560fe71224412e533816b45c90e55932132472ac614c4ee7926e9edac50d334c537b8afa5c59d6066b55) (br 10 (k 6 14 0x10d3346d16aaaabac897d4777246a1c146e28eab22d082548a924d0f9519a2fcdf43e0c4a97e5c8bf28c5fa7e93439976056b5553f16d7c56a0e499b6519beab21a9aafa335aaaca6475) (br 206 (k 6 11 0x954c49316a23c868958e8da669dca37160c459b62fc9b3bd7c22e3647926519beab09b388c523c9b208ca449724aafe99) (k 7 15 0x17e83913714d5591a68711e3c96a991beab0b5146e24cb5a3ab4246969ca844ce559be9aa1128f6b4798e87131495225312b6b8a1c35cbf28d7c4d4e2209129911b43ca36b9b65faaf02770ad155dcad2cdb894760d514f66a126b51e48d8e84aa24415e6b3d5)))))))))
(br 148 (k 2 2 0x34cdb) (k 6 15 0x41ca72dc69844972cd5b46d4349db89714f589bea3aac9446f98a51d3d5f9a687191544e2144b5449729917eab))))))))))
(br 80
(br 94 (br 152 (k 2 2 0x4d515) (br 48 (k 6 11 0x2252327d6160436c6b334c69f8c50b4653c8cd5da64cb8c70d467c0a7e3c976df22a2fcbbbd8bf4f8bf91adc4f8f29797ead) (br 204 (k 7 15 0x17e6d99ab4d353d2166291b490bbb4a933508aa1cdb336a64693b2ed3f5927a62e24456b29eb12b689d2048d5b589a69792c70b9ae042dd274d6ee4f9495bd8585b1231515c0f0428cc6d689d4551e5dec45ae925bd3d456b25175a5a5599ae44d2a6e4f4a9b1515ac89fcab1361) (k 6 13 0x16f5113262afa5bcf4a8cd4518c55f97b1cd23668b56d93d5444c98b1d10762976bc93b7d16ecc545232cc56a247585a6629e3e334a35d8a32dcdf4e95b16e6fb742ad124fc1d23629595f62b7f)))) (br 142 (k 6 14 0x159624a69a4810c522e0e4497e5b9666b9ba63aac5d96635ca72ecc55ba645f9726e98e6ba7c21d4d2ad463d8752e4814291edb) (br 154 (k 6 11 0x2dcab2b6336a35918e3591253976234ad62a64628cd469445ba165d932691490b67a2691a4e89eb174218b3d2754da8a62751be2ed9a81) (br 64 (k 4 10 0x176cd10b1d45729d8e5b9766bb1299) (k 7 15 0x16edd156cd0c2628bb2285998c8f2ed1a2acdd334539564996a59972db35e9a19a8905a3d92ac54572a302c55453d176c08cda8a7b4dc49151768ad66fa9919a2ec8d5357d4c9a4314d72ec6d9766bd34314bbacdf53275)))))
(br 72
(br 152 (k 5 9 0xbf6aa53830bf6ae44645aa9523e94cbc468ea5edd535) (br 200 (k 7 15 0x2b2c3629ae63a64579575266a8aa351f14916eaf6296b1d0d331cabb9b3a8fca416b4fca20aa8cbf21c83a7e8aa3451b6679628c737d121e57d22a8d569a12646923e8ae2497dc48ad65babd0bf8a94e4be3ed5) (br 184 (k 7 11 0xbd5242d1ec6a9a66b8d7c19494d51d17aa4d66ea871a66a8a9619ae354a92f6b22a6ce172568511e58a49af51dbaa8c5a8b55a5a62a2bd474c36e8b729daa1ba3c96ec5355be31529524a76bcbc555aa5aa3a950c78fa528a93a538b48a2beaf58abf) (br 208 (k 6 11 0x8aae4d51948d12ab50a35eab2dd1325cd3b47e521296196ec52d63a27ead9aea2b1451c2cac97e892d57a47d492f5ab61) (br 216 (k 5 12 0xacaf4d54749ea3a8117a9da3f291970848f4fd7a6a8ca47cbd5a9a52d51a625596eaab51) (k 7 15 0x354c52f42257a455726a944d29a5ba97eaca5e8d15e8f97ab51566257a226b2dd2526ad5462a2a4f42fd8b8918a8aa640f2c56eafa4696a8ad657a2d4b9112bda685eb150b15b9ea9b8f29cb591f4918e40c7e3a5cc4696abd2b69fcec97b0abdc7e5222a9363d3b25f1f52444af5ab6111527a8a96abdac91f524bda69498e89fc55aa0d31d23e5e8d34d2933533a375155a4b55ed66a3c1))))))
(br 152
(k 7 12 0x14d434b8b424be9a9d21a354c72acdba6ad5354a46392f6aab4645aa6198e535354a50737db64a469c7e5ebd06da065234c9ada4dd5e8bb4551f2f5aab90b53757aca8dd408ea468bb4a66a644b54bdaaa9)
(br 64
(br 184 (br 92 (k 6 15 0x2ed0b6a94e5b986949ba6da76931275703aad4511e5556aa526e98f1f19aaf097336d2288a36e8f2bd) (k 6 14 0x11f2f53b2bc669c45ed84354c72acc35a93a4c90b5e99a0f4b5569362f4cd6ea245f99a5a8a23c86f912bd335baa9)) (br 176 (k 6 10 0x16917663986b53745ea5285ab4cd0795e95a6696a2dcc76e9576ba6447e52174895e91f55d3b2f5aa37418aae57ad63ab925223ed52f529d296a1bebd335baa9) (br 208 (k 5 10 0x1bba916bc117a17a66a35275f95a4d8cd6ea244be9a94a729a866da45119add2d6a2b9) (br 216 (k 5 9 0x652b4713745457a37e52535694e551565aa9aa249d844d457a6a91f2f63ab9) (br 224 (k 5 7 0x2bc6e96abd15a105ba4ae0457a76712525e9aa9a8af47cbda8ae43c91a8a8a8af4b9335baa9) (br 232 (k 6 12 0x181664d6b54a90cd18d3b144ab44a342e5325491b8909e99a892a28aae69ac4af43034d48d6a546d2468bd6ec7499a7b3516922b81448dd556f359) (k 7 12 0x36ccd374df0594c88f264df185121b644b7572bd0b95ea145f9865499a6fabc999594d6168ad5c8e91a655895e854a34b5555aa94c7c41d151b55a4a8596e8cd354e212ad52645faf4cd0bd639be66ab49b17a6f99add4482fef2650f6ad22471375522772925ebd2ae8f97ad50898597694cd57381)))))))
(br 56
(br 176 (k 6 10 0x2a4b5224645526e96a5c9d54d23e5793ea493b47e5224e9a991328d024d12bcae6e21c8db335511d5154cb12d5) (br 92 (k 6 12 0xa8a2ad51d5b11ab3b1322663a6ad5c09342d12a8b56e28ed245b9323a9516a86da647594c7c8e8db4cabc851514569a6aa5381) (br 84 (k 5 7 0xaeaa3292e2750b528b7a6e951c0c7428a2aa896ad5) (k 7 15 0x17118a6e96b1d2e29a96a4a9d4bcb2a94a3427447c77438f63aad6e21c8952d4a2d51ba6a94d356ae534d54a63e57a921124e9766bad494a0e9ab149792aad0d66d92ad50a26eb36e25d4328af5adc7829932a4f857a931d4c8992931db890b2eca8c7d156a91f94e44ca8b51bb1d4c8dda68b594915133291514a5333519a6ec76e22ec44b6b1f134614544e9325ad45ab8111f1dc936aa5241c9b2b53279))))
(br 168 (br 92 (k 5 10 0x5eaea4a5239799add55418d6b8eaaa9a91f94929535353a9aa36c669be8ada57a51) (br 84 (k 5 8 0x44a3591252dd12944a1a35529c88ca47cbd5a844c75594a5ba51) (br 52 (k 5 8 0x3551a8918a3292a47966a48cd2f45ea7aa2abaaab151251) (k 7 15 0x5eb150d1f49510a5e95e4119a5ea9a6ad842f4c723e3a9a9ab490619bb1d23535156996288d4d4752ad6a2659a1666290a6fb6cac9753d1ac53b3447afd7a2aa5ac7c4ed245aaf5aa890cd063619ae6991e998e91d2b2895e8b535c44af4cda68c5554b5194899a8af314b547e525918a11a991f57a6a8235aa14a277217a4cab294a274a2f4cd3294d275296e8d54a6aa61)))) (k 7 13 0x1666e8b226cdd2fc63e9512bd0d737532cd132374d79797e66ab4289ba4685daf4855bc28ad65dd6532aab142157a569366288eb1465354ad4c9e43a91a9485bcccaca3b575157a34cbd2ecb735daaa90bd1159a1046b195751aa4c90adb2fefa148d52f4bf288bd1d5293c88eb6c795d494cbccd6eaaab9))))))))
(br 148
(br 96
(br 143
(k 4 9 0x57e8abda8ea8b1c544b144d8e5f98b632ed1b)
(br 157 (k 5 11 0x506de44d0b9cad2aeb1c36e2b6322adf0db44d9bafa17332be85a47452be18ab1639be6da5f3f) (br 94 (k 6 11 0xb710b6f8936b97663ac426d0b639666f9762b5af1321e5b9ae5da669fcbc8594e6396e59976a323a979628a9334de16db) (br 87 (br 164 (k 3 5 0x85d150f4cd3f) (br 185 (k 4 7 0x89b1cb32fcc30b761b749fa66db) (k 7 15 0x2c454a164a93f25d3656b6cb3314b722a9fb7c6dafc569ba8e9234be8a8a937878db4be7f8113f4cdb65998a5f9676f96e1bb7d534beabab14745894456aba8118e8dc0ee44cdb64fd8e6f96e0b16f9b7395149bc3d3fc0eac6396e6f9515751543d3fc097f9d))) (br 156 (k 0 0 0x0) (br 164 (k 7 14 0x75474b11ba8d17643dae619ba4cdb62245136dbe9310f6b9b66f86da645fa3436986b14288c8e8b72651a3751d588c4435328e82a526b74690d3751d588fca09523286ba4d1a5163a228a23751d589346e8db4ca3a475620a95ba4d1a5b16262aa2ca8fa436faaea9a8e832a64a9224ea1beb71124f469dc43d332ed7e2c5be619674bdba23aa8d1d676d8c2a6d2b2fdae69) (k 4 7 0x4ccbb3749fb0c51d171dc9787a66db)))))))
(br 92
(br 143 (k 4 8 0x51d4d5253150434eb659a466d9bb391bb51) (br 157 (k 6 15 0xd313e97ccc5c5a14c6670d0d39cc2cae8aea750d374ad2f435d462b4fe63e0456f056248b4227d0d988caab4bfa0c545f6821ae62ac49927cc786a6b3f) (br 94 (k 7 15 0x2c5315d56942d2302c5ba59d753555531a395d6957558d334ae9224531a6c3c25f0f28d13475ba1130f45eaa23b33b493e91d44a8a2654686615439887950cdda48db28e6e5a53168561999374ce47151622c74a51c521e971586aa159ceae743536d2146b16ec6c43d628b91530db634e5f3f) (br 87 (k 6 14 0xa32dcaaa82b12e644ac24d9465ccad5bb4cb32ac2c66e4de2e4cd3f4ad8edb16edf0df589265b956c52ec4cdb663956bf) (k 7 15 0x1bb1b5d5632635d4fd152626c6e3335442dda64fd86454d36e93f4cca76d83fa3c99adca886258a8c30a6491a489b2fc699ba6ddcf3a12ed32ccbf35f1e21a8bcfc524b76ea1a56c3d1b4e70293181588dd98975a0aa22fc972ec3754d8a87a309524b9774917e34cbf36ee79d1af8f27e87a728de05265b1a64fd86558c32adba4fd3329db6262d0b02b09e43d5548ed049faba99df498b769285)))))
(br 76
(br 88 (br 143 (k 3 7 0x2d5a65d9b663ce551) (br 157 (k 3 6 0x6998a63c546bccd3f) (br 87 (k 3 7 0x4d96ed32ec9531ca7) (br 94 (k 5 11 0x1af0f28cc72d245e7e8aaa2691ba45551348b5bd4cc8daa250e2a99d648daa299c743c96a91) (br 66 (k 4 8 0x47515a4b1441224951b6a7) (br 73 (k 4 6 0x30cb710e4b96ed32ecd7) (k 5 15 0xc2a3a77599864492a4db4cc5236a8a1e999235bb5cdb31cbb1865b9a6639765b))))))) (k 5 10 0x5a966d309f25db65395659b142f51f629a6c3166bb071584915ea76d7))
(br 72 (k 7 15 0xbd34cdf0a20a96a5eb148a95a5b8954b9152de1e5784a9128528cb722a9fcec5fabc23546bd47d8e14656c3c9e97a56cfd1b47cc761937149506b6a1a8f1b544224652550a2a4b326d4656cfc254c52b50a54ccda627a8eb14ad4ec2358a5696a47af45eb1dbe4348d8ba47a5431e2a9fcec25c6d5696a47af5aeb1) (br 68 (k 7 13 0x5597ac511d42d7adb0715e96add1311857a288ead330c69986638515546529d0a479be314b32fc3486ac32ec51b1ee61ba552ba99a37594c4c0aa2690dd8daa31da48652cca723a34a62df1336d9ba8f0d2ad5e869accbd31cbf0aa988d3330ad63ce53f9d9811bb95475315463eb1) (br 64 (k 6 12 0xa34ccb746c62afcbb0629a702deab226e628eaf46fabc1c5318aa729fced1f062c8c24d6e6db743e98a974557a3155e2dcbf9da3ea9) (br 60 (k 6 14 0xbd0bf2b57aa4a768fcc4476929da3f410dd4557a289c4619761ba9e90a46b2a5517f3118a9a9a48dc7692315594ccb097e56cc4b4aba99c757a2f4bf37cac8d243663334e53f9d91b6551d4c63eb1) (br 56 (k 7 14 0xc52d4d72fc62a4cbb0ea6b9765fadc8fa921d531654a222a3ac3262918c56ea2abd0bd5262aa8a368790d2f4dd548dd4e5510ad374fe4553fb49154e546374bd214258796b81348619aedd1346e9b48fab4aa2a42bd3b47dba55ca9492f5231ae5b9765f98f152ba31e1a8bcfd1f1512a57a2fe930f2928fc6e6215ba4c6d695755128f334e63ab1) (br 52 (k 6 12 0x11d1451f51d20d042ee826117a5d97f3117e15a59b4cdd31424d8a85b990d5055511d699be65186dda4823a1654994c515add2d57a314bd5a4436633317f394fe762631b5463eb1) (br 88 (k 7 15 0x2dcb327ec312ebf2ec154c54692a4e89b614bf98a3a5451d604011846f9245f98662aa4ef492b2c0a3ad4a624cc2a5a66f9948323c54a54a723ac5a4a142ddba4a9366f854e05594758a639765fabc6f98a2751e2a51d4c50a1b53156af42d2b8c5561ac8b49531548d0d98969c082cd64a9156724367f3b13d2c339c0b52aea3a98aa31f) (k 5 7 0x514c46116e5d97e61a34ac8df988c2750b5234ca569ba2b4c2bd)))))))))))
(br 96
(br 156
(br 142 (k 7 15 0x5045fabc3f1345b1a46fa4e93214469bb491aea8aeca712720e93decc7a4883a868ba26b1abd1c4d90a348891d5422ac9b585075791336e930b10b0ddb0a62b1684b6d46af3308d2dcb1639132c5865d99a6e87545db71f) (br 106 (k 7 13 0x26cbf0cd8a9dc2af6d434cd8a90d3361653a8422e9b2af9f1124d9fcaca8cc78a8b8a6d614ae1626cbfa3cb457d5586aba42d332c6fb490cd4b52358a2e35cbf4fcdf2daaf96ec72dab8abebecce2a31e173b27696ada22ea0cb47db8abb1f) (br 160 (k 7 14 0x11f4ec5da3e30a2a9919a6d91451056933ad8a976859a41b6ad8a96da8e557d0639b67f8aab6a8a8e0b651c552645e3e5da341e58e6e97e7516d6f5955644cb346d96a3e9d88d6a5951bb5916656b36ae2b4a72ccb72ec96a76d751ad217e568b58eb1) (br 190 (k 5 9 0x1152ec1b50d2b6da4b4dd456b2b11762bc932159d4b53b605628d) (br 70 (k 5 9 0xc3224cd3753335cbb08bd5d813b9262b50a194892b65a2fd5eb1) (k 7 15 0xd6a2b6d374612246eabab686dac8aa66b420cb6d5750d3359123edd14747e6266cb4b5112455176e95b5919a2b6b3a1d6ac496a2a616da2b32d25aac89a2d3344292696a3ead25ac8c35639525a3e9336e9764b44b53bacb756225ab11f72a75))))))
(br 164
(br 160 (k 7 15 0xb11d54321f5f23b270bfa18db2fd525b8aac35bd634dd1d54daf8db6f5b5614dd3354d93c54af96e4564ebb21a8e863a647711b6111ab12fe2ac527e6293f43ebe46e875b0cd8da4f1f18e5d9614aec66f97358458a6d07ab8dd5f54d9394d87a3b0b) (k 5 11 0x12d374bd25a3e9714ee1aaeb548d099a3591696ba455475bd5d49da5969bb5926653a3ec6d351d))
(br 160
(br 92
(br 106 (k 3 3 0x1152ec93a371f) (k 7 15 0x133153148f89f30c998a923308ab628b42051fbda466561a24ca14f8e46697e42c9f435b63165f4d22b7d1b64f8b69da3e428cd4c9143172a59d2fa6afa5111f2ef5aa6afa6908e91849a054d3753e5f9d487a371d))
(br 180
(k 5 9 0x13f55d0f46c969625daaf5129a34afa3a9791c561335628ea1f0b18eaba371f)
(br 172
(k 7 15 0x14528d1b1323a8c5544758e9aaa123687e3c31e2aa2a1eaf1625688bded456ea3abe86eafa56c5466a3abb42f7a0ea4cc54bb2bf0b1884cafa6ec54bb3174e15b1546e47572f2a3a2a456c242d5163c50af367cab4e2475742d0743d1b4bd4768caba378f4ad562c48d28ec52dc5397662c9c5e75ae2b4acad462f2d0c728d5748e2a27e173b)
(br 84 (k 7 14 0x2fcada168fb6ca8a3f2f1622b48a374ad3493242d4747cbf2c4bb46afa3a9672650736dab790cd4c47d474fed8b1a4fd1b518a187f24266f2155624554747cbb2c51a455aa3aa3bb92a2284af6053b47e8a28e2a87a3799) (br 188 (br 52 (k 5 8 0x3145f99451cad47f5ab11d4a11ae6e8656d99a99) (br 44 (k 4 6 0x264b1055455326ab6d75) (br 36 (k 5 8 0x3348d1148fac45db54752842ab52a29ba4899a99) (br 28 (k 6 10 0x31425a79ca879c090f4b6da13295a2d9c6a91a4cb3455ca1a3aa28a8a185a3edb16d468cd4c8eb75) (br 20 (k 5 9 0x11f24cbb3144523e96ac4a13546e8ca154cd5898a99) (k 7 15 0x3154d122668da1e8aa8d084498b4628ca4525a9da3eb11621a8ca4ab5475284518f202830c2c93315156d962434c52c4aa31575488c5374a166a64a68ca2359a869421954d1543d434dd24450b353219)))))) (k 4 6 0x31d632a32715f0f46cba99b15))))))
(k 7 15 0x2e45dda4a915286ac42a4b78a88b9132d57487a2edd27696ab435d36bd588c35d8890f25a912b12ed1a2a28aaf4a8d745ee8f2d4edab5912dbca1adaa2a4b55d1147525a5692a50dbb5921a56a245ba87691baa958858de48911b5dab68ad6499a3f695edc43c92a5f893c7d716d8a8cccbbac92d435734d1694dd62157daaa258d64c6912b92a6c6aa36999a371d))))
(br 152
(br 84
(br 88 (k 7 15 0x21c21daabb2d4ab2bcb737cbd12e5991e5eb6cc30bd6d91a5792a5996e61a1aa71865d90a5065ac7b02a4a7620f3325b472c246d6d155eb5c26aa0976851ecb5adda6619b6bf1a66d8b09bebd6b8d75cd6edd) (k 5 10 0x10f1a71f27444d2f6aaec35c5b97653afc898eab21d4615448947cbb6accc285aaa093b15))
(br 80
(br 88 (br 154 (k 3 6 0x151172a4aae93d1d1f) (br 160 (k 4 7 0x3c972b4c54a4b12ac97286d1c4fa471f) (br 142 (k 5 10 0x852ec91a8e5dab6374d38f8aca266d9575747e6739159a8ad299c3d1b) (br 106 (k 6 14 0x1474cd51292acb2a228eb0d2d58509ce55892e61ab4db59d1a65b96ac2b5aceada4d0b79c915b4912ad065605a6938e230af42aeaddc5899ca929d) (br 94 (k 4 5 0x146d349ca4a2a349c48d) (k 7 15 0x376d21e52dbc89dab6cddb55318f0d4b6724357243513950799ca1a6e899a3f391688a148bb349125ceb45a65a2696d6353a869ba449d434e2a91a268d8b749c5db4e5ace89a4e4592251a4e416eb4452352d568d35bd5b51cdb868b56ed642b4a392b0d274ddca8acc356d2b4ddd68892ed1b89)))))) (k 5 8 0x1a66ba4c5ea3e36d7ea717a9d1414356d1f5aa5ec54bb))
(br 72
(br 88 (br 143 (k 4 7 0x141474699465396e63b54dd) (br 138 (k 5 7 0x3546a9be9b18e6b9ba551666f98e6a9fc5c8f2b70b23c9ba8d) (k 6 15 0x4fd592b3572b2a4a1b271a693a872d20e564b95a54965589226b9cd4d587a7e26f595265b512a245d0d93d6d1b16e5fa4e699be6e9272357a4b4bd6a8c72f63b33))) (k 5 9 0x4f49d273327412ad531d7e89aea97c7c6aa8315))
(br 68
(br 88 (k 7 15 0x2b428cadacb1c2b62e114a2468452350ed318edf2b2bd14349c5468ea9a1c5148ca8a4f174ee5a092ac976ba1455a2a2b8cb46d2d4a89514dda57ad5169a8a8636cdf30d36468c787a371d28e93889d454387a3735) (k 5 11 0x18336d694bc69d6444e5a49a76538ad8a889cb4b58f97ad511f4d90fa8a871d23f35))
(br 64
(k 7 12 0x19459064ad3744908fa6c831ae5ea3c96a3e619b6bf23ead374d3691ae5fa1a2f5ba37535b49e42b58e6f86396f3b605ae0f25aad35747e3a17f2d0bf2b4d22c994b56ace45e92d25b814e4969bb515889cd1eb62c54d354bd1ae93998c74bc93b6cdd8f810c97605aa61a4c99a272d22697c7caf5d8ad434dd0438ea9dd665a289594eed2d52b3412f62ab9)
(br 60
(br 88 (br 154 (k 3 3 0x24f472371f) (br 142 (k 4 7 0x9cd1c17e77216ae5eccc34cdb376731f) (br 160 (k 4 7 0x10f41d0d25a4693a86c54b6d6d1f) (k 7 15 0x12d09a5cc34dd2748fa5aad1865d97e2fd6ea1a4e4ec6ec7da65d12634a5aa4f14275865f98e450da969394b61a30dba4e51f56b5247d73ad25a2e93a8689a6e9d49ca5a4b48d25aad376665d8b930cbb2fc9da92d38a949add6496ada47dba1dcbf4e96a47d2d5693b526b3890ad565a69391abd)))) (k 4 5 0x4cd1f1d447d3a3aaf515))
(br 56 (k 7 15 0x2aa46aea4eb3a9aa3aae924a0a5a24820f534ed23b8a3b330bdb8a8315b491da89a48e9274b46ea4e96a1a91d456223693214af4b5762c4752dc58c6d512f65ac9e3e0c2b4ac4939be5d96ad52d2289ba5ac754d998b16b5a110d58d04bd8aae4144b54e90a22b2d644dd22e50e762897463914b48a296e542774a6e93751e5ab912dca96a490512d4ddabb028fa931d2a6a4e25622ecc73a8d71651b39) (br 88 (br 156 (k 7 13 0x9513bb68ba8693b9690d3a93b951be6e86ed1d6f11ad2ad26ec546eabb33ab8869bb155bd5b2bf479d91b48d3b49d3751e5b5904dd5d1f524429a428a2e39328b22d52a695726ec744b4b54a88fcb45d4746d13659b0a5fa74ca0da208c2655a454e8e8fcb55a6e83a812108d3a53749b91f41e8f2d5c969374329ba9d12dca92d2e8a28ea547371) (br 92 (k 7 14 0x8e95a650a4510ea42cb4dd15a4fa4617a65056aa28915a08952f4752165a6e98456a1a2897a566aa5065a6e8041aa614752a4e8ea42885c48644b68e49d2d8f9418ae042ec85476668f8bd3549f8ada42f72d574bd376b26aa3a9192d4761b51) (br 164 (k 6 15 0x5f90a2a8ea30cd510a2e9866d9aabf20c8f26ca72499423cdf625712bad524a3ac0aa29511e539513552a869645cd1e6f96e6b97add) (k 6 11 0x13b0b26eccc8ae0cbb277795bc25a5930d1c5d6e65ea775b0b54a8ca2bc6f9b669cb4bd2c9bb511414d44d541474bd32a74dd3485a9a449374ea2b50b69)))) (k 5 8 0x2668f9771d0349d45da54c2d50c24ea2abd13e8f9764549d5e82ecc21c9f495455aa31)))))))))
(br 142
(k 7 12 0x13308baeea209358c1d5b3768e2149b2b6b4d84b0aa289157078595b204558a2b8ac35d51e67571ba57957b88dda885dd5d439d1073756240907509075a55bb08afa84512d4dda88dda39072fe831f28eaf8a3a16b1654abd0b8247d8542ee22d31f42ec2376a349)
(br 106
(k 7 13 0xcd24d62d0ae2a88c4335278113b58a6ae0b422c6e2a89a491981505611a62a45561a88a8a8315a3cb42d541ad9418a94191c7c5f55d43563490bf8688f92b2d1e88ad852b2fc9566866d84bf4acfaa1)
(br 154
(k 6 12 0x5055128483959ab94663a662770b44d1b0a25fc7ca3c5f3e37cdd4d9ad504dd576a2b117d4e9411f6daae8c36e9d46b9be56ada20eb12259a81)
(br 160
(br 64 (k 5 9 0x10d1f4ad2a2cd12d8a9574b68e8faa3950fa8699a4510d58aa25d18e75) (br 58 (k 3 6 0x8dac575162c730cbf) (br 52 (k 5 10 0x34c458aab617f2da3a3e33577ad1078a9768597e8fdf451c66c7d624eaa25d) (br 46 (k 5 8 0x334ad85896a4c85a38dd8fac448e5a3e99a6ed44bea1a9d) (br 40 (k 4 7 0x15a8691f9692da893b9525aa3a3f7d) (br 34 (k 3 6 0x8524dab19b574ed1f) (k 6 15 0x15a9692b66a1ab15442110748d3f27e950a3639866f9b495b350d37442ab56212a42ac4213029690a718a86e95ab13093a2d04a956998a93b36e165863f7d)))))))
(br 190 (k 5 11 0x25a9db020db968db2ea1a4e95b0b1773347ee2b1) (br 196 (k 5 12 0xa12e2428838b48566aba0b4cd86995569ba4e971229474cd511074fe5a5752d47ed26edc4bab1) (br 88 (br 202 (k 5 10 0x9d083b36e256adb6943420f716152b66a1a4ea845653b8390bb4a2a9fcb555) (br 208 (k 5 9 0xda868cd2546d69542564ad6eaabad0da4ea1a75) (k 7 15 0xae99b7127485ab699ac2a895d1b4152b50d19a5691faeda48fb74a8b9254702d8a3ea3947e695354463d1f0aaecb6e21e48ba3ea3cb48fb778a5d1715a579615b596b7ace8baae93a5c4798689dab2d36e9d405acd435426eaaa2a38196836db55d4342a29d9a49347e0e6ad5d50d1f91a7f2d06d48cb34fe5a22869e159a86a849d91341ea28fb76e3ad))) (k 4 7 0x756d9570b54c6ba7cc3))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, false), (112, true), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, true), (100, false), (112, false), (122, false), (121, false), (120, false), (119, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 101 = 1 := hmem (101, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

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
    ClosedState 115 238 (0x4a0040000000000000000000000000000, 0x540001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0x2020040002000000000000000000000000, 0x9ffa0008000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 93
(br 86
(br 94
(k 4 7 0x14258c24a94a4c11aa9798301)
(br 87
(k 5 11 0x212265a25f90969a2e9c9be234a560b84425a266adc305a2c3)
(br 143
(k 7 12 0x5c8995a4b9b0b84c7054cdc951c2b9a0b4418289266b92a7264bca531d165096f3125e608a5354f2ccb1225ca53057253535515694486a8fc249a4a14c95301262504e1294c3a696e4f6364f65f0918329)
(br 150 (k 6 12 0x8945b525bcc499284a930444c834dca79e91b99b849b8c734e2693a5634c8ac9e362dc93264a1868cd30647010d329) (br 80 (k 6 12 0x2c49b2de02c735ccd080ce59a44d2b48d176bb84a92823c93254b4463af65196ab9c244e57352952c1) (br 171 (br 52 (k 5 10 0x235269bc04c1344e15648ba374108d2a5378aa5e89a4731) (br 38 (k 4 7 0x709833911624ace66ae45898270a628918279) (k 7 13 0xb1304d10a525f22469830124ec0d0499a9691a5e41cd74596f3117244982549a22de024e51b70a1420dc26899180895608c8ae4892a53916498a02c142854989522348344dc22e4992a5a20cf912360260898ae42c98339564892a4c34288c5c93254962609a24e5354f5c2455174bd0d46e8248d152de623113254962609a244dc2a09334352f44d2308749a2c99ade623f))) (br 52 (br 192 (k 4 9 0x33083a5e7f515692d5276726acd) (k 6 15 0x2aca938493a2e6ba0eaaa26b6a7a41d17c992e4e509be87f5ec6d5a4b5b39011c36544d9a35c83e4d7d59c973371e93)) (k 7 15 0x3346fd9d47129be99ab3c9c89b5c36add070d3235622a56e49cb7558a9225c220260ce44d9c260ae470a25291865baa5262c4b72ac9c912e10b798ada7099a5ca4c2a10eb12ac99adc94b0c45d1370a5255861589865b8b754a4c462a4c13454121a9eb847096f3118870983394a4892a4b908d589565b9c2851f898ae4c13444f63689b849b65))))))))
(br 111
(br 94
(k 3 3 0x2cd57262a1)
(br 150
(k 6 14 0x384892649520286912b522683a2a9192a98ac52902bcc56109b414e529869314e52a4c539508b74a52780b0425562d306089b0d49d2346dc2d50b180a52c7)
(br 87 (k 5 11 0x44d154a5232cca713d91a5e84a1a4262a94a26d11527096e44d3615d4ec92128aa0e52966d3) (br 80 (k 7 15 0x16f3d585495b47096e6d22691ada7d2368aa4e4d96e9d2470d1c22a9365b915b68e126cb73690744d1b4544264689a2b7d3e913468a3c9d3d4dd3313ea9cc52f44d4186b444e541424b14043993aa29a89f4d9235b91ac7135418e64c53d918e11fc8d296262962ad709b2de9abe91a4c5235061ac1) (br 73 (k 6 15 0x43acf134a5272dd0730491a2a4250d1631520f23b996715e2626c8f20f562dc89a476541f3a5fd9759c572dd07c788f16e9b20f0241e92116b3c9d3f45513abb444f64648e2a94b5c2ba0eb3) (br 171 (k 4 9 0x214294c92c4c18aa1a89a6c8aa72a5a8ad7) (br 164 (br 45 (k 4 7 0x44d07424234b7689af234a50d) (br 38 (k 2 3 0xc9344b1) (k 7 15 0x9531cc9162d714d4c92a5496246b44454e199a6297a12344b391a1a4d53331e36346528527ab6a9a27b7d14b4d368652553a8685423489324b16892a6b9363844c8da46b44b13248aa26a5a128dd7c3f946a94288c1f54d1748d1b5a241cc75994e310d19eafab6a9a224da46a1a3f))) (k 4 7 0x951095052a54b45011524a93b0d))))))))
(br 96
(br 112
(k 5 9 0x2274d4b4586a24b4af32662a0c353914d59672beada988b5cc5395865a5055b3661ab9)
(br 84
(k 4 6 0x9523496ae496aa29cc344692986b44c9)
(br 91
(k 5 11 0xc94344d8936b99b0120219b414351540532b4ab294b4468992a1)
(br 147
(k 6 14 0x21aa2a7c5791a50aacb2892349414e666a2aae2e63e9697ad51394552d80a1a5c9a2a0b3450a1ac9151a6b3a9caba545011ea52be8ba3689330d0148e5a28b5128b392e5298697ad9)
(br 77 (br 182 (k 4 6 0x434b91318fd045ca1ad92368ab44c9) (br 175 (k 5 10 0xc9294af1864c94a64d34a0a62948f457df49894a6d131284956b95e8d0c998942bd) (br 141 (k 0 0 0x0) (br 196 (k 4 8 0x48d2d4a51f52d3321a89a4695a3e94a677b) (br 203 (k 5 8 0x41d4747d132473f23f332fe48ed62854626f2351d1347eae2e60f7b) (br 210 (k 4 8 0x404d14344c52d80a8e2f62a8fa537b) (k 7 15 0x4a4d122a89d357d1b499a2691a530d19322e62a0ac286901435b26bcb450af4898be86ace50afa4357dae97a5517e4f95e4ba344b602b0a528694d436625092945d076b8bf91e9f6895d64d444367222e62948b4cc50d4a4a1252d922a94b44c9a8f0429a6499c35ea6a3dfd6b246a341ef641e67b3))))))) (k 7 14 0x1414c498a2a9cafa2ea52346ba66931284d146864a84b32fca72f4c75f12a509664c52952d3368901254d71aea12528ab44fe255073444a966509a28d078994e41d68a34b65291424a515689fc3a202a7344b32845093368a34562bc3254e599a2509fc72192b329cd72468fa2a94b448e2c34d3455d174cd2530d22aa0a1a9890d4c5a294a34aa4dd3f4cd2f1af23455292f4c751))))))
(br 131
(br 108 (k 7 12 0xb9604a114a5c8a950d2458b456921a5c9426892f4de93612c216193a7d2f234a957d422350d58ce4165494a87d5b49f2c572689434109393a5e8fa2e3449b919463450d58853a5549504b16a8a15259351) (br 104 (k 6 14 0x1154d48ade4a9324ae965b6a1b4122aa0da497a6ea09936110d45ea35915799a1aa2a969fa5e95a2ea3a2a8fcc452e6a4ce82a8a8a9fa6e98a569793324cd358e3e1ab4546e4749) (k 7 15 0x9ab5cd305ea25aa5f9ae639394a8b123c968ba86a9ad535cc75c85fac4bd50cc40bad52947d274b12fcab2f4a32de6250aa427aa8c9d3f13ac6a7a5ec551714d4f4bd99c8e625261a27a5cac266a1aa10b191a6297a568da1b4910ab2d5c86a2e8aabe72c9)))
(br 106
(br 94
(k 5 12 0xd2b496244cf458d244bd1258cc4792a545048d373d2352f80b644c51309)
(br 150
(k 6 13 0xb6ac2869415cb64b71274488122cd349d7246953310b22468f9b3495459144ac221a999ea625a8589b3494e4c99173158572e1)
(br 108
(k 6 12 0x9b214c927a892a24dc342348b8aa46a69155391e12e9b5ac0412f015c551504b14da5448d2a8a99258afc24e699c34d268b0ce5412e9395261ab9)
(br 143
(k 6 14 0x58c2541089648ca7095258cc4266c9524a998a824c612950952ccb52669a368ba3e945506babe9414c67ad1097bcb12a4912919418aa63011418aa62b9)
(br 73
(br 171 (k 5 8 0x117314bc26e729fa8b232471522b271c25ca831b) (br 164 (k 4 7 0x11b16f334c50d263151ae4b96e99c8c919af2b) (br 192 (k 3 5 0x435134551b0db73) (k 7 15 0x59d2325f2711e4a9726725ed72dc868d124f0191933899318a8b92ab098dd944ae9a97a362f25993aa6c8d0d44d1546ecbc72deb3a9635d06c5aea36a6610e4ec9c6759cd72dee7b913f91a268aa362626d2cee7ab28a8a8a998a139d07f93b2eb392e6b96e2372727cbf59cd72dee78f))))
(br 171 (k 6 10 0x1394c53d2a298c551b1c264880a64a93253648d1546ce16b93151d33455721324a9729b234b72c446aa5a285) (br 66 (br 185 (k 3 4 0x4553d22a98a1b49) (br 192 (k 4 6 0xd14353d246a5a128aa3749) (k 7 15 0x4c4b0ce53d45498a728aa7a3f26286a7a455314353d1f81c9ca8298a1248e1a8a8d14f63695d244e6464cd4b89a2e84a2a1a29ec8c9ea6698c552ba496c98a2a2e5319ca7a5f54d4253d44c58aa3154c49ea470da4f1c426825a6629ca7a8a85fa7b23263151c31b4ae93b927298a1a9e9234254b4551b4ae93ab12752e624c62a9ee7442662a0a36586728aa7a226d12fc8da6caccf5614ae938f))) (k 5 11 0x139514638e12e67299a8b234c45d6a299c2468a66236631515284cac264b1274b970abe699531b))))))))
(br 91
(br 104 (br 141 (k 4 7 0xac8aa6bd257312f1f0da3e91aa1) (k 6 15 0x1274dd235153313d40532acad264a929991f8486490509334a18ad348a9094569b75246a291f42515a6dac86a9a8aa13611459192384a672f)) (k 6 11 0xc938425562949322149370a125eb5ca9192a70b135e0231e125e917425c25485f56c2ae7a959372345592a1))
(br 141
(br 81
(k 5 7 0x57c8d1092f54335192a9226958a14b67a534a548db2284b96499ae1)
(br 76
(br 94 (k 3 5 0x2245994e6bc04a1) (br 80 (k 5 11 0x1ae5394ad931c70b44c90e122ac6599927d17270cb491a2a449668d1c2cd) (k 7 15 0x27aa691ad1274a92c4b9334b691a668d1334d2344a72e4631f054972288c258d2541404d3571c266cb464a1270a0217369124cd4cc46b1e92386ae384cd96a1423c976986d1f4976899a9309b3e8ca1af01448b14a82fc04815054e0bb3d1b48d1f5a2d9)))
(br 51 (k 6 13 0x9330c6697a4e9923e92a689b44e89f30cc9a6a72890d321d3e4e9865e993152922ad429697b2325c2e53d2248d34446a84cd2569a438d32a4e16493a85) (br 46 (k 5 8 0x13f1f1344f986931532d1525c992d92f4a090234e0268901345c285) (br 41 (k 6 12 0xbd12e1167e649676111735e2a1149d9f966490ab24dc26193e45d934d147325b249ce417a4a9b54d2767e284b92c49d2f4c98a884992a127270ae54a35d1231c7f4b96685) (br 36 (k 6 12 0xa1142648fa4a9a26d0c93988e49d174faca94a731517a50a245097b232cc528c93e93d2686494a4da68b1324a5368e14e8c76697a4051a85) (br 31 (k 6 12 0x8abcac64399259d84950a12d4b970986525934d25a3691a66ce42ce3a9424d4b48d3f889325294e56936868d3434cdb3d234bd6c88729e664d5272358e85) (br 26 (k 6 10 0x2f45097a6cd84951725a99b4d0da3eaba9699b391125c92a40909325426892734e0254933365c285) (k 7 15 0x12980af4a109d2d4b9708d14f986525934d25a24f8f6adb244d3320d4251d1749ce4648c92daae93450aae7d4b48d3f96d635575a539368d12ce2f89a16cf57d5b4508ca649624a912689b4b69f48d2f5b251c70a8e8729e6657c91967271a3352358e85)))))))))
(br 81
(k 7 13 0x8d4d461aa46c93391a564f4bf4ce2684b84a4a629e97e28536236be11a86b65529a92b4249e97f2370ce44a6a2af9314ad0970a6a3849fa3f3597d84255495fd374c646998c751e2686a2e44c5fc8d1f97d5c28536afa6a708e13249ec8d2b4251f4365f4d)
(br 66
(k 7 15 0x12d29286dfc435b257a5a27b23436936b10d6c95e4f5614ad0da48c79699cb0a7a46d5c44d094ad1f9a9521615ce2639a5691cfd0952dc219268cfd334acb33f9a61670d4264e364c924ed12544bae4a7212d72cd332f)
(br 151
(br 51
(br 76 (k 5 9 0x29ad9324cd19ab92544ddb25e92764a84919a684a5694a1ad713349e465163ed1) (br 149 (k 0 0 0x0) (k 6 15 0x246e124cc32f43647f3349330cc989a12226918e6e186a5293cfc709526993c709a69f13e5597a8b)))
(br 46 (k 5 9 0x89a3ea5b84a934c6cc9cbd21a808e1405724a8d36b96635da299) (br 41 (k 5 12 0x2e6ab9a68f6ba6f134ad2912e4cc9c4c9ae9ba9295c242652f1f) (br 36 (k 5 10 0x335a25c8d347a1c8fd1c370af55cd947a125ec9ca5cdc34d1ea2a4684a5686a52d7) (br 31 (k 6 9 0x135186649fc48e7ea5b84d32a45367f2712e5e99248d1f6897232566226d9324cd5393518ce134dae99) (br 26 (br 76 (br 134 (k 0 0 0x0) (k 5 15 0x2a269aae99cf5391359eada7d334bd2025ccb52b4a453a9699c7d2719b09)) (k 4 7 0x27ea5b85271867f34ca9)) (k 7 15 0x4251f23f5752d270d92d51a409564993e618bf64d34386c23fa6a54a6669a5293a9684a1a95ce4619924cd2b4a5274351f689274dc66a5d42266d12f4c959889b64bd10d6cb0c86a56cd538b551446c8d094ad29435ae99)))))))
(k 6 14 0x25aab86d23542d7292d316250a12c7334ab986c912aa4891d4c9f30cb19e915d68a1ce9015241d96a9a2e94d585554684bd647d5161ad9)))))))))))
(br 97
(br 143
(br 141 (k 7 13 0xb92a4374a92e4ada0b056115da2a7a9a893aae7f2ae932c682d112734e7a60a5ea2b246092729e8244aaed92c248962a085b98f3557da217aaed6cdd94894d7d934916ea28aed0545526528a8d3968a0a8a96ade5e0cb97f675768b295552b2964baaf4193c0455d4b6956ea4854d854bcbda64aedaaf9414ae4f09) (br 151 (k 5 9 0x2dc3b89e4baa651d5c55db26aa532d16ea8d2ca9aaeb3a5ad3) (br 106 (k 6 13 0x2628aa829ed5c732be39d2c98a569eb1c98b4c535375156563d514ae628aa7a55d5d183674dd4b4ae83271275c8d931d832d) (br 96 (k 5 7 0x14b58d2d282a6c9c98a5254a2b7526295a525b551969536b262a5a82297414c56393a5b57) (k 7 15 0x9aa5b0127a91a8a9bc2468cc44c9921fd4b24e9368a025cd4b48c9ea6a96b1c498eca59a65193d63877a30a3d189b2b58e632929aa8291d9c96a9717ab8a7404645652d58eb3a2f57bf9275054b514a0a57094a6ea58d4b455014b452cee5193d63a5a4b6cf574aed6524b929cc9404b2a2eb3d5ec2b7)))))
(br 138
(br 91 (k 7 13 0x1294e5374c55d24e8da469b86895a7f28d4b31d1b3bd5c94a729891b5ec3b1deae24757c0a4c689ba9c87f25ca31ac9391a5298a6f4912350d274de0298a5260cb415264c9d354a54948c8bcdda22a55aaf) (br 86 (k 6 12 0x24c94cb4bd15e8d9a62f58e0cec39ae934dd5720294cb4bd248aba5a579fc58a12a31b4c70ee4c498c157901504995665acd) (br 106 (k 5 9 0x26e93c046095284993311f4524caceada2697d3e97ab9152d1) (br 141 (br 102 (k 3 6 0x93c050932535292d1) (k 7 15 0xbd4b49a98f490c16c926b28c19684dac501344c1df97c4f5bfa4935ab8dd5356d6c9615b458b7f494f65a26b49364549832dd49d4b0835d565894edd1f49ad356d4f5b217f1715c6729d26969015ee4c25b398099294a124d5614a5a37d)) (k 7 15 0x1a701604b11254119351334504b1429324c54126f019c89fd0d1728723407124dd23bf848ae49bc06ea4e5014b53718f23b5858cc491122d942501b089bc05414c45cac491ab85c99b0150446a469aa349c2b85e3594e2445ea8cc19ae35d5c934d897469523992325298a5b3f25b6325298a5a49a8cfe29cb3344a9578dd4b52948c8d6399f70c4b4ff7b25280a5aa0b64a0b1c6897357282a8d364ec1)))))
(br 128
(br 141 (k 7 12 0xc716d1f5ba668a7a4a4c609521a76729c9725ed731e927713d5064e91d5c5b91a4d94e146a7668a76394d69cb434d432a67291a5e5164e304a5535239689962cd50d32a5326a874331a65f9e993a0b6415b4353e5aaca5eaaa92264d52cc549663359e7abd) (k 7 14 0x9c92696cad292972f34c4bee64beca968dd4bcc16c9ab270bcb054193a6a3554d98a6e1ba98a6b5731c5b9465697eaf24e9b823dba999ab6673172deab9374a5311ee7234d1e2a4cd15e49ce55a4b52931d826a9512a33950d3597c4c32e359269b2fcadabade4f9ab1576e9665fdbc935789b365492bd8e26b5716650f564f6de49abc9aaf46aa5e869829ab664e2aed731e5b23))
(br 108 (br 141 (k 7 14 0x1495556d2933d374146892d4bd2967a29452b2464a9cbd1c5ba1c49f23ca35cd84a4aee9194a5c84793251ce5354f44cd25bab11baa4a523aa4428add9ca525ca5ab6b049aa92b789a953499e85254a559633d5161227ba51c56394b444ea9a96a920a5b0a9e4d94edd252d14f72741) (br 106 (k 5 10 0x22e91cf43054e5496b0d504565415250944d4e51a5469946bf27284a82b9) (br 96 (k 6 12 0x4a44ac9b2e67294c8d2d1296e97268c9d41127505ba5ca5b1703360e4ea1ab627e5356357e6f2744d234b539a88551a4912e6530d) (br 81 (br 156 (k 4 7 0x1494f4acb2b512a3811bb6122e86ac541) (k 6 15 0x2469aa5286a2e96d45096044d5094b52943517a88ea91212b15042a32f4a62684a2f6126a8bd5c8ba834d)) (k 5 9 0x7114e389bb510d286b2a2aac5412529c9a611eaf34e2642a4e1ba6b912994ad49848d135e472f))))) (br 148 (k 7 14 0x12b44d370ad5a4a3b2926a4a5a4fc579265ec9d2d918bd16e5ed961289d0c56e7ea595557a92172d3968aeab77310a51d94bd84a272f18214e6ea1477a48dd16e3bace53d25261dc6ea4f022e4a93057a4f5492a4c196c6c2a355498dd2b6c29e8ad15b81578589530d1736146d234f65b39) (k 6 13 0x2928da9c2b64e9aa6e5055197a6295c24d10aba5ea325aa5adcad9888da47494c5a22b45ec6e120dd9cad254cc549504a4b24d114709a888ba375721365237492f6b6b1))))))
(br 107
(br 138
(br 105
(k 6 12 0x525652723769241cb72f57244cc51b16e5e98f290b737d626691b5c93e5ec045ba3694b45090a35897a5660ed9)
(br 91
(k 6 11 0x6b1fd9f2475729d6f0a75bd4649ac6a1a0e8bd2c9e9499c9094e66a173013065a9497b1b17a64d6328e76344c19186348e36df)
(br 154
(k 6 12 0x27e2c6aba96b92fd474331c5c97e63ce42c58e136b12957e13a56a7cab2c572668d94257b1b1016399a5eb7c4c5722c5a307)
(br 77
(k 5 12 0xb1354dba18d536d4632e4b8d73f46e463655752d26c12ac91926bd0ab91b1c46e8651926bf)
(br 70
(k 5 10 0xb14a50915a41cdb609aa6697f431395458258a126cdec364a16094e5e98e5fd7c609b36d)
(br 63 (k 6 14 0xfa4ec6d3eb913adb182a529c4992250abe6aa5284ab4569aa83aae8d92d5b582b1344296469694ecd31c4a5826898f51) (br 175 (k 3 6 0x1b66a99aa32fcc7) (br 161 (br 42 (k 5 8 0xbd354cd344df304bf0a5146db5c9a236d825f97a71) (br 35 (k 4 7 0x4bd5c56cfc2ad725e97e60c6c60962df) (br 28 (k 4 8 0x6da36b9096a8db6c1126b12f4aba36bf17eab) (br 21 (k 5 7 0x25c6ca9cbf19a5fa8c15d721ecd536d8255cdf5e97e63) (k 6 15 0xa341cad9f94729e36b9126ab9aa20a0e6db0458d2e8d8a7305bebd2fc499751050760894a0284a8ca725db66a929244d5285095689d354ad46cc1589014259a68845c6ca35f8df2fd7a71))))) (k 3 4 0x344bf29cbd)))))))))
(br 108 (k 7 14 0x4352355c86cb572638ab5fa8cbd0a34ad2d8ba524b5298993f31e4643541abb0417b3f34e2694a564fc7391cbc4d9a6959c22a32d8ba5e55d2d2f4c791c1d090b92f4993045e9cf024f4c0cd5b764d0a1c269ae45c93a4695658afcc71c2c19c8c728c9b2b74316a6397a5cb4ce1a58538ce5197f431477b1c47f14344d7e60b845c97a5fb4edf1b) (br 128 (k 7 14 0x4dc9f863b7c54e8646b065a2ad433844cb4e724b66f134d4149a1aa29a9c33f182df89a972f0d357e272906397b3f2dcd35166252c50cfd3b2f66f1702fe72a3ab8e61469310c570b92d5479712960972669fe7e304bd4b58f230e134cb7b28b7a485e96f692a6a3a945c9a65b98e66d34a196ec19689ed9573287492f5574b64617e5a972e129c514c1c1b26b9a46b7978d32f491a925eade531b) (br 148 (k 6 10 0xb4cecbbad32d4fc9c96ea1c8d4517ab28b148e5b1b21a89a36c1236d11be0b16991aa8cbd1b2dd7b09) (k 7 14 0x1491c250a6a98ce4a49a298c242f663c8e6270cb54113b41d494de5a9fa470d21a50896ce66268c5c2f58270a124b4699c2609a31b4ac9fa730926e97a570d1319ca371358858c5d2b4bd1342526163314352f4ad1b236e1515094ed1c142b4ad489a0e9593f8ba47315881fcc7a4a831b6886397a5fac4b7376123854f3d)))))
(br 111
(br 138
(br 104 (br 87 (k 5 9 0xc9265294054124e9ba469a86f5725291da435926912d298a92449922b65333) (br 80 (k 5 8 0x2dcd50515b96309224a8ac29907f2256626d621fc935bd24c9) (br 85 (k 4 7 0x1f56f50d0111258d24609365baca4a96293) (k 7 15 0x27d7f93b0ea3a0eb334c34d4a4c9aa1b5626689f639920da99ac4cd31d5a60894d753559c84876935bcec608795699365101529264c9aa12add1b562668b127d8e6484c9fc6b2c4935bd2420c9b24d6e24d5a6091357)))) (br 100 (k 6 8 0x1624da2453a544dadaa8a129385395e5ba74bd98a8429cb14d8b12f4e22acc129cfe1ecb127c9b5b9094c64edd) (br 128 (k 6 12 0x93a364ed2d99b6222559c6893dcd65bd8b7ab89948b04a1af6afaa25ba6e8d88993b349fa724d55196935a39355ed5f9992d8d96e5952d93b1c51c7759d27598b349d6ed3) (k 7 15 0x10749d66d32929c942d52dc9cb1c2acb7142a507f508ee53ab4bd0a2b1639b626ab0a85552b4dd669aa4d52769c24162bd6e858932b32dda66dca4ac9120b25bd648dce5ba25b39b0aa2b682ddba27cdb5697b5915a5ea2456a5b399896115edd276578b75ecc652c1))))
(br 128 (br 134 (br 148 (k 4 11 0x52d0d272de5ac15954936cc7266d1) (k 6 15 0x31d33334638a3aa5592668aaa8d331e7a9cc9c4e64f2f15a599561fd3327254a7c931448d264a56096a5b9b6639a72d)) (k 7 15 0x4ec14a58ab49cd34dd609a65255163cc4639a3351514cd39609a21c2a8ce59b2f05bd25a2608b71565bb34d331c6698f499c85ba4c5b98f4999c6c29cad162b32be2609b4f93252c4d825456a5b8a9a9ac16d8b3334b76989aaa31363cb44b582162d18d8b7699b62bf494d52d63ca419a69d95264f54234e5b27)) (br 148 (k 7 11 0x13143456937090b129d7a5b849a62bd84b74db096ab54958a1ac71ba938b2c6eaa126dd91a6226234d95810a7528832d86b0444a3652453af5ba8689f2c536c9055d94b1578fe4252344d26375235fd3744d419da3618f1b44e92d1) (br 163 (k 5 11 0x9fac463a9c285355894e9990a2c458b34c931c9329e925ec6d2d096a9d826698e68a7a6493b0d) (br 153 (k 7 12 0x11b4bd2d43486ce42b67296ac45952d8685ea9e262bf2755cdd2de464ecc717b2341d2758cc45ee468d92744d1b6696a6d91348d1b2830d6091369b842ea9ca9cdd89a5e4c54986a468d9394c52746d62c916658a2697a1a4f42aeb7988b741e929316289918a4a4e36d1) (k 7 13 0x2dcdb24e8d936c917b090d1324bd31e7a27a56ce53f1124a9a309919234c60e18323968b4a72638c7274bd526a3314d54b1832d898a4b44c98dac46e893a769ba5e86a928db24e11926d98e51c267aa7))))))
(br 109
(br 131
(k 7 14 0x2569fa92d90b918e69c35b32d0a7294649a6b531cc12f44dd43ac9619ca82b96cc9c1724aa7b2d4d672a48bd12734e5ac695a4e89d5eae45f9a6a99885ecc527648305729ecb55549db31512729693ae662a892d536925055134d276c92764869c9dc31f)
(br 106
(k 7 15 0x131999a7134ad2745c28c9125a7f98c5469c7c8ba2a4c5515ad618fb24939312e63e282ae99ab98ab0456cc129cb993a66968a122495434b98ba921833345d37898c18f8b683a5256d268fa5eae53d8ab6498a72304b929a9caaea1cce2a9b869cccc74de1a173318b82fd8e53aeeabccd378fa570105cd064e1665c9525eadb1f4fe62959270b95e992b6cc62b09)
(br 96 (br 143 (k 6 9 0x15ea989b2a5474b31ca89c24c66f33266d1b0656d935fd672729693dac51a963654d8aa825045f98f535766644ca39b898a82aecce4f57) (br 139 (k 5 9 0x938bda1cc4c9545411570b9a1a733f31e6295c045092a5ca02d9) (k 7 15 0x98a730127224e822c2dd11ab089b6d12659ab4bd9889dcc5419bc548ab645355331e022e5b244c8f4dc955b4b317f6128e9b98eb693754ae449952b6ab62b2d167a1ac24ccc789ca44ccb3989924ccc7949b3274ac9384ee87274e499a4e5209f93a2696ce42564e5fa27514a5b22ef3325cc72d2a1b12b5a72b0cb49cabf2b4a6030d))) (br 86 (br 148 (k 3 5 0x127435012a51f) (br 112 (k 4 6 0x29acd2d4b908956513a6afc95a4f39) (br 156 (k 4 6 0x18f1525693ccc4cd7e598d36695f34d8f01) (k 5 15 0x12750c244815647927da6388b34d91a3368701286992845cab2a90b92648d80a8741)))) (k 7 14 0x9dcc551649a66697b1517b2d4ad0d19a64c5c639665c99a27d921b264c55294ac5c98e669931742546166c94b4b52e4c73342e4c72cd378aa2ea33d8b93645cb1cc93350a324b326695b34d347ce4bf)))))
(br 155
(k 0 0 0x0)
(br 105
(br 148
(br 141 (k 7 15 0x894549d4b4d9096acd8e4d89b5f85f4bac44b48558a1c2b6ce3aa3421c9758a4c5a8972d562991015f96a0f64d866b12d5661348d6889326ca556a7c5686e92f01be901248dd2ccadb3af468b241de92324b110a4b9fca4c063e1722aa8a43b7515499494065a2957ab7) (k 7 12 0x51cbba4e4b90949d3221d472f1625a95e5297a63dbb162688fe54acc9d97ab48a931374a51a3159990d93a8a2f6124cd4b4b4a5c7c3749721d2658c265eb70c73267649b024be5a6c896a7a5195ab1294c989a4e375613652d8a8dd4f61339))
(br 151
(br 143 (k 7 15 0x51cb72926895264e126c992504c966d142de135d192534c984d5c346f689ab665d879dd443268b4b0b12e692a294755e824f49e9856517275157a4a7a892c612649b31b14fdbaee4f5355060e54eaf331129e95a12ea6ae4954f5b32d) (k 6 10 0x4cd7317ed92f49ca7a5e92629abf6cc6d2d2b652562262b1938b9375276cc2498a5b0d15146d2d588d199857ae4d12fdb313))
(br 156
(br 138 (k 7 15 0x96ab53d374254ea4e93b4b4852b56214699ac5262c32d5254a525316aae45265a8da66992a431d465693b4cd6e0aa5cac5322c4a94f9496ac042dd9731d4799a6a8dc242032d534dd5cb642dd3d2ce62c9) (br 139 (k 6 10 0x1724a9754b6626e8ad3767ab132458993510c72e4e12869dadcd598a6a376370111b534a5355726e992d9) (k 7 15 0x2e45c9bad920258901224b14f50a5253dc0859cb731e925ac04ee1366ec0480ae49ee052627e52aaa95225011aa3eae42c572dd6cc6c166a6c053d29ad98dcb53126309172ada7a649b24ee670d098a92d52660240533709922633b214af2b49958a6a0c7a4c053d2c4a49de3618e47a364c93f014f65a4d53356cbf375b313)))
(br 141
(br 150 (k 6 11 0x4f6d2a6d25611692e4876152e226b12f4b78a8a4d1d274cd662e5493369b015644aa02292a52f4b135572d9) (br 154 (k 5 9 0x5cc7d811725b8cd58d24a4b1ea6d5d5911f449495893ae11a26eb64998bd8a9b309) (br 147 (k 5 10 0x34547325792ae2fdb3412ae6ca83594254d202aca834517a1726ed05b315) (br 159 (k 3 3 0x115514df99b41) (br 153 (k 6 15 0x2cb4956451e92aca9b09042952aeadd0731ccd8f9a741cc751e9231eaeb29b34109e54d525062a2af49428b7aecf4526ba3259b45) (k 4 6 0x5245169353594a3aa7091a2849b341))))))
(br 131 (br 150 (k 5 9 0x93225474cc51d72a4ac4a904a962b91f682a88b92f4bfa4a1ad9) (br 139 (k 5 13 0xd12a4c92f4af8aa8ea8aaf31514d91455455798a6b1f) (br 138 (k 6 15 0x14915a2dd7ac6adab92a44cd435053fa4962b096e8fa4ea8a62d10bd51e6299a4ec92829fac2aca4ed9) (k 6 11 0x54454d7b52d4970cc46ca9a385695967a214a959662214a92a74b57683331c2b0aa298cd4283334c55149a7a2e45ccc4c9588c94e895374d12e45cd05b3272670d)))) (br 106 (k 7 15 0x18ea9a7ea1ac2939492c5414c53d50e67152669d9b2a6c3452666a29498a93254915525726489eccdc26cc4c49e0258a2a4c4b95157a6cc5c2b509555495d68aa0a965153b5454b989315862a515319394d18f9761d7749d5799a7b1f0b95a549588b98a9522c4a6c7dc24fd15535b32d) (br 91 (k 7 14 0x9d5464e24d014ed2d99a9b0d055dbb2780c5c1a25fd24bd1934d99a628ba4e96ad6b0c549890a25ab95a5095695b295325243fa2b090ae3daeeb93269a4f54945d2d4d4a4a134dce8b95a4c94244c9726489384d372624ea5cc45f22e973744ea941fd7264a2a4ea034dc488a962d116284ab6fe4d4a0ccc4c9c28087f56d734dba93156c3fa2a80d36c31f) (k 6 13 0x98a5b472629755d094351725a99a8e939454d5478b85eae4a9404d18aa1218e5fc05311130923e9f85cc049351d3396a4e868b6aff1f4d612e10898f849a7a44c7e128aa969aad))))))))
(br 91
(br 99
(br 128 (k 7 14 0x11f1626a9414e49f355364b4852bcf655ccc46eca199aa4f962534d54e66623e97376c6831aa27cd52c5062189f354a65dc9f354b613e83318d13d89693a5713e6aa73331ab1f4d957230f66a93e20c9b23e95ae4ae0f6b91c45cb04dd284d60a695ae4c158a8c49d2b46d4246f1eb9a664ae9246d3396895a5a99a8b1b5454d3563eb3) (br 78 (k 5 10 0x534ad5096309163392648a933536129cae44d8fa4e4d52c4ab50931425395cb242f63729) (br 88 (k 6 10 0x17c651dc5ca544e64629ab45c9aca12366a9822843b4b672b3246b196642529c6a0c4a50d5c8b942542a3) (br 148 (k 2 2 0x46d39) (br 138 (k 7 15 0x12314a598a63190691c7c91d6c2e4c6525a252ccc114c91ecd5235663555d23506306467f2823d9aa4690c244c11fcf6c4aee20ca34f9aa4693484a624c592608b320da2246ae91a8317264acc7b3f95c1a2529d6661ff46c98c1346466111a172d1324c19983accf46305466b) (k 4 7 0x5c98264acc6b0ad2e66659a468b2829897283))))))
(br 81 (k 5 10 0x22ab92450921aa492254a12cd2724050d66b052925222c814e94ec927a53992e1) (br 75 (k 4 6 0x2e526d12748aa1216d0124572d51094993acd) (br 51 (k 4 8 0x406668b1ac9d50c3544399a9c21901276471b) (br 147 (k 5 8 0x20e9358cb30b9425aa2e4a94259a949012c5a229d928b) (br 171 (k 5 15 0x50d230334c15493656c046b182b12749321264e35592f51733) (k 7 14 0x46d3b0cd498d625b4348cb302dd3d835dd5f2f76f33458dc4e62a97a569489d19a0f9335cc6e93066a4c7b5acb6b38de1c33526119335989697a9dab6a1aee83ccd164f28659a465a9494ed2d1a2669dc9325b8d56464a0ebd99dbc2550147c6b266b12751763)))))))
(br 89
(br 99 (k 7 13 0xd1284ad4e4a341c1393aa8602405a284b54356024ea6460a1211b1ed827f8094e4eaac609094c56d545278aa52253512372753b2441d2b435299ca668d949325094a49928d39306a235450a5b39273071428fa5b1b93868c6c98a724c9a30746883aa33946e6ab1) (k 7 11 0x56c9515264d25314242a527648d5305a284c55291c29c9465698249c9728daa1c2af9371b28e43cccaf2bc04a390e838b60f697a0e94a2e4e49d294b84cd82e12f55e9308741d16429524891b2d9332837b304a916c91939692452eb11272c5096aa529d))
(br 99
(br 154
(k 6 10 0xac95701345090a35c9365f942264a12e5ba2af0110a57ae50956ce4968b194a8215aa12f6121625eae53d17add6c8ab3645f9568bac5a31b0b14c5724548d264ab2c5a307)
(br 147
(k 7 12 0xb127c531ecd51aaad41c809b215a7b398c12026cc6d576315683e0c8da0e212ad20eb92fcf63984341c5095a7f5582acfe5cb652945501203834dc8c5653155d8255d7f2b5099c97f1375715a7b6a8c1272b92b2a8b24d11ba5c936d983ccc364b13267222b8327a516b7238d85eb64b12b4b950458a47313460e83)
(br 168
(k 7 15 0x26ca129cb52c44563e96a6264880cb4d13253f4c529b089b1ecb52548123434a64c92c6724b53347cbd404b1abb044aa025894e12323542b19c8bd4da8c5ea9a84a1a2028aa6c7f918d952d098f8a35fd574e5094366647d31454b196b541aad92c64629e5a524cd4c46899b454b63e4c5394b62b07)
(br 175 (k 7 13 0x294af20cbd0838da0e60946b11d49d162a718256a0e51853c6c8fc1cc1648ad4391a364a7325320ee42a9c509154354ed96a901354a7275075ea6c132649ab234595e5388d9aa8b2bc3da36a79988b318a721ce60b664b04ad41c8724699355360aeb1355067f) (br 77 (br 196 (k 6 12 0x2264ce46d92468ba742933f5fd7799a5a91c54689b2a0a131f1235ac9cd4d415291b4f97a4cd2355c044fd6748e3656a7329141425b24c62a50531262a0b054e304ab2f49928cad356036d) (br 203 (k 6 14 0x14d576669ea1aa2a5b0122b31505092628f86ccb53147d29899012751b27296c552947e46252aec6d399993383864ed69195c1b202271922f2bca725c5392e3f21d477b) (br 210 (k 6 12 0x4c5091b296b54a4972a0a1268c6ca0b046cc1c0dd99a268548e362f546404a747c9d56891b651f4058214689a4699e8c6097a6b214bfa369f6a8a7304d947e0f7b) (br 217 (k 6 15 0x1b2d50998094e6ca82c11493665a95a471b1b3073262574d58539bf88aaba9cccc9caac99a3e6360d7326694c4d238dad623ed91d49d29c538cc87518d94e60f7b) (br 224 (k 6 13 0x60e369ca0f3311b4fb36bbaca4cd1f6ac4c59541354c60db36b58d5234bd29466354c92947e43a8cc1a668fc8c4254e2acbd264a330557356021425eb5507305b36d) (k 7 12 0x27e959414c69ac110160d5ca9a7e958c195715576663036560c8525d4691c6c2369f326b2595474a67e51ce43a8c95393a27ca72f5b2d513a54db291a3f07202a4972a09a28482f92ea12f4b56a850b5546132ab9ab013450929d5a14d3762a96c048094f315058232499305413660f6d)))))) (k 3 7 0x6aa0ed92c531304d1))))))
(br 141
(br 104 (k 6 11 0x424a49aa64a131523f2914a6a93f012663691ab109b22d3ed9162355071745c9628523dc2334c127c8b25c4b99ab911a4bac4e24da4c60a0e478ceab) (br 100 (k 5 8 0x4a49ca529b4f495a6694d7c5097291c9c204fa60942a9036cf47d6c972e1) (br 102 (k 5 8 0x17254c24c10ab47cbd54abe93c042734d56d2380a3ee1) (br 106 (k 6 14 0x1156c8891ed3d5b497455238090160a129b091d7d6d8098284a3484a7280a7b270850dca3cba9247d01c08a3b5a26e1) (br 108 (k 7 15 0x13348c549cc9a952a313693aac399568714611e51a849d30489255568d08f4a53e9313651a022734d49c8528c89293231279ec1d4256d0748d5207a5196b4d4b57260b848a8a236a4651a0ebd0f64790a48d422d98227572b1) (k 1 1 0xb1))))))
(br 147
(br 86 (k 5 9 0x11f2c42e5094596a3386d41d2e4eb5422caf4994a22d56cd) (br 106 (k 7 14 0x27ca729a3890e9327453a0eb393e8ba6c404daaf9654ed57998b983a2c21c855389d29d161cd8348d362b11e2768650c931ac5ea773320ea7458dc1228b5385ea5a8b5893a432ce4fa2e1b8ee24c9d405164f16241d6a4e9074d94317a9dccd074596c41d75a189326f0627646b1a5c4cd364587b10c5322f26c1a4667) (k 6 14 0x8b24c3986e2794d202509cd564995e4b962435c224ca6aaca5688ab3859a284cd4353164b042b293263152c5a20e64ba7d674ac8d24c9b2564bac4bd6c92318c545392c5154c4f67315eab6499b07)))
(br 153
(br 87
(k 5 10 0x22c156c1ab83d95757cb94677272a1a9c8712b5ee3e97a5a19a8b13e468ac1c7091a5497aad)
(br 57 (k 7 14 0x23e89b549ce1d2f2b419cc695a8c6aa73b715a2274360915515094c50d4b52ba690d4a67297d1c3068656866dde5e9c8c128d4e771156a94e87131bf8ceb786327c4f2a48d26d358aa5e96a5628247aaad9334a0b44c14c63e48d2f4b61b07) (br 51 (k 5 9 0x64b0489a5684a468ab546a97a559c268c1cad1824e9074f97a2a49b649c2455aaa3) (br 45 (k 5 8 0x8f4712f1b89e28eae771469786497aa31ba9c8719a7091697a5a95a1b07) (br 39 (k 5 11 0x1729ca62499c25e9aa66c1c63ce12f4c9ab8e183a8c3254677) (br 33 (k 6 9 0x21c7720ebb88e2b897ddcee438dc28cd52aeee1c26aa8e8e17a8b83dbc2b86ea88c93b87615a7715a3721c86a5a8fc1d1757) (br 27 (k 6 10 0xad4bc454c1318d62fa8c4551f31a562df234aca1a6b1547d17070a8c4d2d2b91547d16a9d5c50d464795a28e5e282cda8cadab94e7720e87) (br 21 (k 5 9 0x28c8ac1c8714e56870a9d4628cad3b8378c668a2c7b2ae0f6f0ee1df1e83856a1c471dd1757) (k 7 14 0x8f9270728c5751c8722a8f8c9384ee1dc76575134b51524677c792347e0e146569dc8722a96a1a8fc1d175720ea3886a3f070ab6095a77ab84c848ad6dc770cd3b94ea314f971175722a97a5707a18a1a9d571dca3af88fa9d571dd072ae44d4e95a0e91a8dc20c9519dcad29d07548d555c54c1c7709dbc388a741dc29a9074d8bba3e36597386de77346384ee1d917570c92f4e12b93f0729d461f)))))))))
(br 87 (k 6 12 0x5dd394545163e8ac1c8528c4548aa831f405824b51f23f23838c9385475714628eaf8717aad11f55d82405299c90a83a1256dec324e16091f8395b63) (br 171 (br 69 (k 4 5 0x2f496a2e97b54384ee1ad1f33a0ea3) (br 51 (k 5 12 0xd5294e1324c6a31ac872ac47c6b51956771aa3dd4d67) (k 6 15 0xcd3546aa0e56a4c8ba3e1ad1f0ad9391a269b2269a83bb6501918334d91dcaf2d4250d4f65e8f97ba384da863bb54a509391b852e48d1f8388a9c280927314d51f4b62ea3))) (k 5 9 0x94ced1f246a1ddda72278723f4725696a3f171b28aa3f07))))))))))))))))
  · exact (br 107
(br 105
(br 126 (k 5 9 0x2dc8527ca7242809b2dd17d39093126995c8ee5e94e4fa5c1265ea97215ca7aa5) (k 7 15 0x9f25ca508ca94bb6c8d22957a4985e8d249c24a292e52c85194c9094b5194350b2f4544349d16a8fa688f4f47719c71ad92f23c9f26a4992f4d27a3bd6d3242521215ba8ac944f824d73214a539345095069a21f4dbb8d127cb14654a2134d4e62a4849f24b096eab484909405ba9c869134855292125a87ac519424a94962ab7))
(br 135
(br 138
(k 5 9 0x1b2b12352926e94972c12428ca5268ab42e64268a3294adc9e9b6cb0db8c9a2d5)
(br 110
(k 6 11 0x56a4a5b997210fd485254ae52c119626e4a7eb649ea6e93aca95a425e8d994a3b0913d478e2294bd65894a94b57e8b16089d2d56f01)
(br 96
(br 75 (k 5 8 0x6da5729253370de528b16da3c8ca0429e327ea4a4aa02d512ac7a9627a56b9) (k 7 15 0x4796e5694e549aa29e6f7b0938b8936dd2c3796e4a5454d94b4789b23f264f0ce5b8bd19d4e2b14e1386f2dc8f26c9e3716e3792643095d8f5ee59afbd8dbc98867f0832b4952246f29cb3b1e6da2e9326d5226c91278571bca71266cc5c4f1623796edba5892ae5373550a5b))
(br 82 (k 6 15 0x486ef7b137bdabb695348b9b79315268d2c3f5af5dc47418be5b8de539365b027a5a9a17cb71bca726cb6371b2688b6431aa7e95aa69fc4790a7e8db659aa97) (br 68 (k 5 8 0xd52148f32c4790a2d4ab29d966a8b53153d4255b4d11718cdb6589d364671fd32274ab2a5ab69) (br 180 (br 104 (k 0 0 0x0) (br 75 (k 6 15 0x14f7e9aa2559650d6353d4b27d9ca1b36c9b06abac69ba9e3b68cb3ae6b5a6eb1a9ea5dec479fa6acac5398c355524db6c2972547932b1) (k 3 5 0x851e47f3649d))) (br 166 (br 47 (k 4 5 0x95a74a72c295a7aab11eb1) (k 7 15 0xc590aa2b95657952490ac5290731db46338fe278c66dc2462b643987aa5c04659aa5854f4f47659d7353c9bdbb4658d6f52c9e319b648656970d993a9624ce61950a2f495ae447ac52e43080e14ca216c2a7a7a9595a51)) (k 5 11 0x2a4b52acb91728f1c48529e95bf44ad3a49b54b0ae69ea32b1aaea7a76cb11e4250ab1))))))))
(br 93
(br 151
(br 165 (k 4 9 0x47ac4b72b4a92958f1ba6094b17119c7a2e4f) (br 147 (k 6 12 0x5284319d82494754b93d9197d494b713dec91e3c1fade2926c9bf0689a4648ed6b983b1cca717d9cbdb1eb5ae61798c52a9b17) (br 171 (br 149 (k 4 9 0x1ba9194db9c853d4d519494fd) (k 6 15 0x8f232c1a4625c83899613672e9ba9e354ee29f21494fd4651e2463b1fdec2ad9390a3291e3c92a3260d7390a46514ee2ac7f67152374c148ece60d6b48f1e4f1012054f49519bd84b956c1c871e63)) (br 201 (k 6 10 0x125b7ad69bdec1d83b4b8eee7b6e04e3ba4c294eeab2dedf672de03b3f8f1674e53733adf170ee68a2e4f) (br 207 (k 5 13 0x8f24c1f8b6498fd5e92309db2b9dec5bef7cb2f7b70bd364a7dcef6632425be578f2565e93d17) (k 7 15 0x6f23cb70a717a6c957836cd23b396718ee665d77b5a6e2f5b35ce9e6751c495c282a02aeaa28c92b7e9519c84c9836790a5c4c96165c5eaeea19272b5ccc7ae649e152e126a92b5825b5595146f3048ba57775292151456c25ba25b6713cb3c4c516cf435cc63226c1913b98c77b45e9b6f))))))
(br 167 (k 6 14 0x52d732dea583b9fd6ed3aff49014d0a6f24e561bc69318ee078b92ac7f5704acad17609fad92f452d37bdb1e1753721c952c6561fe2e8f0dd25cfd3b97a48db24f) (br 175 (br 139 (k 4 8 0x2044b63c9351d593647f) (k 7 15 0x24cab88715a872b3658f59c631dc4aeae1063bd5d37299573397c31a86958ee1f0bc4aeae3f04c94c2b5ca6e948ee0a65f319fca38a3a4f4d1269ba8ec117a6cc5523958c145523c7a962b5253f4ee8f)) (k 7 14 0x26eaba8e2f98d1709ea58ab866ebb072b257274dc454dd48eae4f0fe93c5f1e0fdabaf69ba4f2b0d9c793f3e8f514d7b264b8a3a4e774dc226963768e9bc5c6092f2b47889d1d4b50d370f94b50c3fcdc5e28e95a3d1727892a274752d372f8609baa6c9d1350d4b10958aeab3a9689d1cab8d26ccdcdf6f))))
(br 165
(br 75 (k 7 15 0x25ebb9159382b14c9ba3a3c3a8b69dd3c6f0de4da8f6f26e25aab99573225199784f17c6fb784f1bc8f5469edb044ae68cb6e5ec396b1be8e09a6e1132f4dedfa30894665eb7a9f7b0d92c4435fa6aaa4a597829a3eae23c53a38852f8a9378529532f0d52f4a99793c5f1526f51ede3557d5453ba79dd670ca3ba7a1750521ca619489255822f4774c90a9f) (br 45 (k 2 2 0x1aa73) (br 39 (k 4 11 0x18f08f60a4aada9a8aa7c7711eada5e8329c67) (br 33 (k 2 3 0x8f2dc9b) (br 51 (k 4 5 0x24c8329c53d5f8ba3c6f) (k 6 15 0x15a15a4adac0b4bc5360a9a4bcc1ada2a9f13e8329c29c9f25856b75152e926139153ba3c126c14f9b64489f3562a6f))))))
(br 177
(br 147 (br 75 (k 4 6 0xcb183c789e8f16f36d96b5a7c6aa72a8acf4f) (br 45 (k 4 9 0xa732cd518359c41c14b136efe2b69e32ebe7f) (br 39 (k 5 10 0xee29add7f32d6b12b0cc535ba8e8ba3d2315c4b4bdbf92347ad623d9673) (k 7 15 0x36d3f7f5aca7123358b1274a719a3ccb06b4f8ee6d847afe6bd1ace0a5374c78f0cb31e8cbfded672ae96b6c5bcaf5e196aba0c8f2dcbf96e9f16e47dbeb636d6727e467f22eb38169198f4786fb793e2aebfebd6baf8dc6d8ee194791bd1e55c8f4d95643)))) (k 4 8 0x4ac4f51d2336d8353d3b))
(br 147
(br 57
(br 145 (k 4 6 0xb113247cbc97ab4478fe279b6d5151b6a8339) (br 166 (br 149 (k 0 0 0x0) (k 6 15 0x2febd88fb78fe5bd3f5b61c5bc7fad8ce65d9d3751cb2d3dab2b79b08bcbd6f13cdb1fc47a7eb636ebe13e931bd5936ece9be4ca7b276b)) (k 7 14 0x8f1fc56848a3d625496a1bd4e56d6b09d0621424f26139bd3ec11b6b3b3695ae6c993e2f63aa4aa8cbd6f1fc97d9c60a7eb69717a4a4b94253229cce3890a4f5616095a09f2f1fc4ea3d9621480a6a5ccb4d97e8d94850992b746595a929ab15)))
(br 75 (br 167 (k 6 13 0x12b48d7356c829626d95b61515534c132cd53adec70a53ab1965b03b2aef6b98862da4767115d58b751) (k 7 13 0x14c675ac6d97360d8f59cdb218b3cf48916a589567736f2656cdb1b63b69cb61d5735ac6f0ca1d9025c8bc3787e1dd5767047b0a7b25bdcbc64ca6659fc2e69190f1e3b84395b26075978ee9592bc7df497ea43be4cb0a7a3ba564547737593c7c96f68f0533b8fe498cb214c107e29c9497b7ecfad76709d9799675bd96b64c561a7ada8eb38769bb1ecb3f4b69f)) (br 45 (k 5 12 0x6f2b6b386336da7bfb5ec78a548d15af9a7a78a4a8e6daaf7f53f8632cb72b83759692a7e6e7f) (br 39 (k 5 6 0x14e60cbc7f19348cfe2b0de4789d2c49b2a4fe43) (br 33 (k 6 14 0x4ad5652a3c3f08f5596e6f22a60912919232245ba4a9db27150acf22a515198a948ca51e88e2c4992a4a52888ba3c9b6e8de7f) (k 7 15 0x2b0559dc6324a27bda468f0a72aef63f055dec4e6f17d1966d9aa7526f252dd6714a774ac1d5676592559efe32c774786b08c4b24d6eabd6c22e6b04eb60ea8f27cc7cb48ef67f14e5583b68cdb378ab9963b25e8babe7747829a7cdb45c14d3e3b88c2dc3f4f91e3ba2e6b0ee6d896931026a8db498661b69f2989f4d84cfe23c2ce12a7a53276c79ad3e6d9fc5793))))))
(br 167 (k 5 11 0x90a5e9ba46432767709cf0c872b36d6709e9b8ee6dace5b256b3ae77b) (br 183 (k 6 11 0x59d2b36c2769be3c90a732b36f8659e26b990c1132f4dc7fb39b7931052c2adc8525978fea39c359e577b) (br 63 (k 2 2 0x5ed93) (br 207 (k 4 7 0xb9cacdb64c91ab617bc35ce56c9a3c225b65b) (br 151 (br 45 (k 5 9 0xedb763c6336c7714e4e9725893c464763b97c5a9629b8932c5723f) (br 189 (k 5 10 0x27b254d489a46b9cb52b41519256fd28a95ac25176ed2c84485829193da6ab6c9aa339) (k 6 15 0x18f48d2b36c63d5b36c27b69304ddc5b4ecbb572be189d4dc8f89a4659ee64303b28a4fb38ab3b9b793))) (k 4 8 0x26e91ab6435ed9336d83))))))))))))
(br 135
(br 91
(br 89 (br 165 (k 5 8 0x274c51368524c23d26438de53c9f42a764f1aa2144d2a53a67) (k 7 15 0x19642d3d2b0ff1f51caba8ea794753ee61274b68e8f919a7dcf5629f73cd92f49d1f4df4649d2f29f37c1a764376c065a3ca7b9c9c1362eae8f88708ebf94e67157219fc9f9d93b25d779be4c329aa298de4389499621d26530fcfe12ecb88f574dd473074f218870fd2b4a46e4a4d5242a7a74cf7b)) (br 110 (k 7 13 0x474a8892c748fa344da2a696092f126938aec14c84a9469f4ad176492d47d3b58ca44ea8a47a5224d3b4b51f215722e529608934ed2d16d1f58c847ea4294b44959495c53247c855c92968c242656f4091f9b89f47832c6924d32aecd53a24d1f49d2d4dd2f25e65cee5301) (br 96 (k 5 9 0x11736ccd03ea4d1f6499aa705b28d016dae423d294bcfd4faf6504d54a6561fca326e2ed1) (br 138 (k 5 11 0x1964dd2b4b54b4ee52b92a46291d5cb245cac2a8a422e596949aad1143958a5a53254f9b719) (k 7 15 0x2a4995dc58b144c9527d18a2b9aa832548f2f64fa2e959aab91b69b11d356d2335622d2cb54e14948969b6659a7215454912b90a3b411b643145722524eb14b9354cd8089f84d34199464d86595f1717295cec4e0ea4eb2d2b26d2e1731721897a57294ec9912e47c5f5e5ed2b152589731722e95cec7ea674232cd315a5cc5c9b36f2640509a68d12b49b2027ea128cb6eeea5)))))
(br 87
(br 85 (k 6 12 0x51cbc35a425199ac13f49ba5e55d7b2bf936cd438bb464dd27c786725d379f8974fb2c4fd1532596519fac5) (br 148 (k 6 10 0xa5abb01425150db2556668b048489bb6d2128ec227c6b28cdb4fed6cb26e2ccdb4ae024ae42297594ee332f1664f52a25cb36295afd22e25cb395a3e5dd6b4566f25) (br 155 (k 6 15 0x305432b258952a0ad26c9920d9329129eb2cad60967252033514380cb4a68a525d3e59a569fc24609a31d1a2649b315) (br 162 (k 6 11 0x1014253f294c124e33897106c15362e49d3e27a9745e7ecb0c15362e2bedfa7a43c64fd4267ea71213f67e4ba9ac51924793a324e6b3) (br 78 (br 197 (k 4 6 0x45d1f21290cbcad3f525) (k 7 15 0xb34feaea1915a6b2c32e129da4f2f22a59c9468bf4ad1154849fe1c7f465964f53548447967199794d454b3928b17e8b33855b6114f45d3b12e53a2f3f6593d4d4aaa57214665e475fa2ce4bc30a7aff354fd6b50d964f5354052149e5e2cd1d928a57e95bb512147c6dc9d96465014865e29cb3928d17e95ba72127086da95772cd1553596286cb1c64a344b34c889454a5518d17e95b99)) (br 57 (k 3 4 0x32cc5344569a28f) (k 7 15 0x45c36ccd4bb2c8ba2a9fa9c4062e23a4e43b44569fac50b3419935754b2cc4729d27649a6304db2c52e8f14e4198a454c1569a215a5d1acdb21cb1478ec6288e52d4e9390e24ac934d1e4914e569a2628974795c6595a6d96625e80a7a5199acb344ad3150265)))))))
(br 83
(br 66 (k 7 13 0x3890235481548d548c2454d04a19564091e28c8923e52b117b25fa722652a4a82b911d456526a99ac11824c9625cc842a53a6091e17a8eb0489264c555972204892a47122b512b28eb05aa32d594ed1d94c6435632a0a5a94a428e9fa92884aae6aa269a4bc8eb54fd4946aa7e279374d4b855973254a51d2531935582e1) (br 101 (br 140 (k 6 13 0x28d2113b9f9668aa748f2ae92a5ea1b6e8ba8e25c73d3915ccaac51e7e8b93e59d149f92e5994a8ab548fa2f29) (k 7 14 0xc1375011469799a908c18094d4558a484c9305bb6124a2793f5199a908bc306425ee5e668599832f1c295334ca484cd17dcc1670992ac24bc9528e92305ba48479334a380a24558c15051d4d4a0bf53f455922a52f4965249d1525255a2a66b06423244ba94bd314cd2a6122ad4524eb1a7729356033d14a4c9528a98227d3f305c2ad)) (br 94 (k 6 12 0x534b345492a9a8aa8c713f4ad24a4495a253255b4ad25f1960b84464a93052997870a5c6d305155190ed5081484b14054660b74a51096a956cd) (br 73 (br 71 (k 3 4 0x13e7330439a2ea3) (k 7 15 0x13c5b1aa73232152669cc5b34c3993d322e8b3264e26153d2f72b7e8d3334a95684f60cbc5698213cfd5f4ad3984f9493f2cc4f1adaa67081233453552947e7e22b1963c65278afd15298b8385aaa2d0c426beb5e8e56a3)) (k 7 14 0x3466319c3b0e1455aa9bc5c8ca933f099978c13f4ce9f0d5474a5306327e93b5ae52304cd90851b05c215251ae47e9467312780cdc97ca44d6322b5c2d52d92528cfd2ac8c9c2d511866c8519384384b1295729ba52385aa5b18cb4929fa6a870b54ad3049f8c65bab8973746a9fb3f18d2b518fd49470b551f1f)))))
(br 79
(br 151
(br 147 (k 5 8 0x1825ed66a68c2dcd6b39957671675cd3b9ea4b971736ac933386e399a68f) (br 155 (k 4 8 0xa4a8b094f5354a52d196969b325) (br 71 (k 3 5 0xb999c3994670c5c87) (br 35 (k 5 6 0x14721d5d0bec9a8e43d2c94961225195c8cb3f53a97) (br 203 (k 5 10 0x531acb30d9acada70828ececb24e8a9da5c6ee1ca2d1c3382f17) (br 215 (k 5 8 0x2f6a5c5c2a50f6732628ce6559454ed4b8bb4edba5d47) (br 75 (k 6 15 0x32cbd0ee8a9487eead7b28d935c93a515595589928ce7672ceb0ae76f67c3076752e1236dc29de9c44a33b728a4fd6f9d9c317) (k 5 10 0x1126e96627ead344dd0e6b333d9c5bd595b49ed14e12f93dc9a7f171094e9565ca8b47))))))))
(br 126
(k 6 10 0x4d51d4944fe528ea4a671299f9296e966871ba1474f4f65296a3a92c5c2d5ba5299358c299fc3719d8269d9332d67270e117270d84ca2529536ee6147291831d4d69e254b33167a97)
(br 146 (k 7 14 0x60912239ba8a96747115a3abe8714632ca3a3a5c518d9a5c5c609562e4ab5156f4b8b92ad458b8b92ad3d69d6fa3d0c439474bc7c32612a29c25156f574a96585d5e9b296a2b370c11359715b5516f9b99f2626e33b051525ed6156b7a8b6765d1f4dd965ed3758c7334d1f27) (br 161 (k 6 12 0x32ca309ea5e4284a6a3063a8cd9c96a3387161516425862a8c93b4d63b1727aacd1c8ea028aa5b37) (br 101 (br 181 (k 5 9 0x26b4f2c69a94dc9a5aa2c9d3f0db8ea4e4765296a2b372cf47) (br 186 (k 5 7 0x9761d172c6a7a772751d372429aa528e93b84a034d) (br 196 (k 4 10 0x1214669e8fa769761d1729eb1ae69dc9d47) (br 201 (k 5 12 0x2c2b1ade8f91eb996747ebf2724ec3cec47ecec3a2b3f276afa7f172ceb7a2b37) (k 7 15 0x9ba8fb368c25e4ea3d8cb1abf833073b2777327ec3a2e8fa765cd3b93a8e9bd844bb0e8ba8e93f3c51ec6c19639dae645d1f22f3b2e69dc9d474dec3c522e8fa4e49c9745d5f4dd47bd98b51eecd9b4627a9751ec6c19639dae647d3b2768ac9d474dec3b12c6c1a76b996360d672c6a324e8ac86c3a73069dae69ea0258d8359d5913c6b22ab1a8c93c86c39d))))) (k 6 10 0x1093852d13b014549b8b64b8a4ca537204ab33896a3e49d854624e6745d3728d1e4dd472029b8cf2725ed6c1))))))
(br 67
(br 75 (k 7 14 0x1092c4e11525892f13d174ad3f3757218ab959a6455a4a45d3f4ad726e93747d36a316212637ca58aa08a3b1612425016d858d849b2534f4bdb22e525255c2fd101464934c9524fc498fdaca97572cea5dac0ec9320ece2385b5ecbe9ba572f08ea35c880accab4a93ad5) (k 6 12 0x2649b2b49d1c26cad49f9a245c634fcdb6ea2a264ad599cc4d86acd54709cdb10a95a4d6627b2f495ba8a93c24cd13683d448db6ea2aa316a519a2d3))
(br 63
(br 75 (br 77 (k 5 8 0x7ec114d431b68f07ed191e29b262dbf442a3ea3) (br 89 (k 6 15 0x304bdbb6d53f4498de5cc5cdec86cb14c4a4ab20d9651c561f8a7ab0ab979019b92629e4c25ec9d9d1f53d3b4fd3751d96298e27e9cc27f2f9a8aba39b68f) (k 7 13 0x47ac485274a5126a329e609aa42946178e13744665e9092a58b64938b85a994535ccb3a2e8ac6428e2f4f278c13548ccbcfd9f87eb6656b91564bd1f0de97d9d474de7e1734f65e378ae55d9d2727929264d52526a902a9274a3a9e8cad5b6cb))) (k 7 14 0x13b6c39acc5ad5f9fa566d97b2debd94adba397b36d2bd395c1865e158d69e8b34fd9334e421ad0a8a9b65199c5991595a7f37067318b9d5d4f24cb9b075f2e664eaec1cbcd1d1d665355f15e572708c9c3575cd65428b79ab571c290a332d3492b1cd4328d2629455962b9345b317))
(br 55
(br 75 (k 7 15 0x893845c94aa1a3c318b62351d334ab599726eb046c929a78b94754fbdaca19ce62e5c2fd05326d8a49a8c84a022963865ed92249328d72d50c5244cd3056d1db1e9f89e2546912a66a7f1f0562d93d52112951532f0ba27c8572364b95cc94a3b7b76ca7a8e9feac9da6f931cd662cedda3e5489e7509e9351849cfd4acb) (k 5 10 0xab2b4ba2b4f26d9466709fa966da8cd3ab95c65857518a332ccf3716615a5d15a79339a727))
(br 51
(br 71 (br 101 (k 5 9 0x34473075365562f53a7914a4e9ac5295659c8451e7e5bd5f4dc4bd0e2ea316b9fa6edb) (br 104 (k 4 6 0x609367e95a8525ea19fad9) (k 6 15 0x2d4a528c4c844b6d826482792b5cd192ecbc2251997abe95a7ea79832120284a32db6c84491c551b6712f74749acc3c8d6496422945ead696c99469b101424c138526385094283ca257aad))) (k 7 14 0xa92d4a30751ce3224ce22649124e02b313a4045353d3d659f44e92624d66831a120d525e93a5a86ca12d54dc3cca43b1cc9d59a24495525996a55a9a2d54ba189d2a4b52ae5e2ad0a1cd2915cab5190147509365fac517a5994a4e90122652909294dc51a04b3609216cb745593a7e9469b))
(br 47
(br 75 (br 81 (k 5 9 0xa3a6a6db14558e6b105d0e52b36c6334a3e8908913d2b5c9aa93) (br 101 (k 7 15 0x890c18c92d80a5284cf43caf627701364e14b49da87194a62e5ed6650e7f2f13a326a1af639c5d560f31752967211526095652966cd1214f4cd2a4ab16e2e4f4cdbb8ab166431725b9793c6e8fa59d4758d3f53d5251d66db) (br 106 (k 4 5 0xc1365091330109e4992ab9) (k 6 15 0xb12cc25eb1599724e94aa1a3c2332f55d66388fa41912478b1295ba2c57237686991525588f2ac935986da3c8115dba5cb04254b14bdb24a58a2c52f24dc223db6fd)))) (k 5 10 0x52963174dc9b84ee5a7e9592bab92d2f4932fe45706cb8ba8c26cb128cab8b93cd3))
(br 43
(k 7 12 0x26cb50acab27e9596322b3f4aeae296b1b6c274fe8e1c3574b4bd24ca689e60a2acb8ba8c558bd22ecb24d46432963717ba3909475254566e93b4c478db5a88f5184f5588f1f54a36ccd3f4a34d8a526d2a17b292645a92a66c24d9252909b2a5275ba2d4fd2149b136a32ad8a1aa8e90252a554b16713d9660c84474dd4489e62a8d7297)
(br 39
(br 75 (br 45 (k 5 11 0x4bcd50ed96a9254dd28cb12ceb9ac6aba3e9da8ea792f254b11dae49b) (br 73 (k 2 3 0xa594653) (br 65 (k 5 10 0x1522eb2c952ccc5364b12ce2de9d35543c7a2f6319753d83ab8a697a862ccb947a3f4b) (k 6 15 0x1faa19469b156b31022c52f4fe6a2e71749d2b2572f4feb2b58b34bd3f68d6ba382f722b2a9eb32d49fae51fa58cb0ecab14c9b2ee9fa5eb336f260ac92d4736cea26accab2e4b115ac61d5468f)))) (br 139 (k 4 8 0x9b1365594658b053f0b168c5458a025a97add) (k 5 15 0x36c39a9649acc51d4f57c370acbba8eafd2ca5abfab6cda325eebade24ebf9360d6695c9d3f)))
(br 75 (br 71 (k 7 14 0x471622f1622b0dc564e1bda972f45c158ec1d5665c9623f1b2364fd25ad5598d96e8a3acc274fd17166db294a36592b8f9cc9b0896089540489465b236c5d6a84e9956153c4ea25ba1464712d171b63f4d98c384dd97a7a26cb33c8851349d4a94653) (br 23 (k 6 12 0x28c51956c5146b9152519560e6a928cab4481d926a928ce25cb2c659aab326c7e9b66a86a9cc5b9792129e9bb6c59b35964dcd5a1a0c1cc9320e5e26cab2959a2e4cd0ba734a4ab9092b24d4653) (br 31 (k 7 14 0x54966cb28cfd3048c9c2608b4549663b0b34c8e16594660cdc36d964a81a4e631b6c955993625edb5a96214c9b51ca42649339842ac493418b1264930ecb6b9039b6ccd5996a518b328d2a26572d50e6ab) (k 7 14 0x6a98251ae471224950e251b14d0865464e644b2c08ec59794665a4c4c8ab1d596b326c264d5aba862cc2d8e6270dc47658b18e69dd0c1b88ecb8b8730a5659725b27a44a329591d3797a0c609326a94663)))) (k 6 13 0x4548549c6d8cb5988fc952f16636c8ecb64d439b8b9b66c9a961386eb32e6bd98cafcae4e4b4d92f4930955296acb8b9cc32c931384544ecb318e624ca61cc8ea3)))))))))))))
(br 139
(br 87
(br 98
(k 6 12 0xb1244d136490a6a96a5228e32464a24e458ca5217e95b3f13f534775193f5359656a245e9622e8d92a4e119a4b2328e9525d203356590a4e5195ba5c4a52164962548c9494bd205b315)
(br 101
(br 171
(br 85 (k 5 10 0x13cc99ac9721c36546770ee3ea4a6711e2792e438ceaaa4bb704c83) (k 7 15 0x14f04b4794e35946305153291a294a94b8b650d076102b8cea30ecd64fd154788f19c3b16d2e4397b50d0649d3f4574e2ef273f5395373204b2fa3e53a5c89a3c8720f164bc9720ede9d26a16c6cddd2e4f5855dcad529354b4fd9fa9a28c279468f609b756d2710e56f077b50d0745))
(br 147 (br 157 (k 3 4 0x2f086399dca7) (k 6 15 0x69d875dc5153fadebd8f5bd4f6edab13fad95bb7abed5e8d9b14514ebdcbd6fada9fb313dada7f9313f534c1bdc4cafa2a4bd6fada9f73)) (br 189 (k 6 13 0x11f6165d1349425dcd5b226a2cdd4f0ad90689c365e9aa6e2c2aac65414e65aa6a523354f11f1390929485fb3f) (br 195 (k 4 5 0x3f5152875b2427ed7c978978fa6f6f) (br 201 (k 5 11 0x24a8acdd1f56d5f11f4a5fa8ca2aa6a72a1937afadf3f) (br 183 (k 6 12 0xd1404ea449dc435154fcfd4b97c3b99cab2028f0ce4bf06d1b36899c39da8c97ae7ab09e8a94fd9b566cf369d93b4bee673) (br 137 (k 0 0 0x0) (k 6 15 0xac8b6b6a8ad3bb6d1d6d772b79b53c4a6bfab3578b4ec36ccd4bf1665dc76ddaf69da30b78b4beb7c3))))))))
(br 104 (br 96 (k 5 9 0xec73161478e69ba1a44cd994a0c46502949941d9064491eab) (br 126 (k 5 9 0x9d2ac97a4e8f89d254a92f8a92744e44c951a88f2ac873f09d2ae7e51) (k 7 15 0x8f202a1895ab852a7ea6c4d010fb37137a5a3e955193f2954d3891920d0a2ac47e6ec920d1f391561db2e9b8652acee2942e4fc774386d1568924ea54790d465214283384e5f1dc8f51cbc94a722768352a2aad25a82a4214690ce54355e2a10680ca5370fe8f24e69c354ab7))) (k 7 15 0x14d45424b394a59254925708c93358289192252c9609f44549f94a8ace529648c9545296094325e92a2497305c30d0a54c91e519830121a4352914a8f97a4a27ec92f546514c9435293358319044a734d33466906a580a2a5488f3348360939083ada2453906c170ab452aae7e91e51849b85822a4c1182699524c8cacd08f60b855a6ca54ab))))
(br 91
(br 105 (k 6 11 0x4849f1724a95a5194e4fa9468a424852780b7414c4990b4f1272f0830ed624e9266e89328c3f10c2f3fc7d72971219d9aa9293e27e5b15) (br 93 (k 6 8 0x375152944ca32548d5276ae851576084ed5dba55e2a4ba4c9496290a3254cb42c69b29d824b94a25321405bb1f) (br 81 (k 5 11 0x9f63d4f256bf8a64a8ee5393ea7d8c07ec6316df1f12e528a7ae49d3562b57) (br 63 (k 4 10 0x3745ca9a8a9825692e16394cb5ba53c9d37) (k 7 15 0x529832f07c3f27c4843f3871f4bce1a3c864bc549629d354b62b68ab1427642dd26c8fa58c52548fae4cb23c9fc994b27f0e26f2f63c8f53c514d52f91f57bd84849b19f86433077b64c5c8cd4992162d2ede03e4841fabc7cab93d6f23c9fb196753c9f23e4e97)))))
(br 83
(br 147
(br 63 (k 4 7 0x9d9577f1cc2ce739dcbc4bd5c8f) (br 71 (k 5 11 0x850fc809aa70af4c908992f269fab6bf8e61cc9e4bb2c93) (br 79 (k 5 11 0x17f0adbb0e61589e2d9a65dcbc49513afae6dfafe9fa8e9dab6cb) (k 6 15 0x5fc3389ecb08e258c615993278b6a59a65d8549925d21cb121b051a6d9a0d6d4e46093c6583ce625d5625265434d52e4d32ec7f2f))))
(br 105
(k 6 14 0xdd052e727ea9b2d2f6934ee7e5353f8fabea3126428fe3749e25b7b52d3b9fcbc5182e62c5f9fa5e28cfe4fd4d3747f5725e4fabe67)
(br 93 (k 6 11 0x2ac3fac64867e23eae8517d1d4cd9f83f07f574dd3f52e5e4f91f2d25e1f8dd4793ebd0b91ba4f23f16cda5627252d5d5f51ec623d2f55e964667f1f) (br 63 (k 6 11 0x47d9f4bc770963be4c5b1638fa2a428eea310a2d8ee51dec9e9354bc5bab8adaaf591c36d2af4526ed1b36c5ab7132b6aaa33639695b62d470b77f58e7658d475fc89d5e3f3f) (br 79 (k 0 0 0x0) (br 57 (k 6 13 0x2872f0498be5f4b47c8f59c8f89ab2f4556547196b2d7d7752c4bf26a3a96bba3f3b9fa8c97996478464bed9cfc9fcbd477b11f23d4763) (br 51 (k 6 13 0x12e4e902558c11453874e97a585f2f14b9793c8a92e8f5fc4491a4d92635826118d54347e19a358c609837a79789e24cbd4786eb04a914bd1a86adc652f3f) (br 45 (k 6 10 0x26f2f28665b173f13bbf92edba8c52ca5a6e5f51ca34bdec21ad383e354bea350e7e03ea38fd8cd3860c7cd54bd2e2b897a5d3b57) (br 39 (k 6 11 0x65cfc3f4bc962321dcfc5655d2f49e4c6082b4bc8f18d2e2773f4559246a8c8f81f3044b9925757c8f51d8c096418c69747abe15bb1b6ea350e7e28e5f4b) (k 7 15 0x47a5ea2921a69828ad5c3194624c7e28d96214bd32c31876419471f23e51d8d1e03697c96959563190647dec3b92647957931268f9372f8c647d2ca397a5cab8c152c4992cab20c63978832ac634782f92cab6582b0c6498ee35e9c870f2329925722b371454a4aed3a6f1f34f2f02b06d2e0465f3b8d61ac7e1f1922f926358cb31a3d473f))))))))))
(br 71
(br 75 (br 101 (k 7 14 0x12114b1f6bc294b925b378f4bd3f5bc2556a17c835c8809d4899b65f529577b2729f852d5d5b4de3e5053f56d37b79579305619d474bd3f21eac730676dd1d218aeb78b9448890589f90c3639a8c1cd6a559721d54b27) (k 7 12 0x1252e896ac902e12aeb7a7e25b6c42a3e1f97a5f4a30832fea42f8db9314658d445189d5898b97a3f256c8812952f1474b1e5056aae40bea8d3d2b465b2465c2951325045f03a8eeb12d6b3256c972494912e4fd079255026db06421d45f496521d602dd)) (k 6 12 0x24b263aa4b7b52c1b8d63b90e7313c339432b7972279352c89d7e7e2728acfdb7bd8d12b4cbb78c9344adb1a8c9b2de9386726f6fc996fd788fae49b3767ebb))
(br 67
(k 7 13 0x3f43f2ac60e724da8cd51462da4ecb1aa1aa5f2249b5185f6585ab2c5e32e6f3f0d5a787ed3c4726d467f10a6a92a6e936298b914c9b518a365c7c14c1791d722f8bb4dc730ece227ec53e84cb14e13550628cd54492a6e93f65cbc5195a4952f13667214ad02e42a8eb21bb2f3f52521468a8cad9a82e65e9912efd19cad28d022ec6895aa3a389f9069713c5b1569ba8d969f)
(br 63
(br 75 (br 77 (k 4 7 0xb92c43b90a8fa7ea30b65327f43) (k 7 15 0x99494c121414f7e9aa4cb4c49c9d3f9792f158939769fcbda71f84b4adab34cab24cbd976831fa38932415aa2b0d526456471268f88e058fc24dfa6093253aba860fdd08fad9277371b2470da8e9324997d46b9)) (k 6 11 0xa19353745719c7793e4c23f63c9a8c37726d310515c70a3313bf8ce2546b2e5463653b97a873f12f50e7e4952f19e4f5b))
(br 59
(k 7 14 0x52bf54319d3f0da528ab44855b452a56a8c2b4fd3386e4bcb65dc9cc991551b4cada9e9f83714d460dd272db2c5592f47e4a10233a87291945daadfa1b258a028c9942f89eab5185497ac2a9b2f294ab27c28c9dcbd138ca42435b270cfc4be8ab7a7e4fdaa55d5d965042d5faab9970124b29484b16e8d547d3697)
(br 51
(k 7 14 0x1125f13c9b374519212873f49d96305ba13c854dd3c44826aac8528d8b2f09d32499295124fd153746cd345dd0c6ec94853f58a2726ca8d43214fd0ca2fb05a2327274fcd3569134dc55945b7a76a3ab6afa7ebf95ba7c9cbfb2e50e9e9b92965f460ba6aa3659369f)
(br 47 (br 105 (k 5 8 0x55d622e57a2554afd27c629122b81c94a49ae4954ba8cd5) (br 57 (k 4 9 0x1f495086972a1b2e7e4a9ba304993769697) (br 75 (br 101 (k 7 12 0x1472147c5494a53d724b5642a4a52e72651f4c486f68351c4f45b25906a1e3c2e4965ed072f03caa4a338860994fa2f529455125ed434192156d7764dab5eca34bd733f0a54bd4f25906a3853224d5a274f9f9476f) (k 7 12 0x55d434bca30837e9822247d51b6451a0ad529e9f93f454711468ca16722e4b12acd928e5e4bd1527e4a56cadd5d7728d3f7eb146090a6a9463f58a950853065e406ae24a97d2e86b1929505219fb74b1a3e28e7e52cab0a35eaaf3f4ee869b)) (k 4 6 0xdc4f10aa5dbc24f4e9b8c5224b91b8af3f)))) (br 43 (k 7 14 0x5ca0cc50bc9b0b52ad1349c862db2ca30a61f8368e62cae4712549b13d46178a320c5a8b6499065193d971f136178a69ba3e51cfc5d8bb299a64b89325c7ea4a6b05c4544f3588c3152e475196527e974ee8656d4f4ed969f) (br 75 (k 7 15 0x14b58ce71f4fc9f13c4989e53d2f9f93e5305d104b13989e2f1263552f27a7e55e3e4fa8683326a1856d06991c4634fe5e2b68324a5316d9350dfa17294a1a532ac5b51b141f93e28d8a95101484859794f5cd3d4ac537e890a5223a6f2f47e4a1254fb1e97d2d3fa190116c3fabb7453c4759e5e0eb7b64c5b4f85b1cc8353dc747d379f94613a6a8765babb2c28e9e178b7a6e3f0be3e9b) (k 6 13 0x18c9b2863711f1cc5b24ca61cc2e1180e58ca535a8c399972706ec9946d3089454d6278b63199326c635da4e6990647))))))))))))
(br 91
(br 143
(br 89 (k 6 11 0x5315c27c6932ca61d907273860ff7360c829b690f0e4e70fb69d85cd5b4ecfe25c9ede4312e97a764d4d547459cb9aaf7f6dcff2721823cb93552f572af6f4dd2f15e4c62952669ab4b) (br 109 (k 5 8 0x14a60d5d6f24e479fc464952b54a2f9016eb4caf) (br 149 (k 6 11 0xa3272375776f2c61f2c67f1769715aaf16f5292e4bdbad351c27443b55763f96b74d8b2d6cbb17635195e3754d69d5ca69822e5bb27) (k 7 13 0x2475758c32cff27083b7a6f4b07e3fa5c4e94e4992ed31a614690a0a97dbd475d851dbc7f25cbb146cbabec61bb6f0d1316dea316cd315a3698aaf1a697a595b0b558cfe5db745d95ec11969793a7c326b187e31577575bece1725dd9e4e2e4a727da6578ec4a5614dcd568962344d523d4a12f58d4fb7aed4b34d2728a9bd5dba2ec7f16d572be4677))))
(br 147
(br 87
(k 6 14 0x40521424c917b4ad1e4e61a0777b63d2b27e6e14152a468a9dc2713c52a2a60a7e52d108f4dc359767709d8f27d2b6892219aa5809b654ab4515293b93ea69298a92ec5)
(br 105
(k 4 7 0x27c9690add25ea793e47a9447a5d15)
(br 93
(k 6 11 0x7f26c29c9397a9e1f8934b48747b463b0a76e8da23d2f4269a52a2a770fe5349747a9f2b10a5244e296e6969265252d9192e9f)
(br 51
(k 7 14 0x1fa92d9c9ccdc2748759a566d84ea1b0536d3f7f2fe4f13e6f1dc6e99621a932b4a527566959b636d210d62b4f89e214df6f36e27566b3a5616c65ae77b4fa9616680ace4352c9e37d3c208d62cc6b29c9e6d93e37a7605e8516d3b1a47714ea78ee9f0d23b93c76354851a44f89e9312e498bc2ccc53749fbd8dd3144f219dede0ec831ba4f89ea58b677093355663b8b66d8bc3f2f)
(br 45
(k 6 11 0xb56e94a9f13c32a7adb1dc49996d3a6f4f22a60d056ee3c6dcbc17280b2c8524e9e1ba5c8ee5e97)
(br 39
(k 7 15 0x9f19649d3c65a568f0a6e185991ec111e65a5d4d375230a4a3b7f0da2f1268f598ee6df0c9da47db2193b36c585733442b59b466ddfc68d9ccd8967715759b6ed1ad6ad8ee8fc986e9338f4ac3452b53cd6478ee1996763d2b1dca625dbec61964790c68a7a47e4c7758cae7f)
(br 33
(br 63 (br 109 (k 3 6 0x14f26572cb4b477) (br 59 (k 5 9 0x2b62a52a4651d666edbc6695280d3cb7a92369324091f2f) (k 6 15 0x32c4eedec7acea789332d1e53d5b55d3b15b55d67b095b55ee62a50156e4c9de8c428d383212948b121c95a48ae8ef0efe07cb915c262af7f15b2f59c2bd3f6e5cdc3534874ee8eb3))) (k 1 1 0x8f))
(br 27 (k 6 13 0xfe6594c3b15c6f25e3791e0571bd66958d77f23ca72464ac94d1549b7d9cff7b0cb14cfe4787f29c8f4f92b32c9fbfd8d4b) (br 21 (k 6 12 0x8f4bc6f065a7d2b4dcd65391e29c6625ad5ac64bcaccb27d0636d2b298c10c948d9329b2c69215667f) (br 165 (k 2 3 0x29cbc93) (br 177 (k 5 10 0x9f23ca785e3b91e2e4d51aa3f23cd6196b91dc6f0bc264ac771989d23c9631e774aca67f) (br 213 (k 5 10 0x478df7b17f32ca649b4e2152d12ecb24c478ee2cd2325d266594c4ba463f0662b87e299bef67f) (br 189 (br 63 (k 7 15 0x9709cb90bc8683e32cae6a93a4792c23cae1b04b0bdba918836088c419bc68972538cc6d8db23d0a2a4ee659ac10e348ccde658ee17acc809573b84a93e46992b31b4dd25d736594c6092e524326fe1f69c8f2520b95c7721d6693) (k 3 5 0x9323c0f91e43cbc6f)) (k 3 7 0x2df3b1dca6498967f))))))))))))))
(br 177 (k 0 0 0x0) (br 163 (k 5 9 0x5252d61d3b52ccb2568c946435254b55746576a59a72f) (br 167 (k 6 10 0x14963d7308f2e6435715a55c992e5456e91ed309f4b976578af47a334b057ded9f5bd655d84e65691c5501ab9294be9632e8b37) (br 171 (br 151 (k 6 15 0x5b6bc4f6f69597c2577b10cbecb87c659bd370cedb9ab0efc395a8c4299621a3c6da5629d467f52c3b89ec797b28e566dabc2954d376566db4c4deb23068abb) (k 5 9 0xa32ec8a89d8bbbff0d23959667f0cb4b9768f1154971e959b6af)) (br 179 (k 5 9 0x526127e949a28506df595165a4b70f2f30e4b6de9bb4ca2a134b) (br 183 (k 6 12 0x13b0ca65c8fb0a5c4ed096883b9b6430d15292f7b6595aaf12b65d87aca12374ada2aeca292b84a5a92b4c4ed461064f946d12b4bd93e3b36d2b5791529497374b9699454257737) (k 7 11 0x26ecbcbd7f26f231495665f2b32e9b9374b656c7ddd7306e5d83b98aa30f9660ce9f61e6e0bc830d25303e4717d374b82165e97478ad1a262a2a7713cdb57d2cadb0e4bd7f5dd9f61e6e4de964dd771de7625b375cd3b6ae56d3)))))))))
(br 143
(br 87
(br 101 (k 7 11 0x23c874dc3f90f275bc335193f6ee078a70dd574dcde2246d0e69743cfc11e871bd6f9fe8c64d274fd231583f8df570de4bcdd3f12f2721856f27274edb35bce6b3163c3aded384fed6ad96d3b0ad63938ad96ca34fe6e9f) (br 151 (k 6 11 0x599b73718a9709b92d7f5989e6d976a71a24793726e9d599376d94528d2395d5ca6a761a28f206aec3884b44294eead11eb336c62876479b92324cc54bdbc4ada34dc4f5392ed3) (k 7 15 0x2cc59a9c4ca5c4a54ec114b598766da7f370b3254d14c80b9669d4dd25568ad5856f514772cdfa60d5c43890a0a8cb24d936d827e844d75254dbc9957d58e62e69ed15614a537a5adeb39293f1235993748e7e95b8492a3260b6d5a24efd305a28f24a13ad1316ae272928dfb727d3f36e6e23d0e24a893054ea3)))
(br 75
(br 79 (k 6 11 0x530fd8a6e972991296292a132535987e5cbf45cb041cd371958a53c65225195ca8c5c98f2e55d61c60cdd47a59a72f0930ad3dc993f2d85c90f27b18c5926b94a49695d6f4dd46cb) (br 101 (k 5 9 0x63c939393d1909c4dcdedfa5f5721260a4228e333f0e6b3) (k 7 14 0xecb3a56b1e2c271fa609bc1f1fc60a4a6a92b7e89fb5495bf499ab8ac1fc92a726a9fa6f2ce59d5c57931aa9b89ab54fdbe9290e22bdf537b58fc2b82db5537a3ad63566a194573785718c771bd0204d2624c471393f67e3b87c7f0b6319bc318df4b39a8c414a3255aa4f52b7ea722ce4a8f28e12f2664cbb20c519a72b2ceae091598ef371ce972f)))
(br 71 (k 7 14 0x13f0b5a476f5d8e6c98ada3a97a4b6f64da69fcdc871ba449829f89289dbb2963721ce6279a665c9cb18488fe9089fadae695c9c4864f63398d5a58399268910aa5375a6226a2cfc8c93ca3a7e376128eb6cb1cad4606d6aa733f1832b27d76a7) (br 67 (k 7 11 0x4ac6e8fe39a7c7e9529ca6e3f4a3399631aa7ea8ccb146659cd4f3f09e9f967b193f13d3f4b14636854a8d126e966a5d5c68d121b67e405ba4fd3ebb0cb39892a64a6afead3f46e9123f32d3e55d7727) (br 63 (k 7 13 0x3bcdc4166f3f34d631a69fd1c138ae23815ac6571cc92cdc59d7311f265deec60a4ba7298899b653bf85c8ae39a6f6b5fc7e16c2b58d972729a6e9821a74dece31a57575d8e158c4f8dea3a6ecb316a39969bb4f5728ea316bd3a6e3f9f8a6a8ead92bab9ba9bcbc3f6993726e3f1371fa8f5705ccb147659ce4ea7) (br 59 (k 5 9 0x14cd32ec4de721cc817e8ad51e4aa32ae2d8e61b4c3aae9f87e8937546a70bbb794f2f) (br 55 (k 6 14 0x4dc299a65dc9c6081d83f95a6e31d5d76a583f2123059182a32a39f858db35ad674de7e2ef3f59f265d863a5a8ce627e6e8aca31ba3f4bda655cbb1ce4ea7) (k 7 15 0x27a7e69a8cb78d39fcdc271a69b91c2f8dd1f95713e5e3044fcbe1fa562389e9303f13d26355b65b0570dc5f0fe7e4fe566b2c64fd4d2f8cd6e89e635192b05f59d7749ad69a9025dc9ea3cfcd339a9c182379ba7e27c3194a9b16b4d47e0f94a8325e7353aec1f93e09ecb0ad304993f44f298829b653bf80e0a76b1b94e126c1374371fa7ce60569f55d7727))))))))
(br 87
(br 155
(br 151 (k 7 15 0x25bbd144854ac9f0d93259d92a0a2b2a4c35054965a41529a891348d2d4a470c1672122c696aa2ab456a64a4af639b2e136f0db4ad8d5864a9ea6a29b7b2949748c89e3c91acd2b84a0a1dd8f2ccdb4ad059c90596d5c4ac9f8490994a5a92b4c36e5aa2a129a8b336caccb64b4b) (k 7 15 0x1414a49dc24ab94e545575986d21296a0b572d545568d129cad4790b3915a6894e5ecd92d6fe47901b596b23d45364b59c92b36eaec10ee3048f59884a834d305155698b251593a9096696f92aa22cc9f29a9299a9edef66062daceaab99aa8f0f3627fc3ad9590ee5990e4fa7ee786bc7cf416e1268982cd15f55ef6c793f05c9886dec2b1ac4316dc36edb366c60a2b6b8989f8854fe4e4627e76cb))
(br 159
(br 151 (br 171 (k 5 8 0x971fa6597c3f59248952a71a2cb91e65aac82a6a96a43452329aa5a82a56909a761) (br 147 (k 7 15 0x4f6faaad6d4b0915b61a1934897b5b94956771124a99764d516897b68dab5451348d6b6595a8f04e61abaabfa35b486d26f6a5b8eb599768d6b64c8f71d5fada26a71498695a9ca825265a9a94994a0a345fb7f) (br 83 (k 7 11 0x4ed132438b1c289c349dca5452127ea1a3472b50e424865a2b243a7b0d8c8c9ad74362ca1afee5b169dcae537717744e1a94f1c7ea12a289dc35459089d3048f30221e770d8c9814ee5289e5c5492144ec2c591944cac992e186a8a425454ee5387) (k 6 15 0x32d232cc170cb48cb3bf8cb478891cc48ada5db44c52b48321a94b2cef770b3bf8831a26295a419deee6719610d515094a4ab3a8e644b2cfd3b86ca82cb224952f99732d1e17d8a97)))) (k 7 13 0x434d129c4e6fe4a545b591ead29e2b51ec9a722a2a496a9cc3515bf8d1b5b045694e4f4d12b51e48cc51a26294e756fd7d4ecce5b4c5254d14f6d6fd031592aad864223cab5be729aa5a524d14f6521cc8f2ad6f4a6122ac9d4a62a385234a4a5226c91b34d25264ce61acb))
(br 167
(k 7 13 0x10d3049d516ee3152f4b34c2b6b490321b08fd4168a4854555d5c3f50543566a68fd4be4652cb1608fd27ab0a02cb22ac518280ab6fa296b30b344d4d4552365df46629a9cc34979fa60b4425ed1b0a02cb1237eb14ea15b4558fb5b2c65d5c91ab72f4e6a222a8113264a74ab4359b27)
(br 171
(br 161 (k 0 0 0x0) (br 85 (k 5 10 0x12f271b751ac65d9dc3b0d193a4a8c8974a84e534fd28d8a91dec08333cbda32b) (br 78 (k 6 12 0x10637accc5099385666d99c84a96257094ece1909fa2954da2a9c8707e95b7d598addb913c78ada2b6127889254ad6da56106b313d8f4acdb5fede4f4ad13cdb4ae8b27) (br 162 (br 151 (br 64 (k 4 9 0x24b015b5614f4aaedc4f15a53b6d2b) (br 36 (k 3 6 0x22501254cb2b4c5) (k 6 15 0x1857eacc59a566db054d48c09e93c94954f50113d92a27932e6cbd2d666dc836595a8f0652253d405666da565698a1f2c29594e80a7a4a9855cd614f5966295a2d14aa69b659a563b))) (k 5 9 0x167bb5cc59ebc3bdbc2be9ae4d4b598651dcadbd8b3b7a568f)) (k 7 13 0x89404ad254cb3452b16695a5c0ed4abbad23152e6089e6d97725cc1959393074b5995b304b332d8452ab660a2a279b6958d12b42712a89acd8f09e44c8759d84b7cad1e2024aaccad4acc789e6da56304a55995a62d86fb27)))))
(br 175
(br 147 (br 138 (k 1 1 0xc1) (br 96 (k 6 10 0x5ecfd8697b36e5255dfc2b8bc44c9559b1e58849accd127a568f11e65ebc8292943566c786527a56a7) (br 145 (k 4 7 0x1217ea5f3d25ea69fb45524ccadb39) (br 82 (k 5 9 0xb33f4ad10d3b9561dd8f2ccdb3993e41b2c4f5661da568f) (br 89 (br 165 (k 2 3 0xd1b072f) (k 6 15 0x1949641b8e5393b2f2f64edfd6b10e2587641b2c2590a64a3c4190e478ac23c772a4ca19c93105c9a3d923790cbf9965ac8fc99933469bab095258a9344ba485056496b6d8de73)) (k 5 13 0xad1226d93ecb23c293591bc935f56bbdb6e278a76d8d14fa574d)))))) (k 5 12 0xad94a59a476f52c8734c15bc9afedb68cc12cf4e3998752d7614a1d91edb68c4f4ada6a7))
(br 183
(br 147 (br 149 (k 2 2 0x5ad3b) (br 157 (k 4 7 0x32c66a4297b56c1acd8f) (br 177 (k 3 4 0x1b6cb2aa92dac8f) (k 7 15 0x13ecb5fd6b0fc8f13e149a295b949455361a55dedab32664eb6e3a464949fb99cc94a1a32e8a432ecee5852555492dad7329b5bcb8771669709c3b13c19270c3525404d15995a6720cbb4794d27d5b48c224661d8de13a6f218e6b32c26893c1127310d66224ad336f62736eff2f)))) (k 6 15 0x2b6a1adab0a56aaa4b971620ef976590a2fb1444a56294c2a9639accad21ad12429294560e524b1a25684c5ed96832ed234acee2cc8f1fa568a362923689dccf77))
(br 147 (br 215 (k 5 8 0x435291253b97f64c7359a5626b25a5a3c8694909f45ad98f2e6bbace76cb) (br 199 (k 5 9 0xc164d7745413f3b65a742cec297a968f2c6bf91e95a5eab092ced969c91e959599792f496970d) (br 191 (k 7 13 0x56cb6d5ac6cb02b90e4312a73ad89793b9312a829ce76364b5a5acc4356668823db2c69fab3b093c52e1ab1e8c5298247887414cd598a5e4ca59d6524bd56524a6d2d6386dec868b3224cbb095adb2d72b) (br 157 (k 4 5 0x1a329639accb9b0e9f166a7) (br 181 (k 6 11 0x274c2d14aaab729073275666da9c29523a28addde527719365d66bda3dc76fc56e53b713da2a525dec387) (br 195 (k 2 2 0x584c1) (k 7 15 0x17d23c26b65a5a72659b249539c0e5c3b864a6ab34794f830b32923991e55a5277adb765f44d6b692d2f2e52c29277ade9f7e272cbd6f6f7b24acbaf66d98329dd774dcb29691e9ca5e5db70b64ea1a69e8c4f1498697d60d519492d4d53d54473b0acc2b4ee53b6eb77704e72eb327a9c8becf53552f2f7b74c9a8ee9fad89fc2a4626a4a696b32eeef73))))))) (k 6 12 0x95a9d7f65c11ea2acc848b3a29deee5159761cc54b84c982b313c3b8b64995a51afedb04b5fca324db627a3d4f4b00323ccbaeecfa763b68d8f13d2b5389923d2ed3))))))))
(br 151
(br 71
(k 5 8 0xb91a670962850ba4094abd3249303b18d8f4fce61669f9cc9e13d2ecb)
(br 85
(k 6 11 0x32c473f87e2147737dec1bc76118662f457933263b93c0fc7fbd83b99c7fc9a5c428ee28eb3dcd931dc9e1dd3e379cc214771d87763c631f8fe4fa7ebb)
(br 57 (br 55 (k 4 5 0x11256a145696c3067e4f89e93) (br 39 (k 5 9 0x5ad5b4ef86d9d84b0ab660dcc2f566a690d1b5453f582515bb3d0489aa42a6487599ba77) (br 79 (k 3 5 0x42b74b3294c1) (k 6 15 0x28a1c2a94e4c9869aa0c6655c974448cc409aa2e90486972598c6b11068731e31b4c4c90252866c79935253b32db39f9734ecc6599fc3b9661965d21c6e94a7763c43acc6998c5e0f)))) (br 63 (k 0 0 0x0) (br 105 (k 4 7 0xee76abab470a732d07e4fa6448aae85) (br 93 (k 5 12 0x42a5a5eaae55d7fe187770c5e59f66374c1b98bd1ded64fa7e3b) (k 7 15 0x6321c9f1bc0ed29204d53b88e31886a523b1825ad35324763f03cce1668525c931dc2b378812753f7b07612cde17a3b10a27cee4b1ac098d6933386715e4c12e6e8ecee18c33e4c564f21a224ca0eca56a93a0ec1d93c2f0b9425016a9fa6f4b96d4b)))))))
(br 159 (k 7 15 0x5c6c2c119284b5490ce41fd8207e56a5a7f6a93b24e7221a677edfc3f6ffcf1826a8ee355395065a0d594a72a0cb4565edac4852d42885a497a34d268f1211fd67334df99ac7aee43f0c3fc4ef624c098569f57d770bc90a3c23c96598d67fc9ac607649857931fc9e03ec92a4e10bc7f2d90d24cab2126091f770ee498b78f51d2e13c2f1fd3759d6309e17ddc8751ce6cb) (br 79 (br 101 (br 45 (k 3 3 0x214a91ba7f) (k 7 15 0x12cab24d7f1fcb38abafa8e18c6b2a6b63f95b2becba6f932becba6ea3c943e57f7ebfb1f7b12611b263feac4dd5bcfb1e370ce067558962b91e6d90f5f4dd3b63f262b0d6af89631d8c5cc7f15ac64f)) (k 5 10 0x5fcd32ec3764aa699356993374c96083fb0539414dbbf9fa670ceb5b1e2b10a49992699768f)) (k 7 15 0x3baec730ab428b6675ac5feb656c9b0ee4dacf5f2ac4fc9827a14770324575f21d56cb59859a152d1dc226ab12c5baf90ea3b2f5e5edc36acbb16f3e166b190ea3b2ce616c7721a9b863609668ab2c609ba3fc79fc970e6bf9764b87315f659fcd325cc6278c103cd7d969121432c85af9cc10b5f3993c1935f65a5a7f25d661a7772cc9795859a145daf4318732792ecb24f1e8f))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, true), (99, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
