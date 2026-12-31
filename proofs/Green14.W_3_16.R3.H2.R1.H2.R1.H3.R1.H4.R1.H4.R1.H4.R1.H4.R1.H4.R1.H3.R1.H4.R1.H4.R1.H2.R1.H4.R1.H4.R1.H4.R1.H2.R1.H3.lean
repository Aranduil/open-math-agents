import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
    ClosedState 115 238 (0x80042000000000000000000000000000, 0x7ffb8808800000000000000000000000) := by
  exact (br 110
(br 128
(br 96
(br 153
(k 7 12 0x1bc3316d4b23e6725a9595f8fa2a89a365cd4b57d13ab9dc27e7615f13b995f5ce86a7a9695d1c07d1622c6e218b68794643d1544d2b47cce57cee1ec571d4bd2acbba34a89529f152b12868a91ac357cdc2c28f4accb91e9ba6c4d92b9a9dd5e2bc88a3d3b5589b2bd8717)
(br 139 (k 5 10 0x50e7e7f22c44d1e959374d8eeaf43d1b14ba188da6e8fb194589aac87a368f94343d5ec3) (br 97 (k 6 12 0x1134bd0b27c23e5e8fa6ea1a56af2aea316695a176311e3b9369585b4b92b57d2c4bd3789ac685a9695c3c4b8ef1b) (br 167 (k 5 10 0xa9c3c838763b9361dca6234fa4ca8c899078daac879169f) (br 174 (br 69 (k 4 6 0x579475726294a8b4b58d1b) (k 7 15 0x12d225495f5314d5590d2448f3110ea28ca41fc9157a965147f4b8772cc9b51a36992c61f67e8d8dc1f6aeb18889f54555e7ea5a36450af9f8e63fa36530afabac655d459fa9626636610fe4a6ae57a3e266366f)) (br 181 (br 62 (k 3 6 0x132af2a4ab28cb3) (k 6 15 0x10f28d1b16f52d5e9f84fc4e1e51a3683a644d8ee1fc7319c3f9dd32838a444d7350d5e4f946598dc89ac6a9a86599143baae9ba0e530a2a655e559666121e8da0e41d166f)) (k 4 10 0x14b43c9db12a3a6aa6a1b2d0fb2947d1b)))))))
(br 98
(br 131 (k 6 15 0x12d54cff791e5595a4a9d2c7358d570bd2c62a52e3e2f29988a8c4465a4562e8fb4c4b52b64565a0a2b1b28297a2a3a97b09) (br 136 (k 6 13 0x999864554e9109792a915190a59184266a31ecb2a120471302b6848cb51530247a27355073221a910918aa9a86aab951636da4915436b299099589862656669053a66a31c495589996053329) (k 7 12 0x4ad3f4cd0f26e29a56a792b4350947d15a19294251543ec222a8fd0eae4a50d43e9aa304b4be53e7650a644cac481a0823e62b0aaa96d957a132b4953414c69a1665e8855054e55a64b0932b102f0769e5754d514ca95aa6531b)))
(br 97
(br 86 (k 7 14 0x1291448926417a8b28cae22aa3d0d0f44cce1322ab4d0b26c51a3f352366e22d0f46c8d8ba3c23c67ab8a39b9bc34c733346988e859368da2ca3479dc4693a4984e63ed31c48d4489948abc42c8d26d462455ea7) (k 7 12 0xb67f27ca711a9a83716c6d388feaf25c589364e93ed32125453558d6f579434d50ba5a662cd2b87cbc50d4f47d1e958995d45ed854d538ee4d9152571f9ca8c4b93225d7a4e96617a7f16c6723d4e5191f2f4b328ca7a189729c6728e1628da71b112598af20440a9cb34e92210f44abca32cc1f491579365194ebd4c92a1c423cee9b92e25d4e9915e3ba6e43d2e53ca44ae7299a3687c5d622c59b11))
(br 102 (k 7 14 0x14647d3d5d11f414cd1708b4cc49c5da6389411853385ab45652f5051114288c2c7f58a9c51a0e28c49c14a1266309a55aa91a656aad510a1518e2244794a50a47853a449994ea18895ab30a744a5e5682891a34cacad888a334d621173494ead2c552af) (br 103 (br 87 (k 6 11 0x45d4129c36912538a0d144dd5c7f4cce452d0f5048b29d422b53247d2b1cd6344ca75897b1114e29d36a3) (k 7 15 0x9708326d3248a8c3fa1e488f61fc918391e2648f46d2e20e8b5044da6546b123646c9b8394658a94265464fd1b58a9c2d847d1e89a5653c6c899264d94e1fd47075eaa42a4914c91e51aac4b93246d0f8b94e1a69b10f8ba824ca5c8f29ca358ab451843922d31cc8dc3c43a8d323e91b8488da8d4eb3)) (br 94 (br 83 (k 6 10 0xa9102549fc2d8fe99a2c1f49b36af68d8fe97132509521bc8d26481284fa2347f43936a308d4c9622c546af) (br 87 (k 5 8 0x7f4cc8d2c454a6648932ad03ea3512488459328f58c44a1a6684cbca3) (k 7 15 0xce7f216222c55a83a6c23c674ad138da6e8888d9fe0e56aac2447d26eae26d2ba38994260e22c7d9ba8cb30ad41d36599561c4b124499519dc34ca329532458a32669e166990fe49a8d078489bb4c8f26e2e9710f4d88da7249a6509598ad5589315d4687))) (k 5 12 0x3ba364dc9b1dc754791b4b90e990ee439bc4e4eec3a8e27c8f1866f332228d952b09f509)))))))
(br 132
(br 131
(k 7 13 0x17328ca9294a747c204918a8a79e83fa8d278faf4d307f26c4467292b4d275e956cf152cd09d42a765094e8f97a29d152759a146378ef1f69ae42a47f49d9e4d892b3c872ad2726da65cad425f611c48fc94a88e2a09744f956692363a25697a4f415c5321423ba3ea32768f98c5349c73648928924ca4ea15c450936915e899146aba4a939a6ab11551adea5a4ea72f622c5)
(br 136
(br 152 (k 6 14 0x57b24ab2ccd333cc52d4bd11a4cccf47cd3488b25aa8c64845522b32758a5a9c427586679a65e96a79204679565a9a629cab6297aa1) (br 143 (k 6 11 0x34c8357c4a96a4092220c9d90248b4d5f3be1428cb56199e2bca12d57a62a241dca745e66b7a968d89d9dd1769dcc2d54e61933599335bd4b5794b2bd3351cac5a93e5988b52d6f53a2f4f) (br 161 (k 5 8 0x85a6c8195e57e66a718ac2992a795cb999d2723693a96b7892a9d179991794a172b) (k 7 15 0x4bd3325e8f27699942b324e2cb3f4bd3b2cb415b4a0c752562862a9c62c9d17998aad4589316524fd2f4ce172b2069fa9a9d973205579985aad33f5bd4b46ca8a170f4ce574f16653a9e3c91242c339464c912c518ac33365749))))
(br 141
(br 149 (k 6 13 0xcf314a4d845ace5250cda0a52991243fa1e3994c559746718671081b492229e6687a145d464d04575389759897418a0b14eea3) (br 143 (k 6 13 0x14f53d05651a48d0a14c54ebd029dcc9ccf54f53b2462b342a50b5ea4e29d292f58a5ab3c3b96a28d9e93b4ca3a4e18a54a869396c7f538a31fd0eb328e2264e1667f3b9414c54ec3) (k 7 13 0x24d2ed3aeeab94e3bcf4538a110248a9c53e067b6713db3ae22cd22a0d245388fb3cc42061699a52314611c4b31a685a4455d4759d0462a167710a45d1e83141858feb69412458aa79e86798a94a3d3311e8318aafa9e634f10250851d1eab30c338bea3a8c5a98655a5c559ac264a34b91eb30cd2654242b028197a9da9e7a22e4ba3c61a9c9e9ee6343)))
(br 146
(br 152 (k 5 10 0xa9274a1153291934d1528d0a9b8a9a948ce5c529cd92928722b4a1ebd) (br 80 (k 7 11 0x872d4ab2bcb3aca64810a92cd0a4788dc493b50d1fca9616c447e86faa6b246490220546565851f493b48a353e1e28ce233cf62acb92bd1f1d1665389710e9b1dd1e248a64f49b40c4f1dc5aa5c734e546bd) (br 64 (k 6 11 0x1565492e44854d3d7b1cd462e687c2d32bd33428c8b5c99a4eb0c389722f50347ea22148fd8b42b0b24b5) (k 7 15 0x64a531f53d2b29a3a8a9a174d5657a94a3a2f552475722149d64dcc2a56695c3c9491b5519a43d61648c9468b9326522e687ae4c98e8c92525848d4be9ac0ae2992f6abdf50f5e9842875112657a768fca44ee53614c8a9348cd2d447aa4851a63a468b92bc46ec5915859271))))
(br 81 (k 7 13 0x13159a928690d4c69f2f03386ebba3cb3aba8e3b95352caf2a33353820d5246d2d6b4ed339cc7c42ec6878a7a595e47d779ccac25299a628f4ac8347d773384e6631543460d055067a86c7457a7729266bd89128495e7cafa5a8f1f5388f11f312e71d08915d1f1f23a9b2ceae1038ecf5394ed292524994331216bba96a3cad2f43) (br 151 (br 66 (k 5 11 0xaba65732867ab35254f27b43296338e65788f19da71f21f2b) (br 61 (k 4 5 0x24f434c42e55e69c7d2b) (k 7 15 0x2f5710778fa5286a6287d3459a92a1a9e86d853925287861c0c730eeaf34e3e2bc57c3e5650e4e990ae3b9032bd4e939242b9032bd2b3b8a1abd4e9394ca1a62a781b886b7a96a71ccaf28ed38f90d9597427a8fa1a6229c66abc19a8f1155e4fb4e3e9599c47ae6a1a62a785719c778fa5671))) (k 5 7 0x4551753cc2a9e9e94d50a831f0c3416665aa8b2b)))))))
(br 136
(br 72
(br 143
(k 6 12 0xabb0ea5abc478d65986f57d4b0f2d31a7973b8cd4554b9b9414d5318b88d57cc54d54f330ee678ce2cd0e324c553c892d54f1b0af29d125547918797a4935505551e4aa8f231d25324aca741d9327)
(br 138
(k 7 15 0x1c4b3acca718a6755509d28cab398bb7918a3348238a7d32554b0aaa993c91229c62912539f46294e512e653ac25e98a6699d85a488b9dc62e1433b0a4ce5a8ba6c989948964cdc5cca49749f4d859dec9f328bd56ac233ca71e432964a49a4bd93e9914e8918a5e99f691515957b27d364c4ca44b266f431174bcfe398a7938cf2f51629c895754707)
(br 133
(k 7 12 0x13f55d4b0975994f27161504c98ecccab8794dae6b095956cb45196640d4f2f12f28e7e53cb530e1e30ca72d64e99cac2b65a9793395a374304dcdcb350e5a8e84dcde4e95c345cd61147431a73796a5e9589f34e4f0723a9792d4beaeb19a6458a79dc5765d874de6713)
(br 153 (k 6 13 0x32ebf8ce65d573ba2e4794f5b22e9396653d0c538aec3931abd3c3154329d51a58a7819171c48d29d9a314cf29e4f3730e8ba6e49d9e28cad53cac53d573b8aec38c550d354ee2e3366f13) (br 103 (br 168 (k 3 3 0x44c64cb499) (br 173 (k 4 7 0x12b2628ec9d5752c8ec3d03) (br 188 (k 4 5 0x29cb32629dc4c89cdc89a7707) (k 7 15 0x499472b27f1341c4c51d349593c869a485d4487d22ca764d944b59d47531348f22bb655051d649124ced49ba2683eac8998924ec9b2e8449e868da7649d3f43ca39591b4fe2644e6e83e5c89a0e1a47932489526cb8d056ac6ca22c99524d22d63b83)))) (br 86 (k 0 0 0x0) (br 60 (k 0 0 0x0) (k 7 15 0x2548912a5925b0d2cc8f0b5a88b1127a8ad4bd16ab33f917256839ff5630d1735844d952653cb516a8bd970630cb545c1665a93d46f225cc328c8727edec505951b40d0d5191ec9564a79649962a9c4c91e4d4d316a8bc9c45c8793d2c9bc0d0f62881b154f5b))))))))
(br 100
(br 135
(k 6 11 0x146298be618c33591f3717b4f2666187d1a4cd92a9eb317a609865191e59a9f3115e618d62c5672b)
(br 81
(br 152 (k 4 7 0xa730ccf0ce9b94f33287290a72cd363bc551f) (br 102 (k 5 11 0x81a66c4af6b6abe7f154589c499a2a4e9628d1668398261a3f0b) (k 7 15 0x33d0b21aaeca51546d1f061cde5a8390b4ce564ce3e26d2b0cdb44d853a669b14d054ae86419338fa0e4552b47c4dcceda26cc527296a836dde94123ec322f025533e22d25c48a7b98a74952e8d88fd35871d)))
(br 153 (k 7 15 0x4f1fcaf478f69787f2bd03ab86f2af2e772868f99d871363b99e3394323424a6d5e26e0737141579626798a6197a55c5ca1a568f87d50d67270fe2d8ba8d92f11a4d9ed5e2649d1e4ce458c32bd1ea7) (br 63 (br 149 (k 4 8 0x538aeb390e83cfc61c9d1b) (br 131 (k 2 2 0x49d3f) (br 143 (k 1 1 0x127) (br 134 (k 2 2 0x49d03) (br 152 (k 3 4 0xaf2368f1ecc1) (k 4 15 0x1052e3390e53ac6a9cfd174b50b22caf40d27)))))) (k 6 11 0x16124e771948941c47d5e2cd1f41cb647cb341c4a23cb347d071b8af24dec47d5e47c7122a8fa350b314da2355111681a370b3144a1c48d42cc51b88fa350b13ac52dda45889b5597a5992726d5f57)))))
(br 96
(br 133 (k 6 10 0x49d0726e2ce5635a0e89a5c598ae2389b28cce26cad4ba0e8f089478a318d7340c9344d3649c95c3d1b59a1c9baae439732b543435660b393a64874d93f49e0e89a3e9f) (br 98 (k 6 11 0x89a6687a6c93156870871de0ea3146124593facc40d1b558995988951a3c2d8873f96a51929599369715b113514a51f928371dd2714e66a09295a86b19a97205329f) (k 7 13 0x7719d8745c335329c8b25b4554751226c4a8b6599fc4dabc4d6ae1ac9f9ba2e8f99ac432a892ce6a1ccb28f66193e894d87719d8745c8725c95a1a893f8a1a56599fc8bb2eb39669b859d5d2e9b5884da663acdcb393ca459c56c9573598ad4c451a6cb3a182aca53921e2d94699a249aa4e599d66e1565b24aa383c54aba961dd3745e668d8af0ee8bccc43c6cfe15e3fd0cc32ce4f1f)))
(br 80
(br 98 (k 6 11 0x266a31ec24d241cc9b21eb25a45a8935920840cfe8d9464ba9c388c246ac59a990192676921eb22163a28c85185172aa244f8e24795669) (br 102 (k 6 10 0x46a147b28c47926519664fac426562a71464c966ab09743ca367a3e4cca318616ad23e3191e8986b47c554149795846ac6c22655aaf) (br 94 (k 5 9 0x39a2c970971ccf2a493354672a3112ad2f258a72711463c92d4d45a2c4a733eb2224fa99) (k 7 15 0x4cc8924d1f12725d665696247c2c4b9324792a2a9462f8225363f9ec711033592e9928d5e4994e558a30f64291243932af5689728c93c1c3cab4712656a2b47126434b7a266b253ca798a3b3913aac8fa8ea1566cf))))
(br 68
(br 88 (k 7 15 0xaf125436524367234d0b1fc9b016b210479b68b4af33526ab4a535526b512fac2ce4aad656d2a96f41c6b8e8972ac9b23cd2cf16a26c82b68b52aa3a34b14b6882b2ab2272551279c9075915a69948a723c248ba415b43f92e479a5328eb0c8796a2648f2b6b2b688f1c63abd) (k 6 11 0xdaad2d4c533c539465595a47d6a6299e410bd2098a67db41b55a47d595a95626d0b2ad9e629a40c6c35395611a34aad8a25c9393646abd7a7d))
(br 64
(k 7 13 0xc530c3d95a34cb530cc5b4a3a6909b17c551a43ad64acc559e5e99a47cbd619e413639b3cc32f4c5988a323cadac839964792a84b9165591ecf30cc53483fa3cad66ca41fc971b4a333d4e33d5a093859863fa8cad5e83345f26c7d4fb14cf5584a95a41d656a99)
(br 60
(k 7 12 0x61acca70e64d9863094ead2d48aa5230af45e9363d95a5a8d2cf23e2746133ca756b34479330ee7f5396623c9b25c4ba664ca8c28d368b29d9e5a89b41c4d946cf334ad132b36984bb3581065591a4338ee9ba4e4b94f2911e23d2e53c5d861a616d6447cc51d12c47954479cd7ab1)
(br 56
(br 76 (br 102 (k 4 7 0x1065199e47ac447abc4b986ad) (k 6 15 0xad2d44eb0c5a8b36190ec52f42c49f2bca32b5862c4ad2bd9e023c7ab10e6722d5e4610c57a062a32758a19ebd13ac50cdb45a87f27586629a421d665797a7d)) (k 7 15 0xcf22e1cb34bd2d4c3095b3cc39899a4f92425c9b23d9e5999a6198a690925a9a66284793d1f22aae924ada5e191a65924a8aaba2c98599989312ccc52f48272599d485ecc41cd2798835a6c9f2cc8f27a3e23f0e292622d0b5adb0e191364a9070212e47b3cb309e24b816f5392b5a9ab8a6c3314d329))
(br 52 (k 7 14 0x9d2ccb530d364198a4a9ec5d1368589d26c976792a6698a8f1a661ab40eed359a0e0da3295e4e92ac3589562bc9756859b7b356942cda7595a85992eb12acaf26687a164dab4858feb56788791e36ac41fd134acfa47abc99a16318da87ab59a10a6b0a43f46cb330c1d4d316cfeb12aa44d07d4882149868d8c3acad58a99) (br 76 (br 102 (k 7 15 0x49e6e239064b90321aa31713f9468dccc8192f6962a9c5193e0fe87974492744b9d461235061fc970fe6d5387f12e83a351eb109746d1aa093e29c93a368323d62ab26e89818e66ada971f44cee49c8d25656af08b1ce66b48630b30b36a1ead) (br 62 (k 6 11 0x1fca7a8c9762a9c1cca32569762acc25c8759b4c31566cf035a7d4112e51a358a67aacaf0a7b22a761851966c59789729c41f66a5a8e161ad1abd) (br 172 (k 7 11 0x3287a0c88f4e88d1055ac30eab522a359263faf44e9464b8ea5a96225cb50f63fb0c7326c87208618d68525c451640ac5032ac4822c419a08b12b4b51d616cf06993632ac42549b58c2cad6796a4bc8d5e8511948726d8a2d) (k 7 12 0x9b26e83a568f8dc5a97a6344c4ac752751b85ab64d62a8fda42b58630cb1628b0ad2b1678b15eca4275c12b5865a99f3904b9b465274878daad618b1544415e8aaa8c9d29ab0a2a96a6a14e59226651d6d2416287b1464795e4d8beb114954732bcad30b67820b14b12b4af18a58af48585b28c6d58b3c336d)))) (br 148 (k 5 10 0x3345916a6297a339d4190c53aa3cad1365a98a56a543d86a8f92a5689e29) (k 6 15 0x6297a579868d1869d13322d46479d4951566197a0921091626a7ea319e7b17a62a3cea5692a15acd2bc9b34cc34e87b2b4951cd244d9271fc650b26d274ad6696a6997a6188d19a9d2547339))))))))))))
(br 100
(br 130
(k 6 11 0x93d0d6144a2ac115293c6c29d0728c99508a7b0aa260ce42c250d0d468395f5ed43586374923a949431de2a87a3e0fe9cc558331)
(br 134
(br 131 (k 4 6 0x96aaea34e49cd2c3069327) (k 7 13 0x42c4c5414a58a8591550485a66a3d85590bab0a9a8fd2529a1a8c112b0a57432568aa3481a66959429b51a4f391294e4cd9992e4a61e16238d7c8d12999a074326294a82c52530b51a4f25062d84a118b419788a89b81d064a2169398b2f5352594941112a19ca6417539524954da4e4687f525278f82553693ac65212a468fe9b6a585286a4a5226dcc611ae2a47d1528693ca5124a616c1))
(br 138
(br 131 (k 5 10 0xfe50d6354eae47c851dd47415a427d915968359146a5a7e55e4f512aea5a364954739) (br 156 (k 5 8 0x1435b42c4c151881cc4fe9b07f4d9dc60ae2a89134da2446d6298aa33d) (br 141 (k 5 8 0x8f1f4a56744ca1a3e89dcc1ce8250d2798cf489) (k 7 15 0xacae3495044d8af47cca3bcc434972851419b9668f8a74dc4c4ba4f9944cd7a5790a02a4a9b2253da191f2cc33c9f9b86e8f906598c34bd0eaea31415257192a649ba628fa264a8821fcee11eb396692a26b1262b39fd365cc4c56d3fa6e862872944b040bb3d9d93d494cdb894344e521ecc14f6632f))))
(br 148 (k 6 12 0xaf47ca7a672f15151a4f390af5894349d1247e16c111342a5b1b0c240a82609134cd3945cee2d8cd0c260a8285a4854b1f1345d5f50d5e26260c748e9730b5ea761315390f1b2be3f25) (br 150 (k 7 14 0xa8ac2a6a9cc30a383a3660d04679628d9833116267a3f39042974bda89425888fc0ccdb88c1aca9a35ac293433f5a7d314850fa42e5485a7a2053d539625d5353fa094328d1b3066220f4733d3d20698c7e7325) (br 152 (k 5 11 0x11b11345d0f46d1f47c94d8a72548a5a829bd0c9fcbd398e9258d92546d2b87a8c2351d588eac1) (br 156 (k 6 11 0x137715855150458b42b8982b0a83456f49eaa2a0ae2cd22f591256c5916055120ea8d059e07ba195293a855120e20d054e20ecf45d631d) (k 7 13 0x11f29aa722cc319a9390b4cc30b16c2314a9514a1336e22e30b47d07476a211f81aba66952a3159ae95266a3d075891d2070b4cd1f60c9449e0e8d8a4a768fc6caf544aba929da3f2728ea8cfc30caf29cb18f93632a9957e1667c0e4b410c38da0e285a15a4b15c4b8d464a2af1b2ae51ad2a8c96833d))))))))
(br 148
(br 96
(br 130 (k 6 13 0x99abd3b86d0cabae69dc4d2b22686a1e9346c9aa4e7513389a864cd0f86a62939fc5995d4ccc3898b29868ea25419bc548da4f1f) (br 138 (k 7 14 0x10d0b349cfe24a1e998abacd4b43d3347899c96935b10b59d9c9990e21f5b46d3349d662cca3b3cc42ce1e9c8b38b6b3ab94b42d461dd254e4af99cdcc5ac29895a4cd0b25ca34d85751d27298b3a3cbe26cd625ca39b8974dd2759d0c15dab9fd2e287575bd5e5ad2f30c55cc5a3c961e55c774de6713) (br 134 (k 6 11 0x52caf0ae61d5b4acce1fc9b3157b3b8af9b9433162f3323e2665ad0c793487f26d324743c9c5633916a59965af89b588b1a88852d49712eb328d8b0f18a26f334da8659a3f27) (br 146 (br 143 (k 2 3 0x61c6caf) (k 7 15 0x11b3144e53363e26a18972b566958734d90b56d3f50c56acd2b21e218e69bc0a4c51d4f4ad378795750d1b45e7e9ca66850a950e3a3495150d3511c7113651aa5629793385af49fa562cd634ae1e99a364ad1b4ce174911261a5ea094311351144758e9418b899c4d1743d62af2373b)) (k 6 12 0x614a8a1761089615618598b3715142cc589d3c2f426d1344abe6f43524a59438da672b2f64dd4ba1aa222ea093c351a54962cc42a55e93a631f)))))
(br 88
(br 86
(k 5 10 0x1a6863ba733718687c4c699866787325ccd45493a491b9d828d2ed31c57a46e3f25)
(br 141 (k 6 13 0x71675131465ecad3914e3144997aa94788f389690cd62a16389537f6cd3f14e4bcc5462634955c53c7cf725089586865ce2715) (br 81 (k 6 9 0xabe7561097a1aae98a1f0d09d20e8715266959155e9265793f516768fc9450d338ea5634c9b86854cde2b39) (br 146 (br 61 (k 3 4 0x4cd4914e47abd1f) (br 56 (k 4 7 0x27e87e05954cc5793eb917a6299e9fa668f) (br 51 (k 5 9 0x4995f130fe4fa169b4ad3729c879435789743e7e4dca799a3d1f) (br 46 (k 5 10 0xabaa29fa1f810af4b8c254a73456544194ecd2e42f61e399162f4774b931334752e55e8f) (k 7 15 0x9b29cb347c6291763d0b4d9668fa6f575fc69a2a99a7f430b34b8ee9b94f2f17a3b9451ccc35789b0ef134dd0b8784995f5b9f8774dca799a3c3f85f2cd2e5794e2bc85c3c4550fadcfc9baae53ccd1e3f1664f95e538bd47c39986af479241555e399179f93745da653))))) (k 5 10 0x4ca669b94f2f4c54912713638ce5330d13924e9cc35454cd0c38a731d)))))
(br 76 (k 7 13 0x143545415248f91b237815446193f39454e225f6123f513093b27f8123699e8466dc48fd44614091b5444fc54bece683252169390f49d8662c34a090305010682408e28fb14af2b23eaccb50611168aac8d2bd92a0aa9) (br 68 (k 6 14 0x2f45284d9864fc94459868fa8d1b2b42f64a56a4e8de85910af2f64a86e057271054af47747d1e568b951a042064a071104eab92948151a0b51) (br 64 (k 6 9 0xa309b4790a1a55abd2ac4788f29c858db14b505ea773343e4a2acc329e364549322a45586a751843a4c61a9d5ab9) (k 7 13 0x274a52a5050b982d044795a414ad11d104fabd54cc446d7214a82ae525478a556984314494c2b94780c22f536a947c9662334b52f4b9569a442d2f46c4793641926a32b57a184a51f5665a869146bd6286289b5e9863d93f2523e33a8e3b90b3166e43a8c4993a459861dd460bd1f1b2b5727115a14633d5256af4a5414e2152a309b6299e829050a9929a51f5c8a95ea3c67ab66279))))))
(br 96
(br 156 (k 7 15 0x2275761c89d1d170c28396aa0893abec3a829bd1ca0de55b92aa24765a2faa8dc455a2f1d86ac4a08c2a24a5d3d078ea562c47f49e1b1f0ee3aa0e227854dd1f2cca8a6a7726e3b9676141cb64d91345d0720e89cfc8b28689a3eaf46cfe127412b2a0c94c35191347c56541b095b432b36d2c35f4d66715) (br 164 (k 6 13 0x1595c5352869aab3254b54d12562a3e8ac750d23e5899a93a069f9650928d26e8fa0e998a88facb159a82a51b1598841d312eb2a9ac565a24a8aa648d868b8c2c49d8b4747d152c63b41) (br 152 (br 98 (k 6 14 0x929a4290e4498ea836923a8ba4f59103104a147d2b8eaa440e3a47d032ea8247502b90791a4758e9632d03b96669ac8b156535475525cc54b49730d) (k 6 15 0x5719c7745c12a9b194935480e455204914daf4774b4b0a4eb25c8792e632ae4eb1507f82a5a8e8ad8ac7ca1a6aa0ab25451f234b35491f5444a966a98e8b326c2f5372cd36a98aa1ab1)) (br 130 (k 4 8 0x7f1caa2268af30c7c8fc5537) (k 7 15 0x23693c2c93a369da3e3491ac512740ccd4c97d23552acac43356219b2541c9f044328ee839648399b614c881c95274ceb24dc995cc548595958a2b35162b0907a188fa2aac88a4551f34eb48fe5454ab2b15364b2d04f9428fc1d2b548a6c2c8d946c5455724548ac5c87acc744cd4b4550324a8ba3f792078918b694c84595e931fcc514d99c75730d)))))
(br 152 (br 84 (k 6 15 0x33cbd22ab947c6c5e95626e2a45469a04a55ca8c5e902328ab97ab09368f2ccb5039a6cd238882c534d62454418d84d98ab13dc95050a75e93ead) (br 80 (k 5 10 0xb947c947123a87a366998a40d254e572a32b497c3505) (br 72 (k 5 8 0x22ab94ad054344fd0f8ea2b2f2b4588c52e62b1b) (k 7 15 0x2e50d1514d47112e9b13638af45eae4cf31563252925c9392e4718a91592c6c4557a475150f238af4ea8293a2754a136628795eae22bd9e55c7492c7d0f07326cf226e925c9254f67315143a48b25ca5e4ae730d58a8c24acf2e493936348e2bd30d622f4c34694a29e0aad12f47946568a32b6b21a6978ee8f2864d9a6a32b57281)))) (br 130 (k 2 3 0xa0ccd15) (br 134 (k 4 6 0x5651d49c58b0c58b4d15) (br 138 (k 5 10 0x5126559165474fe2a851af4b3275369a8839fda6b10a361af292d4483a3b41) (k 6 15 0x47c2f4af336bea185f68e8b9fda693ac441d53afd445a6e38914f41d712863e2a6a33522f591078faa3411515063e28541538a341d1b58c748ea3e5667b2d)))))))))))
(br 128
(br 80
(br 130
(br 93 (br 84 (k 5 9 0xad88a5689cdca0a27070de258aa5c8fa6795f1717aa7) (k 6 15 0x444c111e678af8b845ec6899667f17ccf83911167075392e2653944485304aa1667f2bc9729cc75f182b9a7247d1383a7b510ad4ad3d8ba8255e6735)) (br 96 (br 139 (k 6 14 0x732149728ab2a1a88ae2236b2aaa9a98d0c89a3e4353683d444c5455451e8988d83936a923e898af21c7f43d364b9275f15a3134d4683f8c2692357b35) (br 153 (br 155 (k 3 5 0x2a496a3e51d0d5f) (k 6 15 0x5cd2d0b326d1a22b366aaa64f91ba38cd5bf2e872963795ca59dca58af308de2bddc57a264e54b2a4af4d94757)) (k 6 15 0x46ca312b47c95c6d0f44ef25e4b93676247f2a33c83a8e9b8eea3148a32ac9f1b95350d132293f2bf1b298971fc732268fa368b30d3ca6ada272692da554692e5ea1a99))) (k 7 15 0x2a53929c8893f25e0e2355912198ab33927269518cf25d5a4caf42cd1356946af364539465992ed527c838cf1446d25d07519aa12f1b0fe87a3651ccd415995625654c44d5578971c4a2ab64cd173488940aa55acd146549369a8a343d1b5e9324c55b2cd072669f97aa5a6daab9)))
(br 135
(br 137 (k 4 7 0x4b5336b06fa69628d9ab4f0c146cee43a6f33) (br 89 (k 6 15 0x1fccf46c6a931506b65195b5065eb1a369da56999dc3265369e4a519255071688a36abafe46ece46c4fe4aa0d9d0995a1c0e246af7254cd9a548bdab6b1a5725c0cdc265095e92526d8297) (br 77 (k 5 11 0x2a49792af4b11464cb14b90c6ab94649b044b8975e8bd5495a5595e5886d25d8a679a711) (br 149 (k 5 9 0x1dd671cd370e63fa1c45c894251ea325c46d2ea98a64195651b3c5196267972af) (k 6 15 0x33c9f28c9713e55a0c4f92e419ac20d5a298ee44a7a24c8322c730a61d906a3266a5aac534da98912d325e9e4cd3714c83cb95334f164dd1725efe42d4b4dece4dd314cd1145d2f25eb68f)))))
(br 105
(br 146 (br 77 (k 6 10 0x20f1f4dd3f087a3921bf9464deaf3b28e9fa0e8bdac225094b9724292d9c95353272c984bc5e7f431479c95333) (br 131 (br 133 (k 4 7 0x4e5531aa42963474d447c7cc3a6b37) (k 6 15 0x14f28b474fd576ac8faae9fecda328e9fe4c5067ea39094e63f5b1aa4e6b78312e5591e25cd5addeca0a7e4fd1faddcc9f88f2ee376b58c4b90a5c9522c4cf66a7353)) (k 7 13 0x25c9f10e4f921515394ccef372669f888964854d66e426868f13133ceec383dd34894c4cfa38af33e6e50e2f1f0c625a55a1c28d9a2790a3992e77b983bdcc5e265090af1cd673ba6e4392f732e643b0e4b8afbb4485f1dc42a7c42a5d5a46d35173214267ab3))) (br 132 (k 5 9 0x107166a791e83c6d0b434589072657b1f04caf559296a9cd60f21) (br 139 (k 7 14 0x4e6871f0afbdcdd7326f6b09cd0e6eabd8c8fa633b16b9ba864e4878382f6729db3e3f4b1439a843cde22a0a72b1ad641e96355435ae629dcfc1ee0e56899ab9070999ccdd1fa5ae6b5a9a6a9134d537b1a77210f64d94626cfe2f8ee43ccc163395046acc60f1b) (br 153 (k 6 11 0x4d9fc9f15a51a862ce228db2e7761c9ca2686a160dc772bd0d8891196a433722690a5a2148f53e368723747) (k 7 14 0x1130bd2c4ad83a72519ab21107355398fa2225b075d539909398d85660e519aa9cc851116647a0f1bb59214451fca93b4dd134d51147f0e9914642889a16bd4795a2f4b944daa1079aae2a69ab211730b1731b47d3223ea1af5350975e972d53ed3c88a164ed3952c9ca86a9cb63e3543497243a645c9f63741)))))
(br 155
(br 153 (k 7 12 0x2c4c1214a91dc5497258a7cab29c4fc8947936598ee61d3f53a8c2a56662956478c12ccb13153e7314d9c94a235522350b2a59a6c8cd6a94b334a95cabc1ed6635848517afa345eaa4c508e5ec2d1e2ac574f9392954ebb) (br 159 (k 6 13 0x12e578cd2eea628e865ca732514b88cb42bca388cac83ad66a94e9ca4b2105f51ac619e53a8c5b17266abe87170a1b3caf1cc2c60ebb8b8a6a72bb5394d4e5a71cc5355e9f132f295ad6a7a830b) (k 7 14 0x4b5394843152e25ec6a8862a5e429c89727844ec68f27c8bc873e54d5b44c9ad8c4b6c75121739c3aec89ae627297d0c88aa5354b521b1abc96a4228759664a90cda9ab7212d2cccb53992854a7c59a26af3145161662a8ed644ca3a789cc953547d31a0d5c8598a33d4747cc52a490a2f355450b518a72434f5ad17b99514d6c629d6ba98cf92e57ae7175ae874b)))
(br 160 (br 106 (k 4 7 0x1e44c62e92a7e83a36b9) (br 102 (k 6 11 0x45c531f50995a3e8112e4acbbacd1f889a4aba3e4cd1ba198a85ac49c88f3491b4e52f4ae1254a348d95aa5) (k 7 12 0x8593634a8c28e369f94c51abc2b55e5188d54acc9ea6a8591a5791f55d1746c2171aaba8b07528859469ac1c85a5d5a41d1729c8399e8154aec47d172be54a171b5db648da0e56856b64bb4251a9a8d2176695245690745c9d34aa62226b455b4518e65da354d4344bab53225c8558b142644cb148390755d330b2a4694d49aa16b120e8d93ea55d907214a34d5b2b9))) (br 150 (br 146 (k 6 10 0x2f2691f4b9132c48992e57b711723c8b9515334d0cd17668d9aa9b48a92bcbb4cf92ccaf22ed993c93311) (br 153 (k 6 14 0xaf0bd978bd8da22a72965729a88e1cc3a96334c52f4ef570a993f1f53d2b42d13a694d5c6369a9878894e8714da7a568da1b47) (br 167 (k 7 14 0x27f1305be6abb29b3f89c1d1f19a5c8a914f395957a4c96217389084511d48129499a6c6d0d11619e7d236452ecab922a2984679768b176a754af2334c13c898b04a92acad2c4cd33cbb184a79c8551f5995153311) (k 7 13 0x10750d13157899358f90790a365b6221465daf442d535289f54d72a2d349cc46d6172af25c4d60ebbca89b2cc9f0bb26cfe37946678834fc1d4713e97c3a644c9622657a4e62213251a237313988cac366aa8f93995a93071633dc3888aec83a5cb1abc445764bc6c89a233fd892b4f4a4c1c5d95f6bd18a316c9722caf20e9ca22bbca82c48b248e24cc1c89ce44c9631b2724cc46f2a7)))) (k 5 10 0x499468f18ca920c2be2eb3d0c265463991627d770717645a9c9b)))))))
(br 83
(br 130
(br 141 (k 6 12 0xb330cbd1b2429161d5865999e22d7a17a892ad9a8d0ad2551a7119f619666799a2046a9027f5cd0c47c936195a5c90a6c8d9514afccca310646e2576678a34cd711fd7aa9) (br 93 (k 6 10 0x13511a51552ad2a29a92a4e95a23c8528cad4ad5266c442a66e2349f506762a535959512a55f27e97072669c889364994685e8fe89366a2d5) (k 7 15 0x1732bf434ac9d9bc9716f5c58719d7a559352a4ab5c896a434d23f154c58607a88ae255af4445219b91195b0d2e14656b0cd5146cf334b957d2c126264fe5795a2a49951a345195c96a2690d4d7a0e24c912bd2b5aa2bcbd35566242a31aaaf5c8ad2cca367cfc2e4a56196650d9a28d7a558c33355a1168d54c198bea8b0cb3336222f48b2b4af2cccd0fe4dae5ab33)))
(br 85
(k 6 12 0x141264449224c9625999e116b12ed9a8d1b25e9625997267cd46693a2e49941d761e4993647d4bb1496a3692a22838b94c9fc9b)
(br 150
(br 65
(k 6 10 0x33466a8c7f22c6c90e5290a66aec4d89b5e9625985eaa47907f5894a54a459a2f59e24b1b618c33357697)
(br 60
(k 5 14 0x4ca6a94b14ad2946194ab12cc4d4816294a56b648b052a35356c98a54aec59b3c1fd2e5db34b9)
(br 92 (k 0 0 0x0) (br 55 (k 6 11 0x1654c57a61a8c36a7e9999c669fc4e525679666199aaf0f659aec11a995e9625983aa7692cfca6a5e49aa6a1d2d8a365861463faa459144712459a364ad3357697) (br 50 (k 6 11 0x29ac331454a9abb3348399e988febd0d91fd315e922588308c54f11d0d6288d97c75495861463faa4712459a3657697) (br 45 (k 6 10 0x9cac44358a4e57a990bb6295e6197a5299ed91762f4cf3e8af2c52a61aa41dd46428a94a4d92b88dc4d4f4f448c1d1e97) (br 40 (k 6 14 0x5ea65692044cce45295e5e98667b642bc5d99e309744753d0d11ea8d2532b489918471204b194a72294af26252af4cf30db297) (br 35 (k 5 11 0x66abc7f152bb22c8d91b95a6e2f686b988f2169e3667a0e8935693697) (br 30 (k 5 9 0x2ecaf272409b254d2c28cbb2be9773152330b1b2a6b370af4c8c238902549b297) (k 7 15 0x22cbb2bc61883e1ca6314cd4a8a95268a97d2c1b2a32ee9657dcc61d76255459f93f33a6633d1657cdc16256ca4992a58a314ad295b2579662bd9e15e5298692cbc6cdc47f5e824d463faa471152916683f8e23d91e990c683946815da5c5e95e2bcce999163f8632f5762cccf2f45e99ed930c679b25e9874b2bc1c5b294aed2e33))))))))))
(k 7 12 0x1434bc9518a6a98666d14a8ce43c9b289a42a2a7285aec4e5455de1c26b4512315486c6af121a89154a5219a89b5cd8354ef645d5d435154bd29a1a174b1115258a599762d95e2d251925908f4275e8c533db33f))))
(br 92
(br 105
(br 87
(k 6 9 0x1154849ba3e15c875991ea31025e93222e812f499a6ab44851e256261ed154c63e0ea4c9b47b4d83ea649559b54565353488745d324e465555696aa824c4264ef374fc9b5889bd6c9eace1725)
(br 67
(k 6 12 0x2ca5ea4298a5a85899899418bc1ca0aa649a76968ea20e32a5a6915d0b5ec94416ce414998390720e9e89c6c1e48b215365d8955992220c8f26c5eacc7f24d46d5)
(br 59 (k 6 12 0xab13689c5442d6c559445f1568914731146899564dc1cb3132559122266228c898a898a0e8aa8c91264ab28875274992acda2449d504ab265660b66ca749122cf68f) (br 55 (k 6 10 0x47d3f44cb311e4d99c4c9625196650d134d95646d432968d89b33b0f1f44d0b47c1c4d9465597717) (br 51 (k 6 10 0x26c24d3226c83519574d23e89936abe3c83a272116c1e5120663ca26b6224a226e892f86aa6aa09333727b678a8c2ab49b4f66222d0949455d04993560e8f) (br 47 (k 5 8 0xa1c7d1b41c17a6cab2cc9f89e8791f1b892a6c4257a82a82a32ae0e8f) (br 43 (k 6 14 0x2cc4d97659b5441d3659a8c4fe865989b1123da2a27ab499e5e3e186ad898b344f0e2b4a3bbace2f4d52044e9d4b31ee6e575414246ac960e8f) (br 71 (br 131 (k 5 8 0x2048591692a12bd11f4e6ba54e9ea0c14d520a9687f275265e92299) (k 6 15 0x166bd364519671f2664b51f3f86e23ea1ab73e87a7e4fc969aa6cc3e6e35525d393f43cd523e96c9459a7f1bcb892cdd1347cb3c3887ab51bbb947b39372ceae47)) (k 6 13 0x9b24cab2cc2547d18d3258946299134849d4d88f8a6995d96655c1c53d368f85d9571b58e0e41e2717)))))))))
(br 130 (k 7 12 0x9faac83156af20e598b63790616d4d2cc9f55861accafaf9fca098628c5dc1c194bac13f93941cc12acd420c814794641c4555966618a320ca0aacb34390720e56c7c83a4c55b653e23d5ea922e354991bcab9986f20d161fc8f518c12247b2ccab578378ca55b04832f61e9b) (br 85 (k 6 13 0xa93643166ea3a2e46c8b2ee0e23a3c182a3479dc4d4d2a093e872bc51933459131dd5e630eea391b8390e1b28f2cd07a092927cb120f41b4883d06be2ceaa22e43cad132ce1e7f15e9b) (k 7 14 0xc526c619664ecd94f95e29276c79b257d044bd259b95e1bd0f2d11e9b85e90725305362a4371fd666195e3d26e4d9665791c9a94b8591b264c1629444798657a26959665b14657936650949a4a56099a304a32b48f619b242daa79))))
(br 98
(br 105
(br 131 (br 88 (k 5 6 0x4b4cd2124ca5c1e4994b9dc4d89b14c9951956cf) (k 6 15 0x242732149125d6653d464849719c7f5d9454849125d5a445569913279099559761e49956a049691145c9956976d912d5e92d9aa220e699174c88ba8124a9ad3e82a9)) (br 146 (k 6 15 0x4a509087599155347b33c4bacda93b828ceeb3b0859a6e732ec97568a31cd36a7a64948ad53d294ca12711268f897215627906f19c9f21d1725d3612e992f55a25e9ea9) (br 136 (k 6 10 0x2872d4a51b2868da3e9bd058726e4b5134551b4cdac8a92ec30b33bb0e09956a3c9b11e671de6e1333744d8743ccc4d93389a3f17) (br 141 (k 5 10 0x12ea394725e9ebface8f0ee4b87725ee6426ceb307533447ab8cec3ace2ce8f1f15ab9a9f13) (k 7 15 0x11f4fc2e93f1543467c5c2651e298993d9464cd292670d28f1f45e862867725d17c99472867745c97c4889a428b92f4dbf86ca6498af494a669fd0eea1dccf2274345ed613e8b92e994a4812f4a392e94a1a8bd0ec225c5530ccd22f43abab487)))))
(br 135
(br 137 (k 3 6 0x132949631b3052f) (br 89 (k 6 10 0x999bc4dc24c314620d0e3c91e4e8ad46d2b4ba6410a56a34833b9091e50e574c34252e91087959362648325d5aa912e4d5114b52b929474de66c1) (k 7 13 0x28d254bc5199e772161d8d64193125c51b069e14d334df2e15661d3f1628cab25efe1834fb384390699a6eab25eb68f13f4c51525ccf8889345d33609339289955d2512ec1ada6c3c9b221e629f88f28cab1dc6b26d2e23c8726c970ee2990d47a8d8254c832ca41a1a29a8d9f2b)))
(br 85 (br 155 (k 5 7 0x4333ca304cd1d474b1463190689aec4fafe1f91ea194733) (br 165 (k 6 12 0x13311e99946978a72b1674792f430874b897398cf0ee4391e29a4e36c18a92c5460b6a693a47a5e870720c9b) (br 170 (k 4 11 0x3d63cd94cc215336e53240b1eb2a92889b341) (k 7 15 0x8d9764ba65254cc23d2b2cd078d9639f9075d8b321d2b99d04999b216683c6d3f2ed134ce5b911474ca4a998a358cb34ce838706cd063644d761dc8745e677d29e12f3f46cbb4ca4a9992b132b327ea1899204b18dc1c9ba0dcc08725e229497aa91e4c13e8a624289cfcbb3794799a13690a7d06362831b39af6b797745ec62366cd052e21d1799965505775f)))) (br 150 (br 65 (k 4 7 0x4ca8c7f2eca09622b52b1dd3261a4a97) (k 7 15 0x14622a42a7c47acd7656a6407b354cb04b1204244c32f4d36907f4ac8f51936d91413e96d13e86de43ae8c89a57871474f257414c92b44ca92cc9b618b129a5e90a58a64595a64a970d927c8f518fe5d90d13683a2686d3c8aa9e89a1a94d748aa1a94d04c3133254b9bc535323a9022b4c12ec12e99a0acca6df565186599773519e4cac51a79)) (k 5 10 0x14733ca2aec2a499524d98aa53572628aa5694d2c61a2e92c8488a0ea18a9506a23a99a2f64b3f)))))
(br 77
(br 89 (k 7 15 0x244ee13a0e991074395e4baa44cac415c8725c8512e82c1d1248a1211aaf41c871bd32bd2940f248a64a0aa44c922bd0774cac50969888a1c7787a0a0eed343d56cf03faf4950de2993eb1265a682b545790e518bd8863fa66471be1e2bd0f829561f46f1850f4152ec10ada17374ba1ec3) (k 7 15 0x414970af33d1a41845b652e23e1e55af44b92514c9967ac41be822062e4ca4a22e4ca4acf125678daaf25d7a02f1c521378a692932cf27d62d312e82b546790e0e6519f48b4951752d2e4cc9728c46a4d13878578e651ccc43d13679271713e8b8284bc3d56c12748288f45da65184797b3744d2b45e1ec3))
(br 74
(br 89 (k 7 14 0x16325355412ecc3099911294fa61aa4b115e518b66198258a651b2d1322989925d826199f0520a42c6094a6a99f519b92e20c97354c15450f0f08f2be6e28c829323a93a6a99a48a3c7f8392e2a48926444b550ed30876999eab) (k 7 14 0x6794a5790ebb2c45894ac130c1848ba192522e163355297186549aa6785790e31a6636d7d7b25d77050771828f85c3c2ed1a4faac3ba2644c4dd3299899929168f17caf25d7612ecf24c9f5884795f371155791e7745d8625244a0e813559ad3))
(br 71
(br 86
(br 105 (br 131 (k 6 11 0x28cab24c505052acfa4588f9248b4c88dc7d352164abb1322648dc9576cf1120c6491b4734853248acc929aacd) (br 75 (k 3 7 0x4c8f254c945f22ccd) (br 51 (k 6 13 0x298d68924c4dd13448be36840cde2ac311f48696b5a160ee668d92123f33ada2626e89abaeccd099216a1c963e8da26cf) (br 59 (k 6 11 0xaf28c93046a24812455e2253924c61ab89ec310544b343c8da57861398fa494614cc6f2651248accabb3ecf) (br 155 (k 7 12 0x2f49f19e5e95e99132791565ea44548d64699e81364308fa929160f2892058657266a78fa22586224c39285d9ec6b33d325585c2f5326c8c32b89c5d8c26796944899214f22ac9f33db219e992f49f5490247) (k 6 15 0x896199a67c7d432cc4fe8687842d5d0f4fe260916199e669675724aaf2964f8f8a9a671f2ccabd0f6e4cd432cd5bcb899c7d13c3943504c3bb94122c43d12c3496ce57)))))) (k 7 15 0x2ccaf264c3146cf18630d4d33c662664abb1163191a33d528588b33525968bbaf88d2a6d217c8b2eccda5a82970895e88e319b26a851a358630ebe2f4d935459b0e162cc99548af66c3c56539348af2ec9728d123c9024c89712eb3a368630cc133c43d124ca366a09212a6651aec9f2bc972cc99a2e45b0451926bd29e4bb3d53050d29796667a82668a325ccf04f2048925cd243aed1aab))
(br 105 (k 6 13 0x84885c955e5592238af41a4739299a378c2488faa0a745d92e488691cc914e99e991410fa88a6b25424994160e9e88d42512a90975e83babc44af54920f1f4c8f2d5) (br 85 (k 3 4 0x1fc9716248af4cf) (k 7 15 0x57d1a58a6aa1a1654c945da6446a1639b0ca4a722c9522c4a94c899132c34b8bb25cde2649130ccf334a93ccb430d2e83152619324bd043e8bb4c98621ca1cdc6f99c1442492a12971bd1223495abc44962974c922234b1244a966899335aa1123ba57250df3360889afe95a5d870f))))
(br 68
(br 89 (k 7 15 0x2729fa8a909472517a99242c30ad334bd12eb128c51aa64a2224395e5ec96d624abd09236ab4b1575322bc7f15c4761d4713f3721e66244cd122bd2a612d309741c568fa9921da6ab19e17b251bc60a6509146a3ccd0e15f254ccc39b89ba8eb18a395a372508567982992b695c249bcccee10a609ab25334c313251c252f0f15e35499ae82395e9aa3e870fb4728654cde6615f3725d8705) (k 7 14 0x1314354328c19e6f389064b889abc9728d1a0de6b41c471e49720d530502faeccd499461223eaf43ea1abb3352e618bb414b589a6799a77067334a63d9761f4e64b89925cd71357882b0c99226af2c53ed30a346a8641c6f1dc9f69aac1ae564196718731436270f))
(br 65
(br 86 (br 79 (k 4 8 0xd2991f40f2b1698aa54b343bb0cd9) (br 97 (k 0 0 0x0) (k 7 15 0xd92c4b306769a64a54149124d0f2ac3ea8c22d620faa1af42533d452450f4c822d7a498f6d328ccf43db2146bd1eccd54a5c82881244d951966499566f0bd17ab33352e55916519dc25c46c15766695687))) (k 6 12 0x484a343c7d4b99ebd29433cde12e6793d4f91ad32ae124c986b11095e93a5299a61a445d9a66192ea9))
(br 89 (br 105 (k 7 13 0x4a47d15b332f50920e21c9785aa6468471bc4846b1855e7727a389763ea1c8da5c39a3f076a8af41c3c8c24893a771bc23677154791f64a9da5c184ee2392e9f56a6427d07428348827f4e925469070df254b9221fc6f9989733c8d2ac4ba7c918489f1bc23485399dc3b90a39a5c914cac42be7a2649120a88a1c978389928c6f25d5aa9) (br 85 (k 5 8 0x43d2ec11828710f4cd82a91827f12256962bd0778da1ecf) (br 130 (k 5 10 0x1371826f17a21d0725d332ed526a9f415a8d07928d0ea95d9352a475165829912ec3) (k 7 14 0x42d7a5da649aa8685953250ee9ea56c316254a4a9c8cf27c772c49caf43e95e3bb05322bd1b1fd8617a5da6454c9495b0d2e23539165292666192530d2ea91625e982838ee2f52e99378871dc7f14d92a5c4bb34c333cf32d083aa4a52c49733428d5248932cf30e5b4115a26491304ee544cf2a66e132ad294d53344cb046691a60aa50e146871fc8da22cf30cf213abd3544c9aac31aa61b052f0f)))) (br 143 (k 6 11 0x13513e4386f3588ea910e518ee619135793e8d13e679e4152cd264bb4985f5184c99a5193a7711c1cd32489ad5e45899334b11ed3ed3) (br 131 (k 5 10 0x91335a69707d3352ea306c982899467d1ad2ebb1563d8932ad764387d51b3c495826c9aa9f) (br 137 (k 6 15 0x51c9329e4ca2e9721ccf12e25d439b935879568584cabc8b29e97699ac5751753c87679265589722c93589aa4f87142d9a45d82619dc264d93055e558ab2bc936790e53) (k 6 9 0xd342c4b9465590ebd286afb0469863a18a63990e55b3cc31052355e286cf28c5f2ed2e57d4321d572b))))))))))))))
(br 131
(br 92
(br 105
(br 67
(k 7 15 0x28c3f8b6428a349892cc57a96c540bb1d1ee4222b4b44e62495275053184b143f8695ad6352e5a0be2320d7358c9fa4f5b498b61b45b42aec508e23390a4852d4dd2724f5b44d360fa84a4d13478a59271d114691ed410b8c74451a527731fc418d3630ff535181f8f6418ce42a94a923d76d922a8696b53c96c6c5aad6815ce420ba5290321a09412ec4596b394dd274b515435b30b)
(br 59
(k 7 14 0xf69315b6293a6ca1649d5c49e7c51936144991847b275261eab62993c6c9124999c9aa3a828d920b7b67d6f8a84ca3d81968218a29323cb32ae362128bd0ed642517b1921454ab50eb64743099b214b51b4561642cd9899fd27)
(br 55
(k 6 13 0x9fb0231a0c2f16a3b085cfd06431ec4fd06a312a4493ab304d1e53fa1ad6366269b2ac24292cfc6ca2b1b50d262975750d1b13250d366729ea5e1e3e4fe168f)
(br 51
(k 7 12 0x294992c42f17c528f2b594da1a2e89a6c92a6a97a8e55d478d89989aec244be4daac8aa72127155368666a8c22a669fd462144d55855c54c228d12146b4a4309494994990950499628ab24cad2a57626cbb24db28f)
(br 47
(k 7 14 0x8faef4b50d37037499771b58c1574b5d8a32a48518527b71835ed738fa6eb1aa62ee37872824c51b4b505a7a4b3f12a858429427d10a5898430ad526488a3418a345845a8d1e2e6a08c6a6cbd0b115486b71f0b52c69e9fc6d7650d5b4d9567f)
(br 43 (k 6 10 0x27491109a1aa689a6c8b08b42686b1a16a328641a16ad8764da4c4291649aec22eba4154da09214e5314b54192897d2cb4d0c31d06128f) (br 39 (k 7 13 0x425310b35d83d94a931f53a45c845d96c2857698a124d9b44db6406db26293a142750385ec19258590b3187d4252613a8c05390a7284a64835084ca851e2645d2147b07b4c9424ea3d2642c8314d462244254a8f2849d5996f67d871333f5ad2d22a84b3e9fd0d171b2d5c4d367f) (br 35 (br 63 (br 85 (k 4 7 0x3493315132bb174b11925896685) (br 89 (k 2 3 0x1092d505) (k 6 15 0x3490a9ca12990993690d2ca8414a3b16481388ba42532288863d90a9313256d4349a2c47d322649d2125ea947b49a3c1a4938a8993090a9b))) (k 6 14 0x364932ccab08fc950d416724e46da5a362ec9b24cab909b284d5c47e72989b2a5a362ecab90a120717646d2646c9b8fe1c41682ae8bb9289d1b5333f)) (br 63 (k 7 12 0x992845b22a3090a9322c21496a3052a4c13aac7e2ad0b07e9331885a86932ec8b2d8308935d9563f28c6e8f04aa94692c4aba08ab1d4fa4bd6323eb4d0d7d506125aacc8aa161b915a1842a8489265760dd0606ea12cd1e56d164548d8c77319a8ac2d465308b8f845c551747c4589e86b5885456261ec331b25309eb69b) (k 6 12 0x16c530c2849321f91661c8b3d95b42d092983f0cc929328494c8318c4f5767ca7a4a4c84f3f0994257659851952932ccab13289a12bb2d9161765b4186cd1c5091b969b2bb42ca637))))))))))
(br 130
(k 7 12 0x22a6ca5a8fd0d3b11554d8c539564f853a8d3622ad954a6b4b15d5062a4eab69e91d4ad1345d216ccfc12d2b63f416087f0fea71c42854ea91529f6c99290c6c8fa62454a7276829ea7250417cce3fa9ca088653a6db32712b4fd398d91f9dab68994113ea122a52d3b2ce3f313055215f418b6559fca7319494f5314866a2424fd8c90ace4ebb)
(br 100
(br 93 (k 7 13 0x16651a3c5f19c8727c2ae569d858a0ebe2996346d467f05328d09434fe4f9540d23dd7cfe6303490a50d2d634ad3b5196689b144c94658ca33f8ae28cbe485415251f5393f0b0fec190e4f88727d6727) (br 147 (k 5 13 0x10e53d059b2838726c9f2ac1fd664d9575f0b33f93e4f52d3709bd0d4ea990e5588fd0d3e67) (br 141 (k 6 9 0x4549d29cab2c54711523d465994b2ad4e2853ec5256aca72a4a62969478ed0c22aa323cfe2d9874fc7f5393f0b) (k 7 15 0x85acd532168318c92a8e9f88ea2e8fd5e864fd3b47ee651d3727aa3cfd93a98a795850503374fe164aca73150b47f0e26d1f3154327f0bbda8ca1a168b8a32ac67142a79fdbc274c516b0b5187f14684b14b159842d3d51e72b7aba8aa8c9f96d4f630892c41eb0e29a9d3647c97ae2a727e861a48f25e1ea2aa711e9fa7d8a2428aa3aa727e174b))))
(br 90 (br 63 (br 175 (k 4 9 0x26abb2dec9a7e616065b214250d) (br 180 (k 4 6 0x4c51b23b390ab5da732143509) (k 6 15 0x4755d1b29ea6c1ac659a278728c2cd43a0ac6ab91636636518a344cb3c38d9be9bc529aa348de4f8ea4ca0c5d9326094eab2366ca1a0a659a26bb28d1b90a1373))) (k 7 13 0xab20c3154747d0b216434f9671b02a696d92753e3b9568b1122a5b24749962a8c12675264f64590b2a47124cc190c38a8d132be9bacd0e0e2870f65190e9314c832f829a4d1312689a1ccebb0c53652d49a86418a942cc58d88649d161b250a0d135d87520546a7)) (br 150 (br 85 (k 5 8 0x3144349f2ee825058ac12825894e44d773912b2cd136293721) (k 6 15 0x1492973117953a2f3929a8bd0453a96458a745d4126b4f518959fc635ed0b4d4c515ca097c4ca9c9f5dc842c576334bd2a3419c98298c94a5895a76bd9fc8f27cc55da4f0d)) (k 7 14 0x16c8b5cc4c52f1a4b127c99628c654a8c518b6a6d0c548c5608a305f4ed1b20cfe2a51e935d9271766a98b214d4c123b394c45948f4e49f5d98b0924260a73252969c8a6c2cc55dc3543411760a390d2d3f49c868c590a4e4faed4337))))))
(br 98
(br 132
(br 105 (k 6 13 0x1530d9226c242847d0e224cdb4908549429713254a3e5e8fa4e439274bc9b5b15b9ea86938b1446622665e7109797887938b198a5458d5fa38a2d4d2f4f4778fa4e4f63725) (br 100 (br 89 (k 4 5 0x1214f4558a79dd052515992ada2454f69) (k 7 15 0xbb33c1fc8e2f8ce4f82daecb14792e5599e4d9cc5308fa2e90cf5314fc88a2f3b2caa8cbe96b189529cbb4953f9584bdfc954944ba9e36a319e2969f85e48e2c9fdcc3b4ac17d2e54a2a43a9ca5a6d575191b11e53d2d6f14f2729d4c52cb1a9d464fd6f4744ed2d574b8a592e558faa78d94b5064f43)) (k 7 13 0x26451ac48eaeca904cd2d1b56d7f2f8992c52a53a4aab0ea1c5629a89ed05354ca2254c49e0c53d8c2994e4da8cb3c3829966715b449966a72c6a9d6efa5b51d434519765399f4bb996d1775b29ed226535446be9283892ab6a4a2e93a995c41c4a39eadab10a71f71a1672747d2b4947dbec46aab5)))
(br 136
(br 105
(k 7 15 0x969c45465ea6ab6aba6e90c4c9ba869a94396a27790d92672232559366ca86d049fa8a93a5e5051d0a95d889cdac73f54c32642368ff2f1923b99f27ad95349e3e5ed575141b52e67c9d1f2832f8593f89c94519261673717c7124e98c9513438ee1cd6f2ecfeb50d99fa6e4de968fa8717)
(br 147
(k 6 11 0x52d0b56ca5e0c4f92e678a119e3b94eb549d8c2d864a82a5a7c7f21ce649d4c649563f8aba09261fca7430bca16992a4894b9655596a091388ba42a5d92b3)
(br 93 (br 100 (k 5 10 0x238be3393e2151e7314c4b90e8b91e42d2b53a8c85acca6a629d8859fa4313) (k 7 15 0x226992048914689b6425d512a3596358312f795bca5c553223cad1269f29db32d2a49ba9623c6328e828b8fe4b94ea122649932248d91fc813491229d4252d2d1fcb329d52b510e1f453224a92d4994984cd2d3b5196556e26ab)) (br 63 (k 6 10 0x113143649532ce824565b3f14396dec29e7f6f15b9fd8c9da86508a71bd2164492cfd92494a75a93bab956a3) (br 57 (k 5 8 0x12b136255371f49926eb551d2c2827d19254ad4ada26992b68ac952f3f) (br 51 (k 6 9 0x2af4324d13097a595266a2a23f17494b5bd8c92d4abb7a8c16aa727cab898c64993716aa7495473f) (br 159 (k 7 12 0x324498c659d8c31ded4b117c888ab24b5538a2a9c95c2e6e92a8c29d256494255925152a74b8acb1943a5af658d6629c4554e85cdd25518dc29d6a5584d966668d45186c5e66eaf992a0a975319a9d4b90c4956623c23e1737495464f14e9ba4a2ac5388685a8cb88da7d1549121d2e5b) (br 165 (k 6 10 0xcd10b96a2a2793b4305f2454f731564f8fa43a4d5326a33e6e2544cdb485cdc2a4d9c38362a6daa79690b5951fa2a2aa3) (k 7 15 0x1450ae49aca8596c4ed668ba27ab183595676319a14eac932972a4cd6065a58ccd909414b4ab8aa8c53c6913e5a2172dab957a2a2b9319a42d5751547872be50d0b9694f2a697a16a8a3f2545cb551dec95aaf6f)))))))))
(br 108 (br 134 (k 4 6 0xb54b4286b299296939766996ac9) (k 7 15 0xc1127a5d4459e9a4298341053a2ea318c7344d922b4b54bd27698d344d271d4a15466e1469b9926997d5129a8ea7aa1a0c845e94d3063b3114e2c3594c8a744c9964a9aa08b6af2b8aa2b4a62716754d2828bb063b2d4ecaca42a094148531649a715)) (br 144 (br 100 (k 6 11 0x8ba823bd5c4dec2a6885a34b192932494ee1656142cb48b95628c7f25d1349d4e24a5f27576a1067538fa4c89e9f53192a2ebd04554eb6a62a3a58a35da4ead95b2eda71f) (br 96 (k 5 11 0x14159492cd475475892843ea4a4b51d2368250d6450924297594d54196a3e991555aa6e89) (k 7 14 0x2f47509b1463712ef28e8ad215252a8b539ac47d25a49925534852b5422f4698d31b941258aa428e6b13cd64284f2911623c922490a169a6e308fa162d3928b15aa24499611c49396a3e4297a62446d05355e4c0ae25e9819aaf24129a8697a5521b9513729e5aa68bb29e1a5697b5914e899a6559599bb354299))) (k 7 12 0x112ac953251130d24b1d32aacadaa8a7e1dd1f8e9251518f97b279894d0e25b537b0a9b312b298aa289c965a5d4a8ab2b8c9517097a19464b4e62b71fc8d062a1773b47c95a96264a7496832d49e1ac905a51b2d2ac49d1aa12d6824dc2ad17ac8a154d063a146a5977414752786892957414de2ac1)))))
(br 86
(br 108 (br 138 (k 5 7 0x972c54133c9f2baa0a2ec11622648b5d917504992c52ed3) (k 7 15 0xbb176a69aa679832d17a67a6c4d99f412830b49c609aaa1097a7ad68b89911f6b0bf4f45d762651767b4c6a8d24cad421c8f5d89b27c85a4ebb354bca62bd4b8459328baf42f85f67aeda625c7322ca32ec93b3cd35ac442848bb4d762ecd534d6a45cb5285830d)) (br 136 (br 103 (k 6 12 0x24aa10a950aec5d952b52ac5599c731052ad7627a8650cab33c9ca1a2e2c6ca8a85ace5414c5435cd258f9394dc5ac8525ad94b4dd2785a26d3) (k 7 15 0x1450996996b9391a47c8450a1a9391e6d2d48729c25a992a576599aa6698229ebb508a1306825a8992a4912c4a33340e7251f4914c91e2bacc6f166772d5a70b0896096228d666a9054b525669211b4a31168f29d760cd90a6481224a32a5a7150bb828bb5a941495a71f)) (br 144 (br 96 (k 4 7 0x692248acd4679269b49c96c2cb5) (br 80 (k 6 15 0x990afa5d629389985b344b892a5c9b28e16bd47cb50a5a2659d1d654f5a62949938a4e264bd29616102d32351ebb21c264b56983c96ad327a4e11e49b4c4f8d844c95172d546cf19a9f) (k 5 8 0x1649922cbb17a66a5c93936ab0ee9692622c48a657a495171329697abb2ac8ba8d9ed3))) (k 6 14 0xc12635922412e86b04d52ee8269d2467a3e5653512eb4d04a0d25825ac945d912b4ab30521a494b54151560ce4495825aa0aa112d4697a4b88acc53982aa499))))
(br 80
(br 83 (br 93 (k 7 13 0x1054348589649c6f2124a86c45091373d9661b23f9c435418d98989220d134c8994285b20c971fd467d1325453542ee62672613242c851d3645ac26c648509598d989a944c8829ec632f485a6546299562171136485c86265f) (k 7 14 0x13790af5312a541424ab1319692122d274c66e52a82b1354d915642ca946d2e25c9993893a0c3312e938f6b314cfe25c4baf49eaa285b341fc7b2f8822aaa420d529121d46c9222848d92a5aab509aa171bc391b1b91bb78445095e96a2350b58a8e96152b52ad1b45a4ecf)) (br 132 (k 5 10 0x15126d43aab24ab1766457f5259f4112567a8e93a5e5d85e9fc571de3eb1a86d3) (br 96 (k 5 9 0x4d64a82c6d272221cca0c6ca3928a386c2c2f64a8292e4988d24e824c8733353ebb) (br 136 (k 6 10 0x14669b3c256899fea24b93ebb3269f93f49ef639889a5f25264b5699732149927c975d869a5d470b09f4ec4f4accf5d9a71f) (k 7 15 0x4f99f2505ac2d1f5e89ca4e3bc2d1f2c4976993e1847d66925504b52649f5d8a32367f0a2aca5a66b4d270ae2599abb67c84a925a33d1f378cf3e86f4e52786a0a4f451b3c518ae4b93ebb0cd8da771f13955d1b107273f9463787f49cee214a32f52e4fc2e4a4f43ec950d41532c9)))))
(br 77
(br 89 (k 7 13 0x2be55e4c15a5c2f430a12b1275154b90c324c12f52f6f1472d52f7b21615858b248727c86bdcfc2acfe4799e3052e73087649091f52e8296ab797a24a4ca12c967a8c4257a28e7f23e3e42a2222ac9444b4c268644543b58c9485112d626d3) (k 6 14 0x98a124c93722c7f44a4abd093a4ab525c458fe895eac4ab091a1a264190d25531554794fc8b9129fac488a4aa92f54650ca33f821956831067f0cc52c43a994c6393b2493956cf))
(br 74
(br 89 (k 7 15 0x11f24ca708f69939123494ec9a2ec891a68dc7c4cc54b60da2d9bc369f444ad4d22c5412442da8248a0a7d2650ac907d26592238ae11f649fc5b28cde4f90e9b86f1f45b4ba0a5ab044bd1316b2b5d8a367892a9298ced438a8a0a5c938999fb24b5858a34163f11055951c3ced574445dc7d736496a1413fc7da709) (k 6 13 0x1430cd5323e889b2488aaa344c4b85b365116486492e63b18d925c7d51aec0bb424b671444911dd92cd14693b3c5daac14ca344d92364a35dad4b1))
(br 71
(k 7 15 0x52d1b35541414ab33c2252e3f86690f25225462ac7f86b249299a8694621b2db18a611a85952c936626bb1928487d105a4a64a742512111ae9f54129c50da709988c11f4a3a7e2eca955e262c4cf51e568d95785b24679aa21c4f9f5923252f412a685cdc265924e91154a12d31a6ab9284ba6e55d5cbb0972ad92529224eb4e1ab3)
(br 68
(br 83 (k 6 12 0x2c5214450d1aa5d97b550b56ccdc2ed51486c62eede42d8d5846f2c67e28cb52f485aee960f6418c6672c659aeca987b2f566a19fe4e4c4d94851d8db2427b2764886ad5b244553051925a97aab) (k 6 15 0x22aa3a16c1244b12a40e630a423ea5ca392885a2a97378a54cb2464aac2ac9d928fa909224ca2254b4d050438eea3264ab25d924898254ad46a88fd557358d436995709))
(br 134
(k 7 13 0x975a89151b24cf1463fb3464926ab042d2796a236364a1220db20fed93250b51aec96a0a0fa4cb24cd09985b052e304e613b47d1a95891a1a16c919282b34c1518c94244cb04b15d88725cab09792a12b10fe43a45a6b3)
(br 146 (br 62 (k 6 11 0x2ad526a97a5a903114244c93e85a3e6797b4fc59c6c8ddcc5da7e59a376354c632428dc4d4ec926e47d925596ac1) (br 89 (br 44 (k 4 8 0x11a5a932c90d22a99a43aa4348e6b1424c1) (br 38 (k 5 9 0x714690a5e8715ab2425cb1274933890aa94244b8ee4f90a66926c1) (br 26 (k 4 6 0x212a9132549565ab0469a8255992b1) (br 20 (k 5 10 0x7134a5c34aa28f9bc58992609dc5896a64952cf27c4b1625a9326095255182559524f93acd) (k 7 15 0x9969956b11a70910a3b92e5594e4f932c911a498c93f92e53aa40e2694b8ee2168d0f4711b51d4fb044293a4f94e1a52e6092c4c95223471609542149964a1242cbb24d1f6090930552870973893a3ca1210e4e9c5394255225cab60b34424714b8de3b8c96793e10a4cb250923ec12a50e25899304aa2a50916a55a3ac1399115449d2a4c1193214259a1d))))) (k 4 8 0xe2a8a1693b24a92c41ad928faaa9b956cd))) (k 7 14 0x3254f090a764c84548a949d766797ad921290848946378ee4fc7c2448d38b3d1564915097324fabb6086f425620ce3d887294bd234e232b243e8ca3c9524e94a6785f4ec9722d1b49d7a0fa8d2a4a55db641c4ab6496a6aa445eac54f31)))))))))))
(br 134
(br 98
(br 136
(br 150 (k 7 13 0x2655110b5e56f4cda5650adbbb0ad92cac9287290ab4c95906e8991e99508b526592cf0bb49d9249cbb4cacc1a48d6b43912459b4acac49b25a652c10a5976d8ccccf64ab22668d114b3893651d5b331) (br 160 (k 6 11 0x15926428cab33cb32d5322ed933305accc974cab3511829892eacd2c2da66923695e5594c8aba49a65bc2519d9321) (br 105 (k 5 11 0xb1324d914c438fe678cf3395a51ad489927999bc8fa6e50d9225d274dd63251465d95a58b0d17) (k 7 12 0x45ca70d94b98224b274cefa264a720690a5ed228cbea7666a5cca24f7d12369418a709b53899929868ba5d1b37056d0bacad3250a366d434c88733e933329d179ba845d94330cb393a665155929e0629f3712e9b4ad1f1b2a7a584d94f031764b94f4bb4abeb51575d84ae6ebb9992f4a49994f3757e06286958cf379392b1129ba3eb999c95dbc9392f4345e96c9))))
(br 96
(br 148 (k 6 10 0xbb13240e4a8b8df0f12b55d2ca6a5ea190f92a2f370b9595572d16240a2e928914ca5c5f44895a2d34a3a4dd2b47d135887747d02b5) (k 7 15 0x87d352d5951d091468cd2e8d25886947459b48bb25c8543d370bbb9a849bd5d2d26e5ac7d3221e5da645d20573410a326f0f2eca125c34a3682133414de9a8ed24c4a921a5492e6825a4692e565285035263a282c4aca79312b296a694748ea2563311a16251a349024c917b2a5ad9))
(br 86 (k 6 10 0x8d24a56662292bccc682b116248a9a992bea09a696a1e92ca496a1e34898ab34d50d895f5651a51ad9) (br 146 (br 132 (k 4 5 0x1312876923c4b90a47b4c59a570f) (br 100 (k 6 15 0xd325c8faec28e8a944412c66250915a091590a8c51a82524612054149e868b9744d91f26c5f33c8925cbb47ac267262b091f94a56a09c45d89b2252b519ec5652d9090fa0a5299) (k 6 9 0x146a497681c745654151ac4ac97223469ac4b9a0a9b21131699624b96a5f4b52c4a38790fa093329))) (br 67 (k 0 0 0x0) (br 76 (k 6 13 0x11525cb333c43d272524ad926cda495a279316284e14588c9a0ddd2e2c48496290ca512324d9425218a90f2e5090a723ceec959cbc94972284b94a487b665f4d) (br 166 (k 5 9 0x15150440cb3649a691284b920634d3743db25090f28d732f2522057285) (k 7 15 0x14e40ab258dc54118c4b94f290b1504bab0aac59943455176491a589414a48a966b122e8dc490f19269a1f892e884acd15ce89ba873108d5f559a1a3f152ceea25c5d2351d505312cd15b08a1a6f310aba1a6f150ee9bacc4da5eae324892859ea31095053b15656d625cca65e28db285))))))))
(br 92
(br 96
(br 133 (k 4 6 0xa524e990992947f4da26b5) (br 93 (k 2 2 0x15727) (k 7 15 0x103415565a8f215637abd269b5b415e93285375f13e16a96abcab948d7431432ce53270415393086f6690b3328c214cd4be530f49d267f0519fe829b827a4e7f5a8aba427f49d2982921415131f09b55a9a1f51d2054d5a9422d47943daa2be4ae4f394860ad91368984550451534992955715)))
(br 86
(k 5 11 0x6a932b52ac354692656a82a1e57c9c5a9564795f4342c6aa0a26d260774dd0329414a547962d3)
(br 106
(br 152 (k 6 9 0x99a964de4ea71221fd4641a1eb116a2b2b59690687b641fc4894a9b49d9241c54bb0a12bdb22262a5d88b9fd62d3) (br 138 (br 135 (k 0 0 0x0) (k 6 15 0x2829b2ccb124ca523caf1a69390bb98992470a2c455264312047124541134a54da7a44b244f6829c9b32d)) (k 7 13 0x1e4a1244b116253977415645a4b541512528b55552da8859c2c28d66a724c53a95422a230a571f29cbba094152d374b4d358ce48791f5cc7714d2b23e34d3695d6d693d90b28cbb20b2743cd35985d94eb54b47920ca134d0f52c84bca963a912539762c4bb649061365296657c7cb12eda687c244d96a8789b4ac90c15692d2d343d2d3d8b516b5143d12d9)))
(br 146
(br 66 (k 3 4 0x12d43cc3069a0962d3) (br 76 (k 5 12 0xb520d0f12164a1e5a4ab1850943e52a8962895345d95687986b319315) (br 61 (k 5 8 0x5db248343c64a8226e3ad3077c28a7cbae6208c34da56a3) (br 56 (k 4 8 0x58b4d2d284b50848c2b1284ea2ed415a8fac9) (br 51 (k 4 6 0x47ca71629b192449a617c6d4da3d2b) (k 7 15 0x32441505212844da04b111215ec928503a18aa454bb286164d875475a68f08f44882324a34da563509b2ccfe5789b53850c2c9b34d1e3f090c55924924250902274b358857942c919255ac51e530d38ea8296a1e2c5414c5925d))))))
(br 151 (k 6 12 0x2ee33a8f3340c8525acbacea3a6e55a8c5cd92379065096aaaa5a7f15b15e2cd47292b68a94a99648a52656b0b08f338a7a3e6ed328727) (br 81 (br 166 (k 5 7 0x61a6d5123ed31a70b13759e96b78a0b24ab8ad0d0f) (br 171 (k 5 8 0x50ca189c4d90c419ec4da9f93185a18649a743c9acc699b25dcc4a194357d733fa1655a1f15) (k 7 15 0x54447d1db8a43392568fa86a52122ecd39cacc4f67250c8f2cd3721da655a1f152068aa96475054ae73310ce294ee8b92153895ce66216745c99649a74347e2a50cd359e4c8fa562c75f20c2d94255d1c475292ae06b1d9cd322a98c5e87890a5a0731454a52cc529668a956862cd152861621d1769dfc9886144892a9b649569ed0e2b7521652d36698a52cca5a0731276819a655c56876b))) (k 4 7 0x85c854128421e1693aec8ab346496ac3)))))))
(br 83
(br 86 (k 5 10 0x162cd354c311ab4aecb503893693b55295a95658976d9) (br 132 (k 2 2 0x32541) (br 88 (k 4 7 0x122c9284ab25ccf122a3) (k 7 15 0x143938508e28d5792e5d84f672a15855950485c8546112af47b2415e5b1b54342ca4c9c7925ca364a6464a4424ec96a91e48cc485a4f291926a90a32491668cd5192e5d83d8e2c91925099eb529244b564f11))))
(br 80
(br 89 (k 7 15 0x504612d672978b192893aed3242c930deb1265ab210af16a43b4e721df2609d34da5591e539669332d64e4b857cdd2725d764cc4449cbb99a82a78939fc87216af25daa33c7f51c7721c9717658d041b8df25518af42d2743c732ec974cb241fca30ff2724e3e2f75728ca390e9bccd27858471bc85cdc9720b275db045193309) (br 96 (k 4 7 0x27288a34695049ca9505) (k 6 15 0x44c4433c9788b342cacf25c8988a9a5291ad33541123cc45052659e6aad44c902529a64692b2bd1f93aec2d59e9e9aa49d773104da5cab23c8ba8d9e5dac43556ad9)))
(br 86
(br 108 (k 6 10 0x4a49ba5641a3e89b548ba1e1a4455aa9a4c91acf1a687ac426d5635a695aa1ea6949585214c45a95696c4565468972ad0f58b045a89ba3f11355292c5a647e4ebb) (br 96 (k 6 11 0x11510325d1e89b3cb11294b93e25cab43d9e235052acb549a6c26c38a4d1f1ae528a905235122ad63430852c6528a8934d9152c4bb59939958b5415498fc9c23d4528c914854b4b96b0b) (k 7 15 0x1aa4392eb50d65991ec333442a229288b45d9a1c4a52350b5d9272668189b28e221dd0398844c9642d31464dcb4699124dd274b94625d36ab2350f6791e2673b4b51f4443994a852529ca22a18724a616cd3553eb10216b593956cf26c8d30c9b96a8295646aee2299)))
(br 132 (k 5 7 0xbb244b68b1a1b24ab25f0f0cfab90e454bb4bb4c43daa4c92327) (br 100 (br 147 (k 5 10 0x1f5434b4294953f8af5da168a89758b542449f4de3e8aa1658976c10af27e165d99e99) (br 67 (k 4 7 0x7b19e194891de2a8d06f51a1e4ba6c5da2ad3) (br 75 (k 5 9 0x1864cc54a3a52494de30986b10d53048f28c99ab8a369c2c444af859a6bb) (br 155 (k 6 15 0x14311e371dc9f0ea19b330aca3448a367b0ebdabc3359799abe4f28658d8c731125799e33d1ed343c579a6bb) (k 6 14 0x67912b1abc4dc3cbb0b62266f50c5b20cbdaa6ada5e1868689b4eae57146b792f878af15e1f0cc5b1bd9b2ac831363fa8c479466ab4d0fab867abc7343c6ab4eee77))))) (br 88 (k 5 10 0x4ca4e5d99a61a5c47aae6699e519aa97c3c878fe66aac3f92ea084bc450a25daa25d46d3) (k 6 15 0x10e93b4c9712ecd156878b625d2721e2d4c38289992f052ea265224e44926b524f058f8693562a22294cb4894de162532d41576c10948fa55a0a87a2493608ea1414ba0ac15d93a679216aa64a5)))))))))
(br 137
(br 98
(br 136 (br 105 (k 7 12 0x4b90e999865aa2e2ad1730c97cb994b3a2e25e99db70ebe897b485899c9721d17b997d5b4bd1534dc288725f2e8908725cf61f892298ba338874c833cccc347a6c988f64ccb59b99e2ba2e494d945d2ead) (br 155 (k 7 13 0x14f2b4a2d8c59982cf8cf2115142c3713c5b478cea18e73f0d6859763386b2ee4242d519fd5c2855214255a3c47dfd5719c33a7ca75d8a766ccc338ae3065daac8315c8b8aea14785715abb4b9332b49b53d4f03) (br 100 (k 6 11 0x4ad76870979872b14d76a745c5d8bb2c5124d99c53c9b5399eafc0c439364faee732ee588e25b48519c8d9628f1c55f4493f46e562848523d3697) (k 7 15 0x25c7346c45d3250aec53c0c2a5b229cab1bc3d1c48d152b5998a71fc4355c5713c6799e36264a922ec1285762ce875dce613294a9c5718f5599e064a4d92da98a4aad155949b2859952b2069b4bcb549)))) (br 144 (k 7 15 0x9713f1ed4d2cccf27e8e2b8992d50e2d45ab24a14b8949325c9b32d12ec953c6c13e4baae8bac5a68794d1e5712f4b19692d564812c4bd5c8bb25a9da362ea5d1519c8f9ecac9122a8fa5ca1593254dc12e5ad5d6b12ebb8af1b2e258c965a265252d61e2d66ec1) (k 7 12 0xc2913292526cc6c8dcc44c91b6ca9aad10f99b0496a3632494c6ce2ce929a6a864a51b3650a4cd172d50f60c746551da8942455620972d5630f14755c9745d62d3102a89561e96aa92a258b265216b0f6081628987a5ac1112879a696a3c19c7325d925c96243d2d60a6c58ab66325)))
(br 86
(k 7 14 0x10f4142d64282a845da6412ed343e4a34c912ec69a6e87976974c986b1252a913355d3f09f266665ab4c9996abb09e6e0dc6993d572af1b060ce5810cd3b3366eb3abcee2bd1b2ecab43869977295945ac2d2f111329b89b2a61e18c9b5588f4c4b113647c84a50ae338de274ee58c55a62669fa06699768790fa6cc4c126a69ce60ab9)
(br 83
(k 7 14 0x285254c65a27f4955531828bb9bc442865a9bc841f91e2249126443b548f5788623447aa497952bb2d8b52ec4fcb621aa636264ab15e8f4bb24509564ba6eb10af2ed1b90841abe8ed0c99a7e45c2c9b649219b9352153726d5632442c9b90b556a0de55a6aaf9531b4c417554a87334553f2ee6264a724db560ab9)
(br 80 (k 7 13 0x9894ad546c4de62a4a1ec10af24c9f6a8da4b53743d828dc8427cb54e5313d93f4e5313690b2ed83251266c9764ec1451c3b90e4bb264a496a24b4ab4dcc960937099ab8e23dc945a9324b90b1b07f2bcee2b89343a6ed517685b064282858b55053046ac966223657aae77216871332d55e4c5a7372ec4c9825da5e22b3) (br 92 (br 130 (k 6 10 0x454a52ce52648a1d84819cc6c6c8819cb545d89bb0b2d132cd47652aa91d6cb0425a9ecccc38aa3e2a4d35d88fcb54d60a6b31) (br 146 (k 7 12 0x4ea5ab5059a9a8aca4e2a886722a599dd4745d6223cd569d970cf8721d17908c2a8e8f98b4c19c770caaa93e27cf25ad1c879492945582456430f1624f9154c48b2ac95274b169898c54b12753654531a194715e7727e16c9) (k 7 15 0xd34dd2d3249ca5aa4a6264a1ed51316996a879931b21e5ab0469a169aa6e0992bc8f5d99ad31a72d163370b169a16c943daa2acb542d8210ed328f358dc8411ed3948d3a89929e8c99889092169a65332ae720af99aba3e98617a9ec8532d319290c3daa13261b4cc98d89b23aae8fa4caad8315))) (br 146 (br 135 (k 5 7 0x25c67b244bac42a5514d652c1182649524392f310975898321) (br 150 (k 4 6 0x60a1c95d9d772ee772169ea2a97) (k 6 15 0x4fd3346ebe5591e8e2b8ee2ed0b4b88715c44a7a9726f0e2bc9fa5d1b088a36bebbbe85da1642eee971ded2c908aa1c975a488d559210a9758888a1d4725d52d3))) (k 7 13 0x2ed0e9b8bb4bc45151112a55d379214d5114a505274954c88957d374b50543d86304ae99b11223213ed2494a1e43c609aa7d998ab9119bcccde192af46d0f1154a5828da22976183b92f113548fb056b312524c9aaa8a7298962356433d)))))))
(br 149
(br 146 (br 132 (k 5 14 0x13b2856d169556222cd7a9db242a47d24dc74b897dbb4e25cae3390e56ccf2cece2cd77c3a4f0f) (br 160 (k 5 10 0x9723694a3c9b0c92b4c1969424fd5b88a76b513b5a97488a929699e8da8e43cbb5161694a774f) (k 7 14 0x46d0f474b15444dcb6b030f64d63a89375d8c916b3743e4e5354f50e5a29296c3cbb26e9aa93278588719c54976668ee67cdca721f2799c445c9920853ea8a5db2712588a3c6d274deb20a1bcad249ca34ceb3372d44ceb32d2da25cfac988c840b13052f9721d8745e1e0c988c3cbb4ce6e29b115aa7729))) (k 6 12 0x14d304cf4c50947467d3c4d55588a5246d2f13b1184a3ab505bd4e3ba2f3352c3fabea5c9e2233d114863652e5ec909899f1b306432d))
(br 152
(br 146
(br 86
(k 5 10 0x111121518f25392eb1069ac90f4492da4a52c1051504a12d6224097a96982a9)
(br 96
(k 5 9 0x129a791228cef370979bd0caea9a96a828e93387a6c25d3b9ba5a5a9334b51b87acd1f)
(br 81
(br 68
(k 4 9 0xd32ad371115655d46a9a26d3ac926f1d2370f)
(br 84
(k 4 8 0xa7058a123ea3e9e53904648ea5ea22589429b)
(br 92 (k 5 10 0x2a2aca523d14c9b2c4a78a64dc0cbb17ab093715) (br 80 (k 3 5 0x5399f032ec97) (br 132 (k 3 4 0x17ac934d0f) (br 136 (k 3 3 0x22a23762c9) (br 144 (k 2 3 0x8ab2471) (br 77 (k 2 3 0x46ac431) (br 176 (k 4 7 0xa6a3a5465a589034697ac9) (k 6 15 0x11f11f4a8ea5e93a770ba4d4974756d3ca5a1e4755e8da0e85e2f75246ac49b9298f94e4126694a8e45e3e1cd0325d634f))))))))))
(k 7 14 0x59a86531dc8905aaa5093251220825d6a3993e9b224773d8732eca6534bd2e91f29c9b33c441cc87a369729e16d12bb6481431f45d764ba2ac94d64213a5eb250f286120c2ab26ca123aa0906509929d2ed7210e5133c47d9281a124117a2a8d23c942309029b1a6895484126c8925a87a068da5d628f))))
(k 7 14 0x252aaa76a5a6e47b254123ab528e9bb4c64a6a4a4bd27a4e97aaeb6238b24b5848c4b262b1b23a2bf330a751d2d1b49d929b89dcccc342517698489025091254a534d4756b1116a2ed171868bb4c6c8d244ad2b588a5a94897b4c918aab4475215a8b52071d48542c1))
(br 155
(br 146
(br 144 (k 6 11 0x5cd04b8a8ac9655350a1504b55e6b61f52db49456559311093d6e22a3d64aba3e8ba2b3b0cd2262233c89aca8f33) (br 148 (k 6 14 0x45467a9a60ab6b1c3c22b7d6b4fac09554555a30d0ba6ab2182511823d66c441e55558a22bd0ee3590625e58aac8334d1e6047d5652e324b553c0c60c7c2c5418aa3f3b) (br 96 (k 5 13 0x11f11f286d21c892e08b2dc9122255240d4558d2733d5b1425596b33ac959164892b6f311) (br 92 (k 0 0 0x0) (br 136 (br 100 (k 5 10 0x11f050f25529389f81a2a9b12e5999e8a9dca2a1e5196a891525da074f) (br 84 (k 5 9 0x55d335455b10f4cd1547d5a584592853630c7d2d47b44da433cb325d15568812853799) (k 7 15 0x5a9124d95ab08bb4cd1f12e559f44ed333b95aa79372d2064495a4dd0ed2992da8e92d226d2a10cf4c85a8c299568994da9e44902509a42cccf56d3253ea228591b48920aba64eea79369733d0234927207334491758d642d625d1533f2e3191e7711533cef730bc47e8a87a665aab44b99f4f26d322cccf5a493d6d5119e811a6b399))) (k 2 2 0x4ed15))))))
(k 6 14 0x505290d397c8428e666496a2869693889284a4ab5762b4b326c4793631ccc47b0c6197c57166b509b9996a671865a9dc9996acf45da711))
(br 158
(k 7 15 0x1094b484a8296c5417b65525665a8c392acfa08c9a6a6a20cd394a5a325098ac6c504b5286128ecbc284b19094ead053a3e61b094247562a88b4c6d511731549d0fa08a1204bd2c52d172264b958d045b4b9b8a8a17a7dc4a9ac9908b496ab13255f20459c3c8dd0652484ad8b11c561486d250d1f508a1beb4cb517d64ab29aa525596b5f2a256d534cd36678515a529324b559c3e1325)
(br 161
(br 146 (br 132 (k 5 7 0x12f733b96957d364fe9ec932e8a967b4915af897b9a9ed3) (k 7 15 0x545711275351506449206ab95b53e7e55e676920699a9f5f648a8a2a972ae3b95c6727f6745d276985696a992849993e5ab245095aa953e5b110c955e2a0da9b2b64e8dd0445682a7ae49685ac6d27a0b0422e4aac4b4aa4b96983ec44815451d2c59255d1b5468329)) (k 6 14 0x14157d4b2d4cba2ed399a763245b34d4b93c4434d4588cd4939a68ea83292b651ca749d670922e939494ed2764c5460a2b2d))
(br 143
(br 105 (k 7 13 0x49d2928f214542852164a8248562549415c93b49d1d848849dd4745e53251324f9628a9526cab4a088f4544191ecf2677733925266a5d5c99a779716f99a17773b89b2829f2cc3a9de4e4cd4b8bc444f88f2b6aba7cce0ae8f1fca699e8f2f) (br 100 (k 7 12 0x56d3b0bb45642a4ccc94c0c4d9132717311c5b19c51d7e664569621d7729d175d95f52c6793c4429c6799915a58b0a96418a6a7a9d5751d76456072f3465c85b0cc835cd66584653d88f28d4b5ccaba074f679274a5254489d2f55d4b54d495492262b1b) (br 150 (k 4 9 0x50982304b35ca932116b1d45490a2ad923b29) (k 7 15 0x994951d13292a3ac117641aaf5b23629c773052128e6693b3c1835393a0649cad55ca346d03418c1cd893c84aac451d4270e2829a9528ea525cacc97d6d4dbe8aacccaec6c59aed03b98abaeca3976b7aba54c6c84a833340ed22831105c94292d36aab6c8509afad44cd2f88897db45ac4549a0911576524be3a84a2b4b))))
(br 83
(k 6 9 0xa6586b63b89928d365993f46c54a8c4ba3d5fa7b2451d51a7ace284bbadd0488966a79512ce432d)
(br 89
(br 185 (br 75 (k 5 11 0x217114ec849622e90abd24c292a6cbe1e6995734e168da76772229498254ab4ad8d69da169b) (br 59 (k 5 10 0x2d6ae43ccc43e674721e399472f21ebdaae69c2d67212d3acf1b2373b) (k 7 15 0x49c3c96ccc5dd4c274c187c2d3b0fe2d9765f1a69f33c313114251d9995787aa685909305218d97f2ed1b28e764cd0b46d3bd391b42d51b388d2d52d50494a8290b4caba3a1c1fccf2985a946699565343854a1d5a37))) (br 179 (k 5 9 0x46d3b0fe69a1e51a6cb09dc5193bb0a2485a8ea8d3c43d820eed328e22ad) (br 191 (k 5 13 0x43e66dba169da36872b6772768da5e972b7a711b3b92f7751caaa1f27) (k 7 15 0xbd24caaabe87a244ba8e8f17c99a7657e4ea39dc609323d8be42d3347a6ca08b19498254ab42b50a26a764997a888d346caea369ac3cee4ce5a2b843eaf5b42d514b8adad68d9dc879768da5a9faa297bb8c95252d4ee8f4f093298f69791e2f8a3c3cee4d8972ed5a21f576358356d515dc9dd1ca8cb69f8b))))
(br 179 (k 5 7 0x43c3d91ed340c69a06ad236304cf85a2ea8a8f4f) (br 65 (k 4 5 0x33c970672b48b9eeb69b) (br 167 (br 59 (k 4 6 0x85a5ccf1034b8da3259e505828f) (k 7 15 0xada5a9751c4ba8e8915cada071722234e52ad0fe519a64b52e4ce8e42d3b40cae8ba6c4da2e2b8bc40d0b4ceaeb5881a5a974cc369826791b96d1c318e667a1d174791c2acd333c9b4395b33e8e40e2e532b626e669da3685887a3685a3d2e26d0b1388f46d2f2386e136972baee5052d2669da6e8e8b97c6792e206971a6399768745d1e6b)) (k 6 13 0x206c91e48d285730cc972ac4bda425e7ea3a662b64ed332e2927334d53a3a4e8ba670f111187579fa169da2f41)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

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
    ClosedState 115 238 (0x80040204000000000000000000000000, 0x7ffbe908800000000000000000000000) ∧
    ClosedState 115 238 (0x80040000000000000000000000000000, 0x7ffbaa0a800000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 103
(br 132 (k 7 14 0x15523c9bdec4466e92aac17eda23c6b5fce249e022351d5de6f4b0e29295645d27a5dac49e976326a9baf6b3a3e9392799d6ceda0292a6ee587fdd95f49537d59174cd1fbd88f2ca9bb59274deb61ec8724caf2da80a6e9ba5d4c5ecab52cb3d6eae52f564d4c94773a4d51d5e8851c6ca3363f230ab1567726269ab85326c8f2ad4249890c955b4057a5063f1b) (br 128 (k 6 15 0x44e6a1f4915e91388a9aa085e905451f491dc913d48bdac87d24712991225071251515ac9a56912588aa642d539a8ab96b4b28c95a09135e8992d45d45ccd58aa4486ae499424c5215a63e79) (k 7 15 0x2b254c9454c551d1414965a24b318da66494a78e7418a93349e1ac924ca093245cb55066ebf8e21c6d652ec692ab64b51519b2752d1f8594b08f549224cb3447a4aa324a26ac66616a52e2f2d4c5252f6c798f2789b8b8a9335673389c4422e29a8292a8491ac8752f4579425eac51213666a8532284912969994b89a642669639a4e898885595f4b223151cc59c9d9321)))
(br 100
(br 75
(k 7 11 0x11b47d274b48d91f46e4a93cc4a094136c548fa5a93c3493a2a86b645092fa091392a2f1114d446823e8a11d53256c7b24ea9a9e9ec2c96c6c85c4e4a2834b58c4d88e35ad75346d232662f2128297a6e2ae86ad8558d67724717a584aa6c4ad2c3d8e6318d75ba98a12f63709)
(br 87
(k 7 13 0x4b52549c4cd1f92cc493c7422ea1496831522b5122a86b644be6ebfadaad8a359e4a29a9ba973345e271111388951109279286a1f8924951348ca62e8a5a2b332827d24eb524e8ac951e455472109ed44a1166173263b9b8852835b4dc9a10a8f28c9b245722848f24423e96a33893d1375348e4b09)
(br 63 (k 7 10 0x9d264559122c4ab3d915184ce42a6c215564aa3c4d91a478e223690cb55747d2a55acc14c6f42858a669b2aca09b31b8a9ab48c849b290c6c9ea31b24de12908a111234a6cb399890cfd17213672ce36bb) (br 59 (k 6 11 0x16a37a6c991c44cd562d936b1a46a3156b30335ac7b48d361476d6ec6b23a8726c351a55626c5b2ad0b1c5668f) (br 55 (k 5 9 0x99226669b1acb3146ab12544d3661c88cfc88a4a89a176718d56226ab42d668f) (br 51 (k 5 9 0x9b28c444851daac631cc35a2e2a6b393c5ac5d363184b17ca926c5b1ed4617699c5d5687) (br 47 (k 5 13 0xa30bd6dd368f1f42a51e398f65c90a4493a5093631aec9f87631a2eab) (br 43 (k 5 9 0x518a65aa6c44c9faaf474da3c731525c91a4e94209d3639aec518bd4450eb3) (br 39 (k 6 10 0x172990d22a5663f09c508cc4cd2344cb31f88e9b18ca302da3d525c92a4e87b1e4854d8bd215660a64cc6c7b26d4687) (k 7 13 0x99166510b326cb6218a6358531ac4eab0271b556244454fd4663099599565189928c7b1ad361cc6349c5b478a317a88acc6349ca6870690a67d5588f17ab3438dc10d612151e21c7b1cd3614c7317a88a1d660f635cfd9f49c7631a2e3f0f61665b14d563191b1b29093a3c96a9b12a4493a4d932bb08559a7e8baad0e47))))))))))
(br 88
(br 87 (k 7 12 0x496b31122286a24a92e4449732117254c042ad95ac97254d0492a42a0a628089bc45214490126d724449b5050154c5c44a02b509aaa8248ca399aed6ad91709c8a9dca90ecf6223172f4a34d89b0ba5190aaa9dcada66cb8ed5709) (br 75 (br 132 (k 6 12 0xaad2c9b5ad6323f2356d1b136559358de3c4dd21a5890d2d36b5ac647e4628493214bd8dc5c6b58155473a58f68d86b1ced622f1f2f5375323655936b3) (k 7 13 0x12526492a8a8da2b17142284f2b4893285120e3175c8b93083b8d639a84754c969224b928aa7a5a9bd64669733592c8450a5a49a3f510934b485acad2285014c84cc857254d04929522a62e13655c5d120dc92cfd13242508fe7327e27a2e59a1c3d8e6914cc442f6f245d4149572496d2495121855331)) (br 59 (k 6 11 0x264a91732cc993da8d5b254518c23990aab146359329312351a6c4c9124690a185214dd151cd36599461cd267f) (br 55 (k 5 7 0x2cc90a2a39a6cab24c59926358a319d5628d3687) (k 7 14 0x244951175091a59aac2650a266225e88555a1c156992cc8f9427b22296a3f1523e733fa6c4d90a3fa4c2cca62acfe4d8f62ad1b26cd649a8c26e3f2cc7b4d89b4382986d4da1d464993c1cd154dc1ed32874d8d621d2621d66571361469b438e62f487498a31747b21d565f07b2429bc55366690a42c7b0615a8fe548f29b438358853fc5c428ed560be870794da161793d2667)))))
(br 76 (k 7 12 0x870a32850e4d923112a485a3a97ae446d23928971d92f5cc24518d2bb8978587f25d1b012ce2492ed9055f0e7f1dd4225a7f808932143fa861224a8086345e267f888334623bc4488a025ccb4932152eab) (br 94 (br 132 (k 6 13 0xa15f450922b0b123513d8da6691c9452cd69090e1fc44509223c924508d2809b25c9223c94c4d9523c974809b254922468f2850ab9785092335516429eab4358b98d88d19597143814d854a8556a3) (k 7 11 0x1176a4a98e94299cc48ea5f250c25ca2e2e66692922173251851750c842356598846ccd1f4c69a2e4a99a91328ca5a2733968a92e45cd664a45d332e6430114221725184329f5521d4a2df5b22362f11)) (br 92 (k 6 9 0x4950907d336028685041b4d90a040ef21405021a97480a1a929a42ea4a0434d1245d9083b976131d) (br 128 (k 5 8 0x81030a86229a9a4409e50909d1766a42d412d622a9) (k 6 15 0x858e8af1dd1746c242751a15a8d84a24318eea08878b8ada868984c4488a04184a18e8b32663ea4a8496a8f28c8522e3199c479bc479dc89abc44c3f3d8ce51a5e22a9))))))))
(br 146
(br 137
(br 136 (k 7 14 0x13f0914b8cf5712e872bebea5b1711f4b93f43ace27d674fe8e40d3f8b95751d170e88755d4745c5e21c9759cb3a7f4745c837317f47c2f9052e47e2fbb0988d68943896a7d7b40d214fc9daa290a06a1a7e359052e8b93f4ce8f9725a1ed7f23d1f4b88ed38ce27f5743ace4b4cf2a33f8b8cdab6c8cfd3328b552ce8e9b25a4852d4fd2ed3881a7e97c3881d5cce25a9099d3fb3a8e4a62ead) (br 144 (k 6 8 0xaca648d216bd2d225d152beb225ccd9aac442d7a3351558ae425d325788fd1d8755d1e27a44a5d46c9) (br 152 (k 7 15 0x21d172ceab92e59d3fa3a2f7311e5190419243dccb3429152cd46b10791050a9aa84a918628d7a28d62b902ac87299077325d0a25d468beec3d912488855095225d728de5c122a32144bb528f649422f57228d629b04b9c4b358942ad) (k 6 12 0x2253d0874292e39952d0a069123e25d1d4da7a2648544a84ca9478ed4442ac42455228a8da6681b42916485aae4388a2c9a8891d5c59a1c11e06971674745d6329))))
(br 143
(br 88 (k 7 14 0x4444254549e76ada0633e168d9232473b20c91c2d1bcb8dcae99a325711f86750d014b59e574ad3352d4c9115ea2f551925491b989ad599556b6b626cad918b328c9b6788526d5e4d27aa387b56c9b59d4745e8a4c56328b5b48eba28b0b26eaea88ad9ec9bc2c9b8184d966dba5d972ae77262add9d478dca4569464d8be28c93338de25c9b2ccad2362da16a33b90a79) (br 103 (k 5 8 0x15e42d1b278bb212164d8978da8c2d4b36494290a02952169da36cd) (br 94 (k 7 14 0xc9404a11c4912e51e56897145692cd154c84cb24b92ec8494885a3cad909e416753bda4699898a23150ad454cd2126e7625d312cd158d856a9eb35352385a8c2cea691a664dcaba9eb3a8e9bacd4d48e162430b4ceb6121c3a5c90cde772f) (k 7 13 0x1d552809722eca51d0a326d528092250a4266c4450531245012e6528e92128ccd26e229312290a22809428d11e3b92e424669371114284c85014fa641dd1e28699a6d1b252a0ced0b519673c88ad0561545294267a115a995b5a6168f46ca390855d4f59d474dd6691c2d5b2224ca52bb12e9bcee5ec9))))
(br 89
(br 155
(k 7 15 0x1623ca429919a710fa852428f28cadaf62648f28e1628e7681d84264455894666a43cd21258952648b19887b15296ae72f28cb18892d4ce42213434b4a9e6a24203594392a26541908cf518b9a8d629b17a48a0220296c852f4c959264614245561296f356158952ad26656541859595e9094567623e0696d3c192d8952916047115264ac612a8a8290a5b3d)
(br 147
(br 161 (k 4 7 0x8d92f731dc9b1328095284ab53d) (br 173 (k 6 13 0x404404b1dca3423d7f0a69e97c77b99731dd3dd7b245799e4fad490a6280abba511117c8f54ee787058c26e62c62280df44d95a165a92b6b2b791180d5451d2f4f61699aa70f) (br 191 (k 4 8 0x217735454760c99a37154c54d) (k 7 15 0x2768dd853d0cf85ac681a768d8c9c2c67f273b46cee32667c2cbb6ad1b2f93358d0319f0b46d1f732768d890a6280a7c238beaba3647b3caf15e7723697b9f1c5791b152ad2f9333b88aa9b0b58d3b40d1bb3eec33d03b995609acf69cab3d9765ce5e42d1e8debc15f51ee6a9e4d15536164d9768de8c9d95a9ea362cf6b32698a66a9d5c4f95e7b0973e95296a3c80c6ee78b))))
(br 179
(k 7 14 0x10b46c50c7b28e7687a4619eb1818ada7e365be16770a9588ab668f251a4357085a7d8310d5b1ac7f3b95e372765793b46ee64fd1b56d233b92d2f4af4492f22485956531742e4a6449c485a3ca3a78852433b4b4bd2be7a484b14d9474ed5b54c9b88a1c4ed5351d2fb08b151d5a4267a57)
(br 195
(br 167 (k 4 7 0x13b24685a769740d5715126d0a26a761f57a87) (br 163 (k 4 9 0x51a1caf33c37bf92e4bd0f58d5b25d1f73) (br 75 (k 5 10 0x2b49b428e2889465f16b28e7e97ebc8f26aa0abeab85693242d6e768193d91a5f7f) (k 5 15 0x48c1937f11c5f2e4112369f9ccab23c47a26e65bd5758d0f56d534fd1bb08bd215362f67a87))))
(br 211 (k 7 11 0x277732774f02652239a7c7f58844a7d9a53d57909dcaf94711e770ee2fc6d3bb988f44936bf83e95285174712164da3e9e870b7dcd8b53e16a1a3626c8190b4f23da362c4be1621e377329e4a91e66d0eae97) (br 219 (k 7 15 0x11da6ccd6342d0354d0f11b3b86f3f13d4bd599496948d938492f98a4223c6f4f26664e16a993343d0b478afd25815cc374b53ba7d1c8585eca551a788dae6b1a169dd3e8e40d3b46d23c5a5c42551505314869e4bdfc570cd4f4a7a7b473b91b51d2f43) (br 75 (k 7 15 0x2ba96af6d5b3eb7c2d3f4ed7f46d4327696d3c1dd0a27d5a4c946d1b16264ab62d1ebf8ad26d3d2da4e9067727b7f23e8642d434ec64e12a8a7e85263034b69f571419da468d90ba7b46bfb1646d0342ee656e8642c85a2b5b54d4346c8dcfe8fc7) (br 67 (k 7 14 0x1411328926c8094d99ab6b1888a428ecce7e879212253385aa656c5f54e5f7307b2ac8aa9b0b58cbb56d3b54ee61477344887a82ada77734dd1ca0a4251e533d0c2548fa55d3297848a1e3fa14a62e85c94c89388abc2c9b5192d17685d5d1f4f) (br 43 (k 4 7 0x47ac24da7b5b51ca3a464f68677) (br 27 (k 5 7 0x5cd4f146bfa364f686a7858984a940c55b36ae77) (br 19 (k 6 10 0x5cc9dd3c43ee64cd0f4854719a9ed0eae2c53d33521c582a5623c99a90d5eb6262909929f23c479465a9fe9e77) (k 7 15 0x10f5541ae6697a1eada169ddcc96a774f266b1ab69d9465bd9fbfa362c4cd5653da190b4b53ba78244ab2e50a548feb11e42253ecd19a54a8d21ab83993e3fac44f9624ca8c679564fb3521e39dcaa890d5c9ed0cee17))))))))))))
(br 155
(br 71
(k 7 15 0x42a6b5959c8e93e2da4685a8c81b3415197ab2bd848a9948856485461242a6b2f564a388a248e946ac97b56ea65351533c94a2616446062ecab19e41c2cbda170317851c2d033bd8442eaec092f5657a9690981d3caca5240d0b88a022ad4612254c45294059aad15359d23438c333d3348d469b05ea24cf4561294cf4ac880ab2bd2bc64a12d8ab3114b6a721)
(br 77 (k 7 13 0x8b986848be8aac52128627cf69189f448a90f6732429167a64ac8c94a8f29ea14286ab8f67f2526d19c9f25d622664225cf2ad346b596b30f551e53fa989fd4d6bdd8a9dad811e529d58974fcaf22a429524ba7e57d4ef621b15574a999957919474f4794a676a3) (br 53 (k 6 11 0x9733c8715aaf19e85b0c2bc8d569875b0ae3d986bb073a1a460dc6d06a914852e1574319cfe1fd860ba3aa14ad578890af61a3b331ec972af2312f0b518852650e77) (br 47 (k 5 10 0x19f0b16c7b56c06158aacc3568c33d90a04619a6691aac3fced0b519dcbb) (br 35 (k 6 13 0x10a978ce3da245dd3c99a165e8ce3f99e6195e5dab44295a2ac97338ddaac871f8819914a55d9985e85a8e9f33c9730cf677) (br 29 (k 7 13 0x27c6725caf33c3f99e579875b16c4b99f0b2ec4b95715b4348d035595748d0364cbaaceac8f24ad0eb62d84ba643cab54110a3dca4c909a9489733d1558c46160ad218ae85a7c4f9fc34aac2ac83abb3caf24264c5e760893f85e0f5ab99aac5b48c2c4fe178862b8f6a0ced4677) (br 23 (k 6 13 0x28c30d1d55b56bd8cf49e7627e1681dcc33e1681a47a30a3858965588c265231eccf225565692951ccf9dd0c518ae6789f3d986454c313e61d34cf8597683) (br 17 (k 5 8 0x33d5b08744c2cbb0af2d8af8595728f435581127fa1aad3311151d125753d8ac2d4677) (k 7 15 0x1fccf9dab6187118597689216ad9774f0cf9da66ad8b128cc32bccf85976ad0276d69f2bcc3998ae67a4681858a824b27ca30ac571eca6d1ccf9d89f0852b40b50d5d51d3e7b33c2199e97286578f6c3ad816c331e4ada18ce519fc534bdcfee6d187b55eb61ec892b687332b69da4603f3d866b125686cf5582e8ce388f7092e4c95044cc043cab44894225ccf455625cd470fd0f1112e41a9a91a8e1677)))))))))
(br 161
(br 71 (k 7 13 0x13d084a9f674a967518cf66a7a770a39899e46d6b26d3d56ccfb3b6e4bf4e670ab8aa9aad93633e364c4cf99a5e4bd3d2bd1c30e36b58f628d3d4d8c913d6d5591b57d5740d3fe38abdb92fd3a8e9719a979014aa7b27) (br 59 (k 6 13 0x98a7ca30feaf25c498ac7b126cf12e4cc573ddac5b24e25d273d89ea7caf2dd6c49d174f94624c7f4bc6c132649ec3f8f24bb1ead5890a2152a9e87f2d47d30cbd265469b) (br 53 (k 5 10 0x49ca7a5c4ba7b5b07b4bc6c17a578ba8e9395e3395d40c4562e673f817e7e27a8e8ba8d2e9b) (k 7 15 0x11749d6b24eb3aae4b16c93d6c8ba4e33c6c9ea3654d1b1ec2e9712e678ceb58b74f19e01751a7a1ec8933f8eb39fc519bc5195aaf27e2e0f256a7b6727c8a9134f3383f87f4c95ab128e51d573fa8cae28c9e9171e5477f15b4f4ba6cad8ce6792e2150312a58c5c5895c5195a55a5c6f27c93b3d365f))))
(br 77
(br 179 (k 6 11 0x84d5d172ae51cec8bd4c90aeac7c6d030891eccf4c93b21e2233850a1e36a1c794291e08a90ac4a91e55a485295067b5b) (br 185 (k 7 12 0x13f43c4a53d486371714647a1e9f93d4862f53276b5a9a87d1c33c67c3cccd9ad627c8dcfe675740c4853d4795e6788503e992b28f4387b43d3b05f4f95e47a07273393330d1d3b91b40d4f4eda7243274b91b49d0f1418dcfd7b40eae23c671ed0f53d7f4ee8f5b) (br 191 (k 6 11 0xa993f8751c8da1e91af75719ea6aa691c5d032924fb029daf64f521abb4e46c9155d214ed2ea3a4f5b) (br 197 (k 6 10 0x11d3256ac48f2133d27699a4e87c855913e4ed81276bdd5d0e3b861b0ea323da7207574b87727d53a389948d5340c94ab62f4f) (br 203 (k 6 14 0x13b5ec9f27e8da76c793f1388ebd93e81d5c4863654e462167681a5c4ba9a67d1c9d96ba99218da07171814ed57439213b91b4ee8e4ed234b9214f58346e4f5b) (br 209 (k 6 11 0x8f6049ea435725da7133aca42afa1f2751c51b024cd5b43d23aba0655c89454ce55d034b890af6c7c6d5340e2e46d5b4ce8f4f) (k 7 15 0x429328715943a3c589419ea4357162ace9c81aaa9ea1f270ee9dd1c264c0a3ca306d42946bdd5c47e9d0e48ccf1b5033b8a323cad69d2e29a67c6d3313f3ba39474f551264ad27701237214a62f4f10e2675733b4e4ba4e25c58ab3a73b88193ea6a7e37a4717132519dc3b88ecf21c5195a9710e5895ba710e4be1e9fbb)))))))
(br 129 (k 3 6 0xab33d2e3bacf09) (k 7 15 0x8ac6d2f29b0b33c84871245015e8a94286b33d0b508cf49a5a2ed67d3a1c52581c3e5c4c5234fb6e46c6b2ef46bdace48e7f5723685a4642d1bb39dc404c9505298a8da96b26a6a6246d5b54d6767d1c46cab2ed0b5e90bab9233ba5a2f49933d4297))))))))
(br 134
(br 136 (br 139 (k 5 9 0x99aa65da76a5cdc52e6eb3a6c4b59ea293f52d45998a9564c94ee9a4b5459893394c4c67a531f) (br 97 (k 6 9 0x9712128cef3719a484a33366e8f2424dd6f59d469b252a699f1f25e1fc9f2bd314fccf9b85f20c5326c333352f13) (k 7 14 0xad16267a974910f895e4c4af267a24d929a8ea4296b244f99e44cb3438ee2637352e4e530c990867cdd57898775849b2cc3f1365994c6799c67ac2714384daa4585924990155d2d462e6c4a62bb9ec8926e89cfccf28d62b510e21d7715e26b383ba4f33a19338f92e6f166b3852d93214ce3ea18909866f41))) (br 86 (k 6 9 0x364809526cca4468bb410f25491248a5e90942810ab84a6661931525411158b98729117a0ab24f6524fc2686b1) (br 151 (k 6 15 0x4dc99c4c42cbe41c7c4bacc85933266bb5ac84d6d4b0ec6b2530b648c9424a14692617437a974d28659d85562eaa6cdc849729749d868f10e99956619092349330d1e85) (k 6 10 0x559dc24c9f2ae1261a5c670cf30d368994b4ee3f170ee4b4ce44e2f6722e4b89f2ac3da968fb0cb53b90923ec32d70a324d92d50944842b0d092d53737))))
(br 128
(br 136
(br 137 (k 6 12 0x1872d4fd3345cb513f9b93f8b90e6792e17c4b9ac8373058cdd772974719e665a9868b92e9b16a4dd2d6186799896b0d3f2b93133d3f8b92ead) (k 7 14 0x4bc6d5b0bac1cec8dd2ccd1265792e6b0e65a8b13355a13e679ecb5a86ab56ca0a670b19b3b16a8b931456664cf762d5174cec34b3bcdc9b933122c3668b5518359dd0e8f0b545e961474d456669d8af25c4c96aa306956932b1a185aa1c5aac6b69b1524cd621236726c4292e54ac44ba8d325aacc8daa28aa662b56250517b3917505332c6964cd174a59b1f))
(br 141
(br 137 (k 5 7 0x4c9626799caba8e3e95c2cd323096a3ea1c5e53226d8697) (br 143 (k 6 10 0x56e8c9f59d87292429912a2354666d04268f2aa95d2bb452652d30cb5948852b4b5b2ac44254699962bd) (br 89 (k 5 8 0x2349916728c95485329f12d4ca1299a42bd25a5cc9b2b6122652da088751e66b1) (br 77 (br 161 (k 4 6 0x11711a4c9e44ca54a32f2228b6b1) (br 185 (k 4 6 0x12725ca6aea25d5a519334f) (br 191 (k 3 3 0x2c496af48a8f699) (k 7 15 0x872544bc84772825f132b12965688ba1c7d5d495428cf5184bab48758843b3d154cd3c4392e3b90a4c8bb9dc6793f1721c43e1c58a5e9fbb25aa3b0e4ba2e93ebc5690a1eccf45532d79214791710a6d45455d473baa68bb3c50a5e9fa32422c44cc869f9731e9f93f27e9f8b)))) (k 5 8 0x9930cbba2e938ae9f17a9715a46932cb8a35e891a5b4116a84ca48a92e992cea589790af69e8f)))))
(br 161 (br 76 (k 5 9 0xee35cdd1f44cb30ae3f966378ce3ba6c52cab59cb330cf21fc9f25d624dd4719d1725e26ad) (br 71 (k 5 6 0x17a4bc4c46986793341dc97558b62f48d33d36a3) (br 66 (k 4 7 0x53d330d92e4a71726a9497b091847d) (br 61 (k 4 5 0x589dc67a6c1e5023651a45c94c2562ad) (k 7 15 0x3ba6e2b92484a1e8ad845e91b4d0cd1e50689913b589f59ab613eb144c794d8832cc932bcd60773fcdd132cccf5588d1454a612b14bab43c9526c88d1a44aaa4499e44bae4d9519742f4812be2a27d139892e22f131dd1f6799c898b3d054d4a4bd9dab615e4bc4cb3358b671))))) (k 6 10 0x18630e9679266ab8aca666e2f4a1132c32b92e8bc4c565494cad2266523c9b3211565e8a945586a31212a47912628a4652cd))))
(br 137
(br 136 (br 86 (k 7 14 0x67ab6d8b2ac3b0c4fa62b54cc998715a8ce1433330cb519f1e6ccdc2d53333d1c4bd7761c67cdd47618de1564f99d6a271662629fd5c94a168fcdc66d1d86570a3264ab26ca9678a92f4c3578a94fd3f1714247e2e97) (br 77 (k 6 11 0x65d3726e5999e992668507d2a4f65190a2c532872b630c8917c6da69339899c3d99e1fc9f33d86570da50e7e4feee1eca39889fa1413d462e90a4cae74b2629faa59f1706623ea31ee2e97) (br 68 (br 203 (k 5 8 0xb4abf4d2f4bcdf490933a2db48b96b652662b93f8b92f2d) (k 7 12 0xa6a6b795b5870cf9b8ce42d2ec313f9baeea389f4feaf3329ac892d98ad496a66a694bbba7e98c5c5eaf2c394d5f52d6185d9533729b479987b4ecab2ee2e1632d5356b851865a8c31f4b52f8ae1f56b2653743881b0d2e6145597e2fbb12d6185d2672d338bcb2ac3ad4c3ccd0e0b12fb0ebe866c34b93b2ec469ec5d19c4b952a312e43a662fa9)) (br 203 (k 5 6 0x8b96b45534bc96a99a2f2d0cf9b8b52650e33d3f8b97930d2f73) (br 185 (k 7 15 0x28cab33c8725c4b88c519563f92e3b10a4709e669463390e4ba3c4c4ba23897bd8e66b08f19ccfa3aae27ca3264cf4389fa8ec35ad2e534cf4fe2e530438ce5320d175acc34f99e4b845ca69ba3e974c82c338a633ca35a85311d864c93133e2e1d07f33c279b94d33c99438a3b3cce8b8bc2999e11d7b27d86b593f13f29a7d7b9997b69c9f8b8d92656a41) (k 5 7 0x971477961c9fa6e96b0cb799b3309955c5c4c65a368fab5)))))) (k 7 13 0x30d331f45193394a632f087cc70a9ea9e4a447a9ed916b3197c74456534d115166544818acbd7555d4d949156ca643ea662c5332d65223ab3b0d332d662455294c5b31b132509b2a6ab45662e9996a17a9695b4d5428faf26ca646cb0c28576b54ce3721))
(br 136 (br 102 (k 5 10 0x24456a525d91e990971b45f2775b1b89a94ac44995e518be47b3cb3) (br 88 (k 6 14 0x2346e45c99aadb5290d26491a4d17433abea8b3b33e122d35b4dd319489b245294c98699a2ead26a94a2a45eaabd09b1d) (br 151 (k 6 13 0x4799c5725c9bacea39414bdcd4308ca18bc649124ca66618ca3b13e6192e42d1e2091c25cbe530974dc9e25d46832825aa66b3) (k 7 14 0x10b1773346c4cd4119c5ea66b6568ad19d172f933504e24ce6e411b24893719d92332ca5a8489529f594b5ba899a6ca3c6d0bc893b42d1bb391590a8c4ed0b9b9063249942484d56425d29a8a937aaa924c498e449d98723e676d08f67a9a8aa6337525465342d28a87b614c66e41a8cbb4b)))) (br 142 (k 4 7 0x4f4cd52c12e33aed1e0a6a795e47d2d472f) (br 144 (k 7 13 0xd930c668891929a963311ecce3f99e1676193f4d33cb3a384793273334a3acf4b3b866972991f46693ec31622e5325ea5264c252f1b176858f6d189719d674dd061787f2bc3da3c8e2242f1947661d7b13ebdd5d6751ca611e6714656a5c84a83372f8974dd672f) (k 7 13 0x58ae297b255113d9da964ed0b2cc598fe992e22a2bb5ea3e5e163412352f2f55a27aa293ba0ac44b96667a6460ccf9eb24284b1a4af637094d49d91e27a5ec25414d63656a9b314b41b45cb233d2f4cd8d95b4dd5a323692ba56a7b31185aed6c4ba8e9bace5f29)))))))))
  · exact (br 110
(br 129
(br 136
(br 137 (k 6 9 0x4cc92a6631d44388fe4791da3ace495558bd0c47897518bd2bd265596735256a7a962acaf5dcce2b9252d54f23d2e24e2ec5) (br 149 (br 83 (k 5 7 0x15645967271563397a5698c4b9165989751c2c64932c5) (k 7 15 0x1512cb4317b0b314ce2bd9c5ac3753f2ebfa5c43d1c5583390e3da0cabb385f2716a20d5643856a0d5e21d2647043a0a8328d2e4584385e45a0e4e5317c57ace4391659d56499dc5445899b43a3a6a62a161ed43b38ae5181febe9aae7474387b73da72e6cb9576b1a25ae66a3aa34346e4eb3)) (k 7 13 0x49d5121f0b2668b9359da634f093538a798d6c22c9d5893f53d3b439463153598acc938ae4b9273154e27683238a6414be2b4d135838ac4bd3151e49cc555ca715d6619cb329c1a4af6b50647b3e59ac44595e5396651d645688f45cb3a7b364b4304795625d46b1314b52be8642c55c9c4cb154e42cc51a2b9c9d670d)))
(br 146 (br 132 (k 6 10 0xa751b2451dc459d471d13fb3d3451d6429cab2bcb38e8d1a6891604a15e9033d0b38eae22ceb240992cd) (k 7 15 0x46e9eb0a3ca4ac254a72a32b4b394e41844d0c3154f4f4ad1f0915390eb3518af14eab10ab36681354e959664386e29e7ea35893189b24934f4429520e23a9223d90ab32e845532b34748f439392355a5a902648b311655a3c7115447a62692bc59c6cad588ad5355f0b34cd4626d1)) (br 86 (k 5 10 0x5247916339264890b38291a5aa72a9162d90ab9393d2353349d398f94d46ca549e6295c252d) (br 141 (k 7 13 0x1395252b588a4a733d59a271d0a35897ad923ec90ab28d626899262859946b1324d18ecc464cb4a4851ac5b264c1451d66538596e6b3938a7a44a162862cf5278f859712bdaa420a4caccb55599b2757cc59593d52d273166309) (k 7 14 0x12d4550544c14ec98e92b4b61a2bcc98aa27311563e91f42d7a5ab644ce568fa4e2bcb3364c98ea6a968d18a88752d3d848a914b44d3b2ae9eb0a56c90d6918898f91d53a56d91612251a3f8b322552afc254615299364d1428a32ac8eaaa98ad4b342458b451f39)))))
(br 133
(br 89
(br 141 (k 6 12 0x21e918bba4e731fee73d334a321294a2b4f14f4319a588b128ccd948b168c9424e7328cde5d6bf1f) (br 81 (br 67 (k 3 3 0x49448a1f11) (k 6 15 0xa0c954344442501446ae50d094472e575dc91d9c88a67875ed6f26f3f43c91a7ec3a662135757444509abb0e6b5ed339b9431fd3787adc889434467e99af6a7)) (k 7 13 0x4de239310d3350c4d90e35adc3449ed5c9ba573343d6ea197310c9be4d4326e80a87572130f091669633344e2210d9322733929fc88a26a181acad9ba7f1149488a034387853c9492cf543058c4525b9aba56cdd13998254b11ae6e86a3f112228499325939cc4a4b192835cdd1f2132593a9a406864dc66aba35c9e222535d67e668b)))
(br 81
(br 132 (k 5 9 0x25255e4b4f24687c042dc99c95114d9114954f370ad2dc8935906c595729c7c9987f2ae232b) (br 128 (k 7 12 0x97a191f50d3b8392b88cb45b9565ea475108b2d65b570bd2d4ad96d2c88866d0e522d626444ad50e562ce47a6f4391aaf3f05ea9e8616b434a58b418b595a470f14e3591e4f5452f72d83856cb5114a63f1b) (br 108 (k 6 14 0x12b4fd332568fc451b4d499a360b5a5aae99c1c52e0f4325c2d6964bcdd2b88cb450686a6a228dca408fb88a64accd374760e89c541073f4cd6e5593f4cd6223d6b0d) (br 148 (k 6 10 0x2a57a8f9c4648e34119a26d52812242f4a940a8238a6446d2b8f97ab112b5b9565e96a14d8717a7f2ad62448a53359311) (br 136 (k 6 15 0x12d4cd8b53c2b686a7c944d8a64b95a2f8a7359a15b49d47cdc13da322d4b5ec6396a6e8ea4a19aaea2d7b13e670709fad6992d65a9297b4fe6713156504b529e7e879074dca799cad1f) (k 5 7 0x99c950720e8fc6c5064b2d0825894229d074de83150cd50a3f0d))))))
(br 85
(k 7 15 0x970d1284c5a4a82949494fd371ad2b84a0227cf444557534b513e4e5696e8d864a0254add161cd2e9508350d3388856ccd27929438d88b4cd1b83ac418d4e95a4622d2741893c460ecd20ea5823e7f114952f13)
(br 65
(k 6 10 0x20e7313c5ba5c50d075897a7f23e49d4b43d33888b7334bda6887adc87a5ca7a184792eb11accd9288f2026cadca733493ad480af60e8b)
(br 61
(k 5 8 0x5314e7311f3318c31a668985493d1318d6739967285132b4fe9b)
(br 57 (k 6 13 0x23693c7c888ee42a9c589b28894e669234dd6f0720e2dc80af4ad3167a1a2b3a7a5293ab72b4c53c899c45252871b1156ca0288aff07588ad3152a4fe269b) (br 137 (k 0 0 0x0) (br 53 (k 5 11 0x1fc5b20e5897a8690f2f4a60b12f50d83c9d0f49483c6e462f4c68b) (br 49 (k 4 8 0x20e888f2bd314b52b4cd) (br 45 (k 5 8 0x11e8fa0e5356c430f2588b129a6c9288b83a3723) (br 75 (k 4 7 0x50d1b49ca68f1dc3f8fa22d7346ca69b) (br 69 (k 6 15 0xa5a1e77029adc57a1ace4ce1a3e8a1a1ab7648b73254a509525ea6c8d8b75fd0726e6623723a189b96f430f29b218b12d4b749d3729a3c838a6a7) (k 3 5 0x14314c4a9625697a7f)))))))))))))
(br 137
(br 89
(k 6 15 0x1114048897a7f4fd0f2bc1292a6be55c6d973fa1e1ed5e7759cb395ca324a8891e256a39fa1e0de278fe1fc8f8743e3687099c455e44426cad99d0c8f3f93950c9ea564dccd4628d2b2ae7e9da1f37)
(br 81 (br 90 (k 6 12 0x17b1d8839f8c52a656b110780a4a6c88b5310746db218c952ad1b4ae222c6531d05b43c831fd0ebba8e9b86e8392e7b) (br 62 (k 5 13 0x12ebd8e8f711295314a425c7f5e94b0124a83a02a9334ab222c5) (br 146 (k 5 8 0x1510974d95a29cc454902448a64c963291479fa6711) (k 6 15 0x222a1cfc366a69fa571b08d91abd2ac83ac4af80a1a8e9394359252d6313d2b43d1b9484fd8a4dac47b2f24dc7622994c40ae5594e6e339114560f33)))) (br 85 (k 6 10 0x4448895a444ad4951f3f0589fe2256a4b3304051a54937394c8b1a96999ec45d369988abc56f26a18e616311998264b5809925f49388abe970712e1389e25c6795b1e2c4b53ba0f1b) (br 65 (k 5 10 0x11759e86a5a6d0f4cc26e2221c9b56abc3650157899abc7f4dc1c8f) (br 61 (k 6 10 0x548973fad4c50d68392e33abc4ba1e628a3abea5a6711267251172669707578b12968d9ac3655ea123d5a9b) (k 7 13 0x10f2360288af41a5535688eaa71b1fd1eb5222c507641cb614741e86629a483c74a1a635335abc16387438ae3ba0e41d1b3988daa4c52b49e22292a3c2b66ea3d0c5490b6b41cc508e2b8ee83c6cfe25288c9446e227121434636a5ab52e45c3bccc267399ba2e3ba6488a1488a672514249932a991aad1013251d445324462e928b1235254566707578d12c4629631b2b61e9b))))))
(br 141
(br 89
(br 130 (br 143 (k 4 8 0x15f26aa3a4f875cd9b0cc93927c3b365b) (br 128 (k 4 6 0x123412868b122a714994a4693a22d1) (br 161 (k 2 3 0x14749d3d) (k 6 15 0x424b1345414e49ca6614550c2595576c248891a0962948912c62268cacaf96d9ed3cb6a8e9a8b18d1b9a66b72f6b4a6656946a9d1e5749)))) (br 102 (k 6 12 0x10a50c952b47d2d2573927ab8a7315282b88852b4a350c244951558ca45b98aa1c4450a7a3c8a39c84594eb1295522c53d94a1301) (br 158 (k 7 13 0x5142dd27a4c745263ad14d5391a33128a689922c4d18eca52d11da0ae223b4168ac22f51d4d6629cc5495aeeabae6539732832b5b83fdcd2b938abd055da1c044394653d2b2ad1f5b93617a914c5416958ab6839dcd872ae4f09) (k 7 14 0x264a94551d22ac90992948f26cb6878a1a568fadc95a9e92a3e990e6439ec19a3d1623c7b087348eea93f8a72b4993251148849d3598c95294453a1324d96d0f24a8fa568b1fc53a0264a229124a88a773eb10a9abaee5ba8e2454e4040cd0f1f50d774ac95a028fadc4c51f4059b4acb6234de50e1ea751eeaa3))))
(br 85
(k 7 15 0x1ccb71fc97093b9a4624d36998b1988cd929474f09b49ac699849cf525ada9c18d6e4f54b335052c4ce2152e1012ecf4b13f94652d05334b15387f28c429224b84ea71466313cd622242922971627f4dd0c19c8b116a7a1853936b7314b549905334b119a58a9c829624aa6e6625c2fa7eb751cac5892a828b7314b5146b18092b50517648499169da8e1307)
(br 73 (k 6 9 0x2dc6b18a5cd6e36511a1a3e10f4514c9595a9c2a6a947d0e8f16a5147f14e12316030714b80a22508398fe455dd1d2357a10a5b1cc6ca756e9b) (br 69 (k 7 13 0x11f4f4ac809630721c87962a725a50a22cd23e959435390ec923e43a56838a62a54eb501f61c5b43d4e3892ab728e9390e4b8a90e6919ac1c68695a2283c148710983a8d7a146bd53849d47a1a64938ee4ba3ca194e95a8e43a8c28e0307589234cca5e1d6f25c4ba1f43031c8d534cc5e25d6d2b1b24c96284c1d6e9b) (br 61 (k 6 12 0x2dcbf1f50c7f07f9586b278ad318770711fa994341cc628e8f9b34525656a70a631a663994621c775698a4cc7328d6e5386c9cc7fad8a31cd434ce0e9b) (br 57 (k 7 12 0x2dc76a71ac43a3c6ca5a428b70714ea18d94b462b3e5b8389d8f14e838be6306b68c5318e0e4f0bd96f7353876a18a635cfc84a22828c52de029295327688c5d7721e9724b272de86063c3a7ea5a9c98a869745c445054076eb71629ec969e6dcb716f09404ad2c4c55fe0e9b) (br 81 (br 131 (k 6 11 0x50496ac28ab642d5418ea6a9694b8aa4b390a6a284ddc45351499a7a7fa9b464e5454eef695c245e902a6932829454551aa096301) (br 149 (k 6 12 0x26c6b4945ba8e4b4bd3654e262bd5252d3653619c6f43cbf4528a2709b3354e2b8ce4389757545a394c5b95a5aa5417d367f) (k 7 14 0x2a63fb2ebdaa55f2e611aa6c50b1c3837a5caed3aee12f3fab97ba38995ba6caf94ca997c9296a0fa9b24a3e9326b4b86e07d4da5c371ac5fbbb4e1b33f18cce5ee8e5bd0c3792557d31a994b202879b353a18a5b15972dd6d10a889b2d3d0e7e5d4bacc543bda9cafae6346a1a674103c332962d8d657234c6c7814e129767d5704ea61ac9f1f))) (k 6 10 0x5bc8d5316f434ac3c8abd3e46828b7588a620f052c6665b256a7a0e2c5732990fa18b143e467f0fe21e369ac7921c95414c62b4568b647ac4a697))))))))
(br 89
(br 145
(br 146 (k 5 9 0x2aea321b3f4cd0f21f3111f589594c993290af43962d111d518a3c499b09) (br 161 (k 4 6 0xd187adc57a1ead09b4eeae87a6ea3) (br 156 (k 5 8 0x13755c7f23b274fcb3a4e1faaeaf0aba669b9ba3e9ea56a3) (k 6 15 0x8fc250134451a1e276a349d0f4c941184a126529404d1a695a285012c4d1ce88b49d0fc493309b51ab655d5c55d33ada7a95c3efe5048ecc4abc04b1ba92709b51d5ed6b7))))
(br 157 (k 5 9 0x56a865bc9d6f4fc4dec657e7ea322284c3c55e9e28d274d64a9e8b71de3f33) (br 161 (br 149 (k 6 15 0x11651a66928ff0f4fc06f112b4b73f91657a3f2717347e4e9f94657ddc9c96f670ad2664e5791c9395c14d4551a9c8895a459275794747) (k 6 10 0x43d3724c28d839b88e1ecb7264ad87dec57a6e2dd612b53d5193d45dac9388e8784f9bd6c0f9559baeeb7a4e4dd6e04f5ae6e939fcaf238b751d2787a6c8893d2c4fe1fc9e16f114b4e6ab)) (br 169 (k 4 6 0x24e95a7f391a243c51c26572509b5ae6f57) (br 173 (k 6 12 0x5ae229295a5bc9d6f088a4ab73fad73f2225ba4b0f068c751f43d6e94a0a8495d24f0532759142cd2b2b18889bc451f4255a25284b35594f64b33) (br 149 (k 7 14 0x24e8fa1eb70b74dcfe2d642549324f67f116b7938b58f7274cd5e14c3f1a2b79f8692aaa89ecb1878cd215471121256a224593d998cd234b1878b5434cd5787f0f54551c945b90d9b94e0379fcf71149499266a2ade4e0a61fc452521292ade7e0b542533509a311265255787f2544466e57d6e5393b635bc435259bccd4739) (k 7 14 0x7716e93a6c4756ea392788dec92aac2db9b3152712a82a7a51a14cdb5693e8d554d8a32c48b146cd60ef621aa6a5a26e2257e4aa3b592720a589fc2b4b73fa4ec593c5ba4a88a2d57372daaf92611d45d4535c588b4def62dc7329d574f0af28c88a2ed71f)))))))
(br 145 (br 81 (br 131 (k 6 9 0x2d54f8ea6696a1ad92ae5595e504a0d152b2ae96594a5d4d4199c24588a59574157672234575061301) (br 155 (br 149 (k 0 0 0x0) (br 143 (k 2 2 0x4cd3b) (br 77 (k 6 15 0x15d932738762d3b2877b084cfc8b59d9324b87cdb76c5a7615c5f4fef6bfadc4551624a579fabd33) (k 1 1 0xab)))) (k 7 14 0xa5a6629e8b15b4babc7c9288a90a4967eb7aba66a5a6c9d96a15e9b2d516d5af6a591e22d3f23cce8f86e296bda7eb3a6cab1674d9ac5f47d6f4314b16f3f43e86569059ca4a29f3f43f2e4fd1f1b89fa1ee3add972b9251fd0f2b))) (k 6 13 0x2aeb726c8353c5ed6f5b8ce45a972b09fa4e3fadd062fa6e09557adc7f4dd0c9ba9ea18ce8f0d18ea5a868a09625ac9e022928eb361307162b1aae45a672524e365094ccfead)) (k 7 15 0x9d5353311d1ec6724e2252ca5a0c889a284ccc938396313733109509b26499a8324d6e4cc934cabc2be664996c8383b906b72b60a0ce5ba0c99c1d9a16f632c683358006ad2768633a0e64a0d627f126265062f8b72154e4cc9383a2c53893aee8bd8d3f177b1dfd4b0c6a716ea5a6e8629c7749a5c26eb3cfc4956eb3d8c84d2cd641cbe4754b19266902b741d06a3)))))))
(br 104
(br 93
(br 130
(br 137 (k 6 13 0x9346d0721a3e87b1ad5a609aa83a36a925c5dc97154f6a99633518283929c98d5304ea50a348d90e9b1524d9154760f51) (br 129 (k 6 11 0xb749c6f21c8b1523fa4ea89ac4385ba4f2b2f92ba48d546d5b9e91f3051198a1a8f058add27889aa8310e2ba4e88a36b3) (br 141 (k 5 9 0x7d49a664cd3635cacb9927a9a671f24e2ba46b303ea4cb395a669194193a6b07) (br 145 (k 6 10 0x8f19d3549c8d09b8e91ab7086bd91fb5b549ba568f8d6c120223cd511ec19b9454ce3f570a9544b7988b7365595468a3642b4d26c90e8d909375354b2973147421a96589674593a6b07) (br 169 (k 4 6 0x21af74d5849394d99b0460a8f57) (br 165 (k 6 11 0x41cb51352360e2a53524e9fadc34a351e45d36930b74d49b8893522d178389b6aa0c10711304d59588b13193a432b0be098e61d9177b45e0e4ad3617c9b23e3f33) (k 7 13 0x58d6f08f35e55c1c9b49c9c35a6e8389749b264dc850910e4dcfc16e4dcfca0c9e2249d935160e6aa0c11f278892183acc2fafe0a6bf96eaba6e6e22f37478939529a9371129ab5adc2f90e4db044dd3641b56565355722c43aae9b23e3e11f3749d4708f93c45661562eaf6b72da526f659aa45ecaba6aaa5668a2ae832724e8ba3f512b2a4cd60f33)))))))
(br 100
(br 131 (k 6 10 0x42c8d9cc8b8b1b27219592b48616831572d63a92a1a284af90c8c4356290925ac883a5ccc4c95e50acc3e9523891b13) (br 141 (k 4 8 0x446629b1366b4ac81c7c93acd13) (k 7 15 0x25c26d0b5fd32a694c4a90e4351f535336b11f928e3570d64199c54867859ec47c8fccc8fc2d2b92a3c26d629da164ad0b9093b47d0ba5a0626d0b89c4444439ced0ba789b86890a233152d3b42d0d2228594c5f2228f9ba064f481c352152450a9248e76819528bc9481a2f4d29658a4281c46562969ec8c6313690a973340e3eb7)))
(br 145
(br 137 (k 4 6 0x2731742c355062f99d3708d42e4280a4b07) (br 131 (k 7 14 0x47531435011563495eb121a2bd63830b32b49d46962c18f25aa1c42a3e80a542c51d9ca6a9888792a1a36613671626a8d1e75af47d2b59d4f6156d8ea624253580d2c141354ada59a5092c692ab856a350a2dc4692ab12d5b213c9322c6318256932589a5420e285a0c992ad5f21) (br 141 (k 4 5 0x15f98d3c1ae9e9ec94b3) (br 89 (k 4 7 0x8f494d549c484b1568b16a8b192d5c3f) (br 143 (k 5 9 0x26d094696b6711d4c5094a56e2aea6c7529405822d5ab4b16b3d) (br 155 (k 6 10 0x2bd395fc4ceb24aa7b4d277250871bece436b2908d92847648457570b749c8b13d069597c25d0a495428f) (k 7 15 0x80a93214251d4f417d67a691e656af0d49423e02989aa4050d60890aceacc345b9aa60c06ae14281a3c4d92a5ad9c99d644cd1f3d92d3c92892a0c41abc55b38fa2f89ccfd364e52567d1e23c6b1064797c7d26f4e4949fd372e272bdadcc1494b54394f65c5bafe9b23d2e4262f2b)))))))
(br 90
(br 165 (k 6 13 0x46ca8c4c0867b60c932ae56bd8738b92b19c7345cab1d917071392b4d52631115aa195a76859073551189a0c21c5497d2645d5310f2b999338582fa4e368f) (k 7 15 0x10b4cc889aa3e849a0c974385ba6a2b64e832acbf2b30e3792f1f10b4ad062d957070f283a4243acc354acaab1146e564f5678f8875996783dcc998870b74d5065f95a3e59a0f690874f52159e3e22c81aa64989343a3e5616e17e4e2a92e3e88f43cad064f487598b19672b42d3b83d7d131662431111ea147e66a98ad24259c4483b665624e831ccb341e76217114e4d524299c1e2737))
(br 85 (k 7 13 0x5f2bc93c0c52d171f65612b2b17d26254b181a3c08ec4696b722292a3a90911a5c9c3495f1795a0c20ee60d32103d98cbe1d92149d2b45d063983f55ca116d1f4b9985491a8ea54399e5270707f9995741c7b0f22e91a4592ab741893a7f2b1f411c66c18198b654cac8b2f8b7234a6444fb3347cdc1fe669fa0e20e8daa48d42e9713) (br 80 (br 165 (k 5 11 0x4dd1f0f647937330c7532562129aa3a3ecae6e9ea628312a23c963e8831f4f24da4d13) (br 170 (k 5 12 0x14992a628aa22b12542cc9395a3699c853d041ab4851b49d5dc8d58a7a4a9114d64337) (br 175 (k 6 10 0x20e9bc853d05f479368389bcad0b41d0626d6681ac44586926685cdd1e53d0624e0e95222a6a0f13) (br 180 (k 5 8 0x132468d29bc84a0a6b3d08d9baa626c694196681ac460a0f13) (k 7 15 0x10d2063789597c9b1a506b124a86cf43792b42d336550721088cad0741a5431a762232b4192653e06971514d4198c63ec9d0612bb0c9daf545471637b99826d6290a7b335992529a92ccea61b2d1a0cbdcccb38592754cb39d88ea4339444c10be41c1e273721a849250be349368354cb340d1b5888dac4d64951b9e91f4f5311631126f254a91141e2773))))) (k 5 9 0x24ebdcac3ea1b6352d1f04a9a5068f18c444a713)))))))
(br 129
(br 137
(k 7 14 0x50d5122e4c95a87b148723487a0aa70629531d609325688eb158950e22152c1444ad82883af856c961e2a4c55449964aac88a3614e38c44ad35551829253561eb30c52356a26471446528a9291294fd31a1a9ac1444d546e0a93)
(br 143
(br 89 (k 4 8 0xb735563232d5754f4939aa5695f5ba4705) (k 7 15 0x20a17cb531443a9e965b20a4ba472b0b75260b1b1324b95e16c56eaf2367caf5b8a14782dadd0b23ca63250552c975388d2d523324be8b0b62bd1663098c15822be4656962649ac22d6a1ad1b22e0a731415a9262d69629cad1c4af12eb716e29e368b829927b))
(br 149
(br 89 (k 6 14 0x3250f16a21511648b787a1c435652d68287cf421e1e4e956b1048956529264f11e489fc2f90ea911e8b5b8286922f91e8e17c7120d5b9394f0514d4e56f23) (br 65 (k 7 15 0x16e93ace5461a47a1694d0cc48e21657752e9a262a49777ab087fb7c7448d0d5ba65090952c56a5585b92e9521d672c61e59d921fcaeab2aaa82a4a9ab7283278285bd5550d6ab7316971116a64a124469691ce42dc8725d2a2bc87ac8d648d0f9e8b525c91abc8758c94284b543d6e21eb7438244f29ca12b75452ed5) (k 7 14 0x1231625b96a91a2c285224395e4b833d2c60c3c9745a9c52c6729d23499925f1925794b48cc5499ac458578f24ba4d4e359eca38cebba4e5b8b74a8ad268972de4a49cb5324b72f8b7045adc8d8ea1e85a4a84a442b5225512aa52c54eab)))
(br 146 (k 6 11 0x504c943d2a35d0c578e65596a6487347ac4870b3a7eb9a9e87a08872868b2ae1e13249a56aaa70c911f2343eceb9a9e1ac5d9e84695b0f284ab3247f05b90a8d64956a927562b3) (br 152 (br 89 (k 6 12 0x10e82aa5273143dad624f0f45a760a9a1a23054f55620a9ed3646b720a5aa468f4e41ecab82a7a58ab51b) (br 83 (k 6 12 0x1274ec535164790a22d694ed2252d0c1ec8f24d5262a4e4750d5bc443d8d6878c52c556ad08b82a1e41556c129664ce42556a45956aa9931b) (br 161 (k 5 15 0x1055cd692aeb3d2d5b045c157343d4152cb6d85112974d5b8b74294b4794b56a7283) (k 3 4 0x2c4c55ed51)))) (k 6 10 0x43d154cc87c9c9492982a668a8c95cd0f93d0c4760a8f0b59e90f3250e43cab32562444a1ca51d82acc8ed3c56d7f566aea798323))))))
(br 89
(br 87
(br 130 (k 5 8 0x7b26c1ee668993349d2195c1c4d887aa5279592ba184dccd3f89c4421d523e90a418a95096ad5) (k 7 15 0x12104b2b2424f4ec48a430b07b2b642b5242c91216497495a670f1374ac95c1e432321e486466b15f4dcc948c919750f958c943cd69dd9d4305355d4387885a1d0f1ad235096a10b2550d3164cf4a3a7eb194341d2564943222a1b26be27f375a8b1a77074dd3f9181fc961f13))
(br 135
(br 136 (k 6 11 0x13140456a3ab124a95e7c85a57835d492a566b2762dc7b95a1c58a564ad0f6707d1b4ad958ad176628dc1521) (k 7 12 0x48d3751c82c9c43515428ee4567650adc4556e50a3a9903f9dafe5b889a628acee864ac90e4d7f2dd4350b54a18a4a6256d6d67116b3d0e47572e69d8a4c752198a8628450a9c9d9dd778987f22ca75de571b10e5893248c11d6e53a4f2b59c8dc4c3b94e5ba4f43a48b128499ac62988639a1ee64dd430892d5213bc6c2f93643c8eaf25))
(br 69
(br 141
(k 6 11 0x162ab13c6b10a39c853d16ea3a4e53b2492a6280907406429ec8cb5091c1d8b56d3d53c5bcae9214f2b8895f1be3f05)
(br 171 (k 5 13 0xb12ae0ead9aa5bc8d4314153d4941d2547d3751e4220f2351cab589379e9371232351d0f33) (br 177 (k 5 8 0x415414dcab24aa49054de3f331052c53d99d0d3b20e277074364f23) (br 183 (k 4 5 0x14950d3b48caf956a4a7733) (br 189 (k 5 10 0xc1b272b51d5b54d3b50c2860f23123c1ab23560a8390757f7623f3748d0f33) (br 195 (k 5 9 0x10721a82a22929119b9118f96b5fd3b67dbb83cccb5a0e5ba670b) (br 201 (k 5 8 0x2be9ba3f3354c4dd1f99d0d3b15f2ad3767e4f0b) (br 207 (k 4 7 0x20c9dd7d2315f20cab82a162d70723e4727) (k 7 15 0x137889326a84e1ecae6dd6e83937a393c41eec5449b2dd0b9ba1c4dcb741c9e1f0ee5ba8e83b76439fc9ba8e99b464ad37c19332aed64153711f33ad905a994120aaecde864de7610a555746b8588520e932864727)))))))))
(br 57 (k 7 12 0x24a4e892b24831aa83c150a5a94110e90b24b50f64d95705888adadca70ab5bd3d1341d479d9052d63f3320a5a9562d676a18859368520f3b91c9c4e91364921276465aa0a414b53b890a8e83b25132270542a2218766cb637c163f1b) (br 141 (br 39 (k 5 9 0x9091d3927a58a4289b244ad6e83a4e49c572dc7744ca4943073fc14abafe92a0f23) (k 7 15 0xb129f3d4849e88d2156290a26c924289ad441ee6091838ae3b9015b9fe922d513889278fc1492a0f230a7649562851f0622e88e8fadca741e0a918935a87c2d89096e82aa8c944ebe16f494443fa0e9396e0a5a90544d5641e462b1053250a06f82992853f93a4e5275a8dc2da0a20e8fc16e65a8b54155643)) (k 7 10 0x10a10f6e41c9c88a72928852456e4e52503eb743925a391d4dc47aac88b24b51422d6230593cac3ca7a4f50e215624f4b12429ecdd562148f41c8ea43116492121d3d5a8a15244d8f65596b1114356cf64db545265655c1e0b331aa21655a77432236b58e6e2acb54ee0f13))))))
(br 133
(br 85 (k 7 12 0x24b4f1572dd6792d0c59e4aa7056ac456a564b3726645858cdca79392157c3443caf5b93348e6e11f331ac47a0e4e53cac27280d2d279194bb9a8624e91d2d592c458c950d296cf95a95c86662853b8dc1c9f8a5c1d5eb38ff13) (br 65 (k 6 13 0x14b55d27919136494eaf0af92a570f1fc2569bc3d4b5b93a47942538a752d9229c8f5a8b726e7710aa741d5e8b) (br 61 (k 5 9 0x15e87a363fb246f234a1296378a19b8a74ae1e8b) (br 57 (k 5 9 0x26d0744d1f21c8f11b2be4a89a0ec914e47ad4a1a6f0f) (k 7 15 0x43c9b25611e2de5686b24a12353683ccc0795ba2d3346c6490caf4d85a8868b47c8c24f230b599cdc5b9925ac3d165321e9988643c434d849d3695a2d1b43caf9196c8795a578c12d4af4598c24e57a2e4622d4b4fd924952b2ce95d0ca7879ac29d5e46a4713)))))
(br 137
(br 73 (k 6 10 0x2d48d10716d6b1b16aaf1825795a2b4875aa5ca11564d9073f8c141e363052e52d2b2ac9b57c152510750c9b57a7f23) (br 65 (k 5 11 0x10aa19b94e82992af2de4155a92a5c829fc92c3c3f8670ff0757892ab61eab) (br 61 (br 85 (br 135 (k 4 8 0xee3392e53ad6c114e4bc6d25) (br 141 (k 3 3 0x314b5286c9) (k 6 15 0x27f114ecd901544f3a93a8926552298c6628489334b12305358998c692932774dabc41582484a1afb3f4ee2218b4b4155a92a5c4d92eb7ac6578d67f))) (k 5 9 0x2babc4f0674b18297234998fe25d5f050a12a4a760a4a1bd5f0f24a4b853a6690abc9788a36c9)) (k 7 14 0x2d6c14b897a1d2c495434b9933f15f3315eb592e7f2025fd6b11b436094992c3c56942629931b0952455e468fe8d826ca91fd0f57c74c95dc2269691a1eb11626c8d250a35322d4364694b93ab15692343c98a7241d1bb994346d07a484dd0d1b6c84bd2cb588c74475b2a4ddc9193346db243e7650a3582ab))))
(br 141 (br 73 (k 6 13 0x47c955b94a5495b0516ea11fc8396a4685acad3d4c63a20e8aa02794953d13c45a5483c8682918952342f94ec12b483ad53d4060aab) (br 69 (k 6 9 0x14e92d0c48d1f4f13ba1a670728699cac14c73649421ce1e43e661dd27324a19923b91eb716f4f1825bc96469b) (k 7 13 0x9517c3bc950114398a4aa704899c7f508b152e770711e4b94e41ca7a1943298a799cac18d92a5a0a21a1e3f887cc5834951f39855a0a911b498a4a0983e15892e457b174870f24a8f90f829927320a7fa18c943c3fcac87c951f99927365392834f14955cd9adae7314f480d0c9e8971cca958c96469b))) (br 153 (k 6 12 0x485053488b468ad58a83074dc41e974f2822c505889b2a485b95311192a1364934588f17c9b20c54a84931079f13cfe13653c44c14961e22e5b8f69b23a588f627a0d5f2b) (br 157 (k 5 8 0x12743c4fcfe579168324ca1a729293949492a353252d8258a0f23) (br 145 (k 6 12 0xa1a1aa78779b8af50d0f22e56b70b79599c5067a58c944b9254ae1ead21aa4a029ba4a43c8b95b04494774ba3c12a82c75412c55e18aafab85789c9315e8b0ee4f07) (br 73 (k 6 15 0x4ea434b10c488d37b0c12dc6726c83a5886bdabc2be962193c41d5e5b0835ba2f63105c9af645ec6579fc2de0e57a2c16f4b414d697) (k 6 10 0x12729c4ba3c14f0f8889b6c88b5084719cc110c35c1d5e1924060b274fc58cd6539170f29d0c52cce22e4c96f6343c4f3f8a13650f4581fec645adc3dc1d5e83)))))))))))
(br 98
(br 129
(br 132 (k 5 10 0xc948c23e59a56a3648b359d5b4ad1f9199a9ec9419b2591a7b0d) (br 136 (k 7 14 0x4490f4a882278ba43cd76710bb3e4487dd453e5b590ab969425a992b1142cd1172ca58a3aaba58b7a66a32bc9329c8ba3a53aac53ad4a8a529796848906a751d1725caf22e53aacb364c4c89897b4853d9d5908f3496657ac44bc4c42c4550b365b0d) (k 7 14 0x16691c94a187745c4ae530f24697246ab1232ae528d21eb52772d929238dac4a1046d2544a9f1d89891c965648e1a28486ad63ec116607ba8a572545443d4e4bc342252b92d254612b254353213253c351523e9596655947255b8a3c4d2b47e36c9)))
(br 89
(br 100 (br 87 (k 4 6 0x8729d472510e90a270714711) (br 143 (k 4 8 0x19f136aea178713c85d5cc389ecd866b9c6d27) (br 137 (k 5 8 0x998dc41e67872664f5bc9b93751a9aa1cfc538ae8390e51c6d0f) (br 134 (k 4 8 0x153112dc929494b4d24acb64ae22a349d0f) (k 7 15 0x90ccd0b12a53c9c90c6c5aee6a7ab64855610aadd25214b4bd8d8a0c6e865552927e90c6e7623c29a7ab769d6755c571dd079192146c48a665aa432743c8394e87a8e172514757485a8e6628eae4ce7e575434ed2393a1f3722220f6b62e4a44556485078d91ba9ab6a185ae67154448a88a8dc967687884a3a8da1f2591cc493a364444496b2717b1b0fe5496b0f2ba2d52354a8e4b2b))))) (br 85 (k 6 10 0x41cb720d2308995a4260e855891341d53330a9808b183a271b2ae44e36888b15696f0f11154a0221483a23091146f5896e7f) (br 90 (k 5 11 0x95a8d1b43d5293c4428d2746d0f88a6494a4f2127a1cd325489e3c947090a34ca221d55301) (k 7 15 0x1f47929c4cd31928c208a53a8c5b20e7349c53c6d1ab12248d891a529ba828d51813695a0f2346a8c28d2191c6e029912b83883a4266c06361228aa8c6f14699236518deb1162cd92c25112a4a68a7a1a222363628651c2d234ac9092d589128d05ba86732bca34f489858b648e56839294d4cd2550e1a50e270f))))
(br 133
(br 85 (k 7 13 0x4451b25a91a374309b9dca7c7b461d93750c9e28ecf250ce5195e938af16a44a470f4cd2792cac4b8b5214b73055e23d470d2424855e18d2b51a4e202778dc1c19d25519114ad434952e57888a568acce0f13) (br 65 (k 6 12 0x4352b4b8611f49557adc7b15ead07344d222794299286a5a1e26e8f91e89c9480d3543a98aba971f44d43278b74f480cdc48e034312d4ce22a6c4e7e0f4429a45ed144ba5656a3) (br 61 (k 6 10 0x4bcac44d1f32a7a5689795a9d070c62797c3254693a3623e89a0ec957851a27b712d2b1dd2e10ea349d1b25d429b) (br 57 (k 6 11 0x485011363ba5c47d825492546d2780a4284c8c518630ec4f59c779291149626222a34860ec90955391eb524a50d470f) (br 53 (k 6 12 0x83d2c50d2e83c6c2996d1313f13d2bcdb0ea588aa9684a866e24ab72430791827a579b61d234dd4b64853c948f24b371370d2ee9da7ecfaf6b7cad134b93724a91cae1ea3) (br 81 (br 47 (k 5 9 0x84d4d372a7232ae9ba461bade632368491b5093c138c62787e41eba8db249b89f0f) (k 7 15 0x16719d3332410a550fd4b4dd425ec7d4dd4b4b8975a99250c5ac961e8da9c95921444c929c1c2160290a1221c80c1cb74dd4254c80a273f5bc8fd2d1b4b875224691e46f64896a4b374ad6787a6c41cc69b90ebd85ea124d98d7b1f52e12e633389ba9757b386e53d8b50d3d4dd139f8971933f4ce568f)) (k 5 7 0x2c509226a116ec9246a1a9689a5c91a6623fb74bc6ca1a670f)))))))
(br 137
(br 73
(k 6 14 0x8db0a4da5683c750d454814d443d822570f48e4a8dca48d8a4c747b23575608a5a363fa668aa860e92c84569822d63646e0f0104c94f4b335468d93b46c80d2c34933555a9061ed1d4b9074755711)
(br 85 (k 7 12 0x101112a788d5dc692931da6b0450ab44b94e2b6626092d4d457b250f9093b94c94a4aca9d92d4b88099250cfd2b53c6c80a3a64a42578e63f83995f21456668dc1c1fe2ea3a0e1473f2bc53a0e8bccc1ce5aa2d2d1b13596993893d8a716a5392ec92050122e5aaa6ca13666cfd4b0cd1750d8b96aaf14e52e2f3346d6252d2d59ca741c99cde3b11) (br 65 (k 6 10 0x8ba6d4f80a3a949934325a8790f988a32bd634cd9294c944b8cd32445e969fa5c2792e39ad54711) (br 61 (k 6 11 0x10114e1d9371e4a94da5c304539995ea5a364b82a62e53d948b9328922e9294f0d51a8457a364b84da0e9592aa726546c91824a818e234b62d3b46cbe178a108d370fc76b5) (br 57 (k 6 10 0x2229e96d070ec5f2c6a58a5a64a7bd9aca5a6687a7f3b14b64831cb52e0fc695aa1f1b20e0bd5195ea764a461f4a70a32bd9291c952e29c4725e1e9b) (br 53 (k 7 15 0x48f3e07db6c45254b864d2c29e964bc4525c3a8c5ad4b5193c2226082383a8691d2d476f09db1695a8da748e4a12e9da8e2252c4f56e873f07da599c50e7e7f24a53853a8d924babc278fe095a9d251f52e83cb546324611f6971b0a75ac7d8da86ae9214a64b0f) (br 49 (k 6 11 0x4453d41c88a0f2b23a8385eb58d24b08d53a0f1b0ec8d8692594c52c692597c4954291842a8c8f649114952e25ca18d8ad3061e9b) (br 45 (k 6 10 0xa5a5c4b89952d431b1328dc3c5a94e4c8ea4fd334ad3b928a743c53b244bad636247212a4c116b018391b2976b22e9fa5cb5cdcb52968decc1b1622bcee22a3) (k 7 14 0x12b29c0b06c4783653c6c17c6f1e4a14cc1bc7d43a8653c3d4621c5728e360ea3684321546570c28715a92946879bd2e28c92a5d1b48c4388e4bc3cfe2b46f1fd5e9b0b199a464ba1e16a3e90e37d2d0f46c37a468792e3ea6c8ba4a3e96a999368da3c306568ba9d464b24a83a22a993f4cd0f9d8364cd0f2589712cb506d0f8d8973252310e2b94e4bc3d3653)))))))))
(br 141
(br 85 (k 7 13 0x12319aacaea90c94928b152ee6c19214949549a669b19290a133d13731252648971fca321e4b8fe9b80a7b4322e50e02ada9c5aa5a0d22189e3fd0c4459a4aa42930a6a380cac508c148509163018b85ba8ca08c6671cf1e42501bd9172cb3b13890cb4934ec90a039f242670ce5b1627f3b94328e5707) (br 73 (k 5 8 0x66a5a84b523e970a12d60e4bc8d0f091274893051a3f853265429b) (br 61 (k 4 7 0xcc5b96a8c4da5c264a751b2425e3e95a0eb5) (br 57 (k 6 14 0x21ca70a7c3ae69f8eea192d1dd2e91a1e48eb612e93c8ca756d0f80a6c96a764b53b6496b070954b8975196b1f) (br 53 (k 6 15 0x4b9928794c632864865a26c5b4ae8225a978092b87a8c40425c7f80d3c43d25adcc53d4d860a5225cb749e029ba1c8c099b7abaa599a5487a288b6328f3230d242646a5b254707) (k 7 14 0x14348ca58488f221d4b1e5525398c536493d16f079196c50e5a215922c45892b254f54391a5ca1a6695c3cc5ae606922c947d265365d5213345acf480cc4a626cbe3052913701a18a7cb4b543c9688764a1e2e96b255385d2d40c1538a7658796b012028f958a161c3325b4b25a972124c92b53b245492eb58f90129e0dacb4110a52ccd2a5423cc8c92a2a2572529e1290b2454ad60ea3))))))
(br 145 (br 77 (br 81 (k 6 15 0x2a49b8a9d3e028fa56b714f80a5622f574ce3ec109945e1a8aa3a8fd0c12a9745d379f8426cec7a2e31d3d1d2034347c9fa6f3bab92b87a6725212548609128d31909aab2e47885284f22659307) (k 4 7 0x10120298a3b434ac2648f58a7b2515e39a4f07)) (k 7 15 0x12525d37085336560ec486c72b09913caf8092a64d2cd70747c60a8641e961fd3f95a3c109326aed59ad8b50e0e8f88b877079d97c57a0250c4b89fc5d674dd8b51a672547866c048ba1e3bc954312ea5a3e56266a32574b2667308a35afaaf2cf2783aac95a3e15755cdc5b56d3b0c9425472b47e4a13751c04455472932686830509ae0e8f86b2f91e23c4191e3b9094764b2b15e93c1d5693)) (k 7 12 0x94d0c9b96a4b94657894b34a999a4f113264b890e4e4e879295268649d0f19a971825babec62d8909fc41abd0f9991710f8696fa79ac99a3d472512e579414454b49858c3d4ba18b52bd0616e692bc8312e5323d470106692a49abe66a1844466cf8c73324cfe11f4b4cd4707)))))))
(br 128
(br 83
(br 133 (br 85 (k 5 8 0x2e67312e4fd6739d0c399168327e3ba571310a669163b87e5a942b3) (k 7 13 0x1ac25ea68794c29d0c1dd432bd6a2bd2e73336c3a7e107508f32da588fcb52e5551b25c4450789a874b5a8a125c2d6569aa533f2be6e24b3725a8dd0c306ca2174e2e9125acae1ea30ce57a1e2e2a2cb5219f93f2530f5165652c972bc83c9ca1c3d16830b787a3617b0f5ed1b5193f20cb543d5e2d41de1e7914387a0ce6b314b504af61d2e93a3620ca346ca5d0e1e9b)) (br 137 (br 85 (k 3 4 0x2364ba349b) (br 89 (k 4 6 0x12b5bd3f1cc968e6a1c6c1cd438d9ab0f) (br 77 (k 5 9 0xbd16c41d5ec3a7f0546c569464ee3697095abd3f828c14452f3723625d830f) (k 7 15 0x2dc6c972bc336a6bb89d89695cd48796aa95882a6a7d2e724de0f2b145a5a7ea6a1e5b0b6bda871b2551a16b356aa8c14683d2cb687ad625d0f3586aa4e367316a57a2e0da83ad454ac443ce21c4b231abc9fecd7110f28552c1255467b15e8783da573554495a86358593da354683)))) (br 89 (k 7 12 0x9929a8aaf2542554520e4e87a2c878cd2a539a2887b34a64dd0f4aa8cab16a879562432d14595a8e9fc144151a3196eab0a982a7a90ad457d6ec3a8f0f2d8879e4b52ace64b4b5085444bda1c3d471b) (k 7 13 0xea5ba8621c148b286972870f12725c4322e86b988b25d2610d4b22d064a43356f4120f2726c5b9367b0915a99a8d2c636ab12e878bd304c647d5543f664ad07cb8bd334829425aa82a9bd83785ea6c152d2d438a5c95aa69fc3e862f4c143d362572d414a1b0f0f5ba8caf))))
(br 89
(br 137
(k 6 15 0x1464a9aa5ec15552453748c6ac3c832ac20e9baed1a8d8a346d87878bb509569913255a376b23685a8e28f395ad1150ecebb86aaecaf4fd0f9b90f46cee2c6b7aecaf13254c6e0eb5)
(br 141
(br 130 (k 7 12 0x57d232ac235524a9aa5e962299575d07f28d0f549aa5e92747d43459bc4697b43d3950956284cd4892715c8741c77378a12eccd29854d947325b3945d0493a3ea18934451f548a5508acc9c8faa522b5) (br 135 (k 6 12 0x28aa0d6d5f4fc0f79722d5f17899287a311a90b6e8b3b8a92848eb732e1cc8f870cd234ac99a9ed0c9edccb53bd5c3997362cbe5cc433b90b57cafd6efe57ca31cf6ed396e95a1c49686c590f47) (k 7 14 0x2ca949bc5b11292b3492c844f5329282eee62dabf651477b176518b73917647a0a842f5595899a908bca2ca32a483a4ebb5088e116b133521284a22429ec1d8b5fcabd6cb6121afc1d571527749d4337858d64cd48484932a1a84f323132aea4a255592563ba0eb116ecda08b1336aa2e7271dd435fd0791aac354bd174959e9461474148eb22db554b642b5)))
(br 133
(br 85 (k 5 10 0x3d9cc2b64c4323c4f1435ba4f0f24e8b07f5ba4f3f) (br 135 (k 6 13 0x264298f616b9310c8b54d23abc942d726d395f56d3bbf9375ceaf110b52bc8b95a4a9195793b54399aa91a4a4966f431325487310c8b41942b715d9ba564dd6ea3) (br 90 (k 5 9 0xbb509215ec9c5e8ef6f1165dd5d3f0f683a424aabc243572ee0e2b66ea3) (k 7 15 0x265251274585797693a3532574b114657a64a24fd391461225b572ee4b230af4ca124709fac6462953259d5f335534113292957212a0cfc9c9ab2791cdc099968ee8d588e244883a8c3bac4cd549bc459321a43121422d09abc7c77919e42bf2650499bd8429aa3dc9d161394850921cb79191147d2d9bd5c9b96f3f519270a3a0c1c28d5ab9cdd76a1))))
(br 145
(br 131 (br 147 (br 85 (k 2 3 0x7316c8b) (k 6 15 0x2a4952c4cd48457d792a5164d976a108d84932471225094466a829e96c45936c5af6909bc42926264bb509e496abb052ba4c82bdad16504b126676831aa5dad684a76b5)) (k 7 12 0x2a4b10ae991e5052d41fe56cd8b5bd97b5b5519d858aa49cd450948577631052d4afa84bd5ddbc5a9396dd812a55d335599d88d4ed362c5412ce5899b2d48577570a55c53520cb541712234a950f362d491b2909a09aaaf)) (k 7 13 0xa32bd5b09b51c7c15e7e2d73fc3935546c62428915a285214d95eae24b6316b4ecbb2bd5c4f372c69fa8628caf176adabd9c5d91c4155eab916355574961e7715a1cc8b2993951845d5c53256aba6ea3928abaec9b1cd1e872869293d20a418b72b20a9b5184247d1e53641a8eae4151650509494d532f4315ab9d5e1eb708491f6b2dc2ed5daa415212429ed9d572de7215e992d45ba2e8727))
(br 161 (k 6 14 0x10751c2224696341494b5434fe829412ad172728d3f17f45a4a2bc4595faf1ab312de4eb388b1fc4ca4a6ad9cef0f) (br 149 (br 135 (k 6 13 0x929ab7f64c44455c94d522cf61ef26770d5bfb4ec9d9c5fd933b94c356fedd89a93653c9a1cc9993576223039392c9c3e94d2648b54e82848ab22e4a6aadc14d6ea3) (br 85 (k 4 7 0xb75ec4364d6f24e3b96f6316e8b) (k 7 15 0x834fc5d9274d57b24e54a6abb28d5aa3cdd9b1419390d9fa1373213691419395e9fa435f08b2ecafaf9255766e2bc992393f49cb6485113792743521444f22bc88c9d3f41cb426aad575479bb3641ca3b9ad24fd21af9452553d4865ab524ea98af2eca32226acfcfa2ed6f2d6bca83274582a64e90c1c28e7f113556b05))) (k 5 6 0x494cd435211469688d4c952b528257eae4b557939254466ea1)))))))
(br 77
(br 80
(br 137 (k 6 12 0xfa46b04d5294ab2c487af4bb236a5899518a33052e28d6248d075dd3c46d4b20ca34cdac23d439f888afe83aee6ec38bb4fede2a43d3049babcb12229718283a22bba58a2d2c566733f8295717) (br 133 (k 7 12 0x304b7212a7c845696e871165796e4bac4792563c80c46e46a0a1e96ae65594c2bcd63c90e6309722d622dcf243a0c14d63432822a75746d0f4ae4a4ae1223e43a0e4f4fd2b4c8b15050f4dc4b57a58a1d16a3) (br 85 (k 3 5 0x2470f1fcb1106af) (br 93 (k 7 13 0x60cb7a8caf9394b67e656ae9383ea12a35048ba12a098ef72324c55d7b919275b1574966ea7a3e2d72753657532a6498afa6abdc1d5725d2791d2c90a7a588f241ae62988fc5d2b14152e9f3f5193749d932dc834e557a99273b141519266bd0791831aa6b9c8c9328e5b1b) (br 149 (k 5 8 0x43d07212a792e43d2ca0a1e304bd16c8b319173048741cb7519271b) (br 141 (k 6 15 0xc110556d1749582b995fa7c8c60d0c60a4c212bd4b8ae8f90e50d4183a8c304a35ea82a90bd4b884af546ad1b791a1e4b89951adc4b89716d0f1b4791fe4645c8741c3885f432dd46b1) (k 6 10 0x25a42541bd9176ed9f4867653d734ded75720e4392e47e2ea7907a1d2c45d4ba785e62d1e245435ed8b5ae6f3f22e5b92f0f)))))))
(br 85 (k 4 7 0x43c8ba4a84a5c44e2e3ea1e92b043992eb7) (br 130 (k 5 7 0x9713f37a8c57a3e5f4b75d9454e5218da271717741) (br 135 (k 4 7 0x958d6504b7a1c6d3725651937a1c2d13) (k 7 15 0x1b4852447f1ccaf1473f49c30527514e61cd136c90a4895e07d838b143c8d468d24e5787d21d4661d6b53e5b4b0a314658a36474129e92851d5cc9a4a5bcfd2791cdc1b236c8d768992344e36518fe7927648d1f50d2b518519f5094961650e3645d1b8990923e9bcec84e4e9608d9de46b1364a9a08a1cec89a7a7d2dd414965a97)))))
(br 74
(br 80 (br 93 (br 137 (k 4 6 0x4449746d0722254c5cb5) (k 7 15 0x9757d1f24a8896e446a2c9a0c4951141dcca0a0a8fa4c54a8c2438d83a56507724e63e42963230c1496575312b46a4e54d2c214b1446566354b214b183a3f3b088cad3d41855b065aa0c5a9172328e0e1a51f0b2e6ad8a395a3f1b)) (k 6 12 0x97334a92d4af08d20d5e2be165485342c995b96aa31072dcb551c6c5ac4c930a90cc8d42d1357962ab)) (k 6 13 0x25e824ca2e0af4ca35174949791a0a414812348391e8d9cd135aaec34a829294a9192e5656b0b12193925264b58586924cd9294b52c51a2656eab24a8b8af5a952a3))
(br 71
(br 80 (br 93 (br 102 (k 4 12 0xfea090746a4f2314c9328c95d4d4b46d13) (br 42 (k 4 11 0x58a0a3cc8c8324ca31474b1471b1470b0d313) (k 6 15 0x27a3ca0b231051e4d20da469a5076314c9328c9ea9e1a59f49e575315246d2c41e46499471b10622c46299470b0d31314629926898dc0ee4689a36458bd2b4a314c9344cd24b))) (k 7 11 0x1064992748e867f16d4b1628b26e424b5a594b4fe561aabd2d4b1458b155a8c458ce58943182711fcb511a92a12a09165aaa5471b09752d623c897318bd4248b2d54622d063d9570b0b5518b5a58b54ba3713)) (br 85 (k 6 13 0x419267f24ea4ac621c8d0b16b1352c24cfe89c6c0cd31d8d7b95886a5a364947791a269712d9185d3352623626bb11aa3) (k 7 15 0x2969fcac6b27e9393767d93a994652442d5c468de4ba0abd20e95cb436c7cb59185e9028d246a9a5aec919052347f518f71b0b54fe5635a364145e9028d20aa95dc4c425463d891aed0628cb74b8d91dd6b0b019946b51bc8d5d8b548c8bc16261026caed0693)))
(br 68
(br 80 (br 137 (k 6 11 0x10b12e83a36bb0992d5465591b41d774f034ac4b52a5462a55e4b92620e7f14660a0e8d2a577170832d4a951a176b) (k 7 15 0x2161d8a60c1919acb595853838ad2d506a3107518ef1b24c4ad076095a28c3712c6958aac1472b2572346cd6117b5a4aabab47b264a32171141895a96249562d48b85a0c1a44b204ab17c633f95e458ab41c8c85952a324e0ebb)) (br 81 (k 4 6 0x5aa2f1324a849ac5ac1c84a1683) (k 6 15 0x3345aabd0f10747d132bc930d698a4e86a0e463c923153135a9134b91382aec44d771b123435065a92f0b0fe8d9138791346c9e41d7644d2eab)))
(br 65
(br 137 (k 6 14 0xa633a0e3ea2e5596a1f56b14d172d55aa30a145d46af15a9715e93111a7aeaa6ae69ea0e41c83d749ba0f4f20aa5c5d5abb1570f) (br 133 (k 7 12 0xaf29e8f8974de5655d81214cd52c7983a8c446569e84f16a93cac630ce8b83aec839465baac50d378792741ce62acb510e4bc8c2f56e298f6286aea5cdc138c695c7c2d6561d8c7075d8a189d2b4fc244fa84af546ad) (br 93 (br 149 (br 80 (br 165 (k 3 6 0x22f075d54d444a3) (k 7 15 0x16e23a2e57d895460e7f2bc51a5c96a4660d7383923416eab5a4a88dbc41cfe5792e4b505b7f0c4b64a515514d60e88edc8390257907b792fab20b9f0a3485052c56e9a8cda8e4ca8a4a88cfca0a5ac19325057324d838392d92a2327)) (k 5 8 0x10517a40adca2a5b3557c48d055ba6e4c6bf3f2be51d2c5aa0b27)) (k 6 14 0x13d2464eda557c2835791a23279b927a5ab49a942066e1d6b509472313c4e1d9238b91731849cce4cc8c714584995f5453513891a2b3527d9d1722e9707)) (k 6 11 0x35495a0ebd2d4a1a6ab120e95adc5c6863f92b1ad4b9aab483a223d93241d465b821cac1dd6ea1d8c7352c8b8ee5ba6f0f28d5aab16356a968795e93))))
(br 59
(k 6 14 0x1fc50c6d0f11341d2b46889a574319d073f88d8d91b5b8828f258c8c93126a1d8d4b12324cb195c3c2655e87c4c6696289c6d42ab0530cc6344d430b1074dd5e4dc53559268b)
(br 137
(br 62 (k 6 12 0x20e7f46c9729eb5a2e549175d95e5aa8c7b22e5aa4c4caac414a625c87518a38589721d2625d5628c7b21caf24cab838a343c7b24cab45cbead) (br 56 (k 6 14 0x29e5aa852320e11a2f8461da849715a9fc162e22f2343ca64c96aa31425ac2c304bb50aba4ca1e93) (k 7 15 0x57956499224bad5172650714617a5aa8d323d8538b92e16d5e8594f2d51746d765583190e3dd2cab2bc5e91a5aa9e8baee0ea10b51bd76318bb3d90e4b95e5591c4b90e4997624d32b5885cad070bd2c4995195625d1b41d774f5ad4214b5ea8c51cfc1fca95092eaf1528895abb24e2e6b)))
(br 131 (br 80 (br 35 (k 3 5 0x993f8c6bb17693) (br 41 (k 5 8 0x2762156f858426c723958b58da8c5ba1651a36ab2164ad0b46d4646d26bb) (k 7 15 0x2865ba169b91b52d3795885a6aa896f46d6e6b0915ee3696d0d7315148509b1a9660cac42c9935a86b985c5cf0eb89822f91a8c2d8fe4595e93aac35a968583187149ca935a2cb72bc19916bd8a0d44a94d5275ecd62826b319fe462347b0faa8932693340f72b13d325f51aeca58b78d95622d7693))) (k 5 12 0x48cb50e61f44ca1caf9192651a0a2f89da4d2328d6abb11b0b0e64c86b49a965d946ab)) (br 143 (k 6 15 0x1432b4532dc2846b22e36bb0d61ad4b51cac498e625652d2d4255aa32dcaf21c7324cd6458b755ca72312b519160b74ad463da84d70b) (k 7 15 0xc12dcaf318b72b546ab0fe5782bc5f51a856e4b90e9bc8c6097a57a4c91a2c9b88d2a41ed6b9b96ea120aa5e0c84a4b733182dc973499aa15188495ab73052535646bb0b751851a855e939170b21e5b8c12b6462854b12550c8d764984ba8c7b859c42855628e364385ba6e1b92ea3858f610e6328c6ac8d76459267d))))))))))))
(br 131
(br 83
(br 141 (k 7 14 0x2a6958a9c7c8bead3ba595357d7b18f0e2d505326e62dd3542c8be7c319178719cb62871718d2b2a63d8968b8d9b98476f0c78737a8c39873379162a5274845ac24b6b301b8ce5b51966930bd1cc43153c3a4e5b6493d2b52782a6c26d62484c396d0b2668b608b12d54b8486728592ab) (br 137 (k 7 14 0x267871662564989631d2c9b51dbc25631a8e96199563712b2570b5192763064a8cb326ede1b90c0de66c9af6c383714787a596c45d2b18d465599c9a8c6296cd96d3b1ed1aa189891292b24a5b0f054d937859635bd662d526af) (k 7 13 0x304630b7998c12c6868b16cbd8e62a25ba4f3720d1628b2726eb9906af16ccfade57a8e5655911a192728c5b95e93cce76b326c52d6347d5f4ae5a5a8a34cd4b49cb3146a5ad62221ca32d49b60899a964cef695a8c57946b3648428ee7352c5b22d570b)))
(br 80
(br 89
(br 132
(k 6 10 0x2ad92a4935526829bccca0a6f53192bfa922ed6349c9ad26824cd479b9572b056d5498c37221c6fe49d6326b3347d51a4898d466e23b514d4b792c8c5aa4648e9248e4b1b)
(br 136 (k 7 15 0x504436825a8bb26e0a96a4a2a4b5af6529165dc9cb75466e1fd57330fe57ad64dc83459052c4a34d87f55d0c9c89520c419fd254dcab999654cd375252593cac49caf28cbbc49332ecaf2ae99a8d5a163335ec66aeee628cd70b056a633715ebc9765ac166624aa957c3dd0ec713) (br 100 (k 7 12 0x4aa4a28685999fc1f5253fc9c0fa92a66853f94c9ca4229a82af07f428d641aec12266c943493643923333f80fccc3e9954157861504690ae429f5767b0618dadc8da1621c5b21631a266f99890a3a6fa08692451d505312a28596e532a242d519ca1a6f92a8c21d5e21d4628d7699) (br 84 (k 0 0 0x0) (br 144 (br 141 (k 5 10 0x1c51651976504b525513494ff5f05721c774589e66cfe5dc2c92cd4b7) (br 137 (k 3 4 0xbb13596a6f33) (br 133 (k 5 8 0x18967c5aab4a0c9c91a4e3593ca093396abc2b666a32be2d55abb) (k 7 15 0x13318b99aed9b1874dd2399dec99916ab1495fd372be66ab9762eea24dda34964eaf96f6b2f651845c9e66247275dabe5bd8cbd9464d88b66c5bdac92a6e6753096aaa8348cab4dea219a4daed7baf96e293412ad370a096b659bc164f2b)))) (k 4 6 0x4590b3323b1b1258da66a309b92916bb))))))
(br 93 (br 139 (k 5 7 0x6391a6649adc88a7a98a4b3526e38ac651a277b) (br 49 (k 5 11 0x1b2833346b53c20a5199b3342e22469b27d26e8da470919b25) (br 39 (k 4 6 0x30656b3cd45192b41a2644ecf5f126b7) (k 6 15 0x672364d732474b30f6342ca344c52c93a169accd93418849b283b98d6242589b284a0c6bb189aa0c9b16e9a9ad4b0af41867639187d2d546494b58990528d272b14628c9b99a277b)))) (k 7 14 0x22624a8b8c691ccd135590b419267f13c31aa648e4a09eb1a086f54c4f9986e1b290c8cab24b1b23647952378b911364fa2ae1223d6aa313350d2355a364989f271323588aa0b33494998991342d46af)))
(br 89
(br 132 (br 85 (k 4 8 0xb1c1b3e45ccc496673b2f6b7cad1b) (k 7 15 0x2dd272449919a58a3456a1b41132549623d1225499a5891c448fa928cd2a61a511225499a5b24e2c4cd46994589322c5526f11298af63b932549227911b908f2baa7a22546489374f552b509dc353d9997b4eea6495319589da6f0d1f52591a36c9)) (br 136 (k 7 15 0x12726489aa42bcb9abb2785ac6a19212bc5899a2d95e90c9e562ea9099b0d1f496a6e9512196a6f25163319993389b2422c5ac8f26d2b3786f4dd165aaa44aa62c92466626ecd91695ae641cce8615a98ccd4f2d6270530e5ba82cf90b2c5413f8589fc1f21899a76259bd4320c47256bdad69da864dd9f506667f938b64588b19f504ff3316eaeab) (br 73 (k 0 0 0x0) (br 144 (k 7 14 0x2250d2544690a5e8ef2309a9bc4720e669397625a5dccd4f9188b8dc143f916aba4eab2664c8bd2a2b6a1693a245251550616b6a4e4d25a669664a46d479e8b52668dc96622bcbb23f2b48e1a1bcb5264379328547d2ac9) (br 100 (k 7 15 0x149504952beab955938b89c44aac67211f91a6eaace6a21629e8b69da3f1b54539a0c9422658ccd1b49e4b31093a44b11133150428962bea564b2d26689939565514c5412824d1664a4cc519bc994ac5427a7d163399996346e9e177315ac145852760515388a32ed62147334ad272bcbb9884c66696cf457d66830d) (k 5 9 0x5053592a1a8ea34790fe45a4eab12d47cbd9997705))))))
(br 85 (k 6 13 0xa31469a88bc854a565215060a12d2d54199a96939770b88b04495130ecbbb38bb28d259588d26e2e0c2731fc6f3bac42ee229925631a76ab926888ef09) (br 130 (k 5 7 0x9c9318baec3089cc6cde5ab0446d15a0aa44196a28cbb2d62711) (br 90 (k 5 7 0x121435b22ab4b44e22bb2230b2229a902444814d506a3) (k 7 15 0x92a1ac122491264a907d2c4995da1ad9133505176c9226086caed332108320489244931946cc5c11a86b6576579269930642282c1928588d9a084c9032117ab1468b1364a932aec8fa8e12212398c63585e2f91ea32128324cde1214ca2e3ea0c1328d5dc24848363ea8cf323)))))))
(br 165
(k 0 0 0x0)
(br 134
(br 83
(k 7 15 0x25c24d524690625d0f4153655c4c414b1938e24696e54c0c4189740d565ac2c0af16ce228a8d9212a46b24a55b84a4e2a0b24a54c847e72a32dd424948f4a5310952856e4ca7e51a0739588a31924cc954d2de422a5aa14514d473f1463716c28cb74ecab9993385e1c5b9528b13254abc3893b4ad536312d8599b61d525bc0ca1882d6e0640e572788854a1ea32dd4d354a0c0e12b3)
(br 80
(br 89 (br 132 (k 5 9 0xa514f584fe51a06b74ac648a34869b250a3cce6f39) (br 100 (k 6 13 0x54916a09367b50c458acb296249152579763f12740d0bc887ea194c888da49d769928691899ce525445315cd059b943a389b1366f22c9943a8c254a64c952368feb7) (k 7 15 0x5dab443a8cd52dc2bd5a565415364a22d272aeaf43daa55c92cdc43d1d465bc84a924e4ed0b4ada365d7f2074f50d139688b55851a4e5899a90ccd434ec28d5ab9c2c4c6669f895ccd5f1310bc8aeebb9b93952428cd554a92cd14781a764c687592165bc86822dc5ba8d430a999a2c99b0e5aabc2a4af99c9cbb24e5bc0c2563ea9f3761d4721e665ac4e0b11))) (k 7 14 0x113146ab40c5baec267272dca94ed7626692a8cb585858a8c932acbb89858d0cb4cad1381c442dd275d9469192b26d5b47e162ac9b42e272111a8299ab28829a48d449412a62ac113240daa1aa994cd1758b6458ab309))
(br 89 (br 100 (k 7 13 0x6916c7747c4f4e2a093b21693c949590a642555244d3617645a54af2a49b3d89b49c93a2cbb2674342d134791348533112062d90350d31afa462269dc4495a77251374342c88a1e279b9234df0ea388d11b2544492a229b222a943a8c234a6849164248b4d91e558fa10f34a2281a2d251fc7d4a9114c8691cc38a3ea0a227d4249954840d16928fa952c59ab7) (k 7 14 0x8e90e2b61638ad4949325188b2656e2244ae1e43d5729929aa13181a93059c8d5495399092726c50d2726cb799949a090316c832ad170588ac41bdaa928c22b45596b2511a5594382ade52256a792b9b9332ed2b2b90e3b83d91e5dcce4e6f06f9997695a2c44e6e3560aa0ad44b74ac5aae2543962d5722e6e4164e5baae22a91062656ea68b13364a2b4b75595b4ed374ae1e49d511469eaa56b09)) (br 133 (k 6 11 0x12ebb505032ae9b92ea328283226223375056244a42505826caaca1889ca4a0d2582ac932548c16c8c190c8c06323d4711485b254982b5) (br 93 (k 5 8 0x9741440d624b5376cadc899178291f4dd135aaa42bd3b9b898cad1f40e5a2d60a4de4727) (k 7 15 0x58a6c4daa4609626cd0c588b792927304993668658c9bc9c92c3cb1a5ca395aac2f91e5185323c2f8a6a3af8a34ee86419054cc60c3d361624c9b27f0fe3915450c4158a3499a6d571304aa0a4399b2b3ba26478b525c96358cd44e7616eb1246d9425062a5435188d1fc366868324b272dd4f0fe46c4d5703))))))
(br 136 (br 155 (k 6 12 0x105a484387f1b95f4ac9e51a84b52ad5a2a53926cc3aae63331335693329e633f0a95449b42e665aa9ebb) (br 150 (k 5 8 0x9291d971bc832ac18d514d50bc39068712554a16a7) (k 6 15 0x10b2642c6a4a074746d31afb5e41afac390baab2453aac40d3fa78988ee6f15d8721e665a84e99ab6aa54f05))) (k 7 12 0x29c92c3d1d2ad3748c53c142c5318da9a9c9051f4b5569320f651a370f21f2392ca4236a1539392ed6a559250b18da9a6aa9cb587a464d4b6ce66f210a18ea4209522672a710b53a664c95c44a1d46478579ec870f687d1ca72c681dacbba8f4312b42d0f5388743e8ea31768f92890d7d430a15490f2ae86a715f54a86570a14853129ebecbaf64da1e36c9)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, false), (98, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, false), (97, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
    ClosedState 115 238 (0x80040300000000000000000000000000, 0x7ffbe808800000000000000000000000) ∧
    ClosedState 115 238 (0x200040802000000000000000000000000, 0x1fffb0100000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 91
(br 133
(br 85 (k 6 10 0x405252971d1763f23a4d16c1d916b9a4c9794b3590e2659b110ee9799b134bb255379f966a10809ac7f11cbb6de7e1ac4d1fceeaf) (br 76 (k 6 12 0x295b2d0aa34d32459921a0a7e52ccd9bc7466a43352423a937c6b424cd374bdb22731d5556311139486a32515556aba555413e8ba8e99b1507d1e6b24a9359096301) (br 166 (k 5 10 0x90a729aa0292a34812b29099b1d2b29099b1121a8e8d94e4b94d642a5) (k 7 15 0xb1444c90af29642978a55899a4a92f254b1336e226b4b4dd7322a86a0288dc7960d7214bc509165c94ab13349512a2556266dc772484b1254cd19b71d39d45092a0faa123c9125486a22a53ae0d55142444bdacf655ceb6d996bce891404a659d373f92a475234944567ebd91659cbc530d659a9ea9a6e7f2572a1431d434a4c950114311b88a1244b125488a970687))))
(br 108
(br 141 (k 5 12 0x475010991d69aa09725a94252a3b210712663ab11225c96a5296305) (br 165 (br 53 (k 6 9 0x1525355a7111dc8a0c98a66264a92b4e20faa9294ad2f89b6d03b22c77bda8249ca0cbe7e48d4db3d6c2b6429ca628aa12264714e63b49) (br 93 (k 5 8 0x1730479f916830ec20c7b9faf6b3a3c579425a94c5895a4b9425f) (k 7 15 0x2f68baa73310c34a8a97a4cb3a7eb4d6c138eea9a2f1f031a0d2620c733b841a4cbe0385e132770bc5f218a68f92ca19062986359d17121adcfcf61b29259d3fad90605eb7a668362c53258ac4bd268f89310c58c7c9fd6cf63b05e9999f5bc978f9268b))) (k 7 14 0x414b98a645899c1583a188b45c7717c3b16e460ed8b5cea622d4348d0135dec404d6908a4a026b2668fa986b919234cd176b24e18c775ed3f99817dee460bd9b20c35cfea618d672cf230d89fccc9fd4c564fc58d4c764cd7b59d23107532d92354c2aab33320d175b0d6d18762392f11ab141666bb)))
(br 128 (k 6 11 0x12745d1f2428b941334b157a92534b145d418f8474e4b588ccc48477a4921525262c55ec0933424978fc8c1631f446f60ec358bc5f242835feb6b5d4c909274e692c0858d063f1b) (br 93 (k 7 15 0x1212d41ad164c6f6b3a2f1f262b4af652498c7e4315296dd9612ac5d9f85d47f1e26a86a4a8acfd1fbd82ae233f1388547c934589f9176103c499749e284931071147e2f3312f47ef610dd1af2dfabea7c8453e4369142b59f92747ece21a5b62a92cfc2eac26322c45a7f7b99d6c1168bacf1f3591f24da31d8486f61d98c2713c8b59eb723031a4ab3a86b6267498a9a359e3f1b) (br 138 (br 88 (k 5 6 0x16b28699d6c43666b5a2cb49179090d99d2c66a3f1b) (br 73 (k 5 7 0x416675b133adaac1b52fb48a190882a638d99d2d1b) (br 53 (k 5 6 0x2674b297211930506d4c943692d622d67ad941a9a367f) (br 48 (k 4 7 0x1334843d8762591655a367f) (k 7 15 0x2ba40a3733111286676f0f6ad91d458b68dc7ca985f2ccf61d89647c774451655a367f08b46cfe46e3e2520aaea361ed8b5ac4b0d23ba228b2ad1b3f8bc444a1999539087b22cab46cfe391568d90c10cdab4a661ec3b12c8b2ad1b3f934284973db16b587625916a1a3657))))) (k 7 14 0x292b9d6d8b14991927a1dac36a425ad2ca592c8b0f61ec6b45d53a593f45c77559111ad168d8a14458b0ac9320b5b1378baf6a9d2c1dd53a592ca492688a2c499431b5887b56c8b46c45a4cff330952e549a588b1deb64163628ab1a869ca4299dec8e88bbf91d2b52a476925cd2c24d16a98763dd6d1b58899dec4e6f7431a399acea9d6c90a0a58c6cff1f))))))
(br 100
(br 75 (k 6 11 0x1475451f11f4c62a93a36849b422e67a5aa691a360c6bb20b1f3d8c547d332115647d058d8b12e4b3a99fc2cd8a4495691) (br 87 (k 7 14 0x54d174fc3a95ba691d4c9564cda326685acc4ead49f2f25f6712f2461359052aac634794248831a9a754e94d2ac913d85d1f51d4cc84978674dc8f1c58a2ac90a674b8a84e933331074b5da1c8e956548559ed3ab114d266429889d244712663a2751d4e5239291d8ac4c5751d8a8995d96305) (k 7 12 0x47cf68da16a50b13da8458a2a8712214288ac4c545467438ba4caac2a6162da36444a1315564ea3c19c8550932558a5a848510a5c8d227142348ae4f111558ecb347882a128511e495714c8fe55c450ebb)))
(br 88
(br 87
(br 134 (k 5 9 0x12e5090f9510f8314a49dc42e537a5a8248d77171765cc14ab) (br 142 (k 6 15 0x9e6b0ec831dc8b89721c9d3b98a5c85e1d92645d05419ec508ab4e94a4aa465317445e3e24d5ba198a710ab1ee861ec3b9fc872554224e3e99) (k 7 14 0x2ec35a1638a54ab22a1ae0a990991ecab42cd6932944285cc1429145325581ee4a1744c2920d422655242d4acd26280a128a8a11c499668f480a12929354159a4d1114c90a4194a409743b8a14395612e438f6774c8cd60d6545ce2445151fd0a9d)))
(br 75 (br 108 (k 6 12 0x22ec794344e7e278ee6b27e1aea77b0963b13f43d6c4392f4c539a88a51ccea1cc77509ec20ebe3a8714387521c694ca0a8b0ad4748da58d1af74bada46bb) (br 66 (k 4 5 0xecad9acbb46c5c9324491a6d) (br 51 (k 7 15 0xa1bc8e243a6f4508b21d1763e8b9f11b8f942203455d54b5451b36dec5b4da46892d159b69137459768d88dcc5274958f1c4874dcdb571561dd174344748c8fdecda130d622c451dc4f54d17a5a268da4624d1a24d4918a89c4486a8445ab65da3686c7c4a5f51d43452a340223e9ca1b4b5aca9d6d1348c2721) (br 56 (k 6 10 0x15b459763f15c7b10e20cf6414d65dc448fa42128fe56a1a690d68d9761d8bb8b89197c4745a4c1f8861a5263d8fe77) (br 86 (k 7 14 0x334a52a692a268d8b32124d213854de8ad894b56d13cf9650a13ca1345c691b22280a1a82d16f614284d16d23720a17c83348b24c972849b41ec792c849d1d154051f094e607647c8e41d2c3bc4c7e2951b2123e2847789aa65ae367f) (k 7 15 0x3491a952e43b1dc835a5210ee1d9063349d9084c3b8d6419b44a89e35876499fc4746921cb93687a228aa0ee8f8ab1d3a98a0da22a84892e43b1dc83668932e4874e8a4a3e47ce67746a64348ee8fad21a51f446421a4b9368fe24a80c7c329a436a853253)))))) (br 93 (k 6 14 0x6ca3e9910b398461b8aa258ad34a8450a5450aac93099435b2264ab27622498952350a41842a6566870ea558932150e5f266116cd8584e8d91bb3a2e20d0e67) (k 7 14 0x11a3993a449491cd152e532771165c8fc1dc6b4c902449a4468d217c6b3d88d3385691c6b4ca8417c6b1166750833902a1226221b49d0bc6b3ba1c3997221645d7d45414ab45cbe26517414ab238a159d3f12c3b42d5b418459c41d0e24d0d6459570d18a3f8da85264429569d43a4c22d0bafb06284ea172a58289d1755611a1a8ea26a85012a4a52145294c710da444a18ea650eb3))))
(br 85 (br 87 (br 76 (k 5 13 0x174410899f4d62092a1eabaa68ba455178e87d1753abb2ee8ea5e3a8758593acd) (br 71 (k 5 15 0x474a512a358bb315014569645666a1a4b3f2162763d232228ea0a7719a6298c91a4b67) (k 5 9 0x224972949119c25cf6771421d8eeb391c2249788a0a5294c274b52e4a5244f65d))) (br 75 (k 5 8 0x1169faec17d8a809dc52d13628319219fa2f4b5d9671115a93) (br 67 (k 6 11 0x1846b2249d4145997749176459665290117d1f111138587923d8aa116a3b8f2548da315238ea4c4ea0a314bb2cc2fa3e2226685cfd265d226358a61391667) (br 59 (k 5 8 0x20a46ab4991111a45562966455015c87f4059a8f) (k 7 15 0x1751a4593b1118a5ca644497222d8f59d3f42576314cd525254045dada23a92809f4a588a3c569326283dc2d1559866aec893151ea103f8d252cfc63478d69309d0d50b126222ecada3624b15424983124cba02722d7685c444fd762ec89458c6a127e31a4c52e7eb38c64584e09e37b74797c23c635d97222c3c8d62d90150c5b6696ab3b1e458c68f888479fd2622e31aecc55099c23e2227e31a3d266f))))) (k 7 15 0x35ab6a5c551f05190a230b07b6ca3e21e16b5050c3b3d9167f0cda4c6e2a10a7f8591b1ac8b42e3e42c46cff1f37820b334862b6b47c2a4c63d9330b578a90a12165e3fc2d0eb308da3d6aa5847ad48b828859fd2a5494b22d0e5695e35a4c1b249a2d1b5c9223a95e97)))))
(br 137
(br 86
(br 87 (k 5 12 0x2224da162e8fe4e89b40a0a9f0275013da0a8a8fe6b619b24da64a5) (br 79 (k 7 12 0x185665a987010c33fc543fc2c90a225148287241446920373b2ad17ac9172ac918e6721943d0ce4bc1429949112844bacc8b4cac45991b42cae1ec4297c533387b4c5238b8a12152ec50729488a5487745c7358877409329d) (br 59 (k 6 15 0xa5c453946e3ead86d3590641486b10458ca4a975628584baacb320c58a8491348ae319fc316b14ba3481047d9a5cac52e4092a9927e4162ac3) (br 75 (br 82 (k 4 7 0x22282a42b12431524490a22d9) (br 76 (k 5 10 0x50a7e8186b2e5160b8462e476b106d588d23e922b30f683) (k 6 15 0xd3114143d8a7a6f3f09c37a2d032cc7e04592a03451b4d9484a24849aa73114962e2cd032547b22d562cc348536910b91949494a4b982ac4444311cd032144db65628d))) (k 6 11 0xb18b9029b22c4aaec618868d1868a9069914261a2ea52061d88199cbe17ca58b936ab0f631929252b1414aeb3)))))
(br 141
(br 75 (k 7 12 0x27cc92941d976558d61fc914188fac4b3284ee9913e528a147c774c94c17699908da4899c64606db85895255c0ce69c91f11c9c9ac63bd8734e4479f8834f86d2a4913b9ec335626194a2e4b33f92285) (k 7 12 0xf697a0aab30c444a1598854da7c619761ed662148aa650f4f95c40d365d90355af61d8c61768aa647b0ec47176b7b46998bb428e25f05f29531abddc588f62894a8ad1d3e6713110a4c8f6b32a4b54f9861fd5677))
(br 136
(br 66
(br 129 (k 4 7 0x9d314529fc619364c94a6d16cd9) (br 156 (k 6 11 0x4dd171dc872e2ada5e56d0f330c34f9765996c5d966589fc86abb8725299df4d90589dc87249b34b) (k 6 15 0x1b2aecc497a6f495352528e9b9362ecb33f8ee2950e143b4b235719cb4b22872d2c8d1ca3e6c9dc5d7d2aea3a2f7313abeada6692958e1b374fccc286338a6ada7c77262adabe674b)))
(br 56
(k 7 14 0xf232a0a9712e44abc579175887b5a89759a0a9f09f2256a8116a599362d51d1b562870871163597c41474cd4b9174e93e8d10559952628359391ae3e62a5cb3225629915e2253e4747d15e6d4bb245884a5175da5d3a5493e264831129d27c9757b0c2249d579864dd664d8b32c4b5414fe2c446c2d0e1fd2ea5)
(br 51
(k 6 11 0x908266c8da9715d58a24a517b56d365d97d4148326d5e378893b89b3f889162809123fa6c774f8bb52c8f977213652e7b)
(br 46
(k 6 13 0xa526c0dc694fd212efb34be6e2249d3b899a8eab5c4bb8ba7c8b8ae7f252579b254936629124e91a1f59252a1ca69663694a99)
(br 41 (k 7 14 0x30cab09d4bac42852e2c4fe6d2945293e4dcc31b9371f9172788b2389b2b8be45c9f11cde106af30c8b3b8c32acbb18b210a5868e66d3652e22e9b30cb522cbb2949f1625da5cfe1f49f284a5262b4a2e80ac4c53250e7b) (br 36 (k 6 11 0x224a52cc4d88e2f84722e5f9b8829ac9b2b8a122499324589525aa7cc322cee1032ee6e8291c5dc5c4d9765995cfe2ecb114a58c2cd94048e965291cd0e7b) (br 31 (k 5 12 0x156b3294295661929b22c80accbb438b32ecbe2cc9b578de2ccee19261a6c559dd2e7b) (br 26 (k 6 15 0x474cd06b4b8fe4fd0c618ad2f13618a9b438ae619165d850a1d6645c6494a872f85745cde3b84c9867713264a6cb3578872cd1726c669525a9dd3e105589525298664a6c7d194a12426c9dd2e7b) (br 21 (k 6 12 0x11709c4704eac5364c94a55a1c5794a6195c5596262992599765f106439bc589666493256c58cfd4d2ad312cd5e7715ba2ad2a5a7e1cd4b369b230e4220c6322c56d62559dcf697) (br 16 (k 6 14 0x874d8870dd172faac598be4da34a5324c322e6f1122a5625999277142528762c4c94d966af10e59a2e1f5362c4ee9f0b1324c34d8ee97) (br 151 (k 5 10 0x85d9ed22ba86da70e40d05bea1c8f8f69719a82d1c5d92ea3dcc2fa0737) (k 7 15 0xb32944b8c3368972bd6652d0c4b94a27e877f12e47525a1dac4da6e20a6b26e2e1325094ab3176599ac278d62a5624c94a64a6d0e156c5324b32ecbe152b12cc58abc9909d57b24c33b87745cde27e599454193737156948ca4e8e6871065dc5c4e8aa5496a774f8bb26e2762e2b90e9b0a14393e52acc8b90e6b3f8c510345d625595e649869b2fe9b8c68b93e831628fa026c9dd2e7b))))))))))))
(br 151
(k 7 13 0xb6e55ad1d57d5654d4d48d13ea392ec930c53559b494591a1e2bd1f43d734de3a9a9b24de722cea8aaf694cd3916652c3d379493348c8fa77513649d9b3298a9332671f23e9dc54d90da9e91a66ca60a99)
(br 76 (br 130 (k 0 0 0x0) (br 161 (k 6 10 0x1354dd292b652a7e8a9152cd3f9b915366471d2ae55d17a2a7e8a85652f9745d57b49154fd594cebe51e1f2525301) (br 166 (k 6 14 0x12151450d2c94a2abbdf48acdc1762b6931264b52ccae2b0ab24ce92949214fc972cf2230c9fbe88fb0d0bb4a4725) (br 171 (k 5 10 0x11f3664629523a5c75292b64a44492ec342ed23255923f394a53b43e469fc9501) (br 146 (br 139 (k 2 3 0x13b48d3f) (k 5 15 0xa147c4b840d3f4bac4b929ad63795e3f8ce55e1c4f99ac9afeb58cf6727299a2a9fa1f47)) (k 6 11 0x7f4cd9a4e86726e433522ac95648aca452e2a2854a61d77ada7e598972bd1f514d991c7448e6aaea7a9ba5301)))))) (k 6 13 0x1290952855e4583a9dc6721d4745d3e21d661b52eb1234b48ca3c8a22e96246b0c4cc9143d3e28f3343c915792ec9))))))
(br 143
(br 91
(br 89
(br 88 (br 76 (k 4 9 0x15a36a37451a4a28d35d4f485c74b9) (k 6 15 0x7300d53da48ec59051a4a164d4dcb94585f0fc4d1ac7322d0aa51330dd9a398734694a42aa43990d42a84998bda3a5b1ed0b46cfe9f14548516258508963494c3753ca2a428b9d9534ee3697)) (br 128 (k 4 7 0xb92643aa5288b34489324f92e358ff05) (br 133 (k 4 5 0x4bc9ca4f2133452952509326b) (k 6 15 0x8b23c970b616eb61492e60a50d0c794f451484f646c8da77051d82735b529725b6689b972a5459fc4592e22cfe6b))))
(br 59
(br 145 (k 6 12 0x1152768589dc2515b3b228e8ad476724ee86b122a94a8a8baae9c879a6a174b27250e969da173d2e2ada8aa594540d4bab8a4a4cd94069b05) (br 152 (k 5 8 0x4153d23a82a55210adaea7a8eac40f693ada366b03b9da0648636359167f0d6949629ea42d9) (br 138 (k 7 15 0x17709c7b07e663fa4eb1a2c9286330c930ac8b1ee6650c7b9ba4eb3d6c45c0c14c9bd6d8ba689f8887f2d36f67d2733f7ba1a733b1261ac9399b3e1ad115271a4cd374e6f645d5f4454d36a4223c9922db34b1331b4d9b7933338953fa4f1b) (k 6 10 0x252af8ea9dac48ea54a0ac288a365166a9dc149cc8445866e14675be16264b5285266c9051ad2112635a54f60ad82a424a9ecbf4d))))
(br 53
(br 139 (k 4 6 0x10559d21131a9ac699aec4c94a5352a1a5734b) (br 179 (k 5 8 0x11e578ff4d60c579d44a9421b485478512a5013984cc6d6342cfe272c6496a6859154e6468b) (br 169 (k 7 13 0x2552152d2f1695557397a969e94b4f45b7113db88fc4f4b1cbee2630c93196952ceb8331a92ae61cd918d916c5ab62438d49e9685d3490a7a9a89788a3a80890d0492df56952e2a475115295142d254064699) (br 69 (k 6 11 0x25d151928a94b7b22a536622c4d9528c6d5d274bd2c5dc6d1325489e2a53662134956354b330ce3644c8fc5723c38a9a6499ca2264ad369574bd635354a1b3952f264ded2f231555a54152a470b) (k 7 12 0x5dcccaba4f4b12e47c6c4bcf65f55d336362728ad6c829ee4648e1667d6f24698d5e96414c1a0b3346d4b31dec45531a5976b1a4685a3612e47897499774b46cc7b709c2ee6693a9eb187f1ec9325eb649e978f)))))
(br 41
(k 6 12 0x912ec3091a3c9227b13e489cc2d876ad87b8197640e167f04a8ec2b9da4681ab640c9f5da5c4f8630cc7b48d1636736404d9bd87f364b63669607d8193ec366c7b405335d87b12aa548e168f)
(br 35
(k 6 10 0x5b2468aa4c371764999c2ecb124c42a96e615cb1126950cc767b1cc48d035da7640636971161b5234c4a5ab93148cbb4040e46cbb4b95e8f)
(br 29
(k 7 15 0x49867051268b93eb13345d0a92146d2d526338fe234f64ba54589525a9224b931454671b47b1fc974a9941ec934a8ba669f424d523694a4892eb911a204a52352a1b30d4753d58a848d9762ecaf97a968088d4353d53457974339082d9167f15e25cbe3f916bb4052a52c0cdb2498fe5dc0c630bbaba4e9f8288aa46a5a4c7f0998a91a918be4baed9a8f)
(br 23
(k 6 12 0x17d0b22d1b13e1fcf6117154c485a95231ed1f8b2ce819865d88631927414632c526126bb16c430dd274f88b75c33463499b25dd5c4570a3d8633e926809fcaf0b62bc9d1f5b116a5a3743)
(br 17
(k 6 15 0x12e3e9334ed3e3f88639ace13a06bb0ac4b93e9d92c56d7354d3b4f96d0b09f2d89f5d87f45a168f)
(br 161
(k 4 5 0x15b0fe3aa2c66c6c24c333d9174b)
(br 197 (k 6 13 0x495151762fb35750bb2f8f645d2c0cd4b4fb1ebdace13a0645c144fac40ba5f9e8bb1768f6688f24e0a27c975882c255053d92e2ea58c966246d4b73) (br 209 (k 6 15 0xf63a9634b66c0c6399fc9f2c4bf1b04998d672629f11e21c0c972faed0b02de5f4f9ee6613e5f05faba6e7b0ac17a593313e33d2ef652ecea984aa0a589ee060b12fa7c6740e368589f2ed175b) (br 173 (br 11 (k 5 7 0xf68f21692a728dc0c4797f23ea66312e1b91e9f) (br 47 (br 129 (k 4 6 0x24a8ea969529aa0a4e8dc14cd) (br 49 (k 4 9 0x7b27c0b06d8f0ad534ec24d3f1b) (k 6 15 0x7f5bcf76730cbb0fe7323c399763d84306c2bed85b618bb0cc9310e664cd670f68584a9ec335d9862d887571b84a4f75771f9e9da4e24c43b78bb4ed2e9f))) (k 5 8 0x570fe5da2c49d1b8299aa5c0c19856bfa963da366314a18eae9f))) (k 6 10 0x18c7b24ca914b46d3b42cf65f0a6aed0346cbe9726681b3685ddc4dd76cda664ce764dcb9a5a3731276a582f9ec7385a36a5)))))))))))))
(br 71
(br 97 (k 7 13 0x4bd1b0da3e93a48a649713282a6c64a428a92e15c66a732725e36414cd8893725e5ea512a9ba5e9f116859052b89b15d1b24cc542c8a9fcee13b4b42e6e4c5152964ead06ba5a16af2426687680881c55314dc8e828448a249d353124a8dc564e20642a749b2bd2ebb) (br 100 (k 6 11 0x4742d4b990a2a4a60b1b17d17c4ed25379094b3c87f2ec5f5260b111095151d9e98511a6714643250a5244a92bc9f217372b81f5765aa7cb9294af3388e22c8dacd2f2f) (k 7 15 0x82a9ac3aee41662496468a871495154c47ba3897aaf5325f2342e6e495314564ebb19aad0c694a0a12a773d9371de46b510b9390b26cae334eeb311b828e29ea5e9b88595c6749c2747f97a5c9b0ce9392f1b5c8511f50b24d5a5799a0be5c97521414cd19a4da173713685c9d66a5)))
(br 87
(k 7 15 0x36a66b10919eb2419cd61ac272ab9dd3ab1414f61633b52c404c952f264b162829ec80a4a6b298b11b536598b14eccd4f480d2c9b2cd05a1a6440c4f18d5355d674c84ba6e9959cbc53531a584cac6b656cb65fc7b50e762c54d336160b15099a3b22eb39c499a1725404d64144ea1a8e932b14d84bcbd0533567111368586b1ecbb42d8612a6b3654aad)
(br 79
(br 76 (k 6 13 0x8a92e448f622536b115ac5324c316266aa4224ce91aed2f0974cd5746c1b9ee424749b588ad82a5eb3) (br 86 (br 89 (k 3 4 0x1dc4d95d2723697) (br 77 (k 3 5 0x22e94ac43fb0cc5) (k 7 15 0x7b1fc9392e3b86745a169d9371dcf75b0978d8773da17730f743236858971dc3b9ed3b30c52c2eb6172ae97a86230f697846a18bc258569d8d91fcb53da164590b4ec46a191c25e3645a163d87f19c4bc6d0b1ecee53))) (br 136 (k 6 12 0x3da37210a526a1a46c142961a8eac49ba8e4b88f2f0a51ee4282962533345991726cb31dcf65d2e294a0a8b87b3b8a618a589ed366731abd99a998cd2d9b23b89759859c153685) (br 151 (k 4 9 0x4cc29a3ea7a1d9ecce4b9671b) (br 141 (k 6 15 0xc331479334b149c1711d471627713693acc9704eac4ee4b9ec2a4a12148d5d99a484cd6294a1f44aa6d6a588a62c48d334ee6709d3b92e2c50a71) (k 3 4 0x952ae3fa66b1))))))
(br 59
(br 100 (k 2 3 0x54c44b5) (br 90 (k 0 0 0x0) (br 88 (k 7 15 0x2b4892cc24c9b8aa6485086a13451fcd91b23fce55a06d11d3290a2c4b26c938990ac331bc3b298e21391f85649a66ff3b2427b2164a2ae98d2c9b1fc61926358f75b0a63f87fa184b1a532428f73b8888920aad264851ee3697) (k 3 4 0x26d3122497))))
(br 89 (k 6 11 0x4d93b1123426e7b88a942b8368293752ab48505f1cc695888d896b12450a13ba184a3f0b48090a34ca436a42514155a56c1d8973b1399dc851b1a4b90fac92453297) (br 47 (k 7 14 0x15a4d926671373727664987170ad8fd2f14b3b888a916248a163603b8889e8ba468dac4a1294a62c4a91b285294ce09da4725155168d89e8bac55a972426c90a29822cbb5cd3b978a68bac51b40d5a6f) (br 41 (k 6 13 0x1152253145c4486a9899d629b045e2233ac4854d98a5088b9169b1a4cd56932970568ce8da6c8b5896aa5136c3) (br 55 (k 6 14 0x15740d1b2bace54cabd0d0333a2e9b12f05c7b50d1b5899207f1a5626194a548cf110908da6ca2c2713d0345d622c51a62ab53697) (k 7 13 0x8baec3d8589867b8b892c5d574de868da6c1cc45d62549867b8890a0fe8189e25ac48b2355a132429453647f4849d3d92f1ec8525ac45c93242b24d6970f69ea0a13256ac53da1a3616261a0a54c448508b58ab52e284a5214cd2e44bd2346d6266ab4d6571365496a06d5694a449324451b484f69b24c2e4da099b22b51b4da5d622a44ca6d9267))))))))))
(br 128
(br 89
(br 85 (k 6 11 0x24f1b0fe308eab74e44155a4c8615bcec1a55a5b934244995b91e5b2865b91e9cd9411cfe4c91ec39292648f9ba4e1b47f4148f0fa994b93323d0e1254689a3eb35050cd25c8b3ca0aad2656f11) (br 91 (k 7 15 0x4a50a3fa7c97588854c8cd2c52134d5c8286b244854c9620a8464a4b11895b42d1b1f905268b1264b6484b134d24178a9244858595b998690968d9dc2648d4f9225b2182153eb125c9a2649f2446913e4896cae2b4b921c8b244973f92930cec2c4855490e4781e4eab14f93b56c6b46c7f4b88d4147d21d3311) (k 7 14 0x4ec443b90645ab48508294e228d90a9719a3a89d82f8e6778d92e850fe4e90a94ab5622d475282568514a53acd2c622162ad82a7c2152e414cd4853e8d0a925e22a6a7247a1c3b9722a8d2429394f50e2d88dced392734908c5b2728520a5890f112bd3e99)))
(br 77
(br 167 (k 5 7 0x22a3692ead12e47c944f8fe438b121cda44a6485) (br 155 (k 4 7 0x2426194358ab4869324790a57c944356311) (k 7 14 0x4547b25c5c87b569561ed3e8f24ec38b52c6ae2f13e2b47b589865f0773da4630cda4486291aad2152e2ac9f47d0c12f4356a3651c9749c4bc5c8788ebc1ec5690a973b84bab52546c992148e1ec8925cbb2ac9f47e8c56a4a2c6222c6361dc44a7caf23c58a5e879728e2be4e4392e2bc9f25c8fa1e2c939625583d9f4c54f89f2bc97a1dfc888c508c6b4364a8d9154fc6d224af25e8773)))
(br 155 (br 71 (k 5 9 0x4a52748c9724686a8a8ad344cd0c8aa42266533949443a2aa589f11a4eb0d9b11) (br 47 (k 5 8 0xee4bab4710bb2ac972b623250975895a5c9768521a2c8bb4ed154192eb7) (br 41 (k 5 10 0x56ac475204872349930c4badc6196a2e5322c48d264b942897568431ed6e77) (br 35 (k 5 8 0xed4b09788a4a5bdcc458569fd569da97431763d902439326196e83) (k 7 15 0x3d93311222aaa1b2509758a146198a3eab414515adadc1ec7316c8b2ad62116ad1c4852dd9a264c51f52a22a45cce974304b986ad58897889024391a4c862a167b1f53e286971f5155ba0ca4a2215e999290a116559071525d6e230ad0ad30cf6b7ad87b234990ac5b1fcc32ac8b2de8627c8b21c8d264bb30c3dadd062f05598657d0d4d5689915e5da164a22ab113e46956cd8887b42c21a163d9dd6e3b))))) (br 161 (k 7 11 0x11749c6708ea7a5c56abcada364584aa76b591cf64badc27e45c9c6ca5d5630cb54f9114d50f4949aa23150b54990a57c8c2b8fe6ca5d6e8f0475787b5b92e25c4462a2bcf63652eb716ec3479ac1ed5a4b9230ed5e524d92bc93c4525558c32253e46c8299a9ea13150d649c8d6e1865aa7c8b1863fa5c8898656abc868593dadd0677) (k 5 10 0x27c8709991adc9718a619762af23454975ba73490a4c8c5125d155ba148db64a6a1f65)))))
(br 134
(br 77
(k 7 13 0x3252130cb111a52a0a2c46b11a794168622a989664bac48d296722c5335352992ab4abaee14245a4a8f0c4855564e0fb215646c9e4389333dac66e4a49da4f5bb38adced334dd662526ca66388d956ac4999e46cc168711)
(br 89
(br 91 (k 7 12 0x435849ea1449d21b9855cf87e1fc91ae9d488a5e9e934574ea5714288ae66b2125ca7282881a22a521ea92429727e52222a514a8d2b49d8fe9f2866640c772867a2848b0d25ca9442a7ca985ac4529922949740ca158858a84d715) (k 7 11 0x9390e4593a5492eb12343b8ab8190b2ed5e8f12e4e9054f89da1d375289bc2cbb478168a958a1c5885b373d821e669ca4e9f2950b110d246a0a252970e67f03f1ecee8897c4292e695889b8de93ac54aad))
(br 155
(br 59
(k 6 14 0x19a61ccc5742cf63349f30d1f1109f21c9d589525c9164b91a47986851024683da7c8d22c3fa5d6261ab410e669d61623a871e521445b21ec8107b428fe9f0f6ad21ca2aa45495a8d15236a2d62b7)
(br 47 (k 6 13 0x8b9ec3690b58a2a6cadc8b30c8ba06672ec7f142489764fa1c9711d234c929542536ca52d2919b3342e222dc5da16c6a12a5aacc3819111a4752048715685a349f30db28f) (br 41 (k 6 11 0x509222c54a4b976b7176859ec4b93e5798652ab430d3e339765792e852424bc91c84873370a484cd1e47642cce5450b40d23ac885444fa1e6868f) (br 35 (k 5 9 0xab25e3f99a3c8eca5a177350c3d9161622b9b2b730e162b46714a8523cfe21cc930d7683) (br 29 (k 6 11 0x2bc97174672167b12e338fe4694a5797661ab417685ebc579879512e4690d622ecba2c53f454529fc972ec9166adc30cc915cb72ec4f97911496423c875314bb2259a8f) (br 23 (k 5 8 0x22cab1425790b88a0630db35b50c366222955a4547b2169090e58a956e83) (br 17 (k 5 8 0x4392e33c44619564be9a30cab9ca864248592a3c5d91525c21cb185a9506b7) (br 65 (k 6 12 0x12eb1234c315e618859ed3e3f92e2e8ce25d0b111864f94a8f0974f91a6187f52ab42c6b61635b2b88b4566614a8aac4578588b0b152c2c973f88aaa4af25ca15d8509b497455b2b7) (k 7 13 0x13358c5ed8354cc35dc0c5d8f699d2c4bd255462b0b0c32947188a9a19b119c8812349f2955a425032164a14254aed0f5bd6c2165e9c96e266595dc852674b0fa7188eec998fe1cd7685864aec5ca4a91aad0bade8c3152997a962ad9b43)))))))))
(br 161 (br 59 (k 5 8 0xc31871112e5798645ab49dab62d848b34f645adc8292948d155ba2238888b364a8f) (k 7 11 0x15e4bac4c32344bc445788b2952ead2de454ae22ab14a6b653e662ceb4d6d834cdb222cfe27f6722aa6cec38a9a534774b49adc22a9320ad95b9054b91656c8b1b249b3645adc5baae66decb625cb70ad6c92644ae49799b2555a3c4cd29454935b8de2dc9756cfe59c475789292eab3242ae4e2bb0c5345b1c5b224cd98aadd1e6b)) (k 6 12 0x2072f16e5d1c497a1497a2b755ac4c51525ca13650397d842de6685a0691a7f4d1b281ce4284d95bace3b92ead2ae50992c0a0725)))))
(br 155
(br 146
(br 71
(k 7 14 0x43c4ac2c5d96a5b89d64a8484a168ae3c10ea185a8781064c2c85a870fabb02850ab8e90e112ab4c96e27a5d21d2164abc8a8ea549124eab262a8e3352199a520ab6293acd4be864be171107b5793656972252c52ec5d8ff154f4a0a5288c2d562223174d2cd23ac9530b2225653254aed6f03)
(br 77
(k 6 12 0x13a8eac499d65210ba2c4c321cda8e91a9913b4a51758932618c54f91a13a4a8da12a42b12352e57ab4276c94a67a4a9324698685)
(br 89
(br 91 (k 5 12 0x1af6856910c4d1861e48c2caba23331165643b14456c46167f142a195315) (br 85 (k 4 7 0x8717c771129f069234773f92ead12e99) (br 100 (k 4 8 0x11a26b1ab6a9a9ea149ea3a99) (br 76 (k 4 6 0x2ecaea7a8e9528710fac87b1d90b28a869f) (k 5 15 0xcd3da7c55d112ed3b50d274f83aa7cee13d5e4b91a43952850971449f5891aad)))))
(br 47
(k 5 12 0x7b19d8a6196a9f2ec972ac711763d9862753ead27655a163a976b7)
(br 41 (k 6 11 0x8aa2f3b306adaa343177331430b1622ba8e2c66613f1516c8b3f89525c8d22c9f30cab4493d51c7b0ac5796c8b2ad3a27cc35561677) (br 35 (k 6 10 0xab9865591733067559fc579174702be2b4327cfea3cec448676162a91c2c30e66458fe54d335d8c92bcb72ed299d84c8e28919c7b61433c561683) (br 29 (k 6 9 0x15340c81a2c648fe5796f3b2ec2dd4227d8b0b133456862c4894866212eb11d489508972ac1ed3e5595e8bced8a16ea13161677) (br 23 (k 5 7 0x2dc2314298959276ab5b0f6559864596f4310b4f9165d8235b98683) (br 17 (k 5 8 0x19c55d0cee99116439725792e5da148aa465d92eb7) (br 65 (k 6 10 0x13f26681a7731133536b28bd54a9ad6258f69dd0ca8a668593a2dd76a10ad9ed3e6192e25a7627cc385976c5) (br 161 (k 5 9 0x2d4f655b22b116221a8f6728e99d6479115589423098a4e912cd) (k 6 15 0x1ecb70f63895a1f87b0ab25d8a2b4c4a10fd521284b9ec3fac83fc28c31fcab22c97338a14c56f5b16e2769f1fcc32bc9762947b39334ee6373))))))))))))
(br 91 (k 7 14 0x8ecbc87484a5a5e9095952d213bb6420c7b12c8b5691142515b6aba22d4b8e8948a2aca66ad5751d59ac4486b6b9b164a91145d21475151b44325d0656d0348c764448e25c81a3ca6474a921c9720688a3cbebb) (k 7 15 0xbb438cea1d2c2d4af2ecb319c834398759097468ba4ea3ab10629771d2349d4a48ea735d5351e4453b59cbc5652f13a2e91ab15362285272a6859972418c1da45127ecaa0a52b152c58cbc6b59558ce62a13b45d674d9835988b9fceea5ab24fac4529632f88859563394d642ad)))
(br 89
(br 158 (k 7 14 0x57a3c20d6252ab4284771756294adc4a48f4fa3a122244f243a7d3225275454995b8a4a761f8b681df481e9442a8681e448190e4bb0e2ff594d6af6924e8aa7653e0690d0427d5a4c96121d6ea1588851225d1351d2d59325) (br 161 (br 146 (k 6 15 0x3149f28e08b2349f5690a773f8ae2e6ae938ad264854bac44f8ae57a4e4bcbc4f91e3d91a0fe7749c9723d56cd129253514cccd2e562b7) (k 5 11 0x7f1dc5749caf25c82a3d3905725c4d589061fc8349d4aad46c20b15544ada3b292e562b7)) (br 146 (br 91 (k 7 13 0x40c4d69e5250391a4e21f415355153e5e2c4a91d6769cc2c3f8992a44f9338b1537f11c4c9525cd3d633304690e3890aa915a9905b429328ea7c975884693e4b8da8eac4ea2b4b13fca45685d2a5629099b15) (br 100 (k 6 13 0x21c9710b2225d97ab258d742c51a2d2438d2423d10a47a221d9536d24297a8ea8a6694a2b4d14d42a363d934859631d) (k 7 12 0x42a34ad4a4c2897cd89d2172962d7facacf1111e38c743f81eca23aa7cee1fcae938a92528aab4854b87b11a4b8da54a150eb12fe238b6a355d0daa7c750e4844ea2a79097568978e93a4dac444962874fa6456a224c91e1fc7b26466a3cee23e4e1a5152651140c8f4b899d64a90ea1fa2281a3d0eab))) (k 6 12 0x7b4152f156528fc492b68194c41974a3aa76720a454a540d2397a728f25e58a423dc6c242971fd6217c3b5594aad2ce5748aa52ad17482c7562b7))))
(br 161
(br 77
(k 6 10 0x4749725225c7f82a2aa693aad23c58a968290a47c44214ad4a91d2644ba4644a2ac930e7a2b445c673d9127f23a4cabc3da5d6325)
(br 59 (k 6 10 0xad08d324455e562535266cadc6196e56a0a88a3c2dc4bb0e3656cf625ed64a53d2ce8b8b725d17b48db159d91622a4ea548e9933d1118a93a44b351f25) (br 53 (k 6 9 0x1fc97093828c994a2ea6adc5356e4bc6c949298a88388a0a8f0934b986378a1444ada4d6e2dd175784baac2452ec91118aadd1f25) (br 41 (k 6 8 0x13b16c8b1ec4f8f63392f1b13b52c8b589b2b715e2447f4b845a66b11fd6f251b28aa3a5ba22828ab2de4a8f) (br 35 (k 5 8 0x1e50513a951331fd162de764ce965a50f52e3683126588459fd0f8aaa29983fc54932751f25) (br 146 (k 6 11 0x1871749c672bca28da488fea7a5c9ea6611b22cfe99a1e232862ab7186819562d916ab941938ae4b91b2ad3148c66c556e8f) (br 29 (k 5 8 0x276cdadc5b92f1b0d95baae8b8bc5bdfc52d6e9795b4f12f948c94a62a88a0a8f) (br 23 (k 5 9 0x16e4ea5493a2e022d3942b120aafa9693065588f2d91556e83) (k 6 15 0xa996cc95356eab85693d6d3b16e3792f1b22e338f6579153656f6715e22d6f7f16e9795b4f23a4bd49948ab4a62a88a0a8f)))))))))
(br 158 (k 7 14 0x9ca5f1d485094a4c94145051d42535a48b66490a2644eb25424d7024fc97ab89981c942b48f1575b8da722644fa14ad18aa7f0442e744c90a2c55aa11869493228491abd928f1329489dd6d92264ad58d9e4a9b) (br 167 (k 7 14 0x8aa0aad21c5891a4c8e24392e21d0b2523a97a7e9c95a2dcd94ce3694a1e4bd392b50f2b699b2b1b9088ecbd398aa0a21c7725cb716e3f1923b96e5b10b4556e3390e4c68e930ea64a144568e4556e4ba842cf298d93985d5c8da1648eb29ae048ac0e4a8f) (k 6 11 0xa595920d0e8294b4ccad58c4488a1293a468ea433909f3b88aaad29b38ae9392f1b2662b2c9284b52e4ab43899214ad4a85dc6d2743d3b4553390899a367b23a9912e4fab56325)))))))))))
  · exact (br 136
(br 137
(br 155 (br 108 (k 5 6 0x45d4716654dfc1e57d47dbcc5a3695cfc47946b7a66bf) (k 7 15 0x1536f0a8aae93a26de308ae37c9f35ca48ba12bcade15345d138b66d2b4ee527f11b4ed2b62d1c264a962ccc4ed2b36ea294a66a3ac48c9a68292ea711b434573545aaa4fe1eca329c97cf8b12a51b28c5e264be6084ba64c147847d1f1e4ce7ebb)) (br 163 (k 6 12 0xd55b4478cdcc6284fe6e32c396c6288f27e326f18a4fe328d11d23e3286a5cb10bb2c6c2a995149d55869198db74b7a7e4f91e1fc6f23c9f8d856ae76f46652d3) (br 139 (k 5 12 0x232828b16edcc375026aa525b0a3a2aa6949aa15896479334ed166dafcd3) (br 147 (k 6 12 0x133151514b3536b633eceab91999dac1330d5851b6e85fd6d6f59d574fe0a5454955cbf4fe338314d414dd3793e4b8b13657e9fd4c54db24fd9f8f) (k 7 15 0x3f9265891b67db299afca29aa8d91e4fa677f2cb8f306bb8dd4b505465af1ab732d953434d512c8f4acdb46d7e5150d46c8f4b8adc6d3b5dda73f2a22a5515f9a634d053746cafd734ceaf6f31eb9ade544bbdcc8da5cd39fd9c4fd8a9995d4ad3354e52df)))))
(br 134
(br 163 (k 7 15 0x2d44cb74a0a6e91a3221d2e295ba19eb52b4a5208d927d9cb397446452b76ce6b0b3294b59ba828ce0c37d525052d244973752a244d92089e2e8b529cd5294a935d6423646aaa82968a526f678c8c5294c16e8dd5a8993072226c8d554b558460b76ea0b6dd1bf37c1a8c53c8f1bccf918952365a23e6e59d414dc852eb5125a9bced2e33c23d6b4fd3267d9c33eb3514edbab1) (br 147 (k 7 13 0x4b44dac2b5182dd0a52ccbb6ee0c5a9bb7508d918ac952b7a77375a894a76972365a4dcb7a474d11e9912ecf4edbab10b79fb4ca89221338d2d59f9485a95c4a91a5896a6d29e4793e996c89ca52b13659f0506fb7893224a74f8b13fb6c5353b6296b9499e4cd292dd522ddb2bf) (br 159 (k 7 14 0x48c6ca52bf25c91983605774ed75565ba4ed7e5255b565234e53782d4446cb691a6e968b13656a2c4d95fadcb9a4648cb14b9235a867c8d7e5466e96b14519ba4bab233cd95f92933cd982c644ed4d16f29588d94a57e15b292ec58b660ad3) (br 111 (k 3 4 0xc542d050a32fd8b37) (br 179 (k 5 9 0x10b30a8c92f7f10b5a8872653b6ea0a69dbc62a5299afcb2adea893b5161617ea364c91a3e674f) (k 7 15 0x42d7b54c42d33b9ac69f1536ca5299afc4ed1b2b28f4a9655446caa28d4ccb5519232d5734dc4ed0b6e96b595895142d336d86f4cc6edcc6ecdc9bad70636447ccd7e2a2d933e0b4f1732b562829b64f97e25cb160c4bb6c679b2bf4169f7f0974f9834cd7e16233cd95fd7e8299d6b20a6dc6e9f77282b4aaa96a0a4cd7eb985d96252b742c4db85af6b51624f91ed31ba52afca8c166f6f))))))
(br 140
(br 130 (k 5 9 0x3549b94e23c9f37d322b5832953c48b3c4dd4546d295292926ea9de58b5e96ad9) (br 95 (k 6 11 0x245494dd13295e42b4d567d44488b34ad9f3309733d49375224085f37512c51295694a930dd2351d5a9222351d548811524b99d1b13e4ba3d7ad9) (br 109 (k 5 8 0x2ca54b1454e629188f4dcbb6e983332faae95a96ca4bfaee3069e3761f0b) (br 81 (k 6 11 0xd94dc6c94e6293c988f68b97c4fd52295b27f1229192e8f1176cab249a529f26a9195d1356d4752d4b897165613c9bacf14e5159e264a962c3c0af374a48f2a58adf) (br 186 (k 4 6 0x265290d54a5822d4dd4c96d4755287) (br 67 (k 7 13 0xa791e6fc2c6fca4949aa47b3c5b96a54b642eca7375822f5221348954d648791ec799e6f8dd2d4d524492aa6b3bb0fa268ca6e88d34c6ca53252662ba3b6d3743661e9fcdecfad13785a669499e29c976c8c1374d525299af491112a9ace7c568bdd152d5b525565524cc932eccf225822a5b3910a76092e5996e6a96a48835134895492b11f3354c94a673f53d8f37c47b3ecf83) (k 5 8 0x33d0b5e467a2e4cd9449537c598b20a66a48bd2353329)))))))
(br 146
(br 106
(k 3 5 0x6dc2ccf2ec6796ac1)
(br 148
(k 7 13 0x16b3b45c5457e9f8abe5d8942efe4fc9f2fd59bbace6f94d5462f230db2fe6aa897f5bc9785cdc2c75216b67488b39b65fd372a26f4d547025450ba29354de6211a3eabb0b2f551acc3c2469b29d62ac97e6295ad3)
(br 71
(k 7 11 0x2c44dd63091625e9c4588e284964678dd2fc97589a42c4d25aa12810971ed1521cbd45d62790cb8796a2a3599b8bcccd51a9b0448d623161ea88d1ac4794b9a699051b766e147374b84da56b1162958788b12e8aa6d2b5f9a6d9)
(br 155 (br 50 (k 6 8 0x6e914ada8ac4a890f5bd4f1bd630b0a7549ba5a53f4256260c542fca36e8dab68b11e4bf5e92ad9) (br 43 (k 5 10 0x9930546589b6dd1e4628bd6ca6685ad4d313b6c962bf) (br 36 (k 5 9 0x2045f8bf3998c5890b5b502790df958a6a79365fd5499a2a6ccfc2f96abb) (br 29 (k 5 10 0x56c6b18b33454adade99b64879a6a715714cb787afe1f8be2c43fa7c2cbb) (br 22 (k 4 7 0x16279664c11625eb645fc246d9623c97699) (br 15 (k 5 8 0x104b112b2b14cad36cbf14e4d98a3e92a5697e81) (k 7 15 0x6d96242c79454d92c6c24114c6ca1691cac58ab425a56459b6bf1623747948c97235cd4d89bd484db64bb42d151f4a654515a7879256562d55a36d7e810d9304b16a482c28712cc7d614a628cb1958b15697e11))))))) (k 7 12 0x352dd3f548f24c9b30f0c56c93284b745052da889197e816c9762fc4dc3d2d998a7c3d2334c6c962bf248bf34cae09b4ed633329c9197e39b64cb530f21dd2e42da65f8a7923998f667ac4b397eba8b2aca13513285fab323555b22d47934cbf2b8a79be8ba7f2310b549323cc3d0345)))))
(br 152
(br 148 (k 7 13 0x52b136481182891646522e879359ba465a9a6684db5260a2c4db4177a36d05ceab45164e43d5511aad9a8829c4ad4dda62fcb162af4519624b91a5f859eff2325cbf2dea9cdc525b6b59969bc3e4e24f4929d5b4dda6554db9ad3443d5593a6a525a75d) (br 141 (k 6 11 0x1590bf34cdd8b93917ec1adea9a697a9db145e9a65fa3a17ea7cdd916e8d32fc36d96aaa095b27d4f5e646d917ea08c56ea5a45d5969c54968dd4b5169d8becf) (br 155 (k 7 13 0x1672def6ada76b1087decb749c93d6cdb58ccc43d62538fe2b5522b4bd3766a2b56e4eda71509dda49144b32ac93ba4a726052d1b6bd146ad548bd2a4952c612c513f23d62609522baec254c51ce9a11ac515c6db68bf23c73195ba26a653048f1cd7ad9) (br 162 (k 5 9 0x96a9ab7b1491a1ecf0a9524b187a825b65b331a6a0a4696d1ca0a46d9) (br 89 (k 0 0 0x0) (br 169 (k 5 12 0x45d474cc8b64c69adc5f4ec6c9764b666a392469a0a5f95c6ca8e23e666528e1bf235066681) (k 7 15 0x6eac49518aa91645b61eaaa2509059ee6568cdba9686f8296b63d7e5ad9b36d17879a61e4c52250916a5e962d9b085eb648297e5261e69dbf6a53d4729e8ba8e69dbf4e31443edeb121ea09a6d9307328f)))))))
(br 110
(br 155 (br 88 (br 172 (k 5 12 0xbca5a451e495a4f63585496149cdf57508f52db45453243a2f65) (k 6 15 0x59d75bcd34ccdb48ba6ac2da45f702d48795e72abaadb615950545458db24cd44584416c9614cd0464cb6df551c1ace59cbf439329d95182d24c0905528bf34edb3916744932296732d)) (k 7 10 0x95314b5159858bf36d058a8b52f4a7212a362a449aa4e5661628d3f17d76c1095564db8594636ca39989f13995a468da8cbd62a0a9922a8b96d54535518f223d3b21ca3b38bfc8c3c9469190f6545eb20a5a6a83274d465a47518289f2f4a6ab249eaaa09469aad57ed9)) (k 4 9 0x51b648942499092cdaeec19162face2c68f1b))
(br 164
(k 7 13 0x1051a682dbc8598291df4aea9a569be315632b6aea3ca4b5a8f1b17e82b5445529253272fe9a244b12648d1b58a38b1a2fcc51b6da132c53e82650547a524556d3992942daa8d084a34c51746d24ac21b48d94d35120a73c8bfaaa7e829cca8a4eb1ca45a97e69a3c54b555b37)
(br 98
(br 167 (k 5 11 0x5fc6d2304ad45934ec8b4b897918d98789748d6a2668910c44944ada672325d7f37) (br 170 (k 6 9 0x11b2fc4da56448b54552343c47a1e4fa5d462d4971328d6d81c5526ca135b0ad44a2a4be0c8adbd7f37) (br 155 (br 182 (k 4 7 0x1095657921e6997e632726c95284e0458a3cbb) (br 188 (k 5 7 0x2c42fafc3ea5cd30f424559a68fab512225d332d) (k 7 15 0x53575515154b44b702baa9a2fe8a849c412446965222453254a8a25a974573228abf28db225a9fa665bd357559545aca136111551535be9292a539a697a96f042f68a5f569b2a6a6f5455665bb5302aca8abaaca8aa5a2cb591b4acb2b711b6bb426c39d17d586b242cb8c9e8ab2a2a605451535996a6b91))) (k 3 3 0x58469ca51b))))
(br 170 (br 68 (k 5 14 0x8d248e632902c5adeb0aa694d345fcb55d067afd05c58d3369296d932ad) (k 7 15 0x1b29b25ba961579584bf129a68baaea5abcac32b17948902549326dab42e93756ac235132848cf609b24126eaca528488d575b2052bacacad54934569aa5e9526087f4566e6c9944de522b53235612408ad549b27120a5f84a656c10ae6daa482a652a7d)) (k 5 10 0xd546c42e1e829a65fcdc99d6ca89519faaea38549330f133052d4d32fe6f612d2549321b6db4f))))))))))
(br 132
(br 88
(br 146 (br 155 (k 5 8 0x1152cc2b4bfb892b2b4bf948ad2fe6aa68bf37eb323) (br 105 (k 4 7 0xabacf2315759e47294d49192e8ac2d27) (br 145 (k 6 15 0xbf1365690b68d515fd5ba2885dfd794ad5b94a36a9973572af77172a9a376715145533328b6545154cca23c929525154cd1a2e3294cd6b3f1362dc9b5f95b1f) (k 4 8 0x972cccf5fc74db05fb3cdba5cd50b)))) (k 7 12 0x14926a91c149bb4c35a96bf0bf91c3498a7a568d35c98a5244d97e56cc498cf434cbf91a3b0da6adc4749da497234e7a86898c14bf2be8f97ed356889ad49ac15464f4b931491a0b314356f3920a0df058fa265dc6295b0b17f179b8db988bf33d3f9189f97f2333cdb47e1b1b26e89a62a091a28e8fae54911b62972a4cdcb5a568da9731919494f63a12f2b5053d2361644d294f49a8c66996e4dcc60adf))
(br 72
(br 130 (br 106 (k 4 6 0xa49299ba26ad25285a542e97ab9) (br 111 (k 4 8 0x8fa16948b32291aad26424d5a4b9324f93abd) (br 141 (k 6 15 0x22c494fcb759d272531f4dc95a5293a6f612b2b0f049eace4a63e93a6e56529b0ec4569bba126aac9b62b4d92d56f4115a5c8bd2b6326edc517) (k 4 9 0x34c36ab4d92d447d274d5234c55a6cd34bd)))) (br 139 (k 6 8 0xb517add23e949314a6c2df16a919a646856a648d37dbb4d16a5ca26d50d929cd342cc59b92336e631b) (br 133 (k 6 11 0x494afcdc8fa8e1bc9f9ba334b2326e98b5926a5ba52214ad2dcdf536822b2ddb0897a8cf46aa54db) (k 7 14 0x13549d5f15a47a36bf50424e93564b724a9bcd5415f8aca6a5bca56ad5129314f64497e4b91adb464dd34c65a366146724ca9354929be659aa6ba5862a5c629368d37546204d54a9254ac5ec64951464392b5121b41ac8d537c494d537d1f49cd76b1aa5664b5b0df354d74b17a9b2628ca1a9bc6d7e46db723))))
(br 152
(br 130 (k 4 6 0x9491e4eab465a72b509765a72b9) (br 148 (k 5 15 0xb745c4692e679bf2350417281aab22c3ae6a5ad228a824951a5eafc91cdc37e46d3) (k 5 9 0x2368d549b25c8bf52cdb5e8a8d5d379ac8c5c82255b4d4e51a5357a27a69c6ccb37e6b17)))
(br 160
(br 108 (k 5 7 0x2e495172cb28c3767ab0851b7692992934d13a4696aa6932b7) (br 92 (br 134 (k 2 2 0x37d39) (k 6 15 0xbf2db732db911514ce7e8597359e46415668ac6469aa35b15a4ed546fb74569bb4920a4a646416172b2ce8592a5fa0b371ba4ba2a5996e454976590b4d52945dbf3d)) (k 7 15 0xd54a61a8d1d45f9946aa544351a5eab441596538b58692a2749eaf5ba2d4d3568dd434ad1090d374ad18a645496a4a9494f55a6ea1a690bf34d522b5052fdaa275ba5e984255295a9aa34cb54a49d568ad34cbf549c48ea7a27491862995688ca64ca26529388a9132ad4ad3d4a9e45692a374954667a8691515a8ac653d2468ec355281)))
(br 64
(br 176 (k 6 10 0x11b5648d5c46ed34d517e699ba8cc744f53f5cd695f8b7a5a6e69ca42b5a64952b5651d6e95936e330b) (br 184 (k 6 10 0x11d4d6dab913556d551322a919b636e168b9334d5698ec64dd1152b5522fd732511f59d278e9ab0d) (br 208 (k 5 9 0x13d494b6a4a2697256c646d9aa8ca3b0d3745f969919a62fc6f2b4d38c91a534db475bb51) (br 216 (k 5 9 0x22e8eafc85cdc1c5524c9125c8bf56c8c8fa269ea1ad31518ea2edd) (br 224 (k 6 8 0x91d34a3b549ec5c92a7b3521b1d1394dc8d92a1a9eca41b28d9197d2346ad557e2d31d8c94d4e5a6475bb51) (k 7 12 0x1c4ad2544e8e2dd0df5e92a12acb28d6a23b19435aa4a55a8917e1c6329e91d4f5124a55a86aa46a90b9a93d43652b913a9a9129491a4a9725e8894cb6452d59254db1b28d9184bc75178c89733c4a55a89252b93657e22adf4e5a65354736c5c92b1d6ed445e92336e9a17b23535aa2a2d5a38dd4f4236a3251519f8f64e512919bb198e93d375198b9254f48ec666bd1))))))
(br 56 (br 176 (k 6 9 0x35434d523752b4488d25cdd29ad34cc741b65bd2d375a9a65fca40fe995696a6e9374e49bca5724a5b305) (br 192 (k 5 9 0x4a49928cdd3146997ea92e4d9292aa929899ba4746cc16324d4a8ca4b992a1b71) (br 200 (k 6 12 0x13547456a3b292468c95a36d6a69a0a6ea64949e432d1b8ea522fdaa4a60ab9129ab9298da4ad921aa9) (br 216 (k 6 9 0x48d132fcd3464dd23ebeadaa4a326e9b30523a8c9ba4a4d5b390d464dd6d97e37626252ad374b5252b91ba5cb660b71) (k 7 15 0xb923546b39b7231aabf09560d4b9497e8ba3a89b4c8ec642e63add2aaa4a326e9b30511d4656a4ca2692a1a232d5434995691d415ba4351d4953562889265291d53517ed5253055c8d54a4698d58cc7552252cb26a4ca3a94c6c86d35b3710db236465f9a66e8d98295523f4920aad314dd20a6ec4c5f95325436e3c1))))) (k 7 15 0xc51aaad4a46e9a6990ad82a3a9487f4cd32791ba6997e6d8b7829aa3763a2fc6d4ce52b92326997ea917a9496ed913949e0a3a93337ccb375255e96e25245d296f9965ba658a1054e9324ad2aaaa1a896a82663292af4c53485e932ad32cb715a95a3286b5434c995697a629a4c212a6d886a24ad46c8c919b685a2f190a2bf34d5248d190a2d32fc1463a6da16dd5c94d495b351)))))))
(br 108
(br 130
(br 101
(br 96 (k 4 6 0x52c648ba545393e59b748eae50d) (k 6 15 0x4a8a489a8e9053d5c9ba6146745e3218d04265754e54da0e0452dc45c9ba8c944949192147d224dd16e9aae6e2711465396e464b746a824a8892554b51))
(br 141 (k 7 14 0xa4c65291322e4994a4e220d845347126702b4ae2254b92f6c2948b8ac29d2f4a58ca44685898ca5228ade4f4b9acb0437471a4a7a4fd1f4dd395861a4a93d94ac42f53d4757214a489736d304bd4f63227e4ee9e18af69ca95356e92b4dd8f2fd594ad0517) (br 91 (k 6 11 0x13d564b90b5294c18c93f3053786a2f39232328e243d230cc3d11c5134cbf5cd5c388c1266a2b8ad2b0a569cab34d) (br 96 (br 166 (k 4 4 0x4dd1f0e73d26e9cac30d) (br 171 (k 4 5 0x8c92a8f4a46eada9ea3ab9) (br 181 (k 4 7 0x95c34b94a447f2a4f519c0adaac97361) (k 6 15 0x47caca73a717237ab24e52642c9652b6224ca5ce8a5d3a3c566c2ce8ae4ca3aa323294a3e44d0d9ce4c5cab24ad0d4a673892b244d294dd0d9cdfcaca2e2e6c375)))) (k 4 7 0x5c92aa89c5412c4436a24dd0d58a8299)))))
(br 142
(br 141 (k 7 13 0xc15c4a7cc453ca5989021c4b943562d324a8698b7d0d39898a8d0b5cc4b12056753d17a5afabf1492e56260ae29ca632305fd252358af2b88b15c6d23894f45d2398902dd1369aa4e1ba3cd2c6f48c3d9ba58b4c5c91e6eafe4a3765645d2b53e6341) (br 101 (k 7 11 0x44c87171465026094b98ad49884ea8c8744e328d24a9ea569893d8c8de0cb1946d045ca1a8c84cd0471544ca3790d2051b230de44d2553502328e620471a284c67e8fa8c871671386b7447a7a4cd3f55e270f) (br 146 (br 96 (k 4 6 0x23239d4d291024cc344fa46878a35a92eb9) (br 152 (k 5 9 0xb55050f5c9915053b6f14b505235f936a7d4ca7a7f0d10f5b94729) (br 88 (k 6 12 0x2cca8a522913a4091ea2de4919a68790f94891996a27111eb7a52410d3329345aa1e699645f9235ac345f90f4b94e47946b903c99435a2a1a194991e4714e51e54546dd) (br 56 (k 4 7 0x215724e8b75497a28d3351) (k 6 15 0x1294641d5723c8fa16eb9408811ecb75a8415487b5e933410dd1f4812d4bda0e844e46ea46a6d05039109d408b25e9524c8c48c89d28c852668251172548a3214a9288514c8bf3750351))))) (k 7 13 0xb885fae4a7a0aa3192533125228cb52fe1aa4a7a62a834d2269e91e21d3b144631d4a55c889c65314f65216a98c3529a6b045f91a5296210d2e9c4a51048ca4681246b108d2d4a58c97e6ea47310a78c9bb4151913204a0a466eae44688d2c5ba5ac3529608dd183714a76ec353339))))
(br 134 (k 6 11 0x19660c3cbf4649389b314b32fc995b84a90e9e94729182996597d12e5a9a65fca45aa664a19e5fac531466372312794923182dd34d630b) (br 140 (k 7 13 0x294bd4f489a7ac1226a5a7acb16a87c944eaba9e8bf52d3d9a8bf59d1a32c3aa6b255f4609975d19660a353d948cb3053946d672369ccf54a296c15ec8c529825b89aa5361659514d42de965d9972992c5c8d96e495390f2b7a58a5b0539359970b) (br 148 (k 6 14 0xc54c5130775a9a646d7e26cc8a833d2624b9952b1bc790cb4da563167b0f16ed327a4089b5ba365eafe4647c8f1624aab30f182b534e1643c85a6ab52fd9f25) (br 133 (k 6 12 0xa5cdc3e9ba2755d11e38b75621bab1a685890260ac359545391ba3e92b414c82d4d3bf88e8bac44de9e4dd2e6a1722e56126e97414e57b25) (k 7 15 0x4c51f5345ba9a65937566372303ca14c104f43d22a8982991ba6997f17ac88797e3b9724a8bf43c953762f5958923315510b191cc48dd269a34cbf3745451734dba9ea9a2a57b23a08dd2fcac982a6a9298a83239d94b4dd0f34c2c51e5b946bf13a9e9625e941526fa4f55953d31a98add666e4fe37239ac942fd0f37432e8a8dc8e4acf)))))))
(br 140
(br 96
(br 103
(k 7 12 0xa9296968d13eb525c29265ca51b35696790d546cb68585e29d0f5916a21d2e2371f1ab4b3ccf494a3a23daa8b8d5878ca4a523474713c8cb4942048f46e96710e31f1aa91a3e8746a8c32d472c32794a3a234b58bc4c4348d245464354a5395b05)
(br 93
(k 7 11 0x23e0cebf0544c41513469ba48d9153c893c88fbd9242f89e51cde1e497414db8fa9ebd96c4688eb750525c8d4788d3750523c9e25c591e4dd23cbe2be4cc75354a50545e3ea304b1dc79478be4f63e4f4db3789b28dbb33)
(br 83 (k 6 13 0xe28127a8f08e52c87ceca52d92eb9434ab86e278be47a3e19c5b8791d294de4bc2c1f4a53c92e10f0f27d1f25e172909f0975c8ca5bab85bbd8ad5189948c142668fd84f29ca0b17) (br 73 (br 148 (k 5 12 0x8f2ccf2752644b4f2d50f2bd29452c14ad125a5a26829468d105389b6a4a4a6f) (br 133 (k 4 8 0x16b5996e52b548f08f3ca0a4bae50d) (k 7 15 0x87a245cac26f9aa75105ab98411b1328c878e8879187121db68bccc6ea67791464391d2f5414d63e6a9b68ba0b650db44c878e8de6aa468b92e82d448f923ab9be47cdf23d0d6e8de4bd1c2e5173ca0a2e48f26dba4bcf48293517b23415aab0a1b15))) (br 133 (br 53 (k 5 11 0xdf19c56952528ae33a6c73040a656a5295a8f13654a1c87acc2c337ac93747f0a969529f) (br 48 (k 4 7 0x2eae471164dd1f4439b63ca0a89) (k 7 15 0xa52a4479bab913eb308b6d90e7d12918c8f439b65648fca4f219d1782a24318750586e36e525286c478b31b62f90ea92b49944894225b62790e2960a2f0a55c89917cb927cad448e44b88f17cb34f9525286f2523191e871e45a9230536d12430a55c8fa17a7936d054493417c894f9664d8795494a57))) (k 7 12 0x26a379026d86f4d48136cd7831be878df5dd6749d0f35e5c5a8db48cf23795c2f4b92b51e23e7e2353e379674f4876fd1c21c7913240a8e3a4a4996d8d59a8d52a64628c918ba0b1f0a926c998ea2e9a8b50ad5e9e4c3aa68d94ccc0ea6acd4bd295b62349794a8214a75374979185195d1f1ae0b15))))))
(br 92
(br 152
(k 6 10 0x4a4f28797f1d23eb6a3a8aa7b05246ab93d4560a4bb2c2fc28902a332e3a5ea0b3904ba7a51a8f1f8e85ba8f1d94a2edf2471b)
(br 72
(k 7 15 0x1231ba4b89723e8728e469908f374892cd159e926a5885264ad46ccb91af462a2a8f94b2468acf6173509d4f4bd2b47126647290dd48c896f862b764b170b52fe365bb6c62e2a3d853c546dc7c8fc2e3705)
(br 168
(k 6 11 0x2ec85134bd2744f44d4364648cc52963aa344c49a7a1be89294978f91d2953a2af234a62abf091c754627a266513d52d136f915929579cb4c2c2c58ea1650428d02288e31d9291d2f672dd)
(br 160
(br 64 (k 5 8 0x27a85939499772331a5865299cfc3c8ca4b9a71524add) (br 56 (k 5 10 0x3ac7c8fe3445e3f6523a82a75471664153a294ea49ca46992ea72eca58f2829b70b) (br 48 (k 5 10 0xd32feaeb0adc9cab48aa1694a466dc6c4bb2c2cc758fa668a976d509785a2adf) (k 7 15 0x37c9e99651a366fdd42ed845e8bb250bdc0a648697ad515a929aa1756114aad494d53c8cb37d25584d50c9252b4d5195521ba46e3e9d24ca72ed3351d8d20b152494451d352f51d42d054e8829aa329462b391aa568fa15a92944f224a6a944326346ac546a9048ac949220a9d456721117699a162fa869ba518a87923e513767a2b4992a65221))))
(br 176 (k 7 13 0x3565282cfc8f87926616b320add1ab151aa3da164ba2a6e8dd8ea048292e8e9666ea2a5a53f37515408849f9666ea2a11262da53f37515408c44153a6aa5a8e9ba47502411059fa2a599ba8e9291bb1d409444b45e95a2ea247b1d6d252d13415664a5059f9ba71) (br 64 (br 200 (k 5 9 0x2b30b36c5ec8d2945c34d123d83cc2d2e52aee34cbf919bb71) (br 208 (k 6 9 0x8ea5c8ba3aa523a6aa2f3f17a4f525696532324add1b62b50dbb917c68974fd23a59174a63e1f4ad2fcb59a8bd294db45dbb81) (k 7 15 0x34c9e93952c798590b47daa971ec8ea52a52666da8e9da2e45e533f14a94ab22f4c53c8a34b93d6997f2307942e4a8db744d62a8f94e6291b4965212e5ada5931ac7948ca5456162d4bf6d9258b885a2b2536d176ee0425c7bb4a72308f217edf32d1b495399194a4a67e6e88fc8ca59b70b45c5eb122695a86ca703c1))) (k 6 13 0x37c6a9be8da731f24a9ca4c8b8a344e529d1398f93a49d94a723ebb166528d545d293c9234fd8b44d7e4752536d176eccc6d9a659e468bd1c6e8d53c939829b70b)))))))
(br 72
(k 7 12 0x4b456a1a811b68ba34868d32355a10e8997e8d4f459a2aad928e32915a6588925dbebd2945993d0ff2336d0b22e85d845664685a27576588f94e94c145988f52c2c27e169498b2312e91a16cf8d93d21ca355c86d2d1b0b58fc1491c5c2b49f564b5435ba4bc2dbe0fe4999e62aa2546672319ea8c5c565ba43d5f27d664f59e4bc2e4a99)
(br 68
(br 76 (k 6 12 0xdb44ca31551d2944168ac088224d358e8b329eb23ed8414a3a8aad509465d656a328df46dba69a04102df5e8a336c61204bb6294a37ca55691d9c838ab24da35ab51) (k 7 12 0x16d1496aaea519be9cc745d53965a364e5be1b6972d48d16a46a57a1247916a8d556a041547d94a6a8e86ada4cf2533f455025c4519bf1d23b2938d84388cb596c25190a9c95a25c6514643a35ab5111713b1d6590a2f55a4767225286c75bf31))
(br 64
(k 7 15 0xa73549f294a30ee2750d4e4e245d8a56ad4604614e4bd5a9946294a2955a7911b5292e91b4c8599e6da4628a2e13aa728cb5928a5568ad28dbe1f636dd0ad314f25a91d3543f976439272311f3149391ddc6a89391da4be474d518b23289174d465c7465a369cc8e6242d2546cdb0f289b2ca33552e4951b22e9ca8c694712765291a16cb0e256b559e4a50b3562a1f54aa9)
(br 60 (k 7 14 0x569ba992525e8d55287d1b66aa946ac74c08aa3763a4168b614c9c45e8d54e54a23ad50fabd388db4153d568bd2b45e9c4ca302650bd454ca411349c8c2929f4310822119e8aab45ea3a2755a5115a5e887d2d3a7154d045e94a94a3b31) (br 56 (k 7 12 0xdb1466da264ea5c2b59e5d8db85ad4d313a39825d3adf496528d99ebf09d9c8c236c6534d5234cdd474a5a890f0c21ca1c5d1baa31badb23e4994e85c1482a26a59b63fa1e51d47022d4a934c3fa1c529baa31ab131ba3e94adbb88b51fd0f28cdd1f485a0b451662d59e6ec76c299) (br 152 (k 5 10 0x2ea1a1a98acb37c659bf61236852525eab45ea3b39) (br 176 (k 6 9 0x1392a48ba528e95a6288ea7529302168aaa28dd8ed45325125223441194b525daa8e8cf354c52b48eb753261) (br 48 (k 6 11 0x9c8ca6f99741354a08ba9a9aaad14e828a24b9a6328a5475ba1bacb37d39356a299139176826a8d5568cb37cd54e4568a7329bb414ce045698a374ad3153371) (br 52 (k 6 10 0x19556a5b29434d5294274bb33cb34694a4b9a69917a4356a605395454a5684eab4770d50d1346517a268fa869055341) (br 184 (k 5 9 0x23a4e4faa915a6294a16e92b14a52b4d309da8b753251) (k 7 14 0x651f42eccf29cca275ba9914a5e9aa34c67966b52f4d5294dd4c96494a7ab28a336d059c84eaf445dbe5bb142aab46996ea50973e90a32b56a2077468de6997e5911a4b9a66508d2768a5949d356daad31421499354b25698ba1129a898aa28822f5174a6b2b694b91548750ca8f95a8d0eaa50ca5689d469a66e83e98a970b2a5a34d313adda8a670251)))))))))))))
(br 96
(br 148
(br 130 (k 7 13 0x23e959134dd2bb0ab49ba3ec4a264dd139396e9a89112289329352955b3d2164f51d5ba6ab91aa2b689a44488ab8124f1db08b55a67224d0b2dd376fc344d4b749d1db089aaa2ad1b456959329b6bd4f4a8c76ae2ddbf31) (br 90 (k 6 10 0x58c3433cb186c9c9b13737e1b0b10d58add35065254710e28d0e30b4d56211fa5a468793b9bc2cd60e23e95b3542d9f25) (k 7 14 0xcf2249528c4894ab10cf92cc45199592a6367263592b31504dc8e4a28e1a9715f42d5992a6242d2e939e42268d36d2386cb51d29289a6244cb94f45baa3318e95f5448e91b0b0bd959311e55a58e7b231234686c468c46793653b2e4a2c5892a4b749c33ea24d8b1afa4e5ba346794e512be318b12251a4d96e5b19e539946792653a5e1b0f)))
(br 152 (k 6 13 0x123544cf4cc3c9124b4dd2a6c21c541204972d4dda98b55c8cf8dc748ea6a678dd8bc549192767897374b58ec34939363896e9c91f36d1da98bb1e5395666e0e246936b49be894e61a2dd7305) (br 164 (br 134 (k 5 8 0x4742968d91a6e4761e0e24c8d2b133d6a475bb41) (k 6 15 0x2d4ad92a6a0bb92a3f1b23cd54d4ad46d044fd394ad1f8d9254e51e1278ed0572dd0a747ccf92c3d372828ea6f2d0d52e6462468ed04b96ea1f15)) (br 168 (k 6 9 0x4146e91a9921a8e91d46aa446a0a6ed641b68ec94df6ea1eb911d968a34764628d236e90d82905368dd26e6ac16ae4366739) (br 172 (k 6 12 0x5cc14dd2731d1ba9ea2a1d46b2c46eadeada2ea72ec5a95291a1e46b3c6ec56832544c6ea725d84e616a72ed3392a5b37) (br 176 (k 6 10 0x5e46e92a8e8fa9923e9b8759290b8a88fa3a9bc156eb911a86a6ea911d9691d4d5176e886a7a4ce042d47495ad251ae60a26acf2c56b39) (br 180 (k 6 12 0x27b411629e91f33c8dc2c6a9373552e5a9babccf44f4758594e5dae683252568fa270523a21682de5654f6830d) (k 7 13 0x12d15a9ec146e89ea56dd8eaaa5361a4f64a3750d4b53521a6ec16f29911d4b5154341d5024ca3b2585835c2c972eca731925389259390548d6eb924a9aa5a4f63a8692546aa482a466e99e4353737505519374352544c6ea1a4d60aa3cf90d21705368dd27a8ea2705ab89ba1add99867c350549482a3a8bac56b39))))))))
(br 92
(br 152
(br 130 (k 5 9 0xdb5245d23f1d15aa4a3b294f6aeb716e94a2acb) (br 142 (k 7 15 0x1352a5b94390f48d535e88fdad235ed654cee2282710d55394a2e51d332a269a6a199db7c5a4dd37c8f6994f879532fd8591a832527e5f93eb7ace6f8d3a7a2f1b04eac57e13a4994eb111481295a6b716acb) (k 6 10 0x6ed64a58ba83151b6879a65a92f3516a24abf2d5b69eca4aca6aa085faf55d1dc6996aad94c8c91a8237e530d)))
(br 160 (k 7 15 0x37485aa22f4818a9ab252a25f86ea14b496b2d2f63f1d0b585c3485a2b05256b0b0aa4a7a34c2c4d55693a5ea7b2316a7b1aa91a5cb3928b0c7d555253d4de0a5845f92e69c95494762a34c5ab2cdf12e5fc961b29) (br 164 (k 7 12 0x92c750d4148ea2a4560b613544b4dd8ea76476ca9a9b68593542e0ab11a66ed4465a366f97d15b6127e95c7525434e22d45ab54992366ac152246cdf122b097e15b233cc956223a5134d7d17e69cb6a329) (br 168 (k 6 10 0x4b4bdaaf39253370e2455695564a4748e99486df48aa1b554b672bf21a1955592c3c4fd23435559290d475579cb4c264df4963a4952b4b5159a92545646dd) (br 172 (k 6 11 0x585552653d4dd0d30a5fa7a2d66a4d6e2b089eaba5ec8d0d58c9443522d526e4551d4350244c48d2e1b4975fc9418b2349d3545e4add1233764a96a271d4356339) (br 176 (k 6 13 0x47d130dd2d57d2063a9aa2e25d35859ab2511f44e3a9a9ab1510b95a6e898e30527e4b9662971f4f5371a71382849a8e9725689a258528eb38e94b51d55475134962b29) (br 156 (br 88 (k 6 15 0x171684b73158991c95654d49ab6c25d2d92a6b0b0bf34e4b2912d34cbf2de3e48d4b2fc4cce26297a36932dd928dd52cd32fe271d0629a71d6ec345e53d9590b3766e8994528e1b05) (k 5 10 0xbf2d4d34342e65fc7d4f4353d8e8c517e8192a0b71)) (k 7 12 0x12e5fc9492a769ec34aaa6e9e8df3561a6351f4f53592dc42571b828d532e1a34c511a64b97b7d1a6791a7b11a634cf3a1554b592a444ad3d455be8d8972fc5c462ae33d3cb4a514ad289814d4bd5749aab6d32392a1ab1))))))))
(br 76
(k 6 13 0x31443d374b82047fc0922ad474bd5a9412451a69c942456a4bc3495a7a4a9265b8c5091316468d12a62ad43b98a9711fa69174d67e9192ed392846d5b4915b3d2560a494ad4e61ab1)
(br 72
(br 88 (br 160 (k 4 8 0x1154350515f292afab456a564a82a1b29) (k 7 15 0x11733cb494b2375991a769ac9446cad496470d14d43692b4c146fa3689a6248c26e4685adc26e466746c7b13a5ea3ca316e40859add3a248f636a5430298a772334c46ad88dc8d175fab64a524654f5311314dd1356b7c4a95b1b828b7234532d4671ec8f11f918f656c94a34161b29)) (k 6 11 0x5b99638c8d6112e46b5417e9e95a4694646234b50ad38afd9e3552e21c932dc8d59c946a96e28c8744d1a4b97f15))
(br 68
(k 6 9 0x131262292df46d7e96c745252342dbe569ab0d20a9484b5238e91d86cc63616a87c75231134b63b2927a9b89718cd326e63056f9054550d21a9eca672b1)
(br 88
(br 156
(k 6 14 0x10234cb54e8d3374a35ed674b63686c753723a92c5c8ec8c544d349ea64566e86a8b0527a19ebf5041070257e8aacc8d370df47e469f92ed392869c962a8285aadcad20aa34ce1b29)
(br 160
(br 148 (br 134 (k 4 10 0x29ad8b26c4ad6b728cad58547) (br 86 (k 3 5 0x4697e69c9505) (br 74 (k 4 5 0x92a628f27a1fcbb2d64ab7) (k 5 15 0x16a515314686dd34410b48d655314eafa2fcd32d63a37d7b2524a2ad842364a82d253d)))) (k 5 10 0x2934d46cdd117475498fade49d9f250a98ba6a67a3b15434a4ad305))
(br 164 (k 7 12 0x2472551d354544e9654563686c742754523d37455bea6a1b050d31814c51b2392a5a8295d4f467c75156291d1615bc14712368f08d5b91f254a90511382a16df5851b53434cf246c955a4cd0f2b4a32fa584bf5ac961b29) (br 168 (k 6 12 0x2a69ba1b59091a9b313156ec2a1a24731315be2c256b729d2969ba5c0d2249953a4bafc254a75b8510a55ad31a74361e9b98115545566468d31a8eda64b2913d4356e519314f5bea9) (br 172 (k 6 12 0x9d54d1b22e91a3a679234ee672524b1524b0d03b94e4d96ab712e5d8e65aa3ca32468b90b9b9a6c59282a64ab74a92528e1b29) (br 148 (br 134 (k 4 5 0x5dd312b4a32c24de62d895325) (br 130 (k 4 8 0x6d6f97a8ecc4954f51b) (k 7 15 0x699468dcc53d0b723e629517e0f659a630f3c91a4b895c3ce621679234a928c39a5e964fd3125da69b8c085a33e8a2de3ab0a634b12e9899f0f34c98cdd6a5e4bab5a549c4a6aa685abeabe44148e2bcdc41b4bd3895a5353d1a6ad234ab8113d14952410923c94d4f49ecef02bb9a443da6605699a98a54cc64725113b089de046992a6315))) (k 5 9 0x125414266c4c8e4a29ac534c3894eb72a64ea37258e8b70daad829e46da6625b1b2763a8aa1aa9)))))))
(br 138 (k 5 7 0x26251c951b0c2a0a62cb0512072a34e62ad15ad5) (br 134 (k 6 10 0x2921c64685b7c89881518e3251a68796a9e9465fadc5f94d23446b7e4685ab4474752952a9e94633e26cb2a2604a547682d5) (k 7 15 0x6aaa2953146f9973108d1f6464b99e555595151d28a8ed058128262d2434869a88aa46a26a2ab3915c48eab361288d52f40f4bd1f49dc09a4e211b2310c234b556996cf14638a5d020752056e65a745a9a71d234bd26a34c8a4cd4d5251a5eab66325)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 96 = 1 := hmem (96, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
