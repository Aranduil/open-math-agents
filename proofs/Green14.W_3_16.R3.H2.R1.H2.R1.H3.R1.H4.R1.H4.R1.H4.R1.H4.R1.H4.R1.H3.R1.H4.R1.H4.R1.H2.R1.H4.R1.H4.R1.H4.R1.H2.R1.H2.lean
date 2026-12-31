import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
    ClosedState 115 238 (0x80040002000000000000000000000000, 0x7ffbaa08800000000000000000000000) := by
  exact (br 110
(br 137
(br 75
(br 136 (k 7 13 0x50d2d1164dd3655862cdcbbd0e165ac9b2ae73570ae5cd6126e164999e0a39a9574f19e9b26ad121a98cae734b1b267a4aa8a8ead8cd5469651d5b52c3bb3d5628d2f95826483b099b2d25f2b85cfcbdb621fd3f5ec9f957bf13162a6ba92f885305572ac62a3a5fbe8c56689b4d5171b1324d992136a52d4a32adb21564ea0b5158895a5b514959f03) (br 141 (k 6 11 0x174b52e44993a6292558895ac4814cca455c9acb51f94b0494ac2c9252d111f51e8623ec13466ab6ce44c6be47c9eb4f2da192d146bd4d98b01) (br 146 (k 5 10 0x8f214c1136a3ac23ba3ec923e98982d12f6a8a5b3942cab86099268d5e8a518a8d5e7255e1f29) (k 7 13 0x56cab42caba1e9fa062069f9434fe9640cf6959c49fcd46ca3e67a3455a563d9fe729925a86a2a1934398a5252e02a68c911e4dae4649733108f1dc9ba5c0672a311d4c5b2969515361a1436cc768e093518ff3932498af29b992d9272d18a849d2d0f2be5ed17a1aa35794849d2c97c3c468fe4b537578088b40ca32874b8f855e2aa2ca50d4ad3f2ae95c0616c1))))
(br 139
(k 7 14 0x2ac1dd56bde4c576226099a26cab9cccd6f2bebdd5d2b222569574fc99a4aabaceab11a8898256d2e862725690647e4d434966a296c1496be95895c458aaf13526c27caf26e6e55d0d5f9995f26eae06731943304e2af90161c4f4da3c4da7e968b067c44d94c51d4966a13711476da1254d533112e4c9474d962abf03)
(br 59
(br 133 (k 5 9 0x1250aba8e7f4de671152c1fd4b889a256cfc4cc7f88a2a3464a8b) (br 154 (k 7 15 0x296b9c45394c52926259c55252970107145888c6d0328d233f903678a340d3f772064590346cfe6793e4e4ad4552f57f1c88a9a9ca4a97a3623d1f40d4b4fd1bbbedc46c5328cfe6795e91e5c28e7296856abca3a58a39f836556af9fe376729737) (br 175 (k 5 10 0x202498a6abd1a319364cc4cca3b5af7574fcfec113f98a53250a29fe5228a7f9887f40d9f1b) (k 7 14 0x4dd464de667f40c518b637933a5a2d1b07533cd957a364586ca2249a028f33d3640c5b12c6b4ac8b10acdc6ca691199a065184caae369b3fdb44793e192894450133cd9296959c55e11eaf4588f27d4622aaf65d7728cc622a809268f33d3611648d8b2ad475705b55b36bd957ada573f2e64193fab88f55e6f330b124e226c97268c0cff51))))
(br 155
(br 103
(k 5 9 0x1fc50db268cfc5b02bb64992c67f4b29659a66af11d0f)
(br 87 (k 6 14 0x7d2b4e2264ad3f9aca5cd4358fa5685cb5a5645abe22e6a318ec8d2229790ac529650c5517b3f95d355853d2b51655a3c316d645a56b30c53591e67143358a633a5e1acb36088b5853d14d1e47) (br 79 (k 6 12 0x3719c339fc67d7b14c6e3f8cea306e23c5f0ae2d8a635d5c1b87d4619b111a48551ccf4b2733f10a5ea5f0f0c53062303) (br 55 (k 4 7 0x56a6cb3146559663721e81a3c2ad0b4799c47) (br 51 (k 6 10 0x819fd6b4acab22d0f06321622446060e2215363fa2d3f2b2a6abf0347ccc87a07472661a485a5a7f0b) (br 35 (k 4 6 0x10baba068b256819fd0f) (br 63 (br 129 (k 2 2 0x25637) (k 6 15 0x8b2f75317751d6b42c230bd1622ef622cd64453606ead599114e65733266447368589b2d90b5ec6e95cfc51a5f0f)) (k 5 10 0x8fa169fa8d0f1364cc88c2eae8785ad7b57f0ab0a7a7110a8ac2c6e8b))))))))
(br 51
(br 171
(k 7 14 0xfa5f08c831acaca7246d0b2fcfc29f1c2fc0c8d9469c90b9fa07671268191c8888b43cd2455396c8a5274ad42891cfd2643d5f81a3c22d36118a62389342d1e6f2963795616c93518fe87a069f05b0eeb6a58c5558f6af)
(br 187 (k 5 11 0x5467ea5eaca8a5280e0c8da075b42c435b288a074714659d1e419bc40e8e9f1561d88e47906cf) (br 195 (k 6 13 0x60d5b15687d1c42c9bc98b6bd842a7f678d94687a667f11e6f11e1ac8fb398aaf103b394788a36cf) (br 211 (k 5 10 0x4e5474fd331b30f097d1d1f031bd1b2be8da863198a85b3c51c83558c5358f6af) (br 219 (k 5 10 0x81a7e7f27c55ae6a5a3c558b6af10b4ae7e51af6a59162ad4b57c5b81a3767) (br 227 (k 6 12 0x444cf2bc9f12fa8a6aafc0c8dcac4e51f3f05b5ec85e4d2f9f89b5191662d2b4be1e43c23ce24698aafa58c55ed5f26e0611256b168f26e3767) (br 179 (br 141 (k 4 6 0x5753918a8540c36901b8b168f2026f) (k 6 15 0xd9558d62dab6bd82f98aab5ec62a6f269791185cfc4e4cd9fa8c8b19e8891e4d871234c51324723d5e24d174b25ab290a18a6b23d5e6cc3c6c98aaf93703)) (k 6 10 0x2228da730318c28d3635cfc9f91619b114555f81a3c88a069f20695a7ecf0d61d8c14bd254448e2ad0f40d1eaf))))))))
(br 163 (k 7 12 0x8b11681c3c19a0626d1b879fc81881d3c81d9c2347cb33f9bc5b29640e1e9f0635ad5750cc5359662970f47abc4d4cfa5a668190343e5e15e95d2c6ca869aa5f0f4cc4fc0d824e53347e4a257032d6ddb3685a573352e2223f2540455b0ea5c44479bc47b3e3647) (k 6 12 0x91a1e819469b31441a4651a7f0b04725b6e42d9322d062d85b20f0e26c534fd5b9196b2531b879fc4590f81859ab48528cfe6f08ba5a063161e9f2d6ada96af8533f98aaf)))))))
(br 149
(br 91
(br 87
(k 6 14 0x2647f16295214c52b43646540532608458ee3fac50916248e02c14a9922649321495688428ea8b8fa58b258a569ac238b79ac4714d639192f1f04a9264b85f631144b91671588a53148d6c99283)
(br 143 (k 7 13 0x169634ad9628311c1f1dca5a229c8b9c456b4e6df3305899b5fb7b360dd67a5c6c5a93a45c9c20d3999ac64594dd79435ad39cd939af95f66c078da467f16fafa460c93f92a60d7c771ae66236298ee458d76f59e96a30b94b4838da2e2d64e1f4712548349e962d54b42c8e24f4b28ca65a56697) (br 136 (br 75 (k 4 7 0x931fc93c2c82ab6b7a168ba6c9fa4e24e1eb3) (br 81 (k 6 10 0x26c1ed4e305365dcd6306674b2979b13353e1c33485695399f862b353999895314774fe96215373714e628e62169e5a9370f) (br 69 (k 6 12 0x20cb324c7708696733545624e9b2859b49ba1ea5e9441a6e57485879513649da583bd2cb349e2c859b309) (br 63 (k 7 13 0x49d9a6c96a992349325459d7749ee6d7b3633073538d12c4b54188345f36c3ccc938b149ef6b1862966cd49d3999cdc5ed65cb82f298cd14e6e3996aa78b54cc158974f1cd0619b634cc1b1627353d4f0f1071b) (k 7 12 0x4e98b4b1326899260b3460c144eac499af614e4e9cdb25a8829cc6f270cd2550620ad9a5c6c16a834c94a4e84c92633cbcc1539661ad36314a72cc6e4ac3c8db0e2393f2cc23b2e3996a7b23611d4fa58c182a6e1e4f))))) (br 108 (k 7 15 0x25d332831b48d0f14162a9226759133a5a475112e51d0686979418dc74a592e9fcc43249d8da4652d511463fcfd3325e3b2929658ab32d094ac2aca633f4b539316d2ccd46253432b299a5339589598290f25e5f0d26a93a8a22c9329c9b25c9d3060a20c9329c9b25c812d49d9e94697c04829460e64592f4b05a92652a0cd12e4a72ecf45c9a24ea830528e86296a310552d4e389a25cc3d1b25e5f09) (k 7 14 0x42d0543464c2485b44c10771ce66a590d4c509405464a4c14050929e1e4b8b918268c149496268c75091a301b2850d2560ca4d14244bc0442d5168a7280a1365ce94120b311a30940539c793940509344b9098a8c979fa964261f73c0a4c1cd464059a608809a30548d0b21f2547509498c9344c1428c513d87ad2a2a669ca4e91c044ba8a93a7f0b424d34921a3153d98a724d6032d)))))
(br 103
(br 81
(k 5 9 0x52c1e92a52c6f42d0f81a9ca5abe495399b95c2aece5399c36536119371d89b29a3e97)
(br 146
(k 6 11 0x109505394a4224aaa7e99888e29ca528d893a07114a53956ac42529fa6471204a7a46229c8812ce12cd)
(br 86 (k 6 13 0x19ab3ab24e49d4c8b3a4512275a3111132d2229ccc46691282ca40b320cfe33c450347d3a11b3f89e33c4522b10ce49d3946cfe5a8828744912b0f3355f012223363709) (br 141 (k 5 10 0x14a9b1ec5f47cb329c6727a2791d5892a66a646c9a285) (br 136 (br 61 (k 5 8 0x50c388c73515e2c54e3590f2bc8b59c9c244d1599fc8195e3f92ec51332acfe43d2e9b) (br 56 (k 5 8 0x8b25d030dad2a123f147b594c9386e57916a392f4314b22d062f8d667) (br 51 (k 3 6 0x6690b0bc9d58a9699) (br 41 (k 3 3 0x2076b13343) (k 5 15 0x10307f43caf25c8b1b509b58fc05bec699a0d324d9667f9395e45a8e5392f43))))) (k 3 6 0x565295899b0d28309))))))
(br 87
(br 65
(k 5 9 0x9392e53a2e52d331c4ce4a891324d142c440d70144a4a849a2ad)
(br 89
(k 5 7 0xd1123011112564e4145d2551a993241dc9780895538a71ed26c1)
(br 59 (k 6 13 0x3195a4298a6b0c638aeaa686b336225693d2c64a629ec629231acabbf99c11c631c47f12f518895a9291162dac47ca7469513f95a9a9115158b2f0a88ce31aacfe0e2892466a25480d3444c958aa3) (br 143 (k 5 8 0x1ee0284ce494a12ad0de50cb5a592f111353157325d4b53cbc57d3340d4b53a46a3) (br 41 (k 6 13 0x470c12b48e33c9c3388e3e8c69aa4f3745c43c474c50d26251d7d3550cfe4252550c1ecff0d4c4b5a86479389fab67f25c2e9ecc6445174245190b0d146a3d0d3111d1a122a32158aa7) (br 35 (k 6 10 0xb5a644c99c33a8e53d0c1fd351c43fa35332f035a9c711f5332506cc9d12389164a92649ca19fc6353b043f94320253c9cd6ad) (br 29 (k 5 10 0x372558a9acdd4349c55a6f1719c244c69387b28c9319cad2146f4698aa7) (br 23 (k 6 12 0x1fd6b0859bb15430893f8e26299c88a4a60c9c1571148e8692c5c18a879ee22344b14f64a6087b0d852c95195471114662c94c126e3f26262dac9615c18e7e3dc3e86a7) (br 17 (k 4 8 0x26a3e98b3750d2726e6726f17) (k 7 15 0x25e318fa9a884a152f62cdca1a9632a6a62a8e558c59b99c4c93752c3d2accf27055d0d35316ce9bc5c8792e18e6a2b43d98e4e0d6992748926ecdae6878c12c6be9aa8c4e8de5199c546228ea4ab9a6eafdac43d37a8cbc4febecd8631127b4fe1f433f84b8de498ce5690a5910b0d0b12c9ec7d468b1254912158aa7))))))))))
(br 83
(br 81
(br 133
(k 5 9 0x4270eb693b3f22225d265e90b0f11166ccc609728489743d323a97aa6c0d1f)
(br 98
(k 6 14 0x4a50347d0f2624bd23094046ca034d2525e886cdc236961f5cc6543c974c86d1323da748d6483b98c36a34930ee99489631114b3343e4b89387c6c2762325)
(br 77
(k 5 9 0x47484a7288cc44dc6f88a4a8e885879ac6ca4a9689788a070d0994a5825e93a7d)
(br 70 (k 5 9 0xbd24c36419afa6f39162649b29716253539496a2bda6b030911f62281926cd1b24092285) (br 63 (br 53 (k 3 5 0x429335143d43) (br 61 (k 4 5 0x50d311b287a070d12f1f) (br 141 (k 2 3 0x8525d0f) (br 5 (k 5 9 0x21a3ed451f2be3792eb7a1e81e241f51fa8db535) (br 129 (k 2 2 0x4dd0f) (k 6 15 0x1375cd3f47c92d7cafe5c496becdae7895b4af8de4bb37434d44366eafa6b8724a80a1a82dec4467f6f085afb36c38de9bccc5e90b0f)))))) (k 5 7 0x2b51c8f9b25ea5c6f43c449220cc6f25d0f4dcc735))))))
(br 86 (k 6 13 0x49447d2d1dc851ed9a92ccca1a3eb390947d9a24a4b2713b1b1294297a49c3c10a5ea3f433f89d1566a425671250f4964e1265e90b0f4cd2747e16730a4c2d3388a728fa6296a125564b03) (br 96 (br 75 (k 6 11 0x2169924b751b31d10f3664e9a87b46cfe4353650e16531368586e1ed1b3f9b21f10148ad249d0346c6e879b3a5216808fe879b38b) (k 7 15 0xb9cbc20ad9134853d91f2c6bddacfe2ae872707e23e7f3db9e4352c11e4e1ecc68590b25b0d4151f222a4a5a8f9ec4289a5ed0cfe0f67f2187bc5ccc938c611cab4bcff1b10a9399b0f10b2172724ef663ede4dd4d218e6a58d94a50b8793762d4d42e666707b08e6746e4e254c6222a4a823ea1a678588299ca6a0a7b46d3703)) (br 66 (k 7 14 0xd110343c314d63d9ce964b8fe0aa731fc205b244922974a9335955b47d298282353a1ca524a58a990fe33984792924ca459b112a22aa86444b962929436172f08fd34b32760a978c53c87f25d2a66c6c978f227f114e541344792241362244a459b25) (br 136 (k 7 11 0xc67306292699254e6cd20693a3687a4462a1642ca62692f46c3f20a879ee069d14346db2414794e881a5e3f15743668950be8d90387b6426a1ecd3d9fc879b221f2f0f34b21ecd19b052c5a316282d55329712e6299a5890f30e41a0a910f2d92169720a66a753267) (k 7 14 0x2746ca5d030cd2449d39a1e2ce4c8a624a1ed9244fe1628799a994b901193092e8913349d2c4cf1b23a82a16868c54d6964351d4e535416062baa5b64bd40e1e474c54d6372f042da29ca13034c9269697b25))))))
(br 59
(br 63 (br 141 (k 6 11 0x1052c4a325e829621f6c6a688559aac4bd56471579b0593151f4c88b2d55a42a0c9a8c1be8853aa4a97) (br 151 (k 5 11 0x10b058aac934c8ab23491254a52cd0a2ac88c2d4656c0ca880d546ab6288348e173f) (k 7 15 0x4d97a52972995348549485a5280ab493a6691b04214cdbdb56184859991611cab20dab10c8b93939536062948b4cd03dd99cb58d653082cdc976de2247e723153d928629ad0b9f923d5855cff3e055c46061ab14a39ad0124b0b22ef612f1149539b79771259bacebbaac9ba2d0bb18bbaac85a0262cde66a3))) (k 7 14 0x10345d271116291b3053d58a026cd6c3664e8b947ab11128d8a46d626c91b49e03971b249c876f18a46d628091122db3470b58d9774d55165e5e236a5d1d468bc7c1c43ea8e6a25ea2a063da8d8a46a4c4294692a4f0b))
(br 55
(k 7 15 0x2372715c59d3940c81a8ccecb86140e6e1ecb398256d0d1b15e4e9b26e50d6b46cc1182674dd36470ce9394c42e4f1f09ca06379b899a92ad214c114c7b939ac4284ea16125678fab44aa164e832060a33069e9b9fc518f65742d3616ac12156697)
(br 51
(br 53 (k 5 9 0xbd2944bef61f8ad81a66ab04d9b9b291a1e81a2c4e9a79384d3651645e66832ce40e6e9c99aa3) (br 47 (k 4 6 0x16725c7b11b588f25194342d2e9b) (k 7 15 0x274536ceb788ed3c9c274adb390b1b42cab11193a368b4cc59c858da6717202106919c49d42c5ccdc52c0d622536745c868fb37828819b4453c93951a6c2b90f46c7b49a16494c128d0b4d89b1d8a39b89b23a5c42d2e28c42a0a87a5d3653)))
(br 47 (k 7 13 0x2ad73096a02a311cd62b8a659a5f3705e90a2c62260cce86298ab20e37172129685a94a3e973434d6364bd395fd1b8195145d43a585ab048d86e5aa643fa156650d1b1032161aa34d84ca367f1549b42d0697) (br 43 (k 6 13 0x4954346ca306ca079742d4761d3751a5c8d9169988b14c4c95a42c6e4e46c851ed2e832364bc7c56a868d881a36994bacc6b) (br 75 (k 7 13 0x4451b0713f886859399bafea311b28cfec110f8da4a518c550efe9b9ec8b1112168b24d322c497926a1c2c8da1f01608c51d49d21625afe9322d0ab3222608753348b8da071f03fa174347d7f8890f61d4b978bd4b4934fe4a1263fa3e998d89d2e4bd2950a18a9347cf683) (br 139 (k 5 9 0x26c11cd9a1b4f2708593a0c5321e25a99214ad4186e1b305238ada0ca71b) (br 155 (k 6 12 0x49c9398a40cf6ab12758d3fb5acc306b25673696a02a34bc53045af6b1c45492f50fb58a69791c11c7b93a06299469b) (br 147 (br 27 (k 5 7 0x8daccb38cdb588e8daac5322238a4a50d5a299052563683) (k 7 15 0x564c91cab08e9b14a1334051fa1c453242a4a50c336871f56a0c09e239564da64c1a185c14b112152513a4455599a16212b9d0e3ead0ad3585d06494ad3045698247558652ac1f11d363f14c1676708d56459360f8a1ad69b14c8b182b323a3e7b0992b48541856a0cab2cc8f1b)) (k 3 6 0x11126c6b19b6b40d1b))))))))))))))
(br 161
(br 143
(br 141 (br 165 (k 5 8 0x49c478be6792e93a2c93b4f8f24e2f946d399e4f) (k 7 14 0x2a659a9c4f6a6c791659882a254f2733d122d12aeb496ab319a4731e5994fae6dc2749cb353a5c9e8ad53d6e2f8de29f532cd4e2253d4ba0c293834b96e938b765ccbc9ea619a82a5d272dca7db81de0d7f0b54b8fe25d06238cf1fcbe8bd184ba3c5f2788296a9733c66a0ab712ea7598b2add5349f1f9b2a6ab85aa2d57db88311c5f5ba8e5397541566146b769f1f5f)) (br 133 (k 5 9 0x9f2dc8b09ea7d2e59d5c4dd6e4dd2e27880a228b16c4f13edb89ea3ab94f4b) (br 173 (br 86 (k 5 8 0x9f0ff1757c4f2bc66a0b2724f4b0cd9babe4164e2de963355e8b) (k 7 15 0xcd4166eafccc82c9c64a1260a5f4b15f99a4e57a5e55d3357c45d2d234784f9668b9fcaf57d6f25d2713f4b5393345d5749c93aae53a2f4b22f2335b44abade414d193927a594c3059a49f0655c9782911a5a5e89)) (br 165 (br 69 (k 6 13 0x2727da256adcaf33c318d12b56e8f12e4688c2b54f5b8ae224d19ba2e2f16f4dd575ba4e2dd3749d5e55c6c93ab749d1e4715a5ba0c2b92e2b66e5f) (k 7 14 0x41adc5755d2748cd6af2ae3593d5bc6b5ba8ca7ae668aae9ba4e9716e9b8970deae93863579a74dd5749c7335e8c49d3eb78b723c5f29c47cdc7b4b89733e56cdd478f0af33e4e4b93c2bee3b7edb856d3a6e8f29c5b1575b9ad5e4f5392729e9ed2f17)) (k 7 13 0xbb99e6babb2641abc2b96ea312f6f0be2b466b445f9b8de41917d7ccc458d65994e4e5514b4a3b181fd735bd5f59adc9f22c22457ab4d1459661ad3f3799866e145326e4bb44415839b906ad4f463c6327ce64b86b2da677393a9f6b)))))
(br 89
(br 87
(k 5 8 0x479ba4e2654e2b9ac304995395b938ae7b2023a92e4999e8b)
(br 75
(k 7 11 0x26cab56c2d51615c2c3985bad95b4d89b53d3d85cfcba89f56c25a6e7f7b5bc27b5b12c935ae7e45d8c16d455388f3f8653453dad85716c9e9fd3656d6f16a2dd1d172713d406162daf642d370f1255892d2f67a66a0b1b)
(br 69 (k 6 11 0xbd46c5ea3c888b65e87f1bcdc2d88348eae9b95c1a62215a359fc6f15d7a2d90b2710bcdabe25b4f5fc2da0a4757c56eae3fcde6622249ac5054f61e4b48dc448593adc26485938991ecaecf) (br 57 (k 7 13 0x47a9c5733e35a5a1a2a7c452d2f54e22296cdc8e2bccc99a5a88911ad9335be16b70852dd2d9ba4621467a6f113d89b9fc471bc4297aa710acf559372f4d590711adc9c91956378ae679112f54e4456f1b16e5385ea9cb7858b635a370f) (br 135 (k 6 10 0x1111a48524cc9c2c4299e859ac329a25b46c0fd6e2f8de17b273fa6c29eb733e364f4b755d674da4e4f) (br 63 (br 141 (k 3 6 0x5396ebaac45ecf505) (br 147 (k 6 10 0x474dd230c132a7a17ab14255a23c5b68aac2d8d7d1c8e2ba6cc7b562d9069185bb9a5a5cc9b16d7b6b05b4155616d579ba475b) (br 171 (k 4 8 0xd7335ec56d0b565759b91cbd8b63d95cb7) (k 7 15 0x88a929682da5a49abf47239372b868a9f1124b494b4bd5395b42d6f331822dcb62b896a9c572de67ab07b538ae5be4c1ac968b64992d9b91c579988f2f54e5bdec538ae5bdbc3054e24c47a9c6895b379995b1ed6f63)))) (k 3 3 0x20c55a9c6f)))))))
(br 83
(br 87
(br 165 (br 159 (k 4 8 0xb66349c4bec215912b995a8d222c5) (br 179 (k 0 0 0x0) (k 6 15 0x2b47b71d3d49c4bcc928cc13a88f398fa418a3304f64f4b78f21ebba4fb70ad31a4e4698b170d1979825195a2b62f7b21e15896db85b43e2e27))) (k 6 11 0xa5264fe1ccfc4731487ae6238de3e90663051a7a63c7b46b3860a02cd1ac369a2b1414a32b6f67b06b9bb362392e11a92a7a3192e99304b6afa5f5b))
(br 81
(br 169 (k 5 9 0x11d4952d6ad6b5ec9eb365ddd74babf1b4bc84a370f) (br 49 (k 5 11 0x2dc6496c3f40453cad1ec6b42c9bc793743f47110f24693263e2284972bd1361fcd63da36d9) (k 7 15 0x7f17b0f5bc2f62a1e8d99c8812450a45487a1497e58cde9d9759f563643fa149b83e56a7a446e6879acb9a7a2f4854d96ed647443e9e56cc45b9124b536c2ace9bc3487cf69621f3149636446173f042a6c8494f86d2d1b9fdec10b3f4d9678d8f627eb7a6c7b46ef63b)))
(br 75
(br 141 (k 3 5 0x4b67b8327bbb22f4b) (k 7 15 0xb75b26c1daac92a22cf9ab9781d5825bad8e61ced6858c1495373f0c149499215563d882b05377b27e4ddbcd1a2e2d6bbcbd0b9fd8c496f6c78c68ba7a4453685c3c305b22d97a9c93788b6e26e98c44b09a298cbc85b067e2d3513350f1384797a634e6f621f114f62f4b))
(br 63
(br 141 (k 5 8 0x15687b64bd4b4951b2b117a05f55a1ed92f67b05) (br 135 (k 6 10 0xd94b4888d94c8632665a5690a2b44ca0a2725a633ddacbd13da3a6eb38854f9679fa2e9b099536224297b0b) (br 153 (k 6 11 0x2e5091562da6e4950d9f842b34954bc55937054f82159a58aac9b8bc444dd3f20a9f88d244059a58a7b2d182bd) (br 177 (k 4 6 0x15b1ed6745c3353d5597d5a459cb737ada173f) (br 183 (k 4 9 0x6ae7ec9b16bdaac1cd56afd6cbda6c7b) (k 7 15 0x21a8aa7b3f222929829b6ed8b1ec20b3f9bd6d0b35ead892e6c6f5cd5f62c4b67aab56e7e85eacb5937ada16d582f5659bb575b1ed6b2ae4f9f0ab4deb62528ac44bd6ac5ed6d0b9f9cc4f466e6e7e1b260a4a5e8995c4c58896eb6c58f64550d22a82a7a86a4b3f4d91185e4cc7b02b9860c9d2f2ddb2968c12157b7b))))))
(br 57 (k 7 13 0x49c675bc4185e96e6eafd6c11e4e4f84e3198aab1594f52f19d4f4fc2c5b95a2dc631b84297a49a7cceb791d436f68b85b2f49e92a3c8d62da7d6717b1793d2c5b98a319564dd3d858915164f3f0998890a214935b95a2dc633d88524cd636468a14bd0ac3b16c7bb58c791252c44b1324d1406170f15343db24997a968931825b2f60225b3d254b198a4b1b) (br 135 (br 27 (k 5 10 0x10b2169bcfc9f18c52d0b4f53292a36275275b98218cf65b) (br 21 (k 5 10 0x6342e9618d0b8aade93b0449893c4431a3685b04b69129697a7a26c8d46e0a85222cd) (k 7 14 0x5eccf12782ace58a7a9b22e36511334c67b09bbde4d0b1714bc85889265ed2c29a8b1b24a8d89d33497a149799e22126cd1b25ca149d5b8a59841f46f1d4bdc590b29c542f53685a14cd6091725a633d96c8a87a3164a8a71549d824153d4bc95429114b485668d94e84cb5a2e4dd2745e9626c7b52ef68d8854f5055748ba374b117a5a0a9e92b1549c52d3e8bb34b61f))) (k 6 13 0x2453323b2d0ab4bd5bc6b622b69f0ed1799c440c14d8d655cdd01829622dc8f9e83daae5ed909b60af42147b1be4e4967e1b24997a96cf480c14b1334ce27e8318c319ecaf9119faf63199c6f1b)))))))
(br 77
(br 75
(br 81 (br 133 (k 2 3 0x9ba7b3f) (k 6 15 0xa7a7a44525cbb9624b97bdad73f52d1b43c46f2e87eac2f67e87a361389e7f21ebfdbc8897a429b2cf2a6bda6f47)) (k 7 12 0x1629ea0a4157a8f12a8511d1c5623d87bac90a2c4bd2ae0a2928eac4f3110bd4a50545d6222eb13c92ac108b6c90a3043aac45d414ae4a46c90a7563e16b7048a3cb730487c452d25285a22bd58a7b25))
(br 103 (k 6 10 0xbd89ece7f1271c56252a2c878dea3099215162c41e8de87a8c28e7ea99167f2bcdd472224990a2948545c5c46d333f8b124cd923d3a47) (br 79 (k 7 12 0x9ea963a912499e448a7a6b182488791747542899b65011d46b16e9387c144161e2d93c528448d3051e53d808a59ac79858ea55c8343d2326f4b4f4214755ba8e796ca2c1125c8f2c121443d3f5e972992b60a2b67a7f0fe95) (br 91 (k 7 15 0x2172352c11b52d0b4c49e796c93d2e28ac14954288593d825a8a593d050fc3c319338b86cd6c9fa2e279ad6f4ce4e27482a14b58d99c2c479bd8ba26e87ac5011029d88894abeb1162b7a2a5c89a7527b01968690d70b2750a13d7b0d69e99c42e976f26e80a469ed5d1b18234c3db28b22a9c8a593d5d4e460c55b252d5d129b2a9f15336a5ce62221662dc44ea550aa3) (br 55 (k 6 10 0x58a0a8d95c4743c2f4ab1d49358a0a3c99c1d5624aa0a2b42f938274947b2b66e13c5ea2c27a667b2393f22cce7f27219cfe4e66ea3) (br 51 (k 7 12 0x9f8ac93d2ca583b58dec8ba8e93ccc1750f829620ea3d194d68b10f2ad6282c6c4566e91a8c2da3611122ac442aee93cf5051b4315623593182af67e115111266d162828d6bd2162e17a1f8b6889b2b117a889b3050ba6b459155bd4759c91ce5467f) (br 147 (k 7 14 0xada668b8b19ba1e9192d23a2c809b2b393316c9e0fcbd16d2d4589ba462d91b5e956b10b699a3645c148d8b6999173d10a95138a98c14f51bb38664cea29289c2e05b48c6d58a2c954f441cfc43d1e4f2b901425053042667b87acf112162e7f) (k 7 13 0xff0f4cc12345c3d0b4fd3346eae22b0f52d235190f4cc271058788b43d069193346d0b1468b54c4fafd5cfe5708588551a2d530ec82ab73322a42cfc0fc0751a0a2b2b82ba2e1e11551a0a68d633f11551a1e8b11cff37123ab88e26711214938788ac3d731168d9594e6671110f588d682af446e7a4aa14ff17))))))))
(br 155
(br 104 (k 6 13 0x15b1a42e83f1cd9a82abc8509d588ba3c92ad903622d1713a639985667d2c3f83f8de3192e23c45163387f2c45d2552f6c8979fc6357aac44666a5aae3356752d2f4145d579ec3faae99a7f0b) (br 86 (k 7 15 0x21e52d5b42ce642c5751881304b145893a25394a4990a90f11655a167f28c7f110fe8788a9fc5518d0b458cf51af44fd1727e664cef6c9ac6aba9656d4b2ae4e21673878ce6917260a144486b8093aaf) (br 68 (k 7 14 0x21230672a993aa316d54d1759e2294ac462d5b88c152f3345899a56ccf82866a654928c854b4d99c95ba9d845899a2c3052c4793358229705133ab8a68bb16b11e62212f1112e85364af51a5fbb0af495115894628d8b1ed6b56e0a28c8566a5f971464b933b5af61573333e963da1773) (br 176 (k 7 12 0x27c9999f4b15f5b0fe9792e51aac6ca2a67a2c7b13e5b9630b09f9aed61aeb633d5615e968594c4ced63d9161cc8b4ceb656d3333e968582c649822f56215d471ec7f2c4cf42ca61d11db88a31ecda8490f52c3b1ecab299332de162f) (k 7 14 0xaf2978f0d94590b56e7ea9d5c60ccf51f4685858ce4735ec2348cd6de93f791226085ecfd63492163d9c49fa4e9985e05e67cfd271bd9f96a4fcced6bd8cf3d8b745c8bccc7b33e9685dcc88b02c7aae3e8ab5ad7b42ef222d0ba48e21464baad6b42ee797)))))
(br 53
(br 71
(br 55 (k 1 1 0x127) (br 85 (k 5 8 0x4fd7b13c634ccaf29a6288d31546579ab51d274ccfe670febda96494c518d5f17) (br 163 (k 3 5 0x11649c7bb5a170f) (br 139 (k 5 7 0x21e91a2c2dcad9ea1b4b2c645a66d78b7a58b7496475b) (k 7 15 0x85a2c22e9652c8b418a5d9d0b22e1e99933bb99c08333c6e33cce57a67730da848a657c3c5799f23b5857c3c8313cf6404ad4f429aae9ee0ccfa589ed2c4f57a57c8eb72704fa7e999cd0b24ed7a2d060dcaf32e82a7aaba2c7b27f0b878859cc8b918d114d732b448d5e87cf413d5e45c3696b7)))))
(br 91 (k 6 12 0x10a730c54291a5895a669266705e8590b5aece2f9fc264951a48568b0acb8d94b67a264953295a8b09524d626c992af) (br 87 (k 3 4 0x8b8cf110cead) (br 79 (k 3 4 0x12f45c5713a8b8aead) (k 6 15 0x21f4b58c24485939cc8b0b645a6617a5ca64850bdb38c6b1ab699ab4274a52b6ce6709e4715a8b0ad19ece23aae4e56c99aae2e7f0bd214fe558ae6f)))))
(br 47
(br 71 (br 91 (k 3 5 0x4fc91af63d9fc97) (br 75 (k 4 6 0x42c6c8b117471118d9fc318769f9170b) (k 7 15 0x22c6290b8799e3fa66bd87642ccf4cd161fd335588527a9fc2ccf4ccbda4db78d90b24ccf1568dcceee4cd7b22d732ae8e6711baba1e55ecebd8f6a58879fc634595c87893365118d842c3c8348d1615ccfa588b2f55717))) (k 6 11 0xcf0b19f4b2ac4b501494974c8df1b0ce3799ead11754c634fd252b63609f49a5d331fc964fc9f85adc7b))
(br 41
(br 71 (k 7 15 0x66c3c732bc11c671b288c5d273f85e2a75745cd96785728c2c62edb89e674993da3c6cab866a5d2357e375b0c6b1dac2dc6715c1b46eb61ecb749d2c0d94bb142b28c36178b5214a367aac4952e9f8c7a7e97cb93e5ba8f0b) (k 6 12 0x17abc9753c54e4eab82f9f8930be96b596c3b0972be967b13fcbaaf0b2ac2c62e938cd4b897338df1b))
(br 35
(br 71 (k 7 14 0x85b4439ab58511ba38ae998ad8599e1fcb46786565c3c8d24cab458a244b9161fb4602316b159d2f13a67b364a49e1b11131435a212aab274b7096b132855c6cb74be7a4f52f1e4b544b649385885e2ba8f2745a1e33e968585560292a125c8f33d41636bd2163390f19ce643d0b3fa4c43cbbaaea3ccd234594b158762242f1fd56af) (k 6 14 0xd103fd6cab52e4e8b8ce224d14b99e9903c92a7f4c8df1b12719c4ac6c4557a8b42cfe6786757ab4968b18895b42d1b6c9264cc9357adc5b92e7b))
(br 29
(k 6 12 0x5a817c3d27458e6b714f4c94a671bc39916cf15a5babcb593e8599e42c9333e9e9706728c889a2978d844a5d23adad60ce6892e7149c6cadd1628c67a5d5613f588f29799cb725e168f)
(br 23
(k 7 13 0x45a367f2364591b9395e671bc49ccecf27c5712d214d9458a531892c6d6b43ea64f8b13255eb729652d163d95617a889fe371708b42e1e3797b21646cfe158a58cc1b0ad5642c7f5ed0f45d9cce43c57a7e878cf4b56cbda968b16a5ec6cb1a66a586699e3618d16ab8b8af13d4b0f75b2f6ada968b16a918dea5c6e4e10f49636bdad67f42c8890a6ca2c45d67a5ad6bd8b145abd6e8f)
(br 17
(br 71 (br 133 (k 4 7 0x16251b6e672af7710f33d1c43d16b7) (br 85 (k 4 8 0x17b93aceab9fccf51c334b13f99f17) (br 61 (k 4 5 0x2c48b10f2b8c67f0ca6899e97) (k 7 15 0x43caf2cea325c45c96afa4659d472de1e158159fc931bc6e0ac8318cce51ca79a2834b90f1bd4719ea389e9751c6c998a38dded6b15f52c5ec8c0b17a978dd6c999270dd9ea38cf8b92343d172468792d4719cfe45cc64b887a467f01caf95f87ccd6e8b)))) (k 6 13 0x49442d6e8dcf4895ccad0af2dd162fa91c9c7b5bd3fad956858afa586722c264ad2de0298a4a7f1be37670b3aded59fc5ba4d338da96b5845ade1627d574f))
(br 11
(br 71 (br 104 (k 5 7 0x31ded6b12667d2c5c96e4bc6c07f33c5c4f57aad0b) (br 68 (k 4 8 0x9712e51c6d6b2975b0c64fc2cab0c67b) (k 7 15 0x16485a372519e2f52d3640b0ae36b591bad863074f610a57c5c9f55a173d09333e961fc8bac4cf55a17731458dab6b58f655a1624ccf1464bc6c2b0c93f95e5192eab42c319eccb6112e3641cd625e96a5192e1599636bdad627e3193e6585833c6ca325d574f))) (k 5 9 0x972dc450b2ac7b0ab53d0b3f92e4fa643dc6c2be7e93a6624e9624c3f926978d967858f6b7))
(br 71 (br 86 (k 6 14 0x12343cfe938c64692343d6e05c6c18e36b58ac2d70f3f85d579ec2f602449624ea2c1144b18d17534fe51845534ceab08b27d3fab89fa396f0b) (br 104 (k 6 12 0x16f01494669825b93e55d8b5893b110aba16b12ae223f11652e3658d5685b648512325d16bd95f48eb6a58339fc6325d56af05cc6cce3f95e93) (br 68 (k 6 15 0xab22d0f1ec6f18c730f639abc398de334c62d6ada960da16631cf1ebdaa618d1697156398458b23f3d8c717093588f255c975195c498e63187318d6b158b1334a34585d2c61667) (br 167 (k 6 12 0x98a731b2674b5aca3a2eab42c998672d4a325e36bd825e36b128c56b582751cb725e161fcb52f4a3458458567f25d4704599c9718cfea3c5d5665) (k 7 13 0x5919a58c949492d648af2f61243ca5a1f1b2adb2116af21458af42f50f28e3655b652d3282ae3612c7b5ba5e51b644ba2e2baf4a5956af24c173d04f8ceaba2f3325c5bcf4cfa58c9946bd9fc5ecfe1b24ea3a2f3333d5627c6359c9785dcc6ca5a3650b84a2a3246c993310a38dad6ad8f64588d18d561ce164fc04a6a72648da43ee284c34cb61))))) (br 167 (k 6 11 0x9712e428df1b19e3f99c236b59564599cfe4fd9c5588510b978dc5c4f89f8b99ead26624d3f496360ce93a5ad64449336616b7) (br 203 (k 6 15 0x9923655a14ad3f92685d9caf1bc85b3c2367fb3a6667d5c10a56ad67f22d0bb38de678f6570ab96c7f07f6ca2cafb3adc8dad64999e97) (k 7 13 0x9769c2ad3e3795f2713f170afadae616e962c51685adc88a4a1162d8ae3388b2ae2e9912519d1b45d56853f8559167f15d174f95e1cc8d9fc4aadead896b5a963dc9c42db2588fe93a2caf5bd9c1fc9f2dcaf8097212667d9e62ad)))))))))))))))))
(br 141
(br 143
(br 91 (br 75 (k 4 7 0x2a64591e59d3c98a133d0c6478734e566d1) (br 165 (k 3 5 0x39a0cc7ace2dd6ca3) (k 7 15 0x7724a85d3c20d8358a0ab399a3446f5f116d396a02e97a0db7a7ebc431b21e509336be730e609c3323c3f12d2720a7f0ac3719a7341e6c39aa6b388b4191cc594ea7a8cc2a7aa79832169a9d50501c3749f365b))) (br 83 (k 6 10 0x20b414c5092b55f1053371a5948948905a293d40db32707f28ece598a0c252d81c2c6895a9ecd44a99a445154956fa7a6a4a54d4967ac5) (br 75 (k 6 13 0x405835898b5199a8296b978a32cc913070a7718a9aaee938b524a5320b8bcb88541862a8c83274bdc2a2428c7faf92562929496174f2126164eb6a169acf41ed625c8b193a6ad1) (k 7 14 0x8f14609e8a90a8316cfe1fcde57187458fe4f456b0a9e9fc214fe6f4188b18f76106a5ab4d1ad87607631a068f2982b5067f0df8716d5f59c9c31927a587352f3622c73238de20b5b14cb315a2553242a0c20ca345a8faf0992548541e6c0b945ab50647085419665b3f9dc85966278b64584f52c7316ceea388e22e4ecf))))
(br 167 (br 146 (br 158 (k 3 5 0x141314abb025eca539) (k 6 15 0x1554da166292d5b8be2dd0b314ee42d064b55719296add66538c516e96acca7dd9034b75ab115794a176714994a72cd)) (br 128 (k 7 13 0x42d8b0ec8594c27291a670552cfa2c4a34f54b9898a9b16e12e99538e256a0cb6abe1dc9b6289b5b98185866a5f7b45ca0a5a9cd8c4f57a6ce4c98ae29ed4c96c8f125b494b14178e24eadc91a670bde96d146c50eeb72470bd1859c953fd7c51b1441876b724699a5ea0c2ca28f) (k 6 10 0x5bd263ad118ad94e46ca1662ca52d1a22b5629ca82506db051bb0cd6251ace4f52f2ce97deca35bb122e491364b1146a5a5f11146c996f15628b128d4b59ebf31))) (br 89 (k 7 14 0x2cec0a8268c24b13253917b294b44e5473b95a688abc9cb79e891d5ca6a8299c449ea0abdadc0468a0a3454184a5264a5a4f44bcbd050d19387f3b87f3049d5b96b53d9c6790b316cf7f80d2440c934a51114501588b79e8972ad239793d27b01b3cc4505239e894a62b1b3939424c94b59b25) (br 191 (k 5 8 0x8f24e62cf4d397b311269ec94a9a6292a9c1b284a72a79e862a7aa798a0367) (k 7 15 0x14b59c8a926b11a29c8689b264c7662948c559c958498b59c4782cf482a969e811ac53d52e6217b0552cfa6284bac54b4145b9e51f0113116d172f49340d63250ea5b98a12268c24b2ca6ce9694b40c752dc2971d6c90a8197a94a5a2c2d929b2988d9e6231464a5284a5b6725e5bacf31a4864b343ba06b1206a318284a62bd4b64a21eaf8ec4ea0ca3abea5e2e02a7)))))
(br 129
(br 143
(k 7 15 0x48cfe8f0ad9b87f3ba8c578fe4b946539662be599fc9718c8d49d161ecb65cc8d1c52735dac1fd1e19b25175a8abe49e7b39b5e6cb6a6a55d8213286ac4ad9c93950484b364b5b15a4e4a3cbea227299a36be62d2c92a6a96a3a568a0aa32f648a099a5899325475a26c93d0d1c290a49adf2f1265070aa32de5eab6130b)
(br 155
(br 136 (br 133 (br 151 (br 94 (k 1 1 0x109) (k 6 15 0x174455942cc976ed7364eaea8a5aa5aac529639514e4be0ca58fcaa8f2529a229c7319c9747966990f2518d61ad1e63)) (k 6 11 0x52cb150466955535415649d51963250cd338cd3ecd45553234912b4ab2609624fd4b51d932d0ab60d674a99a565355897b27)) (k 7 13 0xb1262d90fe448b0cc5b258a5e96931585555252d8adb426d5bb6e5c4be2a9992f4b47126d626cd44518995254e4493a545495893152d2f296c9c5db3350ab1d8b651c434cee60e6ab35966162ab15689cd8592cca7c58bda8cb14d851d1e4bdccb0a6a1eceea725a9b2674fa58cdadb1429c5d26695314b14d957358c53d91626ca0ccd56366f727)) (br 146 (k 6 15 0x688e38b26d7b506a2b124ea702be475145d635b24e84cf4282b12f48da8c5458a12c518216266d04c9689592357d324bd84c2d35) (k 6 10 0x24e8bc25354c52d1a2589094351545d2d4c898c550d22b2d51ce4919414c4b6aa3398aa5a86b04157513153526b4b2826ca130b8a822aabbde5c27cb384a7a9aa1b0b91a5b2f)))
(br 89 (k 7 12 0x29c2ac932f56282c45392b4558f72f246097b9ac64e25ca7a7849ea2ada1653ac6ce344c94259a29c25e169a90b62ade8adcc29e1662d9e5f25222a6a7292a5e4454d4bcc161d4725ee70d08490aab1ed0b9784b94e938f642b45099295b3d) (br 83 (k 7 11 0x43c9ca13272172f2a29393662cc49ccf49eb164d98b26e172526a9e88f304230ed56223314f5254d84ce2268a83254f6174f1112b4c193aa29294d5161626abdad65061725a78b3cbc68c967b730c193a9652e668a8b3c44ad98a7a1625059a9e96c4725e4b5b) (k 7 13 0x48c59e23312b53d097588d6b3a7b2509cc54d94cd36c492fa898a27cbd8b185ab642d5b4ba3c11e67516166299f6719f179292f1a262c967a4bc97d1d7712f48d1e67d9e1a544c514d55a1628d3725091d9d1f0d25e344c592cf4ef4f)))))
(br 133
(br 143
(k 7 12 0x8f1dc3461296a1ab7305112ae52e5e4a64a8885bd5d0184a5c459cc425667f202c193d52e524b8d93469a55d825694951d83292a8a82a3adeb1282a3b344592f4b8894152479424a4a8264a5aa2cf64b2730e5396e0ef2f2dcc14469648d4b2978735ade4254b4b44f0ee5b9aeae2cf575bf16a3)
(br 155 (br 151 (k 6 9 0x5ec889dc8f2aa1cc9f4788f1cece3584bdec668d62b17b4b88e43326bd9cd670f07759c246778a90a6baba8c318ee5b94e1dc275cc9f56ca74b9731ae1f4b) (br 146 (k 6 10 0x99ac449c8b25d66cd15d16327ab92e77222bda66a313343d9a9e94685162666b32d1621aa529e8c2a8c351a612bd) (br 136 (br 102 (k 6 11 0x13f073338a69f13f55cfe3992e45a6662c535b5467727e518abccc5b8d33f0f25892245c9cee6b0a65baae93929534cf878cf4592eb3) (br 81 (k 6 11 0xac8fa85297331a92b6972d14e2b10f4ccd67325a8ea5c22c9fabb26bda1e9f962cf84e96fa315a6b26e9715) (k 7 14 0x2f226d5baa86caae7716c634fd0f0ad2951e5b8ee67a2cd74b2ae9f88f29c96b268b424734fd0fa5d9c4b8349a28f33c7729c97a597416d933f9163992e25c7322e962cab6a1aaaa9b27476ea17b939fc87e4c2128f21ab793a2d4b12752d1e73b3a5429859c9c8b08b314b393d5d0f4cc9fd2c96a97153592e2b3272b329456aa25d0f22f46b1))) (k 7 13 0xbd25291c04d12e4a29418aa7a9a84d5326cc9e02968a09629934468dc63a0a33ba652d36484a039d2149690aad9485ca930923ad13650d4052da684051651d5c8eaca8aa1464cb4d9b0adc948bd93a462c2a4aae59cb65eca4d150458b663a28cb12c2a8d2ccd8aa1ac1)))) (br 89 (k 7 15 0x49d234d5294b51d534ad199b9a9e5ed5f2dca71cd2326aa3a8a9e99b4f0b7a7a5f7f59e1e4bd572dd6b1625c9a28484327d935ec7364dcc399177f12e5ec73b9abf5b938b751d2f55c16e7f649273987f49c734f73373127399177f19911cfebfe2e67250c13f85bccd6f43d5f398c12dd2e25e6096f2751ece12fa4aa2a3a7b27516b7012e65254d5142dee67f939164b92f53e7f0d) (k 7 14 0x99a9b29455234bc12e91d5d1e2c48b1cca326e662ceb128ccd87c9443d574ce4aa6a5f3d1824ce2297c045192f51d6352ca38692914d94a2a97c369e4be7a3072764d7b25e5bd8d4728c2f6674f92897c3c86a1f3f07f61e664ba1e9fd3f1621f67bf93343c13f27a4a7a5ec4065f0fb1abea7a8ea5d9ee6a727e12a4967b2721a9ed2c9ecfd362225ea7b2712f86cfd4f5b))))
(br 165
(br 153 (br 143 (k 5 14 0xa745c535119bd44a4a12c695ad4a7ab9946a78830dcafa8adc97946c51075f29280a223069b27) (k 7 14 0xb722e40531ab87e6788bc353d5ba2c9399e5b16e9aa4e57a2e9ea9c6c95e96851a6c476c2b749d516095a1468f2bcb70a35ba9c526c2b9ab7272e6b0d4416ea32bcee5cd12c506b2c517338772149f33d1643c8551a6e224448aa3a88aa727316ae22a8bab76d0d92f549c38bd524ceaba6d519ccdc22d8f27d369e89b3b931ab8671114591133a3d6155e6e222b78eea3539112dc8329e1f4f)) (k 5 13 0x86b053953d2f01aeae479068b16c9ca5e735b8b7af8b74bd87a898a2dd471f))
(br 169
(br 153 (br 167 (k 5 10 0x27add2f0cf222b7518a33fa6c5988e26c2f56c47222b347c835ba8e8b) (br 143 (k 5 9 0x9188e41add350bbc8ccae6d6e53a6e15a830d73793dac889a25696e92a5f5b) (k 7 14 0x8f4bcb715e3f92745f364f70eafa9c4799e45cfe9b03a99ecd1acb159a0a1712f6b22b6ea82a7a6b18b8b27ab3b58b31aca3414888ad3456e46e2c359661ad6e469476b458ddb26abaf64153db59fc45c474787ec9afe2c53d6ed6ebd9054f6d68b0b78aaba5ecb757e72a34d849d514f4c5359368f0a6a2ecd2c6226c95eb708f2dc5b22e222cd3d579eeb737))) (k 5 10 0x1270a6e5e4e9f95e4959f3753c55d37b5adf1f24f5b))
(br 173
(br 75
(k 0 0 0x0)
(br 153 (br 151 (k 6 10 0x8e4795e4053dab9235bacc8e96e5ccaf18a9a96f695564a86a9c0ee6b13c5b2bd73bb9735b8b35ceaf1f) (br 158 (k 4 6 0x8ea0a45e2ab72468aa3b3921325) (br 130 (k 7 14 0x1270f649d1f112a2ceadeaea4e5bd5d33527a6888acca723c9bc9adc54527d38ce3d8cd49e9a29c6723f26c12caa496d4d55149e225949ac45825255b7505b1ecab39dfc4063e6ca9288a7f6b1112a2bd0a7bda4ed99ba9ea49499896324d4986ce498a4e5b55149e6e5452745e3f57) (br 102 (br 61 (k 5 9 0x55d372bccf0b7314cf9b9dc6b1559b8d68f20c57aca88a9286a2ea7) (br 91 (k 7 15 0x13f02f9bb36c3906919fc370aca2f1149e6e8fa9223a464313c0fe59b0f1155e6e45e3e29d179396c2c5019b9062386e16280cdc862793747c4720cb32d92c18a58cdd7357cee47906af157274b32166e2649bd351757e3e8b) (k 5 10 0xb7372224295e14e7f0dd1722e433586b45c9e3988fc9c5518c599c5172cb5f4d5168f))) (k 6 10 0xb9c44a4a0257adc444421dce4ad10143672ab98b8893721a8ea22b324a88decabcfd17baac44d94ea7911426924452731f399b95f5dd274de4b59))))) (k 7 13 0x2ae98a5292c7c2eb5745a2e67e6f152cd452a262c242deaf872137b11735856add16599576f1575b94d60865ed6a6d5cd9475099c823d7a57cbd57598a6b04abadd3913cab94d5e90a8b1575b96d3727)))
(br 143
(br 153 (br 69 (k 6 15 0x6b404ab93e51c8dd3cbb86cdb7665d06b757c3456ec3aaf5114d2cc8361d5fc2abb270bbcdca4d5ea28ba6a016b7846a7c8c471573584623cdc58d9f55e6ea7a3c92a0d6f8b) (k 5 12 0x3fc9c47545233b96e6b0d65b28c24e6b3f88649cb657acc3379719a51d5d6f5baa24f64e9f)) (k 5 10 0xb78eceeb751b0e9ba2f630b32ae8b5787f16357adc8d35b0e2bedf6b))
(br 153
(br 167 (br 85 (k 4 8 0x19a9ea0a416ae2ce5e7f1cc57d353b876a3) (k 7 15 0x15147adc8d20cb34d461d6f5b99e61c4f4784723c2b13d09eae23a6e3f29cfe60c9f22cce163113054d87911435052aa42adf3f20a556b28b11d446738f5188ab26b7a729ad650518c8292a9f08b5ba8eb32738fdd8cf27c7f27242a8c53c3f569b0762dd6643c5b91f59088a3d627f24a80a1a5be22a32549ca23054da5f7b)) (br 155 (br 189 (k 7 13 0x22cab26c3b9ec2dc88a6e724e4a4a8f114962a0d76b1ece6aea8c136d92bd499ca4a28e93aa26b88ac4628b618a3d9dc3bb4a84d84892b457a4a96a9cd615a6b2aca7c586b1579f60d661fca32225b8ee8b9eee6cd2ba66a1e8ea4e2bca8af44db64b2a9ab8a6284aa286d26724fca6dad635462305) (br 197 (k 6 13 0x19a3d9fc5595aaf28c8b0ee4793e9f96655d9758c3b9acb345adc878abce515576da9b20a9e851f0aaaa1b2948d259c8c2496ba1fca322d9b51115336222c4cd4f64ac5) (br 85 (k 6 13 0xc787631a2f5f544c50ee4f8772717c15e7727e4ea8866a4f114f58a6b09f06bb5b26773f8b639876a70feaf98a0fe35c9cc557ed645acc828b95892a9b) (br 77 (k 7 12 0x5393f054f4b127a3b18c9ca2292911c9917478f649d5f314b34fc9fb59fc82a7b0f2ae55e2292afe496bea38c1db44297a88a1b2757c938565b8cc9fb5a2cc791121516ae8c58a95d4567ea31169388b49d62cf927526b2319274e463c79054fa2fbb) (k 6 15 0x18f1255b8abde59d575314342793925628454a7404ee47adc9eab266b15274f8494ee4fc9cc5db96d9f9ac2dc55cee4297ab2b3a88a6286c9cd68b18a0acb79395e16e86c9d5f458c52dcf6b3))))) (k 5 9 0x39adcaf51c80a9c770fe218b749cb62b52557dacbbb0ea3aae1fd2f13c5b5ee4eab21e9b)))
(k 6 14 0x2f70f2929eae667b572704564a9fd5d3655d3c558f65ed8f59d3616ea35ec51aad6b9f96b0b59aceea316c7bb196b3393f398336f757458609667f23c4f60a8aab54d2de4e578a34959f37))))))))))))
(br 104
(br 130
(br 137
(br 168 (k 6 10 0x56cbb0faa1966ab0442ed2eaba6e3b1246692a2625d434cd1b4b33289f2ecb3468d92cd032bd56c1) (br 136 (k 7 14 0x52559515313243255e4f92e4d8aa364c64a54d3893f46c9bcccfe25d1b7b14d53d575655d526668da56978c99173333e636d09bb348b99aba4baae266a4a5298abc97a5866ccd3725d2f3667e4fe374311f4a4cf3663657a6ea598745e663667f35) (br 106 (k 6 12 0x43d5747c54abc33ca74d88fc74ad5496d5351a22e87492bea182e95aa926d4398dc4434ad236636911aa1a1f6115752d0f98d648f95f01) (br 141 (k 6 15 0x5753559ca5a8a9ed5d0308524c4740cbb26a5890a3da5cadcb89719f0e50d1fabacf49292b3aeeabd649499ed92aec7b028f9b301) (k 6 13 0x13347cb1a1d24a1dad6156499a1f014a44c69b5714e3baae9ba5226b4928aa1ca5332f2666795f4d63e8a95747d0394929ac9b2266aca529aabcd955d0f157a6c5602c1)))))
(br 149
(br 151 (k 7 11 0x4055b16d53aa42a5013654f7b14f3514b53d0c54af69aa8667041a1ea75491b9a93f22d63a1d9c8f93d8195e43ca720c7612ec12cc80c8d5b2a9031b28094f0fb98972f72921a91cf55b9fadc94ab737) (br 141 (k 7 15 0x5dd6ca1ca4b6abaa6a530114e5bccc1628f26e4e14a588e28f8b88326d6e6789f94a6080e498bf6723ba9296b743d4ed91666787310c7f5394b11d6e19a910c194ac2a0a124cd15214bc7cb79418f95f5ee5249cb79ec0c3768911d4f5ed2e2cd431f51f11f4edb8afa6ab6af697c38a720cce47c999b29ecfd4d27ea2da56f49) (br 106 (k 6 12 0x20c2a56e3792e57aec890932be66a7222a4a0657b3c49a06a4cf4a4a230115225caf5b901485092feb5d9c492de4e4ce871f) (br 136 (k 7 13 0x81a664cd0146db44bb4e25ed65ec38e24cea926e19f414c466d353fb584496280a2c80d9ccd43d1e19b4dbfc9c9b92e93a1252d274cf761b30f49d33bfcd44c61e3667e45c2ad4f9719b7722e661b34d4fd3193d0c568ca36a62869924d5431215a6b6bb24cc6a9a86b651f4075e5a50f3651f406c221e90ca51f36501ca84743cc912e64a6c80acef6b7) (br 96 (k 7 15 0x4dd1746936505314059d93a6a8f0974d91acbada54a4e29d2765d6d47e9c4c95240d1f365013c880d34ca2cc9b4badc29d1725cf6203274d51e364a747c4692232ccd294056f8913343e824ce625360294dfcaf90147d6eb690193a6a5056956493c8501a6dd42034d6c8d257a068fdac80a52429296c9334a63f43) (k 7 14 0x17290ab2a49848fa66459353d243011265391729c6f57a928fd0c9994e94a92809294cd015793f48db248e3e2f2b4ab290a933329c99b62b4ab2a4cf4514b9aca9290b64999b2b4a42a4c7d01a69311b252e3e80d36c2b7))))))
(br 141
(k 7 14 0xb5add5f26691a2248db2a4d0cc0a22a489336549a1a6ca1a9c29ece348a0c9d2f4ce22c0acc378b7ddebea5b2e4d55fc395fb398752c67d7eae57cafd055352c52e8284d35434d44ccf64e1747353cd3a9e793249a85d1cd4faf96c4725e9e936a1a4f4b5b88d2dc5f5f47d4f4cd27a978c1445212666a891124713dbbb0e939cc94a869ea5f4f1662fa7d2f1f)
(br 129
(k 7 13 0x12f252534c12b48f98a475b262879319fa4697aceb32634f29b4929a979ab3d2222e8fa2eca75fd755855a60a5e29d51a6894c44d54be1b372be9388b1269b136ade2c1151e4daed4b14b98a92324975bea293d34325632eeaf6b137a6d856e2a33349ca0a9b3729b314a498d85824cd374f4ada6e5cd05611459ea8299d249ba4f096a8ab94f6b2ed4b0a75db56c5916a5ade5f1f)
(br 145
(k 7 15 0x878b133e63431b2a49aa292a7d346aa9e9398a7a21f01a1a6c4995eb315e50d2f6c95b16f334a4b198cdc14593a7e87d96862cd5e2b7434dcc14bdb30d14b0eca5d5c516aecfadebb1ccaf25d6e166b7b593352d51405295ac99c55824ccaf6a95b16f4b1675b92ebb9788bd2c57d5e871f)
(br 165
(br 161 (k 7 15 0xbbab68aaa3274f5354a52f15eaba9208aad88a9b3122aa69274a59e45eb6292ab9633333d2954488a3b5b98cdc94a7a589292c55e2676549893b98a0ccc99ca62225cc14449bcbdb30d0b60ee4de3c3be8c4f45c9f4b82d9dc4f45c9f9992724e158d7a309c4f19235c5c35a7d5e2bc272dccf25c99a8b272ca44a9f5727c3b92e9393e230bcab93e4716e56a6cab9ad171f) (k 6 11 0x21b114bd575253d4042a6bdc44b6d5d4998a02a8cdcaba5f4f0b73995e2b6b761d164d8889ad7356e4e15ed53256b4bea256ebf1f))
(br 169
(k 6 10 0x1015ee23371519babf1f53c62d6b9bd5d2f27a97856a3b1533d3d98851622b99b3274d5578084ded616eb72755e3f43)
(br 173
(br 153 (br 143 (k 6 14 0x939fcbb13e1fcee26a9f1353f9dee61ee2e1dc6e2788b2eeae9396daf1272de1c88a12ab8a6aee9f2ce4e506a33716e6aa875f) (k 7 15 0x2e6b753cd55aca09572f1562829fcc54e479275990da7c44d91272ad375718f4fdaf989af889b2ab93155abf4329b491655ad5798a5f3d12913f5ec665ed87ddcc62211598b3f11c7893c46e66c921abcdc4f87f2ad36a791e25293c44d99b9115256701)) (k 5 9 0x10926e5151553622aba6228a8b1ac9bb365b8fc9c889574454949e633f))
(br 177 (k 5 9 0x55afeb69722668f20d8b5ae024cc33d5e6cae70d9bd0c9383b1ae662668b25f161ac5f6bd771f) (br 181 (k 6 9 0x444af2223554d2f71198a1b3704f22c45e1d3757f1e49d5f4dd671f24e5a61e43d1d21f732528ea9b4915ab6a9b1198887b6573266b7c461a29daf57caaa92aecdc574d99bb37275be3f43) (br 93 (k 5 9 0x364acc4488827c3b13ee65da6c7c45e3e55d5d2f) (br 143 (k 4 9 0x7f2d91b332ae16e3db0ed7a6e8b99e2d73) (br 185 (k 6 9 0x1372669fa6ea7133889b2ab9579395eab098e6dbb5ee66868a1ace86e6d7b9393133c609b3334361e9b) (k 7 12 0x252998ad98d0d4f4f42be870d14f88898cdeae12e9b49d29056a14932db11525373109743d370da1e6c4d52f327314361e43ede9f89b202ab9019ba2c59956af99e2c9ba2297899a529b0ab25d373121e579b255a9c9992933d33988a64053333caf5994f3706b2ac9b24eca6c9375bd3f88c36877b))))))))))))))
(br 100
(br 136
(br 137 (k 6 12 0x1675799c5745c7717657a9c214be45a4a9710b579164be1c25e86b689762a177d1bf5f5254ba1773147b6af6a1a1737) (k 7 13 0x15b14d476633742c99a1f2b14a8aa6698a5610f53a2ea3cad1f359474551f42cf34b2168f90b47d2a3cd9c8f98a255128a93713b25436e243444a2a99c191518a549ec5292a8f55893d757d2630d4de532f0c52de1a928992ad29536561670d47d2585a372108f4ea3e2de1a11faeafa8ba342a4f69d4365223d56b1))
(br 141 (br 129 (k 4 7 0x11d4c51526294c7ca7a5659a3e58c94b4abf13) (br 142 (k 0 0 0x0) (k 7 15 0x46c952109092a9ec958f5fc92a13674d9154a45324b4926e86162b70dd4725d66457028509ea2ac0a152e53c4c99a6294929a3a4e53cac2e3419ea6658a2697a724f61257cafc56622c65234ac562429c8d314b7a6939bea8b5f42e424844693ab109d4b93f134f64b1f))) (br 106 (br 129 (k 4 7 0x8f9671d2b297c951543513) (k 7 15 0x4c498a6f154367a97859ccd2b1acb742e42278a942c7189abc3a8fe4494e772865496e8592344d0b5d89f23c5496eaf998af938599361989e3c8d64ab0697ccd0b3f92f4852f1f1218fa2622715988bb4550b4ae1285)) (br 91 (k 7 15 0x29c52cb14be3a52d832c52f989239494d4be2a173a68fb3390c7c8a94e8fd0c2eeae49d338f95ea491f91a173d27a8a9159893d4565212e5dc7caf8ea43372724a65e90a9a12eaf40e3b2b162b3a5ebeab22132f22e84d6521a6ada25e26c2d4a56290acc8fa5c5f23e90a1e7b4690b2664b97691a171f0baaf5248f9367a26693c7c58a5f032be3b252562c66e2bc99a16bb52c9749e3e13653ac6070d) (br 76 (k 6 13 0x59d2f50c027d2d5e81a6f1d9cc4c8eca52b12f42e3e89c848590b49e3e0d71fa18afb98948826289e93cbd1381c344b8b325d0a49c978f8959672f2551325e0623acaab25d27a6b217134855f25) (k 7 14 0x2ce1a42d219babc29c97578d32b5255728685c7c26c9125cee4e8972ee3e1ac8122447e1ab6a7a8e93ab14855e2a4af09f2a4afa69345485118c9122ca95793e8b9153169a5d13e1ad5e5496225d729d16254a350b25))))))
(br 135
(br 136
(br 149 (k 7 13 0x1355955524225d564cd32949255562f6913548706ca93714a60adc97948972be2f771a55e5915a55d94b064caaa92cfc2adb28ba662c52f25653311592caaad04accc5353c83da0c5f1aca74a84d9669d1b44eab56219c7b46e42cf) (k 7 13 0x52d4f46d33266b314f85aa616e33956a3d3e67251622db3351eb233c5bcce96455479798d2c4c516660c2c66c551714158ab2cf92d0c0d2b14bc9533616b1aa64a606334b19993323ab14bd4b2dac6c0e633729e2cc4de969799b1524a14eb3aad535c65f6924e9aa4acfa1866acca5304cf858b350d414be3701))
(br 108
(k 6 11 0x1314dc29d2e9bcad1311a44e3a86b044f5374751522a9ec3501a193729e5e4deaeb725690a5253d673063a4752933e264f509486031b)
(br 129 (br 106 (k 2 2 0x4ad13) (br 91 (k 4 6 0x21b3726ca70a71e64a9892f2b) (br 96 (k 3 3 0x45492c2c89aaecf) (k 7 15 0x162be842d1eb1ac91a2349b2acb35dc95a5d172baaaab297a7a66cdd1394c94a7c7423cb3a7885c966e89d5c544a8d657d19f4192833aee2ba6e8bc9497949418a9138e9134deae991275061a454cf2348bca64aad)))) (br 87 (k 6 13 0xd5958b63d8d5a5a16a7256b31ab13115294b34788f3d9292955a0cf3729d176a885a67234c4a54547b217375ba0c0994c65e609aaa79590659a46264c189a5c45d674ad1e44d82ab) (br 171 (k 5 8 0x92a7b4f50d314dc94ab31321642d6611e4dc9515a190b58d5352e6e12e4fc962685) (br 164 (k 7 14 0x44d3d4c425d329486d574ea2a47946c9457d6267ae252c2492c548aa628494f54d2316e6792f2b59d4312f139288b25d434c52b4dd1397867a5ca1ade366916e25d66a1a4eb3a6e899014c50911542d6eb3a4f253049392f2f16e33b0eb3c6cd23f09f5695f5b98225246c9452c251542934262b749c97a19254069e9ba262cc92a2b434dc8ac4d0a5b) (k 5 8 0x131262a0ab244c352112b4cd1397ca49ea62a19ab09)))))))
(br 145
(br 85
(k 6 13 0x9749c9c95e81a655712b43533431ec0778598a4da3c978195e2bcf7250972ee926c8cd25ccf8188f57b0450eae6ca071b12781a2e4f8eead)
(br 70
(br 103 (k 5 8 0x9511e8d95ab1202a7a3a8fa574b29e59a6e86a568dc8513) (br 75 (k 5 8 0x40c8547a275b1292c56689a4c426b63d936a5a071f10a34921254b14da26bb) (br 71 (k 6 9 0x24e9bd2449a676508bd3d375dd5caba4e8da14771172aeb75dc7c4ce4a95a62496524ae3a2c61b03) (br 55 (k 1 1 0x77) (br 59 (k 5 9 0x125405362c50316c73599339b8b11173316c738fadd13) (k 7 15 0x11723e418b29b28b4dc359371f99a7e2cd3726e4e15b1f27c8f9b2239262791636a6c958da4da0d7653c85d0ca1a9e4dc04d98d892b344cac52f08b4a9629b81adc059b352b499b24dc0d6e10159ade364597c1e486a6e95a37212c53624cd941a2667))))))
(br 60 (k 6 13 0x912148f27ccf19e4f9dc262b723e36679769336445a968d8b135499368d55343ba068fc75414d5314268a136b727cb948913909b297) (br 55 (k 5 8 0x2bc42c7b579dd27093478ee6cc6c62a4e549362cc9b608956aa3697) (br 50 (k 6 11 0x33c5b99e4fa14770cf5da4c3b95a6a8511ed6eaf3648ea1a2ec8ea6a3aac65e11eb1ac847a36b1a589d4a9290eab14759a0b34a501434e25498a993062697) (br 45 (k 6 11 0x1168d9762a4912ed266cadc4d99c2556e7733ca196642c5dcdd6eaf1262b862aeccf1de6e2f881a96b7354778f89793c2deb6b13345719a9ec7d661d5212c53627f434bc9fc94629462697) (br 40 (k 6 14 0x676057355d6e85134cf27c3399e4f9dc4ad1333d769328a9ba62598b75153745e5689abc5ba3689b6489a965da36132b1254cd44e8a49cc544cda166b749d13909b297) (br 30 (k 6 12 0x935b99ebb46c8b1dc73113ab96936a8a99abcd91668982c6831d4a53143509a28b144cc536957908c12ddb297) (br 160 (k 7 12 0x8555c7712b33d769325267a2e2eccf9ba8659abcd910d9786d3656223cb366897c364297292ab99e4f8ee4993750cb3579b225447a3e59b346cac5214b8a49b91ba1936598cf95886cbc54b3445d6eb14852e330ee498cf579b225459b34369b2b14852e47) (k 7 13 0x3b9b28b4fc2b54a6a962af06d5ba926c95e67aed1b2264a4a5668cd58a5c4cd93578772bcd945a3655d490fc6933caf365761b49d18acd4b95733c9f1dc93162af3649092a5891f2cd9a971486c8ee4f95f290fd1733c33521116525292533d1b589aa9719d542b4b7578d95da36176cd2c52e1dc6a99eaf3644a8a524d9a58a5eaa47))))))))))
(br 155
(br 70
(k 7 13 0x56982939fd664d8bb2b54e03dcad9a92aed1f1119a54a4e39916771329789b60b642cd32568bb3351e1e50d60c0cac8cf43696444b75894b4fd9a9786293594a02a3c445392ad99585bafa92c4492a1288ac447d2f929e606485574fd034bc47e96aba069fc462697)
(br 65
(k 6 13 0xcf29d76399162ec8b1188f29c7f1115a4d1163d9dc435434cb642947b47abc2ae66a5e5bad8cf459362bc9298367e7ebb22c978a733d5f639590d1b253cac95a63831b2bb33e9627f114be2697)
(br 60 (k 7 14 0x1335ed6355c9596647c9cfe5d8e623c9f44d171113342d133f8b63987f4bc8f459dc1958297b6498a2284c0c55d16158e6336f6157571eec69789cc7c53cc6969f8a3c448894ed9216564952b4c50924b11818a1c462697) (br 55 (k 5 9 0x9526c818eead1165da3cc12b223acfa588f58a5e11e4da54b195911304d58186514c671ee2697) (br 50 (k 6 11 0x1031028eb342ec752b499479124eac453a56988f618d1e9507f27e22979114d58240d5b130da4ea562dc3b9ed6b2acbb52c479672b5891f51ca74ad9a4a4994462697) (br 45 (k 7 12 0x11140e1a0f629abd0389a645d95f2f07726e1614e4d9669981c94146269083f9dcb329d9ac10a7a1aa6c18991ecb7445629ea5e0b15a54e4dd0e9647c7f111a5a4ea766a422d2c150c81cbc6691711059b14a988a5e609462697) (br 40 (k 7 12 0x2cccd4bc4a99a15d2ca28fe9799a7b0c54a9626688f2a4be59cac958b758c0ca195262c4cab9113d8a7a18a642d43979114cd0b40d2b29e4a06d314ee2f8a6992e4ce4bc459764ba552118ab147854c4d21608459dc47c0d5aab) (br 160 (k 6 10 0x1ecad0c54796653b34a1aaa5cac492cf42c258c2ca981a872f484b1abaa88afa2a4e9f93d4be06335274be8697) (br 170 (k 6 11 0x5dc44458e67725e2959a4ac0cd915740e4a88a561f4ce1dcf61f58229abc14b0d5749d5894947d9a9787d2c53d4bc952caa4b36563560697) (k 7 15 0x19a54c44d958c99d5d4b1668b1b2bb07729d9a97a262b5625cc0c2c52147876158c65498a44a2629abc898ab2ed2b66962970693647399976227114a4b12e60616290a3cc52251314d5e183134ad034b91c06e9093e7f1663ba2c47aed27889b20c549d1e3729c1d2e60618a449624a8dc5344c1d27d5e23e0e93ecd2226ccac4456303286548cd5f62240e5e60c4d2e3d))))))))))
(br 170
(k 6 12 0x10328653937014f4a7cc4888976c9114360657cac63521366229aa5222b4922b0344485a06af92a7a98a1a4cca4c6e0341)
(br 175
(k 5 10 0x4ac14f4b6c91eab91381c6cab91b8195f2524286a6244c8f26ca7a5b04a588b3b92b44e06ad)
(br 180 (k 6 11 0x2ce8bc452920685a8655d038dc9459e2294a4b3120657c344ae2292a364456556c0440d4e46d774b822e2256a371320657cae8e4ad0b405212431bb38bb46caf40e2e22a56c4eaf4b) (br 185 (k 7 14 0x59c95b0486a569913188a3d6b2268195f4d55c4b95f432572f0eeaba065dab425693c0d5b42d439289740c492078b55cbb14c939764f97495a9ea199c6ca6292a1a8f8892f4a521287254c50d608938e65dc45571dc86c0d5b41) (br 190 (k 6 11 0x42c6cc6c5263642e0725434242a759d17888a725d478188357caca7a9225c59c9747abd4955e869e867a7f1128662c6c9a91a4da16c12b62614f0322641abe574b) (br 195 (k 6 15 0x12b14e59a6251c3fc5ca5a9c909169795c455708f1bc671cc8b1fc9795a7a23d41306624be1ad9136598244d933976a749c9795c0c40d4e4bc4c3068241a26af) (br 200 (k 7 13 0x13f4d5294849ac6c90b05152b48888f6c8a98195f2b15b3d13336622b291357c0425e22b2a0657c3481a3610b3b8b7572bd11a1890a6711222d92229ea7294a4b03106af958a1c4425e5659c0e1a0a6c597693acf115944cabe0341) (br 160 (br 87 (k 4 9 0x80a3cc52556756c6294c929dc83) (k 7 15 0x167242971314ad255392b4c48b4968e2732b4962e4ad31287255fe4eb3c4425d2759e22598f65b1498d9271fd9fa188b4c53d43666771276354527290a672b4c50d88d9411545d0b3b8b74392a235722249d2f46e029e8c14a51598b6442d31a7a7a868a893685a9c9722292c9e5703)) (k 6 10 0x182d912a3b90689abd4915285c0d5711e264c12b6269e9113650395911222d9809e489a5625c8f88888a652f46cc112e8da3db2ab888cad4f434a8c4e068d))))))))))))))
(br 128
(br 98
(br 135
(k 7 15 0x12d2bc58af42cec225e572f256298be359661a4d947c4424c48af5113651f1b17a2f6366c846ac49588853a6f0b52c59d844ba472b97a645788d1e495a16974554e2f84ba2ab11e4b947a262f46944536a305e8a23291a6917a4699e9196729424b5488ab25a67a6291ca4b54087f2acb54c8b32d55225b152ccaba36cf29cf2ad08323ca74dca24ac8f16d1b26d2e222731fc8325c5b46c9b59a2ab7)
(br 90
(k 7 12 0xba3ca3c712dcad24a5b95b351b28d1225ca4a3c8ad4087928d1b291239689316d1f4b66a4bd5725f2da08ad16757606b2113979469748d1b6ca645f56dabaca33a8d5b63e36a1a33d234c65a28c8f44d5eb112a5196225a9733cb34c8cf2cd5225c54cc5b311)
(br 85
(k 6 14 0x2f4d94b99a364bd5d8b157a3c5eae657c944a869255025e93a2556225d53110ee25e2225d1548d1b6ca6457891a168da5c952bc9f3b8a62f8b11e4d94791150d1b89a8c4e932ad)
(br 145 (br 75 (k 5 8 0x2565d8f62ed472f11e59a9e95936b72ae5d95e96c94a7b0a2f52d4d9671b) (br 60 (k 4 7 0x4952f49d4b1664dc6c46aeca3) (k 7 15 0x57977412836924f2d0b35ba6e176ad26e4e1b8ee8d0a32bd6e9b86e2b89b938a48da4e2ecaf5b9463315e3651a3d24a9796e8d91c8d95e5d8b75194449d4f2ec9b5ba365196c569325b9468d99415c77569466f))) (br 150 (br 65 (k 4 7 0x1a49936432ae6a7911496563b93697) (br 60 (k 4 6 0x66d35312cc66b3c1a8e2364774ca4a97) (br 55 (k 4 8 0x1621a4d946a8c25db25895234c4525162ad) (k 7 15 0x12919b492c43db641ee2a67966990e228cb76c96209b494ea88962a31ed525c8a329e4fc4cb14ca5c49d226695e5d8d92e4994bd252dd2e470d22ed326c8992e489b652e51092348bb4c8a3485136c88d9dcb344c9b4b96c244d24c9b21525ca8c88c4c5cac454b352e65)))) (k 5 10 0x16e26e8b5709b9299a5bc9c88a4f2b54c95d2c2f67b3bae6146771465ba5a1628d4b4dd0d13))))))
(br 92
(br 88 (k 0 0 0x0) (br 148 (k 0 0 0x0) (br 106 (k 7 13 0x55d2742d2b1165d88b9328da8d2123e954b847d2e3f145171d4f3230ad3c92e2367f29c97afada25c8da667fa188b16c7911697939573651f20c975bc1493a36268aba4e8d9fc57224613b91f2d87524e4dc1499498a527c90a0a976cad495a2629d1b4ad1342db244cb3ab88d9fd2742d7b0f) (k 7 15 0xc12dc99a4e8d97145cab25a3c8fa975189acb45592f4d1f5825ba9493893a3e3621aa94d429f16baa67432672f46d461e465136975b92109a449223296a4a83a1ecb496ab29ca4229e9a5d4358305115a0a6a2ec97a6847aaca0a6a97518a38d8975ba04998de136970feab5190628d0f48e36bd))))
(br 89
(br 106 (k 7 11 0x66a7a4aa369712e4d8a1ded459388b99c1422d7a49c3c1dc9347e0ab515e4584f44d055a887a6f21237054ba641de6e4ba1e25d0f4c9e45cc9b4ae46264891e5135a92313688a3e5ec6c22e4e9596e53cccaf82866adf2b5861ec1) (br 102 (br 85 (k 5 8 0xa71dc4b91a4894e4fb04468c68f07f43e6e1fc8b938eead) (k 7 14 0x8f1ec7316c8b24f230a644a5691c6c30511504a946abc3f94e5ba562dca724c773d89e2dcb623cb7458a1a2c99ded2322241a872b2465b938889824f96e5b8d8ad2348f3055f05286468b657a46898c14f4ad106b78592729c418e6b707f5b99e9b94e399e6560b695886a755cb78dc3c22c91c2c96a471b216535cc7724e9ba472b43d8248446c6c8b4792b216534f56e97)) (k 6 11 0x48e3629e1e991131ad32af2228990f226b58d90f445627b055d0d0b48c8fc6e4eab88897b3725685c9e1e234499bc8357ab42d4feab9168f)))
(br 77
(k 7 12 0x2048d2d41dd5641893a8e9b91c5710e1e4148d5d946cf0388f23bb047b4b85eb26bda5d875bc5e8b70f518ab4ac55c6c3386721a365bc3c43e367f0b782aec82a8c51a5db213a48886338fe938c15d8d94bc15aaa7)
(br 83
(br 106 (k 7 13 0x12724f2b1611ed73a5a174304559a89a24713057a4c85950309304995791b15e4aa34830f690a5db21464aa24d988c3c236b6a247122a992451a2bc7325c711fc67c6e8613ad94e487ace999396b0995654936539a1d2cbba896f05) (br 108 (br 85 (k 6 9 0x254879764ae4e468fe9908d49d674cc6c208449fd4a1fd1b4892a14a46a5d7a8f031995324494d5283fa257ac1) (br 75 (k 5 7 0x608b63bd0c938c14461e7b2ec5365aa0a0a26438b061f2b) (k 7 15 0x294bd0b716ea19e6be11ee6198a3236962748d96e8d2d84a922c113260c54cf3284becf2b44cb38bf1b37c149792b46e0b41256a594b8994ba1cdc1ec8f46cb782a0c0b7306f69ed0cf6444992dcc1959434ac2be86a7a563dc448f306968985be04608e76f52c98aa6370f))) (br 102 (k 7 14 0x4ad0b49cbb4947b23d110a3448b754922224912a43bca52e25cf241cb411aa92c65b4107b4ae665ad33222a1a672b938448b23c9c55f15a25d46a92228d15a97c9e96234b75d8388c7431222dc9cb714648a66a98dc1427e5252b722196244d2b25f4b1525bc6d0b498792c4a4965292cec5aa460854230ca2996e22495112b4a93055e2368f0dec15ec3c56982444ad23d22ab) (k 7 14 0x4995a5ea8c9149c51a4aaf0f64792b42d4688a4a496364b6829720c146af95aa644423a586094b2b5ed264ad7a2d8bd16e1650e261272b4445b8dc3c11aa350e9652d2e296a325e563045b2f4ad4461e4ae4e244879222daa48d49e370512e2d8eeab))))
(br 106 (k 6 14 0x67a354119451212911c4a08ca9922448912939bc790f224d121e532b50af1c6be14689266860f24ca3d1f9396f0516e444bd478bd9b8b7958af2f6270f) (br 103 (br 59 (k 4 6 0x12b44d1f08382932255055a91aaf) (k 7 15 0x52d934899ccd21e8b9cc7f0c6aba2eaf0ce3f976578ae1766741967296bbd0ca1ebd9793a8f2b53c9383d9466f48d5e43c2ba2e5d9ccaf41cdd1b2428592b11195c9d0b5d8e612595a46a1c9d573f94342d4653d218da3c5d95e15d468dc7c45d1124cce3f86e2b95e2ee6ea38934dc55d0d4787a3713)) (k 6 12 0x204b109120c791bcfe2bce22bc9b8c68f47d2b938772bc7920d52244a95bc142dc79958b69e46f4782e902a989c3c445171dcfe25b2b93a16ab))))))))
(br 98
(br 137
(br 136 (br 100 (k 7 15 0x214715da251b1034491a42a8cb30f65d9524887b24546a7048a9d466f12b53c8b96a4c9568926d7617698cdcab51a3c38882959364fd1b4792d5b51d09f5d95685dcc2ad13850a344e5c16cab1f51205d3c1351a4126cbe2acbca6c4dd3d2b25a53a88b4d153f253034b64a9703359d2544b2e27f3729c9745e56af) (br 90 (k 6 9 0x13e57d2ca5d5c29b554c8336c95297129624b1aac5c544334952eb39316cd4d545358bcb440cbb3f93e6795e26cabd452f37) (k 7 13 0x59a64d925642d2b9f92b818b1264a930a86ca4a8866d99685f5452b0d92faa32d496aa0a726ea33764c53eeea6a622ee6e4d97ccda5a5c958bb1124da5e5a830952c89721a7b2cd320fe9930859a64d25a4512350211e58cdc9745d124fd312634b6c8c88af25e966503719c979bda5522429595b4b0afa5ac4a5b66aa12e25ef259a65311622392e8912e98b6497aa65aab))) (br 86 (k 3 4 0x43cb521e91ac521) (br 144 (k 7 14 0x28d1757a5a2ed338fb24bd5653521e43d7a8f853b4eb159e5a5a88ea5d6727d2d14f1f64896a9db31b10f334b94b90f2b88516c93364ce4b4fe4f92d2f55992d5c2f61e9696a1345b1594952d4b8ce8ba149eabd934d48d37) (br 108 (k 5 8 0x48d3797c7451c545452997a2a991514be3a4cd5c488855d6631b) (k 7 14 0x86966ada2b292528aa8c9791594d5c8a92f546534d1712c45aaa61e4564640d1f0f685843ca31d65529a88a79129ea46e214c894ace229c8f58d259325042a5b1d49592ac92d45492a2b2958c6c8ea523251d9792f8a91554842cbd5758825ca7649631d8d85745ca908f215924889729d7254dcc87a479709697a971fccf518c942842a5a8fb24b147a6e4b31)))))
(br 134
(br 136
(br 100 (k 7 13 0x12b05f4796e5f4b717cd74b12b6707f2d49d254da52d753d93350d2b9884795f4b4489596f4b4ba8c59a7e25cb356d31b8b069588f23a9928d56296a7e0549293bd297a94c6532f27e598a6adc8959d25958892ce672111e1234b4c52d94a2eb1) (br 150 (k 6 10 0x224d9252a919abea64549b22a4d9b2899224a9366faab2d267966229692cefab50972cd32166991a489204b15595994a2e8d) (br 160 (k 5 8 0xbb28d32264d2266991a50228cbb51552ab121254a34c899588bb51552b5) (br 90 (k 6 11 0x14743121ad9072b1469b15294c7c3b9129593626c8f519312448297a42243594c54558cdc1373751a4369) (k 7 15 0xd24792a40b0a4b9b23790656cdcd28535c46ce955665059a64892c4d919a58a5caca3a928f66e1b2ab41df494a9a8b85128c4b966991a48920451ac5568d0a95199a90866a4225d67a59469914b4c9a4082bccdc654c91a8114654a244dc8f51b655769)))))
(br 146 (k 7 13 0x24641a6655ac4b520657a930f504234b54b54158cc45aa82a4a3e96ae481a3e13251a4499d841eca348952b1a49230a751c0d2d988a34b54947e82c92d216294a632346898a3b375592956457cdd6a8790347d930924e324934b6565366721) (br 151 (br 86 (k 4 5 0x26489246878a355ac4a9) (br 91 (k 6 12 0x4749930643e5242532b125a91a1e23d2ed912d4bae456ca4a42a0c2c6b2ec858d65d8b6e24c51f485495042da694f12e59d8456cb338e757523f4d9491f40d32c9) (br 81 (k 6 11 0x25c40d435ad4b42cef3712352d373b97d3350f4bcac9b92b0ecef1f12b53d47a592b9b847e521fb063a932c94691596881cae1ea7) (br 66 (k 5 8 0x990b14799b4b15e81cdc5ca9a484d94cc8ca58d9266570f2525c9532d) (k 7 14 0x5aac4c911f64a126cd845251f648975cd345251f3b89729d2634858ca509818a7245b2992469ba5a42cbb5aa1e490ab538ee2c48d16266a652e0d7432ce4e530511d444aad9284972a08cd5889340cd94c9742174340d1e43d4e40d439b8d9266566712d6ca121746b6486b588b325a91efc5de4c35a577d59ccd43d327104f3352e4c45a91248c244bae42ad5e348eec916a96b651e7b))))) (k 7 14 0x8343cb515ea58cbb65655f51f958a4a5606c9192b92522559212ac9488b52749184896a5d726c99a48cab25c6ca5b2b0af12f2d64a6e87a9c12e77a58beb7a671f23e6ca5a87a6d4625d0f424d928c94872849b28d2ad0a12eb1204588d64ab24b93641a541425625c9222c32d2bd1f6496112e7112e96a45b2a34794947ca4a3f0923ec9096957515849151b6533431232ad0f5890f2acb584a42ad))))
(br 149
(br 146 (br 136 (k 7 13 0x1035ed3f49cbda7ea3c844aa425195258ad45a937b490222f3758952ab0b74a5774ba66599514ce7e335212a69a2d59f0f0bb43d274cab2a48991a4cf45d6254d042cccf4c89fac512335532d1462fb2f484a34c92d55a528b9674869ac9) (k 7 13 0xb34fccf58c3c58aac1e61e55aa457ad428aa8c0c5baa2b3c3d1758972d0c8ca896257d690792a55694ac48ea1f51a4b2443d23a489ea3aa6d252d64d045e95e1630324d6a163375855617a94ac5515861e545674dcb71c42d6a29110f4fd63a1918b4d45a12076164c2496a925e91b43cbd588adc2d1b64a1321)) (k 6 12 0x2ca58a5f0925f1d2ab112524ca4225d312cd218d8a5e169a2ee97a19438e96d5351d88b245b85c97a588c9b2a831b2b6432d05ec265e94a8723))
(br 152
(br 146 (br 144 (k 4 7 0xa688fd3636c90c9565678dcb4accdd0f) (br 151 (k 5 10 0x545bb9b937a1aacaaa827b2ed5326f5b23eada1f23) (br 88 (k 7 12 0x56cdd275052d0b74dc3c9696a3d9474a51d5592947d11baab33315926cad9babe99a835b25a99d4c2f4ad9b91f968b3a6d6b87c0c94a6625d66a1a6e26e3e40d452b5332beb640d2d2bd0fb389bc0d2dacc8c9999e4794e12e5396ebad3d6648d41ad8c943d2db3a3f1b) (k 7 14 0x4a51104dd6f0324687a5b1b50d9254a1256d5388d9c4551748c5994f0320696c6d921228f214b713c5d1ad7288d641899248a228485caacbb0ab99a06919de6e10a9b8ee96a0620b2499c4444953091752f462b94d899a86c925d0f46d4e12d81a6cbb4cc96a6aa0c6e3ea3)))) (k 6 14 0x28d4d6496ab716264c4410a61edea5d35929aa5288929a0a2a0b9a6c865b1b1925a8c98ea5b030c92c5095ba5f23))
(br 155
(br 146 (br 144 (k 4 5 0x25b112f59516a9699359) (br 160 (k 4 8 0x24eac9925ca530b54d23) (br 136 (k 7 14 0x16d674d57b1cc9aaf6a317b4495a9aabc66c9cbb09bc5983bd89b5d8599756ecd653aacbb1629b8a8b34554d858c91accdadc0cadd4c2d4ab518ab20cb554eb2324b558858a5aab2359b3316245eb21448d66a5e4cd8f49ca3ded6b42ee62acb5568972d5332c5675653743) (br 100 (k 5 9 0x1229eca481252b15848197126d3d58613591032bd1f2c6529ed452d) (br 132 (k 6 15 0x2f53d2aeb5a869791e5196e044478f65f47942946895e4b9b988d4751f2f53640d534ce7a56ac5611612244aa6d3d4b8955a90b26d5350e1e9115e1ecee475298f8972360671) (k 5 8 0x2ac792d487897234b581a3eb121e07b3d5749d818ab5ea3eb9)))))) (k 6 12 0x475414f5354a52d193155342f485d061294a6a96a3b2f2b445d492b6964d94b2ed27858c92c4cd99c4521))
(br 143
(br 145 (k 6 13 0xa0c952d29a496831d0caa5cb723a752f65e12f2bca385ab65dd1533928add5c56d2e8709286a8a124265ed90a32ec5c993034264b29) (br 150 (k 6 14 0x12f3645195a5b889524b50992c4bd4bae427d2e27cb559912c936636534cfa98b933e96534b333e672129aa0941534b929b534ce43251b315) (br 160 (k 6 11 0x1ec54b3c57acc46cf629b1b2f94b49c50d6e88a5f3346e2a858afc6d0b2bd66c90bb5161693893d0e96a992111a58c25112429794d9eb263697) (br 165 (k 5 9 0x1295351d25e486671111b9089d5956d4754d88a1240d1b4be2ac9) (br 175 (k 5 11 0x10904d97651c851d426665a55b2ce1642515485274ce3612f09455334f686c9) (k 7 15 0x90ae5513650926a51a5ea19631124e0b749f5e27c6c85aecaf4192f445095bd2725e5267b1b22293d4c9ea5f4310997963034b9272233340d432531bcd84a9628310b56d1b50e5e58a7a972cf9bbe86958990a128ac6d5b0b397c2d03c38519768bccd5317693c2c97c0ee6c9))))))
(br 144 (k 6 13 0xaf8bdadf73a3810d7b4bdceaec595eb32aeb796729cb3879774f0b12f5593269f1b24e324b524cbd8dd6cadd4c27ab357c88abf4f64888d3e5b33) (br 132 (k 6 9 0xb309ba196959a7ac9192afaac51e169fac6a9ace15a44da53fa1c3ccbae60b12b638cbee6775995a2a34356d3723) (br 136 (br 153 (k 4 5 0x5d4b129e336872d286a7c3d5b) (k 6 15 0x12e59d473995eb30b3879774f1172cca719ca79128f28cad55877224ad3d8679670f4b515858b116ab3a1ea3565374309b2b541a1d6c59d594dab75319e4bd3f599154bd6f33d0ba7ab703)) (k 7 14 0x42c526374340c81a6c40d6e2f4cd4f52eb35889b2cd53231675990b2e454c8d33a7c3c5991da18b357858d6c58ace06544b14b4771129e91bb092d4f6e2a882691a912ac8d96e972a562b3206a9a668da9c3baa2b8d0c4aaea51a7a0b51d655292ad624f4b1b884b8f644a46c22c53da8a6e92c924653cb98d91b2be862cd5b2bc8aa928ea1e96d0ca1a9eb3ab70b10a96c6d9341))))))))))
(br 92
(br 108 (br 160 (k 0 0 0x0) (br 143 (k 5 10 0x2d5231aa60c141637d555694b5054b84da4289b551d4156a1054b8fe99b55070d) (br 134 (k 7 12 0x2c4ab1571d48c3a902b54145a95691a0b4d20a5a952938b585cbc4b491558810e44526d6a204a2226b58e8ba2149582b044b4515351722f234ba1e106914e4c14860a4844da8d0544d6ad520645886a5ab6858b14b5054d8539746b4143aac506b7) (k 6 13 0x23c8325e470a3b39054795f545434ce6e6711d5ad1c60c5c6095c2d5056aa5e51e366f23a8aa462367f82906770d53060a2ed0621f1b55a9c20a98cb47d47582455215454697)))) (br 100 (br 134 (br 129 (k 5 9 0x4ba8d5f095a3f3951c2d271095889b9cadc505321dd2b5ba4f2f10248a82d5) (k 7 13 0x90b54b74bc28c6ba1851d0d4f5396625e265b0a32de164956228d134e90b2c49db29a458933a0a5298a4216e8b1167f1aa971254b89ea3a489fa5c8b12f4b49f3a22aa349cb522a97c7894a2a97a9aa349cb7216d5c09152c50bb988aa7a85b56ca772162d2c696a2dd0ca6a5e8ba594316cb70b68b998a4a429cadcd52cf25938a5a470b49d771f)) (k 7 14 0x4ca9b2f1238ea5aa6c942e8a72c63a4e88e89129d3b25a8a6c4ba5a8fa0612d92a1e978d8ee538a76ad7c1de2a4ba3e4e96247d4e47c9729c5625ca71c88da5d0f238aa47c9729ce3431398ea429781f51d2752e5dd5c4749d4b9776f4ce4a29dab0b)) (k 6 12 0x5ed0b90ad4a7045ad67f18c711165da6c8aded4398c144b52551d4e4d62a90c3c5d92b40c96aaab4a430b29a289328bc8d2e1064ba9cbb47e0a4b5038783f9131f23e81aec49e3e81c2d6b0d)))
(br 108
(k 0 0 0x0)
(br 134
(br 83
(br 89 (br 103 (k 3 4 0x223052ad0f) (br 106 (k 4 7 0xfe9395ec923e1acfe57c1485a5c426570f) (k 6 15 0x3055244c150f2ac9589635a1615f0b1fc379f4a90fa972169f0b69560860a2483234f69e87112f13225594f5210d70525532444230fd1f216af478774451f10d2724e5b0b70343d6ec9))) (k 5 9 0x44922549330519a87a0c26485ac5093059aab2342460a90a12d5))
(br 77 (k 6 13 0x991124444ae4f1f1dcfeb790b48d2e25c5b2de7e0ea82add138184bade1ec915646a1ecf0ab20d0943c992a4bb28d9ead) (br 89 (br 103 (k 6 11 0x57a0650e4f052ae22a948466c243f8b64592d22254c15239391140c8e414ae22d033b90349d37a3a1eb1) (br 106 (k 5 9 0x87c9cb70c11ac2b3f93d44d212bcf695c7c60a4284c5415ec9266425c6230b) (br 100 (k 7 15 0x92cb4459dd392bd1f0ab8a9272bd1f40e16308af15c773587747d0358b040fe692bd1f1dd1e7b242899278f8938a7292ac8f8587b2ac8f58c4448495859215653d44d05255122bcd6991163da564ba0611b29282909d61622c7b42e2a21695a447b43c7f20c7121e2f9069523c85a5c88a1e818ee8b588889328b43cd6b7) (k 5 8 0x14325c25e52b74e482a1e42d56c10c14965256aa40de4bac51f828b12a5571115709)))) (br 106 (k 3 4 0x5aa1f0919f11) (k 7 15 0xa94bd21162445065498250d272a4df052570f1394443942d622c4bb42d828493eab1294b47747e869c92b5ad5b12c51aac9196a55a1f4342c8fc9d8249d0b9089987785aac82a5a8fc9c832d62243c8d24e32907114ca12223131dd52cf)))))
(br 103 (k 4 5 0x1250fe2dac5210b52be6f11) (br 106 (k 4 5 0x1833916a64cc46495b2120b11) (br 100 (k 7 15 0x46cab4fd2e8791b27b29388974688f8ae971bc9f4da2447a224952b1ae662a5118da1e2a606a704ab040ece2854b89726c8d47ac44442f68953c9b2c52f2525490cf43593eae28697d253d9fa6615792abd6f0712553daba5d170b) (k 5 9 0xad2528e88d4a95a82b04525252ad8256c84608ba38a7a56aa41033fcdd5a4de0b11)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, false), (97, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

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
    ClosedState 115 238 (0x80040200000000000000000000000000, 0x7ffbe90c800000000000000000000000) := by
  exact (br 128
(br 92
(br 91
(br 131 (k 7 15 0xd52c5051233f8ae8f926a988f18c7999a2c256662b8fe15c7f4cd176b17347e66a7a82929414c8bda7f3348c364cd2314c561d8a0c7d65365175b0cd28cd250d3d6a9594f4a3a09412b66aa9f3317b17828a147d094b5622c5331b090af4755dc993495b4cc96c8e82414f6ab0d9938995ce428d8a6af4af92a3e4dd3d5465b0b) (br 89 (k 7 14 0xa12f52d2640b28535516308d53e8b12ae12274612c532245a11235f20c4294648a66e67710922c5cd3a5ea64ee410f62446110a8b1ab0917a993be144ecb62657a2a4b1162993b8cd174bd20d8445a1227299ab899c8c84d9676265422654120a9bccd25968a9a4339175235957b3d) (br 143 (k 7 14 0x25cb4a9aad88e9890b9183a17d3cad88d9ad2e1f4f76122e3186345c8b3590b0b91548c9710c46455231784b8f66b23ab454d67a78633284189c6356a2e5f11b0f68b42d5a42c2fa7a3c2c6b629f3b2f6b3c6e2a2431b20b3b9894f65e4677) (br 71 (k 7 14 0x8a8f76b0f62d917232ad0b06b68cc320e3655ad648e174f13d8aa1e29a468591b22d6b58d2354d0ba7e2ca992317d4f486177f21642e9f670d9568a642ceeb086cb02b2c54972af23a7d6c117051e55a5ac8b14e9e5344527455916539e8af364bd2088dc55232662b9267b2364c90cef43) (k 7 12 0x4350f0ba0d87723877d3877b285b116731b4ec28d673d8d76b22c455164b93b3da1621621c8c55887152b625ab199a167b3b93b1869dd6d0b2acbe2875b5ac45c2c146464ce2a254f67735cdc858be5ad3b4cc9faa245ad74342d074f)))))
(br 97
(br 75 (k 5 8 0x4844d9563da16a308f4cc9447e4a2fc6c1dcd9112bd4d932d5) (br 59 (k 7 15 0x24c872317c6d146890ada18ce929aa2993766d1f26cab51a371506d56a366a98426cda6a9154c93ca6a6e0ce0c84e3d184abd2d27918b51e49124cab28d122360c8cf4b13d27369131fd1f46c3b0fe9b1e48b65c5ea5a8fcdd278a89522c913da3ca9) (br 55 (k 4 5 0x47d1e5711e4d8d98999d27) (k 7 15 0xa345c45a6e28c7b46c938ba6c53045a2e894ca0c48c7b9c88b54e96309760c2891b5312f71505c5e89c65e3e37a388f84615d7a6c87e2f48e3da2c5ed4c2b8894c47bab87b3f98e6e364bd30a9ecc48dc552393a3ca18a3136d59b8933651f8b97c22c5e977174d8690d63a93655922519153faf451b64934785b3662667))))
(br 106
(br 87
(br 77 (k 5 13 0x3d83dcdc2f41ca7175043dc943dc24368f64b9666f1663d8da990ea48932568da27ad493) (k 7 14 0xb620c7f3d8778597645c3490b279dcd73709713d679e90b5690b3b93d16d61a1a3c5d899a84ad2448f264f62d4da2b53d91a2b1309da16ad9dee647885a767709c4f0ef7b59d175695bb0c7c4bac2264a32844c8de9525e7a2148328c8f25c7f3bacc4b87ba584c9227b0aed648cb5ad95b5ecb65ed3344d235d893c961707))
(br 75 (k 7 13 0x46c1ec8b2ed0b4190b2ecbe2847735cdc3b93750e2e2f61221d1637a6c408d2318de3d8a14ca3c408f649912276929ec935689d97b0945c6f588a31ac8f4153222e4c9dc1d5090949422a9a909bd371f1272eaa8896ae4947fc6af60de849fed24891f214bd369b2142416628f8fc4ca139190c1c8290e4257a1f4449b532b3) (br 71 (k 6 15 0x174ea4485a9342a8f45d2b4f2368fe4890a1d4991bd169b0ee3650544d1f1a484af4ae44d1f19c773187719cde4990ea315a4990e4a932bb12a4297ab3) (br 59 (k 6 8 0x42c632165706d4c8be5aa6c85a9e1d46b4da1c2d5424d91b2254622c8926cfeb3216459368390e448f693) (br 55 (k 4 6 0x26cbb24c4193707146b313626e0e2f56687) (br 51 (k 5 9 0x830ec6b17d1f07e3d90a114992d44f0be8b43a6c4d932bb1063593693) (br 47 (k 5 7 0x16657137071371705346d5b4d89b83851a14bd2856687) (br 43 (k 5 10 0x10b0ed1f1ec42a6cbb24c4dacc2d44f22d36598b3508b35192241d2687) (k 7 15 0x2ccbb0851ed36599270717616a2705c7b4dc5c41d422145b1fc6d264b516636a2d3648844a0c5a9169b16244acd46364995d89b1ad26871425e9321b49922cb51663690922e2a429fd3626cad23e995d821c1c9b08983a1c6b4991c1327b0fd3626d661368fc5d460870726d2610a44cecbd28441d1b3f96244a6c285362256641a8c4d8b66caec41a4d0e4f)))))))))
(br 88
(br 87 (k 6 10 0x8f936bd4b489a3e9d0999b84ed0d36272abac317266268fa8c106851ec96a666e20e3e265372513f9987b0ec832ec9b8b8a30fc85929355061250d1f2853307) (br 67 (k 6 14 0x2cd4f09d9ca64418be265734d842e6f395cd662648b2ce26a30851ec9959a9e89c6c4248b50939989662f4931a909baac2929672cca14c866a84ce24a4ccb4f64c4b32850b07) (br 59 (k 7 12 0x92a362995a2549d24d33150a62e8ce4cd74299333910b15d4655926cd214428369223fd0d5a265461ec6b22cab156518f69b0f642d6c59c8d0b92925425172663622e416f2208dc8493428a0a5590a7924b3f44e0e97) (br 55 (k 5 8 0x14c9b2cc2ad0a49c1c3587617aad28d3646e2623e96a6c53838852656697) (br 51 (k 6 9 0x5da2a66c845daba66de44962a26cab9c8536690a5dcdc5b0812148a45c4f2990744d322652524a56c851697) (k 7 13 0xab2cc4d96629c1c4d90629c5c83a6e12e3e8991f44cd6115365984c9b4691ec6b45a5c3f91625d3226cf60d2329fc53174858389b47c348cb075691c41e4214d460dc41a6456a2c838f61994cfe4f0b326c97518f64291347c9b1ad5a25c4ba6c6b47cb3928419023c90a8b26ca30a67b136b5ab6284933d976429fe0e571162990a114530da3fa1490a2c1ba8d2e5f))))))
(br 76 (br 85 (k 6 14 0x1f4ad2cc4d9661a4a124d1e41d5e2b4438902531341521349fc979687f508a357ddc4507d1b55e1470726cb396a774126e28e0e899670b) (k 7 14 0x11f41c448da9b2cc9728c26d5b52c979c8975683f91e50a6d4b838978dddc4a5255dcd2451364986b4b86b46c9b2cc93478b323c45c1d1b4389b2cc43a3c4224c671229722d4c8493949456a4b794269a2852de290724325dc9394b75a4e7424872a49539c49072b66a496530b)) (br 73 (k 6 11 0x4943bd0c2e89e95b41284af29b2d4085ad943322e8dd060b0720e44a6c4788f5690726c41a1c4e8fe8fa994619d4323c45aef0728cae23c51c1e16bd) (br 94 (br 133 (k 5 8 0x11f2428f08b4951f0720f1b11b999071f49792899a4b074591f84a8c4b95ead) (br 169 (k 6 9 0x12521d368f46c4953654a144d91626d1ead084a6c8b2450e4788f83acc1fe0e8b90745cde3647f4387f1ad2e42417d169d9fc9721caea3) (k 7 12 0x26ca341c1f546568ad28d2e53c3aa362d9f51e12e8b8cf1b0eea788b4d89732a8c22d2547845a74d951c1c89a0a1bc531f546adc49a4568429b3072b4d259c7d1169e53cc210a51c1cad45842c1c26cfe6c8d6a30d2558fead8ba1216b519664392e8b28642a0f17424af65))) (k 6 12 0x28e1492daec1d2528689857d0573284a0cb60e23d078d8a0cb5734ed5a810798d95a0d24bab4a39689b2ce7650d2557ca499aea5691351853cd299cb446d2796d044563d815cc348f6a0abe0f05))))))))
(br 89
(br 84
(br 88 (k 7 13 0x1070f622a124c91a5711c10b074f44aa6d16229328711145a125f24ea388e8388520e4da8c99439bc2148d4386e849324e9dc2d68b265098384ccb67a0a3668e648ae234a2c993badc4c9224243b2654697) (k 7 15 0x4d8d644c448525c235128f0a325529335135951a2b4a311acd115754f6829a8854d4ea28c47a0e56b349696b138889143ca30a3a1ac6a9ab7412228b10d2b622b582b3c2548796b1328c9696b3d67a64244505095351a94b344ca8cee444a35d495222cd8389907d424d2cd5691f444ad13b45a8211675276667713a56a660a10a96a65294c44cc167ab7))
(br 88
(br 132
(br 131 (k 5 8 0x246b29dc56a142eefa9e95a25d9aa115a66c7cc0885b58d526976bd) (k 7 14 0x4ba34bd04d8d697a1a8ca292343d2947d2724e97a184bd0eaead14644b0a9e93610aa13d92a3896d5753d2f53210a3f92e8d10a8f9e42ec791eeb29aa855b252ce336ae65e8e2464e156ad1c4852652e4f48926c429464cdcd0f1b282694516454186b1abeaba1468927d9a2655a0f57ad503fa34ee10a4f9dc8d25d9a3370a11a508b41b2763f142cf12e4592299568772867ab7))
(br 76
(br 72 (k 5 9 0x2349d1545d1d45b90e4b9642c8a4350ee0fc774b83f1dd6ead) (br 77 (k 6 11 0xe6938f65741c1cc711ecae3f0f63c91c23946368f28717a4387e2d9bc458f61b4a13c90e519dc1dc7121cf29f) (k 7 15 0x950de5b92a2346d224593b895235422dd1415b274fa6e838ee16d0f5756e2d0ee2d981879044f8d61e4951ac83569122b8ad22457378bd838284f239a7cee0d64192aad5b82246e36946908f37f1259091d2e690e6238732253e3796e0da732152e550a31557a21ebd4286b214694a82a92b3948c894685925434a24da87)))
(br 69 (br 75 (k 5 9 0x4a541569aa5b8dca2a5a8a9b48396f2101fab4b73568b5d) (k 7 13 0x9e93656957370d3670d52b4af4711c15acd1f83f8a956770378f69d349562271513cbb4d9230704cdab42e6eb3ce5461dc852847128c51a6e2211a3992a712468594c85216b2a8e0e17aa121aa3255aa8710a22443a6c956a85751c86a1691a1d4624ea1a1691a5a42dad2583b3c248850e24690acd5193a4a8399dd2d4443f16d222747941c91254d2b7)) (br 146 (br 34 (k 6 15 0x2826a8e28393620c912155a9e8ad24da46a9369e96483e246a95a42a0e23a7ad4a244f5aa41e829aa633911216a622e8b24f56e084bb56d645055a2b4894f50b29) (br 27 (k 6 10 0x10e690b6446d244772d48ad41cd528eb2892768f97a96ce443956792225ea3f290ad41cd528c954b873154fe6790e6f) (br 20 (k 5 10 0x1115042c95b59124b88cd24712dcb522eeb2890ea5585a790cd2eeae23b0ea3a6e4b96f29) (br 13 (k 6 10 0xf3072fe4492a971468726a10a48a1cd213b39244b21a459146b241c55a84512229ccb51225cab21cf225c872228fade5253) (k 7 15 0x12715c772ce2b9fca1afe4aa5c51a1c9cab23cc1c4890e428b399abad04a0b55359c82c92a56dac69136b092b552eeb224685dc5115f42a99a48e24446d3b911ba94e410aaa5dd651225c7f1d44690a8712eab3c91b435112f51f9494c505359c86933455245a94e51223e51236520d))))) (k 7 14 0x6ac9c5713e469dc2b9fc4e47f5690a519aa971469c9aa872fab38eb0707b238ae15c913f8be15c3548e8f8af2708e8f939214753360e7f37828d1b29a7cee0ee83a8c952ac429224dd466a94d0e274a32846921c9f2541fcf6858b615a456e444a33551b20e379fc48adc520ae93a0e6f1dc5f244244a6870f64393e3fadc6e122ad2151b41c2f90a41b5427c6d6aa1c43adc8b33)))))
(br 76
(br 106
(br 67 (k 6 12 0x1611dd0726c2f4aab6a8b3d0b24a9366d06d23616158964d90c3ba0e4da7a3695c7d2268aa7a1fa0e4d8d242aec399aca4a7a3e8b51cc7d1b4975e94289) (br 75 (k 4 8 0x1b4358f21d4821e613214f4aec14a3) (k 7 15 0x16b0707b4d8fa3995c9092b2717a470470fce62b81f86e7d214d6318411455c4699ba0f130ae5dc146b3d85751abc5e90a0d7070dcb38e63a8fa5711d5e6f0575186f1b4631ec853585a9ecc216b130e69ca2b21679dc4d90f2088b43e269e9815251f828773c92a8f0951e48f0de4e4147928cae2387326cee9f)))
(br 90 (k 6 10 0x47d111464aabc57a2250a1c9115910455244c22453a5da7c1645a4451b2429ad648211acf11a612a8a38485348af488922ab) (br 80 (k 5 9 0xe626d9e4cd3e4b9e44f96e679762dcaf25cd72144c2de42898711cc97438871dc9751af495) (br 94 (br 130 (k 4 6 0x1a43491aa99ac4392e83aec349229d) (k 7 15 0x2ec8942c4554c112568e3535de428597742e26518f420a262e8d654d0b25c9f518a4878891f4a6a2a419091b0b21a5123ea1eb243c184694491b41c82388fb212786d27291c84d620e4121e4f1ae2648c9f51a341f64a89921444d6484ba41c7751944c089f42d5328cf46cc3d2ec9790a2615c3d51a7a26687c4cbca53213533d28ee32d)) (br 87 (k 4 10 0x67a3499df52d44d3d504951ad05) (k 7 15 0x122259164d9e5211ad1319e4f8cf27ece1dd4355d3749e1e06bac92a695b9162dc8b11d24378bb4aa26828ee216ab4b88499e4a9a56f3b10534cb496a528992aa0a0b1f0695b9156789b4f82a8286d24505b384689c445b8ae3597647c911b5112ed9e3f))))))
(br 72 (k 7 14 0x494469847d22c298fa45a4a4954d83a7aab146cf21211c82a5c5f212cf23d562428d445055bab4348cf56a5420e2ec447b6689f828ea20eb7469569d13e5b8eaa119a08b5913e22a2529928b72b494c94c21a4894583096492a2225d0a893e8a384af42f63626d5944c792246188a0e2ad5ab5) (br 60 (k 6 13 0x9723c46a224292a51936cf1ec7521c4e87d56a7c1f48556aac4f90e5b94633c4d8b242a1c4388792a66b71129f6a8298c25ab54eaa1) (br 56 (k 6 9 0x6a97b331f48b09b299252f4fa10ebd45a82692669296ab2a9aa0ce5091115aa124599a10f33494b5425aa15e9d10e34a6cad5e8ad2548297a30a74d54253e89) (br 52 (k 7 10 0x871219288f0feab356661568d0f612ad2669286f1dc976aa744384ab551a235054fb3410e8f9282392e4e95e8f83847a74976a93324a94a67214155abd19e4f96e3a89714c7d4cd130be15c633b90e4ba8c438fa99946b75e89b2725191f6690e4ac9423a0e938be4350e5bccdaaa1) (br 68 (br 85 (k 5 14 0x82c4425c6b3ea121b882258e643af49d254a11053e896ad) (k 7 15 0x88a8c4146b46a222e946ad26c95284478fa3aa0acd24e238ae3b8cd28c9b478851dcde3a92e13628cb2a12550ed511e10ed54aa221f4af4e942445054255a9f12e21c45b364a07f4b942cd26c4b91e8741421e665a917136a88f26645c146b11e24c4e2226c9d25c1d44f4d90e57a3e0e1044b21c4b9f4ba22d33495094281ac413ec845d0fa4589713414898d6829cd5abd)) (k 7 15 0x10a4db5445d35351163096b1107f22cbb9987d3364a5a93a30af47509b6a8ea1d57a191aa518d535a26668a41851a268b722d3a235332ad9a1857a5a9642f4753566622cb20fa4692a2c916d51d683490a3568ea11aa32b57b09)))))))))
(br 77
(br 86
(br 90 (k 4 6 0x2ac91284a924650879254f69920a5595307) (br 97 (k 6 13 0x998a976309026d1023c97c30889c5c9e7b24e2783ca534344d4f55cabc7c938b86d1848109ea9244eecf1163b87f43c8b4c8673c9228f0fe458be499529f) (br 93 (k 6 11 0x17722f650ae21d4c8d1bcaf11e29aae47d138b91793889c5d7b83b3c46a0a2ea5c9ea264a916425023c87d47c8f4cb5483a2e4987e0a7174241fc83235428fa659e338de11a6f22c3fc252eb1) (br 78 (k 0 0 0x0) (br 88 (k 6 13 0x454730e68a9b443052848de45a5c90a729481de9e83de44b8f27123e86c84de0923486d3ca5317299594a64a4d436e0450dac37852794a6124543c9ad8b08d1f0daa14cb3c3f8869f) (k 7 14 0x6053f0a6950d73d22e92c8413a0ea34142b2a1245292a62e47d3313084a852d092508be25c8d458d92648a38d2c2233711697593587125a8111a968fa4563e99156468529107d4ccd2a48409361233d32a1908509b45f29ecf09cbe84c9fca9509170719e36c5c54942978981bc7d678ee8124434aa43ea1245b64425026c9fd464a445d9e4993ea912990a0491a2a83a660abd))))))
(br 93
(k 6 12 0x389027f24c9717b22e0e4bb3c9f10745cb51f4fe33cae2c4ce5793e9908da4a899a57a46932498f24fa3c85)
(br 90 (k 6 12 0x8b9fd3b1dd111d48f0f644907225aa8724c21cd59ea5a990a9424be448b136af48897a4c899444da9f) (br 87 (k 4 6 0x3691a992b2a4932d514684b64a9) (br 84 (k 3 4 0x8f44513087458faa3) (br 108 (k 0 0 0x0) (br 85 (k 2 3 0x47af485) (br 94 (br 81 (k 6 13 0x33619a467f2663fa1c4dd4f44d0e495092b9151163e9064f27241e2a7f8bb3ca583891a14cc4551ae72a48b28497c2f8ae3391e3b9b43ea1297) (k 7 15 0x1fc7724497242455255ad132251652d392262e27e661a4fad529288809cfe4ec1d2527d1b0fa30a2292b3e72710838ee6925ccf15c9f459214e6122135346e4a9ea261dd0e8f139454fe061348fa7f4482110e35a1f5523c454aa8485a3e8771e9fc3f9859e0d67f368e699)) (k 5 10 0x88a0e15c81388f66d1164d1172d4344ca4a86b544e54b455468d)))))))))
(br 74
(br 80 (k 6 10 0x33c8f46aec9f2dc2bd9e55a644cad4424b5839174950927284ad56e4292d1b48d4cac4358968583ea7b390fb495b99a45962d5) (br 131 (k 5 10 0x11e55892984996792ebb0992350b67abc2048d2c6122bd3245adccd132b5) (br 137 (k 6 15 0x4f8fecbb0caf132b51aa45b340fe7747caf61a9e30cb12ee664596b370309dca96199a5d963570af6196a66d1c6789f5a99a671764f8bb57c5c97) (br 143 (k 7 15 0x11706b8b8c24c916b719e52cd685abca993eb38b727c362bc8323c5f1ee962dd17c58af28c9f17c962dc1b8d8679dc6327e162dc8f45b0c41986498fe106499a56e5792e152b722c972f86189c4f22d1ebb11a2bd3282ad41e50940912548a325c91224969128127e52cd) (br 71 (k 7 14 0x96a04a916e33b0ea3aae9936455d471788bb197719c9751e9a4ed0cd1899364a64180c93b1b5ac6caac8ba1e5c34926429b257e2c5ba8e4b8678bd4d58c9da1dfc549326c867a0b7915e6cd356327687670c31a5322695240aca20526429b257d6c4ca5a0d239a64f2429b2354ab488022a95337) (k 7 14 0x13f27e6792e8ade4a5a7645d8c5b98666d349d21e96a2a0ce8322e96a4e91a1e2c62b43238679dc85364af24687a2b43298b13548d98838b4a812828d354b1868d52c455cee9da5a429b30d11cbe16e559464b9dc4ccb4853645b9aa4cabcd737))))))
(br 71
(br 86
(br 137
(br 75 (k 4 9 0xbd2848b1ec8d264cf2bccd) (br 131 (k 4 8 0x45af499354af2d4cd187b3b1e3b8c6cf) (br 43 (k 5 14 0xfe5193a308d2222993c87922d0248b0c22d869f0d63dabc2647961aec6193ecd0eecf) (k 7 14 0xcf334668fe27b0c5787f13caf61d9c53d33db933cfa7e57e9c4589e47d0f4fa7e6787b6ad6b2ad0b22cee2acbd264a7cd43b954a90393927f110489dc9f18d862ed334d0b8bb296cfb26c3a1ec353c88ad44f37169036edcd68d9163d9dd8627d9a5a577570912bc368f68ab0ccd0fe9fb3cef4703ba046f112691e491618358f2c3468578d288b0c6f4c8c32d4cd558859776714bb38ec6361d476793e67))))
(br 131
(k 7 15 0x176cf244732bc5b8ba5597a6acf4216b733d594c83e95e890de693645791699284915e850b645a882996ac842b2994f56e2455667911264ab5a9e4448f2214932f5524c922244992dce63495f0511b2ad0b22d7a5aa8c2de0a225096a956cd)
(br 143
(br 102 (k 4 8 0xadb3c93112c32dc94a22408ba35c6c27aec8b) (br 81 (k 4 7 0x9f85af43bb0cb517a61c6c8b) (br 130 (k 4 6 0xc32dc6196e7b16e5ec6c6196e8b09ebb) (br 60 (k 4 10 0x45d7d6915313c8b1dc896192e1dd9e30d3f4b) (k 6 15 0x57926bd17acf26e15e8e2049122cee93b0c17a4f99e892849120499a68a6af6e2b2a6a204912dc4c92240c6e5252cbb42dab21)))))
(br 155 (k 7 14 0x2164b9163dadccf142429b2bb30c5d9111dd862f4ab21a85a5a93a2ac3186cf35d2c284af4b4d910532278ba5e8d96acf44252522c7d5e95e15e89216691e49161a8c5ad4b1b28b2edaa595299ca4b211aa5585588a5222c22c8994a7d52cd) (br 173 (k 7 13 0x30d3f33c5e9ab3d161215354f56e679867913255c916199e5e57a444935ac1452c85424d22e9026ab343348bab8d9123bb90a9acf487c85053356e30ccd17b8da6687a175769cbde1cce2ac3f2dccf2eccd4b8b2c6c8b42e8f4f) (br 179 (k 6 12 0x16b55d4b1564fc6d0f19f0b15667986669dc92aae31635c8d3145636b1aa62af2385adc535158dac685a6267d1c93a7e91867c9d3fb58a3bd8a3146c32f4cd8d9ab6fc5733e9743) (br 191 (k 6 13 0x42d0f11bb8a8b5761c87a16b751c8da8e9713343d2751d7b54c9fb587717b275ec9fa591649d56115792763743) (br 197 (k 5 11 0x10b122364f266a0ab70bb8da169712e85d1c1e46b335055b855adeee33a8e4fd5393aaf43) (br 203 (k 6 10 0x5591685adc972d645976858b755e1ba312ea394c42d6e83045cd8a9c14a3336362aef6b58791026ab35053d96b5ed1743) (k 7 15 0x10b21e6b06b8da9685917570cf455318da1eb189faed6b2ac8b27ea99166b14e462ec8b2ae6648616b70763599a46d0f4cd0bab97bc399c52e46a98cd2ee3685a5c6bd798dac699a174728e93aee24ea38bcbc99a452ee4ba8f4d27636458ab22dc72629f99e99c9c9fa469399f772e2a9d1ed655c9751c55d026ab34ab92ea3bd88accd2346c9f99f2725cc192699a8a67d5e9743))))))))))
(br 91 (k 5 8 0x2657a6a96b211aa228d240a224c9e43b95b46d0b2ae9e264b54d5092160e87) (br 87 (k 3 5 0x40b34d5264b5) (br 93 (k 5 14 0x6915d334257742e0e5aaf5412349aa7a3cc941a57a5a8aa3ca6466b0b11) (br 85 (k 4 7 0x5191a8593f092164fc94859128b) (br 84 (k 4 6 0xa327d160d6698496abd) (br 102 (k 4 5 0x13d8dc2484a3f250d2169258493e8b) (k 6 15 0x1329f05334925264d68993e16a734990ebd0b5424848348e21fa2cbe43ce51525d7aa3083946a79134b47cd227a51c1d1b84a4a4c9228990e21a872456acf))))))))
(br 68
(br 86 (br 131 (k 6 15 0x509222659e5aaac8322ca333409655a64319acfe3d9264590666854b3cbe234731eca922c9333aec3647f56cab0d6559aa6922e84a4a50a457a66a5c408d28297a469261426b41532af) (br 137 (k 7 14 0x2c4a38ee46c7b3f87f8bb0c8b0bd2f8de30cbd3baac1fcce378671fe2ebb1171bca25aa16619171464eb0cd245cb530d0214c8330d0b186bb4686b4c86b2ed0b5eabc22cc28a9524159a5790b588a155c2990650dac559174315241c6d7a9f017eba7d22c99243175e95e2ac8b20c5f5d99a97) (br 143 (k 7 15 0x5da0ca324c7f14b4157a6699e97236a1946204d5669625e8f69f2bc5d926518fe2f53e578bc50ccd2c4bd4f88daf4b11e5053352e24c9746d9e5791c3352e25c991ed165198620a6a97c829aacd30c7b4f8976795e5306ab34a3858cd33c93216c32bc963d9167704eaec58c85053352e3d926618c35191622cc328cee46c9728cfe2f52d414bb6055e6b) (br 167 (k 4 6 0x25ccf29686b5e28c61c35061dcd737) (k 7 15 0xc319a9f33c4ee0a51abc67a5c33e1ad7ace48e622d542246e3e75674c7462aeb6336863346695ea11473113e61c350622cab1ec42d3e458ce3d9766792e57a0c8e28cbb19ccf17666a5caf186579465a99a772989f50c7b28c672eccf25c4b99e772fcdc6795e4b8c328c8b19c7719a5da5c8897a4cabe6e6b))))) (k 6 12 0x33cab0da8691a1344ca4b2d4342fa359eb11764faa428d62444ea439264f52d4cad42ca45ce525215624fb3445c42a2d9a4c96ad51064b92627c976a84f906359a48713e439f532bd))
(br 65
(br 86
(br 131
(br 103 (k 4 5 0x8d264899174caec933023ca16a3) (k 6 15 0x5f56c3b4951b42d2e45af4b5132469262c4cd4baec12f211e44cc14b1336361631b3d87b06c3b0866bad933459174cc8b1545f1cccd5d8508fa8fa64bd85adc5e8f63f96aa311a4997aaf))
(br 137
(k 6 11 0xc3077309623f8ae8ba7cbb09f30cb59ba2e33abc1ac7b519865d8c32b8bb28c6d5dc518ec50932519864f18cce3bb3c45a2e97)
(br 143
(k 7 13 0x20ab71fcaf10c50ca3579b4414b15b9462dca32c53e7b0d6338f65da36634552f56e51c54cb905948c61168bc85055b9211e4b1415762c4912a59a9724e35aae1175dd5d930ac4b0be509ee9630caf2de16334b79da8645d46cf)
(br 167
(k 6 11 0xff3b33d632775b0b75aea6bb1ad3326b4b42cbba2e3385f5b91b52e7e1fe2a2f48b4ec7f4b99f43)
(br 173 (k 7 15 0x25c364b15b9866792e579ec578ac4b8792c4f63b2369fd2c5bece87aae93cec5792e6b12e8b1154f8b12dccf25cc32bcf613a7b15a962dcaf30cd62dc66a5d1663c4856e3dad7534cd4b5d9392b29cc9486ca61737) (br 179 (k 6 12 0x16b2623d99e8aac6af91593ced4b28aa5a5abba4e9fc2c33c98a5a94dbd5749e7630cb73584994682a2acf27d6fa59311b45a9473f4547f8d91743) (br 185 (k 6 11 0x1ac33d0da9aed631865793f4b19e33cfe5dceca6c2c5b8b76bcd64cd6f24c9733d451ae964dd1749e760f64badc4baf451ad63743) (br 197 (k 6 11 0x1a571e38fe471179da3645e5c1ad6e678fe5f08d679464598633845af4bb3352e22c2ecf445ac4cd5b87f0fea5a5d3f1ed0b4f8cd28d5f37) (br 203 (k 5 8 0x13342c99a17791769dcc493a2e1ba5216e7bb585f4549745866adca325e3743) (br 209 (k 5 9 0x11630e364704bc6c963dad6459dc57851b3e9633cf645a6649d6b52d335d8cf355255361737) (br 155 (k 6 10 0x142b728caf19e2b8af35a674b14b54d9e27cb7999ec3f92e8b0863f95367cec45a2e2af274d6a625ccfa5a66bb27e99a9a19f0d94a4b0b) (k 6 15 0x16e4b89755d174fe9645cb71789fa2f4b2392c2faa61b04b9de36178ec5b99e7b1ac8b36e33eae93a2f3b22ebb93f33e4f6b))))))))))))
(br 131 (k 6 12 0xa90b5438d239ac4cd0b551ad6cf14b1e4b5678ee8b03fa6485a8c4cb557a54a5c4c9263191756d13678b14baec42d625a9aaaf25a165354250e1ae423c92d5891b1dd46b7) (br 158 (k 5 10 0x4e557534d7c94531325b9dc914b42bcd6244a93c85f2bd2d588bd2a59b430af6aa3713) (br 59 (k 5 10 0x2f4cf21c8b24ca319eb52a42d62251abc23562518f2b7) (br 194 (k 5 7 0x28cade552d244a690a4c8852664a2dcb56aa374f) (k 6 15 0x2ec67add1b50c2231f9d97685a9663d3fada364ed4b46e5a4889f2d4af2de8625d178988712ead916cf27cb52ecb7a784463f3b2ed0b56c5dad6b1ab699d3d1b0f266d0ca1cb49144f2e53))))))
(br 131
(br 62
(br 86 (br 47 (k 4 6 0x33ccd2ec90a0a668f2b71762de6e3395697) (br 59 (k 5 8 0x578f2cf2acb5069144cf3c87b46cc6414859fadccd) (br 29 (k 4 7 0x12113ccd1e42a48b5d8cd22e269f8f26b) (br 23 (k 4 7 0x9322ca32ac6f0da7f116498feb7) (k 7 15 0x4145b8ce3792e57c84cd1e4156975e9024c8bb6a926378bd57848abca32ac936793d26a8fa5b214156e3559a6b126398ce378fe4b95e5585195e4996f1716f7b18d530855b99b3f3585c4b8e645946499563799a5a8932ac7f25d6e355412350b5788d2ac9328d9e23))))) (k 6 14 0x25d1324243843b54993cadc5b8f643a9645a26cf0369a48d12f0b5ea8c5b9164baa45e99e42932ab132469aa54956af03fa8c971c57a1a4796ab34235135e9b23c99abb17a1e5aab5))
(br 59
(br 80 (br 90 (k 3 6 0x5ba1c8b44caf15ea3) (k 7 15 0x2b52d1b4d658a26af21c8b24c9686a9e4b15692545c614e9212c51ab725c5189e308634b926678a35b8458b24ca12972accf2dc962dc932a88b2a485a8d0e28d22bd084a14711ec875895256916a6887535465e8bd4b9aacd)) (k 6 14 0xaf0cf57916265091844b1548b2bd6e22ca3244a9668cd2dc8bce9ac1ac8b1ecab5b99e2dccf499463352e1ac7b28d5f4316e5a8b724d9e55cc433f02334a3318f31f))
(br 80
(br 47
(br 75 (k 4 7 0x66ac4a92b458aec45af45e9b2d5) (br 91 (k 4 6 0x5310e3c98455c248dad42c4bdbd92346d5717) (k 6 15 0x5eb3c12d4f46d45b3d62499520c64999e91b56cda968b42d7a5aa8c08b67c5d3f588a35eaac22d9e5592624d7abb0673557a5a85e99a6ca2d172a50946cb551840a2d3f1ed5687)))
(br 41 (k 6 14 0x6686a4c8a2871958ba4a8497a6a87f205329719a43a3685b3cb50cd3f93f45cbd2652ebb21245d765a99eaf0cea69765e99eab17aa7a3ea193350e7e6552d278ab8b8c6b7) (br 23 (k 5 9 0xcf2ac872bcb7156459464990e33cbb5787f1ec931e4b1156872bd6e6b) (br 17 (k 6 14 0x21c579fc671623ca4c9722c498f2459765587e2b890a5a58adc8b28cab3f92e24c5719c9722ce619ea3354ab25d9a25a85ab68dadcab4386ac5c4f4fd5e6b) (br 11 (k 7 15 0x54d7b48d391562f4ab1cd761cc915b8b1354852455e43c5c2acbb2dc878bd3c5dd042c4a35b922668ce5790f331765586d13d6221d7b090b7335aa24c972ed7a61031ab4ab5b9761fca32ed7a9915eb5) (br 53 (k 7 14 0x458ae33922bd0cf45ac499099214fe2b8ce3d8e6bb117185091a473244feab24c1cc4b588c63a9321d57a49a5c4b99e55a1c09956c5c87678b1494d54cc614259aaf21204ca127f25d7a6ac84a32c4d2234af2a95b4b50b46cab43899184a925ce6b7) (k 6 12 0x2dc55a1c912bccd0e6579222bcb7654ab439334259b5b15e5d9165587b46cbb2ac43a2eb7a30d5264b52f4ab438ad4b4bd588f266dcc5797a66d0c5a90e5792f13)))))))
(br 47 (k 6 9 0x2f43f8f2ab21234976b112e6ab34b50ab5e9bc99a4a46cab8b858c6cbb2ae125aadc1bcb5519562d4bd49976cf) (br 29 (k 5 9 0x2dc54aecab19c6f126cf25caf12e3999a24d9e1a4cd5b91345cbb4fd5e6b) (br 23 (k 5 8 0x499fc8b334458f24caaca316266922b71224291aaf) (br 17 (br 87 (k 3 4 0x504d542c8d) (k 6 15 0x2425888ba7e6b2139d47ca9cc543398a918c8b2a8b125adc4b9465596ebd2d4234d64995651b3c22d2e51952cd)) (br 11 (k 5 8 0x11715e4bcc45b95f6712e579575b07312c553356e1cccd4b9171237b4fd5e6b) (k 6 15 0x45926b72ecab19c6f04f5b97a66a5c49b3caf042a2c931ed6e5592e338de214a92ac9328d9e25c995e92225cb7354cf6689925cbd28c931fc852455e6b)))))))))
(br 137
(br 86 (br 47 (k 5 10 0xb513ac3102619425a97a58a7cbb0ab8b9863b976cf0d94a4692a4a15e93e5897697) (br 53 (k 6 10 0x2f422ea167b343f9324eb0c8d8febb22c0c251354bd4893a1444943c6f4c8d5264bb4cd42af0b1509172ac7d6691697) (br 29 (k 5 8 0xbb30caf15e50946cf1378ba9e97146459173352e5796a61852e2e85abcab30d9e77) (br 23 (k 4 6 0x27cbb19a5e976af15e5590a48946cf) (k 7 15 0x4fe2e33aeca304e30cae1ee2e9f14251b3c6c84e488ce15abc2ae2e458a14c90d50e9e970ab42c7b4f91622ebd4b8ab2d4c36788bad65aa664c93e5199a335867b1325e8ad5e7713e5897a5a986558a1264916783b9325aaae4f99a619ed5e2bc369fd761f4994b85c48cbb10cfe6795e334bb22c559165dc5d2e23))))) (k 6 10 0x5d96b1117d57534d508b2ac975e95e2648725d9e27c9946c8b28d6a771395ea6aa68af21cb533467af5aa8dcf42f4ab2ecb54c84ce728daf4cd2d54621ccf2d5ab4f))
(br 59
(br 161 (k 7 12 0x2f4b52dc214d52dd62519111c4bd354a366e5c6791a55986458cf30d4b25cf20be3dadcab25c8b9325bb3cc35889d15f5256254a5c9112e8b6687b22cb530d46ad15b5886e358f2a58a32a4bd668cf0f226a5305186a32b612e7645b3425d3749e523c927c0d2d5b1f) (br 167 (k 6 10 0x23e43af4cd17a43a8ca92ac9da66858b128e3eb72d451885b5539536f24e4d55361a4cd3b52e62236b725ca316e3f92e519ac8da0a9da964b22e3ead) (br 173 (k 7 11 0x15e45b3cab2a4bd2d4438f290962b705e9866b13e7a1ac4f908b752c9f33cc325cf22dc972accf30d6242d4b1573366ab42f5a9588f2668b72470b4ec5b8fe3355e3352e6b242829627b16e4ba2d5b1f) (br 179 (k 6 14 0x51c55d5acf0cf569aa92a4f0b58c534cf5694742cb760ccfb9cec1578333c93c2d3b5697b4ed0bc2c8c216b146d4b28ccd68c6b5ceaa3346e3c83592967b023c9174b42d1b0f6a6a4667ced5b1f) (br 185 (k 6 12 0x7f5696e3eac288aaca6dec28cb73fa8e43d7b67cec25cc38899eb0aae51ccf6ad2c4359e3e9430b0c996e3d946ad9d8d615725a763dab696296bd2eecf2d4b78d85796e61b3e171f) (br 191 (k 6 13 0x10b276bdad699a16a5eec85a97a30c63cea4515711a581588f266b5246f471f16e6b1aa92cf4a688e50a6212e67c347d4c77652d3342f4652d3342cd642c7b22ca5a168d9ae3ead) (br 203 (k 6 11 0x11126642ca70d6bc219637911c9dcc429a67a8f3b2aca614c239985a96e5385a8442d1b588f24ed4646d9a22d0b1471b56c7cbdac68fad607628e3ea185a37a3) (k 7 15 0x282d53472510b4ed4b29e1455e76223554fc63c28ec6797a42d6e6b14b4846b336aa31c7c9f94d33e1a2394b5094b9893b42d4b11ca14c579a494d9eac22749999f0d13352e1baf2d64cf22a4b0a2df5ea129731dd92324685a85af296b5a4731d196355c8b16e57a465ed9f6b266c1a8e60d6babaf70b0a13355e5592e45d2cd642ca5a36858f64594c91a661eccfa587f28cb78d9ae3ead))))))))
(br 86 (br 41 (k 6 14 0x22ca33544b9b28294637af47f1ecb52ecc30f6ad85685976b733c1229490aaf1fcb731ace138bb8b9166b) (br 35 (k 6 13 0x27cb12f4c32ec6f176bfa369733cadadc4588c1ed3e5d96e3f92f732974319a12e8b5b866a5c73204b730c31a4d9e378973f95e6b) (br 23 (k 5 7 0x27ca330cbb146cf13eb709322d6e378b728d9e45d5e6b) (br 17 (k 5 8 0x14b414859165dac47912e51aa4d917a5d98622c975b8c32eca36791718d5e6b) (k 7 14 0x972dc9f33c2c4f661926678fe5d92e30c7f45d6c3384e938b133ccd5b8bb4ba2f730fe30eb69d8a352cf649c9745d0c0ce58b352e3d86f17b171f54613c9356c27618990be66a5c735d9162ec8b28ccd30cfe19a5497b5320a6698c5dc5c2892e8b5b85b98d672965dc5d5e6b1454f9275b8fe2f52e1fc975d8932ec7f33c97ad8bb1fcb716e630ffb705731dec6189c4f16f672bc5d8bba5c5cd617))))) (k 6 11 0x35aa3484cd2c48b9164ca125ad55812ec6ca122f4bb358b72bc9f29dcc6696228ee7971465d8bd334a92ed2e4f88b93eb128d6f4f))))))))))))
(br 131
(br 92
(br 108
(br 94 (k 7 13 0x99dc58728e9994c690fe18d9b4791f4b92f49a2c2dc7f23c8fa5d177b09745dac3190e4856e49d6c48666a38fe498af426b6b596c21c919be9eae92199a129b11e3e9474f612b5a2e2de671b17da7a670b) (br 106 (br 75 (k 5 13 0xb7544a1418a63dd2ca38ff6b56c54e8ead87749a2c45a129b07d23e96bb25a97a9f0b) (k 7 12 0x10b0be3b89620cb685a1c4856a37a12454853fa6c15d36184fe8b21614190ad499a266f4248b4da3c459125a95a499094d88aa13311370d14a7d438ad47aec48515416666456548e822168724c9b4156a2b4b12449526e12244a92543b2ee2eaf0add0505484c2485053e9234750548516284ad2a4910ed1b22e2e236a524cad2be12b7)) (br 88 (k 7 13 0x9725a1e4759087521e2a8b0ea175398ea434106f17c512dc770b6be2150e3ac243a9092730d43ccc4a88fa5cb724c7f458530eca32bc57d2ef652cafb5886a3f4b19c8ec4d332bc875d91521c1d8eeb72ee37172868fa82283614e4719691f8e838964a4d0d1f4e92d4861b05) (br 82 (k 7 12 0x14d1f4ad5e48dcf4b28ba4e95a2851fa6c84a0ce4a6aca3e95a9e8b5286433115a4c549a6cb43c94296b12be9314f5910fa56d9539a0c5454c96a2c989be9eae8512427521d6a8485d4b68252d1b2ee2f1d14f2867f4cc3090e5bc6e822889ece5812736140896d864305) (k 6 10 0x7d175394b52108f0d4ea0ea7d14e821f6ba1e47528c9d45a1246c8b50d4b47e2f1d2d69187d1ec530f7174cc8ba5897ad83ea3ea32763705)))))
(br 132
(br 93 (k 6 12 0x1667f214b98b6c7a9223d2645e3f331262cd422c4cd8fc8d4b08b5cd262da1c3249924cab2c66645d7b09e449628bcce96af296918fe97) (br 88 (k 7 13 0x1271b5ed5b2acaf26a9e93d496d2aba42284bd1174b9671f2dc932bc6f8107b256961dd2321d36bda362bc4d9b48fa8d21c08ada1cb72bf2e4d1262f4933f82799a7f3b94756d1f302cbd7c2987a3f89355eb451e4d2e46d7b1ec8b5b9e42f4571bc775987f4d83f645434b8a15b850a627b2ad5f6b09721c9b868879e95aa5) (br 138 (br 68 (k 1 1 0x81) (br 73 (k 4 5 0x4f52f52c99a5455a5ea3) (k 7 15 0x6d23ea314238b22a0ccc5cef65ef3ec3ac6ad93150666282a32553d8d9fcbdad655ab6506362be962f2a24088728e8225662390af649326a9565e90c8e95b26ca09d5926a851c7d492854a585914c57a4d143bdad6ad8a34da965713167d8727b1b3f895bda9627b414c66661))) (k 7 13 0x28297aac97af499296d522e458fea50a507f2dd4a39b28ada4ea20fe5ea669b46d4b9e86ac6d5b17a9b22c25d4a4091d4bd7a2f5aa93268ad9367f2b86a9329ea5e9099a7f3084bcc24bede9c95b2790a669fceb1f0ee5789b354992963e89))))
(br 144
(br 91
(br 88 (k 5 10 0x2661dc934cc2c9294a3b56c999331b08741666929ec8dc5c3b9268b) (k 7 15 0xcfc6c20a15cceb647d1655a971512e9c857c9ccd4e4ea1fe2a47ccd4e515296c999a8aa7275128555cd1b2b45e5ad972953f1c8452185094a519d4ae2bca51e48b2824fd3396a3e7f30c2c26b4185a3e23f3d454974c91b929974fe6623e99d2d1b8b87745a4c2bca147cfa52d3942d51456b223645d6d7349a2e9d))
(br 75
(br 200 (k 5 9 0x14245932bb4543353245a830b0de8b8a14ca4c42cbb4c9928ba249d) (br 44 (br 88 (k 7 15 0x1174f26486d04a0a6b2523f1709aa6525af885ab649a674e1ff2ac184d4b4af24d0e19a96d1ca0d451f8b8af08134cb5561331f82de44385ac188b55a0a2bca147e2e2ec3b20cb347d33c71052ad16416822bca147e2e334ad9292d47cb328533ad0d242d5b3b95345c8b0ec7720d0d4983688a32a654245e3f93) (k 5 8 0x10b1329d0a15da948b8be41a4c968c29e95e3ba2a45526ab)) (br 31 (br 73 (k 5 10 0x771164ca4b5b1329288c458ee3b1169297c3ea0c8dc5c436b61dc761f49945d075f) (br 88 (k 7 14 0x56947a7a3e8b09cc2d1354ebe5e957252728696625b5f8fd040ee6d1543d9766550a3e99236a985da87068fc5c3546708b1dca641a654220c9945e3e23f0b44d1b59a1bc712d47d16a0896d7cbd2ae4a0da328aaa147d3254d8347e2fad11f42d164c50d47e4a2a685c7ca1a083f8ee41a851f4c8bb47e2f93) (k 5 10 0x132132a14343dae68dc7d4a55aec52d771502ea1b2553c8b6a9565ec2c2651f1f5176497a9d))) (k 5 7 0x2ed1f0769321a8f9434123e5989350a644d92d8592d8da272522a52e3f17))))
(br 87
(k 7 13 0x23e8ba747f22f150fa92a2ebb08f286e2c19470b07f8593626e2a254812b51726d76d508726d764491f1f53a0f75b476163f87f45418c8e18a46bb6aa64a5925505764d8f69313f99a2e4ca4a8983b14d175d91226631a3c478ec3f912778588f4fc3b26d6745d26ab115336664dd2d92a2ebd0655f44ea8438b1e86a4b2d29693a7341416f228eb98aa409644ea845dc7d0d3a898a3f1723e50a675ab1)
(br 67
(br 200 (k 5 8 0x1271264c97a6ac2ca0a2f150a5264ab9684ca94ab49aec9d) (k 7 14 0x9316686a63492849891e55966bd0b35d99b2d15626496a1aa32ac6a9464cacd6228d0b8a93a2cc8b45c5b5d94b45c770ee8b4987f27493a968aa4c8f2ac27af645a2ebb22a5dacc4bab0a9ab67f4d9561fc79434b32ad6243515498a12d4992449323cab8593a2cc8f4345b24d763f1324e8b1274ee2c4518ceab20a3ca95260ca22c74a51d44d14b0d3349d508519234b162cd0935894a55aee5a59))
(br 59 (k 6 8 0x42d1f15651a245e8863da4c4992a3ea742ac9b24cc224c9e17a58ccc4c9025ec4e2a23a85aad9a7f) (br 55 (k 6 9 0x10b1371f0834997a8fce48591f42e724f09b28cab5e92626e3f1514655b3447d0b2ad124e87928c952f43b18d268f) (br 51 (k 6 11 0x22422c27285566aaec31a4c5895bc091226d5b4e63e093458c624e2f3344d1b5d8a317a8fae73344e2a2eca34551f54d9a7f) (br 47 (k 6 8 0x1173923e85a8cab1365195685c54cd0f62e8a62c55a38aec5285196aa549992116692851524d564957a8f) (br 43 (k 6 10 0x47c9d42c4da4c49a8c44d3651a164e5664f1652f51f4d87b42d4626d27153341f5321c54249aec528bb4c8790fe51a94634991f4b45d946a16490b274931f56b4957a8f) (br 39 (k 6 10 0x13923eada27150b68f85285e649ed42bb20a3a9925897a31acca305d2b48e4d8b126cf621a4c968a5508a14c8611d4a16a97a3189b16a4e946a52f5268f) (br 35 (k 6 11 0x9d23e508662848b55aec4e8f23d8c6931268f90b4cd1f9c83b45c4c92b3f1623d9564996449a2cb35d859956a11169312655af51f8a8a1142ab22c8f47cbd2cd9a7f) (k 7 13 0xbd2848947cbb2749f8c6932165890b2249d2c51f9c86324c2992cab5d8a1096bd24c259271f8a85320d9a12c5b18c55a652507b4dc5c612d44e7f1662982d97a50aac2db1e9fa4d1e370ab5d87b0ec8318d2642d1f15685926302b356c9b8f984348b61c48f2ad4249a3ebb11f4d92685a27150f648d7655b34fe3f))))))))))))
(br 152
(br 138 (br 153 (k 5 13 0x2c45e90a49a3e2d9523b8ab2ecd547a2caf113b293daca82a112a255053f92658add25) (br 165 (k 3 3 0x1b4a7a82a3) (k 7 15 0x6149461cfe51a2c7b25e3dab226d8b2cc9716c7b8294f1ec5ec5e877b20a3092a58926ab0932c557732f620a8ba6f7b162416df69a1dacbb17b63569a784bdcd874b5698ba4a2c4a367d9111d3da0c6c9ba8eaea4b13))) (k 7 13 0x11744c4996e93a273324689a829388ba2d272bcb799ac411e8b2be66bb13344d4b4bd16b3a5b472962de6693c7c4e52d8ba8252d235da362a6a0ad6a5a37572a691a37659e94b5cd538fc744e646a991b54d2f8fa8e354d5ac667251275452352d62156932f293a72a5ac66620a58ccd770d))
(br 156 (br 130 (k 6 10 0x14f45ef6b4d85333028691bb0aec9d2b65a4a355e9e55d3d22aa34362e15e9ed0c5eacd0d99ac4a3a2a99a1b41) (br 134 (k 5 9 0xab1571d14ba0a9442cbbb898155d2da089d50b2447d2745d25ab89245c8b494ad51a66b1) (br 138 (br 153 (k 4 8 0x1595957d4dc2f57db2a6aacd8456ac541) (k 7 15 0x585411375a69e3e9168b961a09595064a1369914c7d22d1749541e1a8c9f8ce5796149541b496ca9a26b19418d8a9d3c7d2a71749541b49fca6a3ab099526496b2a50a94b12c2bd3257d5654da794fc38b4d0d6352d538ba4b7b)) (br 150 (k 5 8 0xb151d1f19aa096b0b10b648bb4fd1346d625ea8325) (k 7 15 0x23ea89424eb25352c2bd0bd50a3e4d4452745d2f44a56850d64b24dc7eb115b412b62f2d0a7aa8d3ca8c94b55045a986162aea596a51c2d261933d2d51f545414e917292ab21c55a64b524ca55d94b50426546a0a5c1654345d2ea0d5c8ba8210a7f23ea34bda4e1943abed4afa96a08922cc2547c49b48fc308a145a8281292b2c6d631d))))) (br 168 (k 4 5 0x49d3314192cb4a7a4ab2a8315) (k 7 15 0x12392a2a8eb22a110d9997d92ac499a3a162859770d9691b49d3f928796c45892ad88923cacb33165248f2a38ad0496a4e22e4cb1a43547418aa0b8109964542c09255892f1ab0d27f25a0da4526664cd3f5764a1624f47f2524b41968bb82dc45da1658a828e8a6a832596a0b611274cd5d929259699160492a7ac8acb418a94186a0b59)))))))
(br 80
(br 89
(br 132
(br 93 (k 5 11 0x14522c9b48c23559a68ea679235897a7f09e33cbd3fc6c296663a93267abc97) (k 7 15 0xa52f4a68ea4396e5e9fc4392aab15634e7b22c9b48c66a7a5ec6cab438831fcee46d2e46d6eb117a22a429fd56890938b690cced64cf3624333bd93324b474451d485274d97b2de9b918b749556484a3a43254f466a424d19a909c636cf1434d8bd33e371f))
(br 136
(br 137 (k 5 12 0x992d4bb33c4dd794c5253f8ee18d5e43961514af49535c38ad5e525be8bb5e4ad4c65b33) (br 161 (k 5 10 0x992e6d1afa96ccd4116e4b9344c8cd28d5999a833720cb5) (br 169 (k 5 10 0x35c2d312244cac44564a455395f666a096a7f2164d8fa459329710e46a9a529324dabc26616b7) (k 7 15 0x20c8fa5e93c9451e4b8b2d54109c9fcab11c772bc87abaf62d2a0d2525a38cd4543faed479fccc54ab20f2aac94e1b5acb94b33264b5858a3a6f0bc587f266871278599eb72655624a398fa5a9fc975ddcc51e4a4bef6c3abeab98755d159b9454de4e2d67e2c44359a429258a9fcab8fe7717b224b592a6e41889a4a1a8724aaf11549d633199dac928af22a7f16ed65af36c58874588b0fa7f2bd7763))))
(br 100
(k 7 15 0x58a5e438b715484356929e9753554d5a56186a72a8a62144b75652d28cd590ccc3493d57897669222451d0ea7b0b6852dd391234148490b54c20b71b2acbb1b8ab0fe4bc6c6319e99dad6319e8fc8c318bdaac2c5792ebb29c949c93da088510b0b25f1f12e42aee4a33cbb47e3a16f0b1ec892ee427d1559697aa6a7a2f4a54f62a0b53d2f43992e429f64a2ee3a99)
(br 84 (k 0 0 0x0) (br 144 (br 90 (k 3 4 0x4e47349cbb) (br 76 (k 6 15 0x1274549ea2a529cca317a7922448d36528f251b3c51adc23b0b46c571ad629eaa23a8b144a2a8fa5c0b52e528e63eaec1ec87529aaaf) (br 69 (k 6 15 0x4547e248e26928cad0d24dac4a51ec294796a9463350b244f62bb3cab11a5599e7714921699a26691e5aa2c51533cf651a1c6a90e97) (k 6 13 0x1593549c875a68895a4a214eb215a3895ebb9686149dab3305195b592b37d50562a6a6a5e83cc2d634cc1e6b2616a846ac54d4d4bd16cd51565b97a6aac6531bc94559774d6162f63e3a93a5d9127d)))) (br 142 (k 1 1 0x125) (br 134 (k 2 3 0x14156539) (k 5 15 0x3694689a2c5e9573306d2ac69234fe1686e3b8962a92e5b8e611b2d2f50f25))))))))
(br 108
(k 6 10 0x25a8b91746adc46d0b4b56e991328b916b111752917589414b4b14caec4c8794bd4a2651758c250d1216a946b5)
(br 132
(k 7 12 0x13644af4ab2bcb515690adc5ba2a5196a931334f51b3f92e234975e9154f56e45c8f55aec484cd28f1a44461bc8a52f4bbc45120db4b28ccd8a899294bd9eb3c5d94666845cfe3ca6c8328d9e22d56096358f642906cf3b8bd2ed2e1063bb3d172656eb1)
(br 136
(br 90 (k 3 6 0x11e51b3c932dc99) (br 69 (k 4 6 0x44af44c8e6528eeb10ee5192ecd) (br 76 (k 5 10 0x85a5e9cd2458e44163335ae937b162669cc8944cbdb223991325) (br 139 (k 4 7 0x9baa6bfd5411562b3947312aac1a8e99c4d25) (k 6 15 0x668f2bca42a6d94894e5154d52d43444962335130e479224a93095b2acbb1bc942ad6e6690d6797ac2af244e6233e4a496d67d0794bcb131ebb308fb41)))))
(br 84 (k 0 0 0x0) (br 144 (br 90 (k 1 1 0x99) (br 69 (k 5 8 0x112a5132448ee4992ebd05a2f6623b8aa528e6b10b14c8ee5191e559aacd) (br 62 (k 5 8 0x4991a7f25c274d2a48f24cadc498ee4883c984ac91b153f9124baf4cd) (k 7 14 0x524594e4790ab589aa26d7b2509b24cab122b72bc771aa8f30ccc17c772dc4dbf898a5a615ce6e46d064ce2617b392267a928ab2ec9b4f4524e417b655351f9ccc52517a14cf4499765792e895648b171121128ad566e3343999ab14548941866ac54d454e22c5158986926caf31a578b44115458b3444d0b58d164a2ec552dc52af4b11046a96255b346ad167a99)))) (k 3 5 0x610c325434929148b)))))))
(br 86
(br 108
(br 134
(k 5 11 0x88adcbb11ab5098c253342c8b45d6e48531445175d96ad508b60d33177175b8a32dd9eb1)
(br 136 (br 152 (k 5 12 0x12f14d84916a096a9bd2cb3dccb3dac4bd6e5ad4c2a74b2c56e45ccc38a6e4e96b13) (k 7 12 0x4e4b52cea19215363e5ad09aa9c4499675791f5d96a892be4b555679555e8bd4495556d13e0964a2ab2a691a51559536d296aaba92722136dd492d48509213552c893295552bc85aecb544e7450d675e9624bcb14856e5d95d50493a5eb5426ab91242ac96d2d54655627850bd908f24b6b22646f2f48b425625188b54ca6a827959c5b99e5ec841fe5ab128edb79)) (br 138 (k 6 12 0x1672124594a22c714caec6aa824854a50532b703b917172656e2429ba6cb728d9eb104de9eb5a67554f642424695882a5659b8b484e64d522f215e4bce5490d6662bd) (br 150 (k 6 11 0x14157916589172bc8b5b96b4b13646d3f58d0b44cfe4787b24c8f22d6e2dd5ebb0be163452552f45a1653e2622f4b42d6e97) (br 152 (k 5 9 0xb12948d2f46a97b4d26f412aa5557a2f51a11699d9555588b2e75ad4f5aa144792d69a536b321) (br 156 (k 5 9 0x55565133412948baf4b1165506ab791633d29f49) (br 158 (k 6 11 0x504b12f4295760fb412956e0e2bb2ddaa21252adc4d94684b3d622cb7d69429644651aab2d54b15e83eb556b21) (k 7 15 0x10bbe8cf2f29913299af4c8b4ace96b4cd7a52dc6aa2e267b0252d56ca19ed491a44897d3d335ed56b257c97a7f55a68bca137d17ad0d54a52b228aead562499d954da4c8446d27aa9590b74c99e5ed5642b114da4a44296aaae9552ab2150f2219e8bc84b226e5aa64cf57c5893252db6f22caaf8a5a6c869341))))))))
(br 84 (k 6 11 0x67de4614f45e922892821b96abb4545b849936616790d8585b96a615d857946cf204932344b95e48af5121665d936cf2049319a991165d99e85add3a56d253352f28e2b11) (br 132 (k 7 15 0x11f4945d8cd679278d22240a83152ae3ba3e5ecf433c2f4932bd7666ccc5ecf51f9083ca94468f2bd25e5ab56622352f354e222abd28cb5296bb057a59aacf88a2449912061a5a4f2127a399e4a367a442ad173f8bb26c4b9a4915e8ab668bd1ec5ea22ab598bd3783cafa3291abd1464cb34ee46c5f5251de928f94b8897a9b14a4690abb17a8890aa30ee42a22ab6788fa642ee3e9ec5c88b3d6eb1) (br 76 (br 136 (br 146 (k 5 8 0x90a6e97959525624b47947d9b0b1629799b3316313) (br 170 (k 5 9 0x11f2168ad9c4896a5591e498ee4ba2c2c505bcb2ac3aba8b96ab7) (k 7 15 0x2f6dc9c5c16a5590e2312b2731628ace4b5ace45a2422ca1a3ecd22666b58d3aaf67a0d244e91222a44ccd5da4e744e88b4494559cb358e44a49621ca2b8524e5752d389159b93969c732250649c54d9b154869379))) (k 6 11 0x1474cd3dbea8282d24a593550616336669ecb45b99e599363bc7c29269064552456e931364b922bd)) (br 144 (k 7 14 0x5649d1e4890ab2f64a99882c7c559131124c44922bd458348e652aeccd8b8ab25c4baf44bb34de25c22c894bb343faccee24a3f906559466f1110fd531dcdf410a32ad1137ccc4e52545536559761bc5c9884e91b7924b5f44429a48772c88d9c89b2948d3c9859e33c28ccd052723cc5c49a2d6eb1) (k 7 11 0x23e99a4abca2482a4a889310decf20a8ae6512b123e5552513392cc492a224512e5ba2d636919e9992545442d5392a2e2de671158d64998cd929164ccca91a5e92d6aa6b2505ecccc217b333788a9fcb745c45634916e5a892d255923e429e467a2e45c9fde4f25b525b48cfa4c45634122a414b7566668692d5a559928669765b89b22c5c6a4b7999843f92e8b13386945b6d062339))))))
(br 136
(br 134 (k 6 13 0x5b9496a8a3335930b28255e66b109b25d9258aec5059258d942833358d4499933b5abe9bb3c99a5f1f13a4888733c5493abb58d8c19ac98593a58d4c99962a8a3f43) (br 152 (k 5 7 0x58c551f0b1458b19296f3326650465425634326713) (br 146 (br 137 (k 4 8 0x14dbfb0eabccd5f4fd47) (br 169 (k 4 5 0x2649d354b717aaf912b1) (br 177 (k 3 3 0x16b22c4c962bb) (k 7 15 0x96959aaa822b37bb9d1d8f5fd6714796aaa90a9aa4a82a2d7d8728a90d5c5ce8eb3b0f2f3071f12290aae1f48964e8a5ac9cab87b292a2a9b0b08e5a912ab2eee65154d968cd2c5592f65597773a38d52c66f33)))) (k 5 10 0x18d53752be905a89173313397dac8fa4f5d14799aa709))))
(br 132 (k 7 15 0x26caba4c8c4699a5bccd6551d3d3064296e4d24699a8e9e8abb29dcbd16b26cab92a1a2ae4e8e8a495f0d494ab918894c49ec949eaf636cf0208eeb128251aa692578895ec549ca622f47b99973556865054348d364cd4329b555a547506371f14947e5ea7a6e11f491124cabc3f91f1f162bd999490fe4bc7cbdb183fa1491af636bb) (br 144 (k 7 14 0xea3c93496a93412d4468f21ac9459176859f4928b6505258f8bb3e96a9506ac7d2d9284d2671f4b4658689d4744b96ec29aa64c7c3489264cb44d4a84b5364e9c57ab127219a619296a47c28c94353e82cb233342d232988f2e8b5518691dcbd1ed5928d6289125505332d616678b728d62910552464a3e92a1a44d922bd17a9ea248fa556299) (br 84 (k 7 14 0xde4beac5b88c8d8fc51e057324a8692f571567710e519223b96e22a145da371f0679c54147c38aecb192849d9e5d96325328752ecb14aa2a82959504911f4b5868cf4cd514f4b547d1511f1dc9737ac662c9) (br 76 (k 4 8 0x20b610bb8ea0a8ad448e9849124a8a92b41) (br 72 (k 5 8 0x46c5264acf5044b59f1d4344b53349d419294186c2c08b31929313092745a82b1) (br 68 (k 6 9 0x20a5aa4ac09c492a2b5129e8f851a26cf47e4a495338aa1b312628a84297b319287f1dc9745864c953322e72b1) (k 7 14 0x1412929cc151d2b2476723c9391e49a1c4b3250691de92aca7296c340c269a49058f93942869aca540fb49504b14a96a2de624f57908ed252a5ad444696a6112b41095678b55dcc428c8d11a9b3892ab192847d625ec944c6662c64a958a9491c45dcc4b52c60a254b55a44696a4ad858156492ab2b125e4767aacd048a9625dcc61ac9)))))))))))
(br 92
(br 143
(br 134 (br 91 (k 6 12 0x1335ed5b15b358974b1673b0b39ca970b10b4788e599068e8ce1d12340d164ce76859232b71520ab3a79dd7329a488ee0f49540e9659894d0d2f9da173d1059092545e52849b2ad) (br 87 (k 5 8 0x28d2f0b39eae62d5363655ad512e9313d6a946b1) (br 71 (k 6 9 0x1872f09b22593252b49327ab9a9e4d92156a944994b2ed0ba690b2eca20de9b254a32ccea29f0b31a0ad5) (k 7 14 0x12e0d6975d89749d664985e1bcc322e92986974d93954512d5216b984dc247d30d2e26e2e1869716a6192e9b2b84dc54cd25cce1369737a8ca0a42115418d69726ca358a0a4091725d2625c4ba4ca326daa61ab43f8a358894ac54d4747592897498932cc30e72a4a4aa093b84a42976a8859fc3fb545992f251ed9277)))) (br 87 (k 6 9 0x28cb545c4c64a5aa668bb548aa42475054552164a6423ca34da16bd1aa9794648c9756d1548532b1) (k 7 14 0x8b26c30c9b479668192168d7b40cb3ab882d5ece572726ca6230e2a948d590cdc4db26a194717136418c6458cd5189b2ec334799c0b3aba3cae0db6722c8f08f1eece83338a38b9bc518a319d161b536598518f656936c326498b544e8cec9479dc40d2d9292d52e3a4bd25a8a2a46e62264b4c9458912a324b159c9391871b162859865ea6aa68b3259087d30d2f2b5b297)))
(br 146
(br 137 (br 144 (k 6 15 0x4d57d4b42b659a64a32b5624f5aa618c34e98751e168a8fca6a628a96696eac2b562649864cd3d42ca3c55aa1aaa19a9650f) (br 152 (k 6 10 0x26a850b18daa287ca49cd1c51d63331338ea5e6188528d6256a742c50a619564795a51daabb045589862857a2f59221c7751dab15) (k 7 14 0x5da2a8751c671dc8aa3c972ce8baae5a826d354e99a8e95ab123b613128598622eb13263a71b495d59d5745eaa48d3d1559dc550b96ce45844bae2c915abd308c928e43af4e22250b48851b0a28a1c4399c59957439dcada734726691a2aa3a06af2728da0697589035362f29))) (br 89 (k 6 10 0xbb1212862a9986f85b5428c85438892166e214873b88528d2e93ac44551d47aac50a5a215093b885d3c5e2c52942ee6b7) (br 77 (k 5 11 0x58992bb1216a921a0a9a49986558752749564c54126ad58ca421d465364333) (br 71 (k 5 8 0xc322a5da16d512da7912c910ba78ef1d0ab8a93a49aa2ada6743) (k 6 15 0x22c7b056adc9745d278aced5156d3329e579aa6196e53cc34289fab68aac4c930d33474d542c6492e9d3b8588ea8544851976b1162ab30cd52bd5b37)))))
(br 137
(br 144
(br 141 (k 4 6 0x23c3f99c77176871624e9763e98697) (br 106 (k 6 15 0x22c991bcfe9b0a3a2c6f264fe9991e35a8c99abcc30ee578b328d0f0b2962967228d332bcc38ab648a90e455363b94f4cc9959891c5d5eb106bab966298f626d0e264de27b2d3651e26f3345d5ebb) (k 7 15 0x9ddacaca9aaad5c436b230cfa25e2ea301da2ea33f95e49034986994b8de3b83ea8d0e5794c2757a9d9170ec7d519745292e4c99c4c97a619c452962649815253b4c9867b0c38a9b24e8bb2753225c8751e169aa3c42e5a6c97a264bd2c4ee265174b95ead)))
(br 134 (k 7 13 0x3f95f3725d171332bd1725d6225d496193b52ce4588a54ea166cd5c85d342250e338ae5792e6250b262c92944bb0d1f2f1024c54a207295654922e99ce52f5889ca5e8ba66b16cab41169995e8bac5716c8a125e99a2e57ac6724ecaf59c2894261b648bac445a6661c5662d5) (br 130 (k 7 15 0xb0b542bab295f432cc91a5e8ba669ad5428d2e57a366ade56228cd50b35887540cf6e22ae5ad1c2cd633d1764bad251987151aa8db66c3391b2b0851a1c4399c28966439dc6ca5caf5892325d234911b588b18ab244b851d843f923aba662cd46b15c6722bc97568872bc972cca3176c4a868f9786755c772665aa1c61a5e37291164e6768784b9c49d569762ee9a30cb5978bb22e56ac5ab31) (br 148 (br 138 (br 152 (k 2 2 0x4cd1b) (k 7 15 0x2ba99a3a1891b2b4615e94f2f5324dd4721c975294340c7751c9761881264a52bca2132bd38d849989cd85462665e50ca1d852f56a36b114f30e5ea689929ecaa8e735115a8d9332bd1b58aa3491618d8a1ac2d0a36816454779)) (k 5 8 0x2c2bcce4163614f566a1a632f0873aa1e6692f1b)) (br 152 (k 6 11 0x1b21e54958a5ea30a330c9b6c976d50bb4392f1b14a195aa0fe43a8cad0fe47976d561d79458bba8ed54e4ad46e6625e6acdc7725d8715) (br 100 (k 5 8 0x22eb14cc9d2730b14258c54475339cd445462b2d) (k 7 14 0x4d4288ad58d64a10a16a8a1b56925263697c743649d2ec1d533495086ccf46c976a140850a16d2966a1cf459a878512e919694ca377958899a7b6952ca5c2ec215a1fc8f51a2d791847d1553f95551961bca649baeea3ccc58b0e2b3913d48e5e48d3524697c767351161858a33551b6c95909b92e3edeed65aed26cb2a21c974de9e205512c49761ce62b2d)))))))
(br 77 (k 7 13 0x2744a9175292e43c54d926e3ba2e4bb0c52966b389baae8b8ee279fc97a1ac45345d61a0a2ec935295b2b62673725d17274ff430f21ea0b751b36b13756cd94ce875758ab44c4a151a423c917359172670922e4b50e3b92e8b0ee579bd622c5124989ca3d930935a8de8bd5c9690b6b5d92340c5aced335cd2724f670a145a125a987370ee9395e4bd0db2d5) (br 89 (k 6 12 0x12725c872ac4f54f5d915448871bca7a847724297589332d52185b542b8de5787b22d0b438ee4ba8c24562d181a52da789d1e4913bac5a35dc4eaa2388b198a1516454fa27a284913bac612b7) (br 155 (br 59 (k 6 13 0x1090ba2dc9730ce22dcaf16e8125cab16e4bb0d0a47d0c4256e619934d192588a0c544e9ed315bce44098612f432833958ab42bc9756d623f9129e90306bc1916add2db230cb532616d5) (br 53 (k 6 10 0x13d1ec5b9764b95e85116a322457ab4458c261973274d942cbb298b74bcd59e8c9448c32ad29294012a55a8f) (k 7 12 0x12f106b735456e722de9a484d96a92320d0b97cf4ad8af1b2b7418a32bcb7b98bc3251e23c976aa243488f428ab6c88f1795ead09730caf6a8d5a786ca3caf568d942cad15a835b91c3552e33986518ad5790e4cc571fd0b12e56b656e27499dec99d2cd916cab2828e9b26a9930b2ed1e531464390b5b94310b9796e6ad3c85a973d1928910a6cab51e5f))) (k 7 14 0x25c85909a6adca3105294c94bace2acc94389342d6f2f2968192f85850aa298d5e67392664992f4cd2385976d51164098645daa518de2673d1ac7f3646c94d732b4a68b6ada4d6e5fd5e2b42ae7aa795ad908b5b94a61a9e5195a9d09d56a9e931335464e3392e894788b30c49916b70fea323ad51864b89d24d6e4155a6aa3cef43)))))))
(br 134
(br 80
(br 86 (k 7 15 0x8aa66b29ab4922a9ea66c4ce55927223430b54b1998b1234d512eb3458d53e89ca92acac54d15958b564a5ac84a90334d252d245dd671a0d254ccc451523cb12ac9856b22d17b2892aec8f916b319ea5926b544913334a3484510f240adc932ad3a33d0b47c2ae929cccc55a2cacc951758c444e52f5657d5893d454894089ca5f1522eb152915294613825194b3da6c2422eb76a90926d62d9) (br 132 (k 5 9 0xac912b12a54d0875899ea3294678414f477588963d8cf35956b7) (br 90 (k 4 8 0x19e5293e43c44712a4a3) (br 136 (br 146 (k 5 9 0x5890a8fdcca9185589dc890ee4b91f9396f6126e9b) (k 6 15 0xbb25c1dc87b98d6988871f88a459392ec98c9ca6224a94288749daa21c775196f330429aa611f4ee4594347ec25653741)) (k 6 9 0x266a0b543b90e4ba8c92adc4cd6225e3e8587721c9710e8b51858c946790e7d5bb24a919e4b8fa13729c943c8a73310e4ba2c859f5aa2748accc58c956f21)))))
(br 77
(br 86 (k 6 14 0x8b87711684a5d6640c935d89745d6555c8ba871f0d32d0c49cab245e521b4723cc4455c2b50c7b30a12605454248a619dd9e4fac44a5054459e6a93ea903bccc1bdab091f59e234932ad6ad9) (br 106 (k 5 9 0x1575ac8f5d9128ab241dd2721cde21c6f8489721ca62949522516b1097588bb47e228496aa9) (k 6 15 0x8990e5ab24912a49d0a1a5a71588fa22c7d449224e83d95d2721d4a5a8872bc97548a52749147c44548af9b8b14b511438ee455091bc7d254a94ba8c85)))
(br 89
(br 100 (br 91 (k 6 9 0x162911334a89558899ac522531524692223e2dd3d3d4a8ca8b099ac676818588ff3b8f99f0912a4f891234a915c6b858952359e7d) (k 7 13 0x21c9719e770bc5899e6526e1bcb14386a4ba249b90e1b47d4b94c21c772266625e4a45a825d121256ae4391f9b921245315864e4545da2a85abc5b1a442d2f1f97854a0a43a4289b3c4592f1f12e3ca6e89c2cbb88a3c2244bc0c5b2bd3d5d8af16d1113eb1226664ec2252ebb8f8a92c493a94898a890a5caf85b542830b8fa86494b54248b09e6e2c46b1fcee22d0e14c770ee6f4252ea3)) (br 84 (k 7 12 0xad28ca52aca08e298922b71aa4dc775192e206829dc244ef310bc2734126904955b8c2b10cd16e43a8d3d6791210ed528c970eeb75888f2b577090d52acde1c53111f67d85165a89d3e845b3c9d2c4b5328b71625b9945e29437a1c8d25cab14ad52c51211242946cf25c8d2dd5b11) (br 88 (br 132 (k 6 10 0x651c495225850694b8ee1ed3e40d5667ab4439314f95a4a9214bb549b93727e3e428ee4393b4ba8c5ed6b1ae9e2448d27cee9e846d3d3d4a8950ec7b22c6b33d5ab7) (br 136 (k 6 13 0x1c451a24ad11a42d1f3ca529689396f433543b4b666565294b482a5b33ae94c94867a73430ecd54b6666114985a3e94887999bcb09122dd5a8b0d550e92596b22b67341) (br 144 (k 5 9 0x775252547d2d13334cbc438794b94a4fb544ba8c9693d1dcad459391e64ab7) (k 7 15 0xd54bc4594697a24791aa8ec94928f37924a96a9f590ad9992ea7a5e15c134891a6ae388913d9dc870ad818e28aa5c4ba6e8fa8e4a04bd5e9e9ba3e8b0dc9388b56e66a7d0c4550347ca7255bca492a5e26e1169797ab44153d5852f1a516b72e6b0a9e4bd5a22aad66c965208aa67434952f56ca44d3caf2ac9ab410249a55a2d96e4ed2551889cee664b4a34153398a8b39)))) (k 5 8 0x12156a9497ab2d5057c9c875284bab49d5589d5ba1291))))
(br 108
(k 7 11 0x44c122d59b8d5479215c4918fadc90a62b8921146b234ad447a26485718faec45c8b5b9214c4711456a5dca428d214bd6a5d937478b7354cf8f8b522cbb234ab89c44519174ba1245c8b11685c7d6e22e99c4d76b1)
(br 84
(k 6 11 0x828d2669034130271102ac99b61244499764e9124b90544c89cccb528d9f1117623d1394cc48f91e449aa8a88f5d99f09)
(br 88
(br 137
(k 5 10 0x22a91ca492c8445d3a4491a27f2545d2e41894c5d46cf1178889742a06bb0ce2b8de3ba2ec3)
(br 143 (k 5 8 0x4952f22493a4256e5e92ca4a092128e5339185528c3ad87767c441de7656d23948bb8b99f09) (br 155 (br 53 (k 3 4 0x16e6940c4b99e77) (br 47 (k 4 5 0x42c8b16e618c3679dcbb) (br 59 (br 103 (br 97 (k 0 0 0x0) (k 5 15 0x12e4090a448764a91aab42c4313a429ec8492c831ccb7)) (k 4 6 0x42c7b12c6912e44a2acd0fec3)) (k 4 9 0x528963998648a14310f6859a48597703)))) (k 4 7 0x25284a7c9708b38b1eb716ec316eada76cf))))
(k 6 10 0xa28293a49896a24a58590b2bc7f8fb0c208f2b513a85926b70b72d63e1a45d2355928647a948bb551309)))))))
(br 136 (br 146 (k 7 14 0x1434fc6aa1627cb5b490bc89035746bbe943aa90b2ed5196d5da7155abb4e4715d4c6ae87151afad290a7e96a5c43ace2628711f0a40d3f4b881a7e9759d5b8727e999552b70e11ab114d44b25912d70b47) (k 7 12 0x611623494a992444ba2c9d8be1223f90f33574654585ea24c92a56b3113257eba2a4c998aaa7d0cf42c296c2a4de5874c854977976a48b19a5dd849bd2666137555856aa10ab4884ba6e3bac4a12a51613b2933c90c2caba8e4b9235d4c8669532d1225493245cdc45d1c41672ae99a549de661ec99234ab27d6aad)) (br 144 (k 7 14 0x19347d1e16b390bab93e55cf72528c8f99f1b12a2362ad515946d3212e5e96a99928e225cc9264cf518bd264a54dc9756828c7b3fc543b86b43c2c28d329296a66b3c3b99e9d6aa8499856ccdaa518ab92ead1c443b54a3928399dc236731e5424492a872d6ab9468da5c914c87b0eea3142388f651a1c56a5d16b1) (br 148 (k 7 15 0x5aa1f4792b3ca5132518994cd492670556a7a4cd5d46e628e8459460e27b2253e7711da733c12b592a6ae8709ea14692f50f87081d5da7568e211c614c93151a5c8aa66abaaa55e1f4792ac42d67a988870af2f50f670e2989dc58a3a2bd5787aab47132429464aa5e4ac9) (k 7 14 0x11d10e9795a4ba2c566ae23b4e678a8d5d0e21f0e4b955a3c950527a33cb15ae9216246c5567aa28710f672ae7721e9caab47139859625da5e4a11d4ca852518492ac451c975092b590a39cd462a33d51244b1829331f42c6aec38bb4552ea3c948ead662c9))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, false), (104, false), (98, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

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
    ClosedState 115 238 (0x80044200000000000000000000000000, 0x7ffba808800000000000000000000000) ∧
    ClosedState 115 238 (0x200040102000000000000000000000000, 0xfffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 104
(br 91 (br 133 (k 5 13 0x25e9ba671148d1f4d4950b593c752511d6c8992acad2c4cd88aa31524a66c6c8d99b01) (br 108 (k 7 15 0x45c7711d45d3335a476b62c9982f5fc83a9901436464fd3348c375b2828ea729790e22b3349d2f4fcd618d1749d674fc369bd2c97a4699933c592f3d89f9aeb62b17b97a4e9192f48cf69b8ec60c978ee8ba4d3347e963d92c56e5e43923828f65b2469b855566668b0a5828a4c75631b) (k 7 13 0x45c8b48d2546c2bc97a5ab68d88b2735b46cff1f27293a36435059988b5ad4b434a4c16a2b112f4c9024292a5c8a89b44a943335885ca133349816e663dd6d6b22cab21cadad645d4d1b3fc5493a128b899aa75b8f9332d6465063701))) (br 88 (br 87 (br 85 (k 5 11 0x1fc6709c1cd32770ec2b1243f1123392a4e90e5312a5d1333b8767b) (br 61 (k 5 8 0x5ec4e86d38912279ac358ec4e92e7725eadad683) (k 6 15 0x8ba966b06f4c9dc9320c5d0d6530d66708324e979b29649e2c498ba2b10e198df7b1263b09914d231dc674387f5b))) (k 6 11 0x56c1ad324491a4993aab20c2e46917d568b2163390142d1549d3f55a1c8fa4e9fa3647d1d494a14368a49d250f75344d1b368299ecab46cfe0ee7b22db297)) (k 5 9 0x2b4fe2b53a80a16ab0449271542d56b910e85a268d91655ad48d)))
(br 108
(br 91
(br 141 (k 6 12 0xb0902bd1714fd17a0ac2a4c152d2d450b025895b50e824e52db487da4c749e8f22749982c0491a3e93a6709) (br 133 (k 6 13 0x266a4a6f152825e9654ccb588a932708728cb188cb51f51523111588f251aea53d4122eb31d16b0d146ac8f301) (br 165 (br 69 (k 5 9 0x8f94c2f0ec4e9ac7723a2c45d28e5a3ba0c8f93a8f222ad) (br 37 (k 5 13 0x24c508f2c0ad71709c3b13d5507623d4d7b1dc2b9273f) (br 29 (k 4 5 0xa92b4b52c484a822b62e6b) (k 7 15 0x14cb58613189fa32668496b7b59d532e647c4329c5c505324091a5497a4e91d1378baf6b3c250d508a3234a927484a84ee45d674fd0623a994cd0d2cf09479114e53d4b4a0c555a6b1330c3a33192347ece30e9b9ac270d6d1a874514e2e45e7e1b1274cd069786945d73c5ab65049ea6eb3c253345cd62b)))) (k 7 14 0x12d48c34ccc998d35314591a3e96abe2d65ea7a6ea98518ee35dbd872bc8f99ded3f22e4551749e6607d8ea02869ac99a0ea616745d42569ac539192d48d3345dacaeb0e266d6a0a9e5064620a9ea3caf2469320e665a84796241ccd230d9332d456574531f54f2d47650533202b53d92347d175b))))
(br 103 (k 7 13 0x8f0f69685a362453641a8c44d33ad89651849a64a3a58954145328d3610e9921a9d3dabc9ea5a8aa3a1ec9b57a1aa91095ea5a8aa22ad113a8a824cd278892a264752f5118094b1cd2784a1ab505322a91a3a994d92d45886a6ca12b546b1) (k 7 15 0x22d174cc8bc34a0c142bc86a869b5063a21e22b505aac536136a92d4b14389b46d0b1114bcfa2ca1d46414871364263685a8c8ea4d1e0bf4b1d55b26c8b42d2e2025888f248eab38b1c59ac59cd77b0ec80a3b5b0b5266b65196c248eab3a6d5ebd13623c8751a1212f96a9a8ec457a548bd5795a5889794709283392832d0971fc41a096240c1572a5)))
(br 92
(k 6 14 0xb39475453392ac51f162a0cb50d17b28d51283434351f58c7413655a374f2a717495413f925504b654d2f5057949546595594154199c54978bd8f99a4490e204992242654240af62a24abd62c250b)
(br 132
(br 98 (k 5 11 0x88912af0698ea82a913d5954226491b0b02b88c280a22bd2220ef7b4351750a022655244512ab) (br 103 (k 7 15 0x51a848d916990a5a7a43a3d4228536236a15b8a14048124546bd0794cd3d28d7aa914b5b9264da7a51ab4ab127a5a46998ab518a5c8d0eaf2228e91d9ea8246d0e2a546b50a547511578a1205014455acd) (k 6 13 0x52d1b8faf4ab04ce9655a84995453d49adc873342ad4b46d424449ca4a9ea84815e9522dca92b48966c54508f24c851a648d548a34f57a5a99b01)))
(br 128
(br 94 (k 7 14 0x137a4b52c0a4eacc548ba965aa3e85a46ab8b59382f2c50b99cd54d2d248ada2a927accf42a499859622f3132c4d2b2cb4594575b4fa2a858db4d21f452eaeb49a7522d269c08509633353d5d49eb339) (k 7 13 0x2c41fc87559a5691e458aa454abc4ca22284af1fd62b55248291722e8fa5a93a5c8babd62cd0874153d28cad2d53223687254a34f5425048d4d449d238f92657c15524141d896b58731a6369915a4a90e8b2d68dc5c5092ab558adc37854d36b12acad2dc58a82b5abd325056b53cab2a4cd314fa29641945559265bce49ba6b1546e2e1368f96e51ac51614b96a2e93a73355949cd049cc456acf))
(br 72
(k 5 8 0x184853345e98a5ac9c4cd7a6698b3f0cd2c4c54cb12ac9132d)
(br 88
(k 7 11 0xaaa7f2d47d2713f96a5e93dac8592d49d9ea998b4125aaba4e9fa2725296ab94755e728fa4a52d6996c5c96ad24b5323c89993a72b5216a58ee28c8a9fd3609d66ade9ca167f559265ad134fca5578832856f33)
(br 68
(k 5 7 0x11e2352f42d32bd17a4cad48b96a5e851aac872f532c5)
(br 64 (k 5 12 0x15614a43ded911cd6e5e8ab628a55aa645e96a7918a5a94a69) (br 60 (k 5 10 0x1f46117a8e99ea110b3e91750a744ea949b039a656ead2d419e85adca14c94acd) (br 56 (k 5 10 0x4cca35b8cf2756a6297a2dcad2d4c52f6d299624679262656e5e96b39) (br 52 (k 5 12 0x43a655e4591ecf22a67aad0b24c2ae5e4549d33d0b6690eb72d411e995595ec5) (br 48 (k 5 13 0x266bcdec3165a93a66d4e4431174629ccb520a6695a4157b496245b96b39) (br 44 (k 5 8 0xad234a524c92a7252a2e2751f33c39b230b4cadcbd0ab4c95ec5) (br 156 (k 5 9 0xcf2f51d334b516e679565696a5ea64455325116e5e96a49) (k 5 15 0x19e0ea3191e328ee50dec478ee41942730a13a8a232e456e2755a0bb155e98a49d6a99))))))))))))))))
(br 137
(br 136
(br 104
(k 7 12 0x13149494a3e19b294049dc7ed215e4c95661da70e4a50151d1f9bce41257b3645593e8f95ab59cd2c1fc8e2be2e2ccae4bcbe574852bcce2bcee42c4c8f29d1392659ab12253f3323aa6a4b030972acb32d4ff1b)
(br 86
(k 7 14 0x2b269177679594fe1627645a4b331b4b54e869566029906d1331b4d2acc05865a97a52a24448b5265256795985834a4acf2053aa113651859ce41a532610a39ca4a96a7ecd1cd033f88fb34b34f88d9b4a34bac42cd624ea025a9692751240532aca4499a2e4ec9b4cd5e2656ad9)
(br 176
(br 108 (k 5 11 0x11725d4ac31365795617546bd1174dd0361b1228eeeb286697ad426d325189b38883414eeb1) (k 6 15 0x99ac4a8ab6a38c32c666992969fc2c5e533012b699a1680ea424aa5a7f5156d474c8b1998b330e1680da485e2485a035913746d2567a8e99a022f616890cd4c861a95591551219b334b56329))
(br 185
(k 7 12 0x10323a4fa16bd29442ca35ab3c5293a4c94267aac4f9254cd565189f5ab14cd14b4bd326787745e66818cf315899f87745c976c93380b0c378ee418994387b4bd3e61850912994b89f0dc972e84ca5f2d46d33338870fe6ca5c9f3889733546b1)
(br 194
(br 68 (k 6 9 0x122c32ac872064cd0367ac45292e5792255b6447d3242cc347946b52b23e94a488e22bd1ebd29a94a66c5) (k 7 15 0x99364912cc42d064cd66b1099132710a56262a024092d4a51d4cdb240471365229b051b14b533532528c52d4a56c84c90e9b1367128d621d0b54e49b4c8b5295b22729fa069b314b3588bc358b5418fa5984c946b1252c5404812ba5aa66d924536410ab2d5b2489622f4cf29435aaa86ac4b5266c54d94c4f99e5792259834a64915a99a4b5334fc868d651a6c4c8f651acd6277))
(br 203 (br 68 (k 6 13 0x27c9709f42eae1f4a5a186b978c38da6440d32491364b882a5b595b469186629f4a54c94c2c4a54c9745a91a529624cd8a46d036193e7b12f42d7a618ab2f58a850b59c89e4292ea3) (br 50 (k 5 11 0x1651f1f4b308d2f4b338946428f2409223148db3d329b) (br 41 (k 5 9 0x30cab2d45e96aa122e830c327cae6793b5ae6e4dd0e40d3f8b92e9b) (br 32 (k 6 10 0x28d1f17a5a9f44c962b31325190aa1080d5c8bd0d1b4c8b12e894ac499244d938899b14a52cc52b0cf65c5469b) (k 7 15 0x28c5e9565a9f45a97aa107d4753248962b32663cab22c50133e7225a14ac65230d336c85a8f26cce47340c922c4912e94727ccf202774dc96a069fc5c874c8a1244d94288725c61dc5469b15e51956266991bcb5599864dc40e87171dcb78f36b13f5746c8711d29532489742cd6267a023c942489ec8528d361d146364fa2c566151b4abf4727e81cdc8745d362f))))) (br 212 (br 59 (k 4 7 0x589032933c9d16ab5a66d90916197a89) (k 7 15 0x2c45a9a45e9625aa443392d19e6e43a2ea513f4dd86379161fd774dd6a46ed692937998c54a499a662e9b10e33d339b8918b8b5a665acdc30cf633c5d122f0cf20c976198a5e96a2f4b52f8c323a8ddad174cd254d90411c81a2487ab8894b8cf4cc5aad699a266e1328919c7b8b94c589022033745d324885896a692451265)) (k 5 8 0x4789d3b93323d5c92a1c1fccf61a4a9716a99cdc8093999a5317))))))))
(br 128
(br 141 (k 6 10 0xb523e969b2c31865aa650514630d1e23cc32ceae4f529a38599dca3678992d50e4baf41ccfe344c34b90eb1) (br 86 (br 166 (k 6 11 0x29e8b9394a50b99af4d114b56d0b8f97a878919684c9ac4f0ac3b57b0c43d32999a2b318655a0a50a7acd) (br 171 (k 5 6 0x2648d414594c39ca16bd19a4f8564c52d42d2eb1) (k 7 15 0xb313e4be9cbd1294c97a82a3c5aa8c33894cccd19b95d58d4b4cd3f8b91753cd14bd0c619a25a9318b82bd865a9a33751d1722e68a5e8793038d9d0b338ee3452e16b398be24b3a2e2b258a64bd416737f2729e9395e90282dd44e66e414ce4c4ee4c5458bdac58c35cde86c593758d1e8596761))) (br 156 (br 71 (k 3 7 0x30c9f5e99e5996a99) (k 7 15 0x515330fcbb9864fd5c1fc9f2be2e2ce8e9b92f4309f45a662f5323e8b15a8589dc9b15c9761a8c5892e2b9864f83489f3eaf4ab12ec313eb54c94c5496a6c97a2f4a92ad4530ca2ac4b54c9742659e668d13358628a4fa656a6717a82a9a9486c9a42d6f430e52a6d156d1f532711865a858b3c57b0cb32d5327b17a28566669a285)) (k 4 5 0x55d4704fb09373716697))))
(br 108
(k 7 15 0x4a5311163e986564691f4c32f5324291f39132aea666895e12e9cac572ad266689872f28e43c6c9b850d3d3d2f28f8fb851363e9422bc8768a640fac32d5327b214388c250a628f9c8ab53c81dad5b9787721d574c6371d0b1162999c8bd28c5f23e5e2f4cf21e37050acac48d475059cac2aba5f0d)
(br 104 (k 6 15 0x1428ea6ab14cd1f42e4a11f2ce8a87c96524d62a47e0a51d5b5453347c9dca535162c491b872af232531504916c7f58af69991f94a2b1d9ca642c49d9c9398a9152151f9495e52a0aad13b94a631b) (br 148 (br 88 (br 86 (k 5 8 0xbd31f255cd6512e67cec55d174c51b92c7d2d061a6739494ef15) (k 7 14 0x51c97097a184bd0e0a8a83f9dc5aa1c975187763c4ba2c4ca7d172993328f1d434ba2bd1f25a9da3e993394517aa8c75150af828c386a2a4ba8ce22d42be3a4ecaf82a64f7390994f9672f1239ca668789b0ee4da655e51d330ee4dabcd225d4719e4b95ed8d15154ce760ff571164fac659d1cab94654a1c971c5175e89751d1755dc1644a35463f251a34d57b3bb1e12e8fa656621ecf1b)) (k 7 11 0xa919eb093e528bd21ca55c9c45690e5594a4e85aa2ecf31553310a9928a52a547510b997a362e49f2755a81052ae4e22b502a8a246798a5293a5ca2a18628a250b2a6c217a8fc951d416a2173154150299)) (br 92 (br 133 (k 0 0 0x0) (br 168 (k 4 8 0x14f30d3358a2b392732514b0d) (k 7 15 0x11f17a998ea6a96a2a86899dc5894d51d6c64a21c975ed338d92d4555ab10994b562869355962a4ea84494c38a94a4f4ad5885ea6b252c58a2953b31038a66721339ca8c328ba992b56224ab144d84267254d52d1431d2b50d588ad15ab12766359))) (k 5 8 0x11d12e1dd3d0e4599c87754a8c4d64a167394be0aad)))))))
(br 143
(br 141
(br 91 (br 59 (k 7 13 0x1a4f6e5b365a4b5c187d25d5c94a629ca2a88d2c3d92585ba641d6c1a49556ede2c4a34f4ce3f935174472d5652ceaf33216cd84bc7af65999b4ec84a030bb3b2ee783d2c4690b695db89d8c63b42ede2f69312d0b66eaf4f0b11fd324991e4a946c3) (br 89 (k 5 7 0x4d614cf132ad2133d25282a226514a54942479321fd2ed1) (br 49 (k 5 13 0xa349c97db8fe6b04c358bc258d14f4d63b11c8f19ca78d92ea5a83) (br 29 (k 6 10 0xcf6723c92aa73d167a78d6410994192a3e8d6650ba3351e23847174d6d10b51cc7f25c4712e39e8da24ed2f5c52929505a791f7b) (br 189 (k 3 6 0xb91b91e99a9e27) (k 7 15 0xd153c1cd65a990b4954f1794c9525292b674184aa0c7b2745e238852a495274be0b29aea6618f79b0d956a9e32a0c2f4782d55a9ea0c8fe584aa0c671ac418d6689cc358e68f25f6e405110d63988e495061fd2747d9f1e27)))))) (br 103 (k 6 11 0x24c9ea0abd1524eb14b51ec40d57478eec32c4a28b1369112c5222a4b135a5cbda8ec789ea995314eae2fa8c3353d93a8ea799f55ceeb3) (k 7 15 0x81d5d451fc9120c5f58884a5280d35112157a9707b1ac3b5ec634b8a62fa8c2e456946b12652eb32061075340d2e09d03b3a4ea3b0c0ed26598a30671fd034c8f651ac52e0b68328c1ed4697619dc2a681d1c7749d5a4b8b94e92f2556a1671d9dc975184bcbc6b1b298cf42b8a14ba8d052cd7a515414cc93ce45a966b297b3d19b354c46697b84967291865e967054b54a8f)))
(br 133
(br 136 (k 5 12 0x3342b4a63fa8ca8a82b6acb2f0d62525e8be41a7ccf30c3456ab72cd622b7572459b27) (br 128 (k 5 8 0xa5946c32f494b34a6927a29465152d588a28f268ca4b1669092f6eab7) (br 146 (k 5 8 0x12723a1234d4cae264571147515ec24a08518f69715ab7588d184ca52d) (br 151 (k 5 10 0x14952932b886cab53da089ed45715ec245954d505914f436b4613294b535) (k 5 15 0x3649e81ae9b3d5c4bd568f2344b8ab52a29aad6689eadd47094d44f4a09a2a8d3613294b50d)))))
(br 157
(br 59 (k 6 13 0x4ea02b733cbd264a30b149d6728acd52d6e3d90a4cc7b2d55a15eb751c9751ce4282d14c4a2ca5629e9472520a2dd9a4e45b2d49149d336cd624e50941533ad85322d4628ccf60ee311) (br 89 (k 6 9 0xa293e57cdc4f99f2726621237cf87b2028bb7868a7b335164eb725e84aa293a8a51922495091325ed151697) (k 7 14 0x2d55a42a7c2ba8c1ec5b51527b98931cc4653d17a1adc1f54645a5c4f9161ec8b4b897518b1096d788645ab484a668bdcc1b8c6258b74f24b3d5ba0c5199e4f5172a29ca974f5b8a1c452f28c1b9168ba7a52e9eb7418ec2dc7624ccf2de8625e9733caf15a9eadd064715a3d8c549c6f19d17418cd2d5164dd461cc9728c1e4a36c83b45d6228d9f80886835b8a35ed9e24b175794d47)))
(br 165
(br 53
(br 91 (k 7 12 0x24cd984a5a8a933365af10e22ad111b999498a522b6229c9dc2ae7750c652b5b21dcad84e1447666aaa529893349d17a18aab654522f339c894de46c92671ab95797933127d3ae6c6b669ad108bc75099c905aba873d) (k 6 13 0x6199a5ec0444c245ec4cd5d333655e4b840533575ec6197b453653347ce41dccf25e72a31266199e1172747947430af126578bec31b251b3d5a23ee630da31109b95f091f5335e9a2589872f))
(br 37 (br 59 (k 5 7 0x2f505109abadcab933338f64296f390b7ceae311) (k 7 15 0x8b24c671ed2f28ccf12f49ee6a1adcaba7215767902ad5ce2297946162ad2af4f12b3d5ba0c4b932979462b4a3338a36795e230be5182c6ae93a0cd15b95e2f25e5793d1956e889a23b049af4c35696e6793933caf4bcb744506471866285f5e94628cce0ad28506d92c49d5b95e53)) (br 29 (k 6 13 0xd13d90a2e4cd2bd1f3910943499bcb4a9b94119ad11274f9c939ba845a0c5fa18b528cd933e9ab70b168c44344831956f2f) (br 21 (k 6 13 0x335050b9a685e23ab64191e20c5323d16b70f22dd626685351ce43b8adad851ab5062995b14da223ee7110c333caf568a64788b45cd15ce2222c9751d0d2f) (br 13 (k 6 12 0x2dcab96f4316e51a2283093569a244911b984fa185896e51942ad2733d225067b0b7478893453d20cf64716e53097dcd4314d6e13e3d98647ab5165f) (br 61 (k 7 14 0x56d7350c56c9ca1b0a97a7a571a2b70b72855a4e67a44a0c9396e1e53d2b850ab53d28c89418bc49e8612667ab489ad8ad225064712e628d92549d5b9625313e618575185749d1e212a29b25aab5a914d852d33d2e629b44a35b97c4144ea556e589325184490656ac4a39c8b9912b128e2277) (k 6 12 0x55eb629906b705c97a994783bd6cbd5b94623ca62f88928c6341ce491986518ad2dca348d1e2dca341d0c14633a3c7725cb7569a311)))))))
(br 173
(br 61 (k 6 9 0xa193354e224464a56ac42dd6288d9c4cd274556e4c8ada185bccd5388c1425e12a8aae9c95769e672f) (br 69 (br 130 (k 5 8 0x1555799a4e8aadc2cd27688a2adc9751d2756d0c2dd5761d2799aa711) (br 74 (k 4 5 0x11568a9eb709384a2aad) (k 6 15 0x55d434442952e499864fab424f8314c776890624f8356a9eb767c5b8b72268688e445c9660e2d11f44723c8314c651dc80e156e252b12955a166d11dccfb06ad54e22cd0b72cd6284a2a81aa767))) (k 7 14 0x2dd4f0b553cb95299e4152727d6e8f29e4714c0feb16892fb9a9eb306366d9a8296205d8691a06770a6a18ce5698354d6e2df2223d4319c2033331aa624ceeb7668b754ece2128aab450da24a55ab9add2a4455750c49e66b3aaea1ade0a58d5155d394ce5e6b16e82a5e2a649add6226659acea9adc84a0acf358ac25e5e4be862c48592897ccd43889394554f54c2c66b54d2714c9f25eb368d0d6e3b)))
(br 69 (br 205 (k 7 13 0x11511f7b2c6bd89aa4ed11e468a5468a9e41ac53da1adc506666457559ef650ec6306c8aeab3dee4681ce458aaa4781acb34c95ab1688b13ca622c56794a12282d1425299ec943448f1e4cd998ad1a256b368711) (br 129 (k 4 6 0x1314d52d45539212a0a626896325) (br 145 (k 6 9 0x5152d19a518b128f222cda3b3ce5751055691216647adc9f68d0c15ab727d6266c94a092599aa296a2a22f632f6b1b0f675bc6cd7e721a2b7b3eb723c5f45e878b) (br 169 (k 5 10 0xb128d051a284c9434ae31125a23ccf2dd9f25ee234933454fe106b728d2b8b) (br 177 (k 5 10 0x45d2504fadf0624e82a5ab765f1e8be2c23cb33d86645c9761817adca30fc4f1bccf17d2743) (k 7 14 0x33583444bb99e3d986e5b068bd5c645414b56e4fdbc4b56e9ca4b4f15a8894649c5b92ec31ed1e2dc6f33c9ba2ebfa8eb7b0c4b99e93358b7a4f8316e8b92ec341d0caf866ce49f5fedea7a4a0d15b9463799e25d664f8ad4447f33ca32f91f8310517c6f33d66479ec6792e12a17adc65224a31bccf35a4e877b)))))) (k 7 15 0x166344652e4b31dd6e49501569464cd53888b31dd11cfac428e72950ad5884fa0659b4585224ead38b7234c62cd3294cbc16e6b264a32ce8609fa1a66b72ce5e4cd5388c1428e72828b192a5e81a2367)))))))
(br 89
(br 128
(br 141 (k 7 14 0x14749cb727a68936970b766a7a829334157a16e4ba653358d6c4c97a588bf8b17a5885ea5ccfa1dfc688b73b93d1deae2de4e1323b96e731750e2652e5adcc68a125a851adcb54c805ac2cc2359dd3d438de47a64a15e843a656367) (br 136 (k 6 10 0x22cb54cd2d139829054de665190528e5296a644394666a8426cad458aeca52d25a914c87f2de66b10b2d25414e64ea69059a84eb3652d1) (br 156 (k 5 9 0x133234ccbd4c43fad299c552726698a5293c150d) (br 166 (k 4 10 0x2dd4391c2484a7a94a6a4a666a2c2d0f4352d) (br 91 (br 176 (k 3 4 0x1dcbd4552d) (k 6 15 0x13d344921bc9d3f43d534cc85aa699cb5312b687c8c5eae7091a30d109569094cccd9e869215a343)) (k 4 8 0x9713725d278aa5284a1ead))))))
(br 104
(br 78 (k 4 6 0x4448d22256ac4991623a91a4caaca5) (br 88 (br 134 (k 3 7 0x4694a4f92e88942b7) (br 136 (k 5 7 0xaa82556e938513392aaaa4d649b96e3793e4bd0c2dc6f27c97a1ab331) (k 6 15 0x4cc3e929da822862a25e072524aacab48aa6a93ce42356e4bc6c284a98aa4681a37312169d8774c62b290b90ca50a728727d321dc4c90ea15bc743ba6305))) (k 6 14 0x2224d942ab414d2ad2643a99a56a7ca925e9285b9327515eb22e8993c85c9227566894a94999e8ab19a88a961a2dd3d21aa53089eadc7f2950d35c2d45)))
(br 136 (br 76 (br 130 (k 0 0 0x0) (k 7 15 0x23c51cad85ac681aa76710349d3fb3e2c58a5e99dfc439594b562455392169da5d462c256c2d832ad635ad5322b3b97cdc439252b65e252acc95635b0ee56936ad8cf2b2b1ab6819dc9b2b66f550f2438add643b589462b6ce28c94ac52f5666f490970d28ec949126d625ac56c965e25d4743)) (k 7 12 0x2749124a4589d315225910e6108b2859a2d4a197a0a694e44dd9e334a38598b0919a5ba5e829154c543316129c9c44dd434359e4950d85a2a794a42866198a724c51628f43998ad33ebaab296ccd419b98509b94c6f3d96e51d64564794a55a4eee625d37434b64ab1)) (br 132 (k 7 13 0x2b57aa1142992a451a0a334a3508b72b51b3c92207353e365ba733d27a2789151c9532cf0b9a765ecdd5527b4f5256e2533d5254f9799b614a98d81d6b29927aa4a071d25e9e946bd4a64b0b0a35e89ecbca0c6c488c2948e3254c8bd2657226552c5) (br 148 (k 7 13 0x62a14b72945ba7443505678cf2ae2a2953a62aa41c4a5549e43892f254c2a0a0a4167a990991cd6e2f8de4f88aa3612e990cab72b693254c50d3495b59c9751d371271856e4c95b574e42a64a4f6631b3b90d46d3d969052ae97a869921e5d1c51b22a9ba724ba8d7ab1) (k 6 11 0x75097518a3284975b8974cac48694a9d26a8298a5293a13b46e4aa0a6650d16a3093a1e9ed5d16309512b315277a95864ab71334e46122e2a49d2f82ab56331))))))
(br 155
(br 77
(br 136
(br 81 (k 6 10 0x21d3925ca5ad62be66a9a777105a8f696a9852a3ccf99ecc5e96a6194c0ec874289e5ec878a8ce3b92e456667f) (br 60 (k 5 9 0x99932389862647b67ac4132949fd624f94a30d9ead13e5894a2c6beb5) (br 67 (k 5 10 0x112b5344a1274a52acc533c8b929224f6338b51fd32b1) (br 88 (br 86 (k 4 9 0x22a3995b9ca0699ab27f1b248a5c9f) (br 56 (k 5 10 0x33a2e7f1dccf25c4bd2c4ba979f0fe3d8be3b93e67d9c2f6724c9b375) (br 51 (k 4 7 0x732448d1dc8b1835d62a819fc97) (k 6 15 0x159a18a6ab8f6ada069987b8b9fc5f1b21fc2e2d4d145cf69f0a12b8d63da4e23abc40c9f3d9dc97)))) (k 3 4 0x2a6bd314c3)))))
(br 146 (k 5 9 0x1592354d27b1d4552918a8a93ab93449ca522a2d113b8aa2e87ca53228657ca53b51546b1) (br 86 (k 6 15 0x52e86b0a731749c679b3094b427f655052908bd9595505293f99e4bd0d62276819b294a72b12e4f24a8c351a7b15) (k 6 15 0x8d29417b594aebd30e2a194a1429fc8aafe87b3caf25c5654b4cd3d33e3a4754194a02848b130e2a4252940515918504d16c9731d0d93463b2349d0345d2d23a8ba472940430e028ac253339))))
(br 53
(br 59 (br 136 (k 6 11 0x42496d5d2705e259873f16262c3c9ca4e49eb22acaf2c4b766ccc2c4c32dee62445196ec322d334245bc5d5a30cb722ea3a66ab2ca8edc43d27f5bb0d2c6298703) (k 7 15 0x1031730b4d53143d2721f294b428549505318ea4e91a1e48e12868a0a631d217092468ba5b01a690924e8bc0515b0adc8ea1a2de2e2dc5195ac3458a32c4cdbd90916298c750da5899c7527436b62ce9ec553119f094764681ce498a828585eccd0b9490b40e1325)) (k 7 13 0x635eca5cfd030c2988f24095248a02364a92472e6516e57952188e69c90b21692cfc4f22d0329d8415f11a58f233d469284a61288932bd29433b0e5e66a24264a12e62a54894ab30929697ab25bc4616146a5c4509678994e884adccf2e5b2222acaf4af2dccd80ab456481534a54754184a5a9490f40d154b5296ca033d))
(br 47
(k 7 14 0x214ad5357f5d616534cfa5a76405574eec2b70b121ca385ac642c5713e45ccccfa5a0633e77111562e5414a4d185916b1a4681894c2c5733e772518b28cb714d56bd8cfa585b946ab1ee4681ce41865bb36662f47f33d162867f33c2dd9a4a86751af7330ff0355903033aad465696f331ec14aa34595ccfa5884a526c94254a02bd344c533cb92de168f)
(br 41
(br 71 (k 7 13 0xcd1e52f21c58c9fc18f631a2c1e6662f51d27d1697dac4be8e4044ab64899999eab0ab4059a4a9259e86195667b349521f2fa1d6c33d56475164cc7f3dc8c45c0c09f2185ed94cd47558a3a66ab448ab80915404f622aa39ed3b4b0808fa79254bda1d6e519294b50d9785ec25414a64a1566797a8716a5bcbc679425aa8e230b) (k 7 14 0x284919294c52d879273363a868a14744ac369a40515b0adc5b923ad93351d563d90a569464250d4769681ce44a4b9668f24e5294c56242d0951939505094a67b2512d49d154e5034cd9f58885ac6ea216ad8862ba2e99ac69629645adcc33c8c3518d12445195e489f50d2859b11))
(br 35
(br 71 (k 7 15 0x19eab18c998fe8b1cc22c4f1e5bb5653d99a06a9897d1ccfa5879256163b08aa3a81a66724556e2ac7b42e5e425414c52992885a06a5a1d2f336235b12343d6e8a92748d03476721e4873364a1a2a5a1c568ca68a06cd88e2cb09a22d90116c5097232a023aaaccf668ab33e964a8558b6a5c549d3665f43) (k 7 11 0x1ed390cf112c655c79bdc9467adc2726755c7b4c8a6a72671ec84a1f57568671ee224cd0b33d6f8b0ce1f867888c5b470b4cd6e23081a66721e4cd2c64a1623c99c3f19e439ee2213eb11f44cae4a12556f5b))
(br 29
(k 7 13 0x1423e98a990670fc489164f92e7b588f3111ab55a9645a469da8c2c5394aa7a66946b70cd1e4a35089528e62ad0b733d9a3cace978a34f495334b74589296e27cf46299ecd2552fad84aa5f5b2d856b353d254689134312f84a0268c8d035585b9dc6733c9796e7b16e8ba58629872f19e7907f5b98a97a56168f)
(br 23
(k 7 13 0x92a22218c697c2d7b52c5196eab12c1e4b19291d58539455255b8b7112b1174cd1e62215e594c4a15684050d9caaeb722aad10e3c99b2516e5e90e2ac5b66c443f8ceaba1f2f47d6cab8b12f4cf30cb7889461655a2133b13f0b40e4a27b5b5ed5340c5ba5f4b2a68196c9795a42541928872b47988c2d1f7303719cb76692a97ad633e964bc56518b72f4b619c272dd5743)
(br 17
(br 59 (br 156 (k 4 8 0xa3c5af73340c51d2cab24681856a59575b) (k 6 15 0xa6923456b65b0ac7318c4b2b685a2cab4ed6109f22caf2acb7438c5284af668672dd63110c2e2cab1fe22b9a8c2dccf438b94459a425414a67a19c50add622230b58d734ed4725)) (k 6 9 0x12a631cc3456e6796ca319e51d2c30cf26692a51a2ca387e21851c452f2de166792f334a33f8c6ab))
(br 161 (k 6 11 0x67a2d8b19e61b34954bc2b8863999f4b0e6c5857a589e978ac44a8c4599e3f8f6364cf568669fda244aac4aa5e519125b) (br 185 (k 7 14 0x33c668633dccca3ab7030ce3d91da3a6667d2ca9a065b25e3449e3464a5ba7a33cc31ecf25692b0b0ab5ec5eeaf0b58c93d6c86d2d3b5b839a64a113ead1564f922c32dc1ed2e3f93e5bac4216a3ad4cd4f9625b90b55a1c258c69d85640d3b2d9e4a58869d8fea388827d9a58a7aab19b7b1569ed6c66a7a58972a09572f652435a30b2828599f3b13d55c0e4a77) (br 209 (k 7 14 0x28eaba4f335ed6354d032234b5ac4951155c21dee66b5ac681aac5b92c928a323e230b13e218c691a061ed572de960ee399e43c93ccd2545b93e7b4793d3348ed2d2f158ab8865bb34b115a5ba5f4b16f2355847c44b7222a0a53254be175b) (br 173 (br 11 (k 6 12 0x206979cc1306c3325e630589dd3e48d0bb3aa62c6067b12e5ba5eab95340cf62b0cf2dcf639cec54d675b9865b14b06639a7cb73b8c62788a9deceab) (k 7 13 0x4551d10e668f258c94949318eac28a90d9c8c34c64ab70672dd62a58284f6398b6af0acb76688b3cc44454565623cc44b298942ad2ca9890ba5986218f62d8b745494c967a17a67c945e99e55a97112dd0e4942b666a9c4503668b74a87b2ae87c2d2354e5e8f)) (k 6 13 0x1f4c55349ca8c9294b9ca9ab732ec29a3110cd2c47928cb228e62ad0a333553458b616ec6bd92513d9cc551155a46818b728d254461647557446968f)))))))))))))
(br 161
(br 77
(br 81 (k 6 11 0x116cf14c4959f4519e6f28aaf1fc478fe6714a19cfe5799f472544247654e76c78a14eda751c9e30c7d4967e97) (br 146 (k 6 11 0x4a4d11e43ca528e87f25c25cd14e8e3113d94755c9733c9f5685715f1749c346cebf93ea799c389bc948cea3aae7f2529cb3d32b1) (br 136 (k 7 13 0x30d0d07f245324e89d3d8e20fe6792ead122458fe4b95e9d16c3493b6ca52719889d22e4b9c61ab104b93e7119c995888f25c9892ecf5687f23d6a790cf2f562849a20914f92ebd2b49d2bcb1162d133e022c61b05) (k 7 14 0x529628293d2550a7f12d40cfe6f162cf09758a524e99e2627125c15d2725d62829029d8a89325cd98483f92ebd22ea0b3c3f93ec32bcb580ab446c4f9e915b3ab213aad828f28f11780a5284a5a8a91d45ccf4a52d455090cbabe2e84a5a8ac067219c4715c13e7a828f28f08ecf8da650d))))
(br 53
(br 71 (k 7 14 0x15b46d4b40caba3699a06bfa1e9799c22d3333ddc818c32bd1c22242a5aad15abd295862443b40c4890adbcfd5615d5f271566788b5ea5c84843e026c99f4d58c679144ca755a19b014953d1786ca2280956a5cfd7b22ca644466a7b0132897b1eb389e8a93f04d7b99a4c7f1151cd399ea62d90af4a9524cc05a2b7) (k 7 14 0x4bd272c693c5c4f5b3672cf3f5b86caceb71bc45b3caf4fd865183f91c8bdfd2f6b10f49d5359cb38ad23cfd6e2dd5e13fb3adc473f822d0956912475fd2f5b15a979462f57f17d2e22b3d0cb0d5b90167d2c17c915897a26296a5284a2b3d117b39091f4bf0122b255b9462a60dadc973f8df1b))
(br 47
(k 7 12 0xa32dc9333c4f99e4b9468b09f24d6e519163f96c4f9ec519174fd6e4b9174b0284fe99a4b1729a24cb73f54d6e29ab728c2b4b8df1b2363d8ab13e8b46d77338559173315d1b33e4e105568cb1b0cf3dd2c6c97250952ab5b8115567f15d4b22d2e8f)
(br 41
(br 71 (k 6 12 0x2accf1fc7b13d0322c458f65713e8199c218c346c5e2b8ab27c8b9999f270b6278bd45a3681d1c9faf64f8f61d8d945a9620ad95599eb7) (k 6 15 0x575a98b2745c1ec86314ae9730c672766f0978d9167f116cf04719e4e4b93b52e2eaf12e33a8cadb360d917ab667a2e766183622c9622e963d845b463da962f53c7611167ced4b8b99752e7eb7))
(br 35
(br 71 (k 7 13 0x16e932ced1aa6bd866c302c731865b94725cb72784eadd3e8199e7b1122f6b3d34451c6361274ce9a22ac6ad0f689ad87ba58ec8aa02454d924e5e08ab90bccf2f4b78284baae7f16e9333d9a24ccf4aaac414955599a5793e23655a4d5b15c828f2d92756e414795e96c4493a6c90f40e8e51c4eade662dc5d1b2792b8fe8b) (k 6 14 0x9730c22e971bc674984faa68ba4d6e578b72bede4459f3b06e5b89f2dd61224f621e20adcb75b1863399e579674fc3b5bd2c939452555b4cd6e338de15d2e3fa2c20a66c04d95b8de4f49525cff1b))
(br 29
(br 71 (br 104 (k 4 7 0x22452d1b9ea1ad916a57c0446cab5ba8e93) (k 6 15 0x2dd4705bc752f49d0f6ca5a8aa4a948c54a5158487b22d4b2ac5f3d2369292f296a32b85b3392e89236558d9224cf4149faeea392f014969a2dd7b52c8b2ac5e4152f126cd28c8a364b725ec6ad)) (k 7 14 0x29661aa64fadd170b740c92c5e762dc9f1fcb61259f85ed193d175058badd270fe81a5c6f8d917970ce58c3745d6e28d9e27ab7ad95b2d95b19c6f33c7f4591722e961159ea4ab71be376703713c671bc9733e7616e3f28cc313c6f19c974ce3646e974f))
(br 23
(br 71 (k 6 13 0x8793c9fadad63357b4584f53caf55d234be960b64f09e3614a5793d7b22d56b7237470a3254cd45856a5855d9d038d8b640eae6716e678953351622e962d8b716e3727) (br 141 (k 3 5 0x5c6755ca322eb7) (k 6 15 0x45d6e27a4ca319c6f2bd6f33c2b0575ba2e998ce378b730d9e3fa2c5b9174f9ec0f69f0fc1719caf938ae1272d8ae9f54ccaac28b5bd6c579175b9174b)))
(br 17 (k 7 12 0x4b5b8ce3792e15c6c284955b8ce27c6727e9eadcafada665b167678fe99a2c45a377f0e641827add534985633c3f99e672dc974591b2b64591b99adcb61153649e13916b710d271bc27e459fc435b96d568f) (br 71 (br 45 (k 6 12 0x2d44f916671324f8ca6895c6ca125083ca0a45b64ca22a7f10c5727e3da3646ece09af6a993e9325e45a0a3cb65a2b7) (br 85 (k 6 8 0x9982e4f10c219bc1be7ebda0645a5c3448a1957725d271369a67066678194664f02d261b47f2184f33cf6b7) (k 7 14 0x10327c9392e5b8f6414a32b8b725d471fd032788199d7749c39adc97b5a2c2b85745dec2dd4725c9e338ad1f9052b85b92e2b9062cab4650455356e4ea8e4bb44893dd6c334a333d5719c97458cd25c67ad8acb3af62dd3e8199e404d940c5b8cf3333d174b0c7adc6749d472784e19cbd0f72709eb7b3af61729759c8e9862badd279fa06334571b))) (br 167 (k 6 10 0x1033fa668b00fd26b74cc96678cf4b2765b12e2b58625cce518de54c19f76a5acea9a4d6f5ba671b) (br 191 (k 6 11 0xcf27cb745c5ba6667a2c45e2c4f96e2dd1667cec4589eb3a074b0ce8b8ac2b9464ccd924d6e3395e5b22f1b) (br 179 (k 6 15 0x2de2deb715c4f49946338de60d6f5799f3b19e3fa2c3395e6791114d68c356e15893add175b1465b9174b1860b86e339461251a89c5aa4a61cfc254ff175b8df1b) (k 5 9 0x27c5ba4e8bcec2b56c1b33f5ad3b45d6e27eb75dcfe5b092a7b3f0ff175b8df1b)))))))))))))
(br 167 (br 65 (k 7 13 0x4cc8ba3a992b48b8ce4b90e4294725099588ce5187928d0e4bc6c18d535b8934385b8861b4b9294545ba52a09a325435018586ca16b719c7625e4be16b71014cd1542c829fcd95b9471b19cb621eb725d168f) (br 59 (k 7 14 0x58a0a10e67a667a2e84c9fccf1b1c53143418b29345632522a80aaa163319286a202b150ab4264fe3790ea314b42d6eb09464cd2d23b2923a99c244a4bd9e946a5acf318d88da0b31345094a67243d2d454414cdbb90eaba8e5b83bb3c6c4a5418da7f3980899a9685a72b78688da1c6892984cf43455645b3454a8e4a8f) (br 71 (br 128 (k 6 10 0x10b22cab5bc8d2d28d151055b8ce2dd0ea393fab98b16e338eecf1b105506369aa66aba5a94a1b39) (k 7 15 0x1334b43463a91a5a3454194c6c3463a9aa4694d344a636cd91bb5ab685cbc4cccf8ea5a94ce48da5e62a1e23697b646cb463a968ad4be522cf1b2b246ce62a274cf82cc419e4f96f1d2349ed3421ca3508cf4cd22bd84a6aa0a622a499186b92634912f38a12bd9489355c24d151856e5a96c852850368c94a5a16266ab2674b42e5e518a4cce724a64b0d)) (br 86 (k 4 7 0x1394052524b57125404ff1733c97) (k 6 15 0x94c0415701439094062e2f901338de21d9e4bc6c712ce4acc50d0c533d1b43a7a22f29345632513b51c98a031b12958c950e1431b28f3b52d2ea3))))) (br 134 (k 4 6 0x296a98b11e5059da6711) (k 7 15 0x8ace493a5249e671120a58c6c82882cec9fd2c93cce22415334252748d1d9c85892434562a143c43d9e373112988850ac6360c322d631121f1b98d2411e2f5431d9c82ba52a693a80d1d27206671322b8f64996761962770992d57a58a1ca390e93b3c48a5e373d0c52752933d0e22268923c1947ac86755ece99133889ecb3c6c33a4e4f92ead5890916261b448e97a8f0b168a12a13167b25)))))))))
  · exact (br 107
(br 130
(br 136 (k 6 13 0x16f4fc44e4e4351369a332953c535451f4a6a8b6d5f5299b93f5152986a268cb6489a32cf2f6c492326f3b4b6da989a715) (br 106 (k 6 13 0x952644a49bd457b5b51a4da32a32fc26d762ec5f468e60dabb3c86f24cfe48c9351916ad1325f946b91364c95ab3093489166097611abb244935688fa4cbb51966b7) (br 141 (k 7 13 0x11d5150b0bf1bd599b8a58f93f86d049194f85a3e95a2749091d25595166e2173754e7a89a4e8ea57090b72963e89a472916d4f42eae48d2b69221486abac1208ad25c46a52a5ba93d1f4c12b90b4a53319) (k 7 12 0x119246b2ca53d05d5192b42cf22957e45ae4b28ba246468f11ea28e63295986847c25695250d56847a34d32a2ac994974c90d0ca86add474d1374ad31478ca5c85666e86d045bab3295448ecc6c223cb92628e97361ba9295453d435134c45cd5ed64348f4dd61564accc69ac1))))
(br 105
(br 136 (br 95 (k 4 5 0x25c932dc8f10a47a52a5) (br 137 (k 3 4 0x5392e7f28f3f) (br 88 (k 6 15 0x8acdd5b5251d4c5254344ca2e4a55b595151f9371fc1f3f0b72b495e7d599f87c2f1254ae7e4f21a21b4d4fd3145489294ff6f28e91a4e6f1370f) (k 3 6 0x43ca92dcc52b4a5)))) (br 142 (k 6 10 0x4a926a72fc98a464bae49b23e8994d1742791f2392a642fd1e51cf71b07b3886d4a895468952c48d539164550f22d520f31f4f523465321627f2a54ab7) (k 7 13 0x4350126458c5486a32a52242dcad4691f43cb755d3946c9dab5625285064a8f4fd1f43c92a369ccb4a789e8fc65332322a4488fa1e5fadc9f8de87a3e5fc948f97f3946e4689ca45352314a94a63154655a4c515405195b92927e991325ca5239ade4a282aadbd4754d3f1318aa034f2fe3717)))
(br 95
(br 136 (k 6 14 0x2dd270ba3790e4a8d92249bc550a5b8d94051aa90b707f8aa6d464b91542a94254890e44529a86a3a5d24c989128d5192e4d91526c8b5b902c514a3c93622495234b721c9b5489b23c672152eb1) (br 106 (k 7 14 0x23238a4e59b3d331375f09ea5a86c654a13d8ca75665c96f2915157c471c64693894a75665bd345451949d9e5152794d04ac96e1ac7724c9791cec378ba499461c459529024492a5b9731d0814e9221123f90a9b23d1b529724396f17) (br 66 (k 4 6 0x1b262a3491ac48da1aa514652916cf) (br 91 (k 5 5 0x2c4a514b1d1665291b26e2f290939589128d3656e3723) (br 141 (k 4 5 0x96c744897256ca7b3d47230c5518e317) (k 6 15 0x2464bac48b21a294819c95f4b541464464792a51a31903258e895a535717294c7d370949ad2b4ed5926d1a2e902a088d2063b25918529022d9374b4ec20696cd8b6bda764dc962ea3))))))
(br 75
(k 7 14 0x464479138d982172abb05258cc741371d92a7642c3d3703716ca38ca1e4b49ba8c49a1e52d517223ccf43c6293687d65462363da564da8e961524493662a8c4f9e8389b26299ea3274a92e46ca952a4956b53440ce50e04f8f99e87a8c8f49c6295293a64379522a52767c6d632321e1b549476da4757526552c48549772327f3743c479029562887ac48d91e959388799ea321e324de2711)
(br 135
(br 60 (k 6 10 0x23a8099e91d5cad2a622a91c2e825055942e2e4fcc14c63b2512d85a46b4ac2ac91280b542a6b2454cf519454dd6311) (br 50 (k 5 9 0x2544e966872c513088ab49d4391d44546495114752a153252b51158a268d) (br 45 (k 5 11 0x94962aca364685a2e2363b2525291a164dd0b48cded512a5894711) (br 40 (k 5 9 0x11ac1129236162b28d91860a363a8bc944aaea899295051d48cded52ceac94711) (br 35 (k 5 10 0x2b44a91751962ba98289a3491d5c2de96baa262dcded511b11) (k 7 15 0x609aa88d0488a4b2d11d6aa2289c645b91e4d95a5393a2b4b73569615991a2f25304d518b11518569cd2a153254456289a34ab92342c85c5d1d9286b2551328daa474ad2c462a8e22292164b5416a8c12dd2d8e896a1cb3918b188a7611e4ea1c5d25445a8cb144d1a3309492a89a364a25513235aa28e223d))))))
(br 145 (br 70 (br 172 (k 5 9 0xa316e6f28a518a3af8a357f3e8f0a52c51e37d3c26286d349d5190e59b3c86a6f3f) (br 179 (k 6 13 0x22ea34cd1f4f1bc5f12951dfc33b6ec3a9e37a4f5f099a77255251994b166a96d35499c961a8da6f3f125305399488ca8c956aa1a2ae5dab6939aea6cf) (br 165 (k 6 15 0x14d49428c913063e378a324cb3679199fca428e528123c4fd1f35b164dd4c9d89b2cca992a748f91e9fad6a7c345496e2dd464052ad522ea3a7f1b) (k 4 6 0x11b13a5490b2511d9295b5105e3791eb7)))) (k 5 8 0xaca6475594b68a9264b99e8a356b546a9821333d9c90b92c7511)) (k 7 14 0xa5a8e8fc2c3f885cdc6f47a4e4ee9e9fa2711226544c592a531722694a3f1d11747511518a3c1ace45cd54dc6aa1e961226cd2ca33591d44626355255646aa8267a2b0b0d5608f6598d53059e98c744fe6f113c91722e2763a88a8c872229fc4c8b9313063a889e4b613a871aa8ea22a31aa88a531313133e3a889e4ca1668744c6a8d523cc14c63a889e4df19)))))))
(br 103
(br 140
(br 136
(k 7 12 0xcb90dc7933bfa9cb9a9ebf92f87266858d55150d2171ba7ddc94b064ee66ada164cdbb64c53a8c8fa7d9c8db2291a72514ad236a2d2da3236dda7d5c8294fc986b2ad2bb38cb53d1692a766ec9c4e96622d2e2ee37a3b4546cf246d4b44dbb4724a516fa07d23d3abfc6a0a2623e91e9db687996905569254b5bb17096ca5455385192e528d6d55f93162d961e4bf21d670f)
(br 156 (k 7 14 0xa5c5d1f51d3b1baa394549e474146d0d0af408bf25d4aa38bf4f64686b548f8f659996608a5314c1264a72ecb34789932d534ed3a5f49392c6f51d235593d2fe1a2ccab25c52aa2bf6ac748da1a55a2f0b) (br 141 (k 5 10 0x4f4a0ab29ec9cafaeeaca2693ca5474ec65b16ada4e599275fc8c53a3f0b) (br 146 (k 6 10 0x2af4117e4bb5423ccb2fe826ac5c3767aae86a9744bac8d5498aba4f3d378a9d9d5791c748b93b506fa45dab0b096aca3a247454767e44e2f29) (br 106 (br 181 (k 5 8 0x9ec9c93a3f2912791d0489d1d3b11a53d1f49d5a60c14a7a1f0b) (br 150 (k 0 0 0x0) (br 191 (k 5 7 0x971dc529031706b65ace51ccb25e564263e2748d2557f57) (k 7 12 0x82a2ecb117998fe8f12e2062ea329642e3e10e6b29e8f958591ad1f23d960fea55f8569e47f2fc3c97e9d59d5c59d2725e3a234c1828a51762e525298596747c8fb2c7713abf13ab3abe9c2955994a3a859298ba762022fcac772031f15acb2cc4eafeaf9d1338ea0a85a529d8cb56d672171f156bf23a9497eb34eeaf930ee56d595163a94a0a8b92b1dccb47cbf0794eaceaf89)))) (k 7 13 0x2472954c938bf4f5599492757d1f82a164744acc1aca0b7d0998ea0b4524e989058fb2e45f175323abba6293a0a5fab329ab88fca50b4142ac9d5163aaca4656616566524a60b57bf84ea94859bca997456652a0a168112747e5285daeeacb))))))
(br 133
(br 130 (k 5 11 0x5851b1274b54137b1e46cba49d1752a471f25e6092f9496711c8749dab2b2a2a0ab30d) (br 135 (k 5 10 0x24b674f49394997a66494851be7a9fb2cdd16711eb24389d2ad2953aee9da4f2b24f1f) (br 110 (k 6 15 0x4752d1962c44721c775dccb29e9e53d5b1accb29d1b93a2f2522e4f51b93a7696c04599466594f0d12729d564553a86cac84a3b1f) (k 6 10 0x12f4fd1f45c94a3649e4a49ca795a1a14e95c9d3f9685394b418baac29e9eacd569fa3f4b27eab92b1dccb33b0e4ad2f4fd575590156ccb4f64f23))))
(br 98
(br 135 (k 4 6 0x91ca494cbd174745f94e4b65711) (br 95 (k 6 10 0x89a022750d42c445147f4b9665593a48a3c1bc8bd65234b63a2889348c6f9497d5a5554b62245c67234d2a3) (br 145 (k 4 7 0x11ab31e55b47d2b11e97) (k 6 15 0x11d0ca46a5a8d95a0952347d19e97135191e12da3a7f2955c571dca7b4abeaaaac2b48f475566f23a7922644c4954f5b53d2b47c771468f96855a3d13af92b47eaa97))))
(br 147
(br 145 (k 5 8 0x32ead91e2c4a95fa9f011965f91f311af65a9e5f91f0d) (br 130 (k 6 10 0xaf2ccb12b44a636609bc4be62b09b2849745495e539824785dd455a931575d596a695a4365e8da942aea929aa5659828dd64375131ab2bb392b45894c4cddc9a1f11) (br 110 (k 6 10 0xa52c54d10daaa3696a1f1116146e228fd0495cec5651180a6296a124464a89c5c5397e65a36889594464a95a3f1d) (k 7 15 0x405251e4ac94b1d4ec94a4a9da2e526235517e3791a4b87d2b55d809294767a15b114a6621164bc45394c5254053b95a3f410a9aa29fca5476354586a769289525ca29e4bf889258b91b47d2f8ecb459a762828bc951d24a8ecf531435965055555d4995a3e25252b2cad304d5496270f))))
(br 84
(br 95 (k 6 14 0x25ca71c65e11746c764aa314653a2f1b22e46cab4360a25aaf9744b1bc1c52f238e95920b231be5213147ce7171dc3e8ee9752b2c55a528789d1f52d476624c69289a0292b2e86a7e2629d4371311) (br 85 (k 7 13 0x51c9524a80882aa3312a2afadf13434fa0af3144d2acb089d1d4f2384e11c6e2b8468fecb264ce15eae6b12a2548d98a028692d2f305899dc12e7d2259619cd72b07f22c913384e1b88922cee2b92b496aeb3) (k 7 14 0x10d4951d45c658ee4454e9723a889bc792ae438ce8b88d93a225463cb2d2f23073438ce538ad304d510ea3c8d3b444de19ca723e872d8670baa70ce539bcca8b911404f20f2cb4ac65c7c92c4d2f0f25e8da5227e96a82d518297ca51b8f86a8e68dc7e7a111ab92ed523a46ca51b9594525e88ca6624fc3b9976721c37a1ea719653a5e1b05)))
(br 168
(br 56
(k 6 9 0x49501434435969724a86a024bc3c8e9aa47652898a3214d5928d580afc84a1a1cc92c363add14532cad304d58fa1a4be2705)
(br 49
(k 5 9 0x257575dd4745c43d2d949aaa0a2e23d6f494c18e886a95591be0a8d)
(br 42
(k 6 12 0x22f2d1670f162bf23aa0b750516d8e9ba166d51329cd05294748ec5e4a1571d42529206262829db551780923868d54360a8d)
(br 35 (k 6 14 0x4392f2f1964bc3c6ea1f4745c24e4a9ca6284892c3cab4b652a0a7656496a8287d1c6f13a938e91f53d0f61c65a9e9cd1e461772547d0944d018b92f3560a275668d) (br 28 (k 6 10 0x25cbf474dd4151711d4050d9c891254b192891ab3254050d4c95a4051347d0d6096316c9d2cdaa8d) (br 21 (k 6 10 0x6aa528299c3717e8751d171962af235646f438cb44c2ea1ece21e8e13b1d4154e53d011771f44e2e8d) (br 14 (k 6 14 0x12b41482b2cbf44d7717e659662ccad378ba87196899235646f65d0eab89c438dc86a0265a2643d1c4797e970918ea0aa724a89a0317282969258e9aa9d9131269751c3721e5e82a2e7f) (br 7 (k 6 10 0x43d0515cbf21c5f996972829da5282d5d1751cb193a5984ea046115a91848cb2b4b2305b2175328d) (br 63 (k 5 12 0x96a1f254550912f6e8bf55efaa08b387a5b1d3553b2aa32cb387a8296ca46ac145fa2717) (br 175 (k 5 9 0x4fc5f85347a5c3bddc3bd5d4708f4baaea38dc2fe1aaa8ab32d1e3e99c55e46aca8e274ba87) (k 7 13 0x4a4868870dc7792c8ca3a1eab94e4bc7460a5e6ac14898a72b49d6590155977171aa3554112729127179292545e0248e1a32c91a64c18e913434d582e5c94a464be0a18292e256f8e84eb2cbb8b887ca5414ec439672324687c5d052129c90465a7660c742ce462ea672fcf23a8491d43d056ea2645e0253e1b7b)))))))))))
(br 175 (br 56 (k 5 10 0x2fc8ea8ea0b750521292a768e9254050d91a82475236e8b3878b3375134360a8d) (br 49 (k 4 7 0x11a970ee4ba8282ddc32e5e8fd5c6ea1f47) (br 42 (k 5 8 0x2cc872131d21f294148290555f1e44cb6b18b1439668d) (br 35 (k 6 12 0x12f4ec21a89a12829fe5f6712f1f10f0f2268fa1f870dd2fe5e8fa1e566829da0b772826ea1e9d93946e4747) (br 28 (k 5 9 0x1665f8af6717e770ee971675751c6597e16c873b9668d) (br 21 (k 5 12 0x17e59a2620a7fa7a1e8fd9c4785c8fd5c46d1ca38dc8790e57) (k 7 15 0x475294ec19cb35fa0b2f0ee899969717e871670f09797a1e4be829da0b771ba82a1f5722687d1ca7a3e1dcbf2ce8f11e3ee9c2de5d0f4b85fa829d9dd05bb877ab9131de8e5dcb30b33bd5d0f51c6e2fc7755440576559968f1f4ce2ecbf2c4b31bd4713a5d43a342fccb47eae21eee1bc5d17e4799c6ea0a4169e879fc17b38b34a48748e8e14d1f44cbf4b95743cae1d))))))) (k 6 11 0x48c91c34a0c3d134b5310d244a73250bf56d2b91c24479963890d9c8a560a4b1d24a49603171414251b9592f98a1b05))))))))
(br 95
(br 106
(br 128 (k 7 13 0x26f5f47d0f21eab16e8c89d5753d4364e2dd198f8b74661f2926e4de46a0a9eb6d348ca824cd5791ab695a6ea7a9687cec3b90eaf88d25d37bd8e25353d1c6a225d15294b35b8a0a94b348e4f2f11a5455fa6852c9d19d089e93aa5456fa28caf9189d234ba25ca35bc5c2b32325c890b244a95154e92b11) (br 138 (k 6 14 0x10d45c82a3aa7a3e46e5e8b88e1fc611d4aa31d7c88a5e8ba1f6d04da8d4b43e3e95a1b5120b19192499465994ab7) (br 143 (br 68 (k 4 9 0x1fc64852968f28290543529c4a6c8d20b27) (k 6 15 0x12a9712b1b24c9b1364a9469107f26d2e28ae4af25e46cfea548cb310946ca53f95e5998452a46599ac0feb74ba464d972599d44265245c878e88ba95232ce322ce4e9d)) (k 7 13 0x91927529671910e97d2492aab3716713222a6cac22ea52cc43a2f3f48e329589cacc8992cf447633511133f836a5b3745d36192a346a4e45d494dd3d49c48e8a9e882d4ab245d3d52a3b1944d3b29047c9c59adc5bcbe6624b3f4f51909b5ca4b0d44c4b966ada1a89c9e5293))))
(br 136
(br 138
(br 128 (k 2 3 0x62d3d3b) (br 110 (k 2 3 0x1174fcd3) (k 6 15 0x14b4e51b54d334ed2b13953656bfd5ccb9a73f0b723efe65c5c9fd6d4f2764a6ee91aa7490c5a7a1225b6d526763144a9b2629f4698f45d18acd18a69a76633716d2a4d34e93f4269a9699b25)))
(br 128
(k 7 13 0x17b2dcc518a5193b5b8d35151f37226466765b45d334dd97d5c4666f4f06f5dd2f9d8c643a5248d1e224a929596294cd5750d4b56f2712e1648f5289ddbd974ce4623cb7599bb0f0b114647a953a534ba3151a669bb17)
(br 108
(br 88 (k 3 4 0x8ea5cb311edd) (br 74 (k 4 6 0x8d2a49d2ac3e92e6ea8c8f) (k 7 15 0x6986a1442974712047d4743891926d46599561c4a31c8a32cc8a0cac516698c64d32ea74baa668e98a3888c89762cdd3f45d461cc7f474a323d5625c9b29d6e8d0869754d98a8a2aa3a0aa85168724748a3ea0a1470d5b54d25cd22533110c154cd1d56c4de6293d35231468925d1aa9)))
(br 148 (k 7 14 0x62cc50d4ac29eb241662a2c64a2b4c52cab4ac55a77976293148d534ed7fbd92b14a98a9c9d8c9a7372628c931425132b3234ee6f5714e21b4b4dd554b58a24ca75b957515a72f27e536629b8a2a748d335319294b2accb89c5c295254e87abe919ae89a3e8a73159a4dd199d8d34668a96c3c919660face99b494fd4d98865d353b4b66e4ce1a3362727) (br 173 (k 6 13 0x4fc9390e9da2e9fa7454d772dcc69192b34e9a9d94d4ee4e16f312633726f1944e2e16f3b2af179fb148ba6ec5ace1a8d64fd275349762a9c9fa2e4dd3b18d3f45d8ab1) (br 88 (k 4 8 0x45c9b8b3435273150a315174796f33) (br 83 (k 5 11 0x972ac28e6e4c5138ba5e3886ea74c9254aba963221d2f19c719388d21d525b98b33) (br 98 (br 183 (k 4 7 0x5353b26e9da9ea6a1e6308d22546ab) (k 6 15 0x65c9327e289374bcc69d9564dd198b94d95ccc2de6245d272df5ec9b42c293bbb93fb493f49e9a22ea324c952749b2a4ab4489ba4f4d4ecab5992f830c68b93711c7749d172de6779)) (k 5 10 0x294ab85298c4d9534d2deab9b86711ccb4bc8f9393744e2e43a740859ba5e8bdb5272a53a89)))))))))
(br 130
(br 101 (k 6 14 0x1314ac4b8da6e843d7c5794b5149d131f05ba3238a149b15e892354a2152a6488925d52a706b29d52b68a9a88c93f87f29d6e25633151563a94d25c894555225c8945572d9) (br 141 (k 7 14 0x584469a74d0d993aae2c52e3b8b12a4ae4ed2f5ad5921a6f53a14525195063e6c88f29e2a5d08f6c94e8aa52671414663e46513949b2539c40bb3f95a5e4666e50494a82b59cc5d11e3e86adc29cb76c8a72de2a97a5225ca722a539b2b78fa8d17) (k 7 15 0x1a72b2ac4747d5c91f2b8cab792319531a291f4c5239b88b478655bc8f24e8fc369a116b7a8a47d5ed649d174dd1f5350db08b94dd0d10d2e63e4994f2b16d3b97adc12246a9c931feae4a53716eb94348f2ae5ea3)))
(br 142
(br 101 (br 138 (k 3 4 0x2a5511fcb7) (br 108 (k 6 14 0x1d54d6e91a36912ab12355a749b25c4091949cba37912a72dc91a62288388ae3eadd2e44aa43692e44a62b9) (k 7 15 0x57d1743d2d49c2e4c94b8da6e89745c8749d131f25e2ba1e93a2e22f1949e3e4c54dc196d49d19bc919b288ca4f1fad90f15d274bd1724e43c7c318ea52ae5a3a889fd7d1949e5250438a7292c667a9d2329891949e52ad90d68ea24367a2a68bd44b72731949e3ea7))) (br 91 (k 7 15 0x54d2313b48e4a1fca39ca373f13f8dac24fe4a9e93f868b34e4a58cd7c8ca635709ca4b5bafa461721796d63b58561d8a29b2aba5d1521a91acd165350d2bf254e49ce3c5cc8d362be86d352395c7c4aebe2da768d8c3b655751533a592b52d1b91a5b2f24a4955b4f519a589728d369da371724a48e3f0f) (k 7 14 0x512ad290ee26d2e53c7ccda6255a7717156a589759e562567f1dc972562da9d175191f4ed2b44ce32f2b64da968f90e9594b4ae5e21e1e26d2b4b835dac9326d2b56e4e2ae2e4bd0f47c37a5e8f9dc9721e8ca9c62a7e1ac9b8fa631751c9448eae3ba5e4bc62a8d2e5395b4a64e4c62f1b)))
(br 139
(br 140 (k 5 12 0x26c5b0a52357d2dd2394ab243e8264b2c9f9ba2028fa8cb7528c564ce494a7e649bb25) (br 128 (k 6 11 0xdd33539274b911f4dcc5518e228d1e25d6e8d196388a951846a7a975bca4174a2a534d12e57953396588f8d89cd448d2a49cdb5461648f47d6ea516eb1) (br 132 (k 5 12 0xcb4bc4a4adaca8fd36aa69a473125e4a66337262accf4dd19713) (br 146 (br 88 (k 4 6 0x1ad1f2364d9568f1c48d936b7) (k 6 15 0x11f0b7144c52a69ad6b3a1371abea7a4e84e9b53d3aca49c8bedd55f9481cca4891e53962a345ba724c62a26d9b32cb78f8628b942a7652c9)) (k 3 5 0x5892d64a5331196dd)))))
(br 151
(br 145 (br 85 (k 2 3 0x3ba6ea3) (br 67 (k 3 5 0x12b52c6b23ccb) (br 58 (k 3 5 0x1254c53923665c0515) (k 6 15 0x5890264a2d7b52ccb46c8daae4b91bb391f4ae6e93d345351a6491b5886c46d6264ee4b79268fe9c47d1a52e5446d261de3e99d7c49e9aa09923f)))) (k 5 8 0x535134c53711a4ec9498c552d1094ed6e938b749d970d))
(br 157 (k 5 7 0x8793792c8d3924e64a9e9bc6c8d92b29aadcde46a7a1ea3) (br 160 (k 6 11 0x13143d1b47d4549c6ca2a9994d4fc92aaea6dbd339b856e4aa6cde9e4942be4a8cd154f8f8cb28cb755e1e46d395364f23) (br 145 (br 141 (k 4 5 0x1296ad6f23286a0327162529925c72f37) (k 7 14 0x4cc84a631f4fc23e9fa4f4d4d93743ef64deb6a58a6c7d3743e56b592b2b6b5a9695c7d3f49e72b710d214849c6524052923672ac85bc7d4f4dd27a690d4548964b2c9b8b755cabd14cd16e43aaeb3c3cadcdc5ba8b7708d2067e1128d2066f0909d8f99a9bcc65234c5bd5b4ce533753eb212ea310e5d14c671c48fa2a8cb2cb76482b14c9ba3e87a3c47d2b4dd164dadd6325)) (k 6 14 0x2f70d44d4526e868e3251519b89d4b50d1c53749632226becb1594c61ab709d92a1a8cc7c28c712dd0d9288fa1b255856b65c3c86a332724a989198fa4f1b))))))))))
(br 91
(br 143
(br 130
(br 152 (k 5 9 0xb5aee8b89eae5372e91d91d5c8489554ac264a929bd342e6ca91cbc2e48f3f94ecb) (br 132 (k 6 11 0x4f572a2a529bd5d6105d32d23478ad5ccbc4fe5297abf1b23a3691a56b54144b1478b29968f326c2584e61747332e366aa8b4d) (br 147 (k 5 8 0x1896657928ad932446e7ea2ca45949532cf249d048daaf19) (br 142 (k 6 9 0x86d34d555ca29aa2e65ea6d24a4a5f611494794d398994bcc9b0961868c96ad44ababe97ca451529ab895305ab19) (br 187 (k 5 12 0x4b5514dd1b4bd4d0cb2ee523a962539b2366c255cd5a4899d35574bcd5a8a3345) (k 7 14 0x1374fcaba9b49253695843e94a48c6551236aba2e2a369978aed5e465e5611e4c93669b452929fa9a2375b48d3f2d23c9926cd368ba926e8ca3648d4da2b349fa5e9ba9a8aa5a26f573551b8c9893134965d19a2e7c94a9296a3255d6157d17151b4cbcab9b323a2e54a4abab0a2a9693d5255d8caa2a695b2954d21b3f48e8a4654566e2c5ae9246e325557925f515a561247494668b81))))))
(br 142 (k 7 15 0x14d5accb4bd392a2938b15ca5c23f7a869aac497215132d148f2050d46c8c1fcc54a9462e545354f210357434a2ce51b1913f614a99285d59523ab8cd659ab0f12a238933152eafa461987f15c6142ca7314822e8f229cafa589726ca721662d2d464549b10b51a9cb3588a4d3531264a6a632945e5ec91254e54b4a84c9e5199e92951557145a6d8491c959a126539b47b2949758a5ed3) (br 147 (k 4 6 0x27ed343cc90c943d3d94b5533) (br 133 (k 5 9 0x2de6ac8cc1464879a7010af1cc8b23d4a1aa8d1e6468c99309) (br 139 (k 5 10 0x405094c484ac698a5c79504a2a5298cb43353da0945425aa3cc6425e4a8aa6284996c9176d3) (k 7 15 0x1251464ac24a5963634c4203574e6525893d0a3334b14692e4f4cd69ca49992951405155bc69c248499b452a26999a9ecc69a434a28ca5ca1b4b29a96a1ab1d9d9323096c9492996aba728cd16469ed044b966989015142e593094c6472f1469e9674254b4f41dd262b8fea394891c2491d8e5ed5))))))
(br 135
(br 101 (k 6 12 0x7fb1cad1943411e7f4ce0a8ba23314744c91a4895242a9c8ca4b0b0f25753d5b5274360ad91593c8ba9e99b01) (br 149 (k 7 12 0x2a4912949925c60c73889aa919595b52785a3c34cae46a163b1154c6662b91c8583623c171bcfe1bcae5302bc44c91e6de1e505234c985a669b08a9b32f828a0da5314fcb2cbd3b888b32951530616a7) (k 7 11 0x2c6e629d2d7b1ed0b0c5a5a1607f9dc44d541492ada8cc2e6e22cb78f617d2d3b24b0bbfacc5ca1a1626cc4525216a9d5d054366e9b2162028ca233b2238b24b4b0b33053faca7693c2c9898a9b4366ea7)))
(br 139 (k 6 14 0x14c235cd5f3f8d34165e9f8c957cdc5793f5bd4f5b25c0da6c8e63fb0e8d2361fd76a5a5e6e8f13113e7eb388cc8d0520b3725d1e9b11953a02cb) (br 151 (k 7 13 0x137525253551d094cc66e494d546d3743566244991763d8fe49a9e5629d96c910b2ee6e4788f95997231239b88dd1c95a4c7f598d965a5c599964466e22a3fa4d0b1765bcfe49a168f0765c91e49a9c53b2e564a4772cd375449bc54cb98c14b988da73311268ec35671765bd592154e3f87f199163185797c871fc4749a3e5642cc948e6ed3) (br 159 (k 7 13 0xc92b614b5b6989b496e6a724a98afeb9acc829223f9196c8d5a2caccb29658931518971e59732462a526cc648a9b258b4cadb164da9665d4e224a5aa49d1912988a9a8dc34a5ac33115186a3298e3c86d7e0a336514d928e56bb32c65cce462823261a88d6434cc986c9d090b4946a5c6d7f24665d5d11aca129cc661737) (br 163 (k 6 12 0x4b9a68f2566f2bc16297889aa25c334b188a766aa167fbf888a16c91932334ede1224cb252b1bc5f25ccb57abf37) (br 87 (k 4 8 0x21688b4c6f1224cb2458a5c4dda64bcaccb) (br 175 (k 5 9 0x20a47afeb9acc6f4accb1624a4a52c4c91766f919296a86f1fc479578caecb14360b37) (k 7 12 0x6f25c2c622a9a766a87732e0a2ce173725699aa625cd32b6a5c14d524f0b9b90b34d234cc25cd388a0a4ce4685cdefe4450542d2321691899c14d54750bc7c9ece5fc94a16446a642d3391cdc2471934d8f9b869dfe039faba3c828cb9199229c7748da642c82b1e85a8a399b28d246d30d928e464a491cad31828d522b1142d926f9b842d92146c994859cac9dcc60b3734cff6f)))))))))
(br 87
(br 135
(br 136 (k 6 10 0x2036b62c7b2163751f4f11edbace9392e2748f15a66ca54f2b076414dd34ca7c587b23e5629ca73719a6e92e82acc9ba4a80947939018ca16cb) (k 7 15 0x47ca94551742d011292ad275163a80893ca54582a46858af92e93c751742c85c16c2cb2b4314d3869292c5154ce0a44d0d4c63a80a468b832c06172f13a32c9721ca5864aa51965a9d278e97749e16156813262e59c9745e472506721d27378cb2548f5589d6492ed5))
(br 139
(br 105 (k 5 10 0x1ec3d83bcef265317c6b0d72f53c5d8bb978769da16a70f697a171f) (k 7 15 0x11f4c51944442d3b2ee6e32d1346696af8cb91b244a8b9a26a318a7b19cee17876a787b3588c98b8b21662e8c8ca626b13748e4a8cdcc62d9d1e1324a922a91551924b0b65aac6a9961347d48ad223ccb1b892a4e7118cc536a5c32480c45258c8a74ee4edd))
(br 143 (k 7 14 0x21d5f65c538915488e2a8c63fd44bb94e9bc2d190df2714642a46858a93150b2165e42d27928829fca942d1949d9620a7f2a51942d276ab245d6a231abe8c98a3544a32d22464c5b4892d158d5a527314da972723fa4e8c94d8287f4dd0d2765e5e5093253946646dd24a29c971ed4b4dc53a8f0b9783dc747f42e72d3) (br 155 (k 6 12 0x2b695a168f2cd132169da9c2b11e33a263f0a723d7625a569194c85b2c88884a3c84caccb85889d44c51630b648958de659670b2ee4622a91d450b8284894ea94b9ba14588a168f44da72f) (br 159 (k 6 10 0x11314e2492299aa4af9fc64a4655b14122a2a9c9795a26d32570b1aa929964bcd549522444d5494cb244921bc89aacfe53cb344d2b32e8b27) (br 163 (k 6 12 0x5448b1746b65d64a28fe45a773d14d3052b558de69b34b144c48d674c491cad4b558ab968548fe62a172b52531649ba2232b53da634e272f) (br 167 (k 6 9 0x1132cc69a1cb391c65ddc6eaee7720a6ea9c3168a48a5c85a0a315222acfe414d5444cb4068a53485a62a9c971a4151948e6727) (br 175 (k 5 7 0x2cccb1dd7725c42d6765ab6504d54ed0595a2727) (k 7 14 0x1053741a79714e56899963b91e8712b5cd136488aaef2b699baa7196538c534d2623d135da5c2e733045dfdaf99c8c48a476354c9765848b4eb629c6714cb312ecb1a64ba3e56444d54144b9926e9a72f89c9c82a461bd232ac97548ab3f92362862c4c4717c9723c88a9da6494cb166959974524a658ab32e8a4912e9195656c937b14e8098a911567f2326ea4624682b2d1355cce4f67)))))))))
(br 83
(br 139
(br 143 (k 5 12 0xb14b4a524d2e828a5c952f26ecb64d4482a6f0b192c5273192ae42f2692a5ed3) (br 137 (k 5 11 0x28d2523a4153734e621a8d6c593928d5762cfc8e9274b6ce358a362d3c9d973988d6c598b2f) (br 140 (k 6 12 0x10f56d3f53c56d734defecfa1e175055567e56d3b52e9f1121e5151eada9e23d5588b2c60ab6a78815652944493478ceb753f3593faa93f62c94474c5a794b4dd4f47a7f39) (br 128 (k 6 12 0x4bc528f64ba2b4111e5452f3714a8a9830f05592f6753d0f27b7393a6e4d8b15050985b745691b49d252b45fa7a1ed3) (k 7 15 0x1414e5154b426d970915a518d397b5ec7ade47a1e4750543cd3a78ab1eee62f69b5444ce2282c9c82aa596182970fe5badcc44d9a68590b479154145fd0f21e8f4bedb1134e63372728ea164698a26442dba5d1d469c748d56d29ac83d91e26d8265aac65155a898a93a5c9ca528d1558591a939b298b75023751560d5b4a622375152528aa1662a8c51c6d111c485b2d9234d2725)))))
(br 143 (k 7 14 0x24b5149cd34644fd318c9ba969a62ed1e24edd11ed3928c90974cb12baa73192a75149d9612e9c8f319232dd60c746986ed44c5296d38ecbc4251d2830d6ea6e46d298c88f2651d4e484cbc44c95a647494c961e23abba12a364c2c47a8a9b8ca8697d5ac4ba94c96588cae50d131466d66f0de6e92e932958228a89ca52725aa7a6f7742c85a4f4d24f415ae362e495976a5b4c69e950b2965dd465f05) (br 151 (k 7 15 0x4152d1baaaa82969554b4c934e172522282cc4a7a5b0d10d267116ec0417637aacb982c4c659460c99bb0151d3346db49db14456569db4c9dc9e222a498a1a89b4d512772782865cc465c950d1964c983138e8809ba968dd3049ba9627ace4b5924a4051595d8c55656629673b49e170f) (br 155 (k 7 13 0x2174d4ec8dc152917788a824467694dbc196a9b655b8895b2eccb9491b56d2b246173f15b4fe16a9d3c8d86f21cb18586f21e0a94aa68f14a2aebad657d2960a658aacac5b1ed4b252cb296dda32629a74754c629a68ca4f3b2324ee5a8ac2e22364c515510eb3306b30b0b3456169fa634154c85ca64b0f) (br 135 (br 146 (k 6 10 0x20299a8b6b2a29ec74a2a7a4cd0188993592ce89d4c4f63a95d049988cb2d9288aa7290b3a0a5663da799941a5a522c2b33764f0b) (k 7 14 0x2a65591e86c7482a57292568ca030b15726249ec34763c4c50d8ca4f6b8e96b5845766d8f49e0a2530146616cb0cb2960aad2a6a294549d7f32d3b948999333d936a5d9c93b2c6ca2b4f129b3996a7d1d3b989196e899a9f2d4a53b808c1e9dbf20a6f12799a2a8727ea5e3c55c2d3b306aca16554899dca65711)) (k 7 13 0x1254ad1114588cb425a8f88b4c929826594f5fd3f88855d9a89c468f1916f56cc5b3d548c93d2ce4a4951940495d1cb7cce2341222658dec92b73b17b55d33608d911f338887f23d960aecda773d8dc143248cdfcfe5fd1e4650d9fca482ae663c874790d4acde19269d05055ce9e435494ae7f0b))))))
(br 135
(br 67
(br 71 (br 105 (k 0 0 0x0) (k 6 15 0x6c88d44aac8523291254992e442ac442962ad09b589729d0aba6c7b9b8ad95a3e37085589725690b2349b4ad564f15a6a9cc476161d95626cae26d3aa3)) (k 4 6 0x1051563facc1671155e8e9b1ab1f))
(br 63 (k 6 11 0x8aa8c958e95982b2c26cb38ec95170a3659671110165a3ed523a4ca529795a24e59c7529929294bdaa3560a4dc65ad685aa7a726e6592e93cbc559625717b32d0b9bd1e221ac7b222aba6e2e8f) (br 55 (k 7 11 0x4361c6592ba78a3b69198ec2c699464d93a32d565895c658ae48e9e8fd1c85956166ab26d7b42e9e8fa5727111c1a8e4465e8f94716251d656d49e164be0b3713628d96898b3274a52c48632c9b44cae2c2cb247250c69394a51b563e97) (br 51 (br 71 (k 7 15 0x494d52cccb222519826a8ab6595cebe1c959965992b85882a1691d3d2b2bd5c1625788911a09aa82a52a9cdc8285ea9a46971669592b2ba1630669c450542e6e4befcb095a42c8590327929056ab0e4b92babd7c42d676590b48e9e4a66f4714f809118c87142e4a98951464c542e6f17125858d342d8725e562ac8b51ca5c2e6f2f) (k 4 5 0x4d99632d2f89d1c4d905898a657)) (br 47 (k 6 11 0x34cab2ae88d1d2f09293695d6616a99114a5933568e42e5f3708d11aa5264b92ad9628d3628c739bc5c628cb44cae26d4f146cb25f13a390548c8e903253563e97) (br 43 (br 71 (k 5 15 0x1375871611b4662cd3316ce35a5665aac9b27485a324d98a4ea8c4b9a6609aaa522e9ba22b1) (k 5 7 0x444a347cc111547d2a306d92260a51b2c65a7682a4b13)) (k 7 13 0x29e8f996274ac8fd1d5f1672f123af87e2ce5e32d1f53cd3a391c51c47306b788e178fe2297897a8f5985a0a93cdc4c51a5c95642c8951889274b118c531cca39b825c2c559aca32167311e9f171054bd17478a68999653c88aae9b12a51b2d13a3865c750548c9188109d8f8ec9482b563e97)))))))
(br 101 (k 5 8 0x12f2a45295251d6c8a9b24795c9891e9fd1c5193a52880a8c752751a4b4c9548d9406331f) (br 143 (k 5 8 0x47c9426c8fa59371cd23ada8c5289b16c7b518874f50546576d50f65d901294914db045d8f72f) (br 137 (k 5 9 0x4fc3d9569fc449fc94c105fb398b4f24b5f0c511cf65d9572f) (br 73 (k 0 0 0x0) (k 7 15 0xbb60d1ba7a3c9788d14658b152729e7f47e8ca391e5f11e2fdfc5da8e2ed1b52d1e5307f2ed1f8b18b1ed1e2f8465768da968f29d9c0fe8f55b06a5dcc3fa7e1464ca4613a22bb2945292d4b1ed1f5b105478eed7abe237551f451983313145196282a3e9e1833140488c64519629ec96fe354c1c587f63d5f53c8fb99196bd5f23292d3ece1311f4c5519fc629465f0bb234c551a0a58a3e6e9b))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, true), (95, false), (99, false), (107, false), (111, false), (109, false), (105, true), (110, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
