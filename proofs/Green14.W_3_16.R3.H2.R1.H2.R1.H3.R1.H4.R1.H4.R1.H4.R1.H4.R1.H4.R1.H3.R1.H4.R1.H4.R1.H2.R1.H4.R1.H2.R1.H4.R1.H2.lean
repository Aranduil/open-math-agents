import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0xc00060000000000000000000000000000, 0x1fff80000000000000000000000000000) := by
  exact (br 92
(br 144
(br 91
(br 153 (k 5 10 0x14750d4d52c5793e9fd645793ebfa3f7713facdb49cd8d2f0f2c7a8e9792f68a7f4f) (br 83 (k 5 9 0x4bd3f29e42ce67f13f61e9e17c83cf8a1d3cfe1fd3f53ede4fc6c4fd4349a62d3) (br 104 (k 6 14 0x5653551457996429b36d0fa389225887d4c9aa364ea2652b1d2b29a8af32cd98e90a5d1b221461364bb4d2f26c89558cb4564d5309628aab45895a3a90add) (br 139 (k 6 10 0x58c9b1ccd713f6c9926ba8d2321628579ada46c708fcfe165e531b5a869195665b4c4e54317e9e2734f67d433f94335e7e25d3f1b) (br 76 (k 5 10 0x11935aa48db9fd3c6356dc0b5a8e8c735cdb31de48d9362f2a1a4caf6997a4bd1f6592f649b76b) (k 7 14 0x2db8526d371a6639e4a198c47d4385cfc5651d50e922f4adb6a325b48a5b4dd29d04858d33c94352cc62b53935431b5a3c91453a0de4364dd57a366998e5e5a9605774656d58c6aace56a87595146ea32b6916825e5430e64395e6f29dac5b5311a65798c8a93a792da4d6c298cfe9e2bd1f2da274c6354f34fbc8b8897276f2c2897256da988972acaf6ed3ed67d))))))
(br 140
(k 6 12 0x2cb592cb316b535272ded14265393eab26bdf4a2e346d9926c97b6d0992bc97142a7b58ab27caca62d59991f2f4cb2862e68b34aca82a29b6a1a3edd09932a824894126850d64b54c5929d)
(br 133
(br 104
(k 5 8 0x96b34d725a4aac266c744f9ae4546135d5eab25e9fb54c9)
(br 110 (k 4 7 0xa75654f14f3f48d2f15741) (br 188 (k 6 11 0x47c53d4b9a8ad5d68233673810e64ba366998e48d394b7024e5234d52dd691f27f2e630a75e8d3589566a9e48fa6aa0a876b) (br 164 (k 5 11 0xaf9fa46b3a8650e8ab1ab36b14d5667e91a5f4f29e8eab341) (br 194 (k 4 7 0x1414b43356d9fa8697a5b61) (br 200 (k 4 5 0x409924d254599565e9936d) (br 206 (k 6 10 0x5b52f11db09ae8fa86b3c5c4d6c2c09691b66cdb67f4f27ea1a5a9aab6658d3364cb2655936cc9b6dacb5) (br 182 (k 6 15 0x11f50cb3166d70b4d3d1734ca759cb36698e2652d6646145dae6cac44fd438b94ea0af4a19ae65aaca5a8697a5ac9) (k 5 10 0x14f45ca713f6697a8e91d8b932284b353ed44762e4cad6a79f44ca9e95)))))))))
(br 105 (k 7 14 0x48c7b12e6b94f1712e3b8fe6584d99ca35794eab22eab96196a1e3b95e4b4cb1dcaf55a1c2e8971fd5a658a31ec3d9469d15453ab49558a4c498ee8f95e282af29cb355a642ccfe2f8989674f1f4dec78b397a1e2adae4e54b4bd236392f2ad5ebd22e162d4ab74f63c59cbd0f43a3ea18935393f47d2ec922e55a461965dc8c4aaac9357897a4cb32ad1753898a1f4754d174bd0ed5) (br 154 (k 7 14 0x8bd0d672cd1f5e456ef245d416e89f4bcb1b09a34519629779214cb3357a344c75884fde5b65b4dd585925e5619cd3ca096acc8632eef253cb5b08ab6e5a2d71b62f58f605572beee2f32336f365b4d11b7792af61a9a83592ae4fea6214ad1c54da591753c5ede64731) (br 182 (k 7 12 0x27c4fb34dd364bd324db22e4f8c92c646262c721ca76d8af55a6c3669a249324286c99b4d32ca312485166994d9548f96615f2f45d2327e862cd5b50db6711b68f96614e4cb6c53b24669b2b7af6867f) (br 63 (k 6 10 0x13f5345d2336c9792f48cbb4f9922ec68abc8aa725da7c975585da9c9f6dd0c50ace59a3e9889fd648ba366da474f25aa4c746dcc687a51b636d1748d2f2be8797) (br 56 (k 5 11 0x10f27d1748cdb15e15ed5344d7375263553222aa5b54dd4f84d8b6af3757a27db743) (br 161 (br 42 (k 5 8 0x10f0f29f1b2af25c26ca116c42aacdd5792d3752e63) (k 7 15 0xd725c91abc919b69b1ba6c99abb9495e63a326626d8974c4d753c6f5bd3f1564fa46af47cc7a52466da5e1dc972bc91b5f4a2b13f4bd0f539ae48c930bd454c6ab5787453ca9ade99cfd2f43d4e48c930d1374c6ab5793f6b8e414731aad531a2d5a8f234bd5e6d8976b93f2ec91aa69798d3e47)) (k 4 7 0x10f21e459769f2469713e55abc9895ea7))))))))))
(br 140
(br 153
(br 152 (br 102 (k 4 6 0x1ec9f0913a8afc6a2aab13ec9) (br 78 (k 1 1 0xc9) (k 6 15 0x59427c2d4fdaa6998e64a733d1aa3d6f46389f2dca54e4d331e7a1ee749c97464e34429528aa72bd))) (k 6 13 0x2b2beb1a5258d4559a2de8fddc9fa9d7a4e8bd336e2a10ac9f4a150ee28fa04aca3e9112259a3e529039118935575a2945b693bb1a8631cdd32c9eb56b3411595055d3e96715f8b50d1f6e99ad1))
(br 141 (k 6 12 0x48942991029a922b89665bd3f27d42a1a9c5c67a4eb2ab523e9fb224f489b893f4e6c2606cb5d03ab1aadcd5374e68ab195d5b53dac8c2d7d1f1baabcfe77411b2514c944dba2eb1aae99ad1) (br 138 (k 6 14 0x47d2f09327cb75ad9598931565422f6b5b2b314ee863255959a9caca64aca7ad689aaf495c691f565bb411914f54b89a92aca3e9bd743548598acaaea824edba32d316692ad1) (br 156 (k 7 15 0x6da76a299aa128a9dd0cb32765bcc460d6f4f565a989fa8cbb34e8e3353159eae4fe8628eb7cc4afd868b171653663a3657a66e540e230d862e2f4cd50b2a990711e85a268ba3e8893672a4ead417aa135d1d336e2366c35d28a9aaba28ed91b2db2f4cb31d3b8e8b2d151d50dbb41) (br 165 (k 6 13 0x61d6b575c126e6ab449baba8fd84b59a3312629aabb4113d5ad4e23abadc569525614d5955a961ae8dd6355d365a21a26e9b65e9ab8d13ab513ac7366833f) (br 171 (k 6 10 0x4ed41344a14c53d08966952bd1a2a0b54bf93742d5e4f53742d3eab2ce509aea18bd2758d4f6625ad0b8fa6f3f) (br 174 (k 4 7 0x2b6a1cdd1f48d3d23a2ecdb8fa6e4be7b3f) (k 7 14 0xd109d4f54a5db266696e5eb1c8fb4ca4ab2b0ad651ea6a1850966a1cdc9dcd52f8597b2e66dd4d6b50d4928b678f8cd27497e2d6750eb62b6a72e2b52e2acabeadc5e7b3f2468f93756d8e5d9412acbd2dd5e23e7317d3150d5312e4c54f13156d72be7f6f2c298898c5ca1a9cb59f8cd68da434662a0a6e9e8515336b26e51662acc5c8e9bac69b266b444e97a6ed067f63))))))))
(br 156
(br 152
(br 137 (k 3 3 0xaf2a49fa5ed3) (br 145 (k 5 9 0xdb2ac3fc5c31cb569a966f15f2dd8ea5a7d2f2bd33) (br 142 (k 6 11 0x18e9b34ca7947431475bd3fa7e546119669a867d143a7a2ca9a869dde46998eb19634d96e9d93ba1c5c4d9a6b5) (k 6 15 0x18f3b159a9d3c8b4cc4fd36594bd29a71b18af97c7f2a658aaf4f4fda6548d32a6e636d6e192669b7576ad652cb73a193f9d99f99c5c8bcbca79371633f5bd4f4ee2f2d))))
(br 160
(k 6 10 0x2e32d4d53329a9ac6c10d7731cfa1e4bb32c7453d599693a5cd3b4b63a47547aed84b1a8a8eac39112da78c75863a9da7e97a66ace14978a3d3d3b8d9434ee3add)
(br 88
(br 153 (k 4 7 0x4d4b734c5bcde2fa9e592cd43) (br 139 (k 6 14 0x6751d4b442daeb3a86abcf434c6cc6cd731d57a78b1aca91aa6d359c6391cd72c66bd7d43378a150cd74fde42ddb2dd) (br 83 (k 3 7 0xd32dd0b4d52d4bd13) (k 5 15 0x32ed69771d44d1b1569d93235e6f34cbd8d8c2638d331d169ba5a9aa5e89aaf4f))))
(br 64
(k 7 12 0xbd2caabcf48da5a918c71963a4746a569134b489aa4d79edc45499acb90b35d4365da5b8e142f54256826a3a2a57aa19e8d7c2e44d28e25b95253da550ace6b866c6ca7cb53527723bce04574cd8d917574cd9a84ed635e62f0b96a5e18eaba5b4f35ccd8a896a9e979af0b22a26cd6261f4b52543fa7a5a9c63b61)
(br 80
(br 176 (k 7 15 0x4752d4bcaf2168ea6a96a5f4f44c9aab228c545c69e8b1151d69e9923b9523a89a6a96a2b791562dec755d3f858b2c6d574fd7354ebe31d3f5b93f55e8622b7d4b4bd2766a4d65f1726a96aa69784ecd6268ed749a932b5) (br 110 (k 6 11 0x22b732bc8ad25573648ba5e4ee464d6268d8a78ee848da2a456b22a6268ef04214a31c6be4553f46d6e54933a1ec48da5e918a78e93589dc489b0e8da4781) (br 188 (k 6 12 0xb74d4a2ac68edbc85aa646cc78e8bbc6d3552c7f4f11b474ff5f26650d3542e9e42d43b78b1b1c66c6d4baf9bc1d4d94553d4b5813e8bb8e8c74cca95e99a9f16eaf) (k 7 12 0xb544d0b2ca85c6d154744b52fa79325ae04575174cd6e548b545e16afa873d25a6688badd5f50d0b23a899c4a99edc42f742668bd24cb73253a4b49d6ca2a50d5f19263a9c2969e8b2645eb0296aaf172d489d75339ee44265335b9ae3037b9e8abd3c4be9f49858cd54a8785))))
(br 192 (k 5 7 0xdd22a8d88ad3cb528896883792cd924f57d4b6b361) (br 176 (br 40 (k 5 10 0xb72ca5797a7126a6996f67164aea9e85a6a96a2a4ee2f4316ad723a85a6a96a5eb3) (br 32 (k 3 6 0x8e9ba995c4c91ba71) (br 24 (k 5 11 0x9aa3697a3a990fa8b94e5ed0b50d3527cb736d327111da78458b9132cd4f7125a8e9324b54f59) (k 7 14 0x46d1503b1d2261f63a1fcb555e86c909d2253d5eacaa489ec750b4d48ea172d4bca1a7b170fb13649c49787159e3a5989ec6d3744d2f45533a126a97a5a4d56735e260d75bafa529b65a9c63b7114f9692d8ed645e9ba96ab22dc9f264bd3243a264c92a92f4552d9a8a722e53a949f22e53af46eb6cb51965797a9923a9aa5a97a2e89b24e221)))) (k 5 10 0x16b2342d2f45c6e9b71d3346c93f4be92abd3c5e53d3ec4c2d6f2d7))))))))
(br 108
(br 160 (br 106 (k 6 10 0x4fd374bc4fe3699a5e8fa2f3b13b4dedac8b0a2bcd343ef29ec744b6364f63b5911fb6b229baf28da3b45) (br 166 (k 6 11 0x11f2cd4335c97a767b32c3a8dd408ba4893ab725a9313654946658753749d5ba7c4d8f61cc972449d5b8ceb123aa2adadb) (k 7 13 0x8fa3a8ddb49ba2a87a67855249d93f43d159ba669785125acaa9430af4db14aa134439a965dac7124f5916156d374529baa12c446d2f4cd0f2c6daa4dd7624926e99a5e276aca3b3d64499e145ede4dd27ac29ba91347125d1454ee3ea193b8594b4fe5e9b86ba3f6f4ec9da7f4b2ee3613faccb57725a6ea7f4f47d378aa1f61))) (br 176 (k 5 8 0xd1226a6a172d4542dd1713b8bc2cd196aa645d0f50e6f59) (k 7 12 0x16f1d3749d0a19e9378ae041aa911c58128e445151d4b69e50e6650d334bd2d43d1353ac4a2a5a498a54f962d108536cd50ea294db4292d6aa84509ae81c893d4553f4df0214d9ba7f1d4b48568d649f9234ce7a96a8a0e26acb54d374a2cf446d6352e6e8f8d12d65aa2c7693712e228b026889994e5adc44bd2da794399869a1eb350d4eb13469369)))
(br 160
(br 152 (k 7 14 0x13f27f4b5ad3b27eb1ae69dc5c5b9a634e2f33147a59571b7635cd3b8bcb54336263a66b18a5a7eb1ab49dd6848ab4699c41a78554ed65db02d55867a296b757c6dd0cd3968c4ac2bd0e248ab4651d71b152c663aa69da9652cafced539fc749789ba589fa1a670f) (k 7 15 0x5b54d3751d26ab08b7a165dcb54b43d33a19668fe3443f0224952474eb7918d5347d3769e4b5374cec647d431f456cb54d16edd5267614ac76350f1e4918ec5469a8657cd38aa1628ab78fd9442d5a8f896da5810669a46dba87a3ab1))
(br 104
(br 172 (k 4 6 0x43d1327f1d1672d22e9692d9194b8ea1f31) (br 176 (k 5 9 0x1439bc745d4d42869558a2b2d0b6a873558b3442b749d91543edac694b43e3aa68ab27d9b31) (br 180 (k 6 11 0x534851aa95588b12d6f28acb411d1f50cb758aca8aab49da8add13244d62cd10a4557916eb156b1a2dcd32a65a2c59b31) (br 184 (k 6 12 0x669bb4528b1d0c9356f228a61604429e5632d13f8b854c5d439685793e5b9532d4ce461a654cb63e8e8d31aaa987cc55d) (br 188 (k 6 15 0x515334ed2347448d778e99a9dd0c9699a43e3aa2c7c2e99ab31852b43996a762b66ad722a8ba46a28afac61ec554548eda2c71a5954596854cb69a2e8b1669758ea1f31) (br 192 (k 6 9 0x4b47525a9bc54515623a92d3362ad706aac5459699a2eacc59515698c6962ad1754d9a9234556e6355331) (k 7 15 0x56c551748edaa296d636ca2e9652c59a52d658e9453354b4769b8915a42a9aba975a2e645ba9a5366ab2ee48da5e91a3a968a942d354b63e3352f4b5452171d15285a5a9ac7f3a4d44885b1d174a2cb4cd5987f42d151628acb430cd5ae2ca58c74cd26e99d8d77266b2d153ba1965334157152c55a97a1f6d4754d4b66349)))))))
(br 152
(br 153
(k 6 14 0x27cab2468aa764f90e53b5457b2c53b2491a768bb1c3555e4f8d55594a2ecaf65aa42bc4db1e46a9a8e1fca74fca947e2ed329e8f89f8b93b5ad6545e2ab722e96a1f43)
(br 139
(k 7 15 0x15344c658b78fa26d32a66da8cbb50cb2b02b9ad62aea68f9352a6773f11f6cd530eef625ad66d9769d85dc7cdb28454af68b630ab4b93e6391348d4323ea7a7fd966579a2d5c55d4f6998e5d89f2b27b66c63e2c26cb76998e6bdac5192c639ae6aa2c54aec5db6ec626ca934e2653e772d06dd8d46b78cd354c919c7325e7e50d762cb4f2ed5929e9f94f5317b436995754d8f15)
(br 90 (k 6 10 0x14544d5752c34e272d15697c3c2bcc734e8ab494d276ae26c712a4d3a594326cd32a65b2313fa1a1ea58bb4d9a71d) (br 83 (k 6 11 0xd355d4b4fc39a9e57a5e4f92f27cafcd8db31cd33271a36c698f76f1518eb78c7a59535acb5b6230e5469d3e7f1d13e5ad4b55a5f0f) (br 69 (br 188 (k 4 9 0x1232472d44c34e46bdac6a18b1b5c3d1d2d715) (k 7 15 0x12f29691a934f2bea3af6b1a8623b6f47ed70f063cbca536c69aaed715296246559b661b589f3ecb451e1ea2a2a2a48fc3c97c5545b5f344f646a7891a3f6b8782965e6d9576b8a8d396efc8fa2650e1e44e2aa2ec448d7369abe9aa2abdac6a991552c54c3c6dacaa3a1f45b5e8c91aa652d5751d1f48caf9530f24745b5e5497aa648d2f2aed787)) (br 48 (k 4 6 0x4b53f246b1a870f2969fc74a9953aca9315) (br 41 (k 4 8 0x12f8ad2d3f55d45296abc8c559b70f) (br 34 (k 5 7 0x70dad5aca9a6aaca93152d70f29234e3a8aa1f3f) (k 7 13 0x11521e9fda44ee045689d32a44b7ac650e1e4ee7ea2ec469abe43d4bc4a6bcd18e91a96a28db6061f7924696a7e52e3a4d4d350e1e277590f2c0da62a7d092b49228a94b55c6dc3d45b583ea3f2d43c2aed7151092d55d0f27715c083122a492a54a2ad0f4567e0d0af31e2a9fa8a31d4b1a73f8ea1e0c787d2c5ed16461b25a9f96f52e3a36cab879613562a2924650d2396aae2acdb878b74be2a54e7e37)))))))))
(k 6 11 0x2cd330d45ab024aa5e99c7d4314e5adc4a7a7e9694f611366393f5ba169a93d50d354bd2d0c31d538bd3351d4c9155c52d4d54399a848792234cb750e662cd432854eb1))))))))
(br 108
(br 107
(br 94 (k 6 13 0x107415ad172d5b5272aea2e7122c268cb9128288db4b595e5ac4c1be9e8caba5a921235914c8b258a8349161504fa329633d) (br 91 (br 80 (k 5 13 0x4e555096935a23796a4cd240da3cc6c333fa96398f623c7b5d90b48d5e1dc7b51a0c8ca9271) (k 7 15 0x7111e3897c90a0c90a47a327647d062f92d4e6b70d1a23ee74276d1adaff790cace959269234bd1f86e445a83e90a5ac852d68db42436d23c6b2cc83688824345296b6d0a4833e896c85114e4e3610908d64797c836889b5516d5544d20c4bcee5f25e419ac96a5e8f2cda225ab52449911a429224cb44e22cd244c8b0d6c4d20d6d3ecf4519361f54a6890a4fd1b4551a49891b45220e24ddfd1b5253b19)) (k 7 15 0x23ca31428589dd455f50d0b6884990e5190a4bb453d09768c35a6b126c8c942254a15056225c9309a50a95a2b314a46932b512346885264af43497699364bc4c8bb23116871428cc5d4abb18e9ca7a1a30b2ccb550d3d589369f)))
(br 137
(br 104 (k 4 8 0x65a1649946af2a4b523a42a22b1) (br 110 (k 4 11 0x4453351952bd1115e9a6af25ccb2ecc9176b1) (k 7 15 0x2a22ca046124571139208b29512f9ca2a9ed851105a95f513e9c4246ceaad24584915e6928914e5a9525d9622a5926aa842668ba8cc70e2a75e8bd5799645c8748d765a85e9224aa9ca12a45eabcb532d265e5175ac97a768bcccb56495552545584a1445aa14f3f45d6b2d5b719)))
(br 142
(br 140 (k 7 14 0xaf6a8babad056922f3d122c8a821247168d1417c9b2bd374be7f5d0711748517657b567f510b55aea2a49755c589ae95d51da20bb3b2f4d5a0941a2d2c539961babb32cb3529264493a2ec935a86ea9489274b54f9b62dcb3574b5648aedc4510c4575026ed057b39) (br 104 (k 7 15 0x42d1e25e651546d43a6479092ac8ea5455d564bcd05154c9f44fe829693fa8a041ba7d4ca344ca9ab68a1acee29c54d266924b6b24b6a291282a4ad416785968c4872d0a825d6c44ba2a9925b4da493b5751548d2dbc9895d6e243d2da88a1967374b6b2a525a132a68aa5aabea2b88997159d27e8dd36925d6821259d12e3ad254ab1) (br 134 (k 6 12 0x14790cfca8ae2b4ab33d29e6dce53b1764491a5a93216e5d91351564996a8a1485927d0b13548d69932485926597687a1c50962485596a912af162599a629c996493d226b291) (br 110 (k 6 14 0x9b53b1c1f45923682408e29081f58f4129c7b50adc2348129d6e97a46459218b90e45d3ebb13f515499084924499a0844c867238af44e57a45d76b114e29cfa2f53242e2ec9) (k 7 14 0x2d4af09b17c875e99664c8571244204c916579132649c6a2206b23092227271246e25e5b162459a0cf4b10a75049a2ecaf244ca5655f0d52ed6ab5a2f51504538e3439e95f50c2bd4e4c8a72369e5ad273a21c911150ee7453916a093450d1b539164c96a46ed68ba833dc89412e22663ece8c9a1d270a11a6a93b8515e6511529c3b9d159bda82a8abea1cf6f2a1)))))
(br 87
(br 157
(k 7 15 0x85a32cb18ea308ca7d67a5919b1af620c932051923491274a5638a1294995d88fa4648a7c8a91488a1aa1cbd0b68adc2a54342da25dac44f8963197691a1658926184509f56e5992d48d0b24d6ad5059d04b5286a78ca9248d1926ca76e912bd)
(br 172
(k 5 10 0x525793468a87a73231895454f91a1f330d15b9125ec8515)
(br 177 (k 6 11 0x65cbca9a7c93196b5a8eb717a8fc2cd9aa214b9b0cd6b54d0e54d2f4f9334b51f4458f4bd6b5b90d465264361745) (br 182 (k 5 10 0x24c2de96a9ad72f51ca0a2a97a6f0b11947e8e498a0a434b5ce5eb5a86486a64661745) (br 187 (k 6 11 0x48c872f64553eb742c344c7354bd2964643923232a8d1d2f4f96f5ec9b5ac91a5f4b26f435b92f4de1745) (br 192 (k 5 10 0x4dd4f24cb714554696459768ccbd6b1a29b9418ca2b0b2a28c885d166e5467a87a7323) (br 197 (k 5 11 0x48d2f246b742ca9a96a1926554d1294cb91ad65ad6e5465e8594f45) (br 202 (k 6 12 0x14397d2c9fdac5bb2d7b25e91c2c62519a594bb9af6c7a86b59334bd1f436a625e4fadcbd356464650d4b61745) (br 207 (k 6 12 0x91916b5d2c9b5eccb42c9985d9969f51c2657627d964dadc879192651ed62d78934d435465e4661745) (k 7 13 0x216b72f4a5a1691196bda16a523e969119994b2aa9b15199aba68aec5b9aacb918a8a33234b4a1c851126747b5865a969f246a89bc8727e93a98a5a46b5adc43696d350d51978aea5b4928319436174512365897d4696b5aa6a1af685848a7ca59bc8724ca1a9eb715191a4288dac5ba86a8cbc90a5a8cc2e8ba9))))))))))
(br 82
(br 135
(k 0 0 0x0)
(br 167
(k 5 13 0x25eb732c284dd5b936c72f4a0a86a8a7e9ba6696a5e85a2e91859b44892f62345)
(br 172 (k 5 11 0x6e9a34528aa6c6d3d4e4b7ccc9ea932d44445cd14f8de3fafeb7c8c9691315) (br 177 (k 6 14 0x1411a3172931f05ece68248ac268aa3190b72c4b36891f4de33110bb8f8b397a7e07c2b55d3f1673346c5b9a2734f89f4fcde34459942b73f84fe7c7f55d0e4443ec7d17639371a29ecb52f3b) (br 182 (k 5 11 0xd14f5492c29ec644bda24de331126697a2e604d1244856248f967618c88c9a333889118aa5b3b) (br 187 (k 5 9 0x31d5152d5725e8fccc376731b0d355e3e8585d5d5714e6468d8a6b46222f4d132e3345) (br 192 (k 6 10 0x5e42c66e8fa82979cc5d9965e9a28725f8b23e88a6c46d3e52cde48d1b57cfe4563e2331f9f93f52e5f3b) (br 197 (k 6 12 0x1a2daaf2aad0491d44baa72b0967190b368a331122e99a36918e64cd17264d12cd8e3784db745db2d5b5b97b46d574392e5454f3b) (br 202 (k 6 15 0x17942c9d2669c93a969cc99a5a8724688a5a9b161345454555d3eb5a3691ac693a4657a9691748c42ac319445bb3b) (k 7 15 0x48d4325e91ccd1b1625b8b3688bb659115ea1c46e8296ae2a8a465096288a6ca194b1673346c8d9cc53afec725c8d9675f4f94b46d333792d28c91d5c68c6cfe52d5116e43ccca0c6e3e4b54b233339788fd05394cd2f45d2d455199fcec5c64696a9a85a368bac258632584b19c8d146622684b14f4a2a1696d456127b191424092fb0963391ba8cc46779f))))))))))
(k 6 12 0x81b092250962286831b4444354e27cfa37a7eb59395a89f1be6719133574b54f8de3fa9f2314f4fe1aa0a7b2d0ce1cd3e3f92e6396f1f))))))
(br 104
(br 107
(br 140
(k 6 11 0x8fcec4699b354c4559aa2dcab11a42942d5a892f4d56f47cea4ecab44cd5c6cfc559aa6699e5a9432116e6a92e5199e6399a5d875285671b07d528ba4d6ba5d99a6a94315)
(br 164
(br 68
(k 6 15 0x6a87142cda4b545296faa6a3a28d1ab112e559aab50da468ba23aa521c8d24c9f2c4ab162d526aaa2946a935b50d4e2b313b519324591e4b93e57b34469323f9aabb)
(br 76 (k 6 11 0x1b57d17535234cd28a43e5e9fa76a088d9aac466a9a9095a2ee84a2a829aa1e90de4445134fd2f4768aa0a4287d9487a3e1a6955b63a3353f90a6b51) (br 60 (k 6 12 0x8d25e98a3a9fa4287d9434d6e679841c55a42943792da15b45156fa42e5a2236d67488cc45546849674d58eac4b6a5aaea3a5dc54469424f8fecd) (br 28 (k 5 11 0x38a22b122a58b3c24cb346e163f91ad51223a9163790e498ad558b5678916a88314656a4d6249) (br 20 (k 6 13 0x7aa695a66a3ab10944d1847559467c542da26cb51d2b4cd58aba23ab742c932accf3562a4b46d47589576a249) (br 12 (k 5 11 0x8aa945d114d504425282889aa4d5e48ed445996a445566a90b1c48d2d59e69) (br 52 (k 6 13 0x4bc34d623a8b33dc8c589670b21c2972d4fd62932348a90b58a7c52d3f4b51569aa29aa1646aac388b52cd1546e163f91ad5057a372d5052f858e23f91acf) (br 168 (k 4 7 0x6acb496dc4b89b58914a50c755d) (k 7 15 0x5594aad0f55d474cd1742dd2a254aa1ab2d4754d334ad3892d2b4cd33d0ab10439b48558844888932549aaeaa688288a15624d10b46ce22516a368baa6aba669d4229aa5a95a2e866aaab12b50a5084a3ade452cab28cd35b98e6697715)))))))))
(br 76 (k 6 9 0x23a978958fd148fa3b3f46c8ed642db434d56220cbb0f4855b9ab2126a5b94aac9351fcb790a1f11) (br 172 (k 5 11 0x1a651a36b72ed1331cb318e59976691314456e6a99e7917689) (br 68 (k 7 14 0x2c2b8cb45896b354550d2c2aaa1b891895890e498b14f85d55c8496a1a8ab1290e64535613565a8fa6a50e437913543d2126a87e2562242b13557659c4416969a6a46ac4912d4a531399b686aad4bb2f8bb1a683bc8bb36ba96645ade62731) (br 180 (br 44 (k 4 6 0x58d052144c50562679aa6925a6690731) (k 7 15 0x4696ea192b2d5755743d1515788a1e8aa368fd05550ea58c8444562bc8ea8aa2641cc42c4cf3554d96a7e2daadd0d3f90a2a2daaaac4aad466a21eb12548d888b1a088344e626928298a2225b511d50d454a896b3516d56b12a6a1b41163114c4d249)) (k 4 6 0x2da41d049da871127641cc513)))))))
(br 102
(br 88 (br 133 (k 4 6 0x3132125a90da447e42992a479) (br 84 (k 6 13 0x1230a50d68aa6a6a87c44a68e32d5e5711354b496a5e8fa1f858891191da488a7696a3e57cc491a5b51) (k 7 15 0x88db435375552db214c49aa9a9689dd0d6da483493244db51d53cb4cd64213ba4d0e62631499aa635f08926a9931d4422f690e57916499a892f8897947e9254511af92345e867111f21423edac29bb114c8854c4f21c5128d23e42a2e3d885439563b88728d172adbe2ad1746d4e48cbb2ad5ed3))) (br 79 (br 85 (k 6 15 0x5450b464b0a22169e4a6a42a48ea3fa3285acaa8a6481132a48ea30a323c9668d0813c9154caa285ab4128ea8a91588aa491) (k 4 9 0x234448fe858a345632af29ca931cad)) (br 76 (k 6 15 0x42c43a16af2a445ea2aca22ad0be43cd31e54e4ed2e2a2b0ab243ccb4de424552f889f48122c4b916374273f9dc2062a1ca84455ba0287f2fa3d5e23c47abd76485111498acd4d342d5aab) (k 7 13 0x2bccb092a6911534d21085a29a871ca848126ab48924d692204f222da685ab4508d342d5a910a121655a9cdf14e8f599192332f564a925e894749188f559a4acc2d5e12f19247496390d4c5110d34956a945458d225665493f23c5192d484fe97a1ecb2cd568d))))
(br 137
(br 152 (k 6 12 0x585113547f15264ac2428c9889aa7d17663899c448558a340cab6b551154aa248cab69cb46991a8c9ab1d2c69ba76544d3998d3a5a6a2a68b4d1493fab21c8b23c8589e549469a633d52ad) (br 164 (k 7 12 0x23a96db59d15e5d934cb12265994ce89a8315e548ca712329a9524697d5690b4d5192a48d11a54ab73aa111a54a3227f2f2a32d48caea5b33b39ac48d2db696d0e8ca1973a236a5cb53b4ccd66754379) (br 136 (k 6 11 0x52d5351c1f6dac4abf3b48d374bca7a8e4cebaa9867cce97352bb192b28c96d332acd9d4f58519358b25096d464fb45) (k 7 14 0x5f4bc8da3edb5694556526b5d092389325f5ab45137a2aba97c746e8ca4b53525b7f6a58525f195845865b79358b51795b5616596aab126c0aca96b3c8ca6ac92b48c9154752dbcebcfa515474653f4cd2315ec0a5a4b6c335b38992a4c928a8aa3a96de44b6f2c48b264d848e91a42c654351))))
(br 142
(br 140 (k 6 11 0x15b1766f9566aced411654caea6acdcac8dd276579c4ba924559665a9925d2fac89959da5e9916aa2b56a216b495d5415648fd155d3a89dadcb52ccab13255abf1b3f) (br 164 (br 87 (k 7 14 0x479c4a52d45470659eda69a829529627aba6fa8291122a0a8425cbb3a885c854543d624ed2fa89378aa642769bc5532192ca508a2a0871194d5535621d48fc544587a6eac5322916a47d2a48942286bc942b70da1e9bab11263fa16d54c8e4a6876ac8cf32ce23f92d4561624c872ada669132588fe4dd3b4561689) (br 67 (k 5 10 0x56d6e85a8c65a2c7f0995b8febb262df262d31630f) (br 93 (k 0 0 0x0) (br 57 (k 5 9 0x9f5299eb332c126dace83a4aad4455321247522a7926522b7354b0b3a4fe9ab1) (br 52 (k 4 9 0x2ee9d92eb331ccb12ab5354b1) (k 7 15 0x30899d8aa224d1f11a6aa852232449168d342c6e244834f16e2d4993254a638c931c5a20898adc6e08c2d1043759849225636316a4b85ba7e8da8a93615433552220cec284712487f4493214669adc892ccab2d5224b044932a5599965a8324e22e8924ca456e4ed56589aa55052d22b72c63ebca625f)))))) (k 7 14 0x544a193b4bd6da8a6e991e4a68fa4bd3f19696db6a2c928ab685ecc78aced2da8de571276bc9922762f9433994b4399948b265a13232d932f09121d9257cb6436115196a46a19439bd645284dca7488fa5a962b734cb68fa9bd0d9227f3b14e9bd0c8d449794dc5d0d4f3310a2973356429da3f791159d8cb60643894c865b03214fd314b6b341)))
(br 87
(br 152
(k 6 12 0xcb16a488d32ddbd568ba2c5419692155d2da6d2469d644295ac68ba5065aa68cb8694e43562a907d434b15487d2c45d9a8932ada68912210a831225f32ca786b1a2e88890a549236d4dcfb19)
(br 157
(k 7 15 0x283331495868a9a82c5533fa0a222dd3599c7cb4933a0a922a2a09f4ad3755244c5426697db5376b4fa2cb6dce967268bac68b76e831e9642977334be1b191495768a86ad2aca222dcd58cc8c91ad288ac2ac9132d)
(br 172
(k 4 9 0x5146aacb2d5050b435111562b53244c8519)
(br 177
(k 5 10 0x14933d534bc7f11167926a934c51d32485694cd1f4b68a54add1925f0b)
(br 182 (k 7 13 0x222a0a5b6924288e245e64288a2488b12a0aa425eaea9a96af26bb386bcea1616cab22d0b4790b59d24594ad4b622a891154d51869692d3510deb9aa2b2d26462ca89544448fa56de458a66421325596e6accd354853f4de3345) (br 187 (k 6 10 0xa3a6f0f5a56143511504376d244a932118988a92a8a3e3755543456abb4944646526423758d5750d3563345) (br 192 (k 5 9 0x22a96a8b4966496de485a6b6925ab4a8288aa519) (br 197 (k 6 10 0x12f4546996e85911a2da59924696de45894a155699aa222c4a5445a685a248fa5a516468a935b494588aa4b293ea09ab19) (br 202 (k 5 8 0x4dd2f48ca1cb4bca924cc8451d19a5921466d62a29f16f654bcaeb564648d2f486a745) (br 162 (br 140 (k 4 6 0x2d6a9d04529a46ea7cd5) (k 5 15 0x29eaac8c5e5335c5652b646aed252d2965da8f1f4356115244932a4c45411a62b5324b69321)) (k 5 9 0x1415452d1324455233d127d1524490ba4b1291096cd57b5450ba492d4cef24bf12a5)))))))))))
(br 152
(br 67 (k 5 10 0x29b4926ac92249b906a92a28ac642349327cab5999e5696b2ad4b25cd35ba44bb) (br 62 (k 6 10 0x12d2ec428a92ccc92254b6d16e63976295063b14ace97621464a96da4d13bb688d6b56596cdc5b95acb) (br 57 (k 6 11 0x5bcec930969f354cf03fadcdf356765b13ba48be9b9ec6b22c5b4da2e8a732e1a47d45a68b132dad5065a09296a9b491655aa5) (br 52 (k 5 6 0x10d2d4ad31ca4a6eb3145a68855b65a32e1a32c58d255aa5) (k 7 14 0x776b22d4b2973715acb2ec459565352d2b54a3705bd8d9653e2c24556458ab22f464b5bd1b48d536929b8ad65d3c968834651f5267e4b62b3b07f448b2ac9928c856a0c44a32a72333729a46d25224b1851965a14b2d32d49ce86d0f48db69613548514ea55b4cb8695428c559a67f25d6e6498e2345d11264c3454ab2a4a3ea2d34cd93e58a832d292ad529765f)))))
(br 167 (k 5 10 0x6245455b91a3e8dd24a4d85115044b6828a854c552f48e9255cc4cce233b) (br 172 (k 5 9 0x4cadc2ca923499ead2a2a4ac24ca228cb1ca4acc86a2e889518ca473b) (br 177 (k 5 12 0x13f47d2d4bc1798fa5f454552da8ac22cc59aaea9a09334453f456925e551456333b) (br 182 (k 6 10 0x1895e56115191a5a88a374925b4126e88c644b50d48ea2c4ac2515114553f4be924bd494b68254475296afde43ec56333b) (k 7 14 0x1795449bc6448d6ba4a32a09cc4cac248d2d47d11a4a828ca1c91a5e969558a891d14d88daa8abb15a4ac24b49accca98891516259a2aa926749a090d1537d456333b0aab33512668a516f2b8ac2454255623aa2aa9a095d8ce2c4cae2b0a221cc87a495d1b50d8c88aa5b515844b5534124697a2b4921a6ec66778114146666aba968d88fa5ea911fbcb33515851123e88d2486afaaec668b77)))))))))))
(br 100
(br 102
(br 140
(br 89 (k 5 8 0xe36d4dc246761c49721d425ea22a7044a85112f54e7d) (br 93 (k 6 12 0x1fc8f4fc99890a14a323e2e285322648f53a7c4ee664e62eb5abb2f0a18b8c2284fa6914e4cb54539331d) (k 7 15 0x9b42dbe8bb3c8336c9711b3093a8a9b69f0a1445be285314446fcec4796d139992e525a6ab142478754555244a8c4c8a155a942453b54a92268df44c1f4f64faa54227698a264c5533388a9c37ca7508a14e8fa07f4f94edf34d1227489bc9391c4a7122998aaf42649f50a221a46d1c4910e485265790e3151f57a11e48a9d4ac7)))
(br 110 (k 6 11 0x26d0b1216fa964b89ca227f99946ab1c4448a72acc62ac772853638a16b109b9994e4ed214462ebb2a2588a726692a9) (br 134 (k 7 11 0x11b48d3916160563a4cb42c6931d564294b12a65a4ccdf14e9dc5cee1c48326ca950cc4549315e5715a65ab08a9285655e6ba162a92c6d350e924be7311166444a153888a9ed62ccbb3e898b4d435b6664c9bf21) (br 164 (k 7 11 0x6f30ea719ea3a46df4bca8a6a544aacd5431149aaa26f9989da667f50c26aab3513aa9538559fc7126c4eaa5be1142a9b4851c532a114e4f9be6984db7c50a9d62142a757490a657643c97ccd5d26a69a9d6689) (br 170 (k 6 10 0x2b634a671b4bc6066f1748c2ae164d9531326e4deb25454342ec7211be37937a7a2e2854e0686fad699c4d2326a69adb2147cfb31) (br 182 (k 5 9 0x45c6f29cdf1be378cf36d4e2c62e979c437ca744994545111d556599125e9527d) (br 68 (k 5 12 0x4c9bf21362a782ef624d998bb2c62e6f83a47ccace9133ecc417a8f9959d1f66379) (k 7 15 0x4d54f214e55d0b190b7ca8a643881ca6b3744c368722aa9c589225297a598bd2cf6271268b21b43f8aa54a9c595155e96654a5e4bc52711024e9670a50d132a51729f3b3106fa2e53a26710e23598b3a284820c38fe71c2cc4b3790a9154575389a8996954515474a8e3453a2f4d389949ca3e90890d44bb2ccbd4d4a91565da0c5f1667125ab2a6a4be1e90a9c389529ac4e627d))))))))
(br 137
(br 136
(k 5 10 0xfadd524a6cc4a7aa22ef518caca233bd65672a6a922f54d98ccc2a54d9892b2d)
(br 140 (br 141 (k 4 6 0x53de56b37ca3ad69dcccb5) (br 138 (k 4 7 0xbd2459525f335acb5a6699176df) (br 153 (k 4 8 0x5e93aa12049164433eee97acb510d59e97b31) (br 181 (k 0 0 0x0) (k 7 15 0x12f4ed4e5aa2ec75ecd3262ada6edf0a15388a308de31cfa6372a245954c9495a93b6fcfc9ca2e6fd8c9889f5fd3f2d58727691a62df9cd5c4ed7355e2eca9574f5495a9be2ad951765596b1d2933d37673510cf27d4e5a9714d53b48c876f98737e7f4b))))) (br 152 (br 80 (k 4 7 0x2f52d3eaa45dae26fa6655a6d35) (k 7 15 0xbd204912acb16245eada96a9a2152d2f4fad30faa5a1e8ad7c4dadaaa89b244fa2ad4410481155513e964559626317a650fa8acd49eada9697a42922a90a94d54a488fa16b4ce7a1287d3aa2aa92948eac424996449026aad4d231c8f25c93276a7c384b67a12a2aa90dab1b8a5e71)) (k 7 13 0x2c2a88e218e8e93aa72acbd28e1654a841c438a176118e99aaf513e831cdf28c9d5397a55c2ca950cf455962388b154933a8b74a896248aaabc8551be4ca6c4c97a55c2c5eaa5420b12f4a99e89aa13886f932998b367152a15552b49))))
(br 142
(br 140 (k 7 11 0x9edb57556450b6244b434916a638499f487408e22249d4f5755966218f1729d43391129cacb5d2764ef624eca1ba89b6a93f58cd328cdf2cac7102b59cd444ed7347ea29ea92acaba26ca30fa52ad48716a36b3e6394643b7e734b) (br 144 (k 7 15 0x28450a5450c34dd2864796637cb5989ba32e1a50a6ca19ba10a9b9896532e1a5f13637531434a32f4bb6f8a6434c28b96a6916650a62284cb869ba732a216ecb4de622870a4a885126da32e1a6e9f445cdf625514d9175b9a687) (br 152 (k 7 13 0x529c491194894344d93b4890ea9995a5a9c29d222a8be348912149d39914389a61a6a7488d34394c1fc9131d0f539f417548aacbb2c53659d531f4fe69a1a34cb138b7c65a764ee864e6c64ed1f32d63a88cb2f465a845e9c62a2db6396c5c32d375b5b568487de49ca7f3d14e9ba74fa1f4b232e1a26c489c512b5) (br 168 (k 6 12 0xc728cdd5e445d973d16b4fca51869ebc895ae8a13745923c9dd0d7921c9b538914f471375be254594f56b49) (br 172 (k 4 6 0x9ea840e9652a9bea7d84c0ac349) (br 176 (br 150 (k 3 4 0x1171623094349) (k 7 15 0x1695753750d3d17a50aca52cdf9da9e1be71204b128536102cb2848226c3ec2d4334c96142a48e289185652c4aa1f4812c4be42c6f9c4d339863942589469b42c5e9434334d4a26d97146a5adcd343ce50f)) (k 6 12 0x27aa121ab11a13e94a4da8658b748da2a6c5394b5621624ea9c955744aad4dd2670242cb110ea7265434904aa7a6eac69369)))))))
(br 82
(br 167 (k 6 11 0xc725cb12444be73615655125a8ac44a4b22659391124ec56ee5353d1f4a12250d4f9394fd15a990d224a1588a5c565f31) (br 172 (k 5 10 0x2848da2e96d85395442264626f233ea1a37a2a8c94e2e733454bba7cced4e2f31) (br 177 (k 6 9 0x139375615453d23688a2a9b96a99d2499ad68b9515ac64a399e4b444c7d195a90f47d156f8db64499aa296a2b6d14296cde2f31) (br 182 (k 6 12 0x1baaaa2b115855115199a2b1902c56a6d534b085b2d2f258c345867a26af4e217a718c8914b5515341be9126c351227abce04a912d43d2f38d44fb31) (br 187 (k 6 11 0x48d2f246df29286a7a2a6333352c8cc551b18e9ba869da46535499994da8a9687850e743889a50cf62b31) (br 192 (k 5 12 0x4fd511be87454bcad6e390ec59bf4b48c14e8b96b194c5234be724662a4f65a13349466373b) (k 7 15 0x48c7d37d1713e52d62979cd531be8b8b19989f2c52fcfa1c3d93348d3e4e53f45511286a64349d0f5629b1624889cac6f24fd4b4bc51e3646e16588b18baa697ce6c250d2337515526a22f29fad68bd84910fa6ea7b518c9194bc54a1a8cccd2d4562247c53996a4a6e9f2929b9a499e6c99d4cb14be633b22246d2f47ec2a8a7a445518c8a993e97b2c8ba1ea8a2a97a9e638b)))))))
(br 152
(br 67 (k 6 9 0x20d764ba1e7d0bd349aa58a2e6f1424f9525189f5d962df1524e962a70ca45c54b7ca7ca854ccd154b76291) (br 62 (k 7 15 0x42aacb72a4b31525dcdb5593a8314b258b6559b6a717a4ecdc55886a1f1124d3d0f72d2f54e2f4b729ce22d4bd176354969c5215a97a4d0d55a97a2f4b7388a4599765b97a2a4bd2dce23b069484915a90a559765497a830f65b9aaa7b68a92849f29cb52f4bb2dd964450f2436d2f48bcb66e9b) (br 57 (k 6 12 0x25ea74ccb507153966509133b2965b1ac7b36c549222086a07f268ba1ead485388ca276321670d2ec9d449429b) (br 52 (k 6 11 0x589bc285566395258b7c4494238c5cb51463f93e4b84b956589142931e2e5d838aa49f284a32c4c72edbe09b0d10d4b9be4f9c4275be5da256a9b) (br 47 (k 5 8 0x14e47c345e96a891c4434714654e1c4895a89728cd331e2e3547b2c5be9b) (br 42 (k 5 11 0x389134d4b4a592e6f9530d174bd05a8ca7f0f4e250a3263579176895961a2e8a72d57a9b) (br 37 (k 6 12 0x34e9eb58d39996b4b296558f69db7c5ba33150ab284b16fa2e850b109e912ed4e34c7f37854c8a285aa4faaca31ecb12edbe1c4890f24e913392ed6a9b) (k 7 15 0x162559bc38912b545ca72da53e2c16ea720d37559b74f14e8b96a999bf3b1aa428ba5e8d54e8b5534a6974bd16a5e8f41ec9f5b54d0f56a4297a7f388bd274ca16abd5b4329aa9d8c86fa44b10baa9059124ea548f2489122d926b51629d13acb86841a6e65c5c55946639625db7d429b))))))))
(k 7 14 0x22b815e481232c09154cd03595a4b113f58d5752e33610a99bb338ca9a8aa6b514b4374fa2ea38ab6a4a3286a87022b6a1436b2566a21be6ec651b4b559b0963392463750d46666245815b5558a90d37e5b11))))))
(br 136
(br 84
(br 102 (k 7 15 0x5e9aa6d994148c385151456922758d457222758d4573a2f4af45455635511a853c558d5470aa11695662a5653a7d264679024f9aaa4932ad22a14eb163515b489f36c8b29c9956845743313edb45995e5593e4c89dd45aa5289d195630d07127539578df4e537274a7598a14e49dda8b3d08af2cf1a06265284714d57a15652accaf3a84f94aaf244c319) (br 137 (k 6 13 0x2ac2555d2b576d536c5795acf292aa85b66b456955d2634b44898a24a146555c68a14eaf4b11b627c9d5e963391a1634752c58398aa32d) (br 157 (k 4 7 0xb72ccbb26c4b8b72ad5e518df25ca352b2cdb) (br 152 (br 82 (k 5 7 0x45c4e87d8a8b244b2c578e2589662757adf16269956cf) (br 72 (k 4 7 0xdf29cb316e5897a55b3c5257a5596e59962d3) (k 7 15 0x197331156b53c65a2c65b7ca713e6d8cb5584fa2d1729d7a58867b7d665da6c234bd57954559625d8df29d5e6d97c1855a599766d9626919e5d9965b9b67315e3c956469a65997620cab34caf4557a5b9b67d1665b89b679b687))) (k 6 15 0x1647d21a3ed5467c64951560ea652ad9e599625b97614f0d464ad6997a2b5aa284ad2c4b7354bd4369e1378c95aa7ccd394552dacabcdb)))))
(br 88
(br 156 (br 110 (k 3 6 0x136cd2ecb734cbd) (k 6 15 0x9ab34b7274bd19a5e9766b8a2b352d2f4bb35e86136c5c5d3329da65bcc4899ae35cc70cf31e66d32de62ad17a892545e98e69d54a1abea89765b9ae6394535da70d)) (br 76 (k 5 8 0x2bc5e96e87b5cc29791c49b56a1acd11356b4c336666996edd) (br 68 (k 5 7 0x35c3990a44e964c5becf1226f90abd1aa485aebb) (k 7 15 0x2ca6bab4a158499d0535375552aa6ec3d210715e54f504d226cd72b46998ac2aa89d9a5ba4ada491a6aa8ab64be9e6f93b53891a1a374712b6daa7ac6cd14b3b0d54d91f37da633c9fa196f310e25092a9896b65cbb1cabc5092b13998699be5ea9b3115a539bacd2629bd8d4f35e1e0691c4adb6ac6cd5147935e4349))))
(br 76
(br 102 (k 6 11 0x272bca2aad15a8c942bb25e43abcce919c2ada3ea1a28c9711a97abdba29223a5f3534c9b56aac869ba43c9b56a7c55a1e5d89b56b6cc2a6a3e89d63632bd) (br 110 (k 4 7 0x2946394ab736c4894abd34c6d97b13) (br 94 (k 6 10 0x5e515057d268a52a2430945564a544a2b555847d17930b1a37d128aa8437d4b5a4854e512c693b19) (br 105 (k 2 3 0x89ab519) (k 6 15 0x9aa2a4dab58e51956232cb579be26d6631d76a50cb2ed5e4885752adcdb15e15e9ca5ea536d215d96ed7)))))
(br 68
(k 6 11 0x11936cd733cb33546b90e1854a3c8bb3fa1e235be4eaf415f4326ca49bad30dfa2c657a5395a36c5295e6b95ad35992e91)
(br 64 (k 6 11 0x1a5432dd215446b99a52b327914a15e5d97a9b2dc53d0e6286ce42757b1922aa88ad374cd2f5993c8cd34a3291) (br 60 (br 72 (k 6 15 0x19a569b66b9a6b331c6badcbd29299a2bc931ad08ea3362bb90ad2966213aada4949274755092a6ee24c6b42b2e6455869569aa5e9bb690bd4e8723aacb19) (k 6 13 0x13e3499ecd354638eaa544c2955a6393731d665da6c292d54d9c42cca52ad9a6b9aa26d7635d7b431618a931bc8cd515559ccd451515529aeb709d5e8ea2f4b76a94b19)) (br 56 (k 6 9 0x24cdb1d4bd0d52dcbda49245996e5e8ad0d561376f2591aa5295a6914a2ddaa5ec645b9aa334922756d2b57a2f5131c8d5334b33484ea94dd2f63291) (br 52 (k 6 12 0xa5354ab2cc569bacd4645f50da4af2aa8c72ccbb4d8b32eebe2ccbba1861544db9a85da6c5dd7d430a56eaab359c85d966cd2a23aa9632a1) (br 140 (k 6 10 0x18d5e56531abcaca3af244eaf3b10d552d9a52d446e8529b6b32ad9a164393747d5ea4414a6d956cd10d5796ed5509846697b39) (br 156 (k 5 12 0x155436a2da84a186f28aa944506e924c21f62a4eaf47518e6d9ba33d9a558614549d4bd7a39) (k 7 15 0x6d9aa559665b97a2dcd52f4ddb496428698cce2a2dcaf2ec8aaea824595f4d5beb2aa226b1516ec6b422dd3a57e2a9113ad0aca8a92443d15a4d443553566c84b2266878a5cc802335312950fd8aa290d26f2a112d98aaa3e92a868ea8aaa2284dd334bd08a3757a3a8a18a92f54c45a89642c8498a8eae4b6a29046aa697af5426e92a568e692614652b555266334d72be1e90d26f261)))))))))))
(br 144
(br 140
(br 152 (k 5 7 0x334bd2d46a96a4d19a5a9c45796acb0736695ea7) (br 107 (k 5 12 0x834493abd354b50506cac69128aaf49d33506634cd26a92a1) (k 6 15 0xa12fa5eb54dd17a28abd2cc9b2664c94eaf1cd8162c5595e59ddc59d8d422f4cf36d6d3881769f37ca74caf4af2cccf44922cd)))
(br 76
(br 80 (k 6 15 0x31cbb0b1a8a9cb2c83292b0e2536388a8e147d5551a2c7496455b43457a9c7153e864bd3f8587d56555644ad9ab34589aa6758542d5166a1b1d23a2b483a487d194ad3892ad7) (k 6 9 0x176d72dacd194639766a91226d9b0d0669af49448b3551766aa1a468c7354858ea544997a48841c7d9aad))
(br 72
(k 7 14 0xc7374bd3345596e6a9645996a334b5a1a16a883353ab2aa34937712691ae989e450c6342cad5ea241be6b99a4594ead18e6b96e9519add0b74a99a989ba39a486695b49254dd2c8ad374f22466e90a3695acf28e91a164db340d4ad268da42af4452d512b1)
(br 68
(br 88 (br 107 (k 5 8 0x47b34bd254cf10b6697a4a976df29250a62b50cd569422ee6317) (br 142 (k 4 7 0x272bca2ecd28ebea46cf2ecb5) (br 102 (br 152 (k 4 7 0x124712154d4dd4928e9aa2e4f97779) (br 177 (k 3 4 0x53c534cd17) (k 6 15 0x4d50b51d4e37ad36b5e448d47a4ad29caf2df292b4af3331bb172c2c4a7242e543750db6e2c539be5252399a2f770ad86ac2216adbcad29ca934f))) (k 4 8 0x1554e68acf2f4bb08d2b59e5990e5e97731)))) (k 5 8 0x33c7321c59996469764d48d42c495eb34cbad6aa9565dabc2d6922d506d7))
(br 64
(k 6 12 0x1314e498ac271434953742b5ae8e9ba791625d97a5bb4a5550d858cda1a6a1625db34d72c8d71969ccc50d374d235cf2a1)
(br 60 (k 6 13 0x2841396796a4996e5dac6626e92a9b0d58e9f42dd5a11eb5868a7ab245a826fd257912b554c542d7) (br 56 (br 156 (k 5 10 0xdd33cc72c2d72bc5eb342dcc7c28ca4754d4a8cd86891a6acd569ba34d432de62b1) (br 164 (br 44 (k 5 7 0x25aa690f315145b9965ac7448d62468b16a9b6cd) (k 6 15 0x19a6598e5696a4993e6d97a692dc5790e5b945410d22a94226e62438cf2dcbd8e8b56b8df15a69668af5151d35c34a5ecd14ac4668cd348db16a5ed0c3496b5142cb75092a39)) (k 2 3 0x131254dd))) (br 80 (br 156 (k 5 9 0xcf17b5948cdb2e65ed0c6d92324cdba19fc6b9965799b0b1363990e579aeb71795859aa29af35) (k 7 14 0x5dabcd737d4109b1547321e633314748dbea7b344c4b14d83935446ac42cd1a678b32b5ab5966814d24506924d255ae591156aa9a0755a2eccd2fa8eaeb49a89490a8d2536c899731377124c51d3351a23a6d9ae66d245259e6da3aaa99b3737495a186ba8a8ed261615e6bcc66a3755508d579aead151a491aaaa8685b56f269)) (k 6 10 0x161092752148d19a34b746bab435d8115545a482490b498eac2950cd474d7a49ba0b5a4b5d2a591ba4292a568b72b66339)))))))))
(br 140
(br 84
(br 102 (k 5 9 0x37c971aa528e22966248d3550abc9110e469566d94ab31155c55998b024554248932bd) (br 137 (k 6 15 0xdf679aa69abcdb0911c49aae2accc428a867ada89ccc4a1d08853571a604a1516f24cc7d1435d29c998a8a14eaf46d9316aaec284d240932b5) (k 7 14 0xbad44bd0e219e4f94ebd17ab52ecb34d93729cfa2ccb743cc44c5155e9be6e99e911aa32cbb2f4d5a0922354bb508834dccb13967926a7988a394a5b97d97132ceaea6ad153f456da2dc934c6c61ab334fc48b3a509ab45acabc37c972f4db2942de664c9be53abd9615f51284a2d0457a2b3121dab3b)))
(br 72
(k 6 14 0xcf15e8d91e4591563a94ab37cdb35c574df456c204f516bb3d275c5584df454e2bd0715e95659b3466a141b5a609d38b7d155e8fa22abd29c9d2adba668ca99)
(br 68
(br 80 (k 6 15 0x32c458f24e91b5a8fe335714c6669f81fc874f91e53b347d1a4d76faf46d93e27cd732d4abb19651aac4f9ae678cf2656a5d956af1aa334a51cc872bd4eb3) (k 5 8 0x1aa6115ecd2f46697a711ba5a88a96aa55b5594757a81))
(br 64
(k 7 14 0xa7639565da943e9bebd07d5ec4c89996d52d46a97a5aabc5e9aa1c50d5b56ad71ba6a97aa0842a943e8e232a7ac893aa0af6731d17a6f8a56599e5a90e6a88ab5463977635655e07b3e91aa50a51be3d9f6723c971584924e4311619c924e24caf4d5898b52724eaf4cb3563a4741c4995e9aa831aa4d0ab5e99e6ac4daea1)
(br 80
(br 102 (k 7 13 0x8bb7ca310e9188b1dc6d558a74c8369844d13d154f88ab7d5d4cca7678994cd5d5e51552abc2a226a9d79133155288dc4d3b6db1c1ed4a469322953e5e539545b6bb0925f5594d4a58a9591c8af99e6fa633934298d149aab315bc9393549aaba714c5614eaf417a8b37ce20bd29672868e6390958d21a578e69d4554eb3) (br 106 (k 6 10 0x2bcb72cc9eb3c9e8fa86ad4bd0a7578a73e91a8697b3107d60434a758d5a84f93a4794e34b7d7b130bd418b72ccbd2357d1c69246e26d704b95eb52f67e14e57ad4a0d16971d) (br 94 (k 7 15 0xfe8fb1cdb2b20de468793886f51932c736cfa0c71c7026d9f4d313272388f66d89996b394dcc422c9d899b6871763ea7e43c741e58e0dacb23d6126516574fe5d87126898b1ccf8aa949c86fce626b0852916a0ce5065e515274e24f5491c532d7) (br 82 (br 103 (k 4 10 0x2728aa6629956af46c8f32c8b) (k 6 15 0x852651f2a2c2ab298a3a14553932999f46d476faae91313247a9c9cc5d33575419e89ccf59d5748d476f25748d565318ab1c89a8e5592f2bd594c61a10a4ccf73abeaba468c752e3acb1765996ed7)) (k 4 6 0xd71f45d98e4cb6ccb1ae1d55ecf)))))
(br 160 (br 107 (k 5 8 0xd52f53d1947d14a6a97a710b5294bd388c232db549) (k 6 15 0x14929d6363966559766997a186b2a517a32e764aad4d5097529565d9a65a97a6a9334d461acabc5dad69d97a9ba7a2f6731d)) (br 56 (br 192 (k 4 10 0x18e6b9968aa94db3745ab543555ecd22abd) (k 6 15 0x18e5996e4e479659aea527cdb37428a99d456a53996d5091b555ecd13a8aaf432cd7529b66e8cb6a852abd9a5eec434cd7529ba6a97a66e84d091d4eb1ab286ba94dd36cd5336a391)) (k 5 9 0x6599a5da94dd27cd52dc1b54a4e9aa66895868af2acb76e8ca61))))))))
(br 84
(k 5 9 0x2f54d15e5eb348d17a5b8b5678a54d5232059a7114a66912590af1c59a5b9226519e48d9b0d)
(br 156 (k 6 12 0x34cb75196ab498f1d4bd331364593b41869b34c7538bb2dcc79bc5c4d8df4ce922dd069bc8c4d92351d3f4bda713) (br 180 (k 7 12 0x42926ad0bcd1533b692d29d0fdaa7a2f48543d2344d5a7915a2993b214ad3c994a4891a2749568ca5917a6a93345c8b4ed0a2f51dba86bc5d13569a422d762465ddb59d4b56a35cdf5e92d6789b21c912f4ad43d136a8cf2363a29d17136df15a9ade59a89) (br 164 (k 7 15 0x26c715d4d32dd432beb2a662ed4b8fd14516db511a666a273f226a5a9ea0cbc99a272d15152d162caa8a6a2a94238d15be0e32d5356a26c4d95ad32de672325e286cf24c9f48d364592357c9f19b47bd8bd3355618ebd336970f0d7a386aa9ab51ab3391a5f0d181245aa4b69b1d) (br 68 (br 204 (k 4 6 0x1172f31f2772d14f4b43c6796a5e97650dab33) (br 72 (k 3 6 0x34cd51b4cd2f543) (br 60 (k 5 8 0x35c3885ed150f4d6f2cd0a124d36a19a569ee489a6fa9) (k 7 15 0x21b895a966d323ad5296cf2f2cd08b9259a96a1a4688d2a97a37cbd5a9355472a1434552c89c3c8b96a86cb48fa7696d46f2234bd19a3197a5da27796545dad433c908b2d53624da65b537a1842b3cb535cbb354bcb36a3b914d3351d436a3a9)))) (k 5 12 0x4d48ea9db513b2f66632a96277171965a91a1a8edb487a3b3709a9a789584e313)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x1400060000000000000000000000000000, 0x11109fff81000000000000000000000000000) ∧
    ClosedState 115 238 (0x2000060000000000000000000000000000, 0x5fff80000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 161
(br 135
(br 101 (k 7 15 0x9ba6a99a3e95a62c326f6b068b0d414754a5051d4092630d322669ba95594d5575953e17268b0c98aa28da6e99a7d1d649ab170a8cc52b4dd3326f5b8bb068eaac2be6e8f8dd95a6b0b3069584da9e21a5ece3bb0e2cac1abf31575595555113b352a349ab86fd155d565555454d4d62f23) (br 106 (k 5 8 0xb0ad32b4dd3316b6196d2e55b918858bcc48fd04a091f56da31d) (br 111 (k 6 14 0x589863756d29ee73153442dae61d25414f4bfa9253cd5370bf30e929aa829ba7b1b27a68a6e48d41a4c7455d86a0a6f1f) (br 141 (k 5 9 0x5fac5171a26bc2c932645996a5c97e69a7cb2a3ec91795bd33a4926376ca57e3ec3) (br 76 (k 4 5 0xc935c30e3e2c55191a2ead) (k 6 15 0x376173d2ad374cd354c455cac4aeaeb9c5c18658d254d91a829ea6e9a8b130e62998abace5395e8fb0c5392ea595866d5ca18b9492932345c9328556ad))))))
(br 139
(br 107
(k 7 10 0x4f4d11a6458a39f8713449556dbe932d4b1a366f855a2aa322d1b37ee6a10b75d86dcfd2b5191630cbb42c8b6fac648da71f0adb6a7a688df9883d8bf3f5a45c9a3154c56e2e6af97eb9335b65051d4e5ab03)
(br 111
(br 104 (k 6 11 0xb689b6e92a4766eb726eab13ead26e9aa624d5319ea3ab11464f95255b34376768faec519374d51d558e62949f56976cb) (br 110 (k 5 9 0x11d19244d84811451fcb75495b3116e54d04549925d96ea1123475562acc95f9575951f619a691) (br 152 (k 6 11 0x30cbb186b58c34d9c424d3630cb7b2a06cd9565f4ec2feae508bf5acbb9da075b1515367681abf370892a5415293e2a5862849d53592cb) (k 6 15 0x191515594d44e5624d54db8848d3f4dd5a3e93ab6d1539a8d544e535aa8e3411354e7224e6a25b682a113b5053956992325436104ab0cbf15261b2e3e9c8b15066a245412c63b3d))))
(br 91
(br 97 (k 5 9 0x33d5cb624d3bb1a5c732ae504d1658bf9dc6c399968fccc2b4dd8f91f46e76bb) (br 110 (k 5 12 0x46d1fab89b36a5c46d7ba793e672be5f9cc7f4fc214e63fccc5cb4c8fa76bb) (k 7 14 0x98c0c735eca0ae31b23eafb3e8dcccaaac22954d4567a455235c95f27e62d3196bb4fc998a90e298ac432ebe8ea66b969afca89628e9155367a4fec24ecb198b249897225c6765976db14d5c93947d7355d3b32d5a2b662d516d368ba3e9455a56156ab2aaaa22eca7cc69a133bcd35614c5518a95732d3b9a9154c495a626d29f5f1624fcce7a12f3f29a6d294a8c563ad1)))
(br 95 (k 7 14 0x13b2845c942b0962b8a145d10a712768fa06322b6ac5264f891225ba3759a55986ad1ba56a3c1cc5291eb5a5d033888f29c9f22c7325d1b5497605f2786f031cc8b23f5730cc669b2c38952668f655926468a52a4cd4f922282b9245a6254b90e254a7c5c8ab1d64a8c4689cd85712c5415c96b51d23569574ec69b2e62d5) (br 83 (k 6 13 0x55d3b40ca10a322c7f34eae34ef632ca32651d819394ae374f14249a0640e9e8f2061a6558946d65acaab91ba7a7c67d735963628666196c597c3fa6cc3abd7c55d658d8b151903569ab3f) (br 71 (k 5 9 0xbb2851f40c5196a2a49b42d5661a065db2caba3e65a069f) (br 63 (k 6 14 0x4ed5724d9266a8c51976d32acdb30c6d9871b139505235c9a298b546aab4344cd34d465686d48daa9f) (br 59 (k 5 11 0x8197cab85da8c9946c55986cbcf8d108efe50a7c519768d9866acfc669a66a9b6619331f) (br 55 (k 6 11 0x1a6cb0cb594db8db3e2c606b1d3c334c92c503699764dec71f2066d9768fcfc5950351a36569aa29499324b914699aad969f) (k 7 14 0x2ae1987e6a9268db2cdb34c5185e5597661cfc28ed524cd3334c9518649275740d965d9871f18630e36568b92d4bb12ac934d4612eb92a451aec358c6c912e51aacc365836b25236aa7c6986ac0d562ad96618ab2b4dd172d3156cd2d4db30c40eaec38da2d96a518a31b5a68db2d2e5f061b2c932848dced6540d3f4f8c913ecba78c936e3e67))))))))))
(br 143
(br 91
(br 86 (br 160 (k 5 8 0x15561459db4dd5846eac28a962311966ea84a69bb49) (k 6 15 0x206d32ecd730c2cd3f6167a4deaaba9755a62aa68b1a2a92d12844fd235eed69da8e3753f949474ee93512be9da8e408b932e536129a9196b9fa666142cdbb555165371)) (br 110 (k 6 13 0x3242ecd3549865353a53593510ceae5556151db8a046190219642d8c8ee5d495291a292a51f4af549922528ea9a7f5257151572d11965c9a264a841c549549025c94341) (br 104 (k 7 12 0x19d554b1a7e5dd3b57d61a2991586a25c561a4c745d5855863aabad2aa961a28b1a4d741be99ac4615e515a4a8b4d362ceac24993f22a2a312949c4851749493551536fe14a49034454fa529c453d2e8a94a59a145d5357225d15535973d) (br 80 (k 5 7 0x1625ab5c6ba2abb29a454fea2a46cb1ae5db7cb09724fd233e936c9) (br 92 (br 88 (k 4 6 0x514a4af252c744b94aa0a9b3d1929d) (k 7 15 0x5252929a34d322fc011c94d47592b8a524fca4da515108995c529189292087563529455495754d0fa9d29a6128d8422b3d5351db0a528113ac6a521749d4749ed346ac56c2910a525252cfd69456c24f5295251d2931548e444f62abb881cf6d2a4969b6a9b41)) (k 7 14 0x24461104cb2054133ab685893a54a14d517499c8a542c571324792052b790b6b24648c39132ca59ed846467a5913a5a899d3436a9ad5588b22c4c23c9522c533490d534d623c9524c8c92649d2d4a529b51205412c67a0b34fd4d6493a52cf6c271))))))
(br 107 (k 6 12 0x1474fc37c8b2beeea6ad30b17b69aae9f97b5d868cfd5752daa0c63faed0b6f949554a12e5914cc8c28cd5a38d542e469f0dfb58df4994b2ecdf91b0c5d942428b95199a245415547d2e5aadb) (br 111 (k 6 15 0x2fcbb15a5f9a666976b11d48119a689768d2645d9a2d532448e8e24747c38d1324cb338eeaba4c6699225c6765c2c61e923267a6e9236cd6b3266e2ee9bd253d3b93f5deaec3) (br 95 (k 6 10 0xc336c8f2764f9ba66986ad122a09622c6aa3e8a3a44812c55a455235cb5424657ab88e3389f4bb2c32676a3) (br 75 (k 6 12 0x246a3a76d52950b30c61b2c324cd34cb15190a6193248c7b1a2a0ac33b52daa3555a324a92ecaf30d969f) (k 7 14 0xa5534dd48caf0b54cd763984f458c3a16374fd4632c9928c61abe9ddad2351d5f371929195e34c8d93c6aabe8e57068d1d233253e6d99c52c6eb4d3f48c91986859b6a3abcae2bcc315f239b8db33d5c4f866ae47d2245791ad16a8cd324c32853236cc334e36772ba8192346cee338c3294375924085097266ab54a91a7e6e7f1926d8afa38cb2b4ce354ee8f))))))
(br 111
(br 129
(k 6 12 0x1479da7a9f9474fd3d9a8b7add3b51e6f1b2c26ea72a0a7e16e58b44dd35cbf32e7b1d0c8a16ad28ea74dd5b32da217e65ab4cdaa8d156cd72fccb9eca464ad65b9472ac9f324b72b665cf65331)
(br 133
(k 6 12 0x2e22dccb568cd32d424d5a230ccb2dd4d186509a33fa48b76ea8f232829ea729aa7f1b15b4eccb568cbc68d19e82648554b24ad30cb76eca45cd3b32da2a48cb30dbb1d)
(br 145
(br 104 (k 6 10 0x1774fc9fadd970719fb5c5b9af4f04596d45246922bb7b9d99737292949225a4db4729665ab61de76a79af57) (br 110 (k 5 11 0x2b53b2bcd330cbf0c9a89024894298cdc30cc99b91c649429899cbd922abd1c6490298942b7) (br 152 (k 6 13 0x293514e49b99656ccb275495973a16eadc6ada27cd75253766d5c1f73a66adaa6d7ca4949b2adaa6d1d4f) (br 164 (br 80 (k 3 5 0x191544bb334cb) (br 168 (k 4 10 0x1aab4a8b3f55c5dd1c58934cd4749ba7f5d) (br 184 (k 4 6 0x29ab133455d4558ab4a916e61aca91) (k 5 15 0x5ec4ed5a66b23694e55da3a6e9faae55d4756cca38ac43691a56a3a95)))) (k 5 10 0xaf32c2b6b6996ada88b6abb5148b222b563551154e7225154d4e6a2a1)))))
(k 6 10 0x2854932c93159504b19b8dd4dcb1b386eade9e61c58d9d273b139a4977345619dd1c3b858ceccb9b9495de7ec3))))
(br 107 (br 129 (k 6 15 0x6ac2d5326214da3b1e9faeeb18da2a9f0a4dbcbf8da524ac9b52d1b63c958f65ddae7e15f4a559959369ba6b1546d0bab94d5a52b4a68e98adc8aa6a94a62db) (br 133 (k 5 9 0x3f96e45d5c94a468ed2c4bd8c4d5455053d4a6ae2866e4e69f1b) (br 149 (k 5 7 0x55d4951cc32caa49022b54230cb76886996f5753e6323) (br 155 (k 5 9 0x2ec9717b1fd76af55c16f835e56f51e9248d7750ae71b) (k 7 15 0x1470b7a3d5c9cd2450aaea4b6ca4b0c54d7b5782fb54c3c7856abcb74f97e3f9a65c4d18d858922cba2b49292aa95ac6a537115d334ada4aab511765b9298db467e34caf1b545551a4b0a2e2a6d2557b6cfece1a2b8cfcd3af82dabcd31a7572fe5fb1eabc6e8e36cabd2cd346e9f23))))) (k 7 15 0x13f32d574a4b792e5eeae59949374d1284c955e7f234cc3f92e5c6ce1cef65989e2f8c33255732cab99664a853e17c770d132d429f26767af868d24a19fc6c324d18da66988d1326530318655cad172d529256942b73764627ed532cb705c9dc8532d861868ad24a132e461bb612c6771b9ba6618f61d94a148d614c6562dc94b6c39c6c9dabe8dcde06bf24651a6648e374f06ed263685a0747))))))
(br 152
(br 156
(br 137
(br 105 (k 5 10 0x22e58adebf23caf33cd72ae6a9924fac6ada969199edf) (br 168 (k 6 9 0x555750fe5191f8532c2ea892a75a58ab42b62e40d579ba8f4d1534ce2e55d615dd839fcf45095add) (br 163 (k 0 0 0x0) (k 6 15 0x37caf0539966a95a61b2f576f95e29aa2b82d2b2f175bd7ea92a691a56cf1b637d1754b2f3f2a691cdcd7))))
(br 129 (k 5 11 0xb1675bd568d19965cdad6551e7a29ecb4de9a32cd36ec5d2b) (br 149 (k 4 8 0x37552375a62cb572cb454ed4f5bc5d3f) (br 138 (k 5 9 0x1331375191e6a996cd13bd693bceab4b2aeadd2a73d) (br 153 (k 5 11 0x322d1e255157eae57da55ecb7544d365869937af5be77172bebd9aa5b8cb8bcdd4f) (br 155 (k 5 9 0x15332c5d95e524af545be429aa55d6b5b8c76959723) (k 7 15 0xaf9a6616a2adacb571a6a8a5c50962c72cab7165668a16eddc644abd6ef6a9b0b6f1a65baeed759c5a971a6b3aca8b555eca54e8b472e6196df31cd35ceaeb3a8e1a77321469aa2af90b575946f9465d98e2e4ab325a6cba98b3af2c2a9aa3aa3571bb7319a142b76ed96c61965caaaad29eb79516594fd19bf4d1965cb3454b767717)))))))
(br 111
(br 145
(br 166
(br 91 (k 3 3 0x5b461b7549) (k 6 15 0x276ad947bdadaaf94957d7b878ada295761d47a5aa42b65baba8a37522878b7a6eb2a76afded8f276afe15533f8aa374c751226ada926599252d450fc73688ab6eb4c1fca95094531da335))
(br 186 (br 110 (k 4 11 0x2a2b6aaa87a8aa5ded991538f2ca3adc549) (k 7 15 0xb8d5d459b9a64a626658b5ded8f614bca8f494d6daad15bbd0916996e9ae74294932a4cf2dc9f152c3276b156e34489525d112489aa355c5615894d6da7d18e0b687966b1698fe2b66a64935508509fc286f65b52d52cd)) (br 196 (k 6 14 0x545295e6ae699222df3ae6b7aad15b32d5b8d35adeb4ace955c6951c2acacd056aa4b734e8a55c57eaf5563ea2b2b74ab8b7a59575e66b6d) (br 201 (k 6 12 0x294b709f32ca5388b16996e54ab4634cd569742dedab2a6a5b4cd3778a85162648ab2ed4b5b96d9ae74ce93a2a59ad5) (br 206 (k 5 8 0x15a3e9bab6adc1168bd5d5a5254b669bad3292a28ba3eadb35) (br 106 (k 5 13 0x44d275747cafb6ab43d1345d1f49d0a9aaacacd) (br 66 (k 6 15 0xa8af24496357b6ab45d1f49d1b15b6aea5b7469aa2cd056d45695e75adeadb35594162ad1f6da669bbc5) (k 6 14 0x16d0a564b3455952619625b8b754cc31a6b1b58abcd56d25345ec96d34f9e27cc316eb131aa5e28d3186a98b758d5f761a4ab33cb727c54b0f62294ab2dc5bb0c5bac74ead0aaa8b8d3755a5d))))))))
(br 135
(k 5 12 0x2f9066e8b6aa357ad95165c5d492aea4cdd4f27a6ed2ca3ad6bb97761c7c5acc3a593527e6f13)
(br 137
(br 154 (k 4 8 0x9bd359d64d891877545d3f) (br 105 (k 5 9 0x2c4c95ad1f1624f9aa64ac6af89da94d5325638fc5ccf) (br 84 (k 6 12 0x20da12af8f0cd27762274cda69aac9089a6a9445d774ecc365eaeb6e7461e4c3347d6494d52e244ecf6b29264f9aa678c961dd4499626a9451fd9e514912b5876b) (br 63 (k 4 6 0x15a5d87b6257ea533c4ec9b52976c3) (k 6 15 0xd23da949f1ba66b0cb1066a958658b24619622c4c9388589bc5d294c90e8aa2c54de096b53575d997564d4dd28b5aaf5f45f2e15eb1c48569763d98658a94c915f6ba88b115e63dacc3326da9b)))))
(br 148 (k 5 12 0x47d3f4dda5455654d49db12b0eb4a58d32b6079d14e659615ae6f8d27e32e3f3d192dd) (br 143 (k 7 14 0x51ca4dad755842c4c366b1a6753730ccb56a7aa6a6c588cb4de2426d5a4f43887356a6d6233c93509936d14a4999261ada7f12658d4b31353312bd9476b678ad2fcbb2a6b5b2e2e5ad4b619899daa4b1963bd90326ed65d8c351e969dadc32d265ecbba389b6796ea585bb7676d3) (br 165 (k 0 0 0x0) (br 139 (br 157 (k 5 9 0x192d34d5512a42455269b745d5794f5555a66a31ab7a9b75a8d6c586a337) (br 169 (k 5 9 0x28a57d7babac2a50ab5ed8b59eaeb0b24418da2a7176b2af47) (k 7 15 0x594bc97b6ad6b2af46c5ace5ac3258f5c5654ddec649036d17e6496261cd4669776267ab6ad6a6d46b75716e5d97b5ace22f9656e8a955d5f4d6b7472e6a6ad651597372d65d561388be6e85ad8b5599e4fb2cbb93ec9192bf2dc38936c5ac6ae2b44d952b12feb69f951534b75866f03))) (k 3 4 0x26a4dcfd37))))))))
(br 106
(br 166
(br 139 (k 6 11 0xd10ca2d89a349a35704dabae4ad12ec59a658d514cd766dc7cb792eb1aae69cec5d9a6878d1336a2cb) (k 7 15 0x2934716e4b977370da4891a4e8912c55a0e2b1268b2244c9329574ccd327ca89a6bf448cb525a22245b9342d0f4cd5cc7cb6972a48bb9194b57d239bb5ca5a6635ca5d9c6b972addee470f15f5b4d32fe3e26747266a5cdd9e59c56aa48d2468fa8ed3878bb11268a35af13))
(br 78 (k 6 13 0x224a911264b4a4d889204b138b26468ad549151f5235be742a55a3ee243891a1c4ad548abc7d15a8b12cd09b234488e2b7ce99b61) (br 102 (k 7 13 0x2468bae4c922e35e3e5ee469b1265c91f58992d307f8f8774eccb8b96d505555961e47d1743f3aa914955d128d22e8aa525b5578fd448b8b2c3d175491a4d917a8e4c5490a5691a2b56264e2435d366990f33c3aabd524691f4fd3b4cd154a523a8dac34d7246a2a94a568799361) (br 206 (k 7 13 0x1172468ba6d931478fa2e87aa48fa1e8bb4c58a528aa2eb721e8b936549175b9a76b2d28aae22c6ab891a64d96f6122695a2a91a1e8b93f45f12454b122fa1baac212343d724898565225153e8b932458a2a34d12ad26db448d174482f906a4a7649a24712055a2b522252ad225528d) (br 70 (k 6 11 0x48ab468ad48fa76ab91f524a5a2b57b69a2890691755a328b244aa44dc7144e3e4991750468d5edb931538915a5a849ad4d1448ad1648954dac5a8449231f4ecaf6055b61) (br 86 (br 176 (k 4 9 0x1515e5154a52b23eb9aae9dc5d0f75581) (k 7 15 0x1492bd3b21e8ba8c6852991926cb0938f94187a2e2e9812a6bba976d9196fa3d5c2ed6294a2a47c3b35d3f95a2eb71768ab02685513035745541b6ec4549154d9a65bb63bd2a2b8a2aaa92b4fd0f44d1545edba729ea3a6e9fa6694a2a95a2687a2f932462e94f45cde0e23e9231f35d3f45d6f8904cce6bbdb63e8aa5694a262a4d38793b8b85bb2caf4ef7b6b)) (k 6 11 0x11744ce2b119468ad452d6a58a245a92b34d2343d721d5927d05ae3e95a268b9c562b09121a691a1eb921e42b24fa4d)))))))
(br 101
(br 176
(k 6 13 0x27d8930d2910a50a06c90af8fa766396b57d5b878bb8ba069b18e67a565461e819fc8ba568999287956d303fa96a2a06b929481ad44f98640e7ac6a9ad1176c98fa6e30d3b40e2eb7)
(br 166
(br 139 (k 6 13 0x34cc7206336da63af6af8c75b8c96984fa9e67d6d5f9ad5cb6a06af96e6997663dbca296d57eb70f0cdb68ce99aa9bd8c9af8c9699655049f30d6f331854f56d1565bab4c325861ab53d9a99b51) (k 7 15 0x1374ccbb31cd352c31c6383cd32dc69dc75e57c9b266a2adc55f0ac7acf5134cba2dca5acf5f0fec7a8b512ee64b4c871f16e1eea2b69a703306b59b6999a6332a2adea7d5c4771c77136b3ab6a7a5c30c7b53d2fa72ae3be1cc791c3c27c7fab84faee559b70f4b8ee438ab579334ed7e5398e29d9e2be55a7691a7cafddc569ba6897264b0d5331e6f13))
(br 186
(k 7 13 0x224d1186439264f8d3559a10e5795b8b724d4127cab4098d0d2a12e469a244f9879d52ab48ba6e8789aa7cc3ce99dde97440b5a228ab348d3544ab2dd3ec4b7aa08696249f506da7d0811a542648c69471f28b1754b741537762541528db4f90f55986cd)
(br 196
(br 135 (k 5 12 0x1676dd872a31731c15e714e90a2c9ba5689f2aca5508a525caf5c8a558da226ab2cf4dd2759357) (br 139 (k 5 9 0xcf2dc30ce22b462374a22dc9f2acc35c8b72ac852b54230da21b4699f49d3759357) (k 6 15 0x376af2318e206b726cd309e9f4dd336f2b193a4295aa916e52a845b986228b6b1b443e9ba4eb26af1f)))
(br 86 (br 201 (k 5 7 0x21f3534c9b23e95a068badc29e1e8bb0c5f96eab) (br 206 (k 5 8 0xb7204932acbba946914a5596e9f0a78796e8fa2ec3) (br 211 (k 5 11 0x48c26d023794acf0fe8724c34d4a9f2ac40c9f8fa2e91adc87a3e5ba2ec3) (k 7 13 0x9348c1429baf90f9a9a6a51a6ab21e9995ec30c38ba6e8fadcbb97767917a9a8245d26559415b90f47cb761dac4996e4f98626ecf2acc7348408e244d44a8adcb1b4da552f148186199f578b98e27caba6e8bb0cab878b7694b5a2b5134e3fbb22e918812949a9ed41678cf4392648c69a953e21e7f26cd35590345d6e2ae9ba2e4f94f0f1cc8b2bd87b1)))) (br 206 (k 7 15 0x2e50aa92d4a10649c62e12e5baa5a534e3e8794b59545b69f44d8715496ed289f30e6a9d0855493a52b7438b345096d2db653e864a14c3295ba668d44db4ab696e6993d9a924ab8b2b747d1a25ccf44093d388b2209729d548af33d174d8b94f4dd5bb4a21f3d375a64f66a5d) (br 201 (k 6 12 0x4f4dd3348b96e9b93d8795725c8713e64987171334ae06b713e6496f4f31d371b70f38ec40e25ca1e68ec67a4e887cf4cdc685455242ec5ba5d) (k 7 15 0x2e48ba1eccad2b69f443d4a6d374cd0499565baa4a56e8da4553a45d0f9e99a2d4b91725a95230c54ad47b3d1b58d0a92beb99ea74548a94e945605695298629592dd186cd3888505baa50a3a94add1b58d07d5494a2a56a68cf4cd1a93d3743d1cda5454cd13a9e99a8524ec411f45d0f3887143d7268ec67a0e3b166854581548a942ec5ba5d))))))))
(br 81 (k 7 13 0x4dc13650b34a9aba77170cf35e2f0343c9d9264f95234c9b67c7c2f663dad0310335ed6a3abf2b26cdb162a0d2e3e2825893f3d1566da576d2762e189a5dc4ab9af4916db1993999771714ea4c0e9ab7) (br 91 (br 176 (k 5 11 0x51e56b9a7633cc7b44c981c5d4b4a53715f9eb1a56ada9bc7c9da9647e074d) (br 166 (k 7 11 0x35d1f0d2dc5858fd2d3b14518f5791a973726e5b4cb9a6b6dc469d263f331b69d9a65ad3b6393b1568527636d3b634fe69aa5939991f4ed7717136a5a669d94b4ccad346da4cd3b53a9247cbf4ee6f03) (br 129 (k 5 9 0x13b1b6ba8b95268e33cd3a0c7c47da25f9b617d9e64c5c35d5a368fa46ca537) (br 139 (k 5 10 0x47d73256558cf326d6919b69da5ca0aa29dccc2165655a76d330227a2a2d91549a76c7) (br 149 (k 5 11 0x33cd714f4b8ce9fa66639a636d5f4a5233f9935bd4ba29af1f) (k 6 15 0x53ca5b5cbf2965490a52da71f1fc9712ec758c2ae4663a97374fd3b0db62cab4eedec9a973323e639ae9fa6e9da672929715)))))) (k 7 15 0x4ed8e27d5f3715b52513a3a669bb3c9199e55986a7a6ed726a0cf34cd7abc8d4753d2631d4227523a495f0f156186852a450b36ae2ad6b25c91b4d265d8972a5a52ee77171474cd4b1635767a9e579175fa6e45d376bc0c4d8d1626a2548c73455126c63b4d622764dac53e1a28d26c3daae47b4d4a55c9b1ec46a964db2eafdad9f1f)))))))
(br 143
(br 106
(br 104 (k 7 12 0xb0af2ad16156e747d2aa36df446abf5d0d0d44b1be91a68409144b1aed24a8abe4cd5fa4d34aa891d55854fd6156b3a3e93f33c51976599125c9f48daeca4a68ad536a3151755854d4db12244a6a54b12d56e5854d858954549faeaa2e4561526a31d) (br 92 (k 6 14 0x11d15aae99a8e8d358682476daa49455069a9715269a9a8907d2b54d4a456d251d5b94d335525251d4a6173f2526d58d4a6825244d33562b31916252958b0240c8cb0b22a4a8315) (br 164 (k 7 12 0x15256d045449d5b86d5349d579525f9150da4684a4ea2b5156a444e8bf274da8e8859e49d2649524469568ad42ca932ac42751d588f24c9522a44d1528a99b515e44b99acea9ab1569c49fa8a999234cd3b34d0b2a56216a99dacaedd49bd5ea214534ee271b08ad26ca32a4b106956ad52289) (k 7 13 0x4fd33625815852b4ec4cea2c689a58b52b0d0438b12b887158b525c5a9684912c599448b7b0844d873b4509344b0a48ca454561a2a5379044b53515c5612455a09156d4561179568ad57512b1a2a9a255a964561134590822cb22651f68355))))
(br 111
(br 158 (br 97 (k 5 7 0xbaa9274c92c42e952588e665ab45450b4c8f242d22dd) (br 88 (k 6 12 0x25439a1668aa34d12a42d1d4293b9d29a5352b892644c99464869a166d475a2711572756e33cd135cc985936a1166678738bade4997ead) (br 100 (k 6 13 0x62da12159d5344120c9912a4194233cfa254a14d90eb71069bb1ca693248906a51a250aec46d6ebf) (k 7 15 0x11726cd32a547276ab834cfea292b3bbb89d286ca40cbb34cd7374a9a084ba929bb4495374852763ab7052a7e6eb456e6b98f0b1422fd2254a1c688f250952930ad3756e2dd8e5d961285966ba643e88596ea15688eadd5116f0b68840d22a2abd52cf)))) (br 148 (k 6 11 0xd4ae2912c54111a499326196f615e442ca3b3c52d2eb7324a5a8ea2936fe8999658491d466ed11526188ea94cf689924c902c08a3a6f5734d85a884ce155520682dd) (br 160 (k 6 10 0x2c49d2a42162a59e61cfedaad1a91654956d5418669935495699b61041db55a4a89520eaa52d0ba48cf9b9375fccd32cb152676a10a9284b7526769b9376790b5b586dd) (br 155 (k 6 11 0x1775b987495842de93552c22de936d2469d9232bb3ba4ac2abd44246a396f49b6aa34d12345ccfa8ada4c9921ec4ca356e12264d45871516e6eadb1d) (k 7 12 0x51d7730c6399e68a970b0b1a889369a163749514d511fd6e1bb5161cec5da3633aad5556185a9215168de4a8d54bf8dda8d246254a61993619dd14a694d9fa8a66949614b333ac4a9b3f68852677456ec745b8aeadcaeb3aa530d1d536764ee9315149545458594d5da9610b63d26d60c7a4c2c42d515ee936bab8a8d151d05bdad75bd8dd5aea2a6d267723)))))
(br 141
(br 160
(br 110 (k 6 13 0x10b3fa8a4a9522858e5d8a965adc6399a5d966db0972ed6e48b0c6d8a2aa4815b986bf0b72b55240942cf) (br 92 (k 6 12 0x26471174b09f54d14d604a9aaab4cd37a3eed44feba66e4457e9a534ba5699b49063ded6e5497751da6536173d0cd9f92e335676d) (br 86 (k 6 11 0x1a913aa11325fd15275436115fa6d24659a667b4a54a1661cf4684795b902549321c8cf9e9876d09f2fd6f24eda5bcbf24eaa42e7ab1) (br 62 (k 4 7 0x5b416671714995496b3d) (k 6 15 0x13732eaaa16a5916d433543855b429ab0a55b5468ba534994e8a12a6da66d244cb22c4ac2264a950cf4295423c902669755893423542285525927a6529a33466d854216349334a9b6854a867a71)))))
(br 148 (k 6 13 0x5d45d5558568ac35d0fa36df4cd2765868e9fa8aad0a54fd5a2cb5d3e99ab90589a3895b8c4b4481604b15485c95b61103812c45ab46165a5852cccf69cf446aca51ee2d0b222dd0f33cc930da2dd) (br 158 (br 133 (br 157 (k 4 6 0x5dd4d374871664fa5c6152ec7) (k 7 15 0x58d675256958440d6e478cf4b9ae63dacbcad2b0868e15495869b9b29f8f30a2dcd731ed7892d2c09b6b0881adc9735cc7b5e0c1fd035b90e4792e6b98e292d1604b15869b7d1aea6ddc5c9a26e9926d98e535af47192bc8a1c8902324a6a87022e6c365)) (k 7 13 0x1474ecc4962b0aee254b0b4aa7a927f516764fd8540cd7a68bf1bd37a3adcbb962b289da9aa1344b1c4aa4588db5dc81dad6e5dc5bdacc33f9362c46d9ba63adc9ba3db427cc912a5c8da56ac493a39612c49337583b289116e3b92e63b44a6aeeb19d99ed3)) (br 138 (k 5 11 0x13317730cbbdc5ad9bb12958c3596935f1a33b0a4ac35f19e61db66e698a157e66626774d) (k 7 15 0xcf344dd069afae242d71c28a5599ba3768f49147b095a285ba6885c9b66798ea3c2cc899db8ac365a4cfc586d29f9ba15a4eabb693353f376933b2c26e9a25b458d7cd32c365a4cac526caafaaf33276b8abe42cdd6153f5152b4cd3b30a9dd7d65a4d542c66e054b0c9f33d62a3cfeda43cd12deaeacea3aaf3785abe342b4db4d1584afcde8a6985be5c34d6250e94344c7a4c2d899d9711a74957e674d)))))
(br 101
(br 176
(k 7 14 0x4a541081d14b555d6e618d310e47c2cabadd7152ddc21d1752a244a8b70e2a50c5722084ab0ea540852d514bcf53b515924f55554d5153d4b04264abb45525a244da452d6354e7aa4a8aa090b26d51112d352e774d1866da822de5715206a2a52344c3326162b4c930d3658d033256ecf)
(br 166
(br 160 (k 5 10 0x31d1755e6685a965254b556764326e9da9eaa972b6ebc9eb5257e92aa902555725d) (k 7 15 0x296b1cf49da67490a5e250b9ead24ce9291899a96b742e76a2a6ed113d68a042546505d38b529932455c8689a84b4b467a2d33d48d375b62aa2d441a7856658f45c9ba97539ea2a2aec3b4ab7a6ea1a4a4658d4b9de046e869a6ed15b62aa4a8b71))
(br 186
(k 5 9 0x149544aab22b6a925cd04a0c74a0ca4a2a825065357)
(br 191 (k 7 14 0x4cd374ed5f52d5d4a4525a35520494dc45de7a9da535121e5a5152edab4cd4b5b9864b99f41292a8acaa28d35b54952d334548195830cb7325a2b490240ea35f09960d4a61902649b7535967a15a25e7aa5a6ed15c551948cf4cd5352e8357) (br 196 (k 6 13 0x52d83689433d4ad290711655a615424ceaa5cadb41085aa4b5aa6c92a6afde46992e2dd92d109729616a5aa689a867a345519193d53c68d151595a6610f3d5568357) (br 206 (k 5 12 0xd3ababb3d4ed4b4756d5544cd65a4844eae2ed7d659ea3a2ae4bcf65230e76a2b44aea5371) (br 201 (br 86 (k 5 10 0x4da946f27a94a04859368724c26cd352a7c8ba644ae824a5a74f8de2475758e16b715e45a1ec3) (br 76 (k 5 10 0x4f4894dd290b2328fa5cd046e972449849bb521bb516067ab6a925c9c45ca049ea3a669baa1) (k 6 15 0x14f504a0d4529181644afd45155a67ab8a8a948b9a096d5c69357057eaf5143d696067a8e8a1a4a969194999a564f54b5465285))) (br 86 (k 7 12 0xc734d0f1a6af2fc448c64d952cf24c57a64919264d89b34d4a9f0813d88a555495b68245d234a53e33d238594115d0b45cdeb7112504d199a9687b0c292aaadb4142d6e252a54553e2a49b21f0b2dd9e141abb0ea5abd3343d87a7) (k 7 14 0x68d255116b68b4240969a8cf52913d335a2409495088acf45cd05291694567ab8971a2a52a08a0cf59533693571694567a524b9a0a53a738ec4a2a922a23ca94cf4567a5c866aba9eb44612050a5d0dd5a4b91ec974543e913512894147529644b4aee4ba2b3d5b4b917349388dd2242bca96e97341308b94085a9b45c9f4cd07f255455bb754299)))))))))
(br 91
(br 176
(k 6 12 0xb95b51713db6cfd495149fabea7d045454b18f3f516fee39694fe933b145456969dcdc2975f51d659e96d51d71a489757ccfa28b9d1d659fa825a4859b6a3cfccf94a6f57)
(br 181
(k 7 14 0x6e89752e46a396d4567e99d242c5474fe935d595510972952a5f87a42d8957f3a2d4fe36e066bcf45ccbf5ed5f9ea96a3a6f2914f85a06a5d04a4a8291b029b855d0358d24a5a469be048adc541b6a7627ea5cf5411715067ebaaaea5cdc31e7eb7a97238585accd474ed41cb8374e65f4ba5acf6a34d)
(br 186
(k 5 8 0x14b5154950452d3768ca4a28a4aab3342d4ba087f516774d)
(br 191 (br 166 (k 7 15 0x2b4b92aac29899ea8ad4985d0b322df3d516d2276512c55fa4b44d09a12c49970692a113da5a469b94b9de044ccc5ade9f2dba72d44ecfe5d9e93b8aa8b512922ed4b9ba8ea2dc431ccf9fa665253f555459da9741) (k 6 14 0xa3cad37312bba8e596d2595895df033d5449eaa31512b515234debec1aeeb8a1642d234fe8eb7d2419d376bb47595454def2344ddc8aaa12ea5b44812c5819eca485a9741)) (br 196 (k 6 15 0x2c4d1918d1b2ae2af8dd94d14a2b0abcd4494d2c1a211d961617f65c1a2eafaef3d14b9ec55331726ed042567a506aa1af3d5e5722e78e5548eb033d506da4f5bb4d) (br 201 (k 7 15 0x292d12529ea04376528aa82a4836e16bdabf3d5b51552545ce9c44ce92a889540cd79e97140e52850d34a9515068acea066ba6440c9785a6635cc34da9695ab44fe96b9a8a2deb3cfd575cd4b2ee6e4de062ed4b27b47516c62166daa33f2ed4b34e462a2db62cbb52e674d) (br 206 (k 6 11 0x344dd95a6e99d2565155a3a9eb2a7e9bca4525a25a50258867d1d17c0cf4bc9ba68d14bc9ba4f702a493d524a4a66d1172389a277588d14894951c85a965dcdee34d) (br 211 (k 6 10 0x4f52927aa4a53b15046394669891c2d334acfe819ae991035be164da4699a964f52995ab49bade217839f9414de961773f918afaed4b99852f2ed2a16a8a549fb8ed1aa29b9fe774d) (br 216 (k 7 12 0x4e9c4ad1b69f99e4cc0c94a83812076f147c5a56c1a46292714acba40d324da5c3767aa4a1491a571520618e679a33f2e73748e164cd235d8b8aa33348d036d8d12e5373745e72ed2a16a89b695516774d) (k 7 15 0x1bb492bea3cf5292925b572505516e84bb1d426ba644292eb7a2a81a46999034d97335e965253d5152995ab455e928a93264af223b815a5025e45c95b4927a9de05622852216f25d8e67cfcd340c5b5b6c59373327e69abab4a8a99cecb6d2e82153495e5552f2b9192ddb896d5e44a9ba238952e96b3da893b4cca8cf5a92a2b8e155513f9da66afd25a34d))))))))))
(k 7 13 0x85dbd8e669766989442d8e669771724c69afc12ec735e1669abe34d0b26e7a2468212363db4d1a2ac45889f2d69194ac724637a1cd7b78a58b9174ed264ed7e10eaf2fd52c309323f364f54148d454cd37a58933d95152ca0a968d2da9b65d5fb5852cce54a2f3d1528bcdd45504a518e87aeaa29a6a5c8e16cf))))))
(br 137
(br 111 (br 141 (k 5 8 0x1291626acec870c79da4d6b26e5dcd52355a594a15889363b3c2b3374d6929d996c3) (k 7 12 0x5453f515390d15c54a3c9024c992619555e49fcf4d18bcd485afe5da962a35552676153490bcd5e926ba9b519b85dcfc4ecbb536a3378a8b12a23ed55792eaa6d249d95ea4b466a1425555b574fd371a6dd9cc8cb89025881f54a4bab73b33d37b08b0cec9dcd53735da22a5812c431cbb324fa588d66bb467a2a2409a2a52645453954976c92a264b0dbb29)) (br 106 (k 5 9 0x272a6a2a94d84b09029ca9b552c294a2ab91ae2c4b8a456167d241f59e2350b6ba1ed1) (br 101 (k 7 15 0x4a52346d2e53b0e12b30d5f6f58c61c6ca8cce6e40ece5dd8729c8da6737afb3d57216c70a8cce729190b57cd395868ccc6e99f2b9e8aad44d15d4aace66b172525dd299b863dad4d998a94d4d39583b98f35536470f) (br 141 (k 7 12 0x16d1867f4d4bb94e34ca4cd68e4d533af8afcad394d67ecf1862aa61d257367cdc26e8db68cf4de6a69b1c4f8a2a8565336b2d259e4d5b611eafd2493595870f137679324f9866d85f96aa4a06cf26456d67a4a7cc336e6a2fda6d7) (k 7 15 0x5c9bab0c5c8ba6b3f27eaf4dc45e1669a6ad71a2a7a922ab355153b8b86bc554945d47293375153b91857a3ca8b12a4a8450d56662aa4f70257a85034eca7a7f49142dd9c92bb089da8b234cc2858e6195e9b8a95f9af39abab46ba2e28450d56664a53351d5717f3710b95cfc29aa1256aa568d39eac31735e72a3)))))
(br 149
(br 101
(br 135 (br 176 (br 105 (k 2 3 0xa5324d5) (k 5 15 0x25eee61d5dc9695635767aa796b5955da2a82a4c2d6d)) (k 6 13 0x13d0ad5298664853d5cad559354cd454f712324559868f166fe526ea2aa61b3e366ab449ea8a0f6cf9aaea8da8467b5eb39ab41)) (k 7 15 0x11d6e94a8ac6d0b48c26e61aa412f451fe9eb74d6361613469f5764d7b5bc6496b0385a46cf26e2955748d15053a86aecf34e164de0647abc4de3691afc5bd3b2bc10ea157a96168db1c9e9726e86795aa90f6b742d421a73d4551d4d4e20f73542cb7c88a2a3aaca6b4f2366a9bc8ea3c8d9864bb3da20f6c72eca298f0b28a9eabe5f88ed3b08dd56ca159c8f33e8317))
(br 106
(br 104 (k 5 9 0xcf11d42d9f03057d5d9f2319e53c6c2de06206b78da16d745d0f) (k 6 15 0x2fccf45d0f25213b85a2f614a55a8aa3a15aaeca6aa35d55a4a441034ed0f56d86524aa9271204226921a666d256d568cd5751d5cac42b5492e60687a2f41))
(br 141
(br 129 (k 5 9 0x2c73ed997b34d35bb8d328f5fa797753e7ecf1475b8b74d59ed715f5b97f37) (br 164 (k 6 13 0x1269ab1d3735c214a11bc9357d1a595412c552699419ab3c12268aae7f5159e53e7e33e8e4fca145468b3c776badc5496e9a90f5e537afb06c316e54941afa6adb) (k 7 11 0x10e4fd4f3fb0e455aeb72344e59ec9a2b352f651a1ea90d753d334fe52ac9292dd472b2a3db4d39e83badc58aa4d352e8a2b6a12e458943550b735d0a34926d19ad5c58867a045c9129127e8799f412c5263488168591152d0a44d0ac50a0c79fa2e6793f33d156badc669628d10a9caa54365)))
(br 135
(k 0 0 0x0)
(br 176 (br 129 (k 3 4 0x1154deaeb7) (br 156 (br 105 (k 3 6 0x276a9acaa0c5cd7) (br 133 (k 5 15 0x4f56e47a949d335424a93d335724ecc356b1d4f0a55099a64b3c63aca9dc5cd7) (k 1 1 0x13b))) (k 4 7 0x5249fca53b1869dcdd4735c64e8b17))) (br 156 (br 160 (k 2 2 0x27717) (k 7 15 0x9926e8badd3518e4f4d73256e4c88356972a4c2c679725d9ae5fc0c35c2155a44b3e164fd37918aaab53d8bac42079119b8150854a06a19e8b75c93d576926e9449e89aa06ad5753d196925c8b11628ba0615ca585adcae9ba99509843037d3355d40e92595372cac0c5d039e9ba7130213735d17859a7812c5039e89e95a4ae04a1706aa81)) (k 6 11 0x13751cd72533f1422db027f19ea38b69752c67b4c25e7e4fcc7374c930e6e525554a5452473f0d157cdd9e34daf0b17751d9e6990b6b9154fe6f0313b30e7aa78b12ae6a284771a7233768b17)))))))
(br 164
(br 145
(br 168 (k 6 12 0xb68ba66aba5e5ba15535d877b54dbb66eaedf1555e567abb2cab99aaeb541c57935ca1be92a6eabb39) (br 104 (k 6 9 0x37ccba6869564b1569ab550f68d9966f90aa111b25d6e5798e4d5beb31be5babe9a8b74d62aa3a16d7) (br 72 (k 4 8 0x54ab4711ae852646b942b716e58952a3b7cd5) (br 184 (k 4 6 0x214afce4589726eadc2b54758b7ccb) (br 56 (k 5 11 0x66a3a9aa8a5b557ceb4a536eac28cd4758557722b115d4fc6d2f3572d56381) (k 7 14 0xab0b4752644e4df5084297e6adb585569725b54f57d6755ca3d7742264df35782b10df4495d4a95a2724d5beb12fa8e9a559265439109d34b424c8cf2369fa72c712a6d12a2849546abb572d563811554a97216f4d1ecdf32c54ce499509443496eac93226742e08b7254ad37dc1588b910bab8b114499bd8ad5d53963a870261))))))
(br 135
(k 6 15 0x4dd3f147859a62cf4752e6a9981aeb331d9e65c2c9f264b10aca149985996c3141679876b26ab6a17479babf1b)
(br 153
(k 4 7 0x11b4fc16f6b3266ed1d978daa337)
(br 141
(br 155
(br 107 (k 6 12 0xacafb6d2dc2f74d4745b682dfab28ea85a55bdac67b2605b40e9b7b33d6f4716f53e9a12e5adbf263562a2848567c2c5ad0b30e9a4559f35) (br 103 (k 6 11 0xa3a244fd6358a8355374b1986aab442b442acda21ada158de4a394a9a81846f439fc4b2456e10eb7e3935b1936a1) (br 111 (k 5 9 0x1cd9f53c8ea82589aa9acec31d6e6ed1c196669629fa86bea3a7cbc966c3) (k 6 15 0x15f51cc34fd4f27cb1085ad6a3b44dd30cc7598b23593f244d12c6aa2aa59b44598d6b1bc89f5153f26c2351dac96228b44b92ecdd2becb50adc5b93e6a9622cd86bf))))
(br 157 (k 3 4 0x17e639bb47) (br 154 (k 4 6 0x50a8268b5c3468ea5b3cdf) (br 171 (k 0 0 0x0) (br 159 (k 3 6 0xdb51d6f1d2a50b) (k 5 15 0x35d8b60d7b5ccbddacb5e1d8151485d8c2dca934d0ba3ac33956d4b0bdd1e3b6f27367))))))
(k 5 9 0x55e165c503a69bf371be8598f3b272b090b6f9969d8b71675bcfd4b28cd532e6f1d)))))
(br 155
(br 129
(br 148 (k 5 9 0x2e5556a87d1b59227ed555da29eadc5bb5c5b99a6589da96b7166ab68a7adf) (br 141 (k 6 13 0x2648d354b127c1f6aa5c9aa9e93b177aad7cd55153d6889f65adc28ab73553d2c5a26e850adcd12c4dd6491766996df0d12cd8f37c5c9a3154fd6e2e50b6ab5c8bb062953f2cd6e2c676bf) (k 6 15 0xb9068dec9b2acbb4ecbf5b9922acaaac29f2fcb7658b7324cb1afa71639d64c689bb7516e449ba4c93e65993616f9455748ad3555505aa15b7d5754d4f4dd9cc5caf956a994d27a6ece62f33)))
(br 139
(br 157
(br 168 (k 4 8 0x3262aa0b7eab7527ac2d8437ef235ac34d) (k 6 15 0x5bd63059d6f68de4dda6aaa29eaac6d5d9ea8a2baa2d345e53da6e85855dec255567a0dec344b160541bdaa49e94d4f5a2aaab33529ec7afec38cb2831bb79ab0b))
(br 101 (br 206 (k 5 7 0x13d4e49e9bb811ba7111b9eaaab6e4453572aadc421e9728cc78596f61) (br 185 (k 3 4 0xb91ac5b956a11bf67) (br 199 (k 4 6 0x63afd6f1aa61c3c8db3d4f) (k 7 15 0x9ade53d704aa97550ec5a928b991454f535bc903a14e4cfab29ce446fa7aaaafe9cd4453d755dd594d6aae9b5eb3d045d8df5195b5ae1e5a95514a4e9737963e046ea7ab0ba637c99b459154463a1f81bc8df4cecfc7087ecd3643b3e266bd8e6a942eee2eca32d70f31f03b9)))) (br 199 (k 4 6 0x5299f1b0d7255458da66b7) (br 206 (k 5 11 0x27a6fab26eadba164446d8419e6b9fd0f31e361631b519322dca942c5bc8e724e5354f5bf81) (k 7 14 0x5450b216a318eb9ac691a66b71ae5bacead306bd8adac454b3d462dd8e2a61e31cb7264b63b8bf33cb713f48d6e4c97b58b5cafd9ee635cb71465be078f1b1352a6ee2ad364d567b1923cf9ae58d6716ed7b987b67d7735cab5ad6348f8edf14129a38932bae06365693d1ba9ee05be4f4dd9cee45654129a428dd4caeb818d95a2ab81375414f5be4f55537673ab)))))
(br 135
(k 6 12 0x55d5115d859529aaa2cb37c589924f99e60d6bab9864d45366b574293db98d527ca0b0d971b4cc57616216cb28d425791b1d)
(br 133
(br 107 (k 5 10 0xb5679325893f1b067916a18da53571429731c5696eaf) (br 103 (k 6 14 0x2368504db1ebb857a15cc4da9a9aaee6d29f5f8d863ab4b74e6466063aa125234539356468eabc9197b27e36518aa9a3235ed294755ecb) (br 87 (k 4 7 0x32d8e68c8c5b8a5659ab1d0c7bc8c7aaca4b3) (br 83 (k 4 8 0xa7c6d3f0b55349f9da7250996c7) (k 6 15 0x619fcee13966278be1224394a6e8bf7b2ce9f1b52d7f29ea316e2de76284b7ab85bc76de5bd96c708559d555b91d0e6c750cfcab83fb44dd50891a3aa16389731d969f)))))
(br 153 (k 5 8 0x173264d54e468aa2cb2beb6d5cbda462dcbf33d2330d96505594f6af1b) (br 148 (k 5 10 0x13935435eaedf0bd95e63b1eabd54dda8ceca89a2cb) (br 142 (k 6 10 0x5bcecdf32d392da604d75156e30c5c8cf59d238aa7ab76585eede5853d5069eb72c2a0b7cbf57e771b) (br 138 (k 7 15 0x15f5853d0bd966b761702468b75aeee2dd774fa842dca957d43415cc2deeeb6986cb2ba3469a1a2b7236aa55682548a0d56bf3b0b9c092268ae2157509a38110b712bcbaceccbaaaba4ed812bc5b986a9d5d9332cd51429db8ad4d36a233add0afc0aa265d567323033d4264e05915c6da14bbcc6d715448de45a24ecd15ad9133cc35067b35) (br 141 (br 157 (k 5 12 0x2c216f5b9bf4d29b773745faa67b7b1af9e89edeeab4157c9e981aa955688d14f6b335) (br 101 (k 5 8 0x2dc5bd04d50bf4f8d26a8a1a0b3c6ac8c68a82c3) (k 7 15 0x27d2333cb6abac28b76e9410d26bb6e4cd54b93466a57ca99c89aadc9f33e7a5049f57d23ab93d2be91d5ca32671ea10b726ef6cfaaeac8a32b69ed5e6a9ca142f6cf28a67d7d42349574f539429454e64773))) (k 6 13 0x15133a5e66b4d16e9d9c47b2ae8526a5c9ba9905e4b7bdad75757b3a2f2cedee7627755276abb466adf1512aaceada61aa7579ab2c2bd3bbda7ed51512a2cbaa9531ecabaf3515c5bb39))))))))))
(br 141
(br 154 (br 160 (k 3 6 0xaa9ae67d5d0f20747) (k 7 15 0x2e429499c4af21a465275891ae851726593b4d264adc0a84c30d733ccb50ec4abaaaaea66a3ab7912ae9d88329d5b508a13895b40cad5cac410b9d1fd5b35c6924eae56ca7508cf4cc14eaeadc5cdf658a6a2b1737e76d1)) (br 182 (k 5 7 0xb11a3811699fdcc5b94d215626dc0ccb14f43d42ab99733) (br 133 (k 6 13 0x77aea7e5b98e6bd5c932ae5b98e6fb2d0329658581b2ae633e0653cdf65c74639aea3a2e81917b2ae653d97390648b4adcb168d3c34e9ebfa7e2e68d735dccb5fc5b99265d3c63d1dbf3b) (br 105 (k 5 13 0x1225054a4391d499324f9921ad6317276b5903a3858ced398bb7cabb5d0f12264962cf) (k 7 15 0x35c6798647206aba765b1be6ba0d7343c4fc41679b6a384fa84cb55e6622ea39bea12c6721631751e76a91775ad57bdaba2de2827fa7cec36d7eb7a9f574e4b7ad6abacf338b9ae0dd9dd3d6352dbe2845852253b0649d955740e7e282bf1bd4f59d9ba3827cb19da722c6ae99c5c8b8a75ecdd67cfc9da2edf35ccda9f47d98ae962a0cec8b99e6bd3c50aca81cfc5fd1f4ab7)))))
(br 135 (k 4 8 0x4a45a6ae52e52cb5854d4cc585971d) (br 148 (k 6 14 0x31e173f10b9fadc55cdd0adb08c768b0258a062fed129c8f30d5f3f85b7c34cc96f9ae9cd3d4732c56cbf14a3e92e6e95bb0c2dbf3b) (br 153 (k 6 13 0x276819731a2a0dbd5f277575b8b7b58b75b55157cd308f1aca168a82a8d34544d3bbacaa9dad962c450e44d32ce5dd59b999e81d46731702d78b5bd34a8ce62f1d0acaa34d8ba2b3f) (br 139 (br 156 (k 4 5 0x40c819bf5353c819a659ea6cb) (k 7 15 0x10353c69cec498ee8187d37676df151a9a9ecb055adeaeb994f818b7aa34d5ae76ad8546b6c1916bdae6639a65055181d5cadabf6b0d3abced960b1ceaaab3d5c2aaa0ddeaf5b57d0351c658e2adcedbf35)) (k 5 9 0x6fa060d72fe06df8ecfc40e7f390c719263b7e1747081c75bf3b)))))))))))))
  · exact (br 134
(br 107 (k 6 15 0x1394a4d106a8fb394ed492532d60829caf5896e2bdb6c156682aa9522c5a26cad45996a21cb6aef1f5b91f679b71927a2790e4a88dc7c8fd5d4f58916d3) (br 147 (k 6 14 0xd1524d909fadda26c9624b94e67b4cc112f36d1f33ccdaab24494da34511324fe3055b1a26acfd22344aa95597ca56aa2cb444457b465a699926cd7c679b66699625d596498a5ed8268a3e5a9b2dd) (br 157 (k 6 14 0xcdb385196b2f538cd46c60a5252cbeae4b8cda792f2b4d1305194395e5055f4663acf0bfa72b6b44d525ac1978889832f57a3ab726d47) (br 142 (k 7 13 0x19a2333d334b560860cad25889a614e4e68eab304c5648c12d451d56c934daadf095c654134cc98f9412654d1a260992df9fadcbbaa64396e95aceb7a3653ab612c8dab6a19cd6327a589a6af3367e282a73748734e9ecf) (k 7 13 0x34d11065b7cc536ca7b3e2258853a8f2f4fd2d4ad1947d926cd14374a5304ac99296a4a5152d496224453d8c85390f6394aac559a65795ad56f86ed051b494d34b4c125a29ea712597a369fd5e82c92869faef29237196784fb25293463ecd)))))
(br 107
(br 140
(br 109 (k 5 9 0x16e6aa36a511e338b52855e47c8f2bd6ec125c8faa6b3abe4bade87b3c87a1315) (br 91 (k 6 11 0x304cf2cd152aea3a6e304b333d159e89bcf70645d1d22e9ba8b3dba937b39e447c6f23e47b05772951533cf34b0a545cde28e8bb05be4783fa95778f841d5d9e87) (k 7 13 0xa124a4f4a168acccd1424c9254252eb92961424cacd693067a4792e40ad44dd47564d6264a566abc6f8c1615772cca5456962e8598a760a2a52d2cf214e57b046aa4ab32948dc559a0f250b04a54567abd12550c27cb335d5e96183572f50e2cc4f96662d5d9a29687a76a1d5e7a55d43446ce52ccd21ebe304873363e27d1f4ee2ecf)))
(br 132 (k 7 14 0x1711aad128492a92a18ad2de3ebbadeb3935a7a8f4b15b5f0a69073d67a2a4bd045792e5a8b5335aa25cb33354d2d53e2c49521c95acc5f4556f370a1264a94a90e565674f44f21d668a84f90e499255249bb4453ad4db4d4ac95a2436922bb9b2a6a5c8f9254f8ada7a7288acd62d3) (br 136 (k 7 15 0x2c65634479515159baaaa12be4ba8641a6e25cdf92cb40969964a4495ac124a6f95ec51663695e44b456252811d65a0aaea4a6b2b19a8e8cd92a6b4367856942b15e8a925ccf2bd4f07b4b95f376dc3c344ad315375245992f25588b124acfa6e47a1d6ed3) (br 138 (k 5 8 0x4b45e96f254dc69ce44de1e69ca48796e6ab44d9) (br 148 (k 7 14 0x11b69cf46f9aa8dd25434ac177a5d5c4eeaf4128a2dec6aaaef1f283172ef375a96b36c2d5825986099d9f4b1458fd5c36d6a39d6c26b775163ec5ab75345c60966344c16797b2b1aaaccde1e0f64b91f59ac44de9a59adda725) (br 108 (k 5 10 0x46c43d8268853ed6b324cd16996a13559926a6b4cb55e8b32d47b3056f25) (br 104 (k 5 8 0x282b534d0f11d679aa3556a10f58acda725053696b534e3b390cf2cd626a967335594ae3b2d) (k 6 15 0x13d12f2511f51e3a9aa5a2d5429b850d248796a3ecf4b912d474cd2b4b55891a43d264c834932b50a9c88995ac3d9e0f24cc3cb55e826502b55bc9682c1))))))))
(br 147
(br 136 (br 155 (k 5 11 0x3f1bc5994a2f4b11bd4f0f0c92f54e7f21d6f57c2c4db3394a36d96af15eb7) (k 7 13 0xad25a69992afb44c513b4d59edd0d1a0a6aabc3c649a211d5665867ac49528b2f478cf36d2e4249daff7923c4bacd4e4b541578c934d6f25141ac92d6d8dd9786ca1f5917b43cd9a0a776795d54a0a56196cf56d2b25d925353551547879a75fd2f57d3c33cdb8792f698cf36d096e992254d52dcc960c47a1e5796eb195acf49)) (br 132 (k 7 14 0xd30ad14d559b6cba7b1e4dd2b9fa9c2ccd15398a58a3cd547c9e9b6928b9d5d5524458ad5a66485598a59cf53b4ac8ec94ad325ba0b12ce7b1b0ab9e90ecb4ad39a0b3c3467a4a92527b5569992534970b1a6a7b1f1629ecfe6e25495ac55929a2c59e5ccf68219e9fd046f61c9fa5d256dadc27acb314cd9b8d1284b1244b56994d4e682af) (br 148 (k 4 6 0xd13145354587cf55b27a6aa3749) (br 150 (k 5 9 0x345414e51b0564b95a96f23e1ec1a08b1504c96882e56ac133e7325) (k 7 15 0x43c43d5d1b582292c1a6a37414e4c9364af9aa6ccac196cf2f4b323e1e5b9792cd566e8b95a8912e55f5546099e5bd0551648aa962499aa6496f49166a69ba5b99e64d05a230467b2672159879a6b14bcdb2fe58a5e6daddb325)))))
(br 132
(br 111
(br 140 (k 6 13 0x2bc9a91aab08ea45352858a68adc4fccf455250a2a1a2eb929cab2a5460e72b46d3947d254a89f2aca966b245495e448b3db49fc75726691ed5) (br 110 (k 5 9 0x2a44bae6568ba3628ccb8f92b514a792b242aecd28c5ca1e56475159ea2e324b94f64aab) (k 7 11 0x19b254449ea7f291425c9625b895a2e8d94f2be3ea167d04c522ea3aae26b692735f2b644d1e564551ba789ecad4b46e9229a67cf4bd8ff3919f2b8f8a74d495d5d6f2af5f16f1f92b4c9fa529a8a3d7d419585199b2b52eaa0b14bace53a8f2b46e9e2cea0a8d4b2c4cd8f8a5ddccf5bc2c52f5f47c8f9ec9cc564ac9)))
(br 103
(k 7 14 0xa2a729ec651d1418caab354a435539ac8d6b39629e99b2b0abd2e8a445519a8cd2c4a7162979d90e1464399add10e66d544bacf5f273419593b69d254553519643c75679ed3c0cf4f17c519677758c478be41916bb96677abace1ab19504a1324d35b8b72c57718a5ba9650562732bd2e4f42be7a95d05253752943c7c69a826e94f4ecb4b4ca78be39a774118a56b767a4ec9da3a9ccf567564db3363317)
(br 139 (br 91 (k 6 8 0x456de4fa7f3718a6d9a6a0cf42866e32e8217c732c563699931f1374d5392df935295936c9acf67f19) (k 6 15 0xdb1926a9b65f1628ca7a6f26a2ae6f4f2ce69aea58a7b1f1725a84d67a4a99acb28cad5594a315629f1468d9566a9b67f1624fa1c8f0b9335565899232cc92c66e28e32a7)) (br 91 (br 159 (br 157 (k 0 0 0x0) (br 155 (br 87 (k 2 2 0x314cb) (k 6 15 0x534955653d1a32e6528f8998ca3646d064fa6c230994a5364b2b2a99629eecd2b129acace17e9658ddc6499673)) (k 3 3 0x11950464a834b))) (k 7 15 0x13b1467314daca9658dbc1e4952c4589cda64d8b3285194559225d8a65a7c88a9a628a38a969514b54babca2a86a0a569ea6e34d37528b136eee52d664dd4b50454e6e9ea96b1b4e9b1f12bb78344d3a6a37374ae3f670c93153e1a69f2f93b2954d6cc9619d364387fb794135464a83692cd7726ea094b2c5a74d8fd5c46d3e578a5265a721d718f91f4d5114769b47)) (k 4 5 0x1a65ab54db172668a332d921bdb69f)))))
(br 142
(br 139 (br 140 (k 7 15 0x5fcc99354e6ee6ed0d6b5bd67177a1d8c5de875f17758e875b15d58e86afc7cbb848d65452c73547cb5abf3da18b72869733ccd6a8a33345a6feb5abf3d6f8a9a8d3d36e733f163b5a86b0a73470c121eea56d9ab3a7b3b) (k 7 13 0x272a696f57e83534ec9c8c9344d9584a12e682494c55853f879bb43141929a29fa762874157cd39cd3c92925a096a146c9af8b9314d1968bbb3ebaa9eb1335a66ec7c236acb04b12e68234e52346733d)) (br 135 (br 146 (k 5 10 0x30aa6d0c9ea934f15da192e50543a7a3f971dc8714353e1c9aa9f77) (k 7 15 0x26d9f58cb1b394166d0c29d6f51e8735033ecf43969b749286a4d2ca1a829aa9b3f53ca194d50e7e464b1545413666b1f28a9fab632d4da4ca453dbea396761d47b08a09bf192e4b128ed1a192951e9b3d)) (br 103 (k 7 12 0xa1a969da7a95a5c4bd9c47a1c96aa26e8a2a5a9ad0c5a6eaa59b7398c8afd0e922fedf50d4d95857b16b1a9c8c9a6b759e7b3f09fa971934cc95bb0e2bf193750e304a1464c94b8dd50519326cf1f192374d152469caca09ba9c9a73d538509574132460962348e65295f114b90f4f) (br 91 (k 7 14 0x18ac150d772954d0a697aa1a08576524c97ac11825e9b66c997691966aa946aace324a4b12e4d19695351d4b4f5a62c74b2f5931f15952e32a491916a489474ba18a3c64d39e897504c916aae9be29a9168a834b2969eb4e3f3f) (br 111 (k 7 14 0x1ac95ac495a874f47c6ea7e60911a6959334a0cf48ca3f4b2b939325194452f470ab2f919579194f91f27b39282c14a5114652f870afa399c50d1947d2e2acaf2f4cf770bc8c147c668e374cb8fa1c1ab8747d2e19257c651fbb9dc2e4ee2e4c54b90e5e860a5c67252a4a328755888aacc965d9ca4a864f49e9f4a6d0e8e4647d62d25bb9a75dca1a5747b38c129669b44c94469ea7) (k 4 8 0x46abc65919234d357d1c975dd67))))))
(br 136
(br 102 (k 7 15 0x559672528f194ac2ba56a3d3d4e4952b53d0e4bd2934ec390f2510ea3d3d3f0f1194ad2d59e86a58a11dcc5161164b369d4e14ec943eee62aaf254ae5e19253c951b4ad6721e9ecf25aa09793166a94919162dd28e52b44c5958dd344c5a78c59f44aeaeafde4c592b7c59a8a52857c94a2d054f344b9a8e56a9e1f37) (k 6 14 0x297375253592a8ea18bd95c3cdf26f2f25ea7a8e2de6e4dc9bc64df52d142be9e8d9be9b16e4fa9e8c92f4655ea38dd2bd196f83993e3465eaf9b89f29c5b8b78cb7d373b))
(br 138
(br 102 (k 6 10 0xab494db24acf2bc50c9dde4b392925aab253719252d3b928aa99ec952d2da1a6f29252d110e4f862573abb7d4e5794352d2b5dd6d87a6f19) (br 157 (br 103 (k 3 5 0x13d4646898269a32af) (br 139 (k 3 5 0x1413255936539) (br 155 (k 4 6 0x4f8de97936505193055eb7) (br 159 (k 3 6 0xaf8ca9ea4a8d2f) (k 5 15 0x4aa5e53ae59269869ae5aa569826297a4f54a57b7c59d3d8caaaa094a1932b4f65eb7))))) (k 5 11 0x14ed10a5a0a6a6a97a64a726ca921294b93e53c3c4b5926ab7c4f65eb725a9ec5eb2b9)))
(br 148
(br 157 (k 5 10 0x8711a5e95b66d5c96cfd3704492e60d5dbe578ad982dfaf92f55d9e17257ade6f25) (k 7 13 0x9fa368ba1e9bcf436cc94f4fa2ec948dcb4ab94e8ba8255917648af9b8c934d1f2830fc590f504a5972a0b4d37c08559aadf0e643b3caf13f6fa3e57d8e322970f4dc9baaa2b25c98ac15c66b19bbb34a8a82558892cd9222f5b2cd7223e5addca72dd5e5748bd0c6695edf1bf6b46c6695f2536a4bae66cd4446d4a57d063345))
(br 150 (k 7 12 0x1174dd3922e67a5e9bcec56d3f3759251d372ddaa5284f487a394b57b7c57cfcacace9e92252c5ccf9dc6417adf22ea733e43b3c5eabd8b21e8fa2f6307f6f9a28ba6f3b8ca82cd05e993612d6a1aa2b0a8492a4632a0a9b45) (br 140 (br 157 (br 103 (k 3 5 0x16745c9aa2ea521caf) (br 139 (k 4 6 0x5d53d13ecd2b29e99b254dcb690e5e97339) (br 159 (k 4 4 0x19b1b297392b266ab735) (k 5 15 0x27caf0dd51ab29ea961bb4ba394752eeeb78d1374c12f50e48ace324bdaf8c1668bd2255edf)))) (k 7 12 0x56446b548d8cf9cd044cb1295a82b5a36915448f9ba47e964aaeab39b626eb5a4b7d5967a3549f29c9f93eb7135649aadfacae4879be4e892c3c6ac7c44b7c4394e5bb3e8aaf092af4a53261e32d2546d3e2acbd3555e8f892a9cd31253d892a9caf60912bd27c504c13766a9ea4aab182d56f8a2cd5171833f46ca8a4aa2a6aa0cad1f23660922928c164db59ecd)) (k 7 12 0x141345491be4fadcd94dc5390f4dca74ba3e2b7391926ab44c16f8c15b8dd504ad967393668a27260b7c9cc5d379dae409729e829bd3d3b6093b68abc53a6e469ba162cf304b30b397a2e87a9d37648a0b7da2cd)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x1000400060000000000000000000000000000, 0x1109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x10000060000000000000000000000000000, 0x25fff80000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 143
(br 92
(br 91
(br 138 (k 5 8 0x13352e5f4f29a4a9ba97cec4bd7a569ba4e9933107240a82d7) (br 75 (k 7 14 0x42d7b52d1b30ca6ced434dd294b45dd5ab693a9696617543325ba9896d3469b450a6976820ba7d244a11c93a275922754d4c9027f21298af24c6d6a08ba9f49d6196b50e2f710832be5a5696d3e93a95) (k 7 13 0x428e6832764716c9ddccb1cdcd329aa1d2c50c50d34e6d287f5c54555f022b54da583fc2d2f30d0add276998dd4292fa5cc49b9379fa66639a61cd3334cc725e2ba58a3244c70de73b78d1132c32365198f0b354b142acc639a633edbc6c5e93b3f31c4ea2ed34cce6d286c9469998e73b792a1424e9fc51b5c9b2550a7b)))
(br 105
(k 5 10 0x99a1c5ca1ced0b115498b3455332f12e3f97f1b32c263174ba1e5995ed521ec9)
(br 133 (k 6 10 0x2bc4baee6e9865eab44392e24c7d4b58e25daf1b15e638af599bb2f14d4ed2d4b96612eaf1ed179fb5430cd54b90e8b95e638f6cb) (br 154 (k 6 13 0x2c4db0ad4ce2e2edb66498630d3b3d8c342d0c324c3a1a64a689fbb8d7515b6b5963a38dd9dc6c2bed6376365dcbca68c34b9618a8af4ee62cb) (br 161 (br 77 (k 3 4 0x51d1743c97) (br 49 (k 4 8 0x13e5792ead155524d9a6a2ad546ccb) (br 42 (k 4 6 0x649b6a328f1b32c8aa9ad5) (br 35 (k 5 9 0x1864fa246ac547b13edd1176a98697112a6a7e2189f3d8be6e92e7f) (k 7 15 0x5152f4ec6d97a64db46da2e9de9427d7744889a688643c9f598f629b475ad3b45cc34b9418a9452152f46dba7128e8ba1e2cd3f455ae4fd153755e0f1763757e878b13252e2c4db5787430cdb5fa1e578936b92e45d3b22e932049fa2b8f5ac84a9e9db6ce22b0d55fa1e3551b4bdae51d2f32d5e39))))) (k 4 6 0x9f43c6aa5d1b10f2bc9765a376d))))))
(br 108
(k 7 12 0xc7344972dc535714bd6e36d96524a1455aaaf28217add57a2f4516d4a8fa5b88725cc70e22cade1a29a2490a9d2c4bd6e899255a2c311ab684d2748d508a13e9126881fd45509a2b7325bb09051d3559c6d629f92e51a2a0da3e93a9ba8450a969f8fe69acd155b97ad7)
(br 132
(br 91 (br 110 (k 4 7 0x75a08751c48528a848113a51942c9) (k 7 15 0x20d3732d3240b5208548cdccbb0951b6af2ad0451c57956ac41329d5e551568a1d348d274ce90a6b92aa2ab5634909d56895588599f58d5349d64a845249d5694226ead2349d2856264cc433ab1568fa4dca132c94ab6fa12a3895b85555312cb4932e9ad1)) (br 161 (k 5 11 0x1493444fd4dc798f40ad62b4cd5368eb13748b8ddc78af2fc971ded6c30a16e96a68b246e9aadb) (k 7 15 0x9b34cd0a82a4a8b0b35e498c748a8eb113685b0c37424d1acf36eda535652aaa49bb4151d454a53b8589d99eb1325a71b136619326d9922a2c336cfe859a6cb0c2d2d0b569a22848d669966396615a9b2354d34c67a2f6d2db0b589322b50b3345697659b758664b7c584912c55abc8be99aa6ab6921a6b11f4c932e622b48d534a6c2da2d5)))
(br 100
(br 102 (k 4 7 0x834dc4d9a7491f46acc46a9326fc34dd) (br 97 (k 6 15 0x14d082a6d244d28b2d06f976b7a48822687a96db45352a592da7d2862ec7d53ca6d156f0d12d5b96658a1ad116e4e92259962dd1be658d15b9ab31) (k 4 8 0x2dcd3142535a2868d52d4b12ccb72f6629b)))
(br 80
(br 76 (k 5 7 0x10d3e8b1b6abca6d14568fa5ea7ea6b5c589b64497a9fa2acd) (br 60 (k 5 10 0x4fd151266d88b2159e4ba7e8a912d7096b5e929126b31) (br 164 (k 6 10 0x6db34af2fab5a8e6da6c4bf1e4cefa4eed658e8e6dd445acaf36edab18d137e76a2d0c9d97a2b485354df6bc2c165ae37cd15055e51536b7) (k 5 15 0x21417f6b5f5352349327cbd36edabfb22659bb89))))
(br 76 (k 7 14 0x11acd1554505f6b986668d7336fe244cd9b906ad15a591941bd45668c318ecd569c46b869245866a99b0d18657a9a434d2234aa9516e136b72cd222bd4da28a6addae1aead2350d2bc555888d10d5ba6a976182f88d25c5fa4a6eb14559ad1) (br 72 (k 7 15 0x13111a19a595689a328b7988494a96b5f54724dba165313747228ead1a70d4c4dd34d2430d5a989ba7918633ccd858aa1eca316b47698a34da2432b0a126a396f495fd372355aaa92a86ca4619aa5b9454ec4bb0ccd948f230cb7b4912d1) (br 68 (k 6 14 0x5250d3754610ac3146d710acd8d834849db53b1a74f66a8b49276a7a8a4aa6ed1186dd6f885c5cc32869a88b177174cda685b355a26a69cbc9b12d535374d9a6df98ac4db) (br 64 (k 3 4 0x4c4dd1e529) (br 60 (k 5 8 0xfab728cad4c4d72d42b4d16189b9894542c5bab50d4c5aeb1) (k 7 15 0x6b8a6a54dd2a8df0a43513465344dd9892f4ed5324e8a50c83374d32359ab10956196a6a8a490e6193b24d3698e3c35cc333545a4df4a1a164d89b98dac35ccda49493766347263350ad254dd4c5beab9465a6366aa6b79589a45553106915586989316b88730d9b49589646e8c31967d5693b26cad4291a2dccf5a99a0d2c31baaf35d812aa6ed1456a1a6eb356329)))))))))))
(br 139
(br 152
(br 92
(k 7 12 0xd323a4ed732f55a999b7432864fc51afda6b7ce456a8669cbc4be6a9991d4ccdba19a6cb28aa693f27d3629e9f9229729da6d504d99697ab8bd4754632d1d638bd95665c75a61a651afc9f4fe661dccb2fdb6b7)
(br 132
(k 6 11 0x2a299adf6d374b69bb4d0cdab9769dd0c6196e535619d96f19b432deaead19a648714dd623b8712dd8f50b0256cdd9dacadf0d1a699a56b541a4892055a4e8b750992cb)
(br 100 (br 105 (k 4 7 0xfb6d644a72dcd51a2cb) (br 91 (k 5 7 0x4fa6c2763a3a9f49697a4e8a72749b3e962910fa6e996c3) (k 6 15 0x2ac2e9babd2ec97284b53fb7d39354a332c24c89284a32c4b56fa7222b0f28d3314251b7cbb659aa9b19b35))) (br 104 (k 6 10 0x14337ccb15a658a237c6ed0c61b2cd534da54d11a5956e1459e534cb618523a8722acc334d6437d2f5898689) (br 72 (k 4 6 0x6993689374b71be5b8f2449aaa1) (br 68 (k 4 8 0x2f5391466255b4ddbe5684d9a6dfbca72b1) (br 80 (k 6 15 0x2dc2ed366f9aea69a42d4b14da3a790b10e48124d5936d231bb431ba65ecda528797196c89bb894d87d1569b35d6f39) (k 4 5 0x16d25e569e424cbd3cb74da8b76ea6f39))))))))
(br 167
(k 7 13 0x9fa1ed51361af3f48ccf3755510aaae5d6f1b4bc6c996b9aa73913f48cdd66a2a9c93f46d0a173555b561236dd5e8b9236d1375b2246a0c3ccf28f1b658baaaab0e0d792b248a7e5199b1519b51ab8cb2dcd538669d5ca6a8cbcb2e6899a9cc6e7743)
(br 170
(k 7 12 0x5baf48d3033515abaad697db55163c58ef64bedaa8d94bdaa29a8265426ab351acb1695657758d9a2e5ae618df84856e6b635142b4d5669796fc26ae142d7324b91aa35572cd5e8b92466e99f4519a30dbe5dc259743)
(br 173
(k 7 13 0x689bab5ac265a5f352362c36d659aa9b27646cdf2772fb6adc4fd47506366a9bebadec2dc5ca7684cd73a43ccf46cdf4bedb97109b099a97d44589722e6c26e90917c9b334b91bec365861b448ea666dae4a297284b75b221335584b6ac2c8a469fd1541ab8bf17f2f2af8709b244d7335a255cbb6e909b0b7e7743)
(br 176
(k 6 11 0xb1aef454fd475444daa35316d4d5776e9af3b23a61a1235cc327eb95e8d130cb9515096594535d096c9592456d27f45426ae6bcb1a36dd5358f0b4aaf835e5476ea9adf4be7743)
(br 110
(br 161 (k 6 15 0x58d5754c5e97617c9b4ecc32e56e19d55976c9344b72f4a16f85eae45096f093455b592ea54e3a2e6b339163565866689dab52f2dd733513b366b24eec6ab8cd85d14999b2c8adb4d) (k 3 4 0x13926b4756553))
(br 104 (br 161 (br 200 (k 4 5 0x135504a2a12cb22b57282d9) (br 194 (k 4 8 0x16355ccb24667d6484ab36d17da8da5411b34d) (br 206 (k 3 4 0x565455a54d) (br 212 (k 4 6 0x50db4c5986cb22a91a9a97cecd9) (k 5 15 0x31ea8a6b155a52333c454b148d3f5a509324d9a893f48eb24fe8aa086cd45bf42d33a699f6d))))) (k 3 6 0x54d935acd546d2f)) (k 6 11 0x448f24c957bcd0ca29324499aa10a1a19964ceaf0913f5056354d2fb6a6a58c99a2a2f55b59515415342af7f8a89f1bd2e9189aa8369455235fb1e87de686b9))))))))
(br 133
(br 134 (k 7 15 0x4fc10b1d4ed453367ebfc6c3367e57ce4cb55cb7a964ecdd63ac627f3b5154f5a523224b357891966af66cbc509125059a4d8a12263a619a264b3ca799a15665b0ccd648cf344cb27264b3542df166a69126199e46c5bd5d6f59c9c95e6998f2f272a4d1d6246c698fe57addb2d7) (br 164 (k 7 15 0x4e4284d12ce9e3561261a3acf14d4e4b7aba8e6998ed71454e6aeb7b272f1722bcb931d9697c3c8485deda84c8c4bd4d59505ae67859e3a47559618d584b7e7e9d8972bc84b7e8e28a84e5c5063aaca12b1d9c426b2a9a835751c5055a479326fb5e1e37d0f2de35dbf454ee5f43) (br 167 (k 7 15 0x115374a12ccc32462c561ab966af15f6315e4e67e69b3c4e48baba5e2dda6d71aa65a830f2ae5797353a8e257573652e16a5e986ad0ab2c4bd649422ae12dd2aed16f88a8c36fd5cbd3667e27642c74af30cbd5b856db4d914e6c92b550e24552a53b444ecbd535aa25d5a5bae5ae284c92f4cb6794b28eb3d8e5f43) (br 170 (k 6 11 0x4fc55d81a2aa6a6a830f0b7b189cb0c67d068a6bcbc97d1c8d89755e1e5b99e18fbbb1648eda4a539a2d5dbe344b733cb9247572f4d99f84fd4f4558ca09bed7978d75668f43) (br 173 (k 6 11 0x15dba68d5d4725a6caaf0f2dc4bafeb7a9659cd16fa1ed733cb5cbc4e4d59f94d504a0a9acb87a8e5ae5f2b) (br 176 (k 6 12 0x4e4cb14d3768a9dcbccf25ed725e6596ba6aa70f22a14da2cd52d87884d5cd94b496b7e7e43cb3a396e55d0f6b93f678c95dd6319aa59bf451bed74ee5f43) (k 7 14 0x2ae22b57a1aced71695ae870f06596f09a1a7e50d62978a1c3cb728aa6a872f286d75cdb4a092fb6af247509334a0a9a9fa5eb925ecb15787a9a4b4d99f98f4ee5f6d1be87a7fa925aa692d5352fb6e746ba3a66a13910b34561e5b99e48ccf6fa8f79a1b445367e879419786fa6a95c3c2c4bd6fd1c5e9b33f2dd2f33e86dd)))))))
(br 135
(br 149
(k 6 14 0xd12d4d91b70919e2d6b7a82c31475333ca2cbd4e33cee246a999f670cb46d8667e5d2e54cc79b3834556f19e7f6b9595bc8ad4eaf431961a32f1ae43c8ccf668d733e2a4bce6d3)
(br 134
(k 6 12 0x5b5965194151e366fa6c1cd4f1fc551626aad2716692333d363354b5786ce0c5725d874319e618d5509626cd4464868b34af589b2d3)
(br 155
(k 7 15 0x6199ec7a8e9b28e19f6b69d83b6d2c4dc6c30c96d4d474db7d2f2d66d9baa399e324d997aa635c4cd2dbe28eb31a264b3d3f3763735354a9ac6a59315165f5115e6b9312964ca7e8dd65714754154d8658cb1ab33115a6fb753f54d5bb5909564733265fd8cafa3931374b356e5e2bc35d4256513490d750a4457a92b13259f43)
(br 164 (k 7 14 0x48d6351d4b0d31fd6d91a96df1be1625cab4cb595a6b6d3452d5ba895b69cbc5b6461ae4bacf234fd5baca9aa085599e619bf671dd87186a7b58beaa2b0c755915a26d1d335bf3123aa0c268e3351528edf5052d25aa3a98d3acf6f35d5b51e5f43) (br 161 (br 107 (k 5 9 0xbd55cd90bd30d5a6f87f6ac8c34d564d916add4cada832f162cf) (br 163 (k 5 9 0xa8a9ab0c755556428d364899a4757257cc45ea6a2d665cc523b99b296d3c6cae709) (k 7 15 0x16b54ccf23c9919edf46d2f1b26597b52c7346d3e2af1e22c9b59d5ba98c31b2c7aaed629b1d19657cc4b3aa345978c967a9c42a2aa58c327c57b3d5315f2f5395c59e5e32d9e4c646770c7b0c9f2cf2333d9623a5c95f6765e5a3549f48d536ca5c1bb092e4cd2a2beab246b0c9b2964b99aa8a2aaf91822acb46cdf61e0c60ca763d876f9aa82193594d54167909516a757))) (br 106 (k 3 5 0x45572d352c8d) (br 111 (k 5 11 0x109a395b374cb918c932cd197b4c324a191a5e7f1a638a5f6d25f3528e9b1474da6b4b) (br 151 (k 3 4 0x2c4a11a6c91a6b9) (k 6 15 0x151abae657c25590fe9695eb69a6b91862d6a6cd48d54696534d0b1abccd5512afc76dc9a91ba734d8731e462f69b234d34d68ecb196a3)))))))))
(br 149
(br 141 (br 161 (k 4 6 0xbb9b6aba8ed70d16b99a61996cf) (br 105 (k 3 3 0x12f16ed7212cf) (br 189 (k 5 9 0x1865ad6560cb7d1e6e2ef3f51c6f53cbf6b90935d9eb7) (br 196 (k 5 12 0x17736c0de41a96c321c915bcbc2dd866dafc5b9a261b3d0925e284d9a4a1a215a2d7) (k 7 14 0x1273f2fc6199aaba7ecf4bc5969ec789bd3e8e9f94f9790967861d2d9b2df876b8a7b1e9f97f3727ec713fbbb1e26f3fc1b5c6ca92b48dd5ccbc84b3eda31c52cbb97a6f1d424cf0c3a5b36c3b5c5e559525ae6ca3a17ab3374975ca136de090919f812fcc397fb725e9f9cc5f99e974e4bbd98c321c9fae4d7424a7b1e4797e5967e6796997db74ab7))))) (k 7 13 0x162688cd345332f32c4e58e52d3f679ae9793f4bcfe4249fab6d75d8619ae9fd5c29765a4cbc596ae5da974db69575ad3928a98a9f2f424bf15e9fb3c97aae3f976d7c4adc4e43fb5c6ba12bf33d6f7b22a22a9f9c47f1159fadca5d3daea393f51d9e52d6f51e5f430b563515578ada2b2f4fd8e2dcb15fa1216f4316f4d1b2364b168cbd396b99ed3))
(br 141
(br 134
(k 7 14 0x50c344915b962c79f89b67865b25be28ab4acab09f4735b45ba44489a2d397c746cb4ab68b75fa86679be56d855856753d77514b3a9f3b694264692256268db65ec30a1ac56d3259e69a5e6397ecd09684ca163a48ac44c902428a36257b4e962d95b84cadc2d56ed9b685bb64fe344952b491246b1699b6d7)
(br 161
(br 103 (k 5 9 0x5249692665b44a11475bd374fe9255da2d7091ac4bfa4a5a5e8dd64b344d562c3) (k 7 14 0x9d8c391ab65dc91ceedec791d9f9474ed7f3715591ab62926ca5a9da7c91e3c9bdbc58a12a0afe8e5bd6956c16a9730d3e3f97f23ab89da8e6dacc6da5d4d2db23a795725c50ae6abddc60d86a7e3ca4a52db1496470e68a52c6a9f239fb5c4b68e51d373767623a84d1cb749884a3b475bd37918c9618932534930e7edf))
(br 154 (k 5 8 0x16284ab442543551592655a9699ad10b74f95b35ede97a7e4fd7eb91869d99add) (br 91 (br 203 (k 7 14 0x2b4b68b099258b64bd6e8c29aa96a7eb9a492a6895ab31395243ca1c918e94f1fd8f4bcbf4fd72504b151612a10b8b0a5df26b318ebd9b6dd48e9ec79be5f90967de4b68cb52586b2ac65ad7751e1355) (br 210 (k 5 10 0x1655054f5dd611bb3b42450932589411f52d2b4bd3757250561848bd375b36d) (br 217 (k 6 11 0x1ec9b10c5b27e554d756ede7325a8519eb7a5caaab6b0e4c6b8dd32d618ece45eb7c65a5a34491cfc56d56de1976f4b89936509c09092f5bf6d) (br 224 (k 6 10 0x2447f19ec3a7e732ca85276972136f2ca5eb7c6ece44cb42c68b93752d5889697ab9b28b3524b9375b36d) (k 7 15 0x5f374791fcd92d45a90c3f9225b19e9f9415557135d5bb79ccaaa5a8525a2d99632792972de5dd4f606aab3ab65dec39329e5f5ae37565525618ece41de92b29425eb7c244a1a4ab22f2c6b4456ac53227e599ba8517e9fb06c6962b2a5cada7eaba46c29bb6f0bd5992e6ed2d7223aa0d257355ccb84821566d1555492e44db75b36d))))) (k 5 9 0x28459942b1364619b30916d91a76a38d53252d5b59e4edbe33d8e25acf37f2e9b)))))
(br 134
(k 6 12 0xb71aa5bb3ccb057aaf3f5b8b7a3996c71575b8d16ab5c4a56e6991a3359233542df11d53d31244d72bda5292b49936d5b8c9365a62deb759d5b51e872f)
(br 155
(br 156 (k 5 8 0x8e89b9886ed146ecc4adc76f6d2adc566ae9f91d325bf43) (br 151 (k 4 6 0xd952423ab765b1cbb143a4a6a2dd92df) (br 106 (k 5 9 0x8d2b4bdab85ed5f66d2adc55e92a294529309566aa98d0cbe97a66b1b51) (br 111 (k 7 15 0x15955d551623354268a3417a46a16864c954a4aca98a527115a4c942284b5649fc27d7655e7655ab65956b1af5756ef630cafe7899e0b66524dd34531d2b2e2ae55d555ba1adc58992335a2564c9989bb351491a258d5d5a648be96f574c8d1204b5284b119ac6a64c9d893f54f4e17757157b6ae74932f262845b9424c96309326eb51) (k 6 14 0x579369a9766384fcb6d5b2664edec72df330abb7abca7a77151156973ab6afac9af697276989aebb5bd5c9f97eb799e398b75bd5e4586196a569a2b72fd762ae2c51d9fadd322ed9743)))))
(br 164 (br 161 (k 7 15 0x264b7356f2c39a26196d848d52b5291aad130d099fb5ccb27e619a645b3ca88b12876a35d59d5b2e8aa5214ba2abd0933498a12ac992c30b755976d7abb7c849a65d8a6cc4a8ced59474a6a3b09325be11d589425b992df5f91d35d9f471835bace52daea3ab72f) (k 6 11 0x5ed511aa9cb5c3554d32d9e6bd3c2aeb1344c969951424fe54573b68b15e5515956e157589a264b4d51a3b7ccbaa219351596da1be5aac4c9345a72f)) (br 167 (k 7 15 0x2aeb71a6d526a5eb2c50a12388bd9a957698ab5bb7c6faa3471aaa6b225cb5c34d92b49732f055b2cc30cb68aaa98a5c3711cbb99c9d997471869f93eb76f93115ec5b44bca84c96793f16f4b276d3296d52969db7dae52e5f43) (br 152 (k 7 14 0x5cab65fadccb3553950c6896e56547a6a7255cbb6ab5c6e89da5ad32deb6658ad16e9aa845b9aad1186c905969ada9a96e2eb5ba19bab1ab95b1354199a0e3515957956d7350eda2c5796ed5eee0719a850d44fe30caf5b844abd75a1d5ededf1a2ca856906b1449422dcd364a722dd732f) (k 7 11 0x16b2d484861ab6da172b6cfda22ae6cc24d130eaad727ecf12db68bcac46b9228499ad1ab8bd1ae6196d8499b57aa861922324b784a7666d5dbadf2aa5655b32c4899a84b7466ab265d55be67d1c5156d5bace66a8e296adb44c337daf2f))))))))))))
  · exact (br 109
(br 135
(br 152 (br 151 (k 3 7 0x9f4a4c52451d2bd27) (k 7 13 0xc7b074158c58c7ba09bc5e6c68b3072524abcb063ed6c5796d4d4b3c66ba65d6763d57a09071375792d2c478ee1377769d0e147776ba4f332eeac8afc1a2a29ab4aab353165219a57e0c8cd6d63a08a6d06f232c7b99cdc2cb4d24b41516ae32665c9d41ad8268be65d15593754d998d3a5cbf9bc5c60d973135b4cd655484fa44d726ccd628c1aa5a9324d9524b7a96aede4a0d966a14d0732e4f4f)) (br 131 (k 6 12 0x53d5d29f539ac75412452d4bd37152305566499a304b1354c52652e56d9621cb1334ab67c9c928bd9689b25e4ed7) (k 7 12 0x5fa664394157c9c9f515170ce15b762985fc9d15ab8f651b5ca498a4f95ecd17e2acb14d99e25d372ab27163455787d15e4fde4c52ae8ba3d9a25d278e8cf2ae4b99ea919e991154cf224dd174cef62a4795a5595269ec16bc9433cdd669330f7376b8439af338e850582af21cd71969733c7b3764f19)))
(br 107
(br 140 (k 5 9 0x1432fd6f58d5f17f3b06f2bcbf6092e98cdc3d8a96793360c9c939464fa768ba8707) (k 7 12 0x37d3c5f2bc9f09f2c46f9289ea7b146357998a9245d518388929c8dd3c4bd7c51abc9f9ba84629762aa6929e3993e7922e83a6ea92aa45d8aa8ce542142691624f9e42f9824baa51b2d24a50d0d59e3689a664953b4ce5a53d3343513af9412ae2996f5f4b64e505550e2aa8be41cc51314554963258b8a94a4c52845b96257906c113e5f2668ba244892a4196e4f95f1524aa0ad246a8a48a5e6ebf))
(br 139
(br 102 (k 5 9 0x53c7f57c5592a509ba265292a55a8ca9c6ea828ca3c4a65a4b4f2648c56ea32cf) (br 132 (k 5 11 0x15517ec541c326ab3105499258afcab286628392b4117e89a0edd) (br 137 (br 103 (k 5 10 0x5a5926ecbd651ecb125e2b8f65f0dd489a45696273) (k 6 15 0x1965dd3c5f2328f1fc5a512a68bb254ad2a4b1609ba4b889304dd348be3745f25ce6235655dcd543afc2f8ce3b865a5cde3fa5e4651f0717e2b8f611e5fa352f5947b3e8be48936a7)) (br 147 (k 5 10 0x1855355b504dd1926e94f96cc55f17e595a732d6e53c645fa9e2fd4163d6f98a328716e9b) (br 152 (br 67 (k 4 5 0x2fc7f23d4f29e3f91e9b) (k 6 15 0xabb2ecf276c5897af2af9f12e33e3c3993c4197e5f2669b9bc539fc67a0e3f94f6f2862f8e699a3c6ea6f2f13762a874f16556c8f4b8ee3fade5393b23d6e9b)) (k 3 6 0x2ae3f94f4f5bcb7))))))
(br 131
(br 151 (k 5 8 0x96c7433cb748c9c649ba9b8cb39c4c545496e8792a65a21aa72652533f4f64a6ecd) (br 155 (k 5 7 0xcd9296ea0d7c519762ac5da5cbe28cab22697378a14c54f4f262439765e54f66a269f) (k 7 12 0x192a0a33312ba53936a095fa7a8a98cb539084e1c98d5c92a328edfd3e4749293253b34a09bb0967955297315052d0cd96a63790bb3663b5156e9e06f1f65a8ca6c91426bf3b1ba1bc4396e2faad87b789712e7f28296adc5b97c17d0e66aeebe1ba5f28a6c9bc6592e5d9fca7a7853c64c937450d3b48a1257d9aab67c9c2ad5d9da9293a8a9c93b8ea6215b9da6a9ca8b4f28b27969394ec9cc9e3313)))
(br 103
(br 151 (k 5 10 0x1dca749d92968c52b5bacd24e2cb415ad4f98a443354f13296968772dd56af) (br 171 (k 4 10 0x13346c2cb3153d4949539a0887aaabf27) (br 59 (k 0 0 0x0) (br 147 (k 6 15 0x1f4994351957d3b53c84935495414271a6373e6d131a0a4a50612a78b7cf9fca185bd7765d0d651ce825069284a9e286a7d05554666289a4457632aaa5aa7a834517e9d8b7af9315268333) (k 5 9 0xc3a729da868da5ca1a268da677722699d9c25cbf54a6aa7)))))
(br 147 (br 91 (k 6 11 0x2ad2d1ed4d26e2444f6090da6ab75f2337f2623dab6afafe7f1454babca08912fa12495094b982bf26296a3b2f) (br 87 (k 6 12 0x4a509142549626a899505825ea44a7a8284865d0499425222f4659aa5ea44937b1ba44a627f1376086b2b4bd2fdba9894357da74bd764df2e57d2f89a53332622ed2f45) (k 7 12 0x1562b4b12f4df6f56c9693355dba44a62adb074f0ad4ecc92c4bb2f5bb2f2329babe213555051925e5f2aa84a3289989415552d11a58a3a89a6848aaca71c4ad2c5ba21d334747310e5592a58b642355a589569160afc2ee9e50408a872355a58c950922cbba9d7e97))) (k 7 13 0xa1a33413153353c31ecdd0d4f5fe66a2abc4c5579994f1311a54a9e62898d5d3729e2659ca78e860aee7717e9689d58dbaa7142a08dd4c69f3757cbd0926ca093e5385fd053312948a7d2598941978a0a4a99cdd5e8ea12b7)))))))
(br 91
(br 95
(br 107 (k 6 11 0x13724a6324c93a9383286364369c88e5061a4fcec11d0d27e762b24e4353727e764b1254cd09afa761632542533ab859d7d6f59d834c5be364a34ee6f2b26e849be56d3b50e2f1b) (br 142 (k 6 10 0x32265c949294f1934d730ab32e3292a93414b452e62628c14c4b3928cb50d2d99cbc97ae68da96cfaa69daeedf) (br 132 (k 6 14 0x13b16f2589765af6958a311a2b962a0ade732fa568c45bc969f9dcdc27655c566ea693752d7c98a4acf18a4ed2ba4a4a9893755eeedf12e6295750d3332d3b988ab4ee6f17) (br 82 (k 7 12 0x69cbc97a9d3325ecb14e99b3c1f52d43662df07d2b499a86628cc5c196a925e8a962a198a924aa3286d646794eae8ad8b90d6f89721b5163542435634512e29ccb35454d973345d22525312550d589175498327) (br 147 (k 7 15 0x2ee20a35414bc8d9961276532d22cf0a637a66b33044ad91434cb92931465438ba5c92a2e4b21a679824b9546c9825952f4349892ecb4897c4359132e4a998918b9a4438cf09192a6637accc10ae764ec9645e361bd3329e5618d9673122c19332acc5a9a5e059a0a5e6aa459e28291598cb4b9827d) (k 6 12 0x22a6087120ccb5268220ccb526ba6f97327cab32e4b2f23665acacf2aa54a5237d06a486fd552946d8a99cdc948ab082cbc58734ed069998b17))))))
(br 151
(br 100 (k 7 12 0x2970d1f43e9bea4a875d17b4107d315963d9572545c4c50e245435dca0cc596262cb66cf64c576123318dc9c46c869be4f9378d8f6659569198d1458b7a4fa1a435bd4e64f3b1694a90d5252b49468cc50e4c4df31525344be34533348873984392a58e5c929e58148a5b1d) (br 105 (br 87 (k 3 5 0x659565da1cb1) (k 7 15 0x4091aad21ca12f4a92c4549a24343e9a2549b232f3f31438b121d4b4ace61bc6ca9c99262df344b1bb8a0aba6fa2f31346c6143315250d346b2a50a1345392530d52cec21c4f2c68a41c68a95b2ab8a9a8647b2d1b4ecb148c9c4354a6c8d93e9326fa4a68a5b1d)) (k 6 12 0x4fcec524a9659be609a3311969cc9ca1a4a41d434964f2d4749d8cb314d198cdc65a1a2629ba5b9f10d4e66296e2c594cb4e663635290733c68cc55e9d86aeca41d969cd064e594cb4e4d94b63aab)))
(br 88
(br 100 (k 5 12 0x57c4da763dc1cafc5c4ad4b46c5ba3a4e84a2e48b3c30536496128eb7c4d9229f) (br 105 (k 6 8 0x49c98abf1741c52a2e84893ab522cf0919ba8e4c4ad494bb8ba7c53895b5cca425494ad4248a4adf10620c9620d761766d95922af) (k 7 15 0xdf08e9cb3c83b5451d9e5d9aaabc3462942314b795e4f857b44a56f98aa1a683169a4f9aaa1c68a1be8df2bc5297657a851a25d5a142d54ecdc37caf27e6f4b22e368d7474a53c8df33d464e55e5d8bb23cc13149babc8bb3c9f15e8eb7d2e37cc1314a94a51b2d)))
(br 81
(br 107 (k 6 11 0x11d3909baf88e2d94226d1b37d0719068842aa8f2df1be4f2bd43370a9469226086faa4711e49130591419592be579cd3950a6b2d) (k 7 13 0x9b9f48ca0c715243e8b2952cd0d0ab6899e599be22ecf18a52d0d64b7d22324a520d3f311a24c85bcded3cde762775f8388ca4b3b6f89dcdd17192df98a6c1a3315166ea399e3149b83abcbe91a4fa9a4dd1737d5667862cdcaf2eccf50a825349d41ca1c5c95a4adf33ca5a7d9309232969096492e5592d59d535d42bc9ba3aeea9d2c6792dcf95f67d773f95e4fa973b83895b24ab4b5bf1d))
(br 74
(br 165 (k 5 10 0x4ed438ea5a9290999c1d571334b61aa4a4a95aaedf16d2b54d84a7737) (br 186 (k 6 13 0x4ac608579b47d23542ceafa4ecdc28aaf266df9ba4aab4343449b9395e52899a8b2741e3b192be1f4fe1a59e435274d85999ea6c9e8a2e6a0c9c9b51d078e91d53612c9) (br 193 (k 5 12 0x6499e595a706d0d4894a1bd37272bc37d6f33d07b392b9ca1b3b0a691b599b90764c24d7) (br 200 (k 5 8 0x3048689d4566ea126eab2a68bcb46094a4d95e344c18ec6421e4e4da12c9) (br 207 (k 6 12 0x344a93066e971392bda7564cb27e6e86a842bcdf9baac8ea76d3a1a2bd1d4353b27eb31923a349226f93637e12c9) (k 7 14 0x12b4950d24a86a572d14596a9a4ecdc5768a8ea1a9d93f190df45d2e554a4a56cb43542435494ad55559415dc6f95e55ce5652decb9b84364ea3a0e8bd7c8bdbcdf1078e8d248a2ecf649731bf0d69ca2aaf658cd9c9ba2ebbab220f2d28a8ec64c9b28cf37cd78690751d1724ecf6593fbb1be5998a2724fcdd0d508cf37d37558a5234c1284a99684dc9ca2abd3b4763233d93ad))))))
(br 165
(k 7 13 0x14ebf9ab3b554cb56d1b21257cac96a6a15f4110ed1989358489761c4f30e27b3c9f2be7654d3b153b7aee67a768799a870755c9d89da1d5546c57c355ba3843d1e562574761d7f277672789f4e51914b334aeaedf06ac24a526ccb4f9be594a9a76af17d0f37)
(br 186
(br 172 (br 39 (k 3 6 0x659153ca8509304d9) (br 32 (k 5 7 0x4c549495371426ca4a68a1ad31325293a6a98a4758319) (k 7 15 0x294a2a93192fa4e97a8ed045ecdcaaa56a4a4a22e538fe65a84990fed1365a61972741c8db7d178c86ad7c5f2be6e8710d6991d8c94d344c59b85c41d311a325435a6435562aaa123ad118268c96822bd6d2949d5750d476322526283a9292843b44c59b931525253450d6990d27531294af4763233))) (k 5 9 0x22f69292839a286d5486a0f5f13b98aaa95a934110d9da568dc6434519af95f37))
(br 67
(br 193
(k 6 11 0x32f5e6f41c56d3793a126bd7c35ebe8f25aa38a795996cf10765abc86b7c32da64b9564ad3b4c6322be5a1975f2be6f59)
(br 200 (k 6 11 0xa3cac9b1176fade479474ad9e7b2364da4c95a6e8ba8eab2b6658dfc5d4c869a22aab4cc52b4354237d175583eaa4d1306322534754d17968a0d7d532be6f59) (br 207 (k 6 10 0xdf41cd30cb69956c3ae73113345e0f2d1499d956527168dc644ecd7af95f3715f5cc6f8c8af20ea4d7d73509174b9495591751d3b6985f595532be6f59) (br 214 (k 6 11 0x83a2e8f1fc4192e69b3ca3abc8bb7c2b7472b7176f8fe4792b2ef5b6795e33d1765d9cb3865adf67578bf37) (br 221 (k 6 9 0x45d77182b3a0e6f17cb3a666ba8e4c5198ba3c54ece99a5649e8e9dabc9da2edf24eaba8e99a3659e76cf) (br 228 (k 6 11 0x32c86a628ca932735c98a5a99a7707256df23317109af8d157cdc68a1a32886d056957c86d554245d5615ba2c9c9dc1cd737d178c8d11fcb2ccd45494cb9695f2be6f59) (br 172 (k 7 14 0x11e679bf7331eb99be5b2e66f14932d435f21a41d1737e3283119478fe19719af95e6fa3467a5c5ce4e8b9beab2be5799e6fa8e8395f8bb4c12ea12a49126919434be54d17418cf37d4e33d5345d963464b2d1393faee2facaa98cb3455f37) (br 60 (k 5 10 0x23c7f25686b7c4d9c46fd248ba9c6fa0c14e5b9d97b3d8a795b3c67b2c13ebf37) (k 7 14 0x12b20e95b4c8baac67b24436764d9565271695a3719117af8ab57cdc8d8959bd8d23777426da1d91b38857a0c8b8ec9daa78d0af8c99269e8c4315e6fddeb633d175392751ccf45d961a28cd7c55abe6e252365dc6f426da1d91b3898d19269e8c6fddc43ad8d32ad4e33d17658af5be6e136455376acec332ac6926ea09ec51d9e1f8dec795e6fddc65d4c56d2b8cc748209)))))))))
(k 6 12 0x9d354a91664ad34b54907d195822953235d531904d94b2d474ea1315857abed052d4762a4ea8454932275426cc3428579365ae4da12d1)))))))))
(br 103
(br 140
(br 87
(k 7 13 0x12b4cc25d454a8ab51851c746894f3b4ce960c652a84a93059a19655c756527cd589d1cd70d10cb12f2ea4a869632d4b3793b0bc3368e9db7d8f559331833b4194356da70710e35a861ac878e853a8c87989ae1ad5b2ad2b66c3c25cab4ab223588757ece66a2727)
(br 107 (k 6 13 0xcd24446d4e4591e4c92e22663528239642b0e53551b04252bd3ca1e4baa4668a3334f237a4ab316716e66afa26a1a76939438ba36bf13e5e952c5) (br 102 (br 96 (k 5 11 0x596346f0f651906459265fddc4a94b8921a9da4e92a6b4125a9aa4ad5127a8b1a3a98b1d) (k 7 14 0xa527c93a0e878754a4f2b314113a949e566a924e54aac9389f54afc5f8bf2ad52c512a254754a5663e97e1f57a27693a2651aacbf4e8a89c54a09d43d4e4a9ec692a34127d52c92826aa5a34a3a10ebd23ca52fcab2ccc5bd85597e53a9241a278d5e5513153e12b4ed27296a2c693ab32fcc586a849a8592857a5051d5598a99)) (br 137 (br 95 (k 3 5 0x6aced5b49d4b) (br 98 (k 4 9 0x596670725c68d1cada8f172cb271a473) (k 6 15 0x9d028c93bbabf4b13f3b83ace538b7b0e994cc54a9cd5a393b56d473562e1ecd593af464952528faab0b251f1a9a90749c7b28c8324c97bb8a32adaa167ae9a34737e3ac1))) (br 147 (k 6 10 0x304a514a6598a60d64609563052a9106ed64bdab69dd9d66294a96099651d3b2776714e92e0d7a870bd084dda08d232d5f60d3b8e9aabf) (k 7 13 0x4ce0eb332c59aacbd22ebf141acaea1cece2ba528ba304f3771cc32e0f8ba588b92c8b97c735fcc4999968d97e2970f41c99d1e62870a7968c11830751d4b3b09159d4b1ccb3987344a5a5cec2f4a795a7659a1e8e087bb94eb3d2c39aee43d1d43878b3a9621c736ce5aa094b98a6b47296506cebacecacd0e0f1d))))))
(br 161
(br 107 (k 6 10 0x5056211d7357d9aaca855509313e635ad1662d5756d2745c9612e768dafcb585192e3de3d5f95925ad859afd170f) (br 102 (k 7 14 0x14f43c43d32a0a9e9991747173a3abf7705fddd3ba7a1f570bf458f65592d5ce8e2aeceab88b2ae9e1ccaf87a9c2feee2ad2d266c918ad3a3aae55e1e770ab1ec8b97a3a43cc9998a93265a526629dc1c11f5153455af68ddcdba6457b0c96ed952553e825ed454a65a2bca72b7474be1f270b1282ad2fdba43d3341e6225247a646d9290f4a58b17) (br 87 (k 6 12 0xfedd43d2912e55abe6e9a65161e28b0f53f3eb12be4ba1e69d64b389729e9e83d2ca5a5a87abe4ac929ada60fa9d55cbc5146b87a0e2b907bb871a394ea3) (br 82 (k 6 11 0x2a45391e2d68b4af22b12cea321e515334ed678bafc43d45318fe28b0f549a759069b249d2cd562ad4fb58712a596958ab34d5f9dcbc83aceafaae4b9318788392f31a783b92e6334e3b4b) (k 7 13 0x14b4bc8bb14b3a973328f49156a494f071621bb1612e5f98cab2bea3a4e9e2b7072ef472596362ca3a0f4f34887a9d0751cbe324d130497a0ea3a44e71d0a3d9d2f8ecec5f8559969db2559978316b2951ba64a1ea0a5ab122e9dafc325bb51d632cd56cd8f629c8b4c5855dd969dcbd2327)))))
(br 168
(br 134 (k 5 12 0x133494285523fa4e4192f2d0e2409121859c99a4c9c463564c558b742a4c5a78dd93afcd3) (br 146 (k 6 12 0x4d52953c83abf330ab89a8a0b383aad9a34d5f5763b2f4ac52d5b4ce3a95c3c66d5c87a5aa08c95552d4bd12399574ad5ba79134bd972714f56e2666c5c5fa1ed7) (br 131 (k 7 13 0x2ad92599621ab2d6355d1b49daaa856d065a865a42527649a687b14504d343eaabc8d343edaad12f4cd275559256a1e49da74913284a5a6589793e1c88aa124e8ea655e49cd330a715883faaca764866aac2ea7284abd8add) (br 164 (k 4 7 0x2d3835550f4bd4b0cd57d92aa8df69a9713) (br 167 (k 6 11 0x49c649565fa96c529649eaaa112d5554b50d8496a96ad2769aa5e99a8e93b741aec52c2a9296a09c5462836735d273f8a74ecb6d1cd7b496751cd7bda66556af2b) (k 7 13 0x1092971356c968cb19269a5aa5c4d43610c934d2d52d0f9594bb9889cb57352d0fb691755d0fad8c94b6c2c516942539b689dd1d0f55efe24ea55aece49ccd4270a5aec22669da729aa3b472cea3cbd2789ab6dd1ae9393925a61d7f97ced5f56d2b52c94a5f4749e2755))))))
(br 105
(br 134
(k 5 8 0x5a6cec394553cbc46d2b4ee5f57125aba8b2725f07)
(br 131
(k 6 12 0x4c55f5dc28b4b1577b9897b9c93196d1d0f45c4c5131267b22cabb58914746d2deb2d16972f29692d5c59d57558932bca722eb727)
(br 137 (k 6 13 0x2aaaeab2a2a9d2513961c94a6309b49222d909a2945ae8af2b5735554f4707b4ba5edf2722baacde453dbe76b193ba3c5c8ba4a4bd4748a8b27) (br 146 (k 5 8 0xabcec2af2e1234bc3aaf2f43c69eb69da5f2725e9da4f17) (br 164 (k 5 12 0x4bd0f55c87c9c37c488b6a2a9cc6b62b48b78759d5797a8e4255750545938add1d274be1f31) (br 170 (k 5 8 0x12f43c5fab32724e20ca73765e2bcc5ac8a123d7e122a2cbe9731) (br 173 (k 3 6 0x4ee574757d272570f) (br 152 (br 110 (k 3 5 0x159284a59e4abce509) (k 7 15 0xa11947731489212449ec8f18aad12762d2ba091db992b8792fa59154778e52f6a4ad2f52f4671296399419da4e578ec8da5697a76a597c97a4ea5a76830cd1f51d274e21f84e9c4892994b43d2d2e8ce2450f4291e62c835695ea7)) (k 4 8 0x17b22484ab45ad323c9129ca12dd212c5)))))))))
(br 98
(br 135 (k 6 14 0x59c6eac4bf4bd233149caf24acd35c2be62939af5509198a4e8e99a6bd249892f8ea4e669af07127a692fa4a972b) (br 100 (k 7 12 0x2fc21497559525e8952149f12ea92f4bf39c4c9797e58917898952c4b3b192f4cca5a5e58cc69e2f49d5352d2c513a29672fd2f2c52944e762c64e49c93e2ccbb0289efca6a8ea4e94a18ea44548a98989749d175f96309) (br 110 (br 132 (k 2 3 0xaf2ccbf) (k 6 15 0x691b45893a5995ebc8c2d654d5955524b792ca447108b16523494e44cd5e2664babd27275228912244a04a493322d5e8b8752f522a122644d2224447a26ab28d9a99)) (k 7 12 0x19a4993e49d5f130cd3492254a724d254cb048ac49f475122bd5244caf35e7294a5c4ad0d1ae894e5428320eaf8ee4b858a3a65cc52ba3aae97817a9ab1abc5087d4955294b365a426aaab2569daaa23699b5c45a5d57a78495628ed7d775564e3351d44d27978831c42d957134962ebf))))
(br 84
(br 135 (k 6 13 0x2ab414cd3526727334515355354b14a4899b8b2b9472dad2d2d4d35d7b49e66284ab57cc49396d142cd5366349146669ae35cf249d5664c1c2ad9a579af25) (br 95 (k 6 13 0x12b46c454a0dd58b5246b90f5f9593b57e665ac334ed5f8d858a9e274f053c3486a6b2514992cc59a8993352cbca0a5a49509506be4bccb50667270a0a5a570ae624a95a25b3199a4b17) (br 100 (k 7 15 0x116b9a96cd0f6622e99614f315e9c4599a10e5654a49d4ce627d07d49c97539970d08499b315250dc6887245093a93a8aa844343d1752d2754a3e87d89a12d117b4cca3899222c4d15254a1570d4959a95) (k 7 13 0xb1304af19a8990d4542cac32dc391563541b4a6a5250d20f2db992e22b2b3454943513af89d4550d0af448a3c6a2b2daa8af04ea2b4198a9283b350944e96a10fa2ea9a2859a44ee6336fa142cd5f54db4925af8a58689d436aa24a58b3498a94998feaf0b294a465aab))))
(br 147
(br 135 (k 5 8 0x1562bd9731262a3d6c83af35519683a5f4915665c94a48cba0b4ecdabe69f072b) (br 150 (k 6 13 0x1ba3ea4a50a447f5145e52236941344fea29e451d2236859e268a3fb92347722b4d130752276a3a446d1fef2890b32f4a73d9354ed474291365982c915642913368c93fce529) (br 110 (k 7 12 0x84d245899a8985ed5466d04b625ccd1b8af24dec97a62a6a92b99494d52faa9655e682c69fc97a8e25e63a487332e829d94729aaacc53b41d13bd92f30697d253b25e63d8a444be9ea6a8e9d93b4aebe4c5494bd07a0ccc58866aac972fcfe5055557c561fc722fce357) (k 7 11 0x12b12b84917491830d322bec94568ad2f4d5488d54bd4260d544cd4f86a9268a4a2fca2aae3fa772faab24c69092655a2b58daa8c9635a20e260996c91625699709566625657563533306a3a5f31a484aaaccb4ecc9838cb324972fe4b41))))
(br 56
(k 7 14 0x29aaba0edd07741d66c925c97a26bf43cb08bfa4828612bc8bfa492f4198a4a4493214a56d25254a48122499878b12562b62644ed29922695ce4896e828c975290a5096331224668b15f966dd263491623e93244c959335)
(br 63
(br 182 (k 5 12 0x272848d789a8466b243752d2fcc937d0e8792eab828e56bf4b50f435136ba0f5f) (br 189 (k 4 9 0x40992cd2fc5fc4c6f92e3baae6ba1e89a0f5f) (br 196 (k 5 11 0x1ae5799aa14243752d324df43a1e4b9ae4aeae4ee0f5f) (k 7 15 0x1136ea5a5f992d39be8743c9719a9da135717e96a1e89b5c44e5eadaae9dc1c5697932c8952539425422ac9743d322950933593351922d97e3b93b52513b39beab92e6ba0e878a4a12a149487a269917e59b266b97))))
(br 35 (k 6 12 0x13add2b539204509e52922496a1ec117f0916266b2457a262848998aaa58531568bf3264a2bdba55) (br 28 (k 5 8 0x42489993615545fa1eaaa83314943e95e66b743c8dd9c91294a121f509335924958263) (br 21 (k 5 8 0x2926e95aa54240ab4f27d42cd13231abcaaa2696a1ed7) (br 14 (k 6 10 0x13942464a276112f505435521ea087d64cc464c942c4f244992dd1ba56a723ca52275125553149582285555061214ac12fcb13359263) (k 7 11 0x107424a78c983d8489d545799a224c989b742c61ea09926e90f3776731112849322c5932515a929396e87d35ca52751253c9f32d3928a8989d3e969669e46b94a8950889a2ebf848ab2fcb10da99c4d4542450b35926312b6e8a1a4a5217ea18483e8cb315554914a4eb7525649320f))))))))))))))
(br 106
(br 139
(k 7 13 0xf71335d27095529ae848bc93aa18993b505354be0e57d2fa1d544ba2a43d2dad86bcde9e2fd434beaa2fd8556e2634e0e3350955507bc84de1293a5d5b454adc4ec2ad047c1cc1669352fcd389a4e6bc9441d4a1633741e1293a266bb444b5635287f23cdf2fcc1898bf44e4e2fdae3246d3059b19)
(br 151
(k 7 15 0x4d5375fc4d0f1425047d4cd7e939a24789bafd3e15f0d345be87a94142bf668df9da3a87a4e284d157acc2bd1a9a8aba666cafe4e549132a5514d5be87b045094a0f29295294b36c268a3b1513b438b30d13f8d1468d154a1d5652da61a6ab364bd65896a6e3459269a1c635d864952cd24b1d44d3e142689a669142559a6a926e69d255f07)
(br 85
(br 135 (k 6 13 0x1be4b9bc92a6e8727c41d9a4ce3a5790793d7c4dd0e4f907496bfb31192b59a8e89bd4e4fa724f9b0ad668971fcaf93e3ca7aaaa2a968ca569be0ca29192b59a4ce3b6b11966a528ea4f47) (k 7 15 0xa3aaf19494ab94f4268f2b12aa4a4a8acec1be2f8ff3b8ea268a866d1d3b44e5a1be3f8df1dc7fc1a2b3b928a2b354f44d0921289dac84a9f530fe49491344a56fcee67070de3fade51ca7d7ca3cedbe3b84894adf4b88ab3499a52a3c25134fcdc4ba2a4cca1a772d14258cd49dc960e276cf92ea3c1e6eaf0c1213152cc609668acee6ebf1821fc5566eaf29e8f0bb4399b47d7d3b83843a76c12cd7f27))
(br 157 (br 61 (k 4 10 0x142b16499a34d665e982df0976f8be4fb5d27) (br 79 (k 4 8 0x2c59a4dacc4baec5e992df2324bb5c4966ebf) (k 7 15 0x37c6fa9ebf2bd4715f2741c2f4d36f85894adf5f95ea3892afcaf9b85fb1eb799c5346e4e2ec7f0fed763c5d97c5dabcdf83a1c37ebea795e93a0e2bcd3a38a7b5d472bc8ab7d270fe2f95e6fc1d0e330b36f95e12658b5d7e2fcaf9b8a5304af35e4e1e4974dcc9838fc5f95ea3a6e182bf35e4e2ecaf8392caba9e465ae37e8e2fcaf9ba4e2ee0e570976f88cb5eae3049735e4e9b8af25cc92ee0e63))) (br 79 (br 163 (k 4 6 0x3365a8ec1c66a9e8ec3cd7) (k 6 15 0x2cc50ebf072bc285255e95e5892e8c966d726ebf15e8ec3c44caf9baae22c9b46dae50d3383a1f9b21e4557a9490f35ebf8f2a62f4b36fa9eab95e6b9338394f4de1f7720e8797e50c7b6ba376b)) (br 163 (k 7 15 0x1a6af17c8f35cdf2970f2666f9ae87dac6fa1e1a6871d60e9321e83899c1cd737d0f438cc6f95e9ba4e878a9927194ddae3f15e879a64b1be9b88737e0e879ae5712d4ddae87865cb5334dc93839bc2cdbe9b886cb5194ddae93a1e7b) (k 3 4 0x1272970f37d07)))))))
(br 100
(br 111
(br 85
(br 132 (k 4 6 0x14aa134495136dd1839da5725) (br 142 (k 5 9 0xa3b064967641d0dafa6c92d444ee8e87a62137472a33b83c6451d1597b4c6e8bf5e4fb35) (br 102 (k 6 11 0x2fc6b09b989f498d85491369ab7426b314ad07cb93141ed652a84295523394e83a8e4d9a70d136951174ee624c53b839414ed8319) (k 6 15 0x1533b43414e50922ed8a5b1a772f2c5a631897b4d915d4bf28cfe9aa333107b27cb19d858d9c58dd4375624f937a9d2e629b))))
(br 139 (k 6 12 0x2c49f1532f14660a6c26c58b4e6283a9427c51136972955227cd3588458d69da7c52a8c935e9824cd354ec4b5ac8b266cb5fc4c2a5424aa322fd19305bacd0a519b31549315f8bf344953156309) (br 151 (k 6 9 0x4944e89d24da73114a98ac424d1a29493a8a6abf2265897e3eb144993e5c4bd4ed2998aa42a4835f9262a54ec1) (br 79 (k 6 10 0x83c4ca32628ca4acd10635883439461f59a50aa41ed528992aa7136488735e9464ab14374899892a4249b2452962942b1) (br 73 (k 6 14 0x26289a4b3b08729cbf9dd3c52c2de1c971be764dad669c1c4b90e2268c8f69755c879da0e4d9a75f46d0f2324ec6b1ed6b56e0e86a362450f4d93141da747) (br 67 (k 6 15 0x54a8477224bb8d6b3aaebf36e54a6ca734c508be4491909598cb69da3645d2d732b70f53887a9d364b8972f5a65159747) (k 5 8 0xb12f42da6ea725c5494e9b091588f26694a3f97ad3)))))))
(br 95
(br 139
(br 96 (k 4 6 0x6e8fb1323246a446eb34a5) (br 101 (k 5 10 0x1524b92243cc4a6a6aa8abea7a5e99c4c4950e55c9c989bb09) (br 81 (k 4 7 0x2624492e911424bc24cd12aa5) (br 46 (k 4 9 0x133a1a4f31254aec65253145295d8499a85) (br 41 (k 5 9 0xa125cdd454235ba50a32a52c4245094b99a2fa2a2da3ecc495528a52c5ba71) (br 36 (k 5 9 0x17c22c6b4f9565894edd0fa50931254a1464e2a510e5299b15) (br 31 (k 5 12 0x52a128999a0984b570b769129989124aa4a62d149ba8662ccc2c61289b650f) (k 6 15 0x4ec2ee6289a4a1762f89693a77315554f4951315d5c57d4a0b92266ace2679f59c6a14a66e44574314a6e8cd8acbc50e626294f4eca53366f1b))))))))
(k 7 13 0x50577096318bb2451321292a82a32eaa499a8999c5da4a859da7c14f48cc53e66a27532a69daac17a8db698ba198a0e251acc38b7450c5454b059a32c53d879b9bc7d29d335284f95677151bbb0e870fe55a9e3a4cd5f143514d452aa4c589cbc50d1b30484aaedda36879d8bb29f1b4ec93978244d960cbc60ceca1d4c17ea6675592f65c9c10f313351d49e5e53d4549ea70f))
(br 131
(br 75 (k 7 13 0x5dcec6324c498f65a49128d5618a55d3e2e146ab29f17c785596250c4efe6f089aaebe2ae761ad268b8266beab24d3b45f3e28f1ebf97c3ea1252aae6c8cb1ed229f09f4a9314749f519fc96a4a146ab24c9f98a4f0f) (br 83 (k 7 14 0x41c5d3b24cab067669622ae26a58cb52d732324d922abcfa7c2da9b235434d587a7a4e6f0cd4f89fa59637f1171ec69aacde24c9f6f0ab4ed17669467f0879dad64f93b3d927658b59069b9a68710e3f15d1727d762a27f31a99c9c89b4d572f0e64dac6a789f1572f98855cbe4f0f) (br 63 (k 6 11 0x133334a35ac4dd766987b5594665cbc55ab6932131715659ebf3b1730793753641aacb3669460f6cd4c492c765e9f) (br 59 (k 5 12 0x7d434b79bc9a95246a4f2f25f0f152999566c8da518e628c73c3843ab8ab4bcce4c61e9f) (br 55 (k 5 12 0x19d175bd0f51a6c5b1ac5188e21e674daacd332c59936559969f) (k 7 14 0x28c518dc499476f49c5192659996234d349e5e4f12f6ad8b598d33455651c3c66952999b236887518e633466a8c73c384db351314a6690ea32628990eae1ac7b26c21cf6bb28ccb278a32953187a7c436be27a4e13c432eede28e5e879570ac431cc4f43d3e5f29624cab28c4f9792f2f8cd47451a9666cec245565897651c4c89aa6c391355ad6335879de3c8999b2f4f89b132cd49e1e67))))))
(br 79 (k 7 15 0x4dd815dd453da9e4c946cd2928cc743368e1f6ee21cab4a65f3121228c58c26ea2c58d18a92d355b07d21d76589569713355d7655962dd1ba42a94a32ae298ce519474cd97318985752294cc42a5154a6624a9baa59784eb7495264a366c5d0d) (br 135 (k 6 12 0x11d49c558f6cb13655acc28dbb5ad4b162a5aac56cf64da6e55a9687a38a5a4c2c4875acf6aba989a922a19a654cc455b34a1c752797897c9c2869bc5ad655b362ea7) (br 75 (br 139 (br 63 (k 3 5 0x5594aa32557f) (k 6 15 0x11349c4ed3149d25ba8a332f06b38cb28c4f8987d1bc3e32c5e29ccb1fd3c5d458e0d67a7e3c1bc3f89ace305637f14f518ab89afe5f)) (k 0 0 0x0)) (k 7 13 0x1ec37afe935dcbfa36a1cecb995624f312de559631311b1924f433794f2faff170b1152a8d3e2f3709528e2e7f13550ca99889acc4a530626183313759a2aaa0ddc2a6aa96b04aa9554b61a4ee86dd0929ec67306aa305ba2ad171b2bda0cc64f2f)))))))
(br 85
(br 88
(br 87 (k 7 15 0x37c6fa245191e6fcc44cd25629bec126e5f89923e4edd21e97226a7a8620c4e9be9b8fcb59a2899bc689a68727ea637d3727f3622698d4f1e24e87a2753c18cd2ecbd212c534676227314b68e49469a1c4ca765f07) (br 102 (k 7 10 0xc124ab30d337a1e20d1310689cb44cb750f47c1c53e2e8390725b27979274784d9a6ad344a187a9c98942628996e8a950c50aaf3757cdd4b60e15a54cc4a131451c1c53ace1e9f11e599a24dc8f29d6d2a53598949264696e8d325a9b23542df) (br 72 (k 6 15 0x21d1e3391add023dba96a6ea722e45afd0743e4e23d0f4d91ac11825492adf0bf6e9bebd044b7d0f49d66d3) (k 6 10 0x10f34cab8da43d37435b223da269c9c5d98a5fc2441c8f25c9f2fd0f1308f3050f34d2e34e0e43d4e4f8274a998b446e91a8eb05be9b))))
(br 108
(k 4 9 0x1846f5f93753c9d1d17f130dd53a949b)
(br 96
(k 6 9 0x92b348b11e979196699621cdf0719a6ea9c8c91d49d2f6eabc929ba2a489988a0b34af089438f266c7632df)
(br 84
(k 5 10 0x1255051708f83b34464a166a7caf2fc5fa0e3f91ecb135494a15359a5794adf08f57936c5)
(br 68
(k 5 10 0x49c6f8731918c9b48b742451e8b93e578af6fb4c26d13475272fd224eb2cc5)
(br 60 (k 4 8 0x7d0dab48873d8cd475558a96652a84ad) (br 148 (k 2 3 0x659f4ad) (br 156 (k 2 2 0x2949b) (br 64 (k 3 4 0xa13141746fb2d2319) (br 48 (k 3 5 0x6f8f6a1494c5) (br 44 (k 4 9 0x44ca526c466a2232df4947d6849a8a93a91) (br 98 (k 0 0 0x0) (k 5 15 0xe45ec9f32c1d1f441175c93ab7455cfb8d15d495ba4d0df6ed449d09d5e4758387252966a1)))))))))))))
(br 82
(br 94 (br 110 (k 5 7 0x8b2ec1c5128c8f29111230a642ee0e8b92f5393ed9) (k 7 14 0x3645f8a72fc43a265fb5cc11074ada62aaa29ab7d4355093a9cb326db2609524bd06224511122c9e52d09f8baa5411f4ad13e6bb65a622529165272b410e47a5e898b93ea95f8d3157bc935205435662a3a9e48ace423da63f9024da254331087a1d3749e8e3f9ae5395e5f8af2fe7619aa12a4d94f8d314e4793f1359ccd28c54a824f9023e91250afe2f19)) (br 96 (k 3 3 0x17f3119b0d) (br 95 (k 5 12 0x9f45c23a96a1e711666250849c5c9f56b4d0d1764b899ce4893889147b74285314393149a2edf) (br 93 (k 3 4 0x25caf0d38b95ed7) (br 104 (k 6 10 0x51b7d0729c5395e9ba0e93a1e8710737da6509ba9303da148b53887b4d272a55f2f0df3652e34d4e2a5ae43d4717) (k 6 15 0x9f039a1c9391e934bc9f45d4226a69a85414b6f2286da34d5a13e2c8534913e6f95a389e4696ea1acd027e922c8d2a12b50d66b5cd9))))))
(br 79
(br 94 (br 107 (k 6 10 0x2373789962a113149562496ea4c5594950e56d1b8993166b4c46cf23599a1ac7b22d1b89c642245f455168da76bf) (br 87 (k 4 8 0x489074bd32dd1bb1943ccd21ed3) (k 7 15 0x20e7921ca32c49d84299699e7e2e87afc4a58a36b1683cbc374d38b8adb4cddaba9ea38cb37439b7e6e3765e5384c962dd3160e22f3156d2f3757f1308732e1e4bccb37cb144d4e14f2f5f8a34bcb144c2c4a16e9b28783c74899621966e90632da71313254dd46b18ab18b93187a6c455595a552949072fc3d91e1843945553312654224426b074c49aa8a84998c84c9f64acd))) (br 95 (k 2 2 0x10912ed7) (k 7 15 0x4750943c3751d4b497285be15edd2860e4262e2be1ec510a4b8abced43227472b7370ac9b28f1b45da6a0b5c87a5ed907b2133141cb35094d194ad18b2514245d2f43d5b314349290e53a5e87acda618adf2bc3d916d325f490ea488d236a644d8a99179a92db6a6d5f18dbe59892c5da6796eb3426d0d669a6bb)))
(br 76
(k 7 12 0x1be57c650f21e83a6e89b74ad0f2418df50947699ba931ae334d734cb36f8afa6e93b74cd35cd357cec839136fa1e668d30ad9da964e656dd57cbc37c8f29e2687a4e21d136b99b1721ea59ba6fa2615ed352cdd4dd0fa386fa4edd52c6fb4d3705994edf49dba699ee7641c8f11e93c3c4998259b7c2f5ba60abe5e2852525e6fb4c6092f0f0cd2449b53b762eb1)
(br 73
(br 88 (br 139 (k 5 13 0x8329c97092b7e625392eafa0ea1a5ed325aafa8260afc4da2666b7450eb6358a74d91622ed70f) (br 151 (k 5 10 0x34c5f9be9149d1321ecd20e1ba5faf52962cd69d8c195916af) (k 7 14 0x43d4b1416ba0e41dbe52e1f4729651d2b878a3b7da66e97ebd4a4878df24f0fa3a539b24e87a9629f0735cdf43e8f830df699ba25293d1d2b8797f7721e4b4a791ed720edf2530fa3dac2b292a272d34dae6ea1e21289d1e0e44d1b6f97f5f0dd34c96a82a7cc46eaaf136f9251bca2aceaba62df5f8af9383047b4b8f2419432d18a68b760f3b))) (k 7 13 0x49d0f1ac7b5ec9b52c21dbea7846abe0e2fe4f3b29e4ed4334e0e87dac93a8649d079dd7c83866c3d4e34d0f57a4e34dae23b3b46d4f41dbf470d9539be608df2fd2293a264acc122d294e4a95799b2f19a4e95a44ca12757e538cd5193717))
(br 139
(br 88 (k 7 14 0x19a45c3c11e7966b74bd3644d49b6eb0428650cf69b8791e50b5c98a0e50b7c43dae19c899bc838fc876f90f53b4c212df0ae48b144f69a5c6b8d72f4cd3065a3068225ad10de3db152e3361ea306f34dae6e89b21d2e1072d25cdd47a5ebb15b4ecbb89847b748921c316625748a12305aebf) (br 61 (k 5 11 0x26c2859aa7050b3513539764da3c23ccd21d0f509b2569224db5c519aedf) (br 43 (k 5 9 0x6591e8a942bf2ec8797ea71ae53a6c2859a4d98aa3) (br 37 (k 4 8 0x50952bf23cbb21e5fa8c6ba6c3757e5199b41) (br 31 (k 3 3 0x66aa4899aed9) (br 25 (k 4 8 0x32cad2a4d734cbb29c6697ea3) (k 7 15 0x1362859b531af6b14666e6c6b93666e2428d7f77276b592d2bf19374d322a6eafcdf43c539365d94621a98458d6305965dd4c0319b6b17f3bc487f29d4f37cbf43eee871274ed0e3757e5191966d049d94e3064e66cbc35ca726d1a3052f2291b1373b176519361b06b8999a6bdad0e244d924e9da1c6c8cb26cbb4386e8227)))))))
(br 151
(br 61 (k 4 8 0x5e96669996df23c9b8bd6ea9c65a570f) (br 94 (br 49 (k 4 7 0x6ea9cdf34c6ea2a66afcbb152af) (br 43 (k 4 6 0xcd24428c8b4894eaf17e69a1e2cd4229dba87) (k 7 15 0x1827d2444a52260abc94b342cd7e8395e879be29cdf43caf336d620e6b14260b2cbba98dd49cd39da1c4a4a917753438a72bd2741e760f15e6f9512726ccd4669b2a934d274386c488e6668bb5790743caf37d0e2447344c5dabccdb592741caf9d89c6e9a65f9664e9428d9968ea262cd222859a244a92ed5e33226578a93059a3f))) (k 6 11 0xaf1a6913349ba4e59a0f5f1465f966839bf3b18259ca42cd271c5ba6c93549ca966927689761c48537da687182629be698af5f97663)))
(br 67 (br 169 (k 6 10 0x4cca758d5c7b28c5eace98aaedf2ae3dc9c6f94e5792e8cc1c6c929669ae699762670753caf4dc9bc3cd737d7b47) (br 175 (k 5 11 0x10720f411431d19a599ae9397e579bf3b0a123cbd12596b5cd36fa4e5795746cdf5fa1eb1) (br 181 (k 5 9 0x53c8f1fc6094665b7c34ca5a26b1a3a9eaf058b7e8ea7b5c6fafc6997b0f) (br 187 (k 5 9 0x1072bc5f35d4f13346d7adf2970f058976dd25e9e579be53d3737d7f3b) (br 193 (k 6 9 0x29e6fa3437d1b4720e6f9272be8f411a6579ae6f97e87c7449e9e41ca35791e6f9ae35d1b37d7e52e1eb1) (k 7 12 0x10f2bc570afac99a8998c564cd44cc78912250c7443c9734c52cd6ad916af2ecc626e69b5c69b7d0f25ac434cbd6f9275ee1e7b24e57a0e28dbe51d2741f1241d278e8f61bc4b9a6df4dc6fb5d271ae8d9bebf58cec37cc6e58df43cf61be5fa36764650f34ca12b4dd21e7b24e83a973ba090f1ed3b8e857976631be57a4e83a1e4b1eca79a65f95e53d6f59d476f86f37e0e93ced638f)))))) (k 5 10 0x2a5395194edf0dd284d335c3ba8c6b9570949169982976f833b7ede37d4eb1))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, false), (136, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
