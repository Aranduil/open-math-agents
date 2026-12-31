import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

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
    ClosedState 115 238 (0x10040020000000000000000000000000, 0x82092ffa4000000000000000000000000000) := by
  exact (br 146
(br 129
(br 107
(br 105 (k 4 7 0x13d52c9521c8d176538a96cadc4dd292b8ca9f) (br 140 (k 6 10 0x33d152528aa8c2b7423076233d2226ec131722286e248d17a0cf428c871ad9e8ad2c42d3e579334567e4debe33c53cce9edb) (br 150 (k 4 7 0x67a6253976a12168aa3497) (br 145 (k 6 14 0x2b24f5592f69ebb93d27a6dcdebeb39be566ae27caf37cd70b14288a62a29114c54540a52285315cb149eab25e9aa51aec9489f5b986d9) (k 6 15 0x1459eab30b15950e169f0ad85a528ab6c9fa5606d6c97a62d648b8792be173d16e9528c2bcb985b6e6e12a439b65189528db337af86c99e875d417aea9528cdbaaa3aa113750a3b4b)))))
(br 111
(k 7 14 0x4fe3c98c8c56b6c9ea9c232549fb4554d294c55e45d1925d86183295e4c94f63a84b3c53eeec394e8b8aca9f5710f7759c2f742bca7a94912971dca2a869ec5d725dc8dd9d5745d8617b2350c5eb26130b15a13d4b4da3ed64bd324db5c8c93051126d862b61315)
(br 103
(br 132 (k 6 7 0x5bd2e7eb510e51b244fd528d96946cfe29ca123d6ebf10e4b94252d7e538a9314a29570b455932f) (br 97 (k 5 10 0x27e35946b54b44fd114a946ab0fd4c67e8dafc0c540a54a312d115590b4b97f17) (k 6 15 0x1dd3d2252b29e172f59d4b27a85ab717266a98813153da29196a89536d574f58c27ad52ae9e5162f5925e53e36315438bcc494a7a5e52925697a1d7e2ad336493d4a55745e331d)))
(br 139 (br 152 (k 4 6 0x4dd232528e972bb2b6c515a61a3ad9) (k 7 15 0x3250b2dc9eb14bb1761414f543aba370b4b97e2730b2166998b1557d3c224750772265ebaabcb78594e5c4814458a284915867a50653453646ca2a5654d4e52d4f6169493d5c58a454c54a702455193150b4a6ee5846cd0511b690b2169ed85711b3414468ac327a5d8a2a871952cd3948a1305b31d)) (br 151 (br 95 (k 4 6 0x64957091773d13184ca434d438495f15) (br 83 (k 4 9 0x1427321e6e578952bda7094c51d) (br 152 (k 1 1 0x129) (br 142 (k 2 3 0x9eb6529) (k 7 15 0x42d334a51513d4a66e5a9924553391abe1f4774ad3d2b5b20d2a15c51162977091455752d2138729a5a69e43ddc31a752253da299d556ba96cdcb78584dd56468ee6496f0b628c59982352299d3c69993098a90958e52af))))) (k 7 14 0x564c529cac8c54a84aa84812467aa5c249e987451b2948fe62cc4b91614c53729e5216e2dcab48e6f090fa91a629b24684a2298b0c5363647a8a55a7a94c75b2252a69866dc25598a9235ad535dafc2558a6d91529cbb5fabc4251d4f5b22e49f424c38a9774f))))))
(br 139
(br 111
(br 103 (k 5 9 0x5d28ca98a39dabc2256a5e95260b0c4dd22a3a7ab89831d4c454942e1) (br 138 (k 5 12 0x5eae469abc85b0c35976d71570935fa5ec70935ea8c63ac28daecaf5092a14275224bb5c982e1) (br 133 (k 6 11 0x146c927c408891d5922050e50d3e5eae496a32325194b5125154735926c31265d946325722ad8617c7757cec1ad5661b5c28497968a9254a32bcb9698bd2b55d28a63cb632e1) (br 93 (br 148 (k 3 5 0xb9304ad2f4b5) (k 7 15 0x136a1464b90fd1ed426095a6493e5ee84b0a365c8a1304c92b49f2f7438317298a3a3251a498b92b5c23857a891724c51d6493f8d0b94642fedaae9fa51a84ad305c24759221ca34757b79123addbc304ad4993e2e4af4759234ca94757b3d)) (k 5 7 0xe15151d17ab88a913ebd2b5c22d537257198ea2531)))))
(br 107 (br 105 (br 92 (k 4 7 0x3f5153142a68a7ea2a90c2c4853249952bb) (br 98 (k 4 8 0xc48d63f51d6caba98aac51d7a4f9326cb1d29) (k 6 15 0x2bd2324cb72ec11649adca731cab28cca2850a2dca32bcfa28522132ab4a4bb4ab643650b558d9455292ad6e5daa424c6b85a2a285295da62bd))) (k 7 14 0x2bcc708acdd5e9da16a9dbd3f147c0a7654d439bd2c42c33e9695a16a1a98932348351cb4c30a330d53a38cf95a8617667a9e9bd2ca5d0e7a19e49b72c7d2cc754d6f4ae5231d6f2be171912f4988328c93638a5a8d3b9f8a5d4d2b42d5eab22a499b257d460ab629b34b57843d3caf5d89332e9ba8caf286a7aee7f23)) (br 97 (k 6 11 0x1454ed4f27d925aa325dc8596a5c3f55d64a5a2b213d0537325565a890aad9f1b1928ca6e28d215a90656556af) (br 112 (k 6 11 0x1154e51b05b518deb992641893127734bcb4bda5e59e36578a331c63b7cdc549764f98e5386b2b2a157b4c516de6993d10b21ab959ae89ea848f5565b19) (br 77 (k 4 9 0x26f4f27ccf9dc6c9da8cc7073b7a7a51906af) (k 7 14 0x12b2deaba8ca9b2e51ab69bb46831a331d4248a42d30b727f3e4f5573f5154855e54d3750d8359c96a2a34e8ac7cf52fc59672872f13e3156f59c091b31d6114397ace34cbb9ed16da1475715ebb46cc7bbae4a2ade34eae12eb9d4c9c93990aded312169d5d5e27c34ea6af5d9678dd3caaa5e4f98e25ea9dbcbb55cb7aaaaba8c54eaeb9a0c62aaa50b4d5f3b))))))
(br 133
(br 111
(br 151
(k 7 14 0x14260d1494ccd154844f9774f1438c9a65068a12eb9182c7246ab968ab4a62a34e42e1063d64817090f3b102a2a5232572910752253da29552857255a52af24cc1a46698ab34d23998c6c8d555068a31cb996a42d70bd2b4c72e6461359309)
(br 163 (k 7 13 0x4b8754ed92a690e2aaa1325b64857ab906f5cd5f555420ada08ad2bcb52e2b5912f5214f6322e48d2f4c12a4ad918a3254a72a4b969b84a2aa65c85092e54a3c508deb912e817094f4ed924fabc49a32919a65c9751a7215eb5c2e52e134891b6755a95f4ed92c3) (br 167 (k 6 10 0x1410ad3f6ea950ad5754d8ab425f76b5911944935c69113262b212762e521515298c9a6635354a4fda09451af3391cf44252eb3919438b93b94edb) (br 179 (k 5 7 0x30cb9afb249dabe99a36d30c956511afcb42c33baba5741) (br 183 (k 6 11 0x1234acb9b17571746b13b2c359abaeec39aec8b06952eec398ec8b06a318e6b8a0aa779224b0c56af21) (br 187 (k 5 6 0x15b253434cd1b4ecad9ae4f529a1973999af56e7757) (br 195 (k 6 12 0x62c7735dc76edaf68c9d9ae8490935ebf435cc9a953586bf2b28a95a72a1895de4d750eaf232a6a1a771b) (br 199 (k 6 14 0x11b1616186ec595e4ccc32bd1e23291cac4f2f85f23c751846b2387eae48f4a5613bd5c6715e84a9c7096a5ca4684b1c95a8650d2b8ca46d7) (k 7 14 0x4f4db2664b45ca527d1868f28a9d8975c846a15565648d3bad84a4a74faf6a9cecdbc593b27ac32a6854d509a1d5c2f4c1708db2d57284b1cafa5691b4ed7861cad23cfb464eeb64b52357e86d7252af8a2d5cabb0cd7426861af5750ea630cbb176d70be619af579195730cc727a90b5cace2d4599a3797)))))))))
(br 103
(k 7 12 0x464ab1b62ee7657d048d899abc90c256a16f1b2bd334f5562533325cbb2436f1b71b8c835abd934f28c32666968c95052da292d504ab709574cdae2ae132f1aea9a86618874ecc3519532ccc364c42a2aa318660cc3645465ce5f6f5780e6af13d2a3fd6443cf44a5c2284c92d61261a8ca29c26bb6e66166a31c261b229536e3737)
(br 107
(br 105 (k 7 12 0x2de48d41a7b1eaf84a9fc9fa38b0a3c534ae6f670f25498a2dd735913e27c7f9b9475789927cab28ebdaf8a138541a7cf44f95e17b47af8bd2e69f21070d76aeb194db786cd84489c25ecacabd3d3da28c7282a6dbd638a8a2ac73d4665a5f52d2f557908a2a7c4f59c26d3e672f) (br 93 (k 6 7 0x25453e7a578c74253397c8c56567af95e4cd2350d9797cb45e93d25263cbcf253c8f5bd2f43896cbc9f19) (br 99 (k 6 12 0x378b650cb354d33afa8436e8e27e5a9da5c57aacb7899d1ebf191b69eb1e57c8c5bd0e2cd234ce7a4cdb737346466c64f4ad5b68628a84d8e4648e672f) (br 75 (k 7 14 0x246a19434645326e8ca0c9330d2d0fa5697a96c8c8659ca192696a469f09eaa7373fd7c8f2bf261b7374646da56b3c8d93107431725594ec32d89bb2eb3a5649e4c8c9878354ef75711554d454e6468c92f9687320d5f63) (k 7 12 0x2b23f67a47cdc2a485456464f5119bd3c9bdbcaba324cd6f0819e85e954843a94edb5089524699cbd215588aa5ebaa5499ac6db46abc36c5769eb7abea3a5f190af9baacafade558ab5165f2d999194b457d1ec673)))))
(br 99
(br 163 (br 157 (k 4 7 0x185c35f26c5aa6f8f2ce9bdbc51a6ebaa7aaf) (k 7 15 0x609cc8c9849ece450ade5a8a6a7a61664fd4b9762d55facae42fa36a7ac5354bd8c8bd919722733d15d55d454cd63979b79931e5193397ecc439b697a7aaf3f5422f4b927c9793f9914e4f8c5244c127cb98c984fd4b8af364358ea49ae451af5a6e1)) (br 171 (k 6 11 0x17758cb1d14adcec9dab6af2e6ada2ac5c2467d2f70887a292f25e9eab2878482d612aca5aa2cbca29573d36d5e4f5674be7737) (br 151 (br 132 (k 5 10 0x58c8fb3dcd5f6bda32bf5b27aa2b664f4ad59946a1cdd23) (k 7 15 0xb348d43969a61a72dbdaea5b577aeb852114370ccc4f5c2aea676306e27ab92594134c6996ab93985aae50e25cd32d4fa4f52345096a8269a6ee1ac97b58d5d48533c787749a233b232568ee5391e456b62df454566eaf)) (k 6 13 0x13f0913ee10de99923566be564e1d7b3e26d1e4f869dbd5f4cd5e8711e4f8d32acd527d5ea305398262b8539ac95f9113e10e4f96ea14cc6f2ad5e4e57b4cebf3d0af70972db))))
(br 151 (br 87 (br 153 (k 6 10 0x55a5277252a72128f109599b7c71735396ea3eeda313b4253ed1af66de5c2b2c5556ba8a87727d774f) (br 132 (k 4 7 0xa32ccb55bcae95ab7c8cbb13d225425998ad3) (k 7 15 0x1726ac8cb328d594ec6aa53630d5b1967872ecb1946d3141535c2326776f16395ac23b8774ac94a24949746dbe963169958ee44dbcbbb6941a6891a6e891deba9ed14649a6635614d6da34d41a6afa56c84518b639af65d9a6b18a74de7658c894f68b2d))) (k 5 9 0x5092a5cb4c515a62e6d34de12731232ceae34e8a90a5a2c6d384a5cbb)) (k 5 9 0x1876f27c2bd0e3cd64172a1245619992e2e5a73d15edb))))))
(br 105 (k 4 7 0x12929d374242fdc28492a5c99315) (br 111 (br 132 (k 3 4 0x48dc31524729) (k 6 15 0x4cd290ab3059e5e9331dcc75da52e10b52ad9e94b0cb917e6d8b94d84392b5909321d425c956bf4fd3759c5cb6dc251d3f4dd87154c51d)) (k 5 7 0x24ca751d152124262ac71865f97217ee14ee2b37262b48ab4648c97f157093345612cf))))))
(br 140
(br 133
(br 167
(br 102
(br 107 (k 7 13 0x2d12f2184f7f2428795528694d15154f666612ae5d9a6908469fcbb2bcd3999354a53b4de1e27e066f26e43c57948e66a956a726e67d3799aa22e6060f25598444abe8a28b5126e429909f5c93548d1124d56df20717) (br 111 (k 5 11 0xb92ac25eee5151b4a54e2e6aea388510f3a12f7755d47c59ac4fa8e1186b431234455659) (br 139 (k 4 10 0x4853f1869da57576257f5d49fa1f434bd03) (k 7 15 0x2668da226b29cb3314619324d68e1a6c52ce6e1bc8d34d5509e0d81be0b5e6673a6b0ce81a6eb3132548734991ac515639b0e6a9458dd0d4e26653a56ab2862c87962a7a99123292f56e22442912699066b29c53d5455a666196e53b145cacd5e1269bb3eb350c22586591ac370d6451663594c57d562b926a726e3595e994bc3c244e199a428d8af5992146cb214eaf62a872f))))
(br 94
(k 6 11 0xbb4548de346194b6122e9b13faaac2c6a2a8509bdad57c6943bb86fae4b5a950a5ac874dcf46b99e8b8d76fc1511133485ae46ca75b99e8b96b2f)
(br 158
(br 151 (k 4 9 0x999be4556e8bae45cdf44ce2ad54dd29) (k 7 15 0x9db5d3f43d1713326e6ac0d21515296ba7e455035761e25cbb40d9e8bd5c43d036b9354cd45abaee53a8e5ba7e40d9e8ba534326abdaae67a7ea392140e2e22b575166f6b192137214d5a75c8abbe933a293f51652df))
(br 174 (k 6 13 0x26a94d851146d4326e8b9af052a3911b69fa529190f832477523654e6a9bd64529c28dcbc9aa6e4a5376da5ead) (br 86 (br 130 (k 4 9 0x34ab2af30c97b84a52e46f95181b5d17) (k 7 15 0x2a2c0acadb1e4954bcb09614ceca26765cec8446d3f6d8d73c9554a96190a5f8d1234a499d95b697df421f33aca92a0a7e8d86fa2e959d8d72de46544a0d94c56f4a898b8d9091b97dd49d96590a6e97db44cdb62e56d6858d224c590a5f3505ca56b23546bae553908af2e65f15)) (br 182 (br 38 (k 5 10 0x6fa5eaf22eb93843886a60a22a10d55794a70de46aa23551826ab5c3055e305c2305ae8d) (br 30 (k 4 6 0xb93845cb5d555e4709ae8d) (k 7 14 0x4bdaa64982af22ea514260b842066fa2f05a2a1ed712a36d722e50e48936254b9529157085c9c2990d47130511508af244a51b635942b9aa86aabce1296f21ab0536c9dc852f6b9b4674d557a76708db4bca15c86ac14db4852f6b8d7aa8508b259aaaaf244a5182d7468749aa2a25f5159515aa9651d542246b1abce14eef24850f40d156b852a3c6b1c2a12cc70a2b5514a50b5d1a2d))) (k 6 14 0x8537ca726542388b52c9665158aaf244629aa36d4541542e125e82b5caa92a5555e6da5e9a862b6e8b7d)))))))
(br 157
(br 158 (k 7 14 0x57d8b6ba6e8799e43d4735d864dd1518e67c868257e6656e2f570c5dfd75638e65fd755ca8a4d55f94b7ca3887abec733d1737cabac65cd1e4237e6a94d0c9b90f5ed578b8cda09be18e9bd0449a64df8a8a4aa2bbaaf8b2e6afab2c7356672f) (br 102 (br 139 (k 4 8 0xdf2f2aaab695d5d2f31543) (k 7 13 0x3144dd2e5781b4dcaba6e4f5b46ae1d4e29d3713753aac832bc5998a97618a2a9d874dd6d26f15a08aaabec3ae662a9e670f151a19666288912e55a66f243d574fd37a084553587a8f7f2aeafa8f9725ea8a8f7399b1c6aa6e43c9f5bd5f4dd47bc8aba6f15a092f57d5751e66d728e2ac9aa22a72c8c729c75238a7126aca6aadd5d47358935653551e8631cab156b94a5aedf)) (br 94 (k 5 12 0x296ca64b3acab1a55cc9b6943294c996a2b210a5444c9aa955b6a2b2f1ae8b9bf05) (br 150 (k 6 13 0x9f31cdf4fd172668b9be33d3737e36add6426f57ac9aa1bf5988a36872b26fa2e95063de6ae6a8df5ce3657d47a1c849ba8612952b1ca72deaf33d6a4c9ae384d750dbe544d78b98b5ce672f) (br 182 (k 7 13 0x16a4bd21649646fa2ea11ac5aaccd72aea8965505514d6425467e37d2f8aab453a2e5a9be8a9510e461c555a2d15e6b9654555a3d111529926a9825a9591af214bc8daa30518715569348b8e1296f2485054bd4222b2f56505aa9214bcdf45dae6d) (k 7 15 0x314a11154d6b290a5e82abc57a1c6a942e1244d718f24d112965e63581ac9332c321157c6e0eca37d5f45cac94b55ba91b8290f157accfd2f1ae97a4c97a953751e2a31b5927f75286adaaeb0947c6c85059a8baa8d9f2ca9ac8451dae9ba2f052228acbf9a2b24ab0690d9497aeaacd54c6c177aad14697a429a921829752b2bacd515161b2a2b212668da2b2f1354be428ac155b9d))))))
(br 112
(br 151
(br 158 (k 5 9 0xc5adaacb1c8f2ae5da668aae499a2ed54a4aba8337) (br 182 (k 5 13 0x62d5596b32acac36b4dd492369fd746ba92df45d41) (k 7 15 0x2678d6741358e55a52cd2f4a1a66b1ab24a5439fa375d0cd2f61e90e145699a4fd1baedd4aa899d6466d05295571ae6955d68dace96365577566ba5ec544ce925dd29aa9556cda12972a45d33c593f4deb250d47b1cb490a9305)))
(br 139 (br 176 (k 3 4 0x5b57556505) (br 186 (k 4 7 0xa2aba56aef3313356e8ab6cf48788da2b0329) (k 6 15 0x133066cad8b57d334a521a2a7a4ad33a393325cd343e6e315796bda356d7f9fdac9e8a151d592b7459694594a665150f4ce5757094a433d1be63b3490af68a55d034fdb1666ee4a565c09054f6bb43))) (br 111 (k 7 14 0x48d15287214b463d59abccd2b46c8de1c96a66a4a7b7f28a8aa5a99a377724695a376f1215665a9185cdcd2334e66484cd959454867b47266adaaea3a36a0a4295a530f0a398f8b6bd5b35855ab561aa8bd478ae9a44fa189536c56cf5433f) (br 135 (br 144 (k 4 6 0x2d73f46d434ac8da872d) (br 186 (k 3 4 0x18ebb9af33) (k 6 15 0xa730d475925494a2a4a52d46cd61274551d1562947aa9374b52ba1b345ad595066e94a56a39b19992b4cf4e4dd47ce8b9ccd2bc992bc492bbfa36db))) (k 7 11 0x12d27a94d048dae6a1abe5cd7758eaf3326696a52a72ba9fa66506364cca7ab959a1cdc9991e20b57579334a53e4cc82a66de50d6113390a0b57af856a5abfad6db161acafe8722b054f66ed7053a34a12ac979f84a9426a95ab0d649995edb22b054f66ecf)))))
(br 107
(br 162
(br 158 (k 4 6 0x50ca1c5ca1c3d4724294d5d37) (br 109 (k 5 7 0xc32ef3357ca0986576c22bed6a1cdcc7abeb5a0b47) (k 7 15 0x4c8bd55ca560b423892b4cd174dd43a88c1266822666fd65412aea39bf2b4d6c2585434dc6531622cd25a27d1737d9a2b34788a1c55d5f45d9a43adb7528653abe5ae8eae93754d294ad75a09866fa2f052569aaa6afa8291961a3a2f21)))
(br 182
(k 6 11 0x13745c4acdf66a2e30d1737e7a574df45e5e6dcb4a0a7ab1abe4beae8b8db336570f28e979be61c54aba7aa9ac321)
(br 187
(k 6 14 0x57d174dcb7a56a1abeababa55cc7979866fa2f2d25e6f9871527ab1abeaba568bc3c574f22bf515655d5d5154d59a50e5e2a33743d476d98b5f4c735455d6bbfb2f534de7b33)
(br 192 (k 5 7 0x4b54728290cbca0aaea88a8cbe86a4c3cae9358792b48d478a8df30d179095345cc337e5b59) (br 197 (k 7 15 0x4d5214ce8eaf63cdf5fd6f48c90aa691d7c5ee662ab3337e5a90cbc908df97a670f21e9192381a420af5590eb899f2f61cb5a873755d479993343d2f4852d8b9334852d27a90a4696aac936f86acf52d2b58759) (br 202 (k 6 11 0x2be96df56112fa0aa36f26696cdd530a0b6ccd4844d59a90d0e1e91899a0aae94e6fd0cb5ac33524288aa34197aa763) (br 207 (k 6 13 0x121a1aa691a57575fd6f43ca0aae5fe7a95cbcb0a87471866f9575fd5f43d17558aba8f3361d6b30daa5f58e37d1754547b7aa655d695bcd52af334b50f4452f9b86695b15596c359) (br 212 (k 6 9 0x30650e7b575bc486870f171a092d55e7b2f0ad5252d4f6fa5fd214ad2d45ede28688ccd034b66e4cd6f45ea759) (br 217 (k 6 10 0x99cbccbb1ec3afedf5bc979214be870f25ea1d1c61a666fade2de90aad7133e1e37d618b905a3899c5e5f59) (br 222 (k 6 11 0x15399a8695d5d6f121a1c3c88ac34727aa0afe95cbc61a2eae89bd75654d53d99935575654f61e4bd478a92f54d414d64255d112965b59) (k 7 13 0x25b2f60ca9cf521143abade287334b5219793d18f4387a8ecd1438793eafade4f56b5065ea3a944bd5f5bca4c3d4799b0e5f497cf4bda098650d6f43d472572f6fae49ea6a959696349bd7535156aed94a9cf6664cd7559505a88a99ab3d26f5d819615fd6f19f2f51e2a5855333456df58d908c326ea995c8ba965b59)))))))))))
(br 102
(br 182 (k 6 14 0x11b485354dc6194146cb8d1e1e639be4dd418ba4222eb0cdd3f46d4121e639bf354875e9195345d3f46d2148f3a6b2a24bf42b8a429a8ad5d6835515e43cc7538a3c3d86b3) (br 177 (k 7 14 0x9ad0c2ad5f48e6653a833f2669aa8e4f57356d5746d47358c3a9c5eadcc7a19214a535133a0d753d62881aaf411c5812829128321aac3c4f58a119411a9552ca56506b618f5518b41c585da82aeadc9729c61d4ea0b1e872f031f16adcfd6f6750f46d23316b9b3a53d1cd65dd5731d4729e86173411c4a0a44afd46aadf) (br 187 (k 6 13 0x5448bae2a889ad0cb367722911bec14441bc979b95e53abeaba8e619113061e8b8b0e2d5b2c343555bf45) (br 192 (k 6 11 0x88b1d0f2bccf9364395ea713787b0c63952449432ad72df20a95a5b1718a2537915f6b11262b0d5d257418797957541638d562495d0ca0dd62e2b6c2ac2ceae66b2ae8bd0cbab12b0d55bf45) (br 197 (k 6 11 0x51d372670f18244abc2258f795ac63a1f5d16ec328260a4317056c5d575598e50cdb5cb7c282972c2b78793357462d058e28e6b0d6471565918f436f831eaea1c85a15062f45) (br 202 (k 6 10 0x15f375bd5f2aaa1cbca1aab0f26e5bb0cdf25aaac5c9badeaf84c9b46194c88a52d5879be5062f45) (br 207 (k 6 12 0x12912234913592ba8aa7a5f5595e49bd44c158511a2d0c9ba2e18e912a4c1ac863ac345a19ac45e8a9ea2ac50b8d661e9798eb3) (k 7 15 0x16e5911c5bb14b316e8ba6ea291737cb237cc71a86fa2e41517acd0c8e244b0d16aa31d0f45d8a9b1592c863a2e9bd14d645cb729d8a4bd66af0ab0b7a195795a6f45879375162e287456f89bc3cdf45f8ec309ea2b433153637d17618b92255fbd137b795e5ad7f27d438b9111432cd5555955b89438bd661e11ca39ad436fa5fb3175b8857d2254972ada0a426a8b3315828888ba6e6fb05414468ba9))))))))
(br 162 (br 97 (k 5 9 0x12336d051be8b8df45e4255d11ac8df6dcb46da436d26e5acdf5758290cf448a7a90a22bd) (br 92 (k 6 11 0x3b355171024894260ab24a9516d89945e432d286baad6545be50975d0917286df90cf437e42685219ea0abd) (k 7 15 0x1ac9f2de4fab6564a34f4aed6e7e36d054f66ec712156d294b5379f8c750d37cf975b7abe5855b4dc9b21d3f17121564db96b3a36eda36eba5ea7b0f095ae694a47754a8df51a421bebaa238d6d8a12ce0a24282cac82cd52320b37b689f99e9bb6cacc45571bf21968b0c14dbae8c12455148460992df5d67aaf))) (k 7 15 0x20a9ea5b5712f3f51c53aee1652e4f68f0f2dc6a8a1a5f335ad410db60b7c45d82c8e2487b567a4cd2f2076b504df2e93318e87d5c9b93e4b96f6b2ae50aab17312ce93d50aaadf9688921e8b96a22eab36dbe6b1be5ad0d5a2a260cdc25489478ca62d3746c9aceaf2aa90f33d672d096c5d7219f579b9ab3d21e4fca957515679618b811f16a1ae56146dbead61d648d)))))))
(br 129
(br 103
(br 107 (br 148 (k 4 7 0x11715a79081a5a8c8723b3d36d05) (br 106 (k 4 6 0x143594153d4d4aca7b2d) (k 6 15 0x5e47121c29cb7509324497a548a36281e66270ab4c5408ae4cd1d3288139d849894b9aa5a99898b16a7ccd03530712848d548438d74b4153d5e85091a3c9462f16d8b45))) (br 112 (k 6 12 0xaf2ccab0ca28d564d52d4c63612e98d2c87254db4f652ad0ab4a6aa2ae8629d4743cd629cab47b045688b2bca323a95e945e28d3d228ad4753d2d966c50c3569322b5294f52ad5) (br 87 (k 6 11 0x314296ad17e62284992d4953168a8127eafa9e2ba2f5322e5baac4fcdf51d1798a8b292965191782a7a4ad3d4b517b6986286b2d5) (k 7 14 0x1434554d2910e5ba2e54cab4a666444825148f2ac8b97b29418b743d476d94355ca8943451b7291b65faae3a912669e8d24884897a62bf52d4f68a4aeda62d7d53d5b574a9cb51b2673d4ad35ac8952f4558abbaa36ad1464ab166226459aa488af44a9329eb1455b063ac3))))
(br 93
(k 7 14 0x15a4cb34a3afe57abf050a0a9f2b2e637cce8e87132a7a6653cdf2308726dc2a8a821bd7f53c9f27a82abca79af6f408af264e129e57937451c298a4657a9f6f478accc53fb08a527cc95c88329f234b5aa28ccd35c872be53170cd11d94972a523496a52d53262ebf)
(br 98
(br 107 (k 6 10 0x20cd313e469866b10a2de96284a9ac9e498a52236669193353e1e2346d2b53d14efd4466edb1322e56ecd0974f986a3) (k 7 12 0x30cb92bc951313c972cd4f45a916378c32e466987373253e2dca3479294dc4d93761a9f4710c5c9ad2e0f251a6c5f13e9b91ea7b3464b0d4e29cd319a2f4dcc957c5c27d86578fd2aea1a7e98c752a52cf228a70a22c315eab5d54626e55d43a3a2ee123a9a943a3cc4c14459a18666d5cfd9e899ab69fadd371364f9fb471fc8f1c297455b70f))
(br 138 (k 7 15 0x668b943d3c9b1663d93ee15acab99a9baacdb1925e9725689144b0c1b5331bf234f9331476aa6f23379233d8a79bf4743897619334ddb6d728e6d8651cd294ccc35acdb6baa6a72464a4ab29dbe2c253b7e6eaf13f61953a78b0b0d4f23ca150e6ebf1574dca74a5861aec327eee5855750e8e4cd474ddb70f266b794e9f94750ca787853d8d8b5dc55d4f6d9b97eb7) (br 153 (k 7 13 0x13f19c8736d472964a99a43c5ca2a3caf4dc8b956619b6a3a6f0f1466190e2459a6db5c23d6fb996f5fc4dd0d563f5570dc709cc9b2aec39b95ea793713c4f4f2b713d9be1c9bd4c5acc34f4f26d9bc5baa68d6b84ac5d471ac26cc35b96b27b0ecd186a34f61e0aba7ade26250adeab16eee829779bb6c1ee6e87d1dbea7) (br 148 (br 63 (k 6 14 0x246a4a7aa1a366db7c4adbf4713d6fcdd3f2bca39566dc3c6190e469aa559b6bf26e5a95e5f9be51e1ea7) (br 58 (k 6 12 0x30caf15b61a6e37afca28af2e5c217f575d543586631712d4f5524891a7099a2a4ab5eb7c992d45984d6153d257422e6cbab69ba871722ec336c9e2df1736caf26ebfa9a0aa7) (br 53 (k 6 11 0xbfa874735c36dbf372bc3366ebf1b6a3c3c5756528eada873d9894351d3d8e8baa87315468a2e5c31715756e2e6b9bea391756d4787882d84fd55e6ea1a36a7) (br 48 (k 5 11 0x25cdf2bc66c5c2d48d98afc57986d7087a6eb754d9a26e6ba94992a4c19e8c35f9376da0aa7) (k 7 13 0xdf4dc91b5c989ae9bc5c2ac876f9318b9325adbcab8b5cc55550c3ca3e2e87d6c21cdb6f9326196a4c66e579454c62e45d5b4de1f4727e9b95e4c5434dd7e6f8c34dc6692a51d1e1e28a8f5548e9575ad5bba95f3135d372a65b933438b8a1afcd70fd98cddb6a71375f9be6b93756d1751e1e21f753f45e8c45a92a2112a4c9726a9442f48d98a3a5468a711725aa043c8bd24b851257))))) (k 7 15 0x1af3f53ca9a8a2bb532d6a9d16621576b56d5396c5c55aaedf43c54eae6fcdc95a7e8ba1e3355936d0521f3d475354ae8a27a9ad16fa20a6dcc51d1872bb08db0cda2ad2a8ac6aed84524db6b9365790598bf4ac96e66c45439b8d317f56d4f98a5b1750cb0a8737a9a3747)))))))
(br 141
(br 111 (br 93 (k 5 11 0x21c2645f90ead1425690ebda3b84771c256b1c4dcc456ae4a7) (br 83 (k 6 12 0x6d135415564997753d059d97765e5e256b350e8e2ad054bc9351eb64be2a28e9aa44c14c652cd12951c932c99ea192933e629b) (br 103 (k 6 12 0x9bab4c92a4ab12e2ac974d90f3126e33a8e4bb062b50e21c97ba8a3ab64216a328f28a956ad4aa0ac3026aca44a452925297568a1ab582e1) (k 7 13 0x53c4db1c9d9870f4bc69d1c4bd05bb97743893638cd286aaa2505a38cd4c42cd7a56982e12b8cd1832d308ad3045698e38512cd4c4b935882ddc872ba96a6a82d1cea51cc75dcff291825f97a4b55d25e5faf43fab5722ac99224936693625d3b51d374fd8715)))) (br 93 (k 0 0 0x0) (k 7 15 0x2ca94ad54129c51ccc9da669b296ae92e5395d9b943a3a525d666c32ba61a66e118a5389f8ff29594c505ba3a9c6292d94cbc2e67e62e5f15638c531c7e8c3539123accd159b87ea5a97ca461c557e28e6396f2915a468ad6189914c614cd9a5cb161e5bd5d2a4a13245e53326912ad15b650ad3f56f2918262899a9e6f12e9956b859edb16e29e9dd1c9b5398ad3)))
(br 145
(k 6 9 0x99aec24e664ce9624cbb9fdac27b3f5daca4fe52a3d0c62c44284b5a28d75598e2ac812d5a627b45384baa6731948c721c5495a94972d72526babd76df)
(br 135
(br 103
(br 106
(k 6 14 0x54a968a92f591faa5e0495db49e9325a97a44d1451851d0517a5af6b992f28ed656545a188bcbd21958979475951666d726627aa961cc46196645546ad8a395a66af0992ad1a96844a8c7f25d5ae1)
(br 148
(br 149 (k 3 7 0x55535989c2ad5f4bd) (k 7 15 0x4d696c34dc5fd1751d869312f2f5ae9bacc474e1a59beb0b3ec893fbae4c2c34b5d4952fd8659dec22efd55e969e93b97dcc2b4bd28afda597e97dac51a6e2d6e659b6c36d464eee659d6c2eb315151da59754a856b5d4756d376da5f33))
(br 85
(k 7 14 0x45f169bb0cc9a4cb313729d8630ca76be0c4dd212fd86499677b12661dac4dd6c45c9b9895b2fc9b8e8bf276ad3f52d4f5156189729cb770845d5a62c84a36bd0c5192659ab6db25e2fafe3b857cc4c33851d9b96e538c5146ad6bccc484bf9691a26cdf52d1525d5b2b)
(br 155 (br 50 (k 5 8 0x50e769b2d66da969593d4454147666d72b29eb0ce1) (br 43 (k 5 8 0x23a6bd0c609af8314bb2965a1a568aa7ac31b6518e13ca7b33) (br 36 (k 6 10 0x26cd738454abc56a5ac32966f9fa9791535d6fb5ab64c51d30cd7386865cca32cdb636ca34f66673) (br 29 (k 5 9 0x2e6519667324297d0cdb073b9b06a19674b0a315edb39a7b332672b) (k 7 14 0x14b4ac64d473b60c9d9af431360ff6f6b95f332ba96a7ac32966f9fa978c535d155bed6ad84198b312b69d93662c7456b0cd7386862777352c6be0db625459a8cdb4f666730b74d9ae578ad4b53d6189a8de4dd0ca1dad5b22e61d2cdb0c928ade1bccce61f0d7a193d9998629697a7b732ccc323a22aad475113f716ec87236d0cb9966db1b69eccce62d))))) (br 57 (k 5 9 0x2b535262fd574619af6d17a4d533c58da35d5b29a7b4528aad9b77d14550d366b9c36f) (br 183 (k 5 9 0x98a869b0e290890b04b72f4c5a2b5c56b846b9c257) (k 7 15 0x384385be26caf54ab5355b499d7498bf47ea5a9e89b30ce13293d3f428e669aa4270997163166baff3336c968cb434af4e16e57d2c52d2b4d4caa927b5d136df0f93314c6350cc31366b986709945a36d4b4cd2b1364cd516b93d619c2651d93d2fc9ed2c4f5539327b5d13670b7c9235ce12bcafad6a5a56c32ba649bf332bd144cd4756cdb4ae8b7d)))))))
(br 109
(br 138
(k 6 14 0x14112bb1b1651eeeb68d526655a82d71fcaf27e7662eb36b066abb294d547b19c2c5b0248535acadb612c6b9abac396652e824ee672f26e99a56df)
(br 98 (k 7 14 0x99d3c54adf8b4dc2936199af77f2be9fb16a7a6b7511d99aa3114bca3aea4ce2297dcc2f2d75dd26b7a8e35c9f2dd4728b3799dac4a526b7acaa3a7a334c71fc22e6e9f0b3b7adc6ba8ea999d8c4a4b92ac5c9569099dae9ba8e172d751cfe5852f3f58e30cb31661b20d2f3b0ce9b91d5952f3f58e1494466659ae76f4fc5119d6f5b19ab293725d5a4ccb530dfb2b) (br 158 (k 4 5 0x35c9f37cc7262a0ab618e44bf69729) (br 148 (br 91 (k 0 0 0x0) (br 63 (k 3 3 0x4cd2b256d7) (br 58 (k 4 7 0x1bd8f4bd26d73423486b4716a9a99a7e9ab37) (br 53 (k 4 6 0x11d334fd28e4758f3318ea3a4ca3a6f5b) (k 7 15 0x13351c98aaa47b1c9735c22ccd1cca32ac9720daea398e9318ba39312ce6e2b59d5558e15a66a3b613f52f6b90c638834baaa479ae0dec7a5ed74993460c7b25d474ae62aa9ae47841b5c9711f474995cb28c735e3a476fa196ba4dd4766a5a61))))) (k 5 12 0xa9264a15c837a9e7319d7955966d737c9f1826691e5cb1c5cd87b08dfb5a5f47)))))
(br 111
(br 83 (k 6 12 0x61ca2a6e648b318ea2a4c7ba38c74de2a24cab27c4f93e533b31e4f8962b9aeafa8e978d756c6bd7d6b4bd563dccc99a5f2b) (br 138 (k 6 12 0x1592b3471c26b9272f2de399353266e9498e50d57a3860b1d2949cec6bb4c564c92ac939dd6ca3a6e63ccc9da5f2b) (k 7 15 0x4789b55c5c558b09831730d1e2868a138ee59b5d47142609665aa8e97b1c7e8c3b5b1e30d632ce8e30c6f63ca7d1e76276a3ad6b1d3c4f4bf1af8334f6f9d9868bdfd2651c59ceeb651c93698a32b693174795d458512cd4be669588163d472fe9325f332775b4acff29)))
(br 105 (br 149 (k 4 6 0xcd3f4c516f150ab24d736696f33) (br 161 (k 5 9 0xab45cb725e5bd1c29d8b8b96ea38e135c8997ccca3959978a750677151216b88f6693ec5) (br 173 (k 5 9 0x5bdac53cbc5398e29c93315154fa5e29d564ccf73b) (k 7 15 0x13751d4f2ae0bf94d5cfda78c51565395e63b6733bf8a3a9cc59ba2b3b1568b96e8ae2ca3a5ea7863b14bf4a4b6b0ea7456777b22e3da5e31caf27a94a8ea725ec54567624c7b5bdcc4dca7948fd628d729e2a28e9da92aab3575564b9aff2f99dac24c9f2557528ed6a383ddce5e18a8adfd471874bd4ea3dcc29cc54553e3dcde7763)))) (br 138 (k 6 9 0x22c6f16b53aad33117835dc51a7a90b0c52ed64aeeeb70d652e8250d4e50ca7ae963297774ee672f) (br 148 (k 7 14 0xc34ec4ed265ba2ecd0b1adf555751d99cbca0986a7cf446917668b198aa8d051797cac6185e91a9e9e52f182cd25e8ba8d262acc314666a4cae08966a4cc21c24ca2e931ecc78de8baac5989e9fa2ec32ba8ecbcb73589da4cb0c5cc34bcea13353e768ba5e934d451a6ac32dd8b4b) (br 98 (k 5 8 0x6b28d21099518d690d94474c3a1a2e978a2a4d359dcf43ca6a2acc35199a9e849d8d3b4765f33) (k 7 15 0x3f451d5d2f22e9aa5e6196ec3d0c30d799da5f632f22ac51a8456956518f250a4e7a24d915d44d52d3db2aa24bd3b2acc319a9330963107792cc9f98e59eec5591baf1465ba9697e8c568de329237353c5593d4bd6ea7358ab61c38966933a9174ecab30d871469799a3c92f336c6388794bccd59a4d1219a51a4cff33))))))))
(br 111 (br 103 (k 6 12 0x133485451569ba862b4c91749598a6c55ae62f9454de9695a763053639c744a8fd4a56a4c9822a5295e937105acafaab4a55ac31734de66554a1a5a56af12956942e1) (k 7 13 0x14551c66a5f33102a3d6c4f63aa2d2ca29fb2b1c28e94b5a56118266d1456bf6864c6b656d8b0ae3991e639bc478b563a5256a0c474e119473b08bd2d58f7319a2b4cd6b86b4c4d7164956a63aab1295e96ad399a4c34cab92969906a5cccd7daf16bf821dc257d2eb662d330e65cb4d5b9d8c12b499266c92f65617a56b851d07326d924c93eb94ec469265eb5e86bb)) (br 153 (br 103 (k 5 9 0x28a9da3b4b16b5f51151dd49b8e63397650d3751d642aefe674a2dad7f9ba873d4bcaca6321) (k 7 13 0xa952ccd4bc3c90e668c32ad464458e27d3f6994b3355e1a651a1e5e3f4cd4f642c51a65589f1bcd330c66a5e6998eab2784f1bd1d4ec6695262b4f764692b4dc43b4c9791eab30ea613c279bc8f4bc4c95250b4c6713e8b5ba9c0f2438e2909bc5fb78a31c5214f8b99e48d13e90b4c334beab20e7e474876ec714865e93033521d79bc37e4ede334a3486be34d5f9f93d5fd43979214ad5ebb)) (k 7 14 0xa2a427ecf457d1cc525f291265d8ab6793f19f2d08367cded62edaa1fb2912667cb521c48b2a8ea8cdcbb4a541b0aea25b2997d2c9f9215bd656292f9e95360c5cb4ca35d827a8c672bd3f2ed9f3b2f669866ca5374be962eca733d479085ba9c9327abb33c7ea8b299fd0ca5a0a1768f53caf15ecfa2a5b2b))))))))
(br 149
(br 129
(br 103
(br 98 (k 4 8 0x12f212b5284d712a1c3292ad464ce7a97c3cc9) (k 7 15 0x152ac89a2ea9a96b0d4525ad72528ab84a291543d2d7088ab5481515ae5f4bd8488f2ae3aa10af4256a609922dd0f475092bcd750d24a08af2ad45879453865235e2a264d9286128ecf44f4b3cbcdf848a723709a7882a5b1b1870f7090f4a55e22a88a12d532a70b0284ca5aead0579866bd843ea5a9e97b4503fa6a812ad5a9e96a5eca61e88a3a37e3731))
(br 111
(br 83 (k 5 8 0x14f27a94a9e57cbc64a8294a1c5ccd343d1c335564794921f3da2a530b) (br 133 (k 7 15 0x28a55cf455c546bca4a2972b08b0a1d5648e5289172558a1408d79486c35c895c84719d5635d4542652251ae2f19225d56212b94a443aad123908f2ad2a3c99a9790c5c8adb78c9b093d949344bccd4f6ae5168ec39ae570cd5c9424a842a12b958529449843352d5c9454a67a75) (k 6 15 0x2a2c094798c8c91a5f0946d1d147438b94dd299198625e438ceb592e7f55894c8c25ea6e7d1b9baae4bad6ab26a70b0cae4bc87151699c3231934730cc31513d5862a989d533)))
(br 107 (br 97 (k 6 11 0x5d53d5654b27a56a624f58a7912d43c87a7e4f9e9152bf0f505234b52aa587f29d4643a5c2e4fe539126ca6305) (k 7 15 0x99c544153d475475dd4eaf93d2b4a109bc3d095151d5091a52c15b2415575d89ec3d8ab729e2554931457cf5a6314ad468a0d64872bea0cf5424dd092135715ea715a5c94a5e9ab4f8293329e5a2b295142a495a5cc141e55a5c98acd2b258559a0a673d87c2c4fed6889373569e53c889b3374fe124e68323)) (br 135 (br 83 (k 6 12 0x15cb58c518a27d39294df7ec366c5f5454dd878f186529c2acb66a7ac6579bcb189523c9961936b72b2a795e4a5c263c57668acb0d6f0b149296627099a61cbe4a55f2f) (k 7 15 0x11e5792e9bb0d2f15938475619322ac6f30e9f154ccab89eb0c9b5642bf055cd3ca54b850a7a53d1297cdc6765d8725d5e33447b0d6e13d9babc9ea5ceb0b0af3b8af4be6e1bd5f4beae28a70a54cd4f52f5b888b0c9b2bc30f073112b4f4bb143f52a62a7a2dc9723d619892f0995098ab72b5c2d9)) (br 95 (k 6 9 0x84cdcb7ab69bb644dd5761c544451dbbaaeb5a9c919b253d3c4251b948c194f0953e2a4251d6ccbc378a53550ebb) (br 83 (k 6 11 0x1834a4990a19ba521bda6e13244fd7fbbac64d98611bc386e4dcfe2b4c503c7fbb9cc284adbb97ca09a664a6f632625e9925095a5aa1e5eb7) (k 7 14 0x4cc4252aa5a7a66b146688719aaf15a64972c33fc2c6190930e0ad909ed8d4984aee5a94d4753d216ad6c8849167f8a89b99291c24b5628e1294cd17d7642559335152ecb543856a2a9ea5298844aace13258a5dc2488a3a55a4684a6428444d561662a8e8ad3c94ad41559b9667f1d61694d055f2f)))))))
(br 141
(br 111 (k 6 11 0x11751c9992230d372ad2f36cff15064ae62a7508ed7d5399a8ea718670a12424975694245d3f98b3c1bc631a6878b99ebb) (k 7 15 0x628dc4b262a4896912125397d9f13153a6ebba6c265434cd6e9baaee12debb97faf84858aa4e5d294b890b166e2b35f4dd4ec328e8a94e51d375fa5e0ae15c7f2d56e2dec32decd4bb1455e525fa4c6187f15cc35b8c35fb649b87f5bcce1e43d5720a8ac7487a2ae10709f58ab0a92988ba8ec259edb1434da12708c561c5c18a7312c571bc558de9b24d4e29e5e4bca73656e5fb4cbb))
(br 133
(br 98
(br 103
(k 6 8 0x51cdc57a6e971114a52157a12b532435cc3384ca60521304e1949214d490c44c92dd562bcc3385030f)
(br 107
(br 105 (k 6 11 0x1f4cd1414867aa69117e99aab1565094e5da1c47a1e509763795e8d0fa25f212851155a4c47a1ebd) (br 93 (k 2 2 0x4bd23) (k 6 15 0x48c13555903615bcb94dd0a36d2f5484c87349a46ab2359a6085ca4cc319a2acc12e48d2852a6ddb461a47bb06c299866d93d2f0f156a78db5d4d93053d3361f33090ccd23558e14696eaf)))
(br 139 (k 5 8 0x3f5476f4543855e5bccc25f5564d5c22ab94b99a3255ed319a53e529ea2b0f) (br 135 (br 91 (k 5 11 0x56c24bba9e9726c4aa7ac30289cc4f23439a5d32504713cb34d92d4b9a6691986af) (br 87 (k 4 6 0x334a326e4baac8d384c9) (br 71 (k 4 5 0x17753c9b29e6068ac3182e1) (br 59 (k 4 8 0x8113b5dd4f5c8e6102ab12cdb6693697) (k 7 15 0x1027310261a4c1cc6d2babe51a6c5b25e0e290a2240b0c40b34b3a9e9bae451a6cae17ab91473741855ae4b6264bd1569b8991c54da2a7666936255736d39a5c53d868499a384c32055f5399c708a7ae49b0db4f6da58c4328cab27b0d2e6f))))) (k 5 8 0x55c43a9a9e99aaf0848974de82ab38491add5f2f)))))
(br 92
(br 91
(br 63 (k 7 15 0x29f332bc4bb4c504a1828a0c14abaca7a1864f908b350d9a1f48f2cd430b8619647d2848f2cd43040c1559487034fc19b70f1325597a5e5494f6525666f3f51c515434fd492be122be82ac894a2ad3524afa7cbc292288da992cda69995ed7) (k 5 9 0xa2549226494241c3c23d324292a5092245d52d325e9f827d3e1e97))
(br 111
(br 93 (k 4 10 0x4c92a5791e54b4cb5284294a969942e122ec9) (br 58 (k 6 12 0x552049eb0c96a2aa1d1c276a323eceac8af4aa5e66c5c50a5a9196a872863e8b5479dc284e157986d7) (br 48 (k 4 7 0xab0cb2310e4a99b2d324b512e438ee285ae7f) (br 43 (k 5 10 0x4ad3d5f0a12fa9e53d1f571dc8712e479a74735c1a90e4b8ab3e857a8cdb21d1e2adae89) (br 38 (k 4 6 0xd31952d324b50a123d2e3b9ae7f) (br 33 (k 5 9 0x47a86254b250a5c4be5c30cff470ba668c33fb5c385464a99b17) (k 7 15 0x59b392f2fa865091e9727b8722a9ed1c4d91e77186d70c9b090a8491725d1ea1846136871a8ab48d2d6ba24252592852e3b9ae4249b448944788f51cb22adae508bc50943324bd2852e3b9ae0c9b090a849f4350ca96b5d1239)))))))
(br 107 (br 93 (k 5 12 0x11e6f0cc5b049b346d4c9665494ad32828b95f2d1a72324296a9ea0a12971c2a1) (k 7 13 0x4789323cab5499a7316c30e1e91861144712060a96861c3ec6015a65498299b0f49a5c499665ed861b69330c8f126348ea508f65eace1e0cd25d270fb19fc4d5294852d4c887a66d60ff0f4852da08ab2cc9721c7f132a49fa93126918babd848770ae9321e2ed306da4ccd8789321c8f6990f55ccc25521335562245b23e0a4154219aab30242ade66a65a64b8990cd4cb4cfeaf)) (br 135 (br 87 (k 5 9 0x73478b2599dc1b8d32bcdc5e4a13ac5c97055a3cee59a6e7f) (k 7 15 0x1321cca3478b5265095997753c7d0309f507672cea7d0cc9acc5e946a149a5c265a120d265092f1469353d1e37c5c5992f36d1f37126598732acb24d84334c9328c7326d1e770ae3b86e698e6750a34be6e1cc9b3b9232d655e3d5704d9438fb3b6e47a9e57093264a12cece179bcb1b6e9dcbc2fad647a9e30c9b25ea6a8650d8cd592b4fb3e9cb09823051e3056650ddc61966c9cdd2e7f)) (k 6 10 0x14d25c8aa9a66a7ab30d358e9e9fa825ad54479264bd4323d7627a9699aa6de5af11e50aec47a255f17)))))
(br 86
(br 176
(k 7 14 0x9ca049faac578a32ae669fcdc4cc6328cc32b876454924253d4bc9528ce1335562dcd929c6c9424196eab398a8cd5414850919b3d40870e8466b0259a9e84adc3eaaa59a0e522a490dbd15335ab0f2ae518af28ec625cb72bc4ba24709868ab3caba2aa7878cf45d7705)
(br 182
(k 6 14 0x6684bb64b7b7c3ccf21e679fd3f0973f99e53b7c1fd6725d176f99ea30a1dbca1879462d5bf9925a91a0a30d09334e187b546f915a7a8e8bd4c246974e4cdab9465bca7c54cd87a7f37)
(br 158 (k 6 10 0x334e142470ddc8baaea3d4c70ab29db542ce485af634ed7787a4682ca44cd572ab3fac8e1bba7737) (br 188 (k 6 12 0x9b9aaa9d65295d470b6c70c148299a5d51155d17b7890c3d4f51d3f33d176a8df51d17a9941486523f56b55e6f55) (br 194 (k 6 12 0x97aac5093355daf371c329354a7aee3276f55d339b8685133944541484b1d46fa45d37a99394453343d216a85138484c865355) (br 200 (k 7 14 0x415532b2509c255d336bcdc6bb54a7a82b19c3291867099a30ca8c3d3f29f574ce6e224a8cdd02222389227090290a258d26f51be890d9487a25511c2d96a963594d9a98d729453e82cd38470c25955de5355) (br 206 (k 6 13 0x1114848120ae136433509a8902426227090954d2990a24426a2909c2226222919a6ab32486fa94f0421f4f4ed63a89c290a0a71117a9afa4466e6aa844a4d56d90944565acaea979814a60b49) (br 218 (k 6 11 0x445534a4d527e99cdc4b6a248b4242622709534a6428911744afacc9aa94f0443d0594adea994f4ed779b9c497a0a4bd3f94aa6415594bd3f9b9ab49) (br 224 (k 6 12 0x4bce1414a3334caaeac6b56aa40dbc48509545aa38e644492d1947240b42c6949566a37d20a293412a25138484c86ab29) (k 7 15 0x17d2432954cd519eb39b253cdc604a533509a898133502d092f35c9babe227094f54d2990a242a270a42a6c3e5282a5aa994f4ed779b9c451d17a9afa4e489454d99b9216aa842cac6aa37d54d565d52f4165215e5bebc84a7755133e9b5e6e445ab4917794929beaa6364a79b9aa3549ba0b4f2a73b5dce222b534ed7d3554225e82ca57d54caa9af3735693cd))))))))))
(br 80
(br 158
(br 112 (k 5 11 0x16357cafa2b332ec4255ea0cbc1d557224bb5797a47c5d3f2c69fa2a5db3cb0956df) (k 7 15 0x17633d174ce726fabc872449b6c457b0521141b0a6ea99aa4dd6154cd5ac91743c33e6e69a1f33bb897d8553356c63136b5e5174ccdf25e6fd54c6b4c39b0521a2b5c43ef28ba821929aaadbf3b0a09d4895796e599760cf9cb4a5d9bf6174436d05b0a6fc12a64566f9126e99d0521648a2a0a26ce4fd06fc3cd3b2b8abed842de6f912c74154905264416c3890d49bce57b09))
(br 164
(k 6 9 0x2da96a9a4d4a346d6435ce19b8af29cb7478ca6ab6c424e167a8e5d8a3a46ababcbb6b9372ac6526ab2a2aa6d84c0d161f0520a46afa5ea9b2f)
(br 182
(br 176 (k 6 15 0x2229cb6d592aeaca9b054842ee8a87965504bb1b612ac92f9ca9a426429ab6490a9aaca7288a6a890bd84ab28893b4fe438d2c6ab8bd84ab288a6ba10af685ae70a1315) (k 5 12 0x364fd2f5aeaca1270dbc519a691cdc50532c49fa9cd14c9a2f53222d5))
(br 188
(k 6 10 0x20b454d44168a888a34166a90bf4bd28282d346aa6aaba22625110f46dbe8d7425114d5217e911a68acd153b9697b55)
(br 194
(br 150 (k 1 1 0x121) (k 5 15 0x485415143428ad3e72ac9c284a22a0a42a2df4b0a8a70d349cacea2a42fd1465060abd))
(br 200 (k 6 13 0xaa3f4bd5f4fa34887415364897d3f4bd52d3c7e9534b4d56bd8c456faa68d996d64e1115be97b09) (br 206 (k 5 10 0x6868a9dce56922ae142484c4484c84a2a221f6fa41482ce535445217e9054857a515593869b61) (br 212 (k 6 14 0x4168a88a82c6a6a90bf482df4414fabd534416fa7e8e1a6a548a9b2651aa888b29374462a7dbe8a325470b6ca0c15217e8915653b3869a445219690528d7b55) (br 224 (k 6 11 0xfd22abd5f54d19425ba1448bd2694f5dd3b25b4538509c694f58d3b28d0548559b2882aae2a20a3c946fd4b5b355) (br 230 (k 5 11 0x18d4556526a8a9fb7d2f54d07d1a581244a5a785ec55414b5c254e76a2a1355) (br 170 (k 6 12 0x9ab5511111d0b1a2b3394d521b287d4462a36df4385b6b38b1d05394d60a90bf434922aca762fb15505c34d272c0a2290cb4829459093670946bd) (k 6 15 0x11522a70d357d424fd0a2b4b05445394858d4d5fa8a94141535be9055e9f47ea6a8a9055ea9a4d1b265))))))))))))
(br 158
(br 68
(br 144 (k 3 5 0x43c91a5acd33cc9) (k 6 15 0x5e99b2d195553246995687a0a64d84a899a4c9aa5e992510cf5991e710d3b08bcabca735cbb5292a2ed326a99a64a046b99aa8a1238e44b1a7666a8a948a584a4445cdf69a5a91854b3e0ae1))
(br 56
(k 6 13 0x11d9a709aa54993550cd354c13248f9d19233cdf23de4679bf4316e67acc4395e619c28f212a09091fc30ccd538feaf23e1e1bc8723c4273acb8be47aaaaf24e2e334d31fc935b9093859e4a5be7d)
(br 50
(k 6 13 0x42522a93846b9becd0c333487264e1539465d966c132549141549c23f541489aa668a29ae66c3cab48d82424b730d927d)
(br 38
(k 6 12 0x64af4850c2709024190a3851ea90e153926a526e94a8abca44415c264a82908a9244c14b541414c9bc905504c920884cdd632ad291c2d5c88a50a270aa4c121261b26c295)
(br 32
(br 62 (br 103 (k 3 5 0xab4b541414c9) (k 6 15 0xd354c9750cb330c1e88152a820737c1452d3258240922708cda09d49b9029489435481538e48795e6b9be431c248551204e15395c1e4c94154e61091549c2609927f)) (k 5 8 0xbb304679bf4328a70a128f0971fe1e5b99eb30bb528b736cab25d9a4ccbb6a982d7))
(br 26 (k 6 12 0x384c9305212b254ec635c8f2ceda84e4434dc2a0a4228f53212b6cdcd54a7227d03eabcbb23cb78ba7e4ed45424cd878a92ed9e1934554d296fde435d82426a270a8349) (br 20 (br 62 (br 96 (k 3 5 0x64d14e14ec979af63) (k 6 15 0x2723ad85524a9aa29d4a668cdc8a04bd2c2348a9214bd648953350261133b092d4cd327ed04515332119ee1)) (k 5 7 0x1c2385aa6498247132529c23855260b5ca29c2aca128f)) (br 14 (k 5 11 0x24541484c1334e10a9334d52fa6aa0a9530a82326421927d609c3612b29d9c2848d5305af49) (br 164 (k 4 6 0x13b424e128270de497a8eb31c26a982d7) (br 188 (k 6 10 0x244e112270b34829c2a0922a912ec132440b22909c248d8242491204c12559248682243454de5a1328ad85913860a7d) (k 7 13 0x1094dd9d23c1a52dc6936acaee84b5c84acc355293a8ae1c33728f534a4fe35553499f42059a20a3c9845da054a70861504e15490f50447c1582648309823350228c3c409c2548c23c8a2d310f3f6c699d042f4c2a0982288a925502c9102a09c3053e8c90da2e99b652ca41acc2cda687a0a64e74648a22a4fe1c886205212b8c24159e4e4cd499f42361)))))))))))
(br 74 (br 176 (k 6 13 0x1210814854a619c2369ab7d141979ae6f929485454561e55b344a54166d34549b2fd324a6882a836d28ababf57d529aa6099349) (br 182 (k 6 14 0x20a96dbc84af26bcdc67a6f5351488b5430d09384fd2d4c9336decc905625753f539484e1a294d3f5119b993a9951515094148797711385ab55) (br 188 (k 5 9 0x28a70a12db22270a13595d5051216aaeabe9454ee5a364b57e8a1b5575669414469b55) (br 194 (k 6 12 0x564fd62551445411214a5c2d0a825f5a145623a932a5299a455c2bb9aeaca139114a4ca5aa69fa669214a5116a9b2649c4889faa699a96a24416fa305faa6a5b49) (k 7 14 0xa699a7eb84c924264a049ca9a7e9934144446a5a48529245116a921544bb669095a9b26496425d6f2edaa545524b54a544614559a649c49492d3f6a2d08fd53509888fd70a24416fa5d5057e8c13569a35d515050596d24456b2b18609ab4d3f69e708df12252d3c4894a294d9cab5ca0b2acd20a8ab8470ddc5357d88a8270a2b59aa8e13f61391))))) (k 5 12 0x14d146a8cb4708e2888ba7ea5aa53549115e9d92d61b2488922b520abd)))))))
(br 135
(br 103
(br 106
(k 7 15 0x30ce10a5a44a32d49e1e9795492e8aab4384a925d5a89084aa4974555b61135455216ba8a4b515708e1b0a844a5b74b899a8c4ad6494c152f54897146bd2ab2d2ab6db796d2834d2f6973107da093299a2ea2a765793528699932a583cd3792a9455873d)
(br 148
(k 7 15 0x954c45856b36d754bd8aa4df4a4a9655caf30c9a966cecc5772965fa43094eeaa276b1a63572ce9094eca4258129699a83315260a8aab4386ee152d73154913648a4cbfb198611aa0ab4a890295364a091ac52d662a2d346b94137e7612228e4541484d9282c58487d26a4da24a0a44d9254c598a8b3d2666b85fdad8630d0932892bd)
(br 85
(br 162
(k 5 12 0x15b546c21aaea4cdb498a433d2352d2621b48d62d34c1)
(br 190
(k 5 9 0xc51215695262b8470abc2428510ac0a969125d5a54b5c628c54155a2b4a93167b09)
(br 155
(k 5 9 0x5498ac316699b5c146ad5366a8aa4296b849aa0a4be7b09)
(br 204
(k 6 10 0x4d521565412b2242ad70a135515a5d6ab3127698a352d2666f98684a633d0c34c69a35cdf25d155693135caf4267b61)
(br 211 (k 6 14 0x12d5d51158682b594e8b8a399b5c24dae9b2664d505456c26fb84a6ab21392d408ad4b54d88b0c368b08924c98b3d3e9354155b09) (br 218 (k 5 10 0xc552531234445156b8d729cdf45d86848b7cd509484df70ab46ba1298cf4a1a232d) (br 176 (br 70 (k 2 3 0x82b5ce1) (br 86 (k 5 15 0xa31369d8aa3e98670a1285267b721270e4d8116e4dd2cdf25d15) (k 4 7 0x31531134324c13ea7e26cf4709af4d))) (br 158 (k 4 7 0x131143a0a668bb5d092b2c3) (br 150 (k 4 6 0x143282a1a6731554cdabf49) (k 7 15 0xac9c284aef5518264c60d8ca345cdf25d15568c31e8ad55456cc49b6d0829955a1ea6221290a0a8aab49226e74416624bd314cd4baa86292a3a8b692102ad18a4926e341af35425054552156551b68a1db58da4909aa9b46b9c28d))))))))))
(br 155
(br 64 (k 5 10 0xb525aa10d75195e9d88537d616190699ab4b6aa29aaaebfa9a97cf461a66c5) (k 7 14 0x514e10d756a0a4ba8c56946709368309926c8356a924858a9eb0ca8ccc5cd4612c9126d3b848a32cd336b8a92b3514d4518f2c56193330c83709946b9c235d9b4da7629d8622c9b28c832966fa9aabad6c34ccae1f2124d8ad414975189b4184d932ad5253d31586546660f2a316699b5c5698ac31619e97b0918641b84ca2d12e22fc31178361ae65ed51998ec6b9662ce924d50951521628d72be7a49))
(br 64 (br 183 (k 5 8 0x4f44d505568c0b5a269f48db6831a42d74ec99c24acb0e7b61) (br 190 (k 3 5 0x3855b61212a2cf4c5) (br 204 (k 5 10 0x143313153d098b0cd738505a68dfc689ad958d546da64da552e7b61) (br 211 (k 5 8 0xa0ad699b5c90a7ac31ae97c24e111a41521a6a5a4be7b45) (br 218 (k 4 6 0x8d1746d26aad0854c6c297cf52d) (k 6 15 0x96cc4468fa9ab153d0549bea5cc541425114d5056f55a2ef314ec5492ed7106c320ae1a686fa976536551b68555529fe959325ca2d2e7b61)))))) (k 3 4 0xb0a8490b14aca5f3d))))))
(br 111
(br 83 (k 5 10 0x2cca196694a66ab66c15e7a99e0c2ccd34cd578f09892e56afb3d4a5575f15694a2b2f) (k 7 15 0x9ba9ac2a52b0ae49dcf43847126d725095a5be92b085246a5174234dbe522e4236aab0ca70622eab0ceafb6eb6276a2a6290ca67a8905f4ed4fabace3b8ce9b9ae29e9d9c35711d871dc6718637a5f3759cd78a9fc6ba2f33))
(br 109
(br 138 (k 5 6 0xb73853b1724ee526a87095cabdbe6ec31aeac9c333) (br 108 (k 6 11 0xa13143156eb38ce2beae4ba3c315095b8a526d2e5f95eab2662bd33988b7618af9da12d51313853b568e1a69314ee7b291734cdc227a575bd33619832de972fe7737) (br 98 (k 7 15 0x7718737187571232b8b6338ee479861fa9e95aa949833aac8d669824247d30c8d26546d70a1235ae7f08d21467998ae1788d284fe5aadc4089ed144196f294df2e0dac31570935f0608130c99b2a7b6d6ec6193cb7b78206da0db5c40b0d2697) (k 7 15 0x66d8cb355932708cd6ee9a6cc7fc1b5d8f06f1e4a9335ae5797e4b8cd1fa548569be6a971532f23cbf498bf1862b52697267370f25799ad72b8cd2e53d308a696b3119a3eae484cf4ea2fc97172d73fca4b7))))
(br 107
(br 98
(br 97 (k 5 8 0x22aa59e45496e5c83e9cca9558ab4ba54919565b44f4ba8c429165c94628d2e48d5721) (br 94 (k 3 4 0x9e9e52f24721) (br 91 (k 5 8 0x8524c6725e909cc7f0f237a2caf1324c4f23291acd) (br 112 (k 3 4 0x12352c91cbd21) (br 73 (k 5 9 0x539747d334ad1466c952428994b9314459a08a46a9b312048aa84f24be42ab) (k 7 15 0x13d0699bca3c7afa8893329e6a1b47d08f9994ecd1e44c8fa17a8ed60cd99acf6b28eee32eadd044ba9c9aa230997aac10d8358caf25ca355cec888d34cca319b11558ab40c5c4b98328b5b55c8c455114d556918de8d))))))
(br 108 (k 7 15 0x2541e56e54a840f2a11f56e295868f04ca54919ea62268b2255523294b2af3d4bd054849eb1a1b69a4153d4d5fa46d85422544493246ade7924497569613f48d134652a43f48db0a84b792e54cc43c92eadccaac82a22416d69d9095ae5e34e2e2553d61cdc0f3554553556955a69faa493b425179e93d1c66329) (br 138 (k 7 12 0x175524af56c618da30e929306fb596e8bccc284ad4f62e22e9e998e16195c48cb7a78938b9865253d999844b4bd335855857230d23a49174ce7a750ad2862e61a7a142ab355299d8b6ab53d6565ea716e318de3a9c25e91a3d9264dd299da467f) (br 153 (k 6 11 0x9528cc3334c18cd28ed6258de4f4d33355657c792aca361a9c45d4e619d430c6f539fc3c99a335bb52d6e12a5199b7919a715362e1e58693) (k 7 13 0x25e8b9876f0ab8493245a2e3dd6c3992e668bd2b49acf53225ccda4a4c51a466187934c3c932a9335265725e8b9865d49ea5f49264cd49984328f246a0a265267518630d26335759196e7f097d8c9328cc3568fd534bd26acd2be624be924a46692eab1564b952c30d3559412a5863570f3b0fdb79433368a96c5c63d49a0a2f2f9e9490d32a4974acf52112e46a8ea2a7)))))
(br 91 (k 5 7 0x2e4952eea7a2f33126c4c5457ec64569ea71212bd42424a52be7ad9) (br 95 (k 3 4 0x13b53a4d17) (br 71 (k 5 9 0x5dceeaba6e53a5eab2eea7aae5384697a4c62aaf23) (k 7 15 0xc58be5dab0c5454d955d6c28ccd55abe454df330a17093d486be66909385153345f0af9e98a8a9be5e2428284487d42a949126e7a94a2a4bd8a66aae7627a98942ab2a4c507d8494a66cbd26253311566687d4c55e23cf410aab2be7a99a2aa13162ea7))))))))
(br 111 (k 7 14 0x1a664ae43867aa14a49bd845597ab08915c8ab5095a2d53d28b552b45568a99cc652891924a84c92a5494ad314abf2d44b5092ca8647b2572312a39ccb923c811ed422e52956818929cea947b0956996a870b918b24bd98aec3252a5a8e1509092ad295692d4a470d0662cf) (br 105 (k 6 11 0x2725da96bdb0e1566ca5531156c50da489fab9b79bc284b94c86f28d4a3648a94666ccd565babc55862a555952c79414de3154b27d3ca8a728a8bb314d927a6cc2551456de4a4d9316972f) (k 7 13 0xa71939b956a30455433751e0d532462e4c5126a119e7e89362aac57c8d474b14b508d929e0a8b02a705b79bcafc3abe0a354d422a6a19e8e14495a5cc169654ca39688f53caf91aec1766f1162790e51a3c9bb3c8a98a3999e5196eaf509372eeb7a6ecf57caf9cc7e9363994666abd5733)))))))
(br 155
(br 133
(br 151 (k 7 14 0x1bc4325ef70f02850584a8b73638c74b96fc188493d4c94eb593d8bdcd83879cc2daf63990f5988bc3cb357a0c4f55edba2a4f65aa4a22524aed857313baea833d8795b22f7b28b4fcf85098b615554905363a8a87e1429a828bdcede43eaed30c72d96b5575669c8c96961315492e5a95cc316bab5a2e890c659ab61f43) (br 145 (k 7 14 0x9ec0c57aaa556bf3334c266af57d1229866c255927294d7d33266af5689f4cc99abee613e3196709454d3b06c3b1eadc0cd34ce9f57061a9f5781a6669dfc53eae4f54f69a676b0cd81a6669c4415ab9d5d3eafaff43) (br 139 (k 7 13 0x63a0669ce52d09f8195619ea11755e25a57ccd8e5ac3594dcfabc57d7cbbd3da65dca8dcd5b53ca7dfd4d87cf422a95266b9986a6cf61e30ede438a12b30f818a6aac832de9f57da76715350d563156b4e5a646b34aea72a2ade6c99a0b9c9a9a9cc0c81dbd5e54d8f05) (k 7 14 0x21ccd206832345cc14ab20a9ea84d31564f6eea7ccc819a661a661034ad650515a7eaaedb334abae33d87cb46d887b0d3396c44999a633d0e84b029d896a6ab90ad84953a7a7755182c566840ec2ad5242a697306ae81a1e7e98e96ae60a1534ba0b094ec55e12aea7296b4cc729eaea5b0f2aebfa9ab4a73039e899d3d2d415b729))))
(br 129
(br 138 (k 6 12 0xd52946fa9f2d4a44f9ed3315a4d9b262a7ab7282aa95a5b5099e97227cd362c5d571054f6726a87f1ad5b4ceae88c8c4ba462e60ac30976194ea0a66db) (k 7 15 0x62a5d5312ec31b24f53951d3128c5ba625195256b648921298946c55085195f3d3660b17131263294162e6dc3c28497a3aa22cb31999b3110a6a9e2e3fa232d2724a45e95a4cc859ece4b2c458a34d4110357445b323))
(br 145
(k 5 10 0x1470c5366be88aff3313367d115784fb66bed353c6c8d699cfc2b53d8aa62df)
(br 111
(k 5 10 0xa1a8e98b4c8d1fa69c3cad8c350d5b8b8d71504f6ef158bccc45586999fca7)
(br 109
(k 6 11 0xb7a246195d5b18345512619ad3311655ab62249b4195b39ae651986475414552999b14b593b13229916a32ceba60d3b2ce820c5399476b60e66cf)
(br 151 (k 6 12 0xc1aa74b50ca1a96d32961b34b69dbc51ae6bd862906c728ec659867dcca358cb3a588356c7b698ab2dc892b4cf0ab45d1232b0656ae6d916e679b3512aa5554d5462e60551356baa0c56870f) (br 139 (br 161 (k 6 11 0xcf4fc67a7f5911599c84cd1474b2964a9468b29651956c728a33d461e551366b2a59153664213251b159b0f1063da1eafa7ed30cf3661f05) (br 157 (k 5 10 0xd918a61dbc6b6fd5b51c8784f43caf69aa661a9c30270b4ed65562261c5420d4661aa6cf) (br 165 (k 6 11 0x1615345854ab5a9a37a8e27afd3855194a244a9125493d6097a28cc3568a350b3c8aa421c2a8ce4c13f42a4a5596da84d854d9e8a356b645acab99aa65198627d3f2bda6c5) (br 173 (k 6 12 0x254a354d6b0cd4555e618a0a22c54554663aac31ebe9f99e6513e679e4316be67a0c66a34ac9619e99b0f) (br 153 (k 7 15 0x5b9365499ac386e278a967895484cd4555e315462358eab0acd96c22de7a9885bcf5214c5b2262a73a9214488b254af28d8a254a34862a255212dce167a84546ceac97b5445b9aa52bf67a66c3c3594ed79365b9065bd7f09b62ebc434f8c72bebe27c88a1cb79f8669464daac8aade1ed3) (k 4 8 0x14f5398aaf61d7f57c1ac732bd4f3f)))))) (k 7 15 0x326b35cf1ec18b1ca6d6cf1662cd9eb7b0c418a75994672d833064b8ff7b29d8f252b36187f29cf6146c30ed7b24294956b367cec33e765bd6c338f6d314e4555637915544d96196e484a360d9b18a56b0c8ab078726490d055d5acacced9f430a352d591152b52a51a9666af69faaed6187a715d77c19775ad6e4448aa3b832b245a96bddad9f33))))))))
(br 129
(k 6 12 0x102a28c5365a633cbb82c5c8ba665dcb433c6199eb7c5d021b31730cdb47a5b0f20a8790540c7455d766cc8c4ccdb27ec345e1e4ba3a848df91a0b2912e6994282a8296976b9)
(br 145
(k 6 11 0x50d1e56aecd3365292524a4d5b9ab6bfccc999336392f9e9aa4f4ae97a66dacc5296b3a12a098757949214a4c36cc3c94b6c27b0f42505948b92a4bd2b576df)
(br 111
(k 5 11 0xd31a6bb4a453d6749ab66982b62e9d96661a4e66a18fe2773d0cdafccd4f0f)
(br 109
(br 103 (k 4 11 0xab25d525196ec523491254a1266ad) (br 98 (k 5 8 0x504a330d4f5cc5058394aa34b0831d4b72351684d6c88a3b33) (br 148 (k 5 15 0xc7aceab89d9be9e9fa5e93126b390ca7a5e570de3ca833356ca0984ada665b9ac3c9d47f) (k 2 3 0x1414451d))))
(br 151 (k 6 13 0x2e73f4e5459eaa2b7aaaa0a76d32b667c14948a745eb645e7a4f4cf354b94a56bb98ad14e8ba0a316833d5449eb3c29d0945d5663b66861b3091bd6b506970f) (br 153 (k 7 14 0x31459254b927aa692aa108ddc895d297259c24d8f732e54254d29c88d92ef0e4a4a3b149368cbb2d767aa93d3354d50e82d315bbc8e25669a88cb46392d45d1d0cf96a2e8e90ab7d9c398c242a3b754a86aa4ca2a52cf212ab156c35193b2f2584b66a8bfae6b728759a6c5d1d9e85296eb5ca6962b53b2ac5c95a931d47f16ec50a52ccd549a259b0f) (br 135 (br 165 (k 5 9 0x1955e53b53c24d5b5babe60e76425416784999e8b13c5bacd3f61ca51d) (br 105 (k 4 6 0x29e76ab276930ab628ab1cdb294c5cb7) (br 173 (k 5 10 0x27a498d56795f28ccf9da9c4996e8b13f5156f6299e2ad6f6ca531753d09) (k 6 15 0x67d04b19bc8b655875ac9eab296a0ac332717066d75795ae526a917639737319e949b3bb253af105336524859e6ce8c628ab6ca534f13b27ea2c5d1d4b67aa89211436151441b559e2ac9eb1db343)))) (k 5 9 0x414558c5639724f45caecd915f50556c54a6a6d356c51d29afa7ebdb0e82a8343))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, false), (143, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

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
    ClosedState 115 238 (0x810040020000000000000000000000000, 0x2012ffa4000000000000000000000000000) ∧
    ClosedState 115 238 (0x100030040000000000000000000000000000, 0x10ffa4024104104000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 98
(br 92
(br 90 (k 6 13 0x10e37a1621cf69726ca313610d0b4b8feab07d12eab438ba9323628c931fc731867edb24a1268bcfc8baed6b8e88e9769a990ba85a9a6d9fa3eb1c23a95558ea5193645942af) (br 105 (k 7 15 0xfd0e4b98f2f03f4398e3dcfc4861699a7e6f07d438f60ec7d919fd0f06f26c7b19c774a88ca5499669463f842b349528d2e1343ea2e92cfc9890250bf50eab1029092a2421c67aae8f54d10218a42474e25d0a238902429f5329309b2e9414c44ba8471438a11fca925d461123ea5d4b43e42bd0a397a7e1f4be338a3378a33ba1e0c229a1c631bc931f41f50e51aacfe284892ac9b28d5ec9) (br 100 (k 7 11 0x45c4da1c9517443e5e1064246d812568dbf53f4391d4954d4aa5c174954253e1850ebb0a122436a7d0e10ea122497278852a2c0a42891d4ba13d36af36c1c50a0f437a145d1d46d438714b9124a93ea3) (br 85 (k 7 13 0x2168d89990e445192681ae6a124a40e3a85df4a996681a664bd2b4953346e976914b46d03b7897d2d3b40cae3fab685d7c2bd4b40d1b3189a4f531484957e903256d72326290a7a28eb699c3c878bd5bd0b92851bf44d574cd2f6662ae3dabc9740e2e4cc641f6da26abaa68639e97b41) (br 80 (br 126 (k 3 6 0x9f21c93484a310ebd) (k 6 15 0x117232879522d2ca8fa6221c25d3293262db384b79e88490b3d51525ce945506fa3d0ea2289f976a38ed754d1174263aae9344a902909b6519b4279461fc30a5d0ebd)) (br 140 (k 5 15 0xdb19b3317a498bd4484f6d6c0a7e5d0b57d1471d2f4cd4c8994bd214094122ce14a8bd2555297) (k 7 13 0x23685acd530fe5e9fa9f93ea340c5994681a56b5a5e9d8a313d264ed2f2dcdb16f2b4ccdf0f09ab59fa2643ea6aae8a24ca1292da4b59767edf49ead626977414b8fd28c265092ea5e134bb4394666a5ccb23)))))))
(br 99
(br 102 (k 6 11 0x892cc9f16e6d88d4f95a2dc9b1bca32b533231e4469b65696e4c8f31916e4b93e5195e539670f266538fa8492e54d3315b2328d3226c8d45cad4c4f2132abccd02ab) (br 87 (k 5 9 0x90946a1142b71ec27242a7d465ba34b534c7e83f902a1358a11f4c123546ab) (br 112 (k 7 14 0x44aba268da5ea3b1916629cb38ca342de3fa169724ca35997a4d82f8fa8e90a5ea5c9326d6f2304baf4f26d8935190b47d1d4654ea114b4ce4284a1636c9f28d4b8d849a353d2f6324663a1fd2f2969eab6db28e46ab0de559424cd464852f5e8a36094f0f) (br 107 (k 6 13 0x8b1ec7f25ca31469f0435bd5b4cc48e5f0b3c95348db643d334fc2f4bc9f5189727c469123793e8135aac284ab908a11ec7f22c97264ad3c8ba35af45093e4095ac1126bb) (k 7 15 0xd911a499e4db0ab24cf224c9f43d1f48db73b17a27a8c2ce1e28e464dd1a1aca3559a614edb2dd6a2468baa6499a62ec84db28d3648cd32f89b3487d54d3b34ce71d07a1589f278c25d891a6e97132ab1563d9265eb4cb53e899c3cb534cbe1764bc8449b6ca34d8932dc5196edb34ce709)))))
(br 141
(br 112 (k 6 13 0x574cd599365e95b1910319c33a8d9e3faac5595b0f0fe5597aa107f55942b7133559429f28e8c94f65d3f9b89922d0953e1e06f814fef251c98a8f0fb7a4685a3e97) (br 102 (k 4 8 0x4c96f192632343c790be56d334f93387aacd3) (br 132 (k 7 15 0x2736547ca93642f6cabaadaa2abb6115baea8a56e146c933552c23651fa5aea6d8c4266daaa842952c943cd3b098426a8eaa495649654b9a671091af4b52b4b74395616a872dcab28d362b4e6a11b22f6ca3263e3f4ad99cc4324a17e9455e9355693f515358e8a0bf4ad474962b4bd475452a8fd264ad474be34cb50abb28ca973e867bf51d2b4e721) (k 7 15 0x13748c4fd2c5d59c8ca54a30d963d03aca3e4ccd947e42a58b50b48d1b47d5b4fd4a8bd51cc44fe9e585315e67614f9193f9b9fcad93c509569f33d0e2dd4f63c9f33d0f2589734cb512553d3f3f89e4f99e872a8ab48d0f34cbe16aa130531348b733c3fa962799e873992316a8bc856719e879b233d0fa3d2c3090260a629528d371d))))
(br 85
(br 153 (br 102 (k 5 9 0x690fa46b044e54e6b96e9926a9ea429ca62556ea810a34f95e4aaa48ca4695a2e79) (k 7 15 0x152444fab096728d3d52c5f4be8a48d115841fcc254a0745aca4255d3fa7abc3c92a438519145f57cc4aca5e263174bd214967a22e90a4b3d3691743c22c85fa28ca95e8792655b0910f17c671b44aaa5a643ca93997d4d523445462552128d5ed721e819214f42521c793f88733c9f5184d2355ee1)) (br 133 (k 5 11 0x1373f4e691abc70a76669faa315e8b94649cfc14288d155d55c97c84fd6b94e4859ad3) (br 173 (k 6 11 0x19e9fa8c338ee4393f4b111325463073f9daa65bd87117aa8c74b91abc97897c2541574b55193b5157d5be470f2126684967e97a475319b2b52d5e2bc5f43dae4bd2b3354ed3) (br 178 (k 7 13 0x971fd7312b87a6e9f94b8ba8cb30d75dcaf45e56d310f4de964dd7b51a7eb9b6c90a124fe3aa5a3234ca32ea60abccf8b8d72bccf95d4c9b8a32bd3f8ea328bcec669ae29f8b24d45878a3b788793e972dea3a5909474cd35d0f6991760c7edbc5199a7f57c8c426464c62e28b3f45e3a2be322be5703) (br 158 (k 7 13 0x16f53caf31f3f0fe57cdd2f121698cd4c54587a7e43eaf2b1453f52169dac9fa1eb5b6c6b8fd61d5e53e1f2313f43f5627d0f55c548bf0628caf4fd0fb789f43cae43d2667d2c2dd9a48d2b70a121fd6f29d363063fcdd4d57c0c57c7353e96578aea8cb328a49c8e1f3b) (k 7 13 0x1176bd2d2b2bd0f40c9b91d26f1743c8ec469652ee6b589fa5e2ce1ea0d2db629b2121266ab31119f172971d95849aa6c194e3fcfcaf55c59c3e7653ca2a7c669467f0430aca3b7b0eaf28a9ca427eb4c9c9fa9dd2ca597dae95249a8ab7c3e464d55d2b52b1315e4a33ec744f94ecd3846da6c8ba5684abe0751))))))
(br 155
(br 43 (k 6 12 0x19a70c8d2b42d5310c9d99a1bcdb256cf27ec6b7a8c1c2a32cc736796e4f8b354c734bd2c574bd4f61214f174bd234adc266c0c9da966d93e5192f81c3c3fa1ed3) (br 50 (k 6 11 0x4b92325cb54399225d3e4851767c2448cd3ad99e1a6635ad3f9e90fa3c742cd234ba06999034ce1ee10814b96e2dd1a3c9a6cd) (br 94 (k 0 0 0x0) (br 36 (k 5 8 0x16f231e49da3ac92d42dcdb8791a5a895649ccd3) (br 29 (k 5 12 0x40c6348cd319251d0352d6e43a761bc876d8a336d5367887b3e66859a673) (br 22 (k 6 14 0x206c933d3b4c45092ee12471d334d31214bc6b3356e318f616f332650e9d9334fe16334876d8c921298a3ab5679a673) (br 15 (k 6 13 0x43c579c333334324b557a67230e15799b0334c2bc7f43d4fa3abe16f4b43d039790f9d9334fe1621db61e4c92d59e42da673) (k 7 12 0x142af22d0f13d4855e4390f7099b330c93849f55d5e33667230c9579324652b43dc266c0c4c99ad31924bca5a669943a762669fb84c98590f2bd4727a9099b330874b19b0342d6e284971bc876d90b4451d4645ad83a587d9da670f679cc284c957a1e3f8e19999a4e4fd55c66cce462bccd8189b335a609770932874ec709930b0af384cd42ede3eab2b723a43b6c46a324ed3387b3ce611))))))))
(br 162
(br 57
(k 6 9 0x17d3f55d19a26542664c6abb41468db2dd2f1910e84851912cf57ad44994b56d334ed9e25cb36d8a124d6f0f10e49a16d3)
(br 43 (k 6 14 0x1211423f946819765b8f246c8c91a429ac64498cd51a0691c3cb52124c99ad3206ab98253976a0893284c129e1e6996a81) (br 36 (k 4 8 0x386322bcbb29d028d11a2248d328f30f2d4d3) (br 29 (k 6 13 0x1328d328de57c649a90216e819bc7f27d2f152819195e9714e468f235d1d0f309384cd32c3cb51025395ed3) (br 22 (k 6 10 0x40952651fa40909384549328191a845d982548fd4091a66c6428c8d334ca2dc814b8812bca950c3c2bd3140ad4468fa35c6926d0933532d3) (br 15 (k 6 9 0x224a913254c647923a70a12a109f549665396f0f2d47e8da4748d8c92e87870a1eaf2a6465aa044249b33532d3) (br 8 (k 6 15 0x4844d9c26693d90a3b0f2b64e4fd44509aab3a9ec8c2a8d29aa428e9c266c640fe34936bd50946599525391a8e99ad32d42bc9f264c12eca91e4a19193d48632304af29e1e5a9a681) (br 1 (k 6 13 0x484549091b51d385423c87f1f5595bd1b231ae9aa4234a3a305c266c6425e127099b0f212b510e3e9365381fd7aa12a4a36b99ad30a11e470a36463f51d236322bca740d3324e1e5a9a681) (k 7 14 0x484549124750917a8eb8542284f2334e14751b232769aa4234a3a305c266c64668cd99871484cd9e921a88d72dd23384cdb78cd1f44d99aa9c5c3c132848d24daf542519665494ed31198ea12b502eb5acad5541284549e43855e5d9175ba36463f49ec7457a35218c85799aa91f46724c53dbe1e69867abd6a81)))))))))
(br 94
(k 0 0 0x0)
(br 169 (br 50 (k 5 9 0xa743c74d7384cd0d7384cd476324756a649a673) (br 43 (k 5 9 0x16e6b99f4b1fc709ae66c0c23a4dad6968c992819cc8ea12669aed3) (br 36 (k 4 6 0x791bc57ad451a1257b245ac8cd3) (br 29 (k 6 11 0x282730e6819fa9716c6f1ae989c2669e457a3a84ad45b9462a4a3578679ce3a2149584b245696b23132d3) (br 22 (k 5 8 0x2844cc8c3f646a0a5c40d5ec92d44cc8d8c9092bd1d5a895ced314251d649cc4da6284932d3) (br 15 (k 6 10 0xcd132a11418ca343f6329715e8ead43f46357936c934c29caf8c919469194b8972a4af91891a06af648af5a93126cd7335a681) (k 7 14 0x13b384cd1b65b932a11418ca3452cfd40e32970a18494b8e8cf57ad4495194ae7644519989118493f8eb242650e468f685926d312e3f952539a614e878ea7652c6f2352325cd36b837a844aad41b4fd5094e54936c923499a06cf57879285c266a048e9ae10ec92353b33d5e7099a484c185ba849ea094f1909984a3a33d5eb50a35790e84a3ac912685b4ce611))))))) (k 6 14 0xcf4ec9f1426093edbb1897a7a57936a753e064991199c3c4ecaf7ea3b190b6a7b31475363e93308739d8c6340d5ec916e4393340d5eb515e8e932d3)))))))))
(br 108
(br 86
(br 107 (k 4 7 0x4f8f62851ac711b2343ca9) (br 99 (k 5 9 0x1394f9324d9224b5494e51152cec2dd225b5513f54a09c691fd37310a391a668d97f09) (br 141 (k 6 13 0x5b926919592dd2314edb24ca5952bdb5523310a198a94a0a624c64a496f626cafc3eda285fb09131a5ace6d94615250ace8fc95214e5315f91a8785fc9646e1) (br 106 (k 6 13 0x13325a99a82a6a929ea4a90abc9d942a0a929ea42a51215792da597654c939f8932bd232961e99cc49fa66575654856d87a06e107f2dd035f92150531496461335b9c3555b61e4951126d6b09) (k 7 15 0x121212b51c29d95ebf1254852343dc24952b4bc9f45c99c8e1255d0f9d94b4cd0f2969d9b66794a469ce6228c45d2d3343c43dc252d3398899294cf84a76731694b4cd0f16e6d99e25c792d5324694a731d8bf43c3c97e5a91a7324cdd3f26e27e99a0687cddc24de7665)))))
(br 146
(br 80
(br 106 (k 5 9 0x15e70a627d0fb7d5346053b5655e9889519475708fa4d1c12a541a2a769887b2d) (br 99 (k 6 10 0xbf29d0b10699a7c0fabf29dc2930c19794690a644d93e7e9265394660a16db09e474af69a82488e126c914291d2449b484cab7) (br 141 (k 6 10 0x5f9d428ca92fdc24d8e136df434e1298922708e11ed34304bbaca9aa4854976bf564a336ef221ca32fcc138473adc752d) (br 57 (k 6 12 0x424d73849092f57e96424d781a67531c2425951d54da9dbc57d6e3aa2e43a76858874cdc24253b4b51d4c9b73713d4753223a9999475708a340db745) (k 7 15 0x10e7ec253b474a59a69996ee11c215248cb53d3f50919e4caf29ec748ea7ae1a289ea3a849fa2fd1d2a5c345be83f68ae1b78fd5f6c2384c14854123a9da1337a999428b0b2dc5faa4fd5787d26cfd8483f7235316abca7b458e8af11657946bf709ae81)))))
(br 50 (k 6 12 0x5496a7d13460cb53d3f45a9a67ec24b70a92d70288c7423a9723a4db4ca74c9521fa9ea3aa95f982e10a94c8d326d6e6099ed7) (br 74 (k 6 9 0x5f9825a8a92d4fd98a6c34cbf6a93e67abc2d5363ea7a699fb090a32a57e9188746c9369b846793ed7) (br 44 (k 4 9 0x1a6579368ead48538442b0491) (br 38 (k 4 10 0x35d1d384fa6aaa49113657952b531cc1) (br 32 (k 5 11 0x2d42056e47496cc41eb855210e4db4ca32a52d2bd32608858dd3f1e56a7d) (br 26 (k 4 7 0x84a3a70de470d245a9aa63cc44c96a89) (k 6 15 0xd51b48ea5ab50b728caf34d0b26d6a4291b2052225cd34b4c92d55263851936598f2e160870a1654a5d411e52d1463ca828895e48a5a28b4d327d1526a912225a63c90a1f57e6491d5a98229))))))))
(br 152
(br 99 (k 5 8 0x2345bb4c972448ea7a27ebe2975f5b8b7bd8b724da62fca32476f4ed3d47dfaa1) (br 106 (k 7 15 0x2bd093094170a2248a542a4bb3252a352d44f4a4cb4c94a96a4114a849c226ca92bc57b852a4d069cb4c91c28d4a96a5912a1e8d24291a448a24895d23490cf5922949b2345d4856a7d0bb2cc48d5f2d3252a4290944857b252225e4aaaaaf26d5271046adca926ef60f47dd287d2949baf9c217e3091699c8d2b21c5fc7c5fc6dfaa1) (br 141 (k 6 12 0xb711a69946a92ec8bafcb525aa6b2452992489645292270a544b51d649c4244d33869a3ea5a2954507c2d7ea3aa1) (br 159 (k 0 0 0x0) (br 162 (k 3 4 0x13315f8ba2273) (br 36 (k 4 9 0xc911a6496a7ecdc5a9936116a469925925471) (br 29 (k 6 13 0x504d32fc145925a92d3f52a2d46a272429fa7d208af2d49b3722e485174cd239bdbc54d84192a52d4e6b0964a5ae6aa8a92d66e2d7324dec2890999cd9271) (k 7 13 0xafa83b50fa3892a29ca5eaccf60c96d9533dacdcafa82aa8712549692db2a96a8a67b59be2ca0911a5a661f485294b5254712866f991a681a8247ccfa5a662669c8ba429fa7d0fd50922549c4a6a5a959b8b4a6a428fa2e4851748e6f6f282af88bd355d3f66f61))))))))
(br 80
(br 176 (k 6 14 0x1574fd33276aca9e2773d56541515c210f396b9575160a283334ed2f4ae131716aa093d9ca0b1f12b8492f82c3c9d9c28fa565554d516129cc6c425459e91b21) (br 158 (k 7 13 0x4ad1d4848791784a767094f4ed1d43d2139cdc43d1f849c26bdbc474e14266e6523a6ba8235e4226f1d47dc223a99a468fb8521506fa42495a125fa3ee135ede8111d32884996424a9820459c9327e995c2528e130521398a52552140d14296be475414256e2dc93698d7515097e91f4cd2f273232731d70b1c24695a3efd709234ad2f4b68a2be42d5) (br 188 (k 6 13 0xf496a8a214c18d91d4258e7d20aa292d1692d63a9631d4635095a5afd1c4b52663aa0a7684994d5171644d796a82849455f4d74264355) (br 194 (k 5 9 0x2fb1b23abecdd4513b8ea5aa2b1c47e3a70a12653541fb2347d1b9ca12536425165b55) (br 200 (k 4 7 0xaab5ce111b48d1f45dfb0933a4dccb1d) (br 206 (k 5 10 0x686468dce5815c4a2c84e14249bafab7aa6385098d90f4251d638a3ab31d424ca515ab49) (k 7 13 0x4752d3ec6c515bd634fd3ed4c474e1424709fb4f3e8859f43edcce7371414258d3f52d23eadab31d3eb1c8da54236a9ab35b47e3a9699496b547ea362ba9dc8d1f46e72141aeb1b23246fd46e8a2368fbf55d535458486b8da84df44e68aa6a364251571159a2c8463b5e5b551234766e4754d4b63625a8ea127d639aa48d1b3552a15d91a3e8dce4b89af2d12da29af21426aba9)))))))
(br 158
(br 74
(k 5 8 0x11f1826497e5da041c62e90a134521e848ce9f4478bcdc2474f5655e26e7645d212fdc2d5)
(br 56
(br 96 (k 2 3 0xaf2cc85) (br 84 (k 2 3 0xb0d151d) (k 5 15 0x4149f425454ed1d28cb30974850263abcfa15e7d6a8ca9921491)))
(br 50 (k 5 13 0xf2459a6b328c9b1c26ba8a408a2b72ec47dc26b840d44895c5378eaa45491291354c91c2c1) (br 38 (k 4 8 0x474d50896996e70a9491112b0a8a6aaa4c1) (br 32 (br 62 (k 5 15 0x5b94653b1caf51443d6e59946579cc5294e813546aa148924448a82b0aa484a3a90b2439992c1) (k 4 8 0x63906829054752d40a94c93546d)) (br 26 (k 5 11 0x1210c25f90a54922608d564de448982649ab490d320d8e4145120cbb409aa489525f99289) (br 20 (k 5 9 0x304bf0c13e921306f223aab375142bcfa429613854a60b1cd5) (k 7 15 0x264d53f4852a45f9fac12766bcb4385330532445d1f2fd02308b72ccbf43cf29090a6099254d84708a260922649ab490439c2d320c97579665d9aa4897e0e6a5214d554992891aa32461b0952294d5244a9325121d))))))))
(br 74 (br 176 (k 3 6 0x139242bea12a69fb55) (br 182 (k 5 11 0x6129e8b29e7d2659528a82a436b2d4c8d050923e87d2517) (k 7 15 0xe142435e5a7ea2496afa7ef049d8d215f2d5f4fda2922205ae48539534fd70a1271282c6a5a84d2488a424897d529ae70a124b693a91214e5c26ba12304914b509a4e74aa9c26ba13910e135efaa69fa35e5a4b69385))) (k 4 12 0x2bc41604a5185610af8eb84d5244bf324b5)))))))
(br 103
(br 141
(br 142 (k 5 8 0xb35e4a9889329492eef255acaa1169ceb5e3271659969bcc9531) (br 112 (k 6 13 0x1121c8ea4c519268da46845a4d3928d7e5ba8499206449be4c4894284a604fdb288ca448526ab45081fd4539946bf928bf56a0aa9026aca8bab6f28f8ad43cfac1) (br 132 (k 6 13 0x99bf4aa8f2b2b1a7d5a97a648e3311215a97e684596359325152c696a268da2a4b724d7aa10bf0e6f21e4ab242b528512ad) (br 152 (k 7 15 0x26c26edfb50964deac25a9e9d937a10ea45d138315a2ad6b8d0a1327022acd57ea76d693779089568aea45aa649765ad943f6b226d4690ccc5697354ca59168fc0ca348aca9997c448db3ab063f71a1126a96afdbc89bb2921999a45485fd95792255a235925544a9123abf4d55a9cc4891f3a91f26d122d4bd2b71a47ef2136bf26b5936eca999f48c8ad5f92a649aa2556a5085324cbf4da6687) (k 4 6 0x217532ca3a912a321e4a956c190f33)))))
(br 106
(br 132 (k 4 7 0x97a42b509f22e0649976bf1214ce630f) (br 112 (k 5 12 0x1054648c97e8b1fc92a2e8c84693250c64ab99aa22ae427eabc4ce6290a330f23303) (br 107 (k 6 12 0x578fe1e606a10bd2a4b7458fe2a60615a7920d7657c645092a4884cacd522856e2855e56c3c9995eab0bb45e96a9a1705) (br 77 (k 4 6 0x5496e8b1fc98aec82942af) (br 87 (k 7 15 0x484fd1fa5dccd5324a8cc0c2ac8d20c6b2cd2a4b43d5f5355355d0c2908eabca3542494fb450235054448359a547da2db45aa0a48525a2d8c4b57d5355d4f47d508a1488a15495b5916654519134fd2ee661fb33a98854d4a92ee573110b5089521d1a5a9573b) (k 4 7 0x20e770f1fd2b54c549fb33))))))
(br 85
(br 86 (k 7 14 0x1334bd174ac8bd4d3712b42d25bbb164850b494e625b84a5a564cd4b42d194bd2b3270f70d6470d3c4652b70aa73b135384fd5197e22f3d3cc243c9822d8fe4ce1e9b2761e49599a721cc6711c5727d46d7) (br 96 (k 4 5 0x8e9f4590b3190a357a0643e3aa1) (br 90 (k 4 7 0x255194ec4a9920f27d25523312ca7ec7509) (k 7 15 0x42a669cc950343cae91b19474444a6cad2d546aac2af28eada1be57a071725b0f26e8289b1d9e92b4bc9994681a9f174251d4466237c25b3d51d2caf40c4f52b33929312351d35caf8caa4968a38e91d1fd0f4d88e9226d1643594685206829f55e0da8ea8612c9))))
(br 155
(br 87 (br 36 (k 4 8 0x8318ca30c92d49a10b2e304c92d50b7e8c673) (k 7 15 0x98e0d3b3f50b18342eaa10931426d67eccd63266b188c60aaa7ed4c20a87ab499212b5304c9aa8164c5faa314251ac6a9a166325e2cc8b0c63d9177b45e96adaa6262fd2429edac64a5a92a1f5599a16731634ed0b41ae6a9896a4b553f6661935502c213f5462d4c12a4c9398b44a946a98c616ba385e25ccc6fd4d3b42ce63b)) (k 7 15 0xa196a4b6360d530831f55a5a8c92fcb72a24cd4b1bcdf26912ad2666fad4e64cd3b52d0f2b89143cc4b794badaa61466fab573146879be81958fd54667090951f5464f8c11fd2f4ad0b46495a670f2fd5a4c90f5492545d1937d0f19542e113d27b0eab8fe6f8b387831a8d871fd0f37ce71d))
(br 162
(br 57 (k 5 13 0x8e8af8ca344da3a84afc8ec145392a43a3244a129da3a57ad45aa64e1232388fac1) (k 7 14 0x17e3c91aa92449925435d2a928fac1050d555e84ad452d7e25b3d25a40d7f251514f5ae3493719548bb24a9eb5c416329ec75095e8a11338c91996a0a87b5ce160979544bb4256a6523a57a1e3ca0a5f8655a8b52353270854dae709947d609095e8ec3c952849c235ce16096a2d5024908ca1ed71a4e14249b54850a0a87b5ce14758223282a1ed7475095e96a57))
(br 169 (br 50 (k 4 8 0x2325f94281b844194282b5c64c251d) (br 43 (k 5 11 0x13355d031525ec1426ce121cdf425465ba84c90a184ad4bf) (br 36 (k 5 12 0x1cd1aad2549915a790d756c145792a82aa4bd2128ead492a324ab2447606bf) (br 29 (k 5 10 0x1ae8e8f260c14bd15a4c9825ea3498a768ea12c909198a762b61237e3ab5206bf) (br 22 (k 5 9 0x1531915a5395260c1448a124aa62c9212b52fc609094756a485920c99eafa7ecce3240d7e73) (k 7 14 0x48cc53b242a0c251d26284a168ea42c90fda5a064ecd7386671908ba5a16386670529647d1781afc9e8ea29c378f253ab4992a490a86321be3e9c26bab4a715ea93060a4ec3e92331123096483f662af15f3b143095a9034ed7e8127a284a98c8a79aead29cc12a60a4ed096489dabc64aa2a0c256a5f83cab4384d756c14a923a84b2457a7684a3ab52fce61f)))))) (k 5 10 0x425035fa32a925499302b68fa2347d9883ea8612c90d7386329ea4a3eb043f66250a12b5)))))))
(br 133
(br 102
(br 140
(br 89
(k 5 9 0xf2aa89fb59762bc6e2294f29ccc34e5a908af27e6627e36a7)
(br 143 (k 4 12 0x4f5350c72e4434b946cdb0e41cfd1b4b523) (br 107 (k 5 7 0x2bd06698b955ccc99c842ae664ce2e2dca52ada72d) (br 170 (k 7 13 0x891614c984791447111291097a9cc244af2e113b638ca55d443889922642486c2157334fd3b48dc22acc7a89ac8d98e2b556132611e4511c430912bcb843091291544b22322e6f9322944aabca9308c744976350df45d223c9323097647) (br 35 (k 4 9 0x2ec99b2abcad6ae8ad4ca2e2673a6b) (br 188 (k 6 14 0x6141cab42930a411224f9345499457a245756958432d16668da7e51676908992265a2b66a590ca4495a2443065a908899adb585194ad2c88c37d062bcbb6983a96470ab55635) (br 139 (k 2 2 0x26721) (br 111 (k 3 5 0x91aac7331d1b) (k 5 15 0x27d4ae1b2e3ca7e1b85333267950af99d756b11499933aead66123699b2aa7ad699)))))))))
(k 7 14 0x6a932a6b4cab242b889dd8ea32d1c244aa3390bb37cc791a6e4b4224b337b1b214d5a612120af27d55cf469a3e34d2f47e7a55a23614144f48328cb396899a7b2d29d5609439134bb224794f41287226a7aab91935535211334e52f5448990a6b5582ab491ad25585ad234c97a5bb4c2253d4fd328b9769716648ceaab969374b66a236a7de5594cd71535214d591614b5d860ab9))
(br 112
(br 140 (k 7 13 0x2468bcf53b4dc234638e65d306ba14e44a14df5697b330ad574bd999379ed5d1f13d576664f66e4f63f3f0ad2f49a448c2b286ba3ec9a5da537e7b2123e2855614a8d599725053357444c94995697b1b) (br 130 (k 6 11 0x15e6095a5cccc4ce7aa49499cc8ca0a732f0a95be8a9c89caaaaf5be672b137a0a4699a731b23695a5f1f0ab46d5a6a9825157321) (br 144 (k 5 7 0x9aad2e5254f4569729ec8c5297a1327f22572d3) (k 7 13 0x12e6fc8c20e6e31da71747c699be36ca32833dab84be8ad3bd855e8b2334eea25eb3d16de17991abeaad1431e8ad3b1856549afa6ebeaab45ae9230a3bc8c23ad053b0871e6b24a9b7378d89e93dbca932315230b1abcd546d5791d6b29ecde67250df0bd69c5c2f66f251be639272347e7a24a99a5e958b391a3f3d3a8569a737055abd3f9b9a72b46d1fb29492b6a339))))
(br 107
(br 105 (k 6 14 0x44cf51912a8caac5709325e7a38a32c712a4b93d28248cb551485334c897a65262146d31c975296eb91566387f2ec935ca849eaaea892a9ca5aa927a4bd054857237d4f07f2f5592f1fd8ebd) (br 130 (k 6 14 0x2cc2468cd153948532a7a83632822bd322bcff5745c908a55449991a2ec728a4bd1fa09453f6d6466ba8baec4f5354864631cab51e5a9da2e8fa32df) (k 7 14 0xc736c36d8e5c8df2bc97a7a909b6c715ed596a84909fa9c873354c796a5c4ad2d6faae4b8969e46b6395eab1454e521ab8a0a8b635459355c979b7394858e2436355d4f4957631d4518f2d14253e7aaac85be2e4d531c8d15e63aae67230508dec3957339e89eccd0ea894728e8ba673d96856d04a7a4a8b9bf3d4d52d2c733908b798e5dccd21979b719)))
(br 92
(br 157
(k 6 11 0xa79fa99c146fa825e54137e572d4f52f167416f2b08fd59e7b1706fcb5768d9fa99c94978b39eada5e95b191418da7f1f)
(br 172 (k 7 14 0x1331772545c3a976df06fa6f794cd49968a4cb545a08ab1d54d9a94f8286d99379929644b96e6393e57c872ad053f8c941512325053a9f42bc9f99891305219293da0acc0caceb1379464d52d6319265d8c325969336357b5a46aa676355c929ab45137609aa9aac33f9e836de44d4f69aa1) (br 177 (br 162 (k 6 15 0x41426afa4b4da2a4df5ea9a7ea8453d41908bb3f64a8dd9c41461b78b0c851b48c9528d2f414a7cf5252252e549be7d) (k 3 7 0xa0c85514f5333f53f)) (br 182 (k 6 14 0x97c842ee831b23f3f105909b615669dbc27e932250e4a94697a7a971b6df3e89a98ea7b46bbb4c9fe4cafd4ece25c731a66395f6f64c7eaed6745) (br 187 (k 4 11 0x12534d61979b6ba92d9ea6a5256182a3345) (br 192 (k 5 14 0x97c853746d514fc10560b62ce9ab79112bcc951996ac22c3215d52f153055ea9a415fb45) (br 197 (k 6 15 0x11b236a924b6f1a6bb232df2c2242a8cf561464355e47eaccb09be7d398a925eb3dbc44a5cb32ef561b47d3f58248d19415b620b79584b345) (k 7 13 0x37d2f0e64b84b8ff6f27f666f9674f576870fa484bb5089927d66af0db50905b3a6c9f9334fd1b54899c14a6c84dbb791b4cc75225be4f54d2b5774f16190a3699a7e4143697a37e7a5d9faa125a5aa8282d9cc9921b79be549f42cac263ace8b9f090de5254665aa697a7e92f36c7e95a54c169f95))))))))
(br 87
(br 162 (k 7 13 0xfaab2c2a49614867a27a6b27b552ce32a513237c6155896c14954bc39b1ab0cf5211be908c244aac90b1d4aa114246642536ea82ad491a4a8c9424a97512335cbc8cc1556a915682ab2ba8b314e399ad2e56575484489fedec0892cf505ae859a5482a855216576d5) (k 7 15 0x3069ba8c96c149ca7eadcbc5d9be4652f4b52599cf42730527e9ccf490b24b7a99234152f9b96f177333f53f6a8496aa52ccd214fd574f0d52ae429792f9de04a793b9c89bcedfa4de5b771214fea69ca6e5e5566a9574e53f9ddb44e521a98c392f539dade4ccfd4fc495073b6a98f630c9a9a6e4dcbb5b93e4fcfd6a9334fd215588cd4c9f073998c651919a993fdab32b0aac82956c724ad54de7759))
(br 82 (br 167 (k 4 7 0x5e9faa1524ae97b192433d1be8da6f3b) (br 172 (k 5 10 0x96a2282d25610a15562e91cf445e5aaea7b192929ea6a9ba5a97a568894145c54cce333b) (br 177 (k 5 11 0xc7232b3c6d2d35411296a86aac2af2b6911a49219e89ecfd5f27e3345) (br 182 (k 5 8 0x4df06a325b0559d2f4f444a92b083ede5672ce7a2426da7b3f27e3345) (br 187 (k 4 7 0x14e5dd7d7f2664f555a2cbc8db7d1f) (k 7 13 0xdf4bc4f5be4fa5e25ea15e44fc653de3a1c3795f2f93354dbe4fb669b14188aa250692bc847e0a97a8495b08bd4b632256df47e7b3b2424452da492a136b0d167a5689f2cd2f8ca3f9f2422549baa9116ce925763225e82a8579222ad20b494667795111aaa329e8d0b6ac6aa3552c2a88eb852c3792c290a5e91cf49fabe4fc668b8b096a729dd5497a77495095d8c92f4655b81)))))) (k 6 14 0x559aa64d64324b560eaa8f92db3a5429ea4a84952b63695a3e15b1b5463299c141be4fa4aab61d4f99cf464a8d37)))))))
(br 93
(br 141
(k 7 15 0x5ca128e8a52e542aa935b3c8c48d36548bf7ec5c8e99ab714f8c9171cc2c88e35966879d8a14963a17e6f9646fc8c5f9bf1718c9f1034f9bea11beb35c8bf53d1766d1d3108737e46232849fa9ac8c4c9bf835dc9a90e66dcd3e53d8f4fd6e27e2e37cb7334d36be8f3308728c4b4ce7627cc6bb93b40ca7b368e17e82ace5196699ced774996f1f)
(br 99
(br 153 (k 5 9 0x12f2e632a8a4c2e632a896a4186fa951a7b1052354a66a125ca7c66a12b7) (k 7 14 0xad416628c9724c51d2e4a79bed71325fb367b230b935c5c9af23a8cbc4994653cd791c5c1fb4f26cabb5e4651af6598b724d2f2de336727ea1323b1c7c35e5e64e2eaf9094744993eb923ecd17250b5e475b14a5f91a5e9aa12ea511f2ccdf5299a8d264bd3d8b320d732f65e1bf231cc2347925d4a5ea8e2e0e288942a5354bd498389bea2c8d7314a415729328d3f3b))
(br 106
(br 145 (k 6 11 0x49a6cb52b43da5c7f1dcab84c9fd1f4bd263da2ed7132495091148b11a993187b25abc2052a328e2424f264adc9d8be6695e848b94c9169f) (br 129 (k 5 9 0x26695a3f470cd35e5a84a4a99c5c47d0e3193f2f1aeb7) (k 7 14 0x2dcb1adec1a7ab9cbc23e4fd2d26b189f1fd674717397ad6af94ba393f5b12b439265bb4c25f2b69c5c53ca72d65aa2a7e4f64a95a122125ad44b18d66bd6e224fd095953d3f62e3f4b1cfe3f3b2768b89f13e44a346541414d094f95e5bb24b5a59174bd4b2d81ec938ca5690a4a8d325052d6e645d3f4bcb715c5f27e4999caf1fc49b5d0608757a9e49d1d772aa599272f0b94c55e97c5da733)))
(br 92
(br 79 (k 6 10 0x13109549a851f28c50a0ab356c8ba5e6497e50c0c47ca145859a5ca14c9be27aa1a2c8c41521255425dd9114298d759333) (br 100 (k 6 13 0x30645d1fbbb36af8961865e204610e6df9da1c47dbe308a18b98c4b94225e767b2763f57e4ba4c5063e599422cc8bd3d31426de47cb328459a3e84dbf4f23) (k 7 15 0xd71dc9710241afc5f9163b88334dbe1fcdf4c98c256469da2e25c6717c7737c91afd4a7b22e07140a6a91b4c9720dae08eb5246830fe978f841d45050da612c8715982648b4d65a7ea5c3d10659c648ba8e37d2f91895c5d23a0a32d3414184738b88a4ec3d6fa12bf23e599fab552a1c1fa51c5d092d57e338ee1c52e6b8d31fc3fa3213c7f69a5d3293)))
(br 86
(k 0 0 0x0)
(br 57
(k 6 8 0x21c69c5c932dc34e2eaf93d979254656f4516a6491752c83a2ccc5797e2950e2fc4395e838b85fa9745499933b)
(br 64 (br 183 (k 5 12 0x2667b18c5299b230952fc971e54a6096a8722e91a341c4a15299a5aadc93212c9) (br 190 (k 4 7 0x11d14a60b5c92c244653d529825ad14cd) (br 197 (k 5 7 0x24ca3093a5ae73328eb5abe8bb4c97a67030d749851d2c9361e673b) (br 204 (k 6 10 0x465251514cd4a6696b3115d234fd5296aa111f475114a8a9224b592a326b8a5254cd2d6622954361) (br 211 (k 5 8 0x3346bc64a11433d494266a5509338f8a53589ea94c16b99b61) (br 218 (k 6 10 0x1194944692a6696b3111a4748d3f54a5aa844692a5496a112a535895465251963e4244fabd4214244a94c16b99b61) (k 7 14 0xd7255558c95d3f6629ea944f54aa12329ea4ac12d498b34266a5304b533499438b19a699a94c9334f6294a92d4cd5b9334f89b146a509552982d7334af612665a8895e5654cca92d6628c8a52a4c19ea4a24cd316f034cec23b089aa94292a624c6f24c499c66a24bc7b21c9327e7a1a699a948d324999339d9328722e649ec931429f119a8adec3c3))))))) (k 5 12 0x2246b8d284aa424297a66bd6b8d28ea12a12d44fb044a96ecd))))))))
(br 143
(br 83
(br 141 (k 5 9 0x1b62f8db3e8e657c9dabebf43cc42fcdb9da944f9535b9b64bb345fa824ba1f09) (br 99 (k 5 11 0x28d7e8ca0a27ebe2c69ea0a932cca357c9f87ced33) (br 106 (k 5 8 0x13b56c20b3b87aae93066cfe77530de19b3b87cccdb) (k 6 15 0x414282b74be06bf57c4ed2fb19466d91d25ce143e062af1950440e629d9c355485094155fa9a6620b534cf1654cdb4cefa40cdb4cede81))))
(br 68
(br 141 (br 109 (k 4 7 0x324b316a871fcdf31c498e1a9a06bf) (k 6 15 0x14b41464845cc4e14ce322fc5fc3cc917f199da0a9aa4c632128294b43d059d9bc438ff770e6278feb19475f1c266d1c146bf26b0f465059d88c94264acf3b416ee4968e9f)) (br 106 (k 6 13 0x8b9578489b334d74ae5a4ed17297534ae7e9716a6b99a70a130309b2447f4389d9fc674f92733066cec6f1f4994253e19c734996a2466f24d2e4257f0f0bf4bd268b8bf3d8bf4f9b6c7) (br 99 (k 6 11 0xa52f6466308d2fd4a709327b296232466c6bf28e762fea62fca391a5e932c6218a64ed2f499464650f998bed8d791c45c96c2df0c5e9439991a7c24d6a5c8a12a691a949f2b57edb) (br 92 (br 100 (k 6 12 0x9f2bcdf0b51f6a2909233129a7ee0454d3398ddc928dba7db4319261c56f586636321e296669fcec45c7d2d6a298ac31d) (k 7 15 0x19427ca332afc84a5e91df43f64648efa972968184d5f52f5f1b647535484ca48d4736efb0f05193e57c5d9b19ca924d062649f24d2e4d52f4ed1737d7f19091a64bd4ad034b92127c932957e2653524c18c9f204fd24ca5a8ae290df5072d2ba5749987a5a9084cabe670508737d4a4995e4b932b5)) (k 7 15 0x6dafabf0bf529c26dc655f2670514a66851afd522bd922956a2fcb50711bca95291a21dc2af15e2bd6ac9a998324d034cc5f9922067b48cc1a1d5f53d38cd2b4b515e5ab273240c9358d3312e5797e64d4f1611948d5ea533466a12ad2d4c9be8918f64cabcb5326de81)))))
(br 58
(br 73 (k 6 14 0x25cbf16a811464593e5f96f48e1eb9091bf4e1509414b64a4d4e15cb1c1669f19c732d4bf879094b98ed51362333b52972849c29a905c784b90f3bc194b5fd4f59d3ebb94f424e16d8b953e8f1b) (br 141 (k 3 6 0x439c251a12db1b69f) (k 6 15 0x319326d93eb7a042f64637a5e26cb34fcbf6d89b2bca34ccbd38470e053f438a120d054fae409e5f9bc1bd5e270fc4b15e460f6af2fcc62bc974ce5e15ec5c8d3e439b6d513e27db6c7)))
(br 53
(br 141 (k 6 11 0x4ce0a5fa1ee14249aaee549b64ecfd4d4a9528ad244a53044aa628cd948ca6292934612a5c24ed5336e1293) (k 7 15 0x568bd2e5fa4c51a662fca3a99534985fd4c6ba4efa1472343c93b7a0425cb735e965f89e4095c49851d4c7f40994ab8e1424cd2fe061c323879b643e7624697a7c7b14287adc87998424d7a5a1e9da5c671cd3349b540c15097a519634654a5a9673b45cb70d7a5a13530b7a5a1f330a52d726a9b6d26c7))
(br 48
(br 73
(br 141 (br 163 (k 1 1 0x13b) (k 6 15 0xbf3250f466764ed093868282e4c5f8bacfaeab3a4282de52b2a44657e4aa7d771c254b6c2fea6b7)) (br 99 (k 6 15 0x1212fcdb0b72d4f22e4a14653150533828a52e4e14257e5988bd2e422949927ca12d5b7930ca20a5fbf5420d1333f60a4257e22f4b9094b54db77916f11) (br 106 (k 5 12 0x7313c9daa66d8e6999fc2c69f2cd674fe765ba5e1fa84d2ea655e464265697) (k 6 15 0xbf2045f8b52964f55d4b60ac3ade5fbf4c39ae8ca5e95c852e3f8b52a52b4ec7f9f8db4acc09052cd83b0cec5f92b23878c3a467f1cc82c3e66b9))))
(br 141 (k 4 7 0xb3d7d0517f531c3474ec98a7670a12db) (br 99 (k 3 5 0x84a732336d33) (br 64 (k 3 5 0x298e631a5440d7265) (br 106 (k 5 10 0x43c9daa63d90e5bccc2cd3e5a96e5f9334255e4bc8c87b6c4f4db6b99a70a1303) (br 92 (br 159 (k 4 7 0x27c2fe0695b6d3b4cd53) (br 49 (k 3 5 0x1234ec4197e64c0cdf) (k 6 15 0x9da4690a7c0ae37a0c7312d6e1ce5e3d90e6d8dc81a66598e6212064b56639934a98e655cdf4192581e045b93efd))) (k 2 3 0xdb4155f)))))))
(br 43
(br 73 (br 158 (k 6 13 0x56a0429e95bf5094b8924256f5194b4ad63ab86f324839988297a4d294fd87ae42857242932608971e427528e12dd7ac71574b98ed5) (br 168 (k 5 9 0x10232d4c18d6f51aae87a66b91574bb5436ca35ca62c7) (br 178 (k 6 11 0xc154c7e96e414bf70a131b3542dd4226c718cb1c6392d4ae9629666b9073a984b97ee126c98c26360faaaa8531639aa296c728d335c84470a3a988b72d6324a93135c813555a12f4b296c74cd724d) (k 7 14 0x2963f9615be1e99ae4429334d72606a22c712e63b5453535495c295a131b073354b55090264982246fd26c99cd4b75c8db5494b48c83266878d596a370522f2118e87b6c84afc9a14627d2c70a129716e7319240b7ca90bd2e58e5a8b9609164252e549342217ac70de8b2d496972c123a972a445946278e14ed1d4b8e66f9523912de499)))) (k 7 13 0x4cc4f946549825a95a810bdb58872f46e7e8c6212df12e5fc0d33b288710637a644ca776b13e9dbf463a885fc0cdf30e87b86d68dc55d034f992fd2066f98e7a40c4f952b31cc6326ae43850981a1e6da7610a9f246b71ec8799b5417266aae60c8d3e58d6e2de666db1c36dc298a764f90e27d371b))
(br 38
(br 73 (br 141 (br 188 (k 4 6 0x1733b2424d63292b846da433124309) (k 5 15 0x60d634cd531254e67682a829a9354faee4d5b65ba8f9321246676bb96ea3eb4a99b6a3caca9)) (br 106 (k 4 6 0x7f16a92a1252a5c5aa12c7) (br 99 (k 6 11 0x2d4a104f37c8582a4222d4b54d7e6d89c4ecdbc78a5d38b58b93e5996f9320a52d7e9093b54d4b27db65bde498a4b11) (k 6 15 0x5b92e1fcdf25cbf39d4c2fc7e96e8c952970fd2a52e4f19c73a584b96b4bb18fe0b72a69695a5e7e13c671ce6609e3b1cca591699a47a75be1eb9)))) (k 7 14 0x81a66b74ecdb17e5499a6085fadd5a8108716631a7cfa43d3f40e820e66f998bf43d2384903458db6f96ab92ae968d73347d819b69d8b71ec3721c451f6669290f2fe122356ad51094e56e11684c8d3e2de6627db6c726aa993ba38bf4156e4c53b42454b85b71b))
(br 158
(br 33
(k 6 13 0x23b47a5aee52ca38b9b69190f9d8b7999334ec40d3e5bbf48198d3f3fae44ba1e19a70c0d3321e99cecfed50669bf2d4e50f919b60f32343e66c7)
(br 28 (br 73 (k 6 15 0x810425fa3998248a5ca3a594b58eae14654d2d2b9f87399a1eb914a6083ea5cb326c835c85996e7d2f542214bd32b1c9da821ccc799a4ad5) (k 6 11 0x20636c9f4194648509318b74ecc927dfa9fae45b9cc40d4191a7627c7b4ee6692b5422d3937e46999b6c7)) (br 23 (k 7 12 0xbf2a4569828117e2952e5194b36ca358eae52d2b9f8c920e6687ae499b545b97e41966142e12f4ca174bd214835cb1c17f53408af40c878dc9deb484a06631befd4fd724cd2515e996a89f13991adcdb2fd8e7f) (br 18 (k 7 12 0x15a812f44f9b61ec871b905318c9424df7e9539fae440cdb4ccde4ee4a2bcbd4cb5419a6fcb53991a7699b1c2971956a0a5f8ad4095d116489474b17e730b7a594ba9a569da5c84aa572212599825ba84bd1053e9664d9424197ab91325e9958e1fc6724a9731daa93) (br 13 (k 7 15 0x1214b9352a54658d330bf81a1290a676b16e7093efd206634fcfeb909716e6d8df40dfab58df31a7e7f5c994919c25e9b628cbf13f5ca5cdf498999fa9fae4cb5310f3f52e33a66246c3a1f331c2b697f0336d3b3fb545b93e6d85ba85190ceb91423c90a4c9aa5e99526c7) (br 8 (k 7 14 0x6d8b721c6e484c67e9539fae441a0a5f992491944cd6e73584334e181a666da76d51234cd3e5b9b6c70a92dcbf39851d2c731577e94bb5a7e1a54a5ea5ca95cac21666096e5ea8420cfa5eae46563853e9695a769731daa93) (br 3 (k 5 9 0x8114f8184fc8d0f999b69db543d90331a7627dfa9fae418c4b1ec9f91a766d97ec7) (k 7 14 0x2dc9fafc5495a81054a56fd2452e51aae23264d2d2d36e7e256fd4fe1e21c9f2de66b914a304b32dcbd50827a5c832157228cb32dc992f4cac7098a9f4b4ad3b4b8e633a662658ed517eafa0a2a4c12b50217f0337c91a6624f8648f5a3720684a42630b7998bf92916849befd25b3f5c8a09330f0e133646c3a1f331ae5c99a70ada5fc0cdb0998787b21e6692cedaa09922cdf96a73234ec41ccd8e7f))))))))
(br 168
(br 33 (k 6 11 0x1f44652e26638a92ad4c45ac64fed51fa9f8c6518c92d5b666a425f8db2fd26b90bf37e46599266da66c7) (br 28 (k 6 11 0x7d649024cd6e4f9c2b91054ee663e9418496ad531c12e51d2d572828ccfc70c3c5accd722d47f55d3f4cdaa16ab94c58e93) (br 23 (k 6 9 0x2d4bf20d1909356d4ca99942d55a32a324a853264b53fb5456b1c4384a27ed6319217ea7e16a41ab454a54419925a89526b9) (k 7 13 0xd546455499cc5196aab44908cb555a652a6730bf4389fb58c64667e7eae46db1c98a32a494b1cc2e9213ea5ca95c8ca46465b08a5ac6976a9192e58e93262a4a320fed5568922b5493288793b3fdb443cc93fcacb6b228cd05726386c4148132465a99335050915a992d5aa1aa7eced5f12e5aa64e15c8b727cdb6384255aa4d4c651064b8fd9d8c68b93270952b90b5568ca8c9724ab545cb1d2625))))
(br 28
(br 198
(k 7 15 0x4846d8c94fae44911a7316e9d9b64f91b1b13ec7092244a12148e9f4b55c9254644f96ea1638a6b6d056aa4c36c84a66b727d72424b56a8e627d8e1cc24afa848e655d4b4cd722e4a15f58e2d5096ae4c4a95a0d2126a98e5ceb45ca366acad1149d942e47648c3e3574eb28b1a6681ae716be86da5e7f2e6de133b2ae449b0893234e64ed33639474ec9f16ea3a4e3643)
(br 208 (br 33 (k 6 12 0xa34cc3f572409ab2309fa66b946cd531f2631cb91cc4e95a22931b628c8131e463367646c96a370528d2136d2779) (k 7 15 0x24298a72a0a6a96ade2b5353f52d99e4c6390a9c9be398959989c8ba672b444609226394631c813552e1fb4b27909db8ad4b51d3f7022d4e6204736f95222f3126ae135d09b792199de42d5096aa36639214fd35505725055f17a70a129dafc99a768dc14a348496b6ccdbca5e7f)) (br 218 (br 33 (k 6 12 0x36c5257263c8c2cdb636c8131e47791b6136b9284952b7264b4fd2b75a06a568889f89ba5a66b91b6d527684c6c39b1ef293) (k 7 13 0x26d728c8bd475422dd2a3555b9318e42a726f8e625666271724a95b2b44429673a994b4fcb0c3d7252d3b36d8e414c76a9314253b8d884c8d1b36ede4152199de44752a3e92d2f51d5091b31d5a4852d425334fd72256a4aa6a0a7699a7eb919a909b6d509f36dc298a7684c6c5babe4fb1ef27f)) (br 33 (k 7 13 0x2dc66a7cdb2de4098f2309fa66b91b71b2125ab5498b1f2652d232fc4e95a229326695a7640cb328cc76d8a3204c79193337cc746c8ba4663a36bf2126ba8c8bc846f98ed194659b6d277914d52ef2266e19fdaa2e7162e6fa1fc8bae4651cc5ca06de48d634ed33638b751d3b36c9daee5b8b9a3a4e37c9) (br 63 (br 188 (k 6 15 0x103532762dd3bb38b5c1aea4f94622cb582a425346d6d89f66ae4819b666a42d529a99a7e54d5f26e629d9c284c6c5b99a6d93ec7) (k 5 10 0x84a5a90a669fae44ed7236e6270a131b0f64996e7324681a8299a125ab546d93ec7)) (k 7 15 0x1310923998e1cd726aadf9318e6fa723989c8496a8bcad111161b98e5185bae4c73551b4b8fd4647ea334b278a128c8d294b5398811cdbe5489aa575310edb5dd1721323b7de47096e9a85bc1521bca5f3318e5c88116ad5262c7262b9c98ad0693131cb9d68b995a22169484a3a5a7e99a1e5aae481125465c298a129dc6c919b636f1ed3a2e4f96ec70b55fa426db56f3c9))))))
(br 33 (k 5 7 0x1334ad3b16651b6c4cf166aade63c8c399aa284711f58e1cc95a5d7293) (br 23 (k 5 9 0x1326f96ab912e81b5470a131b1ccc70bd508d51c27ec6d5a5b59d2b5722dd2a93) (k 7 15 0x28498ac65065a84a427ea769fa66b916e9d8b9335b6731325aa12d528e4256e385b71b1b64fb1c17e73a98a515aa69fa5eb85098d9aa16ea10e31963896d2d5d067278674b89739e4c8c9fa96a6bad2464192f2b09d7293)))))))))))))
(br 158
(br 83
(br 89 (k 5 12 0x12f28a2965a84a3a4b50992cec54d2f2bd3b8ca124ecb787a43330af87a4a8ecac559aadb15703) (br 152 (k 6 14 0x1174bc67632b2abf3f18f39424afb0e8ca8f214743551d586c651aa73b36c8c8ab96b0e8492d90a1f3312da29aa55a664b6421572f4ed4587a3b2b282157535163296a5687a3b03) (br 80 (k 6 10 0x4ed354ad0f4845b9174854a1cc915497b092664ccd35064a45e564fd038cb8443d529ca071d10e3f4d35293217e811fa4c9bc871eca57093b6a98eaf) (br 53 (br 170 (k 4 8 0x55ccd3b0ab99c648ccbd2d43c51563699b721) (br 188 (k 5 8 0x13340c8ea5a87a427d19a8499464a8296a33250ab99a7687a12ad) (br 140 (k 0 0 0x0) (k 6 15 0xe143cc148482a1e90d854911d70a8260a1e9091d486c24772243d2d4848226681c5d0f474e232921568ad5864b8b1334ee2e969038ea420838b928db40d5bc1)))) (k 7 14 0x12f1c2bba9e9d95b1722f0921e64c844091d35525709229088ed4482b85214491d324a2c1460c3ca2c86c24b525a49334ec70c94b4993092071d0a39da0699c3ca0a5a99c86f24ec972769328c6754a489925499ad321e90cccdb24aa0a5a95a1e8ec0f824ec934cc81c752d266819a6afa8f0f141a9a67211a725c58a799a9dc5c5799b2d12b4ed338ba6b090d3a9a5699c86aa7d)))))
(br 135 (k 5 8 0x1355345c9af231194d58e6a951a2ac33b28ad5a772f) (br 145 (k 6 15 0x21c439fc4f0a918539214fe27916b70fec767d8f055a1c9b378be3f85c9fc5f5bdbc63a7c6bcbc35d4f0ce428de3facc7ec5d562958edf) (k 7 15 0x9f90e34cab63a97532dc9f14b4f9bf3b19d6b98e262ab28b4b15670b4dbe5b9194c4c99f9053253f170d74ee332f276978d75144fcc53b8bcb49fc252b06faac6f61e325a5a628adf53e964ee5b2514b4b662b18d3a79313862f21))))
(br 153
(br 68
(br 83 (k 6 15 0x70a1250d557923688d24386aaad1929ba5b251c2578bd6689db34af598e150c641a93b45d2ac1a72c3aa61bd1754c9e2e9594395351e4243d172be0a4650543cd36694731) (k 6 11 0xd31428b1cc87a8c4291651a7c559665a8ba5c89f9093b424b997946c70b519c6d245a639946871563998e4d82faac7331d4a152ab31c63af4ad6b91749519485c2df))
(br 63
(k 7 14 0x4fd0f4708169a6e384cd5bd4c698cda3a1f8328e7b24266daca3a7c4142ce32cda982ce32cdb5aac485257091966a132f25e4f90e334872cd573b2721f5be54884a76ab2ce4716722edebf9bf231be2e6ced343839eec4f1a68710669e7c5ce4469e0c56d9d2a27d0935d461732327c91adc84946ab0b9919578334d6b1a747908e10faad0ad575c3194c421c9f7e87331c9b4eed6b982854ae65e93)
(br 58
(k 7 13 0x14f0fd3f4bc7717c4fcbe878cea308b28c733787e2f8a3214559ce7e34c71544734665e8711651a7c2f5ae7094a2f662df12d46d11a4ac23864a98b1c385422a5513f4e1988af3843f52ace8cab35e5318c8a34be4aa7)
(br 53
(br 73 (br 168 (k 4 4 0x955246aaa6ad14aa29af19) (br 178 (k 5 8 0x9ac253b38470cc4529ae70c649511b525c2989aead) (br 48 (k 6 12 0x8c91a4f98e69952a50658c96e69b5cc6c2498a9292a3254b846b919528bd514a970a13b51be4c525a58e1b38b590a0b79) (br 188 (k 6 15 0x60952cf8ad1b502e135d092941bf194d50f4252d4451749696b38e142642829348789e39aba28d0554854982e135dbe25) (k 4 8 0x27c6097a56952e118ed729509))))) (k 7 15 0x242951c4a115298ab490d845792319494d08e22a4e1164699c662295092bd425652f33521b0911a4866adc4f105669214be5a7ee863292890a5b55615492b2baa0a90cc4aaa624b5053f52a26882508cb1915f25da9841a96e2bc7337e4222e87b84af828aa89b191947d524ad669477912a56866b4ce198a92242a52bce18cd9445d2ab095aa4a1e888cd17c7321c912be3351))
(br 48 (br 83 (k 7 14 0x684cd2d4c1544b234d0f414e2a4d54aad84354cd2d52a20aa5254b52f4f24090f7095234d0f414e3310855b9a69d9528495ea10991e4c166a7645d3b578cd134aa9838d5955d709fa4ecaeacae12bd661c4e135455a44b52a4959889da94af50c649090997af325) (k 6 13 0x7ea85251c31905a9bda61bcbe17d1639a7e285196fa1c6f8b96b88b2d56e4fa5431cde2f8c72145f13cd39f93e6fc84296627085f2dd0f27d7305152a8a332f)) (br 38 (br 73 (k 7 14 0x414952b4b91aeaac64699c2ae95d8ccc46991b31d9327aba2ac639bc5f2974f4bd0f3988793f936b52b4296f585534454511755a1e7331dbe1be951e5538d17a3ea5a7eaba34ca924ae11568d9aa5cbf5351426b9c25cc671ba10a91c66256972b093135e335105097a5ab7c7322d0e2b53116e4fae60b79) (k 7 13 0x96e3470a85515e44a9423891a335a6549c27e87143ea33116a384fd5450308e625ed971c48d4d4fd385512c905bcab48299a2f55d1ab8d685512c9511c437a1ead118a919a5924355bc8af38543192f325)) (br 168 (k 7 14 0x22f555241a6af4fe2e84a5687cc42546559aaa156ad6149598c64b08712a66235e322acd5568b731c9f5ca4c988958c8d5568fd5c95515f1912a31ce231cab56cc4b3538bc2a6628c95a52ca95c898ac295445492b49896719538e4b08719898e8c95a5c95521f312b457c654e432c22a6628c8d55694f27d6b3f5724c43366259c654e57) (br 43 (k 6 8 0x10542484c84cd28c518c72dcdf8284096adf17d0e930c737a1e52d5d2153e384d36f870a84ad16e70a54529c31953d952f) (k 7 14 0x34c60953052132112260952cd28c52cb56fa7eb38b54fcdf43c9f5196342531908e14c4b92960a930fd386aaa4a623885f43cdf1c6324a8b73f55a27d720fa5095a4ad64b79be9cc84a341469b354e27670a62a11431925437d052dc95559aaad0de9f93eb90e15092a8c89540ca3568d366a9c7219a5bdad472331722e55cec4652b485177087d2b4a3255ae256125ca4c8765)))))))))
(br 141 (k 5 9 0x8cac6599555b44baba81c668aa5121568c1277551beb38cb3453ca79022f8e652d854234e4b1d) (k 7 15 0x3355d545392629ca5f034ac5b8cd43d1728d2f819b69590f9dcdc9d8958d38ba069da5ea51ec95a4c50a3292a6481adce745087cddc24893615b3766a7617a60b847d26c8c86a3eb368a65098a429cb4ea6263595d4db4bc98c76062233154e5627ebddcd8358d379da048ba6e9288cb364234d7b0d3439275724b3f95a1e2cd1727c939d9b6d5))))))))))
  · exact (br 107
(br 68
(br 131 (k 5 7 0x49af4cd2a2bb176a497f4717a63871c8a930b17663891386933d) (br 111 (k 6 15 0xab2fc1564ea145d3549941852268e11e491a489790e90a2a9f2fcbb13a3991eaf264e24c49eb8471484c753af425e712457a5595e5faa4194592bd4e479364e94654849a9daa6397ecd) (k 7 13 0x30cbb31c9d264e133440c694e8a5268fa9692d2646d14aa4cf44f5c2a294a98a7576274a54b58e4c49d28c98a94a966821d05539818984141cc4aaac2988aad868a349c43cb857a2929d33494a2abd5fb544a4aba9696a1e998712152290a3d7a25a82af5aa0de43a42bb29c5da94a32a485abd9a2266a947291473d4857f2f)))
(br 50
(br 94 (k 7 15 0x14e4f8f2708d22da8ea9d715053229d714c5533d0992a54f5114e9e8f24d03eb04714c4e153ca438952558f27503ca5271145524ca4c3053653956548f248471095294c93d42aec2bab6a8a929e4e2494a29091d4c835215c29d) (k 6 15 0x1465b5aa42c2ae96cf5152e9034fa9d6ea927424c89a9e46c0d2d5493abb384c709d09d2ea9d6e5db34549152ec852665a3b82dada66a9e761864ca9c4c96e61aee06c1))
(br 44
(br 96 (k 6 12 0x25cbf266859763362b6122a5de2d7d0738597753266859774514a428ba3e93d8ea0429c93428f2408bb29d0b4554a51932d511545d0b276c3538fec7) (k 7 15 0xbb17611f0353ac2b714e5d97f2f1765fc1c11d4e94a7938b024bd41a88822166214a558e69316d414e24c9416064a9d45522bd0bb5ba0e858791a4915e932e11fc529331f4a54f5023488138a6227abb2fdc213a795e846aecab30cbd4cb544f6620b753883512da3e9c45dc853216e639565fa747f05d5ba5ea745522cd))
(br 38
(br 56 (br 138 (k 5 8 0x494df2aec11cc8124a6fca4c72ca27481a8ae233682d5) (k 7 13 0x9d2f4cd02eede8f53a8a2a4a76a9026392f19a5faed3b472a6a294a1cd9a6a849a3d4514e4d8eab2a4ad55e98e2a4a531d762a66aa8a8ea4abd1aaa2b853b31d3b3308d214a52a51e234a9408cd2dcc34e84ec945ec1ea663866aa4a5274815c4e16ac2c538c11e4915e8ea2f475548bd4b4a96a85ecbcb73554a3f8bd14b5d4b61637cd50bfcea0a6aaeb2f4953b29)) (br 78 (k 4 8 0xb729d02d5334a938491) (br 138 (k 4 7 0x494df1cc812acc718234902d5) (br 133 (k 5 9 0x16e913846916ec118642aa46090270a94cd14ad5) (k 6 15 0xcca3c812acc75167a3a837ede8f204ab31f1a54c81514c7a3890b06ca16eb2b06a214ac1205aaa712234897a9d825494a295ab29)))))
(br 32
(br 62 (k 7 13 0xc1354812fe4bf4631cc135692355294564a898c13a8c1354cd2b8a930c2c5b93e8a952356527f04ee7a8ab0491334a942842b065a1363792ec10ab5b9e431cd59e84a94a64a95e92954c57514732060636d5ea7) (k 7 14 0x549858d595511d4538ea3fca45e99b0b12315036a5abb30aa2b29031b52d2ba96a9e523f8cd252bd85a2b55052aec7206d4b6aabb948bb30a2a1ccc735481538141c8d5308ea2ee528a8d48a922409326a95325))
(br 26 (k 7 13 0x1453ab7304475254e8eabd31c4c9aa5494a4bca34953b2917a28a9297f474e82fe8e932dd17b7889d1eca226bd948cd35481214c12a6a2bb25ab687a4e8da6685b0f4471444e9aa8321e9b5ec2c18ebd2a522b699b151825286a8af3d18254d44391aa6692254984639aa7f1d61614a5ea4e5218e608d2bd2a62a0b63b9464c956d5294e12a53a7d) (br 62 (br 133 (k 6 13 0x10229d524999a6aadc5591e6a891384ae1c49b384a9538eabd31c6a96ec30b75787331c9b1ac2f0944315c755e8af294b7498c73550ac1) (br 138 (k 6 12 0x33455a526aaf4294a36a8bdb08e629cbd948a763b046912931d826a91a4ea046693a9110a51982a9) (br 83 (k 7 15 0x354cd0e4b72f4c7102558c1184912058ea28c15c4e1205ab3d10a8195e9d0d5334ab152bd31caf9e8ead093b6f13d5b9be4f5826ad945e8bd304d50c47327e7b5117a6999a5798e60ccc52a760dac1499aa559866395e2a49eacac13857b29) (k 6 10 0xd5204399aa51b04a516e638d5215259ea74488f2478929beaf28d824c9aa3052f3554a0713c9c2d52a53b29)))) (br 182 (k 6 12 0x2a49d234813042a4a7a88c23a8fe205262f54940ca74ed1c17e9da3d944d68a274cd908d531e5b0b18315) (k 7 14 0x1294550b4bc669aa4550b60d2442d15bbb1a4bcd5378d542a6a639155fdfc4a4c7609322a5aa97c4c2756e519be6098e384a56aa9c18ea7308fe1525298576152618590b1fc40952bb1229893ea7a8aca234551fca729499354a90a9264a54994e5daf6524a5612dcdf8ad541d51d11a8eca5825484c95248ca4755e83ca43452a4a0a429117b1d3553a0c75ea4595304d51562b25)))))))))
(br 95
(br 62
(br 143 (k 7 12 0x6a9fc8d9026aa4c5b9be6a9229d18e94b12184bd144c9386c26a89da4d151d583490e1b08b737c5d2684d6a849a94b72cca928d835b08f46d293548149952638638dea528ca93f83cb54df2bccd2a51d2453a710813551b4992f45c9f3987346ec6518db818a3354db2bd86a7) (br 138 (k 5 10 0x6095e3059a9dcfd4f2dc34e36929aa24d8257c9c62c6d2f4db6aa870f19a4e9126a97adf) (br 148 (br 78 (k 2 2 0xe2d5) (br 68 (k 3 5 0x2f4a32a4a514ad5) (br 63 (k 2 3 0xb5244a9) (k 6 15 0x28d4eada92df50d1b4956105195659a4dc25ba06579b663b04a527ad50df354f22c98e3a8d248af4a9)))) (k 7 15 0x7126238a26a4b5454c9424d2d4ef425e86ae84ea4e94537cab274c73567a3549d9263557a96d1f1a224d525a8131c6aa4ea2cf49d40f0625a31d7b8d0ee6117a89274639564e9ab3db790728cdf304d5145988939aa5617ad52dcc193a3696d1eca46cc75246aced2d2f46a9d49d97a96a2493a3696d949d16e518ba929822f5ab3dad871584c11825eb56a2a7))))
(br 44
(br 96 (k 5 10 0x23a2e9d44b55d475264b90222a1ea4d1ea524453aba8eaa2b5) (br 106 (k 6 13 0x2752d4f44914abe8da6691f64902611443c9027127a5291f2f52d0c33d448e24b53d40cc464898a75024697b410468dabb334a352853db56a5eb8569) (br 176 (k 6 13 0x5954924d3b0813849adaa92388812d4e103421b6840a74891c46aaac7c23592708a35296abb17a4eca46f9b715) (br 186 (k 5 9 0x8aa94692248a99a910e26196e1868a956912259a9d0354e8ba3894a46a2ac9252a8976b5) (br 56 (k 6 12 0x63c1cb7539768aa9430c8131d4a9d0b2a7662e2819a639873d4eec44998663c7d15488a770af4c9) (k 6 15 0x47d155e9072dd1b5296a913245118464a048f94e5299a29d6a5db848f902aaa2b81066a5b072dcdf9ea3e8ac844b51d1754a5a8e1144c95e88441cb71c229ad9292ed152fa2635))))))
(br 38
(br 56 (br 93 (k 5 12 0x1364b94e57b048911f234b8cb5aa83a3aa509329c7522c976a91e608f2cd274a9) (br 138 (k 5 7 0x304551529116e9da95132bc6a9be6089d2a56ecd) (br 143 (k 6 15 0x1074bcd546c9d1aa8d907354b746ea6274d546c8dd4f6635529d1a4c4e8e65318c46d2631e0c37ce631d8c66c0c8ea7f231aac3) (k 7 14 0xb74954530cd531cdf484ab926c78df384d531d7a43ca949e769692f2dcdf274d51b6c79e89d31c49b1eaba7696d1ede51441182a56551d386ca2776125aa9ddd3531cbba6a63cf6b630466b56a2a7063a7caf274a75e870c6cb73554a37d521b66aa4d8329)))) (k 6 11 0x4b4cd236b0a26bfa86244e1a4a3c2a4b547c941ec8f8f9770717a5a99a2f5c2df0cd544c24f5022346691a9ea95c2d5))
(br 32
(k 7 14 0x184754554a40952949fc6498248952408611d56554515b6a4aa701683a46a95aa6691d6490254aec29cbb4a5aa081539740eb46c8b542e9aa70d24a3851c6cdf3563e37ca3354a994a2a71ce91522b7f44ec233a5d25e479bf610ba5eb570a33b1f455131a9154a64a89)
(br 26
(br 56 (br 138 (k 4 7 0x5b93a6d95260a448d9825b9aacd) (k 7 15 0x12616a94d511252af4a912f27cb7494c331cdf3567a27abd2a48127cd5a88244a95eaca9dcf68e9d0c746d4a2946d1d5826a9925e8f2409522f42dd223cb349f30cc73553a13b075852f46cd54488ea94bd1e4812a4669be6aa74891aa3697a44d56b71f1926a99a126cd4754a4e952bb)) (k 5 7 0x46d0737c70b548fa2b6117694a2a70c944a64a979158d8f6455ab13))
(br 20 (k 7 15 0x11f8da5e1c25d6f91e334bd6ae14839be18451204bd385ab3d1c32515e2768e306522f49d2a470a3ba323aa78fa2a25e6a96ea51129d204529025eb244e8e640a8aa911f454a72ed4a54b067a2f49d102549833d5444f5655297a3a90254863a36a52a4fe186a94ec7c608f22368ed94755293a54aec6695f15b68c12a49d183294564a71) (br 56 (br 146 (k 5 9 0xa917a5b986639aa9d27a4493a54aec30cc75e9aa4750360ca4488ab15) (br 182 (k 7 15 0x13b4b48d0fcbd1aa41d2f102d537d3b3d10253a4c1aa0ea4d1d5297a236479aa935451a354ea409520c752952cd4743d14a3c9b4fe17a912a4a527cc3204c73553b1f075609aa0eac93859a3c8c112d6a98e97a366098460a3b651aa9794660cf4755293a54aecb09465856e2449d6f8cd44e3715) (br 170 (k 6 13 0x4ed2d17b4546c29c895857a6a98254ca42f4d553cf470a7667575355b556e62a7c7c1468d0b43d384791559a25ad54bd1b41d4a3358254aec89a7715) (k 7 14 0x6a95260ca49d5955113a294dec6a6a63aeca8a5e9fa6a304d52769235498c6d2fe38c13552fda9274ed1dd18e14754f1f19a52c544ea526389d9789d205294bd6e23c8131c639925e95240a9c932ec639522dd9a9d83844a2a5398ebd324a916e17a9126d269d6f88f205451bf2931d82282a5155451262eb85511d4184796693a89204c905a0e9022a99a3a87ac10451d512a0af5ab3d)))) (br 146 (k 4 6 0x1c2a71c2bb0df5857a6aca42a52315) (k 7 15 0x6aca49d2ec2f8df029296a92f41c409c2d59e8e15d494b56ab5b0cd2366fa3e21d3a949742edd52205d48af575288cd2f5c2b09ab4911f31d756f85d555758394627b3119a512044697ae16a8d50e16f9464a51f6ad56c2a714628ec247a5e2f49d4a5156a870b567b13)))))))))
(br 89
(br 68
(br 111 (k 5 13 0x4bd7a6d952d33551d091af49335429a4893ad90624d4e515b6cd2ec55922c7) (br 131 (k 5 9 0x216cd14a4c8de85956c73845154f85b4c85956db) (br 146 (k 2 3 0xdb2bcc7) (br 151 (k 4 8 0x24ea72bc4ea164394e4b95ed31aadb) (br 87 (k 0 0 0x0) (k 6 15 0x10e8581dcfe47a3e4fc9c8fc6d864c9b669a9c0a747d2961a37316046693a46d85516a93225db70f2a228a8ab357d276c2252c348cab8d932c70d542d8ea3))))))
(br 62
(k 7 10 0x354c331cdf21e63c548f96e6198f0b1566a93e16d032bda62ad29355b62dcaf43d8630cab63a9c2a5a60d242adc752ad9a294cd2d49163870b556b1058fa528ac6d252bd869d12e578c12649d2d49095e2e99abd1224c96adb13d415c2989324db55be23eb729caf43d8693)
(br 50
(k 6 11 0xdf15230cc78fa527f18f0b1aa30c73548c760875235924756a5ea9c5e86ab35b62dd2561a4c42d4e3360e26dbe1e4b563aec24cbd2ac856f85bb34a96991b265256198e9d)
(br 32
(k 7 11 0x5a8a938a527f10f6996e6198f0b10a4c9826a8993052d356aa304d5b68d59e929294a8a6b9126aa2a57c725f1311a5ed543558663cf46a9825e9536d38a9c37cc7378c7858c94386399a529928d2145298e992a4e2bb)
(br 26
(k 6 15 0x17a649869331cbb1fc90aa248a74294c12a4fe8a86ab7c57b0d2629499304a95d820d9adf06faf53b16c852bc76289aa54b4c5ba4a57b0c6ab1d3a71)
(br 20
(k 7 13 0x1e6c26150421545211a4512646a9b66199a52932e13048f92d5753555c63d4d51c88e1474a55392f31e261d47f1a69d5444f926bb25f0b24260c56da4a5150e45711a529526122666aec7faa8c33864a71)
(br 14
(br 56 (k 7 14 0x4bd1f23697951516c255d1b4bc8dde48ed87462a2df2a32f46ca8caf8ea725aaea6a4d6ae3052fa991da8e445798e97c4c308ea46d2647d3a41caf37cc75d92d8592d8adb4385aa519822dcafb58cd31cd555dbe3546accd0f4b65e2ed453549d31e0f3d2ca9ea5263a2a31e16264ae308c737d76294ff551926a96e6d9be6198f25) (k 7 14 0x8ab7d2f25b1f1ab311225293b3d2369792fb0ed449977550fe5da2a4edb45d8fe4893a1fcbb4549db6e444e97631caf19adf0b8a61fcbb276c35b066a149d264b5488c72ed8264a9c2edc28e9872525e57a1e43d8f13))
(br 8
(k 7 14 0x17499354c11c26492260db44e84eb7eb6304df13b2f2fa273d1923c91a4893b2508d31d4e37cdb49863c7d3a0e49d18f5b5457643d2f8592d8a8528ba5eb55535141457a549aa669869d1cd2931e7a294751fc9d18ebb25f0b454b59462a5be60a5e4bf6aa4a273dce8af41cdf31e4a71)
(br 2
(k 7 15 0x16a33499114a52d52246a9c4c982bb1229d0a76aa8a6385d985654ce3629d25948c718ebb8fa2a31e162943346926d1a5e90a4c94a61b5461c6c6687a4949817b3d66976df1aa54b4cc307941d514c5aa8db1c5e9aa4cad6518a3415be97a379d4953a71)
(br 56 (br 146 (k 4 8 0x2bd072dcdb1824e9526d9aadf30cc7) (br 170 (k 6 14 0x594699866114f3d4a4335311cc9b6a8d5619926dc7cc74546198f0b15e8398e6faec4898229479244c1668aa4287a7f) (br 206 (k 6 11 0x8d2f4751fc8faa29d1be63aec97c2d15131544e1625aa51982354a31a66dadcafb58cd11f53a936b625576f8d54a50f1ab334b65f3d) (k 7 15 0x4694a5ea9c355be6da4c48d8e69a748395e6f98ebb23e87a5f0b24e91a429aa761687aae93a96c5469a3e63898b12b8aa26dc3cc76a946608cd277576f86aa9ca31276a9a66dadcaf05eb353a2a49926daadfb58a72649f24cbb304c954cb716e85b4c85b6c53976c7838265768f2264c9c252b546985ea7657b4e1e9d2bab48e196ca65f3d)))) (br 146 (k 4 9 0x1c290ad4852f44697ac910ac1244619aa9d) (br 170 (k 4 7 0x304932ec6489960885264b530522a718f13) (br 194 (k 6 12 0x9924e8e8fa167511b8d54565275150e16aad62449d6f8c14cd5143d2d9789d2a270937495b470a9e0f3d) (k 6 15 0x52a825ea64d5085311446911ae1324baa2a91304608e16aad62449d6f8d52ad292765e2ec9d2a270d256d1224ea9e0f3d132385aa608df13a5d666b4abaa8a1e96cbe7bb5))))))))))))))
(br 71
(br 83
(br 68
(k 6 13 0x43c4d1d37ce1244a509322d7a21d76cd2bc859525d96ad313ec70d3494c75795255b6c214932f5aa23e8ab34a53263657a4ac3)
(br 50
(k 6 9 0x32443956cd2be85b7c66adc548e12ed9a24d0344d6a64b4c66a16c710e70a26db0855e9024c8cd265224e992c3)
(br 56
(br 109 (k 3 4 0x2bcc72dcc3) (br 111 (k 3 6 0x875e982932bd0b) (k 6 15 0x21cde64b342ed824c91f8da4a25cbb1fdaa64b0c8592528d86af10320dc26490e2ed86b7028ea8a7acd819272714a8710a819265f5b95e3558664b4c2bc85618de3d9134fa16c7)))
(br 38 (k 6 9 0x13a5291ac91e44996e528f25ab046198e929825aa44489aa469922ea045499a6495e3052535586304793358e24cab42caf6f8a9355b67d) (br 32 (k 6 14 0xc9304d525aa8aca5ea528ad548f95e8197ab2881a8a2b6d1826acf464c943da161463caf48540cc961956579be5b8d5325b62bcd5215a67d) (br 20 (k 6 10 0x384a53044cacaa8a2a5e93b6d0c294a2b55182408f24293b3d192578c12dd1b35586214af6390b6f9b67d) (br 14 (k 6 10 0x6a9265ea647914ac910a368ea3c96a52b046198e579825aa4440d6a578bd2bc6ac5c6ac7d8613a8ab4d6e1bd0b1ec9f639472acaf42dbe2a4d5295b67d) (br 8 (k 6 13 0x4a4bd5955145431cc32f63e2f616b2881246a24e8c18adb4609aa8a86aa36ab852b28e9c248c9430cb53060630cdb498c730d5e384a92dd7a7d) (k 7 14 0x8d4b5292f51519a5e99237d826a85d2f5c33d12d30a2a30521505311e4c92049117ae19ee14109c240922246ea2f53231d82274816adb45790e61a3a709232503ca4d032756a2655e2f4af1ab171ab1f6188190a49b4d6e2f4852bd8e51cab2bd0b6f8b730db67d)))))))))
(br 137 (k 4 7 0x1769f2ac929828dacac743caf) (br 146 (k 4 7 0x45cc31769095f8aa67272671d0af8ba0ee1) (br 164 (k 7 13 0x126c13848a90430982709224d1263a93a7d1924e96a529328d922709aa89182708c1384912685c648f21e48d6093d275c2488752ec822449a2949146ca3384d54497c2ed6e49d453058e699b6579be71) (br 182 (k 6 12 0x2ec5ba2e63b54a312749b06519a681b7c639a640cb5a8f235da17071763f8ea4ea2b1b0c76a946146bb36cd38390b2adbe275158d8a4b0ad62bd036fa36170c745daa2ecdb34e0e42dbe456365f) (k 7 13 0x11b37c6f9ab552068fa5a5e99431d176aa366f9346a9be890b6698f26489aa5abbb346f9aa94cc4aeb8494c749a12d6695f4f1ab31243274773a41ca3304df3567a3e86dd0c9934ca31b6d546c57b7efe71))))))
(br 68
(br 83 (br 97 (k 6 13 0x31c20a6f0ee969fc9f938852f52d8b93145498902a8cf494c4c8713aa38788798e1fb350536ca38fb54414cd939318fa1f1b2bc8ba8e3564f25) (br 109 (k 4 10 0x8988547d9a4894a57b1cab2a4b5) (k 7 15 0x14ad516a549765eb7c9ea5a44d7ae110b1643852645906d5085324f645a751b5e90323f0b03f6a9464ca1c6a9bd1b5db346689d4a5beaf093c1c9937d1b90883a94f20c64c8e687a3f0b51c3d93239a87170f641b7d1b66840b551b898c935546c708db34a95d9926396ad3))) (k 7 14 0x3547b264a31325a871205aa19a8526290af52d8d91713d46c71926d861a4e9893f1b638c74bc7c8d9b70f26293a3a3f92e21c7f6685252591a2e85aecb5639562ecc7699b7070ab34e0e5d9466dabc6489d5d9322752d4c4914856a5499adf))
(br 65
(br 83
(br 50
(k 6 11 0x2ecd322ec736c3fb0c609aa5e9744d90e899860e53d1d49d4a4bba71866998e6f9cc60a263991b2dd8643a7c30952409226a982b51224756a5e91a4c93ae1)
(br 62
(k 6 12 0x6acbd5f27ca2c2c8fa4e20b1f4a63692b0caf19a6a986b715e61a7a8ab4c0de6fb04793257a27e3e304914287b2d95ec7252639aadb)
(br 38 (k 6 15 0xdf102b75857517b25214d511f6195e5b8d56f98ec119a43c972ed1f49d1b49586578bb5b8c92449d69840add0b6f9b6334db2458e71) (br 32 (k 6 10 0x855d4c1354428bd4b532609296ad54454816adb442a526acf46496b251aa638e618ebd0c2cd456aa1cc8131e7a3551b31c73b68c12a64a71) (br 20 (k 7 11 0x1ccc32bca5384ae99a5ed54429aa2048d1b6abb50e6579c2528744e90252cf4528cd24cbd4c9aa1b5836d1c236d4a8e8bb2dcdf16ec336cc79e8c317aa51aa638e6cd386aa3549d1ccc723f1b456da71) (br 14 (k 5 10 0x485412947916a52b046096a911aae10e646d256195e5b9a6274d56f9b62458e71) (br 8 (k 6 9 0x3045eb545297a4c9826ad543699a71206578c337cdb31e3e2ecb730cdb37e164d53b8adb4578c79992f37e1694a2b25) (br 44 (br 146 (k 3 6 0xaf30d5947494b8491) (k 6 15 0x17485264c122ad508d1146d324c12d4c212acaa88d594a2b550c92f5564093a37e8a37d8e948e16acf45ba5e8daea42d51456c24c8c7608c14c4e1205ab6d)) (k 7 12 0x1b48d18ebd10aa8b351510b5d96e3549d6f8b7619b663cf45e99a8a89d1bec7262529c2d59eed485a5227ea2b2a2a1325297a2eb54811be9d31e7b9d0cd1b48d2f5aa3993a63863c7d158ddb4608c1a2a3a489c325)))))))))
(br 62 (k 4 7 0x37caf8f9fd0b16e57a4c639869d) (br 50 (k 4 6 0xd32ec60976df176c70e153c6f37d76b7) (br 38 (k 5 7 0x60b1caf1b6df1766dadc6d9766395e6f840b7cbd2ed6e71) (br 32 (k 3 6 0x10b11f1bd6e579bebb) (br 26 (k 4 6 0x5db1cdf18eaf2dc5b95e6393a71) (br 20 (k 5 10 0x8124c57184751fc40a74308ea3f93a858b74ee2a2dcd537e7a2bcdf24c571847faaa4a71) (k 7 15 0x47c611d4932750b0da4ea77150b737c63e4513a189d31c6394e0f3d06f2bcdf5d8ae308ff5524e83c9448d51595764993a37e168a863c1cd513adf9e8af37c40a4c571847faa92942d159296431caf37d7627abb184578fa2a2ecc336e1621caf37d3a05037d7751176611d493275651bf0b13b15b68c146f3a41cc12dc5bb54df9e86faed290c22bc7c6ac2d151feaa11))))))))
(br 62
(br 83 (br 109 (k 5 9 0x81264a52bcc718e5495ecd30c31dbe38a4a97956c90612056a428cd2ad32d5) (br 105 (k 5 11 0x8522b034e9028d9aab70d546e1e9f8d58bb0c61abcc70e142dbe5949d5450b5b946205aab5) (br 111 (k 6 11 0x5d669c2b709d64946a92bc97a0a90ad455a3694af42068a16f3d9492f8d881add56c110e2659a2f5c251b543d9563349185946c7) (br 91 (k 4 6 0x1ab0f57c9f2bf1710294a366a9471f) (k 7 15 0x22e8fb04133273f92e8f946214bd14a40a649387b541d49d8faca49e2a94a1f1b4945bc8b47eae3dafe44d575fdaa0799eace9090f89b0e30c9ec1a189f93f1392894b0cab8d87358d0b47d3310e0e3049d234d52b2bd51b1c494a36399a83a5eaf))))) (k 7 14 0x37cb746c24c8d325025eb5437e1649b041926acece130e161fe2a16a649aadf34cc3498ea384914ed2441cd537c6185a2a3a8b71bc7f21cdb2bca54986194ab731cd32a4af4e9c44ea52384c3858df8ac946395f13))
(br 56
(br 83 (br 109 (k 4 6 0x839be92b1c5b986d51ab29) (br 99 (k 6 9 0x3246312c3999a579ec489bc529225790737cd566a270b1612f5824c9aa4a63692b0ca28c99892261a269f) (br 105 (k 6 11 0x5d8b7428b781a7649a9410a912756ea913220642a929d46cd55bb34af09d6a94692a36c328a8d9aa4094ac9) (k 7 15 0x89b543549d1ce2e47e16cd102c912d0ff2725b1f09366a7a43c3daa43cbb49e862f4654c89d4a51f51869c738fb34c90cd325318fc3d298d8c992b0c3859a4cc636a9920854ea36cd354c961adcaf2361269146ca920582578cd5e9762047346d9226c60849aa47364b35aadf)))) (k 7 15 0x57b1cd52dcdb30c132b734caf6f9b661a4c3058e699be334c35495e7f15e6f9d40795ba94bd639a634d5e06f25d050b48d66a4ab728cc734ca96fa742fe89b55432652521ca38b89f182619924fa43271ab1f5b8cd324d38384ca949d334c92f58e5795f42dbebb))
(br 59
(br 83 (br 38 (k 5 10 0x8130461a7c7317a1853ae1122b5192408852f47524c79204b56092259) (br 32 (k 6 9 0x995d45db04d5182948816a8bd234cdb0d54609ab6d102949ab3d1924896b251326690e30d3e244e6205c22456a65) (br 20 (k 6 11 0x324612744c8a5609c227551838144697b551aa4c9c23c9836d09d39862486ca70cf40847926481305368e89d7099a1cce127d8665) (k 7 12 0x81274912d48d0e16691a5ed545d4922f532384816a915608d351c60aee0f6d0c7608e16a9be97945354e183cf416a3a2f5c248c946698231c3fa3ec3398c336d3e20473304915a8cd234bd275c26513a4891a2f48daa8d530469a8e5dc1eda384c32464a1869f1cc48ad45eb84ca110cd294bd4c8f26498248873174b51224c91a4eb84ca1d)))) (k 7 10 0xb737cd530448d246a9821e49930491a4994309822751b48882244c126885b7c6397669c1c8fa2b1bb685dc1c4eadb1b1c343c897c94a2a4e8bd304b24549d149151029d1a861c2d294548217a60b1cd330cdb26c946393e8795f13))
(br 83
(br 38 (k 7 14 0x1be490845e98e6197417522648c95a97a5491ab711a7b2144696a308da429c2d51aa70a04244816196e244cd6f882b0d132f58ec108d1b47524d925e96a5290a7086aa94c9408c3275252d522334911aac32bc61adc3c922c712e5eaed8259) (br 32 (k 7 12 0x2049119a9697a9916a64dd46396e6f976c13545a97a4288ab34bd4ca5a608992f4c1324816ad54409222f532608c12f4816adb4639563050a949026acf45a9aa64c944c91a5a891264c12d45a982318f899968b5304998185baa4e11c2c13350a37cc9132b70e14290e4c8eac30f25a91a64b1d7a65) (br 20 (k 6 11 0xc9204c117ad52ba455516697b551c2125024c9aa60db422c7966863b05313846aa054a648cd354c94e97b3d09d2f4c14da3a324bd2751d61831184732147910ac1668c12f4cd2648d275c265) (br 14 (k 6 9 0x2d46696a61132a09aa513846395e5aa44355865796e2649163976c116a52982c9122245862a4793059a324918e8d5264c12f5c265) (br 8 (k 7 12 0xa53549d2d4bd234ba8bd4c89120582384c1204932f5ab6d0da2eafaae91a0f248985155459a5ed546097b251866398218c8e96aa330c730da4e8c63e2a4999689d2a4b5264c18186a8dab5334c930c99498c13857a65) (br 50 (k 7 14 0x30cc718ec10c799aa62191d2d546398d5618a9234b5274631f0c131cb62a481234632d1865d9c2184792a461a459a34cbb5a93260c0c244e160a3a2dc91174e11e48d6693a23a4eb0cb73055285192469321b4d55aa4c90932288428eacd609c2bd) (k 7 14 0xa519a91204e12f4c92d44b58e5b9be5db045eb54354c196afaae80f48e11ad5708e66106d30922254544291b516697b550813849124821ba857b34e124cbd4c840b7cc331d156088d24cbd274816adb45ba5e1be5bc84911e59a7097a648c328adf10a83aea2f6866fb1d82304c920531385ab3d2428995e439862f6b28e8bd7092325)))))))
(br 38 (k 6 9 0x2349d20f1d2f44e96a5ed24249aa2ed836d13d5d8c385a528a93b2544c6f9828d8bd6a891384d50fe5db069241cb737c274a540b54c1b68b5324c12f64a2be2659) (br 137 (k 3 5 0x2762757ac743caf) (br 146 (k 6 10 0x121242b5354c12f44f57685a528a93a6510230982234992f5c2291926097a1b51d2f49d328d49e93b30e1694a2a41) (br 182 (k 6 11 0x17a5291ac11aa28e5bc550b2edbe24c9d34c3564685aee0e1d49d13b65456365f0d51953d1d4609bebb4551b2f9042f50b2fa7a8a93a17) (k 7 13 0x2970ac13843553a2bd265d85db1c5da1649adc4e9465a976df20eaf1a97c948bb30a2a2f5263fd5483ad66acf430982384d52f4c11266998e3f92d2f4cd5d8611e4a92453b7f115818c331e5a9d8c15e8913053da4e8cbe650fe30c5eaec7f1d53d0cd5d8bd3a994be2163a9072bcdf5d97f460b9042748a8914e8d4be41cd55ae7b91)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, false), (140, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 1 := hmem (81, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 75 = 1 := hmem (75, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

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
    ClosedState 115 238 (0x30040000000100000000000000000000, 0x10ffa4024004000000000000000000000) ∧
    ClosedState 115 238 (0x30040000100000000000000000000000, 0x10ffa4024004100000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 158
(br 99
(br 106
(br 78 (k 6 11 0x2468ccc4988ab2dd22244d226cfa43c9c8b9174ec674391921c9b42d5621d7a36cab2f54e59c4c51916648de439314557a28d6e28c915386f59bfc43c8f36e164d8fed7) (br 94 (k 4 7 0x1a6aca33151fe44a470b1fe6ba9cb7) (br 30 (k 6 13 0x13e6d956a74551f42c691665195698a1cb7115598c92649f17d4e5bbfc3fa628f8ab2ccd36c86b1048cb6cbf53a9428d4ed7) (br 150 (k 6 14 0x10a3ac2c7f94aa714ad91ae21459204d92254a2a8d2a2999aca624d2163fd4e6c9594c49a0d14e6c99126a621d) (br 22 (k 6 13 0x2cc4f90e519325296626d56d91d436cb39393149d0743d25a1a6a38a325189169a9c2dcb3132a7d0925464a4a3f39b893952d3f43f230b) (br 14 (k 5 9 0x1590ea109546910a2a8b2388d2a55148f9134ee2a26cb7829699a9418c9f531) (br 6 (k 5 9 0x44e16ab1571547c85a2a449b2b31b28c87d6a62abf10b464a33e9ae42dfe48a9cb7) (k 7 15 0x66565186b3270b32a90f1316eff35c3a8c26c8643a91269117465153fa3e2fd126ca94529b3454c41acbf06b55b6d4a7f8a56ba9c47cfe448618a9b245455d0ed95f87547cd96088990e518d687c2d3155887aac8334c419a66b4144f2fc8fa32db1a6a35396e7d))))))))
(br 96 (k 7 13 0x2beab194a32cc712269da468b96e32445a94b74b4991f62a7f0734f95e44d56518ab5991313264a6c632ac8b2ccfe1f4bd0fa414da7f308af0e6c1a67270fa33a871335c2c4c90b18c3f528a54ed13475560c6078563f8e28b1ae834fa9c20cb323e4e194991b47d4d8db27c995954da18e2d9) (br 111 (k 6 10 0x216ab146418feb72eca70c98a8ada92ab859374488f9e5052fd7610cb353a943886b2aca385a325baf45e9094c492a725ed65fe5b8ab28d0e5c53b41487528ab28daeb1) (br 91 (k 6 11 0x1acd326885b591e53d235ea7485a3e59906b591e7f1361c49b5e84faf612bb13927d2385a2a2b6a49e46b41576a509d23d2743a121348f578812147710ed32e2db2cd4ab1) (br 131 (k 7 13 0x24655a74bb2470b29c0fa2fa153a464d31c4af23ca3538ff5da16c90e2909b63589923c7136cd32cd4e29c9944853a645e9c5762cca78fa942cebe2648523e4e2968669b640aa98a1499262717f949474554c509264a36b8a334d0b23d5e25a9da0a8b9ae8523d4ab1) (br 146 (k 7 15 0x57a3ac9154858feb12746d0874d9a6bd0699b49d58816a12489129d475923e9195ed9148d7aa308334d7a5d8bd21d625784ea3ac93647d0e691af5465311e439026c9564f99c4f848a3d7a23d62710da3e88929d7a3a857a126d47484a3abd58a6409a91475929693245d2d4551d4856285) (k 6 11 0x599f5450ab414871e4fa216ab22cb334c7a26cd38e8539e50536a943a8da8e86d50c6568612b10ff589926d8b14247d85936246bd2048c97aab264db3647fa3a8486d98cd36bac686a3)))))))
(br 95
(br 106
(br 138 (k 6 11 0x16dafa92556a4bd274c58a1aaf1324f3fafa927d0b749d4992a5a5ea9a3068691286ab94387922a50c22c8f24483f9d4a51952375) (br 108 (k 7 14 0x415172550f049d4132a1c5a24e872a9074d9fe2e27f954c1a287f22dc24d28a98a0e7f91741dc23d11393a468f9fe8b9458292357d0545e7222f1381a1e7d09b438e221d054989b55927504ff4d5029d) (br 143 (k 5 11 0x81a7e7f274c11fe81a264e9835724e5e92e6faaea5a5a81a450f1fe9da32a3) (br 73 (k 5 11 0xb0a72d8ae3456a48c9fe87db4c8ae2691b683a733122692a0a911227f94682a7289a1ea7) (br 68 (k 4 7 0x488de7d2f4186620c253cc68a349229d) (k 7 15 0x4650f2628990c899fe6b9235b16e4089b43d1c5191643cff49d3a297322752260a72a71164b9822e2b0d14a296d0f4e9344b9825192225cdf16e8cc3c6bc0c5bce53a570d322c732d9358792221ca53fc91539844889b2453a6b18248863244928be89a6c712f69ca3248b4d3a7514a4e5c248927665694e5a91369da4eb8d144eed29c9a435a0a911239ccc53a7f))))))
(br 96 (k 5 12 0x8bd1515649b24f9ae6d9ccb7075584df8aa8a5d9b28f07f2dcdf539766d9b2ab) (br 111 (k 6 11 0x1232622c5ae23e83ac2a59d9c3532dc588e1425763854eab11e4da325b92735d095e8559fd6943d520da879570958a7424ce6558b7324bd4e97745) (br 91 (k 6 9 0x24e48aa4a72c44e9225e9274256b5894ad31627f95647a3ee11523f9467094a1369d58b5c879273f946c9) (br 81 (k 6 13 0x9d212454692a5fe488369fc715789d1ec754db24245927f8fa93152d734c5392a6cb8422c7b4da3238926549a6539c2bd) (br 131 (br 71 (k 5 8 0xd91ae54e9a919459cd24699b2366b67113a6484224cd32ec9d388e134e9a951276c8d92edaf25) (br 61 (k 5 10 0x24cd32428790f2b90f32d4c24d5b645496c8d95894eff12d27c7d6cd14ab) (k 7 15 0x24659b24e1364d32c6819a61957758cc9364af3853ba984856248b4c24caad38ded9325fe29c933fc70b64bda28691d491212b12f53a710e26b8698872c46f6c97a649c5fe43ea6364d72f4dba29563f1b25d93a0e19292a8106f6c8ea49976ff5149d3895653))) (k 7 15 0xc9364548fe699c21fcd33876ad192740d0fc89093fd0545d1d43eb6274c9a4d8448c93649c2699b671123589525593e49cbb1fcaf649c21feb16d9a61957d1566d27489a124ecd5b32526a939a6708318fec936cd3364e192d3436ce2384a5b090f49d03a68d725d5751d1749cff92d0c6b9b6549c26984d1b458a129d0b14e8db1d1d64b39)))))))
(br 93
(br 108 (k 6 13 0x1053049b2949288f328d73fce151869952ff35caf839820d383bfcd74284c90b073054a3d082a5ea6b854325ea1a9532429593864a839826d09f3fd1e528a5839824d) (br 96 (k 6 11 0xdf15e8f057c14791ae4e8ea2651aac4daa65599437a461bd1e0f4bd1a52620a908ca4aa3c855b94ad7) (br 105 (k 7 13 0x2c49f12f7fa8a40a8647672992743fd7a4993e8f0498ce4c9fc4c97a972bdfe45cbd2a68a4e91f0728a4793a97909495157f893bfd3edf13e2c4bd6ba121528112c5727c9957903465097091718c9f2724f9c2810e17f95d4ab7) (br 111 (k 5 9 0x2dc28e122aeb298ac482a32e10ea499c25eaa482a2aa50712a44b7f8e62dd5e1fc7152936c9) (br 112 (k 6 11 0x1452c45b2c206881c74ff425179ca9ab708fb7b13251125bc9ca9a51368aa3aa8c2268b9ff6f368929b5333294a01b1299) (br 100 (k 6 15 0x15234ada1fc8f20c855b90785a4e23c54a8c418ca5eadc822dc96ff44c28dfe8ba0e730855b842adc6f7f8fe2dc854fa6c1b49d4790b2ac9f838414619ca0c712149d5babca5) (k 6 13 0x14685274951d49306d2764a18c9b155094c453838632749b51832d4c1b5021e8cb610a29d3fd6e475094cac48387348c63929073fd325baf41b42d134ab9ca86978b1428792c4ab255452060ea5)))))))
(br 107
(br 96 (k 7 14 0x27c6aa94b72f4529165787b5b8654f8df10639a5caf3ac2c0f36127c6f14a5b8de83478836a8ca0727b3989f2f4a545946a70db5f56128d1e17a7315e8a2947d4b44ca9a3d20abd6aa4c4984da3d4ad9) (br 108 (k 0 0 0x0) (br 87 (k 5 9 0x952143d58a0440c547d2ac2691e65c8f709529d) (br 88 (k 6 11 0x26e5593adf12e2aa3c991024293a146ff10a811369db5841a149a20687ad643d473754cc63fca324a9dcb841936ff0db29d0a815286d9fd0f2151eb7) (br 105 (k 5 9 0x9313b2541c9913a119328faa722e8ca75c25e94ab7) (br 91 (k 7 15 0x29c519369d24c21c5b26cdb4e90a548833f891415264d10f65d3a30a2a858e12a4a320cfe1464195649b849f539e428d262a49f2454e6305189e6f9b7034e92f27d2640d4e85dac2a41ed3a548c64d90649b852327e0687a3c4290b36cfea5) (k 6 11 0x24c4b93e22d0f55936d51ecaea8e4b87e29887484ce3dc944954d3541d8584121dc22a89354b7c496164153b070554b93699)))))))
(br 109 (k 7 14 0x7315213562ff2747f95e1a6ff15255cbd1e2a4a527ca72ccab8389b244b32a50f21ca713a36abd460834da7485abc3e95ea729453aac52936b16fb242693a53922214a30978594e4eb4d6641d56d514e3f8e14e89d589aab7089b563e9b8a526e47abd138592750db2c1) (br 105 (br 91 (k 7 15 0x23d0eb1c75314244eabc7fa6293a123e84d13a8a8dc8f5790b1027fac54b39212292aba5aff4c527426739110b7fa4e848fa2d6b1579172f4a70aeb152d94474909f53a8aa1698a4e849225790b52840a94af0ec65275634f0a55388f499629f0549226529457232d523d4e47493a971725e6ac653a2546527562e1) (br 94 (k 6 15 0x3fc7723c9f092b7d2f7f9aa53c658391e23cd54b8ff324935196611edf2653f0b1be6a947150a343d1e384b36f92e9d14649ce121dbe37c7b45d3eb1) (k 7 14 0x28c931aa47946a737c9f04393ed528e1e4b8398ae6aa1d0b839be37ca30776a992529322652e4fc2c8aae64ba62897f93ab30df2329d3642053a6cbfd3b226af90252925b8a770b14717649c24f932af20e879374bdbe1be838f4a54b44d7f93a10b0726e4eb7c2755e5390e4da8d92b1))) (br 96 (k 5 11 0x10526e6a9454dcd52acb7528fb2714b3b2168f96e2947d49a6c1ac8f8594eaf) (k 7 15 0x22c9327ca326c65d6b23ca53f90b1ca3213c9f1f536ab09ca4a2b858e22747d4dabc53a3e4988322c9b24c8f29d3aa91fe3fcafcb8ab194ffb5adc4d9fe5288f926539fe92a32e1232b5cc5272956ed51c24d94ab30a72dcb39390b455fe42d0347c917085bc9d3b3fc5bc24a564962bd))))))))
(br 146
(br 108
(br 78
(k 6 13 0x1d49326c9121daa26ca955962bf0d523ca35f9525395657b246a94e4296655962c714e5496a5995e3d87b6492658b4c588f6d7)
(br 62
(br 107 (k 3 5 0xbf2bcd327cc7) (br 99 (k 5 10 0x21cdb27c1b6bf42cb36a94660db42662684df52d) (br 105 (k 4 12 0x4393e499b651afca72a49917e9ba0eb3324af) (br 87 (k 0 0 0x0) (br 96 (k 3 4 0x9389936bf) (br 76 (k 0 0 0x0) (br 100 (k 1 1 0xbf) (k 6 15 0x338a39038fa0e9b384839b7bd6b44d9c39d1c38d13670df5aa1aa8db849351afc4f9b6a9070b547b46ca35f94eb3))))))))
(br 54 (br 150 (k 4 6 0x5b5592dad74c449a44e1) (br 190 (k 4 8 0xe131c63b5cdb34cb50932acdb4795383afcc1) (k 7 15 0xdb34caf2d4c709b6396a9918f1b1ae6397e67132711ec35ceac11ae708b16396a13e579b670a3c1c281b0aa68d98f075f9834d2da55a365b58e6d9a65a91b31c63c1d7e60eb44c9822a68d98e9bad39918e81a6e748398e5a8559b68f18f075f9838d))) (k 7 15 0x57b1cd70bf6a9825a81b1748485c7c264b12d55e182992c4c76b923071222fd1f4ddc31b4542d51e5a4e23d982228acc9d31385aa15664a3c711ec5da12489ae851926db04e11a63047270a544797660ad4283272aab25068a988bf29cab2d50b70b569a1626d956649c28f304709766d982b511f4da6270b5435cb534cc736d1e609ab2db69072d42c50a609c25ad36ba4d))))
(br 138
(br 107 (k 7 13 0x2e4d32fc468fa4e9821b49d13b2327d72b715d5c93663aac1f49d51a968990e5598e57d491465718424692932bed0a929d5f8ac9f572d5146388f62e4ff5b90a2ba3152461302ac864bd8e691b2a4142440b2a848aa8185531d09b6ce51a154412e65a4eac46f98e539625d9132fcb1ae92b48c523fd2e52c4898ebf44cb1162a6e768ebd) (br 111 (k 7 14 0xab8dc8f2ec589925ccecaf13b24d472430b3990bbd8a6c84952c53e325212c5132717a31d75438bd518c72ecb734c3d2e47d1b4bd908c92f49d588774abfc565695255d5349d5892742cd35e89d5e55d5a4bd5359309) (br 106 (k 6 11 0x89946549925cbfd1752c54e7e9d972aca2e34dfe292afa447f55e4ebf24eb735ac88ff5185f946ffac91ea594752d3313b3955c2a9233f47e262cd4b2fc85c4e4ec7) (br 105 (k 6 14 0x2f6b225a4eac4a9b6896ac4a92a8d23ebfc589925b93b23eb2af0b12fd8e2de4299c9c4ed437f8fe47abe5395e5f8c99f90b93c4c4e5fe9b8c793c2426d612fdfe84a262fce6b9) (k 7 12 0x478feff29cb908f4251a5e93abf2ac4693aaf0bd5facc93add3716e44d27424398bb91a8c992dd7a2da2dc8248a128d16ebd17284a759249caf0822a89720cfa5789f2f522750fa5fa5a7f17aa72e5822fc635fe1dc328497e8d4b4bd27562c7)))))
(br 133
(br 78
(k 7 13 0xb7146478e24296e55962c705eaec8f4ed92df10a3d8ff5e91a439263fcb95b962d30b726cb331e4e4bd334e5fe2acb389b544256248cb75c858dec7348d7a31daa9db5c28d6a549235c884a3c211351318d922a4b32dd136a9aedb)
(br 88
(br 94 (k 3 4 0x7f972d32425ca12c7) (k 7 15 0x7f972d3172d70b983882246853b8d72e4ca5ab1c3fda61af4d302838b59d6342a90509638c7b693469d74c903995e3b913133fc55b5d09638c75d8c72dcbb698635758d1fe4ddb44d8c69dc259270a34898715d96e3fc7f9c25bae5a66d830bfcb6abcacadad729a99a5ab914644c258e6d))
(br 68
(k 6 11 0x176e12d4c717653956598c74c8f631d236faf45e8ff6754d4b44d2f58e2f5bed50faae89a5eb2414eb56995e478af63992db)
(br 58 (br 218 (k 6 11 0x514e1424b4b628cb5a5649cc9f22908d734e822ecd7355c32d145b8b22b0a127099138479268e196d74518d337cbb97991a594589a42bd) (br 198 (k 7 15 0xc12d4914242d4a9505213068a488b55c941524b970cb43b8d74da568cdb55d24218264952731923148c31d829fa28c1356da48a1270a34609aa354c1146c735ed6108d731a267d2266b9221b69f5c9a65a9c26d) (k 6 14 0xd542451509386ba8d109aeeb446a8b9d2336d4841b690b5c91609aa599a65a84da3c635c8a35dcb48c8c734cb5968b6b051a2d4ab3069a6d1464391747d2789a42bd))) (br 48 (br 198 (k 6 9 0x134452149557460992e2a6a585aa7d21224cbb39873d3825513a2adac14fa468d0d7a2841b68fa5c96a6d) (br 208 (k 6 15 0xa2a9699a72d524dc51a59d4d41ad731b75d609928d0c6898ab21d1b7d14555d4b426da3e9b4609a66acb4638bba5a26bd) (k 6 13 0xd64890e4aaae516965849199a128d484255825c96a5dcb418db68992a5c96a6d0d6a1c9a3197690a26bd))) (br 38 (k 7 15 0xdba2a962264ab04e193a134d4848990e5ad746d12136cab6096a35dab2d0d65397631ce12ccd71ecd33562690af43556a558d52ad6e3553b44d822bcd36b8b7354b529d8e6486d2d4e15de34909b618264a1270a34d52d71a234fa368c1324e12d52dae9134857bb50a2b04e1296999c2d5254852d71a324e12d535ae8d52d4e1968da44d7ba1) (k 5 8 0x36c6d9a65a98c212ec326265da341dc87328b9384e2488d2bd)))))))
(br 143
(br 111 (k 6 9 0x1352669cb842e67663c9c479724ed4d648b92ddb663c24a985b976e1a3c6c13a96a1c75534bd98ac703) (br 93 (k 6 12 0x13558a2651bfd2345cb70449a4557f92722d414d87557972c9049a3d923386f24d46bf23a8db04e1) (br 109 (k 6 15 0x3fd2d63936b125aaf2a4b338463ae4b52dc63889b1d1e1f87fa3ca63d9035bafc29e4e9caae9989d29d8e09f5a94e5c97e63c9dfe49cc7838b72e606d50ff4748ec1cfec1) (br 112 (k 3 4 0x17a755e489) (k 7 15 0xf7070c63fa4649a3cb7246275a19c912a316623d6d1fe9927cbd4689d1fd3644d1b0bf58bfe6a21c8523e4e28cb314659ac47f5bb1c5f96e49b042f6266094e51a961a1b6a72a4a6aafc4cb91394da5aff4ec49c9d7e24e9d92d24dfebf2e5661fe81afc9b17f272e56ed5)))))
(br 153
(br 93 (k 6 13 0x58a26d737ce134cc1131565fe8d9c22f49d384c784a27490b783a1289abc608d26b8c935cd35797270d5c5b883d355d4759241d7a709be26cb96391d2e583730d3839c24be332d1af03) (br 88 (k 6 10 0x1b52d274839fea4a5ab71fe8d93a37ce15cb4c37da6bd0a32de1250c7128c8f898b98d8d383b1c44d314269a426fa5c9094eaba31e3ac9) (br 73 (k 6 14 0x26c5492146dbe4f94ed3324b9304ab08c985791fe9d69982b72ccdb09d5c88ed1d9f2775d6094b4bd2144d7ad7) (k 7 14 0x2f52d1bf1941c8e91346d07ae97a968bd4b44a2f49fa34722f49ba116996a6a41ebaa6a3a468c1368e123a70c652b41c9b8d1a66b946639b6908ff35e27792328d91e2dcab4e4b548d8e31daa0d57fa5e5bdec4756e6aad5396986394ec92e4df2ccb52dcd3355b634d3b31caf2e5ae9d15e4f9c2549665e8bd3543c946a76389d698c7355b689))))
(br 93
(br 183 (k 6 10 0x908fe51b2427dfe49aa65bb4c5cb1c2dda68bb845f92d399097096b9cb5c4796e1fd923257e608ff45cb76391b465be10a4796ed37089fa12311625e9cc7fa2684b844ece5af47) (br 188 (k 7 13 0x206a2ad2ab8fe51b24c11fe8492d27572c71fea996ed3384b0a0e3b97e918bf615c2d71621268b96ed31fed717a4c96ec730702384b7ab91348d074651db985ca3ac098270c6c70cfc63c269231d1b4665b47) (br 193 (k 6 13 0xa99265b8ff1a5535148f274b92de8ed31397f89d57972424b9a3b2491a7270884ac475275492f68ed71926bb1ac1) (br 198 (k 6 8 0x8ebfc69c246093269abcb9246d70ff44da66bb841a69fa68ff2c49faf96e35cc14c85bb4c96b5dc347) (br 203 (k 6 13 0x11d2bb2d1c2179be64e8454cff6b8b92dd8e69992b115e70a24649a62f5ae639729d0ace757a969a517adf327420e2b1a9ad7212e12fcd337cc95884fb4cc73251231cc92dd3b47) (br 208 (k 6 12 0x182579ae70a34448f48e934a0af43a9126f9b42dd92639ae69a752d09f2debe44cd75e9574b62e2f52d304d74c849a2e5bb4c6fb5dc347) (k 7 15 0xb9af4af525031b4ae8e12668f2d18f1d0ff24c9f698bd6489b63a2447549424bd4b44d103476c23ba0e5fd6dae1371b1474c9be4296eff2e5a626aff4245fa0ed72e4b76388d648639a68d23a6d1355d4b463af76a35cc934c6fafc6b89318cb7699922dd8f47d5ac42a4632dd926998e41cbf6b8d318c932aec92de8e9d)))))))
(br 78 (k 6 10 0xc735cbd17eb3a5e51848972d3318f659adc83a122d5135c9aedb23649cc755c9cd2d1b8e889913cece527988c92f4b531e121467348d72b1) (br 73 (k 6 12 0x1b557244b51be599b6699ae75212218dfc90db44e4e34e7e8da5b79149265075f4fa46d5396a3a2cd1a36e346d9a6892126b84dc6cff699b664972b1) (br 68 (k 4 8 0x46952d5324245aac72d4bd17e31d7a4e592b1) (br 88 (k 7 13 0x2d46bb1cab96a5198e31e9631c9923e4e09ad331e371d0b326ca7699b65b9ae27228dae39d857322f856397e8d0a72fcb92dda66d8bf2ddae22e8dd85732fd8e6d17e2fd8e2e4c78d8b92de0f2d06fa8da6639aebd) (br 188 (k 6 11 0x2346d166bd18e698f6598e135db64d0da5e88d5b55d2d52d1b4bd2689496a3a5e91a390d34f96a254e661) (br 198 (k 6 15 0x24f193fd0941d1b4754d2372d2346d0d5324c7698f639a265993426a5a468da252368ea5a468e434cb34f8952646d398db2dd6a61) (k 5 12 0x59a7d391327316eb52f4b997a4665a5150946c84a0f5d2346d4752d2f7424243bb1c6f2179275)))))))))))))
(br 140
(br 138
(br 141 (k 5 9 0xc72dc5f92adf47d631821fd576a94b2fc6b50d8e698aca97475acab96c9c9398e55ad6a9a6b13) (br 111 (k 6 10 0x2ac9d20a908bd43c9c911214d6daae97a9693ab9182af09d4b57e1f55d4b49d5c896b559d48490d857a48582d7) (br 106 (k 5 12 0xb59f5b561495aea35c9fa932747ec20f27d9adb43d2661ea6aa0df431eb2a0af4a1cb49aa829d) (k 5 15 0x42ad6b95d561295ae5d97a5f99269adc991720faa19fd2d2f4a763992c1))))
(br 133
(br 150 (k 6 11 0x2ecaf0ea30acab8ae450ca36397a979aa599a73b2b250e422dcc74389f68489978af31db6d71726a97a599761e4876b9b6e1) (br 174 (k 4 8 0x11f2e2709c48511399a96a0a7e97a3ec1) (k 7 15 0x99a436522443dae6da7e8f98e1ae611d4b28ea7d6f8b5aaec12694555d4b296a0c856e2569ad154b4fdaa97db45ad57a2890d16da2666abe9128d1c23890a385aa9d16599a7e4ed13908df2dd0713343dae639bec1246d52668abd)))
(br 143
(br 109 (br 68 (k 1 1 0xd5) (br 83 (k 4 8 0xc7388f6bf2dd2f354e1) (br 58 (k 3 5 0x17247b04c925ad5) (k 5 15 0x18242e356583ae48131c8f264a32dc96926df135b6afa96b552f)))) (k 6 10 0x28d2f46c85304274bb5b98249d3127e36c72624d95e93a76df1315252d9394a31b2d5f4bd5cb54918b35f52d2e48d2f45e91abf6a976e1))
(br 153 (br 78 (k 6 11 0xb74ec8eb24bd17ad731c6397b9d0b76997a4858e6be248e8d335d7270a1428d6e4bd3b6998e712262f5ae348b52f4d770a62d5) (k 7 15 0x474468da2d4c131e5a2dcd331d055ea3a4b4bd477424d0ae9925e935be1aa42935a6639ac5e8d331c9a368855d4c1ae8a523c609365a8e83cb7cc735d948291aae8d7968d331e3a611724d96623a5ca4da664982578a76d92d1b51d2f4c12bdae752ca37cdb304d731e5a2c27dae893468c78e9fc5e8d336d6a59854b54992154e890c7468713049914689d15055e9474be5a2f2d731e3abb)) (br 93 (k 7 14 0x1836d4752d1c2698df2f4bf304c9a39d437ca3b090a4ca242de8e28ee13890a9d1c25251318ed72e45fb868f8d13a52a267092d2266b9c25ce3437d262b93e8b9d48910a9da3e0c52982699be579c225489d85892149925ac1a3de49392d3891d4b50a31d3237d8223ac14b4d337ce1addbc91aa68b8c149d4b24e95a6b1b17eaccb68f65) (br 96 (k 4 10 0x82a2697946d7324b72ccdf25a51966c7) (k 7 15 0x16546c63af57d5746d16f1d14a5b9c2598bf4bd6744da640d276d8bd6b98e7131a4eafa8d883af489ae6af9b72746d2b4ee8a2b3274ec9d5245eb4b3143d1bb289d2366a2e4d7082e133a3891a44a949596b546396e5e9123aa646d9aa28c7b27d6e5998e85)))))))
(br 152
(br 108
(br 106 (k 7 14 0x2ccab25c44d56a5966c7145b6917aea6aa68db28d172265a59ad42349fa2e93a568dd16da26c87b286753b131134fd225f21ce126eba41d391fe70c3c438b5db5852551b1b45c8da2e879365a92a1a8b69a12a9aa3513574e11947a11a911545f21ca4b848da6c708f65a27e97a4e95a2e87db51f22693a468fa2e83d74fabf) (br 131 (k 6 9 0xbf35cc931eca9d09a3286a4e4853ed744dc3a324db268b51b69dc28bf2d4bb3252a2fcd770d344ed4719672ce8c75169b2d) (br 141 (k 6 14 0x2fca928ca7294ab2c4a6956c931ca687a5194d46a5abb1624394e4f9526998e649c4b317e4d94a2fca52a4b14f94653956649667b14d639525984dd356545d7685) (br 151 (k 6 15 0xa32ac11a1e8ea32a3c35ae851ee46740c7ba694d368fabf15e529466dad4b3117a68dabb0819474d575764e96685) (k 4 8 0x2155d0b5b6acaaece48fa134d1f52d)))))
(br 143
(br 109 (br 106 (k 5 9 0x59487a0f5d2ba8d2caaba96bcc142ce4eababaa5a669cd34bc87f0f6ca3a94f2d) (k 6 15 0x1b51f54d5c92a53a921f8a647c1ca993a968fadf246a9adc5189d2c56ec715d4e54d83a5e535bec9)) (br 106 (k 6 13 0x113414a529ca31273852613a44a34b94d5461274e9263fc4d2d1c4b94dafc51a1e21d2363952b313a4147f1848363adc4b4bd82a1e8da5edf) (k 7 14 0xb08ff5d95f072be54a6b2f176a9a6eb31ff1b16226caf5dadcb689b2dd752760a595053e93bae826ade9a4e54d969762dd275eb7c4b4f21895291a72e113628c8e93e8ba475f4d52783842a8cb314a34ab6bb10651ab6b10d65d9fd6e146ff21d530fe58ade3648dbec7)))
(br 153
(br 106 (k 5 11 0x5e8ca22493a6d3a49c4d2b4150714689c6caec8c8392a91a966da0b2d) (br 109 (k 4 6 0x18e6994eb71274b61e90a06df) (br 107 (k 5 9 0x29aff8ea1257d6187adc84a2663ce496aa65764687a4f0721e91a42df) (br 99 (k 6 12 0x2428eadd5f49d430df7fa769188ec8459977055b9569d286939d47f1468911d288762f51dac8aba1a5ab12be939a6a7) (br 111 (k 4 10 0x48d1b4848da0eba94695a4ea592d90a76d3) (k 6 15 0xb741d3f49c0bb274b18ebfd4749d2b29ab0c3d6e162b70b75da72ff29d3f4de3629a951a54509d24e9aff5055351e0e9db4c55d4f57d5327d3f4de3683a4e8ea26e1))))))
(br 93
(br 178
(k 5 7 0x8da2e82adca314d7fa0adf16e474c942523839bf47)
(br 183 (k 5 10 0x34c8ba06b746c6b98ea314d4b4bf8db7c45d2331d4648d095b8b7294bd2fcc942523839bf47) (br 188 (k 4 7 0xd31aea7ae6b728c82b7c839bf47) (br 193 (k 5 6 0x34d0324284adc8b9fe63a8c5b9a670c6c8ea5a84a4707) (br 198 (k 5 7 0x97d34710e18da0adf28c8dadc42a468e96e6fa0f47) (br 203 (k 5 9 0x246a341cb737c324e135cc747881b5cc931d6e28ad731cb75192d415bf5b) (br 208 (k 4 5 0x23b2f41cdf14653d6e425bf5b) (br 213 (k 5 8 0x11b22e5398ea32ba96a0adf0892c4e12f546639bf47) (k 7 15 0x10719263adca337c5ba9c6b98e208ee23cdfa7837cca3ba9e9d2575237ca35f84693ab713a8f28cdfb08b737d61268d737cc235cdf3ad6c8991b14c6713adf28eb6890d2a978140ec237e9e28cdf5f9394bc852dd0737e8fb5)))))))))
(br 78 (k 5 9 0x10f415074ac5fc5c388ce3d90a47c4c81ac663a1f1d087adda65e9925f98e48dbeb1) (k 7 14 0xbd22e89a3b650d5699b66b98e6f984878ca83a264d10f2dca36997a28dae648b76385ec9d2d41d2b415236fac4639ae6f8c931d62750d731e2e34c96afe1e146d32fcd731e3a354a32fe2644d6d1a663cb49c98e818c987c7463a35627f0e1a68fa96a3a5e88531ca337d62890b1699c2599b66b8d751847b4cbd35d6e4b50541d236f9134adaa93))))))
(br 176
(br 142
(br 138
(k 7 14 0x236995891e50d46c71a62bc5b5a6a526d62b72a44d88326d6e45cb769946b922e294b963aec5d94695af49c94663afca1a66939365b94ec10c734cb9589522f7435954f27c3297b4d26e81a67395b8932669f11e3e9727fadd82d7)
(br 143 (k 5 11 0x1071ec852cca32dc839465bb6c49cb76d94e5db049916e16e4dce546a693b4d60e60b1ce1) (br 153 (k 6 11 0x31caf5350f1a65997a709b66bcbc2eca72c5fe87a06b716e448ff5d97a63a645d8d37fa6e879c24e5ab5755763c6c24d656b99263976c1) (br 93 (br 178 (k 4 9 0x2268bce54d50d4548493a36a1a273528b2b) (br 183 (k 5 9 0x51c41e8f3950d210a3ad9476b97e7086d2d545699832f28b2b) (br 188 (k 2 3 0x1274852b) (k 7 15 0x9928cc73042de8e51da65e97e709275348ba0693a9b5b6b98eb1127639c2890a36b95e5f8a3709a663a74b69a6709076b98e60e84ab86bd1d4d3f96aa2a8663a42264c1939132fcc73266b971463fcab6b9c22c49d699356398383132838b72bcbf304e135e5e90a578d)))) (br 78 (k 4 8 0x28ca72dc58b84b314e5fb6c49d62d716ec7) (k 7 15 0x384699b6639826bd947096ab2de46398412e7b2149910e5cadc87a8da66d859c6c8f272a32dd8e4e5276bac42fc5fac5a65e9ae272a363982750b76997e609ae6382de72aea064bd3b87b4d272fc93b5c4c9b64796ec7589fc28d8e8917a5b97e649666d98293))))))
(br 94
(k 7 14 0x11b4525e95c2c6fa4c89065a2a7489a3695aed1f5654911347eca23f65b690b47ebaac9322268fd269a44e8b092c4a1a5e18e60933455f4608993067e958999dd945acb7b29124ed361658a6e37e3e41ca30fab746c993041346584972acd357599c8442484d1d5399a568f9479385cc9d0935e826351b5f52bac86f982a19f450cfa5ce744d90826ae42439d5cb5235155095669b15)
(br 62
(br 198
(k 6 14 0x46d132b63049928cb746cd92166cdf49db2c84b2d2446ecb41282859b2a2d7493a5646aba2fe824aeb215695a6ec12de4315)
(br 174
(k 7 14 0x85a2e8dce48dd248dd0493a2e8dc1485a2687a37350c7324ea44e723253a2fcc944a0a8493b42505a489cc9d09a0c7c306268fa3644d1ba2a9247d1ba0ccc44d071ae5fc5c5fc7e7284b642fd1328d1b3566a20b475ae9315)
(br 190 (br 138 (k 6 12 0x30289a0a31185692a45197e14e55b1caf2fcc189a0b392575916b5b9565290a51932609b3211ae5197f41) (k 7 15 0x35c8fc4d2724e5c9aec5b02bba272111f9cc2485a8651d0b9cc148fa4284a0b6d04851385d967269d83424e1999173846ac15096c947b6d646f95351e7282d248d8bf47e734116556e26959338d913908931aa70a74afa0a610c3a10db63a263e121308724e91287654ab4161735)) (br 70 (k 4 7 0x6851f031185aa56521609531518264a0ad9) (br 214 (k 6 15 0x105425212673522e0b790a829ca6a9ba268bd96164d7424d51346d094853a11390d9505424324c137ecb395046aa75a18f89928ac125687a3eacb55b36d) (br 182 (br 138 (k 6 10 0x13f4e49cd2d91212a344d052569fa369cd64699ae2fcafd6459c4daa54cd45c94631cb94c8b735d82264c12fdb321) (br 108 (k 5 10 0x11b24295a2e8dce489a36b896546e43455254142417e63a7685a2e95d15ab05) (k 7 15 0x59517135192598d7609465bc8451c4d17b28b7354c130c2c2ccc185a4ccca929aa13a126a46f2284a429d1274fd1b1be8dc8489992709bf392734950509b28c9355414d60a1933552541425214e86acd7431f))) (k 5 8 0x51549614d527290b0b091b2a4b0a90c1499acaada4235617351aa9ca4315)))))))
(br 78
(br 112 (k 5 12 0x23689a2e59a82d31a66dadcd72268fae48ba266baec6cc1509) (k 7 14 0x8daca42d1b9ac9c6a8bf43c4c5b9beaf35c8995e6bd2493a374d5048dc8435caf85a068792f1c4d589a3645c6ac4d1b9c82fcc746c9ad942cbb6d46c9ae65828c92dcbb35e434508dd74aedb50553499d1521648bf2bcb331cd76c96b092168b8c647cf636d0e36d262430b47ca6a43335b86b46d755b489a36a19262dd7f35525055886badd1b16edf24e2ab9))
(br 54
(br 70 (k 6 12 0x53575514a5385094e4d0b1a236a68e335485055889c904a58a91b31c7098e996c91b1d5455346cc853960db4208aa4d915534c16ba8a849c265) (br 190 (k 6 12 0x5ca126cc5458a128a99451d0b1b664c7c11b288f14e579ae6d98e99305b246d2742d215656541549217395889aa72acb1c415be51b5c46d6252b4c8db662b6d) (br 198 (k 5 9 0x999b3214542dd1b4be4247cd984a924251b484bba28df2569bc6e2b6d) (br 182 (br 138 (k 6 13 0x15944caf5894a9cb1c288a34c857adca35894ad3052a04653fcab5b8f647a122dd722e546d7236d9) (k 7 15 0x5949091b45d13b2aec4d5054850f1a72744d17b28bb31cb2b04b72692144d05304c30b03ab7d7e37cb763882d9582648c72ec2230641949a9a27652686f96ec7324c130c7c43d659a9494d61617e63cd63e49d1b47e13a10c78da268585d9930b44d1b5951f908c78290b5969246d0b9cac42bca529cd734c9ca42bb2d45d9b699978ff45d0f29cab2c4c70e6bf1ee36176539ae5fc85494e582d9)) (k 6 12 0x20acb21654b93854542444cc72fd726ca1315121b29121c28f21507305b24850558a2a4d042ed23cac458984899a91f90a82848699aeb94262a65)))))
(br 70 (br 182 (br 138 (k 6 11 0x22c558bf2fbfc60921565fe7317e5996e4da1c609beaf1824c855639a62ccc117ed36ac4c2fca72a4b76a982d716e4158244cbf6aa943fd139ca9a548c76091326ca56a90509) (k 7 14 0x10b47d054d4648d72fe7236cc93898e272bf3d8ab31e361c24d886bb1b6ab2bd3224e95a2e87afcc7415aa4e42668a4dc5a2a94552c8582d912b85a3eaca921b2d51d4999aa13a12568da3e84ab2a4860c16438d1214c8e270a9247d1346c35cc7859b2a3a06366362dcbf144938fcd672b1)) (br 50 (k 6 11 0x4555b525211fea79361ab35899ae555650938444cd71aa6bd65098a9134151526cd7385634d22a4e515588354b120cd549c09394168a5e515366135d) (k 7 13 0x3660b45294e12bb3942420a1321082aca8abaafa529215260a25e99a361563f5d9ce140c77dacabb1505db04d54ce8a51612a0a922fd0544d81565094862a4d4639923a9c2589b3392829aa14529b3152728ab06ba226366b3055047fa2715424e10c190e169a4d))) (k 7 15 0x10b2ec6db64388e15650a2c5b10c4793a96a449aa2d4d56ccd442f03491b3411b238864b6582324c13650a2c56a32c846485d9b6d95e50a2256a32c241d47b609265b9a6305b229682db482e055918253966209a7132e5ab15)))))))
(br 182
(br 164
(br 133
(k 7 13 0x70ce515415091be8796e454b1c8c60a732744ca616284a732725b0f20b151792f355393054d20dccb1a4e89a1e8a9434bc97a9739624d520b4dc29dc2732d8aa262273993943918d537cc18fa6cb5b12a6a5e456724e505455aa60d3c4e5096d9624d541426b2354c15353997a0b2b)
(br 143 (k 7 12 0xdb4753b4246dc9ce11393058e5796e305764ece1425be9b1fe3051b63966578db18eb124d6e38576275152c4932edbf4f1096d9772b29a978c78d870cb54d477124d515ba8b737ce19c84e5573ec555d1419aa728d24e829c32d26aa0a74bd6a9650fb15475414b582bf) (br 108 (k 6 15 0x1765997e63cb56528eb2cd54517e5db842ed354ed377f97e17e5596669b564e579af1540d052366b9359393597c4c4de362fe5f092368a9830f) (br 93 (k 6 12 0x16ed72fce11325196ebfb1c8da4682b7cc930428e9a37ce246e7231d32104a5326e2d09831529e37d7e60de48d92789dbcb3a26aca0a2762b65) (br 88 (br 178 (k 4 6 0x29b094d45fae6c2ae33914d2657315) (br 183 (k 4 9 0x97a570940d0537cd0c5513099535a67097b1b) (br 188 (k 3 4 0x8dcad4f1bebf) (k 7 15 0x34cbf35cc71fc95a9c63efc4c946324d349cc75b915415be1be82afcbd17ec78d959475054d52de880d26aa6b127126a82a3a8aa6782416e217e5ec6dc3470df1e62a4cb13a121296a0a8ea262fd2b8d8715343293ab8ce45c9be998ae0c31e364ca2ac4aeb8d)))) (k 7 15 0x9c92d415aa60afc3557e599b6639dc81a0a87e152b1b5b89324d49adfd0515793a5b716a94d2550547493dc592535055c90555c63c6c2440d06441605691e4fa0c4914693ad52674211a96b546a9723f94ec71aa3a94ed717e4ab7d8315))))))
(br 143 (k 5 9 0xc129e209365fb1c5f91d60b6ce1324505792f65a3ea9a9aa2ad5) (br 133 (k 6 14 0x4ad4f26c638bfcb47d2f55b6f8d71f4bda192d684b197a644bd59a79379d1434be5b891214d5276f8bd5b89d97d3455eca4be5aa6a2a31e0ac112b26e5a9aa2a3e97ad5) (br 138 (br 106 (k 2 2 0x7d2b32d) (k 6 15 0x46c26a42df574559fe4393e5887a4e94351d354dd6e1cd4631e3637d1b10d344b56eaba366fb42909c43ea9a8ea5a992423ea3ac1)) (k 6 9 0x17926b6561484a2f2b1174757ec2d6d371328d9466f982bb1769d14646d052b31d2e241532c4cb68eb1)))))
(br 164
(br 142
(br 143 (k 4 8 0x49c4160ea6b1c9c98ebf3049aa4e60b6ce1) (br 138 (k 5 8 0x42d0c4ad6f4d0d35bce45e9395fa6e16252ce4a797f4d63c6c5eae299192c1) (br 93 (k 6 12 0x24c9f2dc3fcab58972d7296bd2fce10b7a39fe2c4bf93b2430a9a9cade64a96c7304a394351e4e89a46163399aa5765) (br 78 (k 4 8 0x40d27644e11625a9c33962464a145f97a71) (br 73 (k 4 8 0x16f5f5533fc699c31b1ff3916e59a64c1) (br 68 (k 2 3 0xc721499) (br 96 (k 0 0 0x0) (k 7 15 0x10f27cff6997a3257e28dae2fd8eb1087e758525563650b1699b66b8a72fd8e4d07fac5a66d98e6b05bac5a16997a6b8b726d8e6117a6b98e75107264a325c9f0a55cadc838eea725e6dcada65f8b92fdae2c49b2fd8e7f))))))))
(br 150
(br 138 (k 6 10 0x24e99127a18ff8d8699ced442b3a17f9d2f469a569a4c982b918eac8c7609b22dd22304d35c99432852afc795654b4149a3fc9135ca54697ad5) (br 143 (k 6 11 0xb91ab352361b658b1cbb8583eafcbb9a8c71856eff2964d51b3fd47c1926c994752ec681c9c4e4ff5f9b25e9aae1) (br 133 (br 135 (k 5 8 0x53463b7c55db6b392a51b05431b2364ca3b9132f) (br 149 (k 5 10 0x13243a9a70b6c0b13996a951969a70d6493e0d05) (k 6 15 0x25eacb5c97ab2b3bfc9fd14e12721624496a9cb4c73326a5acc2e6b659a4c97acf231fe5c9aab796b638394b21c95177671aa609b32f2c539b98db4bd4bc2891c1d4d4e53727))) (br 135 (k 5 13 0x31c6dccc890c23c829cb75ca4e529c2d32fcc7a3947adac48d982d9) (k 6 15 0x63aed331aa83b64ff40c31d623fd76b184cca53fcbd6998eb12ee9ea29c2514e1ad85dbfce16cc6c1774718eb108f2ed7e63b6636282a694dada5e5054db7b660f27)))))
(br 154
(br 166 (k 6 11 0x6ae44e1139c8893a5e95d1cb1a72b5c2c89a0b15c089d70e7470870a74d51d4709b26dce8d4414aca0b1524e958c91ee2b8324f7912f6498e6d9ab1f1a6639ab0bc09c265) (k 7 15 0x41d0bb55146cb54991aa389f442b120f27d6aaea302cab22386eb396245c8fa851c27110bc090bc89c2d5ce842f02cab22c6b12ba8e138e777a9d085b42b1504ca16270b233962575214d54e88490a6aa747a168ab2649d36975675893546a15682c2c594df38672b4c7c185695294f89cccfb7d))
(br 138
(br 198 (k 6 11 0x2f45f8bf4ad734a97b4d0bd37d573e957c2aea605592e49a1fe6faae7d6151aa6b54234af937699346d2b2b89f4a0d7637b5) (br 166 (k 7 14 0x1373fc89a0b3349c93a72bf4ac16e608b96ac9d394ad1f5f8d3354c1898b94260aac9342c5a663837e4f8164ae2416820f713504b90f5aa44cbf2ecdf0f582650ca34d7335cc12fd7216e30ae4914253a95) (k 7 14 0x7d304990e2245aa4c982354711aa38a44b10df3890ab94253a1c4bd368b2b5460af4fb9d2345d56b1475964f4324e81d05aa5d5575af16b7860c9e7648e6e5d45bd5ca3d0e6649d5f8f82c646182bf2c68f27105a3acaafd3d0944e375d)))
(br 130 (k 6 15 0x1aaba8e3454253a0e19c90a9dde8bb2fc5bb551a368c7364b14ccbb1b6fa4257b231434ce12709b31b18e6bc4c5355d2f6131f) (br 160 (k 3 4 0x574998d98fa374d) (br 162 (k 5 9 0x6c5751c215f93a570b1c333596fa21681a1289a37a1386bb39) (br 166 (br 132 (k 6 15 0x5fe068e859b3274fd3b4e53724f331471305bac5a65d98e998bb6cc6c6d9b31f286a9a7e9da729ba668985d9664eb66362f63ee1) (k 6 11 0x35cd91aa32982e091f4ad1b44f025508fa17816f5954eaca6910b4ad13699ae8f9aa5f86db288fafcd72edb2e1)) (k 6 12 0xe115f4ece270c24d51c249d133ea1260b22e0df58d0d942aea09d6f742657226930a6d51b26a94195850d4ab93563092268db8485a36848d546e2659582709f6735d132bd)))))))))
(br 142 (k 6 11 0x1152ee868513356d152ee867112b56d1f12b915c4e15bd3447d6e8aa6429d3743d17699c2454e15f85dd3c9b2fd8f1b1374b5a6649ae3fd47324d31fec75d8c93863f07) (br 78 (k 5 10 0xbd226918e199a2a10a8fe04e132833952856276b350bd8aa6b4120a5da134528b21) (br 94 (k 4 8 0xc2cb45362b41515054244cc84b1) (br 54 (k 6 13 0x42d1fc09959d2264a9322572315514c15050914a36cbf16234a540e6855c56265a68694d5a52973a2acb70b4691a8a6ac42d294e20d465255321d5832d132a69837d) (br 174 (k 5 11 0x46d175897614b8109aace462a49e3f2d0c736cd596c15090b4b034d385a126cd545) (br 38 (k 7 15 0x14516e82ab2856246f8b71d58e20a31c2d1f6db049192b859054ce2a8fb54999762870b24c8dac4bb4cc85a4f1f9691f41682182752142eabf44d05c0905a09945b982958a907214b53545b9ab813866a84d342e62c60e57c2c85a47339692d9aa12095c8b034d6862a306439d33a4551f6ab121bf0b2a4b7608852d442e5a3062a84a5484e169b8d) (k 6 12 0x484ca528c12dd2ad72fc428655b94ad30ea8a8655890e4f8655b94ac717e4ab543292a18e6b9aa391ae6a9d4611ae161945fe154e35d7610a1d0d7a6ab265255622d))))))))))))))
  · exact (br 143
(br 111
(br 133 (k 6 13 0x1366d95e5d9094ed27c99cd8317657d8cb714954d4e4792e5792b22d535bb465d8872f4c94d4cdb1a0cc9b06b1a762a612a312b31d7741c893865b23) (br 109 (br 96 (k 2 3 0x5f9667f) (br 99 (k 4 7 0x519069b22a87cd4b749c5194f19) (br 95 (k 5 8 0x26c8ac8c4303f9198d8311539d4d4b08cdc5954a6624bd1d84a9f03) (k 7 15 0x20d364790e5b9467f0fe611ac93a9c3e89a36a9a8906f96a82264b78c8b11bc5224684a9e93a654d4ec661125896c7a29c9b238539123a9625b2884ca9cb32dd061364ea4e872c4812dccacd2329384199cd54d9164cc8347a46578d54d546c9)))) (br 91 (k 7 15 0x384a710e5197e324bf53d94a693223b7b594e153d445fa425e98263ca45392e599364d2425194e5f95c669163d90e5f84db352f484bf53984a68a317d322fd2153c54418f6b9a469985f51936639acaf1464d8a326d9228d8e22ca35fa745993626d926383fc0d7eb1) (k 7 15 0x17e554bd58a42731aa5ea8cb34cc5a8c73368ec1aee2c4a52ecbd31cc95184b916355766399b4728ce6998bd3549781906870bf31a061ec631bd332ce775321228cbb2fd0e2b8872ecbf318c12ccf72f17e55d07668bdbaa5e4566a1464b98e59b346aafd754be32549c323))))
(br 109
(br 106 (k 7 14 0x10f28d3340c5b3f8be9747d4994d44a7c40c488fe81a4d232253eab87f27d6707015acc9f30e4eff1123f922bf093a6681a549127ca528cbf3fadc31a262cc3fd867f17e4dc4e4e232969367f99898cfc98d5d46a7) (br 96 (k 6 13 0x4be9e4bc5190b61328a6994831bd254d88f3fe560e46d4be3249d3f83897c4d232dd7e7f1214952da699b0b28e958af27c8f55c833389f494bf93897a7692c745d1f60e93) (br 151 (k 4 4 0x2dcaf26681b248195ebf) (k 7 14 0x81b0cc7083638a9baad61954b61d3ca79041fd4d1a59b2b26c618aacc5275060691a9abf464384caa7a5640d9a6393366d6fa6847917035fd844f91e7f96e10a650ce418a2aa96a8926d8e1049b648c707f81a4eb75fc9412242ace4e16ab327e1e29c9f8184ea4d6f5184d4e69fdcc6360c4ee7f53127a09254fd41a9abf0348d7e4c81fd0ea32c48f11e9b24e6549981a9c93add9a28c831075348d8f07))))
(br 99
(br 96 (k 5 10 0x829fca71d43f8ea388752bd229f2f294a2a308d63aa16a50fe99032c14feb7) (br 146 (k 6 11 0xb8b0e42ca34d44eadeb63f9942648f2152d939214b6161f66a892de4cd414fe42b3946a5c1c3fa3651afc2f52d90a265f96e51a969b) (br 131 (k 6 13 0xa32c44ca965197e528a35897aff106518a39dad620ca37fa7c58935504b8d465a506132325a46642afc5c7fa4e9dc2c51891c14cd3fa1625a8ba144d0fd62b7) (k 7 13 0xb10875985b588d621c6b2c5162c5060b6b120c3b4f2ae5c47f32d84288ce85ae68b904529334ea171926c2c2c329eb0d1cff939494c5730fb619a8418d64b59b58d3c32dcc415b882946c3146a3a7c66c674eade322dc9f2d652dfe4f96f2d4d97f1b))))
(br 97
(br 106 (br 94 (k 3 5 0x82a5ca9244a3) (k 7 15 0x2928a994954955521e2256a4d24a26a0a1d24aaa8b5268b42d6528aa4a3d11b55d254c50e27d0f4a8894ad194c546294952d49aa4e9128d7e42d2782cb45449524b2d368bb7d2d65f85f9fcbb29e369296752c952fcda4989516abf4149a1369b6d17e24f31505054b49dcd42a5123ac94ba1e83da6d7444e6a82a2a92931525414153545525b6935495154a71a17505292afafd7353c9aa26ba7d)) (k 7 14 0x4854b0fe4ea965493e95c3c2763295c0c2c4a996840a653e5f8b6ac4a6a6a82a74a95bc6d3b121a6a323e9134163a1ad4996b045397e5bc94215613f8b0a7485818712154d5854616e42a751d1f64a214b515fa6a4a16f4d49692429069d0f492a0a49e9a5d1b49889d5fade49d74ae9f636c9))
(br 155
(k 0 0 0x0)
(br 91
(k 6 13 0x7f0fe45a4c33a063f98d2328c818fe2747d2049529d26918a740c4994eff08d631fd46244935349520536cd30410297255265193653b54e1)
(br 89 (k 6 12 0x7fa5e929474d5b42c5318394692c749794698a0a414256ae9996b4d26929414a7a6282cb482df4bad505d52d0596b844b45d6ab049d1924a89514e479464d92ad5439264e962cd) (br 87 (k 5 13 0x12e9941c27e0e92b2407149b2473838ce3d94649e4a58afce10ff24d764f8fac1) (br 112 (k 6 13 0x1aa6d27ca725a3d0d59694e4d1aa5d20a89df427c9729dab4d47454d2324e5aa68971fcfa23aa6a4d1348d82bf2f49d) (br 102 (k 6 12 0x414acaa92a894c9924e962ff0a326c9543843a0d3221d626a8994b91f070ea42897a5aa4e751920642d556d4c837a2592a7091af47383a3645cff2051b519266087fa8c49a6daabf) (br 96 (k 4 5 0x12725a4d1b494a5a8c9747d) (br 95 (k 7 15 0x9aa4f251471b1264ecff518f7072627fa329aa4e0a5254dabb0d22d9fca724c4d8f62053e539263a92a5a936da16a4d9463f9b4369a43d24caba1e5a9369a282a89294ee6a46c7f1a503af93b3fe4e5d534528f6ba16a3f9229328cfa28d7ad5) (br 106 (k 6 15 0x55cb509f4ce96979314a946899b4254a344cda1d22a8cdf4254da2d2163d17443b22b8a8293a6252d334a8ff518a8a52a0a9b4f97a0b2d15f49d35146a5d45412e95f545271ea9b5d) (k 5 10 0x13b250a34393e5392742cba4cd234786d1d4a538c1c979fe49c6c45d23439fe85))))))))))))))
(br 133
(br 94
(br 97 (k 4 6 0x654acab0ab4793e7fc9428e1ed5) (br 99 (k 6 11 0x12e9b195190b14851e28d3e3252357913485ff251473fe4b4d09722cd39094682963070a76690e3588b324a539894d851941d46df14a1c48f214872453ab7) (br 107 (br 131 (k 5 7 0x24f055343a9132d25e90c941b49196a6690a0ab1) (k 7 15 0x10924f0546444cb4548a64be56486323fccb2550c15f6b49893c7a8e4b5fe52a461ff614ad199292551d6ba6a869912e25d0647852a0d4e578a545945245212bca56993310a92c8ca555b7c5784ca2c6d23c9f2ac3eaa485294d60f42941433505389231920a5120a654e88324d4eb71227084bd85513854e558932456ed5)) (br 91 (k 6 13 0x1c4128728a89a30b34c92949d244a8872268ae52ae2127389ae822a4a21f4a5909222bca9294933088b28c9724c872447b2153ad3) (k 7 12 0x41ca31468f1aa5187b10a9d224b183a5c20e52cbd4f4bc5d0f10e58a263253743c933fd1e126c7cbc4b3fd32518a7a4c870e44b5acc93fe0eaf242b3a96518a314e8314e8b21c20d4e9712e64abc91aad9a3352f28cab6a887115a381f92ed67f94a971468f10749c872e9fe64abda6df12e324ff57a1eb3)))))
(br 150
(br 140
(br 112 (k 5 10 0x1be5d90a4bcd54971a7525c3ab8a2e9aabe98497a4225f59527928925f292ae57a2f65) (br 96 (k 5 8 0xdf36d1731cc318649cec50e5e264a5909b6d717ba8a2acd) (br 144 (k 5 10 0x15913b3e93bce9534c90b5125fb513b97e3444aaf2520f65) (br 64 (k 4 9 0x1074946dd45590a5639ab3b22e92b0c91644ab) (br 82 (k 0 0 0x0) (br 72 (k 4 7 0x63c1c2dd6d6ba7666cbd25) (br 56 (k 5 9 0x6da5ed72a2cd2a36d28e9aced452a24490bb10db52dae66adb91) (k 6 15 0xaba2e83a5e991323112f4c9044a9325a9120a8d72dc46008221b6611f8750449b268b7498991889916c82d52ca85))))))))
(br 131
(br 146 (k 5 9 0x1b64ce4379051b0541484eb8d1a66f9b6609aa6122442885699766f83f51dae6d926b1) (br 164 (k 5 6 0x36cd53046a8c7355fea2c8c3052a31d622dcdf4393f295b727) (br 194 (k 5 8 0x10bd931f5b50c36d82d8b12a6cad372ca4871a264bb606a2588b124b136d) (br 200 (k 6 12 0x18327282a5ab6a1ed4a6a6ea1e745296a4a94e48569244ea1d4a72ed5e49855b04713549a1d4931371a6551722eca9c4a0b2a99a89896749924d636d) (br 206 (k 4 7 0x60c9d2348490aa258db4a2a434324f37) (k 7 15 0x19ac1624d516282a4259efee3855b05893576a536b64153ba1a6e4d09fa832b45e9a2dcab609674af1260535535515c5aa650fa66941528bb18e6059a5b0c2a887108321184ea691b6934c81e8fa9937cdb33442294cd2cabc8ea3342da8a646a24fb137cc733492156752bc559349395c6b984a72ec9360971607125a45ad44916048bdc5ab6d0c1b8b32c0a8248581dab1a5045a9aa66db6f3a9))))))
(br 77 (k 6 9 0x63adca4853b1cbba1b047f96e8bb546ab1249e9a43d4764585a18c131e9231cd5aab7c5b9b6588ff6185b2bd8f25) (br 149 (br 146 (k 5 9 0x302565ae619b6b1304224610dab1acb84c19b6c6d0436dff21) (k 7 15 0x2ed44b148487a9247afe7faca3feab4d48c36d7fbc8db60e92c11b65dd0c33541484c14a989328b119a5d9ae996246db06da60ce15fd891b743da84cb136dd4860a55b528660b136dc89576254d31a58b136dc28db60e9248470d34699596be26aadf06fd64a3334db555b56456d526a229b7929b59544a6e454960949415c2d5)) (br 68 (k 7 15 0x99b1cbb3342144d2beaa146c7ada9214b5514b49698215335550d9adf1711c373aaab69bb52a4b544c9c2429665d9466f99a6aa9255722d49492c47b214a337caaacea1aeca6b370b2f0a73fda66f8b15c5216386f52dab25) (br 203 (k 5 13 0x309628ac956d554a3a1e102b5adc26b7cd5106aa356b6c895524eda2149392dccaf) (br 50 (k 7 14 0x43c979ab4925f5b157a1e745892faddb4a6951455be979ab55075bc8c224d628ac94ab90fa195155e6e30497d454138692151387125d65494d36aa626da52490de4613025d926b14564b8521e31cdfa4b3ab68d54bcdfaa8939281d54d7fa8a93d2567182c4db4b6cdc624bacaa9b5522a58c970bbb2929f8bb5545db02aae16f2614c2556526162ba9) (k 6 10 0x13b182a69be37cdb979ab490c1356936d1b6534935b885534bb6f9172edab5518e589275b16e63a2e3492725))))))))
(br 102
(br 157 (k 6 11 0x22a55b54c141caaa3250d330c6a335cb64cca3578a34fcd2df2cc24d8f3fd322c5be64a6e455aad30692ccaf64a0ec7) (br 87 (k 7 13 0x15524634cdb95a33571239583a415124d6321072b4656f2f2324d8894665ea300ad54c95064248451a68c9a2864cfd418a92b0744126e6a22545455358cb7c8aa8a506428cb0425e95d84b6d3537828a91f5799a9454d63307) (k 6 13 0x2aaa0c8450eab3524e9fa2e044a332f4c9aad362d330c16b90ebb36ee69308b6b94e6d9aaa19466088cb4d6e1414beab2153505105356ab1912148d2baa8891d49d8ccd50b57)))
(br 166
(br 73 (k 7 15 0x2d64ad31ae51aec9f06569adc92a52a1976e12ccdb16ec33042d5aa214d52545326cb5608d330cc13556e20a5ac9d49505174860e4d12569986615ae608d330cc12dc9a6a8746a8536096e36cd58392527cb32dce136cc3304ba3d20e4793e5195e0ca83b4d6e5992528c9f5d9c235db64d8b74949b385869d) (br 87 (k 7 15 0x16e5893e5d384bb05daaa8228b7cc115942b6cc7282751a663ad42e96e2dd25565b66098e838f426d07b79072898167557526b28b8d736cc754cacaded344d17b98359063db4c7344d2e6d20eb7a2e44889415b6639369d) (k 7 14 0x282d2d846ad558512f41682415c2608d5495094d5b94549a9ab6955497909a1d050542d2449495d55796155945cd542d5cacbaee28d731f6634cc77f8b4aaa82a166a4e8d54bcc141c9a35c53b4c83962c730cb73b)))
(br 182
(br 54
(k 6 13 0xb1639ae6998629555274d24fc6965ca78d3551f8c126ced090358feb72c5a670858b4dbe5d88ca4ad36d8df28cb741d92638a349582af)
(br 38 (k 5 6 0xc31a4609b62dc60b6e0e9320e6f982af20e5b9be9d) (br 73 (br 30 (k 5 10 0x12528c48519495a6599ae5dc1c4e9256999261adcc1) (br 78 (k 4 7 0x11f2528c2c5a6709b664c1c45da661992b7) (br 97 (k 3 4 0x354c150d25) (br 107 (k 4 7 0x34d5743d4b1b6828cb2745497) (br 91 (k 2 2 0x54515) (k 5 15 0x4b8c23d91e519aa92a2ad31a6c927cc104cc1d2569982af2acb3)))))) (k 6 9 0x135184308c74fca53a8c735cc32dcec324df35cc39da74325be608754564a5465e2dcdf3069e324a7838149377318e4d9ac69a5d3aaf))))
(br 190 (br 54 (k 5 8 0x4b8a34bd07494c13eabcaaa4a8a8953091941c655391285) (br 46 (k 6 10 0x1c4c1182306ca852929d1294293a5b1651c35122470a750b570e1c6a9228d12a8aca948b728cb32ecc336ce14ea4c25e4ab2a6a828df10569b6cc722ec93e982af) (br 73 (k 6 12 0xb71b72f41c6d993251b65193e5589f28d5e5987f5b99222eb728c9ac1cb89c2d51c325698c135525619f4214c16b9aa6496522525455a6495736192f41c90c953a3d) (k 7 12 0x612246094183a32416928514942dcc0fa71494829c285a4a74449195250a5253a5b09aa336563484a6b5112a8294f151c2894289790eafa2e5260a70a153a112153053853a852dd5c3063214660c64d62acc995a0e2ad125392f26b0709b358524bc953aaf)))) (k 7 12 0x10737d2f20e97b224a70a4ac15350c92d52616b731ac975790b250d2498692bd6e4a4b0d14b0cd65e214af6f836cc782ad264c860e2430737c9acbe322c5215153592e7483a86978c9928ce8747d254358b11492f255788ccbd07253250c78386b25e4aaf2d92f50d0737c9a20ab11c5413850a4852534ef441d2f4992f26b0757887cd50bad)))))))
(br 138
(br 146
(br 150 (k 6 11 0x2d90a3eb1cacb545fb064aa4449cd3b98932f4a92bd7e0e6d331cbd4dd0429c75355024c9521762d4a8db13c95428753eb0451d3bac85fd67129f89dd6702a497ab1) (k 7 15 0x1592b2a3d841a5031a693226fa6a8ea5a541c6b3a7d52460ac35d0899d8b12dc9f2255e34d3463969524c916969693a1588e2103216fab4ac6c290881df6829d03d146c214569464e26485baeaacad23d555192d2aab264217f271173a926bed653b48e8214649ab66bb4c2926d2714562bd))
(br 111
(br 150
(br 160 (k 4 7 0x2b25dd3c5fae75b12b4936a4ae4585) (k 7 15 0x12a5f9b7571b70f19a2550a5443d335592a3196a8cd59d59a68d510a6ad4433532acb136d67585d8a04a6aae53502410db564818ca9251146264b72f59a5f9576d9c45350221d292f4e39124e38a3229499232db136cd2fcfe53976c114d328a54a8bd546aa254668db55c8949c289d93ba89c58107566a66dab1))
(br 94 (k 5 7 0x4ac42c64bf0e2489193264289119ceb0a464293e9d45859a21d235f9469d0bf3888769a4eb1) (br 129 (k 7 14 0x2769ac643d195552324ed434fd37a88b19a89529e822c260d96aacd14e3e8a7b69637d2c260d7424475224b16686acd549556da6d0ca6d92e2957e36da664a745256da88429334958855cad33b09831d) (br 87 (k 6 9 0x7d4746756d64c9c2a992a0cd4b68ab3259aae93b190bf6d9567f93e9b12729b376d887324997fb4c4292a25d3ab7) (br 66 (k 6 10 0x9aceb22484909b6aab0d3414f191823d19573226fa7d1695cc7a9da92328b16152164c7438864d25629d) (br 157 (br 38 (k 3 7 0x91484c1505554649d) (k 6 15 0x232b6b3a465355075a354c1c08429faaacd1495559b8d33a3243d5a6daaad34b6b1aaa9f55d30aa49494a4ca288a564c749d)) (k 3 5 0xcd10461504c1)))))))
(br 106
(br 176 (k 6 13 0x15d134cd2fcb745c9a93350535beb3a505494a71a52535b6aba20acd26a9a93159414fa52426d969a8525694ad2224da99946bd) (br 140 (k 5 8 0x157a8cb47d24ecd2da36cbf28e5a2659ac107d2659b410e2bd) (br 182 (k 6 12 0x15d534269574ec93574cd535024c8653ed441fe5a1d6061f5269119162581564a59692d26a92a68fac1) (br 194 (k 3 7 0x60aa2ceb1a2697b49) (br 200 (k 5 8 0x24c452f43699a5ee74a892da094136860f34895269a5e9347d) (k 7 15 0x2826d282c0aa2305415454f1cc895259a132d4cb47a08110471bc922d4a832d206d0df4cd3699452575195b5a094960979a894110260a938154489a697a4d31a7d19aae97a4d6a2d083e97a9117a71a484d1f5839d))))))
(br 141 (k 7 14 0x17a2f50364afcc125a81adcb34dc36a3ac31615057717f6719c3f946977f8bf5b94e40d2d8b8a7ade6e93b4c2fd6260a82268aa89b4d1f458a7460c74a098258cb50a25b410fec13495b464b48c36130a3e94e8caab411a693ac57ac7) (br 96 (k 7 10 0x10555c3f9265b9f490a931d0fa5293f6109f26a3b4d0ea8e83fd5d6b9687f4769a55c2149b26d34a4c748ca867d49b6c13485a1ac22a8a53892d4747d3f8c32949f53b1c54a86baac2a696e2ddb614eb76b8951c576cd) (br 166 (k 7 13 0xa4a156d1fe8ba3a932daaaceca0962c8aab2d33a34ab655af4488e2a0aa2ce9214a52d30258a432b2feaa53c50551bccb4ca26cbf1624ab52aa9554a6565fe4457d2949e9e53e565fe0541a488509b4910a8286d216aa26abcaa89abdb089b94f95abedab7) (br 76 (k 5 11 0x31cdb1fe56c694658e29ed35b834a32c72dd8631c69936b7669563fcb76d97743) (br 176 (k 7 14 0xa39474d5414dd27b2b5cc336cc722f7b21e8b91c61a2f4f1058e93a1f44d2756e668ff6d86b98eb75e825299d1d374fa2e414b121e832fd6ed72ec57c8f6b97edb34e0628c5ba744d1b55d2f4be8db82c750b43) (br 91 (br 186 (k 5 10 0x30aaa94ebd5950314f48d7d3fdae649866d91951d8f57) (k 7 15 0x4126cabc64958ca4d9218c8a194a94d2490de46364eb6c64e25454961493c656d090962714794a49c982f26d85464a49278cada71bfec450d495b519d8dac40a42588207434b5355f9368cd44b1484e22c5212494f26d19b5e74aa90ab587d274950714e8fe53a4485c890227485554cd58b0389)) (k 6 13 0xc7544b10ff47526484d28197b752822747d334c91fedb499419686d99351484d2282d7324bb2fe06324d35e9c4275ae8792d5d4bdaa84dae6c71bc7f25ca743cd74ae9243e3285))))))))))
(br 148
(br 78
(br 111 (k 7 15 0x23b5121e515258c90f24b19c7941474a29c319a4af419d2e932bd495358c9fe84e045ed942f63a92a467fa133b21e5498e43d656da12850d348cbf8ca12af1465892e41828952871acb1698b74ed235f91d4950948db703) (br 141 (k 6 14 0x10f1453853132a32938932f5fe40e2e5261e53b4c69946bb12e7f8bd40d6e51afc18569484b142922414894657ac7) (br 151 (k 7 14 0xa7126087a1da6934c89351b5c0f69921cff072932c5a6af2cc4995e5197b4ad1964446666a69fe8ba8a90d3da6b715e8190a51aec81891484a35e93e58892a92d328d035bafcaea9aa2976e114e5b93b6b97edb) (k 7 14 0x17b0f4851d424c8a3b490b72ecbf16ed336d261a663add7a22e5bb5cbf2ecd381a7624291a12b74289320b4940cbd47985464890745b9947d4cd0c4aca397b196b9373fd095b9665d8b12dcff5f9372328bcfcff425864dcff5a4b5505b613258abd49282bd2158f25))))
(br 93
(k 7 12 0x6bc0caf0af6997e608b0a62a4cbd256b9be63c742e66097e4f9c25d49a9237d5f4d11da48b657a066d3129a9826a9bea185398f1b40c31e37234169246d03aa8a590b2f0d535e5e8da1c6a94a5aafca3256332d)
(br 73
(br 109 (k 6 11 0x232a36b97f2f10a51d2735c7db087d3fe861af0f62d2144e9ac121c0f61e0e260c650596a9ad51ff25) (br 105 (k 7 13 0x46c5fb54494b54ca6657aca356934d24a6a843cb54ca67732bd49a68f4a6a86b2df4908a4c6532194955356e50d464c5035263616b2f45cff92c742cf0f3fc2669f178da862aa870992950f192aa8cdc65e17f0f6acb421e7f95e84a64852428f978ff43c8f2fe3621e851434ace2329c230aa48c97e915b93f45caabfe4a2fd0f265aabd) (k 7 12 0x4752d534a184d4fe9a92b0c2fe3692af4b312d8796e6849697aa6d24a697b755fb544868697a4a2dc82b5525ae92f305251aa60a4b5d1e89a286a30cab707db0a5ea492ac1207258e92f2dcc124682b565a25a6095f4b26a730cb2725e9a12e48b552515e54adc54a3d7ad7)))
(br 88
(br 150 (k 7 12 0x5c54d087d3da66d97f49286aeae2a6882a374f29abfa4e7437ef2c48df4757945e9a37cdb30d0a4d11b50da6979ae9510a22f4d2f285268d34bcd74ae44a194948543a69034165f8505fcbe1e90a9a91a862fd4f58e3755) (k 7 15 0xdf50d252644aafa528970c4a32446b97e18974ca828bea0a65294951ec0c195915a50531e3a8ba144aabc5a5058e934b493b28892a63030c44d21549329b444d1731cbf578ca0ca85a4d344285fa2ea6c3d1baa88dd5470da47a1bed32fcd732a0abd))
(br 63
(k 7 13 0x6d1f51d20a8789a2144d8e8db3b10536d36d4b2e36d2f28e321567334c9fd0cc328d7f2d1b6494df6b8a35f98703182af23a31d0a1fedf2fc9510aa3287214145fcbe5a354b541497c7497a0b2d9d905232829743d13482a5f2d4760634cc735d5e89)
(br 58
(br 68 (k 6 11 0xaf2147d322bd4b45790a96a9a5eb424b5752bcbdc8a441bc85979321a65ec65236f9196ad445ec2521) (br 94 (k 2 2 0x35cc7) (k 6 15 0x11d1bcc71ee748185bb91b47d13565524304c74163a36a14495b64cabd4d17e4d94331a578d53050b2f46e332d)))
(br 53 (k 7 14 0x296063490a578af2fcd731e5abe9754d18e61c742155510a652565a214afa69b46b9866a9f46fa2e579fe37caf6987b264d56b98646cdf63af436a3a3e91d9d8aaa92bf2929b1b61be5e51c644d92f8ca165a1c252a2ed3304d730e06264e157854b5c9b2fcc331d7aa7) (br 48 (br 83 (k 6 15 0x10520b651052d63b3b0356ee37c64899791b45d7e6da42828d3304c336d054850b2d1862d5058e91bae92f96c0c6f92e4c90a6198ebd0bd4c8ff6f982af) (k 6 10 0x15e559669936c851a69098e5f9b6df23a5ec945f8bf6f919144b563c6c10f554157aa68e125e48b52b8d55794165ad5)) (br 43 (k 7 11 0x7d2931d082a143f1363b3b17e4bd258e8b52947daec0c2ee3790b2f8c8875f9372d132439c2af1ae5297e3eaf4818a32fcdb485be1327094ad31164894b51a12d736e5e1c248cb54d122bd6a85ea445ec264a89) (br 38 (k 6 12 0xab384db25a7fa068ea4690a12df214709564f98663c6c5e8e1968fad523a4bd433567646c82c76062426dd545fa5e6da0b490d55f9771bc85979b71996949a695e062709f461aa57aa7) (br 33 (k 6 10 0x8517e295096397a90b7c489c32517e6f98f1b0da3e9055eb5469982b991d9d8bf36d214146da0a85969132fe0635c6fb1d7a21ce12f54d3055ea7) (br 83 (k 7 14 0x1f505594464fa82e346d2aac285da4d343051b416931d21287a0a3052524e3f8ecec9b85fc3d17aa90f4169221c214b745da6609af2f36cbf8ccb437dae1827d262a882aa4994b5294858e836c892e994a52146ba0a7dae91b4be5b031462a57e354a53fd862a5ae2fd054858ebd1be439c25e982af) (k 7 14 0x6fa5e90a0abd4ec4857a63cb48b9af0318e851beaf0ff36e962f6129a90a37d8e4757d2f52d17ad51288bd2d09214c7b7842cbc5ea5aa6b7c9ab56a21beff0366aa952329adb25b3503d6c354b54151d9d86ad4481604e12a491968c74292d476061527110442b848ca5a914157b470df1beaf6988db7c9f6a881a12a334cab2bdae2bd8f33)))))))))))))
(br 153
(br 93
(br 99 (k 5 7 0x29498887204a5969a52510e418ff6494a83a8685) (k 7 13 0x40c92a4284a3a4845b476ae384d53049f4986099a53c6e5aff10e538979fe99699c249592384a760abc495fe91905ae892cb482d75aa609473fd9a21c8f25a24d5f2f25a92a42338934795eff69c1c5565e559fe918ae93b1927e27acf1341eae306ca13b194269224b07157199684ccbc8f24d23305075788781b5c57a5a13f1d2744f9572d8c92327cab247478389d4744bdaa60cb636df))
(br 73
(br 109 (k 6 11 0x53a4eaf0ca5752d496328e925848d530606d71258e89b2be26ff1aea3a4e276cd5754d63d034b5aa4d91d4b5830f) (br 89 (k 0 0 0x0) (br 91 (k 6 15 0x7f0fe7fb4c2c4ca4bd0f3fda79703f9972e1fc7f9ae53e5da64d10e1fca25583fecaa783a1793c2718da35ec87cada68f25e7f92f43cff40d096bd549b) (br 87 (k 5 10 0x11e4c94628c9953cb16988cb4d4f14d9a64cbc9f85e963534fcff699c264c1cc1) (k 7 15 0x23c53aa69dc3c7f054d650528d214788754e7e2c50554d4e5756f3f935534bd484acc65255252d29c7f97c1c518a54fe0e4d893a4a90a2493c1c9b4795d5bccd3fbfc4bd5719daa4c8a9479823544ab048f4f8631d48721ee107d2753e439624c9944fa1e3f91c32945462327fa4e90a3a84cbc97a8e7fc1c9fa5e7fa772569b5c26516879073991e1f546ab)))))
(br 88
(br 99 (k 5 11 0x23a69aa248525476b244f0a2dede544b79684c96eff36e86850871ed3b69af423e0eaf) (br 109 (k 4 8 0x1091ae84a4e92993031be97c3d13) (k 7 15 0x852bc2963aa4a6a92c0c23a96a0e91a6b032bf2e3251e9faaacd2f46f99a21ca714aaaadd0a1232d22c96a9c9b26a765553f44d5e20eaf37d7ad30ff50cb74295e1954f22507418a74ec4d2f4af699072648f28d56d7)))
(br 68
(k 7 14 0x7b26d7a439325a94ac71362158e57b24e110f37e5e9d925485fed324a87a5e40d23495bedb13128b4a27e3228ccad703dd1d2f3fc8197a57b2428cab2197ad523281b6c3360657a6c856f896b54a337dae2f481324a536c9f6392f4ecaf21282b6c4ca15a6a7)
(br 63 (k 7 13 0x26d0719a2dda66d9ae63cb4aa91e529b66086f866874ec0cd0e2f896b736da636dae63a14979b6599af031b66babc544a8b3254cc541385213486399a6ba7721504713850a1345ba3d13578d737c832d44895e5bb26069d) (br 58 (k 6 10 0xbd214518ded717aab1aeaf2cc5199a649aadb10ac72763850a4bd5e318df31db6d317a2f4a5698a725e7f9beaf648df6d93e28caf36dae13669af4852bd8e9d) (br 53 (br 78 (k 6 15 0x28dae6498f19424ffab86bc64af43ec2a6adc2ddae649a62158f2509f6b94e5784857b1949549384af5b9926dcbc3fc8563c6c46d7a57a064650346cc648cdb47897c64ff46e7edf) (k 6 11 0x6496b1d494428b65e95e81cac639a69b23a215032bd7b1cd9a13c83414b72f71a13c8354cb7a8847b7d27b2c64185131cd0a818854b5032f49a27edf2dcd331ea265)) (br 48 (k 7 14 0x3549b09b324babdaca39b342be332f48437d9a6ab6c27e32958ca378e615f1919506226852f556d719a90a0a979b63350544c70cbcdb428df9d840cbcdb57b4c5eb1c4958e23ce127c99578c7254cd5982a5a68198c57a068f2956e1325ea62cd255be4bcdf6d88b1ccdb20dae9d) (br 78 (br 107 (k 5 13 0x289bcdb27c9947a2652a2c7328c2a68f294a35ba767f90ed3091aea6283) (k 7 15 0xbd12228adc11e3d836d3ce145adc875e87fb84529c50a21d353fce112b47add5e49676d327c122df5194e2453e34c9b57a421ec9b10ad35bb24979be9288564b6ca888f26c8b09b919ec871fe89a0d7a9d9072dd5e0fa33a8721504529c50ac7)) (k 7 12 0x1be2dda6638d56dc64829b72b1a69b41c1cce142a065797a242df304d546d07268a9204389524093469c1c2240caf2f44b79081b7d3640d1b958c746c47b7e322960e25aa4934bd40caf089032f4af12d943349d96ea325adb4be328482f6aa47a8e1e90857e5c979824d0ab9363295a3e3a3062751))))))))))
(br 93
(br 163
(br 129 (k 6 11 0x46cc13552f10e9794e4788bc755d274a7649094d52f6a98212a479326aa1ca766c1c529176a9821fd1757e86d7) (br 150 (br 131 (k 6 12 0x24a39a1c398d34390b1750d230a88e2cd439fe8b8c14150a991ae6092b4945d415236aa4c4652f48d1724eda34a0aa50369c48f1749a42ac450d2324d056a8d29f) (br 130 (k 2 2 0x45cc7) (br 139 (k 4 6 0xbfabb554d0d5b6ab6aac6c3492725) (br 127 (k 4 9 0x4bc34e92a7aab1b49d254c53f) (br 142 (k 2 2 0x12f1c31b) (k 5 15 0x126bf564cd1c260ae227ea32f1872b01a48569ac687305be4b869a1d7e6393e31d8649c6d23)))))) (k 7 15 0x3848ca4b41474c14c55116a63c9c4649a4ab0aaa9311c260c6d5111930aa260c9c51a0b09a4889a2e82c9c8ca4a60c6c51ad309ce90731d2330d17c789297463a74cd1b702426e68523a9aa0a839354750541d0a44e9609d336c2c2a5683a32858dd5d4529245d25a6ada23c51b5cc3324e14e88f24e92b5cbf30d31304e13263a264b12fcff45d9a93)))
(br 178
(k 7 15 0x2bd2d7f92343932498938b84ab24bf335563253f0723a8cb044b60e146cd5361215752edaaacb62e22ea9a872d8cb544852d8391d5249f2ae128cb7d131170c942926ff8d9354652d1fe8bb3491a2e7fb1cd38394d1ae83cb5aa4b51d4851960896aac96c8d533fdbf5b)
(br 183
(k 7 11 0x1431097f9864fd24838ce7f9ae4fa2e932368ba0e41d26429a68ccb43855637d9269abc5f9ae83c0c838c137d5ec092750d4153441d2745ab884a2693a631d46553a486aa9a97c5d43246264c1356da48cab98a930725ea9c665a1af0750cc13560751)
(br 188
(k 7 12 0x9fc1ca0a8a9fd5c8da964c64e84a7e37d3f42d2445e0e4c9be60abc9391d8ba0f03286494c1354df919868bcb43fc4ca1cc9192930c7589932313566992ab18e9f83891c1c96c85096f92d608334a352c8596c5d034fd35425ab51)
(br 193
(br 168 (k 6 11 0x23a93a82a69075566aa2d5c50e3a9aa62a28d52aa8584d244854183955534e135d326f982af256a6a6218e6ad253183a42aa9318b92f54e332d192262a0a6ac934cd78391935d176a98303) (br 129 (k 3 4 0x29caf35d07) (k 7 15 0x13552d451be8b860a63496064ea5943908a3848c7b9a1441cb593ad2a5a36a28d741eae49d1b51490a8b57ceb1e274cdc0907b9a4c4d64e90a82a2a62af22ea7a0e5c5314486fcbcc754cc345f1a45d632d)))
(br 198
(k 7 11 0x7fc1c9aa9693a8a2dd5c8c92f3fd5349d2434d1e4c8d3839be60abc474d741d0597986a98d531e2f2d1318baa661c0c83a7e41e0625b2f30e322daaaa9b2d2db1d25b318b93549e1224f734b64240c853062751)
(br 203
(k 7 14 0x264a6c1c3352630d3a20e9358d5c98a4e49ee6c7aaeaf22e93a0f03121b6abac2b228ca62247315c51241cbf37cc734d632d23a8391944eae29698c1d175548baa719968d313e55c1c2aad3154972ae5e7092f6ba64c137d5e1af072129aabad53060751)
(br 208
(k 6 11 0x141304be8ff45d9a36a3a851076b53abe86bd5eda5163a66a4c2c4e14793234e0e6f982af1868ba630328a90921be8ba84a6a4e9414d6ba263755845d1c48525ea31c2df3063b51)
(br 213
(k 7 12 0x9ab346d4756d2b2c8a9298a332d192828c74d65abe9234d4da2be9a324c78e8ff66a2433526c09274fe924bcc345e5a37d5e50e06b11c218d0a2fc9f4989f5790781a74839455351d4d6aec09193fd1347449c2535a494d1744f9c469a0e8508ccbcff699c29930490b7d5e48d21554a6a0e60a5f1714b97c665a2ac649a670cbc8bb55433060751)
(br 218 (br 168 (k 6 11 0x41c63a8a9fa134921466b122e8e242932609beaf09acbef625e60c7541d8a8ab4c0c265854c44c64293aae0e819074ad278c9c223307304aacbe2f2d) (br 78 (k 4 7 0x3843251783a4c41692851beaf20f03) (k 6 15 0x5655d6458549531968b4a495e42a5a5d25a6d132cd0c78e92d368d566a246148996aba2ad9a3063a4d23ab68da6695d9691d2632d4498457925818994965ab1))) (br 168 (br 129 (k 4 9 0x64cbc55898c7535649a66bc1c84a6aaeb54c1) (br 150 (br 140 (k 3 4 0x316a5cbd53) (k 5 15 0x12f5345cdfe97a96a1a5693a8a476dac2a63072db21554b19aab6a5e60aab17)) (k 6 11 0x10719aa2a9a5b5194c5458ea6b5713583a2649e3242a7e5546aa4e134919a5b531a68b124c9f384ba389555350a47535554e135d4d4c89d6f94d47582af))) (k 6 11 0x9699a8ecc498b0a8cb228123ae110545e5a8e91957c844bd1e4b52f4c8c78d94d4b4cd31cd38390745c9f31d464b5beb1504708c33fd1742869c1cd72fc9f4989941cdf27d5e41e069d))))))))))))
(br 163
(br 78
(br 88 (k 7 15 0x14d13b536f28489dd76c218c3744db5134956456da88516957d34ac2afa89994a6b26931d29284c1464aeab6a3a3290731e0b310c941606262656750a26cd7334c92ccdb192c34997f3517a45d0a34cdb498bd144522159325) (k 6 11 0x5b8354966210a8226cb7308c32fce270af4334a34bd9211e4ca1cb1adda637dae24f1d4bd136d9870310530aa231d0fa08a51d4e22dcdf36cbd30dc285))
(br 73
(br 88 (k 7 15 0x34cb7384b330cbf36c6d9a6928d71c2649666d97e6344ccb1d0f61a71d429169507a96a9410f5ba0ed3324db35d0a4b916489340feb7699665f92d6b8d36d97425da65f9666baf447a360fed326d6e599b6cd) (k 7 14 0x7d2948c9361234993b54c91aa60b349fa1e51a4a1128cc9d2b97843aef2f414a383a2e09783aeaa4b54a35fb4c8791e2448128d7eb70c18796e939fe23aa31ecb75fb0cb30979394625e7e2332f1bd3f45da616d3f27e06d727e89889b549993a06db))
(br 68
(br 88 (br 129 (k 4 7 0x195314d445da661cb4244b330e3a9ab2505) (k 6 15 0x66afa496aa1e9354959282a1431c53b4cd730d0a34cbf4bcc307b2569236932aac6d2548d1d2d8a4ab31b61523475174c525a9a0b2d20e45d0792a3a989914953184a0abd)) (k 6 13 0x1253352b49d0f28a9ac646fa4a4cc75074146b8d541cdf5f89913d469799a828d71fcb43853236d4a3da1441cdf64a2e599a66b9870308490a7b6f9666b98637d8ebd))
(br 63
(br 52 (k 0 0 0x0) (br 129 (k 6 12 0x36dbec945cb7384b30df4bd1b2650e4b5134bdb621d6ed31bed730c23a8744d0f20f1710eb76985bc753141535648d325e93b25b641c8ea6e9aa6296b7dae46d86b1) (br 66 (k 7 13 0x1052828292b41e5b791c33b0c336d7b2688e70d5cbca77a108e50531385a64bd945b913709b64cd44194438de5b94a5b699363d8db6187b21d666107a45cff1ec8e379d49a8a4c9d3b5450f24b098e865554c936925616ba2ab094d59a45d1b4146f8e18da5f4f1a682c1e5ab1) (k 7 13 0x1a6319c25ba8661afd594152f334db10f44e3aa699a2649f94a751b68ede48ca1e83d465a19a9125a7d267024651b44eca232d54acdf305071326da0f2dab90f4fd270873e9323a90743cd7a8cb69221e92a462fd2b8d89982cb5625b))))
(br 58
(br 52 (k 0 0 0x0) (br 83 (br 66 (k 5 8 0x4b42da4b1941429232c2a4a3d11c49e5e619826b98e6f) (br 94 (k 4 8 0x22cb335cc327cc726c8f) (br 129 (k 5 12 0xd33051727c9893e47a7e96a6e97a2693b6c6fb5cc3) (br 31 (k 4 8 0x22ed32cc4d9a61994659927a4a265b) (k 7 15 0x11d5355d3346093460a32c296230e62bc8c141e76122631363ddac82cfca52d91b3045b0a91916c9b0e64fc1c472d29a66907465174965b7323241d174c51996d94488871ec8b264b7571826a8a55ad13334b749))))) (k 5 7 0x31c911b46f9325b1224d8cabd11f03107ceb0a26a4a85)))
(br 53
(k 7 13 0x872f2128fa46eca23cff476a216ed31ccc336c9a2368bb4c6328c7f2d14a4caf45963211cc225ed335cc73792e34c6f25e56304e11c3511c261329368512f27dbe93a2e6b8df35db661c0c20b4d11b28cda669c45d2652596864c758d4157d57487a5692a468ba3631e0b2d3350a30cbf35cdf5e91736cd730e06b1)
(br 48
(br 52 (k 0 0 0x0) (br 83 (br 94 (k 4 8 0x18cbf44c7331c9b2ccc3) (br 66 (k 5 8 0x3792e1c9365d119459b6599364706f25cda466ae63d9444cdb26cc32d86e26e1ee1) (br 129 (k 5 15 0x97b24232df1bf1b21eb723c9943a2ed327ea1a5a4f91e4c96e9ba5e93a26db30460a7e6fb5cc3) (k 6 15 0x119232df494993050721e304da5a92234cc335cbf1af2f132cd36c8dac5052d8398de9122c810a83e9024c97473594e1118a91824f92e7d2046236c2d4b645936d32cc7f2d)))) (k 6 9 0xdf4144886d154a54599b2d0c39687b3299282a148eaba9a8d730e5a64a0b0308722d321950a38936bd)))
(br 88 (br 129 (k 6 15 0x1c49dad2b2de4a1a36c3822ccdd8b1271b6cb48ed74acaa2b6e1495a76acd845299d4ec47a26992d68991f618ed240cb495b63aaec24324918e94396cc5050ca66992828cd288655b65b35) (k 7 14 0x37c99495050c722cd89b4e24a92222cc7244711be6da68a5254912e83891e4c94697c3ca797e95c6d230e24cc14b692cb44c53b49d1b8ea0a5f55d535552ab318491343c87d0e6a4758d5f5555746d9285ba5f0f4ad2548ca7a4b17117a79c31b18e98c1421e4f69a0b0796a145193e4d82a9ed2e25a929c5161c51e18e6b8471ec6d4bb4d0a0b2d326d22bd)) (br 168 (k 7 12 0x4643189b1d44c304d52652f8c8d32de0e4bcbf879073362f2d13214660c652b3e8d330cca22eb71ec653242da659b030bf45936618f6144e10c4fa368714caf466a266d8c336c40983651cc519b689b847285) (br 178 (k 5 12 0x60afcdb21c8b302b08a2a09c2609f460ad43e872a9264829b681a041c4b62393f698de85) (br 208 (k 5 7 0x2a4811821f55d192cd819343e932bd11d2f6f285) (k 7 15 0xc107d2a4812457eb3a5e6da0b2d0fa529924b96a1ecc966c0c1ecb6238d731cde4ba1425cfa70952bd15214a5a8ca36d0248cb49a1be638f4d720f5b3050a1c31d5752d08f5b8f664932cd818852657a2a42465a4d19a5ac0cbd08de410e458c14096a3e9232d268cd20e35ccd4ece16f9824d8197a25))))))))))))
(br 131 (k 7 13 0xa188192f2ba4a465265e3256d695499dc7491a2ea6818dad64c0da58e91d32cc4194c949aca30ab6b255f210cabea9a1345d53526ac99b350d34287a3a8da5344d9a65be749a1c499063639ae69a1437e9a26f3a4d09a5fa4cca2152a48d3b29b792670a33ad8c7523a486323c9326449676db2d) (br 111 (k 6 13 0x19723caa87525555579554297b092921a64d61447d249ad565a4e9555ec3c978b589acb91f1d95a7e9ba62335599aa5a4ed374d52b4b61f03) (br 151 (br 95 (k 3 4 0xa6cb5030976b9928f) (k 6 15 0x26a989446523a9ada5554b4475a651af4aa97ae12d2aaa5a8f2cc81aaa96adc96aaa479664250348d6ecd16ec92fab4992aaa5adb)) (k 6 12 0x4c52121f1d4b40bf8ba1f2d556625566a9b90940d17a1935b0adc9694324e90a3b2d4d5374256f4d)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 0 := hmem (81, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 81 = 1 := hmem (81, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
