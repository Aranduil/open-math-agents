import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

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
    ClosedState 115 238 (0x30040000000000000000000000000000, 0x10010ffa4024104104000000000000000000) := by
  exact (br 146
(br 68
(br 95
(br 106 (k 7 14 0x11b2734c4f8e64ba3e4d95653b84708d2712528fcc4389a64b936912c24c5351c5612072217b314687d10e3f93651956913ca744e9fe2749ac7ca6a5a4eaed299883e93b1f3650248ad41fe61b08e2348a32747d488aea748d53662c9) (br 81 (k 5 10 0xba9aa3a51d1546b24e13646d0fe3893627d1a69a74b5) (br 111 (k 6 11 0x3fac55b27493c7cbb23e0ff292acc75888f204ab5493b090bd274bb1a52da389394a3f1b13aa28db48e52ad9928fc0c424af589224e99315) (br 131 (k 5 9 0x64a8eb12745a962275921cd8e70c7c475926993a5496abb12748d7a409266d93b6488daf5c2d9) (br 71 (k 7 15 0x55b84631c54326db246837926d94a5156998ebd0ff187278f92647d3d4749d5d84ec4d176c82ae4e4d8fe918ab2424cca8ea5a4697ab122a10ebd4b47d2bc9d6ca3a40cd96daa424d35184816c91a63962b5) (k 5 10 0x22ac930cd33845eb645591a3fac46cad4262bd6c91a96aa51d))))))
(br 89
(br 111 (k 4 8 0xb116291274a92d498946d536cc7) (br 99 (k 5 12 0x1311c5364894e2354655b249d11e4695683932b5262d523a9684287e912e91ab1) (br 97 (k 5 9 0x1fc23c993564e21d212c63681a9c4790aaf11b649aaff) (br 109 (k 5 11 0x20eb894638a62c9274a92c4b5083ad4c9988e2d5) (br 105 (br 131 (k 5 9 0x3790e589762be66a3cbc5893aff1614868aac922588992c5c30b) (k 6 15 0xbd3248747c9c3d93a84d5c81a2b37252519623e83490a849c58138451a6a42a44b185a4228f334e521899298d8b18abfc47a364295ea7)) (k 5 9 0x1e449e623118498a8b212c4388ff29d0798b54226ff4bc4bd2399c7d7a4cb844f9098395ed9))))))
(br 83 (br 97 (k 7 12 0x10a5d322754b4819344c9b41c8e28593670af43ea9a968da3857a48b6448481245b29d12946c73274ff428ff51aa46cafa268913653b4e9325eaaa2f491328a396b5422ed92171f24d1e3891d274755189120531585aac9) (br 109 (k 5 9 0x1464c51d5791d58956c90aecc4815ab546490a6c936578af58b1ce1) (br 105 (k 5 8 0x1c2bb08f649524cabcb1049cc4916a962b50de3193ec7) (k 7 15 0x9f2ac0fc9746e42989313893147439c2485abc47946915893a2ac916c96ac717a429464cb842c47183a26478911cd460e6a1a3ca35d956c928a7fa124dae2424e244d2f28e6215932af53d17a51a352d265c20fa48c4ca363b545ea7a4893a5196a276a3c9d2f2375f50c489630b6485ec84b128d8edf)))) (br 99 (k 6 12 0x53515351fd5e3657636556c935499131262c956545908854c4c24c4e248956bd176948bd3092d2ec9ac7e424847944d22b5) (br 97 (k 4 6 0x13f17242589b664956ff) (br 109 (k 4 8 0x49cb5384992acb12a4d5) (k 6 15 0x10e4ba42bd2449d1aa7097aa91764eb6441c908feff5db244bad41fd0725da6b112d23cd95a976a310a2648f28d07699c26cabcab09d87eaf216ab649c25488fb25761924eaecab2d5aadf)))))))
(br 50
(br 107
(br 94
(br 88 (k 6 13 0xff51d2311a69937596548ba2641c8ba0f274b503c09049ba6691a7e7fa5a90a2e83b8499a4f1d25256569208222bb7d69569bcc24a3921426666ca5331) (br 108 (k 5 12 0x215c231a9c9b2a49d1c47b153070c2288e290a6453a46c1) (br 78 (k 4 7 0x8997e349c5414844cd293ca8331) (k 6 15 0xbcccc4d14e75121504e153cf43c9325489a3a941484e19eaec89a4248541384b695284a8a70a77611c2599e859da89a4853d2a430a66f23ac2c1c68a608f23e93236871306d329))))
(br 108 (k 6 13 0x29cab06d4b5625589d4b47d5184eac4ab28c851c52228d524f47d2744f4b4589568f4cb0c0ba9698e8f5893a55946bf1622c67a96a0e3690a1b45d4b532bb1134852f3854e5f870cb46d58946c1) (br 78 (k 5 10 0xbf2124ce6248862268b64a5154cc914c6064250ab11633b) (br 96 (k 6 9 0x2a49929c7d1628a9dc6927a1d4b11328bcf616163711634d147178aa0f2d11558a528584896c8553cec455295894e2dd234a57703) (br 106 (k 4 6 0x4565a2ed2981a764b586a9) (br 76 (k 4 6 0x8f61ac42c606bb13d1751d3ba5ac7) (br 112 (k 3 5 0x2ecbf2dc85cb53b) (k 7 15 0xa34c47120696adc5053181b0296956bb2fca385850b399ea6620c852e8da2a4a72694d2ad264a5335b4aca133d16154e7a99a531d3024d8184747f20cab21ceec72fe761b4b48c2428db791546050a2a952412422422db6882714c65ab117e2dc772f22c8e298cb4aba4c5fc0c5197f3b58a342628528c4c6063fe5ab74ec47afc5e5314297e3bb1d6291))))))))
(br 95
(br 138 (k 6 10 0x5b9beb108d64a44d93547d0d91de4e234914f43d1f6261f4a72ecb17fb046daeaa9014692c931c7148832548fa9d) (br 108 (k 7 14 0x2a4409924b562212bd2d44d90eb14e8c32cd22558ab36d528f1b65e92691a76a293b4be4e849222d4a72053d2a4b1245c307048b0d3a5a9262a49b1c57a55a8c28cfa12eb5308f23895d4b5026492255b541f4a34088f58922c1) (br 148 (k 5 9 0xb71225497a58b4c8f8b12f60623eb1384bd84b7c5bb6c9da06c114d5a91a9e97ad5) (br 143 (k 7 15 0xb523491324bd03fa0469244d0aeab0a3ae15a9a1469825e9527517a5a8c229cd6204721752d474bd3a8a92d57610248ad48d2f527790ff54976499aa6097b3d0ff608bb64909131a9c6dbe3fdb625ca72458eb1109589525e89b22cbb28d922dca3618b72d4b154cff6d98e9d) (k 7 11 0x183a12f52d15246a929697b791825ba761c31b41e5a31d7ab116a4697a11e7f5ec6f902b524562930df2dd629d069a48c927526304a996a06bb25a8192d5497a21c8131c96a0691588968da81ac4fe11eb1354a32f526244712a46f96e48ac53a40cd53249d2a5773d)))))
(br 89
(br 111 (k 5 13 0x1574b503215624893a5e96ad309158b1c4696ad523636cb18aa06c1) (br 99 (br 90 (k 2 2 0x2ec9d) (br 78 (k 2 2 0xab122b1) (k 6 15 0x976190e14d4655ac47d11f28d3b27ab9a0e29956d4a62850fe7758a44968fad90ee2d90a16a9a9e885244ba969b299127898f25180b32748cb47f9228d58b041f532d5))) (br 97 (k 5 12 0x398cf0b475150ce4bc4e4e8da06a72068f93ab71b62ae7f64a36ff) (k 7 15 0x71505310733560e2d4b12a5fe53b242c5fe29e26a2b043fd6a4c95217aff608993054ee120ed925e9da16087428de3b92eb112d589c26a96a7f17a9690abb4544896a3e9529d7f847abea9a1c1dc7f4cd624ebfc58922aca8a70c2e0ed312d2f5fe70adc55dfe83a9627ca793842bfc85c1da62d531505aa12755cfe5192e58bfc47dff076096edb))))
(br 71
(k 7 15 0x324d5073649b224ed9438c110e55b65c2bb2dc6496ed321248b1cdb12d4744d58a06498e10712ea5ab16c9aa0da708ba3ea5ad940c934c84fc9c6342ce15e8d924d92262caa6a5eb64c94eb0c64982619c23552e23699bfd463560e6c956192bb40cd55b8b54b44eaf4d93047f638b731db63fd3736c9730d2727cc76992d1831f40dbe9b)
(br 65 (k 7 14 0x162d33047f9c25e9aa60adc70b6c364fa48b1c2649d439fe39aec5ba2e4f93d45d299f870c4d8359c8736c5bcf63e7fb0c30d4e9ba4e42e0e384c37f93e558c9354c327d6e183073fcb76d83fbfc9729d07698750bd53cf49e8febb275150fed9638b5204852449d176a9305be9b) (br 62 (k 7 13 0xbd30c2c859d52917a934542459254a74d917a47db2649c210260cf4398c7211616090aa4a63131b25e91a4ea8d8e5b84eb24c7305be2dcab2d48d3546f9aac96d86cad49930cc724298a066cb25a6a7) (br 59 (k 7 14 0x28cb522cab24cb70b563992db27c2359227499699b26da1c6998e7313264896ac4d523aa9324c19c89321ce64fb0c5b98e354c75aa445d9625b9a6264c11ed1f2dd866db841c2c3538d5384878b92e839fe558d530ce13fd6e186ff6d90722aff698ab07c4f3fcc147c7f63854b24d32ecc7305be9b) (br 56 (k 7 15 0x17a5b9265da62a29b6ff47463c242057130626b3893589b640cd9cb860d146497b1d4267a504c195b0c648b737cbd58a1c6196e6f98e909829117658922469aa5e982e11824c97a838bb648c12f4a76a9b230cd52756e1fec3354c12ddb62c4c32f5a6162c934c85244d51926aa5aa911ac1275be0ea9890abd2758e9b) (br 77 (k 7 14 0xa30fe8526240b54c114e4393e3fca76ab0c4392e538c18b8a761a0ee118649a0ed913e7faac2751d514a4bfd92206c96187924cbd2d4916aadc6496229c973fd866096edb0b14f8fe4b94e17658a1ca725e0ed31224c96a4e83fb04b59687f29cbb2649d428993057a304992f49d6cb1c0a749a06b113aa92ad9240d6e325762d5aa2d52d63858a528aced1f40d82df) (br 97 (k 6 13 0x12d10b3850a47cff4c9035196eb135498945244419eada26a3a4c65aa912258b24244a92049f2149a15c996a549968d9354dac121670af42a6624c9229d) (br 72 (k 5 9 0x1465bb24e11be5ba5ab5354d930437c9a2aca3429b2c7) (k 6 15 0xc7474d337c44c4590a4c9cca312d8e6a839cb4bd215be4996e6dbfc5b90a4693a24d924c9765e8996a84c90abb2adb21aab52dc85234996da1c5d9564997a2f4df608992a4d52f52d6c96e699b6e1))))))))))))
(br 44
(br 107 (k 7 13 0x304d53641b4bd235622c53a6c9aa609dc5e870a3ab1304d52f4ee2f54f2b0c3589b2608b1174875ea6c439474c45547562708bd609aa21cb1385b30703567aa718475455821c24dcf5330c30b4a5151d57a244af28c876c93a7d) (br 89 (k 6 14 0x2da063993ad331cc32f45eb6424d1a58b242a90ac11094c4694e93260b540a3608d2649d5293656a468d9488df324d35e8934a4bd4c8d53653a7d) (br 71 (k 6 13 0x3046c932579765ba74bd324b11926a96e6f9a66d864b0cb734cdb3ecac3a9b28aa523267a412127092231cdb3ec1c6c96e4e84891abd274992c4e29b) (br 65 (k 6 9 0x4a5153645e96264cf421499274ef611c28ea1248cac48c1c3aa2a6ca522f49d3267a36e5636d3d274d9839f46192e514c11fd8e5b95e6f83fb1caf182df34cc32dcfa9b) (k 7 14 0x2f4b1324484c1a2a3a475c2849232b09d324e617b314251d2e9c2364c1276727717642491639b7070b76a8c3588c32dcc75e8b16486d60a6c578ab6498e699865e864a756e09ec1146458f655b1cb70515a555505824e97a3c992c31924cb4c6491a7090a4cb6d4e7d)))))
(br 38
(br 56
(br 107 (k 6 12 0x1214a481514ff31cd5322b487aa0a745e90e4b5626da429b10958922234d9354912f5c2a08d9456432b13e578fe6a9522a5214e96237cd5455766cafc2c49d998e1354a9274b1858872049f385b307) (br 95 (k 7 14 0x474da3e8ea09b2bd7745484c74551ac118e649b291091485b2bd0c73cad2aa8e19687f9872d3851d3a9922e8c74851a4757ab122a6c8df3a8df2c57aa90c8b54bd3c9b24096290922364b124521b48791e8b13551a356829d) (br 89 (k 7 13 0x2348b25c9d2a42edbe638df31cdb8fdcc579be638db37cbb31e3fbb10a5493a1beb113b214bcdbb984eac5214bcdb13b61dd9dc428ba5e93a6a885174bd3549d3b83ce45690543d5052d324a73d0c37f92e5796e2dcd56f98e9b16eaf8db3f95e979fe2c4bb455bf2b162609b22a49d2c5a65b9be638b1275b707) (br 71 (k 7 14 0x36d212c4b487a204bd2c59296a833d25e909b6588d31e43d17a58b25414b67a2f10947722b487a64a829686d9a78f15f57214d940d2d20e5c979b6909625a43d3252d5067a2c4b487a64a8296cf45f7328270a5e909626dcac5d96e6998e6dc1c11a428dabb2dd824888d2457a4e8af37cdb549629b) (br 65 (k 6 11 0xb11a66f98e6d8bb4cd1536776770f20aad21ea5aa09933d129619b72b1766dc1c1ccd5549215e93a2dd629b) (br 62 (k 4 7 0x304e1364d52f437d92609865baa49d) (br 77 (k 5 11 0x11a2a8dac1244d90d34851a2e8eab127ad51826aaa42bcd32dd1a54962bd0f22c51a9d) (k 6 15 0xbd2342e9aa5497a4693a18eb14847fc4d2f36f2e2c481324d52a4bd2349d247767717a468b10f7134852f36cef7328a8492270cf469921619b72b176639b707))))))))
(br 152 (k 6 10 0x126756345a9aa9d1ab291b663b646a90a2a51d2f49db086f90a77b98d94a45e4853625f1f565474ce0ea7) (br 176 (k 7 14 0xbd274850c2b5354d92a4e10b74e9c254a0463b046096d3656a1853a214c330552304e12a4c32dd7a9b054b04b5208db958c736e0e1d49d4da3c3f8b73848d60929454d9548a93857a634754a454a4260b656a204614853abf1215a9b2252858ea8d155822f4d9708e1184d95493ab3) (br 164 (k 6 9 0x755e93aa09b26457164a4444c9b4688aa34b55f9ae6c94ec111a46cab4a56a6c9aa1b35d4257ae1) (k 7 14 0x484a92169e9b2c11b260952e113a3aa0431cd9609aa6fa7a37e5615e4f9531f4549d3657e418d924c9d4f46fcac4993abf478c12a4d9275ae304d51832b1aa60afd4e110b736cc385a5230a2a3a9b22f4b516e70952c15386d9352a67a83a9d1e0c12a63e2f4eb914a45ea0e6a96a60952d94557e2a4d914ec1355ae41)))))
(br 32
(br 107
(k 7 15 0x234304bf31d1a2e88d474da96ac4d924453a2a6c91d5a5623c8b748af4539626ca64d50d92c57a2a90a8eaa4304e12645b986a93561627c99384d53f80e46f2dcf2235524caf4378f63a9c24c96ec13554e29caf11e4892e839324d95ebd17aa915e51b05b27d)
(br 95
(k 7 15 0x6f992bb354a70638b65a28a3a6489727c9b3691ab11628aaf4790da13657b657a9106d3248d58a046c9628aaa4244b52a4c15386497b1f3a8bd9489729c9b2bc136d527ca334a42b511b70a4e812444d9023f95ec91452f60e89a36324431fd1e94aa4c16c8792dca93062a7d)
(br 71
(br 77 (k 5 12 0x4c97a754a515364305035d8862b881aed098a8c23f8ea6c96271) (br 62 (k 7 15 0x17a5496ad92065e9d454c552915e6496e6a8af6090a5e9533d0d337c4f9e90e90946979b7a90c9619a65b8a3639b79722a948b56c8d5324852f4a99ee14649522acaf37cb760959577b2504e1a48c92d6c3730c96196a5b9a66dcac9e9b307) (k 6 11 0x18f1719cd52a4428db3d0ce8b9aa548851b67ba91b22146d9ee5c33a2e6a9522f4851b67b731aa5b9be699b72b1765b9a6639b707)))
(br 62 (br 83 (br 105 (k 4 6 0x3c9b2b52146395e5ba64a9) (k 6 15 0xe149cd53fcc910b26d7a469226a8752f4d56088d64b1cab2d45e9524696a64abcb70b726d82469aa409225a9521d44898254cf592df0d528cd95a96e6190a354ab384b74c952db)) (k 5 7 0xbd85cf4751825e9532917a3ac54609a66198ed9)) (br 65 (k 5 10 0x42d29454d90da42cf464982128ce6a953611b661cac639b707081649826c92d589529b) (br 77 (k 6 15 0x2c48d244c73542c51a9ea3ac9051aecc736cb1468aac106129cd54a4754551a699866c92258af46ca142e97aa9) (k 5 10 0x24497204609d485162489aa6d1163d93243992bd1a65b976439224c9c25e9aa8d)))))))
(br 26
(br 56
(br 95 (k 7 13 0x3e87a8e8aa2526ca04dac11615a498b12b49c2916ca52538918aaf4364fa2a8a75eaa418e79368ea64ac42a4bd5c4b148491b4857ac48135490a8ad92f46a97a3edf4a236c364fa0ca12a2922d51b2b12a4f224caf2f6829d) (br 107 (k 6 11 0xa930469af45e9f4549825e89d244d52a4c110e58ad633a3abdcb9dc549823857a2c49d354a9304bd3bd842c46da0c6f34c521628ac0cd93c915a08d996a6c5d93a51d0b5884eaf5b307) (br 77 (k 6 12 0x1622f4c1484b1b48c137969698a469d0460952698df2d0639769d245aa428bb30d522a582589e4364faa697a8e962c9) (br 71 (br 83 (k 7 14 0x1212c54138470a5e909b658cacb898290962a09c2245454251d38657a91b25ea062f50395e5c8ea8a849c249d1795dcc619fe0ca3aa2a12a09c25151d424e195d846d861db4ff5151d424e19e8db1865b9a66d98e6fcf75236c5e9b281cf72e49d170c33feda8ea8a849c33db98b136c619fe8ea8a849c33db08bc6998e6d96307) (k 6 12 0x9d13a3fcaf2dcdf31c3a5151d40d15424173d13a3fcc737e7ba92da2aa3aa2a127089d3bd84979fe6fcac5e9b24e96307)) (br 65 (k 6 12 0x2ba618aa6ccf46fcac274f221cc6aa977071865d9b6639be484b1504e10e85d1b49d3b85e9927d47545424e113a77b08db2c4bb4a533454d91c277958c72dcdb2ee0ea7) (k 7 13 0x11d2744a57a6a93b3d23a4293a5ed84579bf2b17a4ec1c325228e8c1a2a12708512825b1e4c93b848db51d24345424e10da5e93a77b9945424e110a5e8da4e9dec22c4c1324bd958c12f4c983a9c378a23c99245caf3fc4eb7e5636c699923ccf43ce5c6d85134c79282c99edcc6097a64d845e17aa70e4649d4d92760e7d))))))
(br 152 (k 5 9 0x31cc32f44ea526ca6cc68c9474b53553a2f479244c92a49d6c8bd47652bf) (br 164 (k 7 10 0xd91fc9d0b548a82708c72dcdf38582a71827092f3fe56304e1838a6830fe4e8bd304e110e51a5e6dcac6dc1d4e8f0b8b252d2d5222f6824546136455609c29b04da9ca32bd826c92f1751321d7a1dcd91853ad7) (br 176 (k 7 14 0x5a9527f3649d2822897a648d52d49d2a4bd1b2c93b864b0cd336e5636cc783a9c60952708bd0bd619be6dcac6dc1d4e8f0c92a4d92f4c24c8a918582708c940a6c6a8a29092136592154b7384a9608934a49d13ad95a8e15eafc215826a93a184c11e5521457ad7) (k 7 14 0x454d92744ecf46fcac94a2a6c8d92a53abf24270893275133b8909c33d2989db98df958931d49d5fa3c4e8d995a0c5e93ad722a4ea522f56d3649d45529635094d656274d945529b98d94a57ea71825493a304709826caa49d9ea0e2526c8c22a952c1182811b2e14d8a927436529154a9609c240a6fb2304609c3a913b731fe6fcac4ec1c608e11c29bd4875276e7d9598a91b2b50d990a757e29)))))
(br 20
(br 107
(br 56 (br 95 (k 5 7 0xbd4b4bb1825897b290aa84c541e5694e95251982d9) (br 131 (k 5 7 0x18eb12669d15eaba064d666bb09d3ca426d82d385630b1766393ad9) (br 149 (k 5 9 0xc12a458af4619825e9dc4e9b26a9525ea6c1847f609526c9326197a7d) (k 7 14 0x42cd9454589aa549823857a2c49d35461aa4c10e15889e384babdcb8d923a70de44e9aa549822bcc31a57b97dd8c12528aaf423562549aa6091d4557b97d49dc589826a9525e861ac4db28f2e2a4bd08d589466de5f528f0a930470af4549825ee5c548695e8d92f6c3bb1824557a30cc12f72fa93b8bc7d1826a9325488d588e14845d2c57a9b)))) (k 5 10 0xf24ca2a3aaf45e90ad920494a2a519b2c1061858ea6caa4408a2909b29d))
(br 95 (br 62 (k 6 12 0xb5354a9304bd4f41fcb7648f25496a2a68e9d1aa5e93b2912e4d946578511aac098470d85215a992144909c53a23c9d54982d91025493b15) (br 84 (k 2 3 0x61a74bd) (k 6 15 0x70cb4514748d2129888396e6f98663c2428cc51d588d29d0a2d8484ac44a7221eb4b314eb6426c8b2353a8a962bd0b14551a5e9b2c914530893356529e8f23fa2a6c91d588aac1))) (br 71 (k 6 12 0x933649d1bf2b0d2618c3d48df959c46c9630714c308ea31db24e89ea2ac1354d911abd17a5ba64309b2a92745eac4e29b) (k 7 13 0x3fc73384c3146af31c399c2619295798fbb0e16f8a35796e63ea4429524e8ff2bce130ee63fce12bcc317a54a3a4ed8776234852f4a92743993a6a98f73d49dc579bf2b1c257c1c8a9b24e8df9589d839f437c7f24e7a264bd1d47f948c12f4a98a8a94e861385b206d5da7c1febb4facc41da6af25c609aa64b6c4f92ec32dc609a66a952235624eb7c6497a1fc5560b1ce29b))))
(br 56
(br 107
(br 95 (k 6 10 0x17a94ac437ca3354b1426529d0555895215e912a4b15ec541d5624e9526aaec5484d9e53a204f651982d9) (br 131 (k 5 8 0x5e98eb118e9d25aaba66a3aec242755e87231cbb36d214e85e8ab6d385630b0af26d7a63976d9) (br 77 (k 5 11 0x40d3b589aa5ea35692074113a6aa76428bb45606791825497a5b4e14c56290cb49693ad9) (br 149 (k 6 12 0x2a49d354b734cc324258af45890a469224c9aa5493a2bd7a771865e9f4425629790936515909b6a7) (br 59 (br 212 (k 5 9 0x5ec2d29183334543caaad913b2f52d858b731ce130666948bd8a89d4b5b397) (k 7 15 0xba3aac45b93e8d2649d354a9252859c28aaf4608f2aab641fe639b47558902469222c49f2bcb74c9aa5493a2c48744d2167d15474675ee5c4250b456ae42e76819556c89d2ed291825ec544e9526a8ce40c2c429024eb672fbb)) (k 3 5 0xbb42d153647d))))))
(br 95
(br 78 (k 6 10 0x6f9a68d5f5690b69d9263b863a447330d7a790d28116e4f97a61aa431e120ee792f63a26caf6966246ac424cd5484619262f922bd2c4f2486fa107bea72c8c84c8aeb315a4a2d9) (br 84 (k 5 7 0x769e9225d47494a2a4b5b27d03ed85b28a962bd) (k 7 15 0xa73547d47427a948af29db2811e4da3a8579465ba04fac10db2dcc94262a0c28ab2576948af23e754a5c22dcbb29daa8d0df948c99e94e32470a444f946539e5b224e9129cd98aaf446cc73feda9e828db6aa5b6d215d3d3fcc73c83aa2eff4ec7fcc48da2ee1968e129b092e83c9b5698e99237c839fee1304db15f5722b2131d1a37c839bee14757ab1)))
(br 83
(br 131
(k 5 11 0x9eb24b1484b330464b4cb71b26aaec515099ea4258b1c6396e589c2db)
(br 77
(k 5 8 0x2dcbd27a2f626909b34513a7f1a66fc0c1e4dac1)
(br 149 (k 5 9 0x2f592df384d5364a0a42589c2d30b14864e304b18b9fec31868e9c2db) (br 59 (br 158 (k 4 9 0x1024ea4260d1464c7509244e1) (br 176 (k 4 9 0xa9264c9174d52f4589826d2349d) (br 212 (k 5 12 0x13927c73216c313a4fa44e1081354c92a49d98a8a2349d4e6128e921489c373) (br 221 (k 4 8 0x90d150947490a44e11213068a84a3a7092397) (br 185 (k 5 15 0xc75891a409b26a9925493b3113e9cd144ec251d13a4fa44e1) (k 4 6 0x1b6af0da8e97ac313a4fa44e1)))))) (k 7 15 0x1c2d9214a923a70b04589aa5e8c360944699b2639e43e8c140e8a489c32d1fe70d046097a58b2430cb12a4e16c9aa5e982384912c4a9304f21f4e1354852a4c11e8a92c65a3868224541304bd2c5921d09d244b12a4c13c8d5214a93047a2c65aa0891504c12f4b1648d92a4c11b6699447fa2a81cb54118e7917a58b245e0b)))))
(br 71 (k 7 15 0xff2dc4eb1cdf10a4e8c737c8e2bc97186ff2dcdf212c70e885274514e185a3a81a2a84874173d18e6f8937fa5e2f49d24e4b96e7f98e6f874514e185a3a81a2a8482e7ba915e619fe2aa3aa2a127088d214a9274ef610af979fe6fcac6a9b228ed92ec7f275a66f96e34db663c1ca085b25c48b4e5a2a46aa74b13c8c11d4bd27447582b14686124c7f1d484c54b1365929b) (br 65 (k 6 11 0x4a46f98f1f0c63ca533710a5493a3549d9e9dc6fcac37cf231ed6aa9770717a4b93e609863fdb65796e2ec7f639be9b) (br 62 (k 5 10 0x3649d0f2a08a224cd9969933d1266c93b731bf2b1b23a9264ec1c5497a648934693a9b) (br 77 (k 6 14 0x810df36cc7468aa1e47f36b0448b54d907536c6d235aa5ba642d92e3c8c936cd34692d4748d3aac419261b5473474baa920e8f9fe519663655e5b8d316d8e61af431cbb2c45daa4d93c91a9d) (br 131 (k 5 7 0xdf31caf1623f8ebad15e639b76b0bd589b3550d94395ebb) (k 7 14 0x174d5234bd274c715e6f96e63dcc4b95e5b8c136cd56f98fbb0bd7f8bd6f96e6392721d572dcc7b9ea42f4935890a5493a18685926ff354c71229db98c92c4852a49d0937fa5e6fdcf9a3fc2eb1cdf162429524ed8776214a92742c4937f93a6a98f73d49dc2647a2e97a2f5aa145414e96b4a47f992639ab1f0c7b58f294cdc6a97a4293a77058bd1b29d354a73d06dabe5e354db30cb77f9bf2b)))))))))
(br 152 (k 7 13 0x2a4bd8f9d58d0c9505369d4a441c9f699868b98ed923e949b22a58d2752918ed93b89d56c8ba5ed94a45e25f1f51d3383a9c3a8bd244d5325262a71a0df2dd926a9531f4e8e12f44eb56521a447872288f630af4ac97aa0b5491122c92a428cea228ce6aa75b2bf) (br 164 (k 7 14 0xbd1a424d291d57a2f4d56c8364a2d54e8b8cf49d3649ed05920e4754a56a9104e8eab548932348a0b42992d5b231141648d23c9b26108e97ac92149d23e4ea52b50db5ab64c3610c3859266c9151847f365362dca36b86352d46c54d95f851b1cb32dc89936d725edf2fd4ec117a3aa5246d2d6c9aa1e9292fca74683a94ebf4a4d95a932e1) (br 176 (br 107 (k 5 9 0x8594e42b04468b4a9cf2709294caf4538ea1eaa49d17a4e952d9) (br 95 (k 7 13 0x5556926c28c8f6caa5411e41bf154a582709aa8d1261531f24cea24e522a5211e46130430b545d1c2548c2909837d6cad42d49b408425aa7930a42549b29d24260847aa521305b246b246c99254828db2539e48d708a2bd) (br 77 (k 5 11 0x852f4d930a82c92a49911ac111ae11826c91a81) (k 7 15 0x1fd151865b8e16fa4c5798ed92746a8c254982428f2206d2a08a2648549854114461a046197ae11926f98ec13b8c928cd52425b9fec334c64b6e562dcc723a70b6e0ea70c28a85eb04c9264ea31db24e8811847950451324325866f9b72b1a65b98e6dc1d4e8f)))) (k 7 13 0x1134a5153649d13b3d1bf2b2528a8a94e8c16cafc60a427087f274a624c9d1c3133b8df958d91d494a4c2d4a96ca528a8149d5fa3c6c93a95a0c2f4d5306163f8ab35529498a96c93ad72e69697a6ca2a9493a47d2d2f4d94549d4a776275154a75218ed927529c29473649d455292838d42535958d94a57ea7))))))))))))
(br 152
(br 62
(br 95
(br 108 (k 7 13 0x12f2a49d3889eaab2f50ec28f2373923657c412bec2586862a49d9ca8c1249d28d4e2e8b0af49119296aa539274e2a4c1c29c5f30b3a21c615e84d92eb5348e209baead5122d56d21d451c51a48891234b36485753dc8944c92d53ad5) (br 143 (k 6 14 0x384c94e4d50bd12e57946a5498511e53a710e64a4ff49a06aba7297a361370324d6e619461dcdb11a64a4cc328cbd6aa9c49d3f62470d5d396a90325ca33565e324cd31e3713) (br 148 (k 5 8 0xc48bd56ec238b7c5bb6cc72769e8915ea92388b54f5c2d5) (br 83 (br 141 (k 0 0 0x0) (br 168 (k 3 4 0x2dcdf28f0722ed5) (br 173 (k 4 9 0x97a72b72aea49264ee7a5ea1e8bb54df) (k 7 15 0x6a9d46aa249d206579265e8ba274c76f857927073d89d3fd6e51887d5d3b2f5ab3d02ecf60e5b85d6fe3424c5d1ee7a4ec93524bd6a9464f49d5be0c8ea5a3b93a2bd0337c5eadca3276d59edbc649c26697a4e96a485be2acff5b946274b5524932f5ab65)))) (k 4 7 0x2dca3354829221be93144f2711ab911ab13)))))
(br 83
(br 97 (k 6 9 0xd91574e99252adc549b26494b392ac28b3d3362e194c98989d294bd878bd82b5496895b2b355063e58597ada531b) (br 109 (k 6 13 0x81d845d1c5925999a63b7c2a592669565a8d91c58f0728c20f1f4252166adc83a0a49cc9334b32de3e2753d324cd2acb389a52d5) (br 99 (br 81 (k 0 0 0x0) (k 6 15 0x4e46b13d59414cd05b364bd8989eaca0a66b5466905484cd83a72710d68299a7b2148f19b1b13e4f5211adfedf)) (k 7 14 0x2a4892bc335212484494491d88a91a91f4f73a475094ad2146d1f9c9032bcba38b24558412a47164af52916e5996a5eb542bad537ca3277335a99a1b242cbd3b1aa8da7d6645d270812149d244cd8192696cf4a9abf335b86fb255ed3))))
(br 71 (k 6 11 0x2726ac7cd90df8f8d54ea526c82f490df8fa5236db20bcdc6c9c45197a54956699b657c4c31cc34e8c331cdf8fa522bc9f36cc331db2b3) (br 68 (k 6 9 0xaf36cdf1be6193431c6f21c9f6aa37131461871f1aad91ab29a48df27ad541c9a35431dbf1f17a96b65299b86393ed528e26b3) (br 108 (k 4 7 0x1aabd2d463accaf14657b0c2d44bacdaadb) (br 73 (k 4 7 0x59adc2ccaf6fb34bd1298d946c3266d3) (br 148 (k 3 6 0x9d3c96ac7354bd) (k 7 15 0x10316e6dabc40d0689cf46d8ff4ecab639865a9aaa895248acc355666351d51667472a2b28a99e864a924887938adcb52a4af1864899a6aacd3a09d3558eb32bc6aa5edb37cae30cbd354c216edf30d13358db30ceb1f))))))))
(br 50
(br 68
(br 107
(k 7 15 0x4b56294b0c9134cc72fc4dcc758b349d3645551d4148d5e8a32ed9a364a35fcbc2ec8b25c9389e43a9cab5e98e5f9224e8bf548a32a4bf29c5897e9366b7c4cd7a29d9a6197e266bd55d2d5da52d509dccd47366ff07)
(br 95
(br 137 (k 5 7 0x1b2324cd9798e8f13d648bb669525aa8c5e96ad5) (br 83 (k 6 13 0xbd17aa39b2aad257f388bb34c932e8933dc1c499b6709562ad7adf19a31d7a5ab546a90246926a3) (br 191 (k 4 7 0x40caaa6a28eba96b64b11036fa5e519ab29) (br 56 (k 6 15 0x15d4754d8fb24d52f49d17ab1163474a4d90b12a51e6f9466ad6c27cb12a539479be518bcc7cd9839abc70a937ca3356b7b5) (k 5 10 0x37cd5186a316a6697a108c27085d588d5122a31273863e6cc1c77491b258a5237ca3356b65f)))))
(br 89 (k 7 13 0x15343a9c9f14e44ca36a9c2ff0d57f94e4bcff83b4c234cd6ab6c4b5624e849ac4db2759a5d96a5582586ecd3fc9b2d5aa126cd1a57adf14e58922559b26a8876696a4eb1c8793e7f98e17a96c7d4b3355936636c3) (br 83 (k 7 14 0x26c73136d5093c7d92549765eb7ce110e8b9c255b642774349ce126d2624d521bd76cd1765352d2756ad32265196228ce64899ac70aeb556a709a654962668d963b6c40d924e9526c8a94b44d1b46cb2482af4ab6a893a6abac7cd94a636c3) (br 137 (k 3 3 0x1fed518f1b) (br 155 (k 3 6 0x28d072acdb31cdf) (br 164 (k 4 9 0x11b3545d9625a94628cb5639b655c1c5a956df) (k 6 15 0x1b70737c63a1e4a6366a85150ebb1fca327cc736cab838c7335be30cab36cc718e66b7c5213e6d98e55c1c8523c6399adf3549a1466d9866fc7cb118f330f26d946d94a5077f))))))))
(br 107
(br 108 (k 4 6 0xbd15270c1cc313a9697e48952a3) (br 148 (k 3 6 0x5352f37d3b2f4d5) (br 153 (k 4 5 0x87adc87a42df19a58c1cd5) (br 93 (k 5 8 0x2c4d5274a91be83af5034b440d626197a6a90351) (br 88 (br 173 (k 4 5 0x21eb731c90a1edf2c263a6ea3) (k 6 15 0x13b53c9f1ccbd17aff0fe9d093d5ec3476643fa435331ca3cdc49a768197b8329a6fa0f7917e40cbdb68d330cc72f54e9ba276f)) (k 1 1 0xbd))))))
(br 95 (k 7 15 0x24c7514e3a8c294976a90a91e4ba968dad93841d55249976cd036aed9270a5228ca746db28d1b223d523caf430c5f5e9b630d5230db29d0754a4bb54a04649c2439298d897424a92749b6f91f4f52d10f0336463af60e192c33848726d6eb103ba9d2227d925e902d5) (br 89 (k 6 12 0x8394ec9384d923683b4c588fe9497a4eadc8399a2a56edb0855893a48849ac482a74852459a5e976df1622c56ec70cd31d6270992489529c85ec7cd98db0c4b449b35523251ad5) (br 71 (k 5 10 0xbd20e5b9b66fac4912a430cb7589aa1b2b120592488cd2c4732ed524e8df2dcc331d7aa7) (br 65 (k 5 8 0x9727cc736cc337cb70bb31cde2c4bb30e7e21c911cd4630d7aa7) (k 7 14 0x3651f334a3162429aa669524eaec13766b7c9f25d62db1aa4fb0cc71764f9aa5198663af40932e91a5eb353a36cc958adc2366db34d9236c312e3991a4fb1d626a88724cc71767f90e8d2059234cdb31cc318663b55293652234c3351d64b6c4252d43daa9ca36c323a26893669feb7146b6a3a96aed520770e4851448d5bb34c331cd94e8e1334c913adf2dcc730d7aa7)))))))
(br 44
(br 68
(br 158 (k 7 15 0x1b70737cd56d4d70c7839be6ab6ab32c2a689241cba9c86d8ff073d90a695053252d6f89d518bccb505325aa364cd10a51a74814a464a0a96a72d5c88854b53927657a0696b7c82b576aa721e5f8ff48d1d4150997a72415096f8c948d056ad6c52992588fe66955414853265e334b19c85e8ba52d5505325ab13) (br 170 (k 7 13 0x5d2154d4e4d511bb09aa9ccdc6f98ed4a6f5b145839be6aa0c2f5fe4b95e63c4c23446922428350966899b36ba234e1a6a5a3857aa70d38d9172966dbfdaa34c53a92bb36e0e335be9b29a6aa724a4b12f8df53455b5539ad86697ad517adf28d4e19ac4a72a6cbc9ac6c46b5a488ba6497a66b5626bf) (br 194 (k 7 13 0x34c335ae3fd4e5fd0c5ea0aa38699af515da523863e42cbc47d8e4b8c334d4e23e8f5fc6c6998e3350631ccd4dc66a0d362c4cd6b97e25b2726c7f34c3f9a6353848faa2699c20553b7c2f69aae9c20620ea748fa8ecd13a30af466d144d468cdd288d01a1aa744d5a8bd8293336592d5) (k 7 14 0x45d0f2bcdf2ba3863a5ea5aa71be6aa0a96b5c5152d6f9356a8a36c5894e51b35626bf0bb31c9392d1c8fe699c2a76f90a2ec5d23edf2160e3352d6a98d5e5611ab5b31ab08df46d2fade8c6a8d5ade44a2a526ad244b5be6aed497a72429aa37cd5b0870b7d391b72f1b6d525e9c9be6ad84699c307e6a9d1e2146499adf08553945a48d99bc1c70b553637c853546cc1dae4d))))
(br 107 (k 6 11 0x1e45ec15414b414a588bc5d9dc9ca6d6e2ecbd6f9aa4cd513660e4d17eb08bd27e93a5a9cac68e48848d1a96ac4235629d2f491a89512ed5b5388d4b4912f5b36d) (br 95 (k 7 14 0x15d2f4cd4b44e97a41cb737d1b588cd2f49118eb11fc3551a1e8a2a0a763e1bea514ad5324b12757611a9d0f5a51e52d25a912369c88d83a5ab10d546b25b36d057a34551756246ca34b4556c9026a8d95444dac57a488b1594bd17b29528bb1fd9b551293549498e7f96e6aa9c752ed4a2457a17a6198e669b2790f5a5122a69ab414153a408df13ab71b25e8bd53c1d633d) (br 83 (br 131 (k 6 12 0x1472ed513645d8812449da89b36d0d33556e6f95e639766497a351624897b551926a9024293a5e9233d) (k 7 13 0xc93546a93484a43552a26cdb49c8e1334c92f56e2f4c96f8bd6acf4aa93917ab717a64b7c5eb567ba91aa37c4eb56da2f49d214911a87fa5eb1246aa19a5e992b728a4eb7c64b567b7313a5e8c935481214bd2748d3bd845b97a5d95e6f9b62dd394bcdf1a71b354ef2b16e2dcdfa291b34cdf818fe9b)) (br 71 (k 7 14 0x19c933549b9ab555b46f9ab3d12f355d925e6aed487a5f5b44e7ba917649893aa93937cd51be6ad6e7b730ce6aaaa2967b6125e6aaaa3567b4f1aa6f8bb37cee366da2c4d9aa8df3567b2b1b22ecd9b68d9aa8b1294915b67b071b25d8d9a2a0618703588fe9b) (br 65 (k 5 12 0x6aaaa366da9e9dc6aa7b4f1be6acac366da31cd56467b070a2aee0e9c98e6d9868d9aa5b9be9b) (k 7 13 0x37cd51b3071aa838bb36693731aa3653783d3d612526ccac4b9263f9226cd549c9aa37cd526ac237cd51ab7f95ed429493589223f8792453a37d766cdb431e0e978b124d6e2949124dbe162df58539da8b74bc49b7c7f99263c1f466a8d5ada273d0d330d76709aa6697a4890511a794e8579b68d2449d6c86f8df44e7a532366fc0d6217661ac4c9214d5244fe9b)))))))
(br 38
(br 107
(k 7 12 0x13a4694ab723a90a26bd31c55e5e90a2666aec7fa6e1dc9b6fa5e3fd534cd4783ac4978bd2c52b26cc76f9ab2925e9c9be6a8d54da9c41d7a61b641e5554148d5e8bd6999a424534f2aa87182af4c720acd6f85e90f4259aa6d5444d7a8d0bb4a53d5e99b054b5aa1762ecd9389aa354bf9112799a8e6cdfc6cd260e89)
(br 89
(br 56 (br 111 (k 5 11 0x53962a5274a90932dcb182abe9db345b8b169af45297ad52ecc7) (k 7 15 0x15e7fb4cdb04e91adb34cc787a46849553248d89a0ad50d95d9a73910f3fd866998f1b1059e8c7588bd948c736e3e20a9d4a4fe0eed336d4e3fd26b725e3c962909b2669473fda646cb15b8d925cb734db62c4ff2dd8f07)) (k 7 14 0xd3334c936c7f97619d8f1b0d336d1e63ce46999a97a1444d4b4bcdb226129b69da68bb43cc35e9553259a21e513267a43e5a82b546c99a51da634db648cff2ad8f0708dac493669a65d8d30f2e15e98edf))
(br 71 (k 7 13 0x31cdf45cd51b66fa5237c9741cc78d8e16ad24839628d9bf3718e6a95f1318e2ecaf31cdb838a96a8b15b9be711525e90a8195e6c8d336c7fb7d2f1524e97ad59e8af3646f8ff5b9ab3dcb8a91b661a72638bd6a9bf3db98c32bcd336cdf95857b4cdb31e0e12645b3440d0e708e666aecaf1764fb4cdb31c8fa524152d6ab0d12a7) (br 68 (br 83 (br 111 (k 5 13 0xb524e90b1abb93658a368fb24d31aadb0d55151b499b6cd162669b6c7) (k 6 15 0x4e94a177554b505669052357a1b2bb6496a558b569864a5acd63913425056db546c99a274a96aa5e851056a8736c99a2c4cd639260c7171aa8724da62a4ab2d5b707)) (k 6 12 0xff25d0945d0506aa1d764b93e578b533479639562a4b12adb7071564a4b1618d5214975dc6c47d92549aa27ad55d8bb6399adf)) (br 65 (k 6 12 0x204ff5ba5e6a9be770df5da666c8bc6d9bf2b16e294bd6acf45b97a5dc1c2ecc736e0e428bd30cdb31daa5b9be9b) (br 77 (k 5 10 0x36cc70bd6996e3658e2ddb70716f1b0e1325994254a4e8c95497ad50af6693d649aa5d98edf) (k 7 14 0x6697ab71525eb7cd50db3fd6e979aa324c72f4bb6f9dc2f56e6a8bb36cc74bcd5176df3b8bc5b9aa3fcd54bd3946c31e3e69a665db7cee3552f4e51b266a3976df17dcc324ff5b9b23d9866d8c96f8db6acac5e9927f8c931dbe13a82b0c872dce1334c7294c92f5ab3d0c9699aa5e92f5b8af484cd5d98e31db707)))))))
(br 32
(br 68
(br 158
(k 7 15 0xff31d29354839be6aa0c2ee0e1fe639c529357223b1466ad6c6ac4c699b6324cd6f885519554b5050bdb0b24669925e903918385d9056197a249746197a8524475294c9192cd6aa9c19aa337eb66a86399adf28cd553955414d589b5c18e55c1cdf357223346d2f4be1925d1b4bd5386699282b56269b)
(br 170
(br 107 (k 5 9 0x133364a3a526ccbc2fe1e82a428499adf22687a662f54d94b54999b241a9307) (br 95 (br 137 (k 4 7 0xbd334a35348faca5da526cb5539) (br 83 (k 4 6 0x2e8f70711a6c97ad517a66b7c5496aa3) (k 6 15 0x1754d3553905ed7ca94d4e18faa2a38bd588d56454d949b2710d5536526cdfc588926c91b365aaa28d594d24589b25f))) (k 7 14 0x649aa8d0f54d4b46a9be61af431e3e99976cd23626ac92d4850f464974e1a6846a94852d43dae8a32c521969171ec40e3e89b6c43daa8db0d9a234c930cc75ea9c5da666c94d3352d4ad2948d094148fa53176a91f2c5334a4bb34d178d9514d4d90d52a4e2a890653a92bb34cdb8386db35be9b)))
(br 26 (k 7 14 0xbd1925a97a6aa9c3c8c9174bd3350625283d18b14a6921bf1f365299b92d31cb1534c9474b51922c56a969b45295258992cd16a64af54f9d04528a5a3cb5c6f94628e266a9293542adbe1747b8395d334bd6a946a71b258a537f1466f9aa17ad537ca353d6f3abf) (br 194 (k 6 12 0x16119a96a3b395342f55158903545762f652334db8fcbc851534be3e6ca531b09b2fcbe23ec8afc7607b6698eb335e6e4194edf17a0a949e3ea8a525ed750546a9a28a8d695053259ad5) (br 95 (k 6 14 0x15b049a4c7cd92c529135384a98faa247e8e6c96294f1c249aa053d1a49626ca53911b258a537f1528fa52589b2711b258a525f) (k 7 13 0x11f2c4d94a44163e589b294d245d9b294e8c24b326a9b294e4437e3e6ca53370c336cdf8fa66589b294a0c31e366f9aa710d57fa1e579be638af37cc71bea7e478e46cdf31c9b587464bc85354a319adf15e638a6b618f1f4ccbb365291be63d6c5dac3a341863c7cd94a66eb315b5d8bda8a66949b2d7))))))
(br 158 (k 7 13 0x912f47518eb1364334d5529b21aa912059231ccd588244972e8971eb54cd548c71ec8b5ea9c6c8b1244a953a0c5e9766c870a9479364c90bab12f45e99aa953a3c31ce1354cd324bd5d8c9589b253539214df2dcd5538bd10352952bb2c4d9b6a269b) (br 182 (k 7 15 0xbd079244a95398419a251852d4754a5ed944697a7514e5497b5118e36cc730e3e5e8c7334bdb286fc7d97ad8c32f6a2418c32f51e0b657aa26d1d48d2f57e192a363536b1096d94611d54a294811d5aa6497aa889b58952bb0b126c8f369aa3c952d9) (br 26 (k 6 12 0x324a52a4458f643992bd20aa08d9648f29b2c295a0e364b14da0c648f22f5610bd58a526cea495e5c9697aaa8a5b0dcd0753a3c47c75529925e952949766c962bf17a48905589b2d7) (k 7 12 0x6197a6491e639054b5ae2dd7eb108d589aa5e94a548f21d59296aecd90912a68e244a9998912a63e3254d2f6ca246a22354d204d524426cbf5eaa6522baa5324a9545293f91b11e8d90b4d11b4687a42d745790a1d8a28b82d0f45554b3483a9a8dcb44d87354aa2bd588584a983a366aaf4589b5b355)))))
(br 26
(br 107
(br 56 (br 182 (k 5 7 0x19a5eac4708a2a0a7441541b0d6ca3976ada9c96946d9) (br 170 (k 5 9 0x54aeca7057a3cc766aba5eac46a8daa6ca496946d9) (br 160 (k 1 1 0x129) (br 130 (k 3 4 0x29a5eac529) (br 150 (k 2 3 0xa529cd9) (br 210 (k 3 7 0x9d6b58d1b4cd4754d) (k 6 15 0x1654ea72a48bab8e758d5d4cd5351d08be753a428da669526c9e46aa0e8e99abaa6aa694d2146d334a9364f3cd19a5e9aa3d))))))) (k 6 11 0x13a794152d5543360e94a5e335be6aa0c8eae6355075b1b2979ab370bb31dbe2a49d51909415aaa718955f22d2a9a828cd53545aa8a39c955415ab13))
(br 95
(br 56 (br 78 (k 6 10 0x1034ed1f18c18d4a548c49336431e441028ea12731aac333461abf22511be5e99a6aa6aa69613354d12253af55b3567a2f68e3565341) (k 7 15 0xcd2a4bd4f4d51ab130ea6a9021225b1dd032bd4a5491b2a4a55ea9c474cd529527f1aa40828e3e5d0348f95ecd5297a930f282a3a5e90254ca48e8f2528a53847966952bb0bd5794632457cb5223c896af552d910723663b7cb73694a4157ab1)) (br 137 (k 5 11 0xcd16a648ce336aa337132f25eaad34669ec698cd51ce46cc6caab4a14a0a6496ad5) (br 191 (k 5 9 0x46cdf4a4b15542edaa2edbe2bd46a72525886f9469b30ca52bd4e3570a29) (k 7 12 0xf62e9a7071a620b3d4a4bb51d2ddab7c5296a3857a4eb54649c2a30c9978c95545d99ca38d91f43d1b40dbe6a86496a4e97a70b5449a06df28d4e46d3929ca319adf33a5eaba96b546f9ab3d14d6c276369c94643d1b40dbe275aa0f62ec1c3653a5e9c2d5126699c254b7c70a8d4e46d3928cdf1b6d50bd979be6acf427c7b838ab6f946144e16aa9c5391))))
(br 71
(k 7 14 0x1b70749cc71a65ecdc34e6ea398e8bdfc6aa37130bb2dcc72d8b1378f22f51d1a545649c46da729798e6f8bd6a8b72bcd337cdb958c34e4a331cdf3545b9a66d9bf2bd492f3542f503619766f9b72bcb8d537c5d9be6dcaee637cd513a5ecaec231cbb838bb2acc9364af126318de4fb4cdb13ec71298d8bd6ab0d12a7)
(br 68
(br 83 (br 111 (k 4 7 0xd33541ea3a4eb2464962bd31c5e95e5898ecd) (br 131 (k 4 8 0x82b54d9334ab19a51b1c43926d316adb) (br 141 (k 4 7 0xcd28c851b294b0cab19ac7266d3) (br 66 (k 0 0 0x0) (br 151 (k 3 7 0xb52f4b12acaf36c7b) (k 6 15 0x17491364cd2a49d2d425a6696d52528da30ccd4e97a6496a5585ac3d176993d28d8e2d509415b6d5)))))) (k 6 13 0xe12c55520e9398e23f07aa90721463a8cdf35722831c258851b1c9f2bc94b7d07b50df355062c4589b28383e8c58aaa27caf18e66b7d077f20e8d8b16fcdc41d3e6395e6f9c46a90a5195f13))
(br 65 (k 6 10 0x1333642f4cd5b8bd6acf4999b23567ba91aa294a9274ef611866f9b72b17a63977070812a5766c8b75893a9b) (br 77 (k 5 11 0x186a9364912dcb505504409626f04eb356e275866c885244d9639e42c59a8e97ac9) (br 131 (k 4 8 0x1a66a992b72bcc72ecbd) (br 59 (k 4 8 0x37cc72ec3d0b640944639e44eb4c5297ac9) (k 7 15 0x1feb717664a765e9b32f4e464b7cd511b619926a8d53256e5e95e5d8d56f9b72b0c96f8ff5b9aa34c6497ab736c6497adf35657a925e9c9be6a91b2dcdf354bd95e5c97a7231dbe6a86a8f46dcbc4ed1461c0e57731be6a8a52a4bd2765761)))))))))
(br 56
(br 158
(br 95
(br 137 (k 5 11 0xc9414648cd6955532505478d9334f72f13a58d34a29b251ce452992d5) (br 173 (k 5 11 0x10f21e93a0a8ba468ecbd3912658adc4a61e81a0a91a42df13a91a0ad5) (br 83 (k 6 14 0x3349d24cbd384a298e5e93a7fc1c24c7536ce1244bd2a652a298e4eb7c4e9027fadc6687a4e97ad5) (br 218 (k 6 10 0x12917b2f2a6409054e8bd639ff072dc2f53a2a4bd9498edf1b25ea5ad51926a97a409522f5625d9b23626aa13416953b6d) (k 7 14 0x294c73fcd5204bd2a42f60e6f96eb11414bcd537d4a54aecd91465b9be63509a087a2a54d1e43dd2a749486da0a69a74aaca5539786ca8e722ed532049d17aff19a5eb1e0e54cbb17a9d2065eca4c76f828a0a9d3fd295b89d2f4c90ba4ea95ab911025e95258864a94a95d9b24e484d043d6953a13a94aa72f1764e9fe63c1c7fa52b71234e9239498edf13a52b5723c7)))))
(br 77 (k 7 12 0x10737cb73548796e34cc7366722ec5e9b24eb1e0e324c76f923415176ae444e97aa68d336e0e428c7275be5b896c7daa2dcd51be6a9fd03c8a9c589221e41d0945566a3a31ccd244d9368d55e8639b2793553b6d20aa19ab13) (br 71 (k 7 14 0x18f0737cb73552f1a65d9be618c37f98e9490f48d056ae445d9b2144750f5a55053b6d0c76fa9a9c946979aa4bcd544d6c6ac4c36d6e979aa6f887b553928d2f37c5e286c9214d9334912a49d1925d98edf0c95d966589b72f19ad5448b334cdb31e0ea7) (br 68 (k 6 12 0x2e90a489b25499a4ea9c5d98e64b7c6dcbc5d88290ea75e9225299229455669134153ad5192357222776a6384093abb34cdb0fea2b1d4f07) (br 65 (k 5 8 0x63b7c82b54b71ab2b1aac898f070bd3356e43d2941464a0b1347daa13abb31e0ea7) (br 83 (k 6 12 0xb74bcdf22ed50ff5b8d3364db978c931dbe214a5274bd3fcdb19313415aa2f2726fa5e204c93fd6e29491274bd36daa771b25b89d698b13fdb61fc3d2f5875158f07) (br 137 (k 0 0 0x0) (k 7 15 0xd52128e90f48d03426821e879d2a7430cd30f54154d054e8d336cc37f92d6392f9490f415ab910cd2ecc76f882a74ff514c78389d415abb50d32ecc76fa9a97828a0a9d585535152931d6e6a81eac2d2a8282a75453fc52b54c783e8c274935b9ab5b))))))))
(br 182
(br 108 (k 7 14 0x23ca7978c718ebd838d331e368d15431d4e2ecc735e0e479b4146bd46d1a7505fa8c53aab0712783a6d1a23cdac9045afc8323cc72ed7a5392ed51462ce362f4a76aa445e8eaa9024c977f95ebf29cd7a6907ae88f41ca33c89cc1ca346c7a30ce1d2851afd1b0731a57e41936d50732449b5f95e6394e6baf51a9d) (br 143 (br 95 (k 6 13 0x234ff1651d54a8108152b5405b2d474cd1854a79075528a56aa44468f248902c92a448952bd11b36abaa68ea8e91a5e98eb122e5e8d5468bd1d7221e8c7354a220e97aea6ad74839ab65536829d) (k 7 12 0xdf3547fa366adcc469aaa0a0a64d84649ab2b18f0727283a36275aa3346d4749d6fa6c639aa35656356c2838c331cdf4da0c81a3637e5630cff31d1b356e620ab1324a9b08c78386117ab10f29d4da3c46d866d98e4edbe36cd59586adc5031fd2b4d8db31e0ea7)) (br 93 (br 173 (k 4 7 0xdf5cc6aac28f2cc324a9519aa6fafc53) (k 6 15 0x11e5397f17206a5a5b1d49d091ab131361fed72ccbf324c7468aa3a9072dd9a6a97a5488bac4bd37cd52a53b51)) (br 173 (k 4 7 0x6ad1c8323cd71be2dcc737d628dafc53) (k 7 15 0xd5204818eaa52a452af431d1a2363a1448d4b50316c3d66859b351d2a841936a33697a1ff572065ea8cc7a3ac413653b342d4745f9b4a558952489fc28d1a7f8ff28cda5e891204a91fe51ac68e9308497a3094e790f68e2c51dd285ba8eb146a829d)))))
(br 170
(br 107 (k 6 12 0x25a5e91399951b78bd536ca2feb6a3ac48ba068490990a26bb2a299a8e4da9c5e9aa43d05425bea6ca451952d9) (br 95 (k 7 14 0x2c48faa2a3a9a2dd628d3845888a1e8b1aea5a2a912d9244d504496f1f634b111b29ae8da96a944495f384b794acaa8a8e5390746c48966d56c8df58af4a918e5448d98e6a985095063e3256554576cd) (br 89 (k 6 14 0x30cc7448c31f11f4b54a7f089a36399755264842b342d4b54a4697aa702ea24856a97a648bdb2aa254aec2948d216de498ceb34855490f46e5a5eac43557a2f69a46ca4d9) (br 71 (k 6 10 0xdb37c34e3636daa979be891aa979be42517958df45c6fa26e64bcdf29b2bb08bc639a699aa2b28c2589b3071123f8a95d8c2948a96c88d2f5629b) (k 7 13 0x12145c6499a5ecaca2a06a48d54a51b3fcc73bdcca68c9294bd2a4ef611766d98e6f8d9d490945e56294a929b2bb08bca8aca4b5626c9525ec1c6c8bb2f4db31e0e31e3636d6e54529365aa3346d4b5be9b2666c92d3365615277b09513660e17b511852916eb136536831b231cdb838c78d8cd2950536ca96a9be3348525aa518e8d9aa8d18e61af54e89)))))
(br 107 (k 6 11 0x11d17abb19a5e9bf334a4d90a5334bd978cd296724a56e6aa343351a979293349d244a95b9be6ae946ccb49b98e949ab05) (br 95 (k 7 14 0x8d89d4b5aa6faec58d445e8ea20aa524b320a3916948d4153a1c28d0f4c94152d6a8df2babaa5b1b1354699282a5ad5e3897d758d5d535475054b76a294cd2f4529249d356921931b356271f09d1751d2f4a93c87ad29aa354b746a0b2915d5d535514c997a72969654d436a934d4b636234c94b5aad9) (br 71 (k 7 14 0x1534e48f962a29b294cdc4699296a0a5476a32505ad8514b4c9415b53be5caea72a9aa26948d325054b51dad8b74bd1bd189731cc3bfdcc31d1ad299282d84468d92a4f264a5a82d3c5b9be4d5055152ddacac4e8c736cb73551a365923560a1d46d214d5244d92a65a9b) (br 68 (k 5 8 0xaf46cdf35433636979056a8bd6951d515054b5beb3) (k 7 14 0x4b451234c92526a93a6ccdc6aa37b544c5b98e37cb7cb8d546cc7bf8bb364a9a72a8c7f2227475184932ecd91265de8cef7307914772152669e74a6492982a276109d24d6e415aa17a949e5054b5bf4f16e5792d245bf2b1fe3993a63a1e578c74b4c98d8cd36cc72f4c95b92d415aa2ecc7354c94b5be9b19282b6a898c9416c2dd8b14a4bb3645df1d13d48b7a78af37e5618f1b354df2dd3683))))))))
(br 158
(br 137 (k 5 10 0x105324cd0fe66ce54d2cc5eb221eb4a2f6aa8299242cbc6697a2f4a5336aa2f60a33592d5) (br 173 (k 5 9 0xc743cbf21e9f9914161242cbd3921e4ee5281a0a96a4240cc7484ff91b7c94a4e64a5a91a0ad5) (br 83 (br 106 (k 5 10 0x11741d0f2cc47e5aaaa0abd2443865aa51b23bb2447e0a3651f1dc8164a7422ea5144bd274c2cd) (k 7 12 0x139649c29d1b4cd2154d17e6697a3d90b2f2aa64a5a82a3e4a5453fcc719a63a3f8e324cd2f4a938487a5a90d0f22df19a5eaaa554a21753964a0a968d3385351a6c918e10e7f4bcab64e95051a72dd188f2748117aff2ac69b1f223349d1b45d97aba974a8a4e69953391b26697a70d34669525ea178f07)) (k 5 9 0x1b70718edf35431e0e978bb31dbe415aab30db83a5e2f4c96f9abb571c6f98e97946949aad7))))
(br 170
(br 107 (k 5 11 0x545333644690a36a9a2a57a23d7e66cbc84aa287a6694b5487a4681a12df1b220e9307) (br 95 (k 7 12 0x4697aa89c29ac7d292522f5b25897c47d29365aa2a4e16f989534df3553947d6c2945d334bd6a8a53354d2d46d2f5be2d54637ca3dfec220651c7c2f83a9c468da6697ac4a9a9c92936636534bd335ab13) (k 7 13 0x51cc76a44697a69a6a70d2491a3631e3e949b33719a4697a830c746b1a6697b130d52c4c92ea9a0e4479aa8d9743d1c2856696a2d5353352d3686ca5ad528c519aad31aadb0d55295ec7468e130cc72357aa718e6c91f4a6360a75d9666dc7d1717a66902c76a8a4a2ebb19ac736c639b6834dc63956699b6a78382a90acd1b5be9b)))
(br 194 (br 14 (k 6 10 0x31c5dc6c5aa0ad523a9699a9b906df0c76fa5e415aa8d8df3550631c8528c5e99ad589acc669864a65e6f9aad71394785d6f946425056a86aca45db64be11f3265e8f28c94a9a2e97a66b5626bf) (k 7 13 0x11b154d50e46aa348da1282b4c6cb8431dbe97a36425056acdc978c76f9aa8318e4294631dab1312f4788d2d5462f4152d49d0f5be0e4c92d46496a51125aa4b50aa723e4a636519be415aa28cdf354be4a51f28c8f9b31b0d9469c22ab56261c2df28cd553afc5293a2959a4a5472165e334834dc82a9dbe22e8d415aad7)) (br 95 (br 47 (k 4 7 0xb551d5b0929c8ba17546d94a4b1) (k 7 13 0x33d35751753928c94b7c2899247d2982a5ad516a3563e0765ea0b1f4e85d354a36c8495890594d2446e9aba8ba9c9be51870a34c94152d6a8d33848faeb512a747146d92c482ca693c70dfad8bd4b5b2a385d588df35653b529aba8ce2ea72175be5185124535385aa0da3ab545293b390756497a51244e129a48a5a70b643dac529a4e442beb6a38d54e48da1f496c95b5891b356537f)) (br 89 (k 5 8 0x10f3fcc72bc578ae3398edf0db99a8e4b5b231e3e94cdc429466f9aa83) (br 29 (k 0 0 0x0) (br 65 (k 4 5 0x63a8cdf354a8962949b2d7) (k 7 15 0x1ec5d2152923c8bd0c94c6cd52525db7c7099a6f962355b62d6eaaca0b491b258a522ecb136529a4ed48d9be2c60e46c87cac6cc1e93a31620da3117ae12446f8fe55ac4bf9111b37e3e2f56236db294cdc5348d25f49dc88dd2a5a82846a5a5fad92f355293666ed7)))))))))))))))
(br 68
(br 170
(br 164
(br 112 (k 5 11 0xcd91a1e898d541c7d8f91fa6c24a6cd485a0687cb4529ab2906fca61e89a0ebd) (br 88 (k 6 14 0x604a517f0956489a3644d1b2bf1f84a0a5666a6253946dcd092998ab3484a2b8d13942515c0ae34d1134bd1b9c88de262b5d2f4ca9223359529452d8d5124885536b2564cd32cb448aa329) (br 168 (k 5 14 0x12d354424c344ca21e89a36aba96ad49132440d055d905184c92663e89a2a48b343fccd6f9aabd) (br 192 (k 3 3 0x11f3641fe3715) (br 208 (k 3 5 0x1354157118539) (k 6 15 0x1154a4d919a52c242366ab1abd5355d9485d1aa6baf4b523ecd96a1246e2a4266a19ab1a8b2d4d5094578291122511455665a828998a8a52461261))))))
(br 95 (k 6 12 0x2f46d154a5334e14246254d6fa7297a0e6ad6c22a90d6dbe4255b839aa4d091d6dbe97a0e6a97c40e3e9691f4b5216fa729790f6a946a712997a725c4e14e5ab13) (br 107 (k 7 15 0x14a5d21575535394bcd514a3289a2e8da37c7b214995e9aa2c4af4559a37cd563986830d54beeecfac6aca1229a97932bd35457b348aaecc3ad97c5197a4b5292e64bc85be979aaa7152669be48ccd31daa97cdc81a72aba9a5e851aecbd979ab13) (br 77 (k 6 15 0x37c354af2e90a3697a2f46d4186d17a369c4520e3615d543535393549a3346d2f4bf91084a768b8fea2956c734cdb838bb6f91f6aa9c31daa838cd6fcdc819512c672385ab13) (k 7 15 0x10f699772f11fb08a2c8aa270b545499a5e9aa5d98edf0a5245feac99a70a1242e6f07109455216695664845daa51b85090da6a97a3554acd37c90a869aaa2c95d84c9aa6f93eb3085264e694902b1081529aa66952bb20ec96987fa8a32b34d9354ab226c96d84ce16df28d0735483a738922648ae37b2528ba434319a84d453534d8e3fd0f61d051458b9fe8f952a8ce4949398fb5586a7)))))
(br 176
(br 158
(br 107
(k 7 14 0x26e41b7cd541cb138420a422c46aaf4a39111e6a962209c2484669625e94722291c2209b2908cd288f4455216f94683e942bd0689a6e3b8e12c69230ce1274bf2a5b22c50a275493548aa42bd28df4709212c4e11c2834dd13d2893252bd1c2d9be9942ed4a6a97e2956220e2961669936612c57b05)
(br 95
(br 137 (k 5 9 0x1b2709b66696264cbc519633919a4e68aac8aa529c2d5) (br 83 (k 5 13 0x23aa2a127099a710fc49174a19267b252a293a638bd40d56df28a7094ad519270952a3) (k 7 15 0x81c1d3919c52a4270a8c90a1e8aa06df354be8e1d2a0a6491d424e1334a313adf19a70b57221b29da07074e4a313adf3549bda9171b30728c6693adf28ad5d19c43fa06978c96f9aa4146c8ca64a0b07192df356b64d09d388f66f9466a97c8f8a5274cd325be456722f4c9415354755114a6c8c4512c4e183946385ab49)))
(br 77 (k 6 11 0x992f54d1b26d98f0737cd5052b1e0e6f8e16a9e48ba86a688ee1db32768b9fd712ae0e104712c5be6ab24839bf05) (br 83 (k 7 13 0xe137cdb2c44e9466f8e258b1ccd0e151a9ac31862759a1865db3532334c3588cd30d7a51292498e16c97a17acd3874a334e147545dc994294bd334b163871274b11525998ecd2ecd36f986519e42cda66f9b6619aa5897b050b10f6419748f1c4bb36cd38383fc7483a168fc14c4c85be08abcc7490b35465d5513640eaa33926a41204309b271415aac9) (br 137 (k 4 7 0x1a66dcbca30f2be939648a2829c2d5) (br 38 (k 5 8 0x37c63c1cd50f21513a528f46541447672909aac9) (br 65 (k 4 8 0x99364d537cdb324c71aac3) (k 7 15 0x64984b13842f4f21e8a2356fa8288ec1c9335592334e14251d5f4150f50532722425054752945521d1870a128ee45a36946adf45e995053276a7121e2ee5e45521415bf5b0511e465325a614acd354bd415be2ad8e22a70b558737))))))))
(br 107
(k 6 10 0x1055f4e11442f52785a1e948a527287ac5298e861144d58ae7423aa32149911d2fb7d6217a52b7d39309c385066b7d07309c27d)
(br 95 (k 7 15 0x6f984e12c40854d309c2589b914505324e23367227479334c92d4512c4e16f9472125aa0b1f3660e1c4e16a9342a88e8aaa29b2c9274bd388625a8cd3088eb7d59589c26517a2528f4e46cc1c8aa8adf309c27d) (br 89 (br 62 (k 4 7 0xc92f48d92f9c8c7334bd839be6123ae1) (br 50 (k 5 11 0x55334669b25e8bd8e8aa7123aac8846696a3114430e3aac97a2a31d5d54d4151566ac4829b2e1) (br 194 (k 4 8 0x2128aa726f932612c4e1) (br 206 (k 6 15 0x19a79264bd23a9ab25052d46496a389344750b4d59282884269324e91a5a8c40ce429be71269aaac9046496b5117a5123ad892628ab2b120ae1) (k 6 13 0x23a1453a7923a5eb25052d44d5a631c41144b1386363869a4150a3367236c9aa0ad331e0e34cc7334b56f9aa4d))))) (br 83 (k 7 13 0x13a5ab5449e3aa2b24bd0875d89cb7d92425394d5b23358e324b56d8c92d5a619282c6d86611925e9053354518e61c24619b71dce8a523a6a94ac9268bd264d536509329c49a8db2f457b1cc38e91d33482ac882b343d1748d529054a5592940ec770a1056691ac0ce5291871d2685a97a6198e6dc755932ac45d9b2559625e986e1) (k 6 10 0x1765a9571b18e669a6559b7071056499adf09d5d8bb5297a579c4669566d8a5335a65e986b1186e1))))))
(br 188
(br 158 (br 106 (k 5 11 0x4b4c911564a5a20b35590bd9699291205a10a1cb4c9414e248dc4e1) (k 7 15 0xa3b1c9f3fd0f0b13849d2a4cd2ed4e41626d72427094ebf0cd38447ccb7d2fbb9538a6df6925ad4d9b921c88d3162bd828acac521968a75253764505685712c4bf64b7c589b2549565e97631c7ac8890aa258b1c5e976df364d396a0a244812c5a15c59229c5edf5b952463cdd9119a6c9a72d414c9598e1174a6df4c94152d25a82e44beb2264a0a96d257e4b4a493505195af07)) (br 112 (k 5 10 0x28a8ea522364cc74d55d74a656445355d475b51361294a3435e12309b305) (br 88 (k 7 15 0x26a96a0a6b97e492a37d1232920e6f869c1d4e36cc3324bd4d848b7d7e650528badfce90ac48cd4caea05dcec760e19347595298ded44d4c941536174bd598d4baa9a2e8e2429055945451fcea9b1d123296f8428ba38cb48d5d4bd535654251d4160e4d10ac4aeaa693385) (k 7 15 0x42b248eaf4b52646a84d614d55297a2140e86ad509b35514a690b1d64822aa3e0575a6abaa2afa544856863ac922a96b34ca17f0737cd55aa441b4bd47592268c94b54f19a4c97a6499496a0a648d464a0e6a936e217a9f97641592df28a84b5464c1ea271))))
(br 194
(br 164 (br 88 (k 7 12 0x652d419a4b976d736cc947cbc2cd328513663a1669855a6eb1a9a94b5c9ba1a5ea31b65e976698761c21951acd2d4bd23a8fa16c934d4e334bb4d884d34215d463975395f85d2f4a52153d21282a524d18e69a9daedf) (br 112 (k 5 11 0x8d4147b6690a4ccbc2f5056b936599b65f99adf1862ecd95fc6c468ca9ea0ad5) (k 7 15 0x37c89b02a28d52f4b584a9c5a97a64afc4157a6cb5c538d54bcdf2ccd73f884ae2d516a559665fc6c5ab7d361aa795f4652d52d9392942451cb5a653446f226fa6c84a2b4325a84b4c4bc8596c9f62d09155151d4b7021932f37cc0a52d5a8a446498134e362d5bed090a2d4c94e6a261))) (br 106 (k 5 8 0x1718aa529113966ab23347d2459282a8b5128a32a0ae1) (br 111 (br 155 (k 4 8 0x709324db34d71c2bd31cc9) (k 7 15 0x1211952d414c90b194ab29c8acac529d0899b88c2324cd65cbba89054b5c23249790a9c2c46123ee14854e2c5362917663857b34bd2acbb31cc9539512c52138487a063354f915f8ec63884ac461545213857e6484b563295653915958a53a1123711843251e5dd442eaeaa6932e11fe4bc854e5f0e12457a5d98e9099283)) (k 7 14 0x43c5494e4199a5db5c8e94ebf0cd426a233559475095890b50e423345534cb3145a51948e99ab11848112d669b3514cce4599325899a5e9925f591325b6264bb12d709454caf5ae34c4ea5ad7334c928c8f9ec5f29d7f2f))))
(br 200
(br 158
(br 107 (k 7 13 0x5350ab13642fd4a4e99b213844e59a5e8bd97870952bd17ab12fccd6f8bd20d4983899334bf2f5aa51139668aa2154a1ab07488cda89177090790cb434d7a668aa0be53a6edf0be41c1c63a8d6228882425c22f642791626a98626d712c57b05) (br 77 (k 6 10 0x11d334e1244b14848b8bf34e0e6f929a19512c6732d20e2c6737d1865d9625ec149c8588a45e9155d838b1485be54539205aac9) (br 95 (k 7 12 0x40d2d14a409c2589b664cbc336a223aa340a4258ce47096234ca3538be244b1386923351d3850938c1c336a2334c94889498e55c251d58a424a5c2df19a4152d34d4322a81a97355652948aa2409c2d5) (br 83 (br 106 (k 5 13 0x565354a44ec152d2ad866f9354b52963a4466d44810c337cbb82a5241494c5e5ae1) (br 151 (k 4 6 0x1a6c91a654956d92ecbd) (k 6 15 0x31cbb19a909b24e992069a147d28b34d92952d4153339192559711c48eb24794b58e5e8ff13ec727551204ab5dc1c1635336cff4dca9274b36697a5d956242792a290cb58e5449148592df))) (k 6 10 0x2ecc7264485a619269bfc9d5d8992ad8f0710f41da6649b72f0936697a5d9b663b7c3eab24b5c2d5)))))
(br 62 (k 5 9 0x8edcc6fd3cd71aa648ba5eafc324ba6f9464292920b156aa45711863557ee1) (br 38 (k 7 14 0x36d2932442562a89225a891424713853a2f4b594b7c9699d97b1242929ba99d625751ec85a1ed420a8eaeaa6b7d6242ce4648bd2d52234c9b2fc2168fb54a562335c31b09b9ff4724f331bf1f42d622eab2a16b15c76a1b6cd364c9244bd388cda89c23853b070bdcea5a13b09294e22f5c2d5) (br 26 (k 7 12 0x6fa445eac4e11be46cdf3569e13a913860f9d16296aa2475592892d475224b5c234d89244711a6c49b35120ae110b5892270c1f3aa70bd2d45aa9d1348882c086fa4441a88d30aecd2f56270a6c3ca5a4bcd517a66cac979abcd41f3ad7) (k 6 13 0x1aac3324b52f4af192df34cbb0db34d0b5891d3352270c1c1156ac253a2e97a8e909294e229c7f1c4d3488df588bd365c2bf192968bd366e219b1b3fd292ad6213a9ab257d4b4b54892d415c29b)))))
(br 206
(br 164
(br 112 (k 7 15 0x14d4f4992eca350d1d4a51b2129ea8a9a861ac4bd2663a6523a99a8a9aee45894494a8a2fad289b09a68cd264bd8ea345885fac492a88c2489322ccab2c4bb35c8d9467fafd812454a6c8bf6acb42ed9a6197f05) (br 88 (k 7 14 0x31cdf2ecbd23ac936c24ea269b34c3091294af6396a5e95150d9a324b5335b646da64e51b61a9c46d9a5a9764a5a65e9869b1074ad3d968c4aba4946a0a4b50f0c3336a29ec76fa37d4d4be52d71895442ed0cd36f81fe727b1760e17589535390ed1e294e2bf) (br 56 (k 6 14 0x4f57d4152d2348aa7282b3466e549c9049c9a4595154e93252c2450d4a4c97b1d17a6a8a2364bd4688aa06cd4d5454759296d4449d0b96b1a34a3a476a3a112d529b26a97a64aa291) (br 48 (k 5 8 0x35cc0c1c248ba3dc6c3296adf215a111d4d539649325a88ab7d7b51) (br 184 (k 5 9 0x4f45e96a4b51d2e8b5334c9a693dba8ab294b52f4a18fe6980a1fc76bf35daa91) (br 208 (k 2 2 0xc916b81) (k 6 15 0xd5324b52f4355925aafcd7195355351152ec75929696a32aa684ed34d52147d9aa8a5363ac95f52d2d702910352656a5e8b55452241)))))))
(br 155 (k 6 15 0x85ce5291a64e5861c58e34d0b58dc48f95e6c97a0a8521e915515922ba65d2a5b5118694b84aba732124231cdb83ad6a68c7335be38481545296aa6c28d62a8a426f9516aa5ed7) (br 173 (k 7 14 0xb11c29096263b7ca8a4270a8c4e92d26c1c94a6a70b544743d3252da8951c4a72948a55651d6357723ab1b89294b517708366fa3cb4a87c1c64b7d394b642a7058a3c85979461457d4b5056f8a5544e16aacc4855156571839be978df539aa0cb51244364cb213874a385213c9513852196a0ad7) (br 83 (br 209 (k 6 14 0x12911566a3a3eab37123a56563a123a61093a669694715476e294a129120425f1f364bdbe88fdf4d91e93b564a998e55c7545648cd96d4422f2da8ab2848d594b84364bdbe8f21fedf41d9241e5b21) (br 236 (k 6 12 0x8e93922acd474e371163a119a61115476e294a129120496a9aaca1294b84aeb32334652f6fa3347a186a9264b196d4437d396957364a5b21) (k 7 14 0x2ea364bdbe93b364bd64a5b514a4bea0a455937120a96b84545454b60e515656fa73212524748292d4559a8e9c6e22b2b1d091d3084b62a8edc529425224097512f8f9b25edf4668f4204c38ea8ac919b2da891d54559425297082f6fa87c1d392fadf1e4535bec94b643c7))) (k 4 7 0x1b70728cd5206df0c783946978c76f9aab3)))))
(br 212
(br 158 (br 144 (k 5 10 0x1994e40f60e8f8b19c8ca2951f6fdf49cb32c69e4ab937839bec920f2d) (br 112 (k 5 9 0x4b496d2482c24bab1297a86a69466aca49aa9b59) (br 64 (k 1 1 0x1b1) (k 7 15 0x42529194594a59ca52594bdacdf50505ec142f54a208aa66a3a7938b3225a715492d454556cdc41564cdf5059cb12acae3a1143969926117d4176212f37d07388c92a4bd6aa9b05146a6c54a1cb6e291)))) (k 6 14 0x6ce0464a5a4551f6696a334d92f4c938994858bd3348aa52e0b431d5645519a911a66697a9b0916fafccab120a27484af499354d932b84538be7090a4ca727d))
(br 158
(br 144
(k 7 15 0x70af4cd36419a699ae5f8f4650b352b64b19c8528a56c97aa1b6aa70d95f8bd6bd6d378385e94aa76d4a287a528cf5b4ddbf7d2aecc9b255d995ea8629672a69e45fa865981f9026ca9d5b4de0e0ba9ca9aa71ac834ddbec915148e0eaba872d)
(br 112
(k 6 11 0x264df685894a559094c251d6f8cd364d72fcbd83df4d512f0dfdce2652acae2790bb6a9625f8d52a4b161c1485a068f8bb35cbf8b91f45eae10651e24d519a9997a872d)
(br 184
(br 88 (k 5 9 0x192828719689aa50a75271244e724b62acd0c99cd651d12d1459a99) (br 72 (k 5 9 0x15237cd75ea9a2aca329ca96a8d561c1430daaa68d55362ac920e978c32acbf2f5ab2d) (k 7 15 0x324bd27296b3429c6ad253796aeb4547456539968521ea0a410c3829929682e8c730c9b2d0bb7d17a61c149d95e2697ac9528992a437cd5308625e86198e5d2f65a828f2a520830cbf96a0aa52a8c9294d23245119479595491175290b48d7a29cbd4ccb44e65a3c9931566a3a71)))
(br 168
(br 150 (k 5 11 0x1f712bd36491136c4aa458b42c6b62c49226c9aa3557b59097af6fad2aba1aacda72a752712cd) (br 100 (k 6 11 0xba42aeaa68ab6aa4444e727d12752d3f83a265f55957575354beaeb4d9c830b562acd087a9d5b5260e2e6da97aa7525be0e24551c746f9ab45) (br 130 (k 5 9 0x6fafcd72ecc3122acb54990e2a1932565aabd23a619a6b1) (br 30 (k 5 11 0xd72cd624f9a6bb30c9927414e992c549beb34d9) (br 20 (k 4 5 0x184d52642e89ab111f6697e51) (k 6 15 0xcd2f49923a308d24899b750cd2fc45074aba928f99562488515253a275aa2b69bd5d7347d52424d52a5396c84551f6fc257a1575251f589949d354d92f4020aa32b34d913255ac484af42b7d))))))
(br 224 (k 4 7 0x17559763496645f45d69762a6d6529) (br 148 (k 4 7 0x28c415be51a94529549927309) (br 172 (k 5 7 0xcbb1113abaca5edf4429896f8a74dd5b9ccb4c9) (k 6 15 0x44c99668aa4154b7d055beb5aded3466d249110552491d893922857cab416737d849094ce855d1a5334a5a4dd4d0afb8d2122277d3259aa69a1426babaa3b9914a4b5051fecd1567389))))))))
(br 62 (k 5 7 0x324bd0822eafcd70ba605716a90a91085a8892b8a72610bd6999a618d53357ee1) (br 50 (br 95 (k 6 10 0x1925ec74355929699a5aa44335229c984545926a9b24e97a711be534a6d74bd84ab2136df174718e922b125a8e97a489b26a99ae1) (k 7 15 0x474c33344b9466493a4c9b25e8cd1554542762477427123a34ca324d9a61ac469a0e51a5e6fa446a9b26d986e10b54897a27434af49138848b4c6d976cd30cbd588bd30dc29b12237c99589c216a910df48a3ab11336fa726ad446ab86e62128eac5a118471544e19587123ab123a911629b3860ea7)) (br 38 (br 106 (k 3 4 0x25aa69c4e1) (br 112 (k 3 4 0x1bf2d2354d) (k 7 15 0x2f52d475356354d65466a0b751a1b2ab2c4b1aba97585ed5c129a8ef444b54b2925a5a88eababaed563810713025d97989656d6ab96560686636ea3352d9c90a2c4cd4b4b583d4496aeaa68d353482a5a649c494ac6364152d4748ed360f71))) (k 6 11 0x2d4bd0d76a89242aea915c46bae2512fa8e866b249d2f6a2489c44159aae86496aaece63ab125ae1))))))))))))
(br 107
(br 164
(k 6 13 0x115488ea34932539c2bd364639b2708c29d3346a8795f541309c2a524681a0e48cd941d039690344e52206a78e9414b62ac1)
(br 176
(br 137 (k 5 12 0x52a64ab2a4af0d92bd32c7334bd17f2f354428975cd554ec79528932957a5f94657952c1) (br 155 (k 5 10 0xc14ec6695260abc6a983030c794a421c8ae304c22a62a3aaf44551760a5ed9) (br 83 (br 200 (k 5 8 0xa9204409aac11b2708a223cd5609022f0a95e881819b257904408f2a0a0a9b) (k 7 15 0x132bd354d31c240a0649adcaf31c54b342be2a81a3ac108554a76499aa6c9564bcdf3557a6698e23b691448a994795058257d6c384c13c8a24d682828a9354cd304ca384c122a90d557d1834113a514143857a336066ca7665daf64184a9384d53057a8195e305b36d)) (br 65 (k 6 10 0x9d40d153644993a579b24bd174760e42d031d5334a4d920d6c5ea068a9b24ecd92bc97a2e8ec1eb7b51c2828a616c7f215033648391) (k 7 15 0x304409c29d3651513b55e16998c331d3a40e2a6c89918265504609446c9e5052f894a422b8c30b4cd1524270a7460b640a2646099541182511b2559e50515e1d57a6c8ec2e184751fca927515364486169993a8a9b25f14d6c6ca2a0c270982795f5695045e94505182948c185a2a6c8a6b7b517a819b2208af40cbd364289825fd6cbf91)))))
(br 32 (br 108 (k 4 7 0xc314e4d9c25e95e382c8c9c9b3854ac1) (k 7 15 0xc32bc9f13e296444d25f3744c4850a17a9da0696d0d570f67094a5bcbd8240caf9c9aaa713e9b89a27d060bac13554e30626610a7609aa750a5609c24887fb0d52669aa31e66306527f1515c5aa6f8c1a1a7315)) (k 7 13 0x294bd2fc8eb128a945575554de52c11aa3554e4bd572f8d526d0741ada9bd043651529d37609c3711b26693b211326fa5e2e8c74dd2f608bd6aa7217a991aa4cb8457926810996697b212a640842a9c571fcd926e6e42d8e6ab0453911212054a7085b94481184911e59a5e9b22428ea0689a9c4de5a2de430b1263fc545295e5eb658259))))
(br 95
(br 83 (k 7 12 0x34c3513a5e9c53917a5d0ff5493a6494a5eadc5496e7b1567099a21ca56493a3855248b7c5499a488d92dc754ea8ca2a1e20a87a72d91dd3a669c23254a5eb5426d925596e7092e488e11fc811269752952c1) (br 137 (k 5 14 0x6d0388c270af481244db152c96c93b2f1c264953391926c9025e92270b548a9b2c1) (br 164 (k 5 12 0x14a669823257b1f17b1517a64a72d9129144cd3647538aa2348c2649229d) (br 173 (k 5 10 0x4897a54c5420a816a86aa4d3b2bd9248881548a5334912a4af38a7448a864ea72518a36a982d9) (br 47 (k 4 5 0x9d36428cd54e8d5305b36d) (br 56 (br 209 (k 6 10 0x4a44899a5495e9d25e9c9aa60b646a902669225e95225ebd32491354c16c840d4a79144cd364d54ea2b6d) (k 7 14 0x1aa549fc409fe6aa4d290f24899a5495e9d25e9c9aa60b646499a4897a54897af4814e4c9244d5305b22a4918a837d4a7914424d6ecd3648a9b2d54edb4324cd244bd2a63e2a4cd322d54e8a3385074e4d5305b23562bc71825e902548a9305b28a851504498a26c9e53a25f1f454d91528195e6ca7723b5)) (k 5 8 0x164d5304548c92a5210c95ba053a8a8a9305b361)))))))
(br 89
(k 7 15 0xc928cb73549915e43d2e8396ec108f1cca5334c93554e3f91343d1d4853a1464fcbcd541d0f485b28ab4c4c94614aa8985aa6089d5bb1c2f4c1244a9538fe35448b34a54983cb34c72453adf1032bc47a5255c3cabb1cb724d8216e5858e81b04ffb589923e5ba3a8aa0654b067224ed952ca0982c740ca0a6a94c3daac3)
(br 71
(br 83 (k 7 15 0xab15e49b243cb043da1651b1cdb2dc0bf03214935b8498e6c95789f63b4c22e4858e8f9fe9933485296726488999a40c73318ff275450b3848aa076b0654094a42ce494a3a26a5a42927436088f9fe87a2ad9134852f4936a96ec3) (k 5 7 0xc13553915e5b8af2df4671272839bf490b734e726fa0f371b713))
(br 83
(br 97 (br 106 (k 6 13 0x15793c5539414b73fc27e4e519ff134ad2915793a5694c5c3064eb1a7e3d87e5b946aba731f2d2a0a6a94a870f) (k 7 15 0x43c409052045148551385324287f92699668732748118451b8485548208f3212054a64ce449ca9385893d91747d0fc991f43c935191f4751340ed62041d46f3f8c638b1cabab9271475651d3258e409570fa1b043f93e1fca38f89d4a61ea19feb7)) (br 105 (k 5 10 0x3290a9694a6689f24493649aab71374c992af1156a946c7) (br 109 (k 5 10 0x8387118481245aa2459a41d4ac70ab2a49d6f9aac92ca6a94ab7) (k 7 13 0xb08baa88e28b5eb24a30792a4e15eb34514d514b2985929514d549893294c955b0440aa266899334c90e64868699a9490a82bd838c9204916a838b25512149d10655a64916f91720c9126641ce641b4e48cec8bc7513609211c4d9274913048135546c714a5e9823046f41c83132a363abc8e9c22f535594e14e59a6a860af4a927592b7))))
(br 137 (k 4 8 0x1865599a5799339354c1) (br 155 (k 5 11 0xa52acdb304d32dc559aa669926095e5b9a7390c94e8fe60b7c579b231e1707) (br 164 (k 4 6 0xb7354d3182df15e5b9be69c1c708933658339) (br 65 (k 7 12 0xd52dc81b7c5b9be472725b9bfaf18e5bc1c859266c93b6d1aa9c9072dcdf1be5bd0d392c8b737c2cce48593b07e0861b651f42c7520857a4cd9274e3c71be6aa7224c611d4d9274e236515277822751536440d3a8a9b3a3b08af2dcb3b5087498ea6c93b91) (k 6 10 0x1b2c13542758e5b9b6698830716e31dbe31d826a8d5e38c13569e182579bf398f87f24d153649db68b737c5eb546ab045c47fb5f1c2de2a4edb74671)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, false), (140, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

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
    ClosedState 115 238 (0x30040000004000000000000000000000, 0x10ffa4024000000000000000000000000) ∧
    ClosedState 115 238 (0x30040000000004000000000000000000, 0x10ffa4024104100000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 108
(br 146
(k 7 13 0x91aa70935cb32bc3f9079d87344c835ce2e20d334f9632cd3344d566dc9c9193149d1746d3e559b74328e939ae4895e0aa39b6d272ad238984395edb48cb18fa8244e37351666da6649d2147e129d88f1325ec7e261ed2321cbd0c699a469f0de91a6aab6b8db2f55f0b13251d3548c39439215e9214f9134c47b49d076d98227d569b)
(br 182
(br 137
(br 141 (k 4 8 0x8fce5659abfd531378aa8684a4e9a97b47) (br 96 (k 3 4 0x1392ab212f53d) (br 106 (k 4 6 0x1315553d4251507d275421f5310e4a339) (k 7 15 0x10b45cff1420b26750c8f469a555571105916a4a15453242d1736cff35d622c54a1322d4c4a5262691324155ce46d9fe2c4ab2349903fa84b13691aa51327d9cd840fa992acb129458956529046da3e7357))))
(br 89 (k 4 6 0x4ec5884d5295e84c2c85a1eab) (br 81 (k 6 11 0x11f56429e3e13653c7d3f90bfd092770708329d1aa886f38c5c17a7129dfe4d92284c6c7f92257a2a8ba6e84ab30b) (br 65 (k 6 11 0x438fa49c8d4d6c625a8d59535a98db2c686ff0f24390f6da6c4b5359391b98a44a188da3f6350dfea9c244690eaf) (br 57 (k 7 15 0x29d9d6257523e98a2f4d30485a2f3914d3d9829c96b29b77630d52949a2e6ff36ce226d4e42f8707131a6ac260a7283ac621e7b19d073894fb3107939362768b9b707b1e8c9a8c8ac74d584c122b3941c9a49d7d36c9ccd4e226d4f934dc4ed414c69a53a6e6090983d4c1e54a45dff43) (k 7 15 0x1312829aa634d4dd573051b10946f2235ef617a6b932589c537b284d9b727213a52428fe0483dbd5d2429aa634b23e8bce51b07d294f66d8f498a126b93643aeec66312d455359ea96176a5245625f826a96426d89ba43155753952c6614a486ea4d1c53736ca743))))))
(br 158
(br 154 (k 4 8 0x13189d0d51262acd853755cadac29baa34d) (br 168 (k 3 6 0x10f96aaaa6cc509) (br 161 (br 137 (k 4 8 0x7f9599fa9e87904559b79316c8f) (k 6 15 0x914c50912948ab29d90f98a128328e4c4b17f89100915484fe4d9091c891389b6a70ac92298a127f8526320f4a13483c48b198c7261c4f20c4d2a8bb2ac29134833f8e35b)) (k 6 12 0x4251313657a12da8a32c67f539179b909ad848a629b424e35f22e848aca2f4d1625ec1d396d5062d74d355074e6b62acdb48e6e2bc83a1287d8c8f64c735cc6dccd4e4e55723e2727))))
(br 152
(br 154 (k 5 7 0x6ac255952c53a870f2a65594e9ba471b286c6a3713) (br 170 (k 5 10 0x3fce5074fd214a438a731b43c388db418db53a269b2129ca0f51) (br 150 (k 4 9 0x3fd0639ae659a47270d58ba1f5124690a3743) (br 178 (k 5 9 0x12726caeb4b4306ac9d5fc8891e46865111b9395da1b4a3d1573fe4e296864da843f91b29d3741) (br 186 (k 5 7 0x19109b7f14ebf9c451d6b46d6c53a269b0dba6d0cd28cb51) (k 7 15 0x1172c5594194e9b9b74d14b36eba36ec271159a6a269b27236e0e2b2a39b76326e84a0f332ce9b272b2a59b69091744d5b4cebb431b691a4283a2627f1747d214250f44d1a534a6eb5950a90957513d28cb510dba681bcdba6d7c7f117a697b2750d514187f9b6a3aa34d1d84de9ae3a857f6449a564db2a34d5395189e1416727a6a36536a38d))))))
(br 188 (k 5 10 0x8d8e335545412cb21424a1ac2388b8d0d0b96aa242e8246e6a35d3542d43546424561355) (br 194 (k 6 10 0xcec557d5d5510a59c942a8a828aa135d2134d12229f2336cffa1909456bea89414dc9ca2a8491f50e426ac4e1755) (br 200 (k 6 10 0x1154e5512728aaa35d2434d28244c96bfd09a19294e509c49594250f41c9091584c6ebe32a489c559425371579c9ab1385883c26a355) (br 206 (k 6 10 0x304b110b9094357d82426a24107dd4b2a48a127124248aa2890d59a84cce4fa163391e5555341aaa1554b120cd6b2555154d487a368ba2aa152a1361) (br 212 (k 6 14 0x1712738126a4da26a1a1721121a1abec10be8e31346d55575159c83c932411f4454fa719495549e4214aa12c4715655d9a89aa42ac9569a4861361) (br 176 (br 132 (k 3 4 0xa69c4a129aa1aeb21) (k 6 15 0x8dc85555d5515040a12c62653a9559bea8247d1baaaeb3931b15050a9672a1943aaaa2a0a2ac0d7411329f373950cd552850df4b129702ac8a5355411c6bb352b69b97f4d4a74deb34d)) (k 6 11 0x42d89544579ae848a1aa29a8fe41538d54e6261829b1627f41f044e5351fe89a128d50d0b5464248a249c982545352c571ca9222a2a1c861271)))))))))))
(br 88
(br 80
(br 82 (k 5 10 0x2342d8de8506b1b46f2688745e6e50d1b89a2c45a0e732b645ce289aec43cc67fa76db) (br 107 (k 6 12 0x319fc731dc85a2eada3c214c61cc77274992066a1de164388746aac41d1e4f956db0c625c8738873164651c51aa3) (k 7 15 0x1576d4dd3d1672520c71135415150b2b036d64672730e6b4c94825b51b3325e9cd65535054845a26a7329aaba372111539c94aa216a18b44124aaba86559ec4c328465e88ba372743cc492a3e194bd16a7a27c6f2af321bcab988859068aa67592db852fc90e653d17f3143c242ace64590a25a731647a44c833f8929049e8b5098589c8f24389731424e25b8b737cab1aca313145e4aa195b839ccaaff)))
(br 94
(k 7 15 0xc11721e5220e5862e531172988aaff30cd738d0c4188f618bb9196b25b5951c270bb23d864f97483a372331891214b09e5050e890a6265244510c691cb491a8f05158913fcb921c43b0c725b57d695150c35ca7a55cb4aa10e9f186a735cc138c9c8992515531848df1466fa1c557f87b48c393fc6f488259fe91aac7b6ba34245092ea669d92d415154f48faa309a39074953d91891424b95b5614f5ff0b)
(br 143
(br 95 (k 5 11 0xaa238c73521298848eb660bfd099294e36e268d09f3fcc13987329887599b689c9c7f) (br 139 (k 5 9 0x92ce43367260a0f510ffb6aa28d1225ca9e7f9399187b11c8f61906b719a89a770b) (br 150 (k 6 13 0x1e6dacd2446691aa54f52519a92ae427c734e68e9a96330c835cb0a544c19e93992c9c20eda5b5734f20e87a373116e4e525438b94ca52ff) (br 183 (k 7 15 0x4ca0a650f57d2aa58529829e4899fe5387729d228d1374ee162e56e5f64e2451a511321192742cb73ca0a20b275450b2dc2a6cc522dc662dc7a49cb7238475450b2dc6224e5b9e4a21e49a29eff2dd1a0f) (k 7 13 0x15b217876742d22a94954912e52515142eaab69394854d5b5154693145529828b0ce529be97d234919297d414439fe48a3492adc2c8822a99b0b28e1484ac2bcada9287fa4e61904551129122a61d5b9a87713c3fb6b34b928e6d3d)))))
(br 150
(br 59
(k 6 10 0x294cd35c91a4a14eff24f3f85a1e4a63682de485a4298a0a8db0c5b5ae61a4e36d07989279b8c34c64a8f)
(br 45
(k 6 13 0x143b6ced276145cc953d13d2dd279c982a6a4b1748435d1749d3e49d1e35d276fa7f0b0cd4c5be60a72a697305155a6a629ea8660c3c618a1d1e4e9292794a631b)
(br 76 (k 0 0 0x0) (br 31 (k 6 11 0x59c1da136c669fe9397298ada929047fa5250e4e56c874f4b987a0a8bde443a4e8f1a14290e479b6c3) (br 24 (k 6 14 0xff488912a99a52de46694a8f11e52b0c290ca2494a1ec833687323502410f25924a40a241ec894bae4334a54f6f220912187791048992851a5c31a0d7285) (br 17 (k 6 15 0x8720c5c8a9d46629ea4a8514e336b64190746d439897246eda50e7a1224d2e64a410e21494e4190f5ca7a27e4a19a6b90e6310c6b90f234ccb3286a69cd2520c50e1e5fa449b7914f1352252946c3) (br 10 (k 5 10 0x10717414ab4a435ca5388aa4685548883194712e5314950a4114a51b0c20e2e42c7f82a528f) (br 3 (k 6 15 0x1432cc8317e5593e438ba3291a448ff4fcbf43d2241de43291a44922419042dd225291a44a3c52b0c3894e418479fc4b9068294cd75c8b58965ba475151e6229c839e90b2de4a85) (br 66 (k 7 14 0x26e539077914a94a246694a710d71fcde4b87b18d06b90e241d7d41573b511238890aa3795ce74419153fc8ad5eab912ab8514d484df50c6bc1d0fa8a6643e8f311be6090b2de0e4c6724a6873d27a685534e616a196f25) (k 7 13 0x48d4341cdb2cc83216a88cd246da5b5721236dc295150e621c4550a67a42c5d929044488d22516419766088722431a5c833684490646c1cc150d4d494e620e8bbfd3f28683a370f2fd237902bc59432ecb3838d7999b641a3c4890e4794ac3))))))))))
(br 157
(br 45 (k 7 13 0x8d2ae9fa9e878a32cdbf5b10f37eb7b3061d6e869aa1646e7456e864166a4693f43e17871a5318e2b6abe82a1646a4e3d22e158f65f93758d27a19be7f0bf4fd0f31a4627d463598643db6d70a36b90b52986c1) (br 38 (k 5 9 0x11d0b26a6e64ab0ada8d22691a0e8795b4c6128bd54558d7bc9865bd2745d0b052862ae6b69) (br 31 (k 5 9 0xe69c93e650e6495319caca6b1c4891463889121cd792a6e5390b4d4a350cdb8998677) (br 24 (k 5 9 0x2a99a52d842924b792e4891252cabe4f40d44925b0925bc98677) (br 17 (k 6 11 0x1134944d5fea7a1e83a4f931068389135d0792d7c46ad2aaa0ab2de4c32161482d53535329551e90b2892730cf214b3948d4f46887d0d5122aa88a2accd6d224f171460a85) (br 10 (k 6 13 0x10bd6c953d4d4858e28bd543d144389e4584fe38da505131489ae52a34468a282ad236c9114ea5334d7af8554c5274249124ecd35c46ad2a5c998677) (k 7 14 0x4c56120aaade4aa8f2b4e4cc310739a4a9ca4644890c2d0743d15af87f42f2655505bc987b921683a1e918898a93130e279d20b651395554d1224e555acb62a1cd4ca22f551e87fc2ca210e736f4b08e29894b392632353d1a4f46b90f254c4c33c887d0c8a8a2accd49a8a351b493d5bc85a4f171460a85)))))))
(br 171 (br 45 (k 5 9 0x1bea790b8521689a128dd6458d0946ebeb89334310e61c5cbf) (br 38 (k 6 9 0x42c42e6eb79ff2318621e1283c947f91e61c4c99c6c91a4a4e62e49e2624a8bd549ca36162873351e3627b1722f6f1460a85) (br 31 (k 6 9 0x11549cff4c50741461a4f172666dc4c9994e9ba622867129e4e1870927eff1871541e4a4fcbf3fe2677) (br 24 (k 6 11 0x52bc97265112329fc810ca279ec21cca0a91a829ac791be6d091a375b1d8524194e52e263fcc321e4a77) (br 17 (k 6 11 0x3fc632eca52479324a4194f5f27a92de4a79fec30a59c912238b750c2fb789e2e48329c1f13ebe56d13a788745c89aadfe415be85) (k 7 14 0x9ca9a9ba7e9ac2c92a0a98a6b475444488e0a45b150b7a6a16829254fc9fcc51ba39394953191ee444d226b9864394b9d1124c9133c8b782d9448d1b4f45cc9527cda6242c93c4d15c28ff44d27b789ca46650a3912349caa29edf569ac94f37c48aac7fd7e8649c47b0ca791f1328eff8ba146b8c38b879122651b5565bd171460a11ecd30c4c9129115655294ee15)))))) (k 6 10 0x564b909e2ddfe53929caaf355195aaaf369252beaaa30391989444cd5f4d4b798871d8b2a7905bcc4b98b8a305)))))))
(br 93
(br 80 (k 7 12 0x15c8b889a133d225fe990d73fd094c9bc449328d212811352352742dfe4549d849251ff136baac5f8d68292354d470fe55c5c358f25fbfeb64f4392fc6b3893d4c485d0d1b89a941c52520d360d63c9a5fe56c791c54ab7) (br 94 (k 6 12 0x3491a32c84211b45113d4a48d1349396e46cc4825953d18892cf44948329a0931504a2790ba9094a4c45565443a94f2710468d331294622350b20aa2288a522ce289) (br 143 (k 7 14 0xff21c43afc970e25390628e7fc5d6f4b4859469a20b2d146362064ac31174a5fe43a34296623fcc310e6186482c2489906cd2950244c51348c30a243a04e22c284a328110692d04f2d510949d1385a2e55c1cce2288fd86186831663f4388910232cf5fe2270b2272345c1e4512d47ec327aff1887fa0cc0aa31334a6426c7f25c6330d234cce223eb6634552350626e4a26c472528349532b7) (br 150 (k 7 14 0x1867f84d6688ca624d52a041347952c844091a55826a054a42904b29aadaa82948cd409442049a53a4a59047a0451418521d9a4295022d96e20d8671098902a728d86469564848c9c53152a24539468294341d4ab913f53c4f6186f23d9a1295cc849e99a909c4d299) (k 7 15 0x8129c538f2a0a94b720c690d74654a4396e1bc3d14502711561c54a8926220a7a9093a268852163f91b13494619aea720d0230ca52d8b730c618aa4689e9e54a8516ce222641a04713486f0e2a5113529dd13570ca4186f9bc9752ae499)))))
(br 83
(br 94
(k 7 14 0x790f21ca16a89041e4620e483312162e8ca0e4f25106323c853c9649b234519063fc7b175164d91a711274650b2364214b1923662174a538a2482838cf4f2898830f27b26e4228a6444c37cf4fa1bcffb68248a27d21479ac885072619e43d9c54ac1)
(br 87
(k 6 11 0x478890fca3378f62db0c449228d41c1742712c7b1bcdb2d93646a641825b61a66399b64597e46a0ea5)
(br 143
(k 7 13 0x8ca0413502d51b64da344d85b398866da2699a9422451174f25c8771cd221e4652150226cb9204d523c9152b0c2948d98a329084d0fd020c6c31cca24247d294c3388c31f5122269097e3396c3f5ca7c618f636c9f45c674b46ddc4669b7412166d93e33a2e96c8466a2646944b626c5b0fe3291e3c922c31ec971fa642d836ae53e44c972fd4ac1)
(br 150
(br 59 (k 4 5 0x334c12445b1319fadec3) (br 45 (k 5 9 0x3c9124a572a89c49ea4a5c8a3411869ea532123282a7aa89b65ccc45288328d86c1) (br 76 (k 0 0 0x0) (br 31 (k 4 7 0x58d5310b3323c433426db0ca3) (br 24 (k 5 11 0x8136c9f234a507b26cdb318db218a5354e64186320c4e478ab224831e5864d) (br 17 (k 5 9 0x9f36c495434f93d4a55618c43529aa410812e4c12449b790868d946c3) (br 10 (k 5 9 0x335310c62190620d0a2acd539946411223794a4f91227c8942b0c204c6214a53f91a8f) (k 7 15 0x8f2c68db0c4f88a46a0c4093e528a27328c6d9222e4d73fccd99aa61364898e862ac8d35448b6c861225ca04091445d294d53989b244cd4184d91a6a9b66320c4e36d1e26325354b1d5d1b619344f91a528711e452b046191e52a449a07))))))))
(br 66
(br 171 (k 5 10 0x238feab1866b97251916811ecdb08f6188f89a948d) (br 185 (k 5 8 0x1c936c31ec37a9426c8f618e69f07220479245361127323aac8d) (br 192 (k 5 8 0x2ac511ec61a04db10228913609129f25261a948d) (br 199 (k 5 11 0x489123caac609727b136899ae619225ca04db0811e489ac8a23ea7c1e4e64e5156188f89a948d) (br 70 (k 0 0 0x0) (k 7 15 0xde28b0c8107330d023e99a4891226c1d3caac408a27f9ae144e61e4fa9f25222e82a2b3946d860e27939a26a50891e556288f630d021ccc344d4a0e7311f43ca953e245b7c7186558912e502414c350d13528a3b90de28839144f6595026d8391441c9f53e4ecab45d0552eac22479558a2144f626cc3244b9409b64c4391f53e20a710f2810f28ca0b312454b9d))))))
(br 71 (k 0 0 0x0) (br 157 (br 38 (k 4 8 0xc1244c31210e6512d512468db234f2295825b) (k 7 15 0x2646f17edb10228982ab1ecc30db27ca5234891e411909212e6622948d0fe279b6379be4fa643397eb907a3c91a893884fb0c61a1699234a2294c36096c2acd533499296ca988bf3d986294334db388db908a29922ab928e37e7a79304b6311562ac7b3193f899461bd861aa4c9366d98d131124d93ec328cb63f)) (k 4 6 0x11342455b34910913f8de27adec3))))))))
(br 78
(br 80
(k 7 12 0x14342c6147d5852585936871bc4d9ae3491920c34a6c7f43b5509226b987f45c4898c9b5ce7a20c99c4eca1fd19ad96d4647d064914262a424d73fc9f9ff1385aac7f8349c53723f254d94b14505599074950b2bdb6b7)
(br 87
(br 95 (k 0 0 0x0) (br 65 (k 4 10 0x710adb0e81389129f4647f26c87) (br 90 (k 3 7 0x3fa3285b0cdb2cc9b) (k 6 15 0x7a7b38a6489038a2e37a32c32324fc4ca3359ae4d8c34cca326c8e810fa8b8c483a4a9109930ce22c26b9bd07496168c96e51))))
(br 143
(br 72 (k 5 9 0x8736cb71a43c8f65a88b8a34d4951b619312428adb53d6d97e4d) (br 76 (k 4 10 0x7f2dc9f6190e5b11661b3438c24b90e269) (br 92 (k 4 8 0x1b62d8d29f21487236c30a248d2eb7) (br 68 (k 3 6 0x7d424791a434ad519) (br 56 (k 4 8 0x36c7d1ec2dc9b1fd0242b0c3ea7c69) (br 52 (k 2 3 0x4d14513) (br 40 (k 4 6 0x61cc5133fc7d1865ba32cd) (k 5 15 0x1053e96ccdb0af2a8a622690a8ca0441a4b41085136db27cb7465032105b2fcb54086259))))))))
(br 66 (k 5 8 0x2165148489a4a81102691866d8c335d3e409c43e8d23899a890e2b9) (br 59 (k 7 13 0x17e8113687122238fe389029919a439feb7035408f244842204794a662ab10242cd526d0e1c4814c8715b889a042111294cc5579d08b2cc831fd324384d8fe815596f8f232b0aa2a08ab2de4294a638110e22cb34c8ff5b92555dcc66b02b8ac2a8a8220489354b74a66216f31108e365) (k 6 10 0x12523292c5484a62496433d13f0b27a56e621c6da485312266e1c48927a5aa6731466261c4214c5215c9a490a4a1725b8a8ff85a6631125619aa6d881224792e4d24d))))))
(br 68
(br 133
(br 80 (k 6 15 0x79599b6bf8ec6d8f24d0beb12b8cf55d9ca2a596429a9354553d6aa9a2e6c0ce54dc8c4c2f4fa5647d7fa12578ab2f5232524b19) (br 72 (k 4 8 0x26f5544c712b65ade4899bf19494b9) (k 7 15 0x8d2275546466a12b0af21e67a8c88fbfd1529b574ecbd29b3d46543898415643da2a7d424bd92826aa3191bc972d57321089c8539aaa7a2e64a296322aa8c99a89c84b9497422947fa4f2d1465291aaf2f72211a8cc7c2d8a28c91aaf214bdb08cd4248da89c411d5e6067655c7b8f95d604c4a6a38d55216947a20e92abf2227b3b2bd1f8c8b94652548466d465a0b6b9334a228cdb4688d5a8774b55681)))
(br 143 (br 140 (k 5 9 0x41d575851b37c6fa37a30a45799a8325a8d8992f5beb9) (br 147 (k 5 9 0xcd11a711b64b747311b737115c2b3696a0cb59b71325ab914ba3a767f9b72508350a5b3d) (k 7 15 0x44e43554953d17252903612449ea8487aae9fa37312623913b90a624891c56d7f26a4a5c8c38990620cb9c4883bd9fc144d51e4914c66a969c41c5257fa9e8494a4dd13227254c66a8d2726fa0e9a85c9c59d4c58528a5a5a90944d1b51))) (br 153 (k 5 7 0x14a48a14af11a90af52d08d9090250919b88a1214af2f6c315) (br 158 (k 5 8 0xaf1fd35286ab9be92c65552a32d2aac897a57afa96a3329) (br 163 (k 5 9 0x10943d192f52d232c2a4ab091964585495614085125d22232b328d4315) (br 168 (k 5 7 0x89cec9cabcbd4b496a7f191654b4bd236aa50d6155cd54b63315) (k 7 15 0x1354649dae69695f296858d2869ca4a5790a245215ea5a143612469aa5a9dc644ee33558ae5cb0a62c8a4a5c8712352724b196fcd7791219d90a9693b4648d232a14b62a7f276969134e55e14361121a1d5449e86b0aae8d9bf198ae0c4957a9da5a2c34324a34c9c9dc662b6f12746642555195850250a63651254655e9d9195ea5a554a14b4b0a342852d928d3274d44ee7ea7a1e6fc662b5b)))))))
(br 138
(br 63 (br 80 (k 6 12 0x264b70d248aaca51662d8e6558df5352590925aca1c318e6a19066b0b3b6a3305102469215289b18c7320d325b556294abc88992ae4a35cab49e331327696aae294b757cf444d56bf) (br 96 (k 5 10 0x810de5fa2645a9422c5d1ad131cd4a5fa344d93e328691749f418dec304f1ad0a3baca5fa5aab) (br 72 (k 6 12 0x5e4714643d90e4091a5b94a8522c618ab10441b0c9a42cb46a92e469065fc7c6196e7708d4197eaf) (k 6 15 0x20d250592d8d23b95e10c8450eda9e8b28ca42b08af4cf22bf9214f59110b619b88d2fcab8985f90595564c0c264a811365f83b26c8b1bc834c9c45794a23c471cc9b242974c88b5b90648586b9)))) (k 6 11 0x17a42a345790a4ee6e2bd09928af89a04269826913e1ec87378a24692e711251c65a2ac471cd0a176765e95e9113e2bd6e5297a28cbd244a2294b74b92d4eccab92724f9394589b3995e55946a1))
(br 133
(br 43
(br 63 (k 7 13 0x2cc26d025e519489190cc5d1e58221c79508609227fcb4af28722186a1db6fe4d10e4d89730c873985b2bcf6599c430c8b208662e90e66ae43c879174879ea53250531dd164b8974d8e6599271dd5713) (br 146 (k 5 9 0x1094cca9a664b5334d71a47cb74e76a427424d0a36f95e305098fcf529) (br 92 (k 3 6 0x4f9874d2dcdf25343) (k 7 15 0x94bfccd35d0949d190b790fd3d8da32a783319532ace661946a1db4244c6a198650d5558466c64e37f09f2acc62ace6a198651d6c998ec4e59141535b29054d491a8a521831f3fcaf9e92954491aaa3313))))
(br 38
(br 53 (k 7 15 0x2f4ab36c6d956194912f726104db2bd6b41ec6731166a97a4f8f658d56285476d98cbaa0e6dd0c8c959424914a64a4b66e5cccc0ba8b23c974f90e408de46943529aa55c770ce6ac7c5a8deaf6d9630de4fccc7355c4c52922494d5d08b515887216ea2949f6d95ec3) (k 6 14 0x3d8ca2388737889a6c9f21c8b5591a8112e71242389e41e5864692d5594a57a445b54d585294e519828c319861c15199ea262e8f2c113e318e65996e49c7326cff44d56a1))
(br 33
(k 7 14 0x4ec9b30c30d364788e59c7c61936690973c847669dc1c47a4f4e666abc458e64da8492aac2448e2e96a12e509c4b924f37133485855567282a6a8cc4eca1c53717b13186b9a89655ec734e45ee455b4dc5095f2515f139e82d97a579c53727a8cc4cb9496526b)
(br 28
(k 7 14 0x5d12e7921c489823c8ec18684cf4f230e0a710849e45d9ea53252e48c972cd1aa598a5245862847755c4c3c94242450a6f3d0c38fa2e30e4f6d19b1938876544793058d5347fca44cd433d6149ca129adb5198994d37d43584b0e156d4657230d5350ca34cd092b248a133d4a64a6b)
(br 148
(br 23 (k 5 12 0x56eaabca329eb227113ba0923371fe5e9228cc4cb94945c8b9496822bd2244dfe7f) (br 18 (k 4 8 0x89a4a5cc7d2d2763d96ca6a4aaf172bd) (k 6 15 0x15b5fd3710e82ae5251ff130bba7684d55794653d644e249d3b9b94327aff2f4914662616c972d57252d33929ac3591950d721493b9b8bd2451989a4a1b)))
(br 158 (br 23 (k 6 9 0x55c38a6e89d951711caf2663c98218cdb28cc33893911d4b45caf928c31d9750ac6d4ccdb2be266b) (br 18 (k 5 8 0x5087737122609432513e57c4c509c496829494b2c4e3e1c481244ee1c53744d9945d423355e7f) (k 7 12 0x669fe848c1466daad9c4a9a673711e16ebd4ed3e57a3f2527e3793b4f971674c18f9fe1bd5f130b31c429ad8438c39f8f271b687354d334b51748e6e142969e4af25a8b94257dac8f928b0a32c8ae290d953b2be267f1091836d56ce24ce6e1ab1f3fcaf898813064a55ca14ed5b2473722f2523e9dc4caf3f84445d0f48e6e247371487917487182509221d9ae4a2bcce9823fc7c3fbfe261b))) (br 146 (k 0 0 0x0) (br 188 (k 5 6 0x12d2e45cc851906b38871149099b92d535094d57351) (k 7 15 0x10738aaa5ca272111350a768fb0a4eeab3926e50521644e25ccb43897289c64898531a4c125c911fc4b4d79d388710d73744cb20e32d2f7225554d505094d5721833744cb9c288ba04c148535b08d6a7e7144e3351)))))))))
(br 168 (k 6 13 0x3356e4d4885b2fce2234b52fd022fd72899838d07120d2944d322fd7260955392668990616c832d5873f) (br 158 (k 6 11 0x12325a849825524284e3491cfc91986291865b53e60a0c2736d6a4917fa2e244a184c9427cc384a2f3711e93aaf13) (k 7 14 0x334bf20c45e0e8d9be9c88348c91c149ac4d3e19b2d25b6f45d866a88ca6b053356e495354b452c8539da91727cc335496a4a9cadf424d1fe186712e48313642ba82097298e345c907a74fe0a25cb920c796697e4e535898898fc2fe628cd745930473650e246d3f4b60a26b6161555909278997f29)))))))))))
(br 109
(br 108
(k 7 15 0x13f0f0a527d2d4ed259bc1c87956499461276d4f84bc86f24550f47d13b0bfc878a1cdd5b255fe89a3c43d139b9279491e47d5d43d154b52944d79555feaf04d65255c9d3f8987fabd3f49e2a226e12ac4c5214b5c2a8a4e59a6b4d24ec18781cc67939168fbfe0e245150fa43c4e06bf14e89aa220649a2a48c9c8787139a0646a8645c4c8aa268fbfd7e44c9b4cca35994ad5)
(br 96
(br 88 (k 6 12 0x8aacb39534be8f252aca8aca52124689a4294829735598ad5496de489a16a6a4255ca3484918adb4c8ad24a65a334a5204851497d5941a4552d596ba4a6f33d24e899034a5ae47c859572d7098725) (k 7 15 0xd720c378b68f92e50a7c408de5293eaf13e6b91e41936c3125708fa66889afc338e6af35c97a98df1615bdc26199a89c7d3329a82aa7154788faab2d46493a0e6bc852521e5accc6b95e93a1e465435f907155c90b47d214e4272e14ee3e8793390d949292e5f91b157f8474cd075590f3fcdf2fc6f9dc8f0df5fd1ca7a2621895494de49d7ed710692a5e5293))
(br 97
(br 135 (k 6 14 0x9ea629d11eb11ae0bf2dc7c26f314f6528ac0c4896a5fabc854e8714d50b1549b0519c4911b652e149890a7a9894470d54b51e5121064d89eb71465ba3cbf58d344a5268a9314ea16d5) (br 81 (k 5 9 0x4c53b04f27e2a90a0a8cb5caf2ae5796a9090b2a49b29e3eff) (br 87 (k 6 10 0x92c9d4f0a71f24a5acdc5a932ff23c8f86f4096a5f91e7fd5c49d373fd29388911225b2d616224aa47c8f42d032fdc34d11540d4f09a9496b274e91eb7) (br 57 (k 4 7 0x49c9c8aa3281afc8f35cff) (k 6 15 0xda7faae852ae6b90e931fe5fcb48ccec8f96e35447d4e5f91f5b8a73d92647d5c5fded3a14e06f1f5b97f575a55211ea7669230b78fa2b4d3552227cb72256b03)))))
(br 102
(br 88 (br 152 (k 4 6 0x2275d159574ca2ad539691579) (br 150 (k 5 7 0x47c87a468fa2b552167f8a32462a81db420485be87126481b294b3d) (br 129 (k 4 8 0xab5b4a23c926a1cd579) (k 6 15 0x1555b426cb7aac7d3b59485a3ec8adabccd43fc4d16e4297a4e87a264992124c3db2a7661c534be3f3d11f85a0e47d2789ce4879be4ad27498b6b29559d88f2de3f15)))) (br 83 (k 7 12 0x8f893c9a8647e272758c49a3f3f08547d061dd1f318ab23d26df156214f23789bb7cb73311f2d8ca498de3da8c1329d132b923e3e4162647c8f2ae3235d1f8ac0c3d91e5190e4989d146ff2e4de5292eaf) (br 68 (k 6 15 0x4d6168a939485314f4a205589ce6fa82a32af23c379059ca5ed710b5c8763892aa3146459268313220cd549a5c79) (br 78 (k 7 12 0x4151f44ce19a9134167254489a062a2dc810cab990d8449e3e55d6928e720caa0c7e425a5b9245a51e4658adb41f5c2485151ed020a92215e6f96e712fa42d844896444d5e42a0791289354856b23e824851532cf49081460683a0ab72cca324caf8fa7b31) (k 6 9 0xdf2bcff0775b887cb53648d131cc9757881146ff354b949c2c5789b28cb93fc43a4e2a5792e47337abd271f07325d5e136992a457a047fa3e6fa452715)))))
(br 107
(br 95 (k 6 15 0x39a064b8e148a4ca382464e819fe87a2c732bc9749c541cc8b25d266b115578f25708b25c9f38a8e9e9525ba7423cff4b93ab1) (br 106 (k 4 7 0x4a526a3146a742c123032853a53adc97) (k 7 15 0x1294993a99a2a92abcb129c455054655f43d2f5188b28c99a4b034f93355d154955e8396c4cd154955e53896a2c49a2a218ae4e962a3206a714e99a2a92abcb6511265890353881a2c732a458a8d3e6511549a523596253aac2bc8599a4620aaf43c8b2deada8e99c0d3a13e47c0d4e2755312242c0d62b7)))
(br 66 (k 0 0 0x0) (br 95 (br 88 (k 5 11 0x22681ae4ff16e7091a9124e81a2a3b9fe8983ba3522731227911e7fa5c22c8f5c9229d) (br 83 (k 6 10 0x1171f25e262262db268b49c9d3f08aa449729526df0f62d8bda04b93fd26af097ca6268ca0e33687294af127138fa2b03) (br 78 (k 6 12 0xd27fa047d1e490ae440a624a4d21a5fe44cfaa8a8647d1548572630914990271092a0e5b5a50f2850e4faa481a4647d22a782450e4f91f0345572b7) (k 7 15 0xaf40c21d1621d22579254ba4c49a4a91a42829fe8995c3fcd54a8523fcd5389235ca4a21d471ab278990f40c41c7b4bd72948c9c9dfe8b11652b7c354e2949fe5ca26910df43abd2624d131723cb7c87a268cabcaf1f2065c903414b948526929251225796a4bd7292a4e3e6b04fa2c735c8774892e21eaf1e4a925c54a451225cae11639ae439a44970af40d7292a24d715)))) (k 6 13 0x23e7fa8c6f2ac4148b4f94648a0e47a4d0b11624d46a717213adf3fd365592e2849d4a53e2a4498fa3ba0496a454eb513a94a1649acc2449b4e94a5c93347d4eb7))))))))
(br 111
(br 102
(br 88 (k 7 15 0x49adcb32ac0a4ca3c9666b9460fe850a49355d6c498935984eadd36274ff6b94671043cb663195263f9360ca4ba4c7312e9b8d9461e5fe4788518c4291e9340d56a709b5ba762dcd7918857f88546c9b4550355cdc2dcb6558654b50a8fa06b9) (br 133 (k 7 13 0xa52549b2e55b0ff4194a0ee833fd323fc6520c418ca48b5526a7132204ff2752652abc2868314c6ac8d333594e4e93605b8290628a9a8113a9949adc205aa4989352a8c4e9654f41ca9c9d428a31fc9ea14a79684194e4ade42049a5392b9312aba89d26ab) (br 143 (k 7 11 0x870e24092212e53d4c5993653d1d2370a4c3548f1a491498c11e54e3847944a940b68d91e28a4c7920d4e991060d53871a83538d64e89d1ad3627566115c6d842108340922d52f25b4a7b2a2b1b27526b7) (br 138 (k 6 10 0x1fe8748c53a946aa4c0a27f90693538fe4da641fe06538d69695e155605032bec28124526b72325c87f306065387f968511064aa04c124526ab) (br 83 (br 163 (k 4 8 0x2dca5354991ccff2328da4ca3) (k 6 15 0x484245313061e4250790903356333d1267fa245ba7490a337920a83a128cdbd1b21e81a4282a37651265b9165189355d6c8ca0683a1351)) (k 6 12 0x41d2b49cb0a6247c3d394242ae3287a3611f1949d0520b232327fc84b2a5b1b4984a8e241a4cd733232244814e9fc24cb31e66689))))))
(br 106
(br 93 (br 94 (k 4 6 0x1313fca32328f9fe8db8509) (br 143 (k 5 12 0xa782a7e9c92f8d90585b84a5454b9166918b33fb62c69470921727) (br 73 (k 5 9 0x34a6284a049929452a62849c421ca385a467fa0a8da12e1) (k 6 15 0x2951513d495c228905988e2414b49529cb8470e05514c4b526885a3282b8471173414c4464cc791b47f5a4b528c622054121691a0ae14c47e49cd70874bca38596e91a0ae14c4b620ae14c4ef2d)))) (br 92 (k 6 12 0x25a9ad44d294a3e5e89b0b146ac97f15146848a92450994a2a28e3e8917a8f97e25a5ea1cff20546a7) (k 7 15 0x9b14e8fb8455c9c85bfca7a168a9164d95b1c52521c489b533087415c2849367fa0c954990312e4aa4c50a06ab22d3a24c4dc7d2d53adc0fe4dade3e8a85d2552644acc0717092293496522dc9d1c284902448849fc732449d389279292a9328e3e224811c47d0e291424a58a85288d2dd2f48a4ca32ad4ebf091152712665228e1624ca32ce3e24e2a9b8912a51222499164a928d4ebd)))
(br 107
(br 93 (k 7 15 0x484e11153fd4a70d5507425312524ec64455fea1ade426a63fd53274e36d1157f92382a0f5b1054861684a4e8aa54a9a662f4e62d90a5195ea714a5893245507157191c265428b12da1257ae424d0746449aac9e9fee1aba52579574a57a1fe479565cc2d154665b25) (br 81 (k 4 9 0x2742753e10f034b44ba14ff588bf52956b9) (br 77 (k 5 8 0x7f29cb111e2d94293087c0caf4e8d6244af49962b7) (k 7 14 0x891ac9d29c2d96e5f82e4ffa1a9c895cc85d4d7a4298c5f94e21eb72653b27d3a44c0c1fe479bd3e2d94e5092e1fe94994a10af29d259496d6e1bc8d25c46bfc549948f5e8989756dda162eb62b95357a4b295fa4c40c872bc81539124e9250caa7254af4989493a8aa4d7e5c9cc2452696942122934dc891331ccf270a9d7a14e85234859e492a456214ebd22c8588725c8f5887353a14695c8b12757eab))))
(br 76
(k 0 0 0x0)
(br 94
(k 6 11 0x27cd62ea0a930559e64e175c25792f7fa9c7095e25296c854b4bdfebb0854f4469c46d70922b115623c4889128caf38a4b29498712e62a0c681a36399568b24ca3538ab21cb911a5ca447925d62bf)
(br 93
(k 6 11 0x4a51b0a782a322ae36e126c96aae348ab49942ff0ff70abc4a956b911a48d6248d5309a2d8eeb1438a52bd2f0e18d95e8ad4d2649c84a4ca155afcb7)
(br 95
(br 85 (k 5 10 0x2c51524a4394e5b8ae2c4a783a4c8494a224b15cc0c4e9a48a962a1) (br 81 (k 2 2 0x4a4a5) (br 89 (k 4 6 0xb115e47a369327494a2a15d264253ab7) (br 91 (k 5 7 0x91c7d434b48497303129488fa14e4a9b61246c4925281708e1424ae93) (br 73 (br 112 (br 141 (k 3 6 0x41d4f59d474a523) (k 5 15 0x12d8f898ad2a8adeabc7d2552d3983a462831f4b61f5312a929628f246a9a1f29)) (k 4 7 0x1294391a2ac241d94e9111a50e528d91ea5)) (k 4 12 0x6f0635388fa76118ee509cd2318d0358a1c8d))))))
(k 7 15 0x5caac831fe9b136b305ccb45c9a53b2855627ca14d95f0b47c4a5fe1355b5949f51d51232b0c2d3d243297085d2554a594ad9066b4bc331feab93d569308326d4a294c67f847a527fb852612ae13fcb94f92d55cb93fc1cd0b3b0e13589e9340d56a70934d86f24c32a7c478caa7122468ca42a06ab70842b842d104551269b245fe24c7949cff27c4fa6d4ab1))))))))
(br 107
(br 97
(br 129
(br 76 (k 4 5 0x2749f2a4bb13a5d96279) (br 175 (k 6 13 0x5c97ea32a45ca44244b9384713f92b496de48d15ada74535394ed1c495394eca42454d94a728911716cfe0ec5147a1e5bc7f3797eb10fe4e8791451e44cdebb) (k 7 13 0x304d5494bf17644a527914a4f54e948c128d624494f5d88a9fcaba1e8ba9c8baec578b2629aa5a5c94f2748f1e45b1bd7621298aab4d4e5259493145d0948e8e272a3adc9b4d62a4949a96f8b9e9b44c4a92e489288bb389255356235539535c260898d35614e4d54945cb05153683ca3c60a4b292e45da7a8ab548375)))
(br 135 (k 7 11 0x276852f52d26a9d93d968c15eac4b0aa636a7a4ca4c9e898a128553a745bcff4de865b896dbcff4de9a205416a893b0c545388726d8f25b1718cb64ad173f9435d56b584d539c2ca68ae4ca5a9d97a60ac329) (br 81 (k 6 9 0xb12ec558b6a68919fc32956ffaba15290853f93a0fc7f5887f53cec0b78b6862a909a1494d55362e8ccb4369155f8ae27cb693) (br 93 (br 94 (k 4 7 0x454928db691ff570dc7f8a555c845b) (br 150 (k 5 10 0x16c8b9feaca0a9ea2a6d13d52e4aab8b690e848b91785e2c99) (k 6 15 0x8f2ac6d0f22d8fe1c25b8aa8f5fc85dbd4f11ea78fd3f1fcffab89f9ff5716ee68506d378b62b93293))) (k 7 12 0x9d0935e89996a769117a49a772117f5714e4eaae4f03da4ce65b24e1945b2fc36a324cc9e5a2ea5b1bd2d6858b1b4994998d70c5fa3321316a9929c9ad73f9d847dd5b70ef5f2644994e62d372d8f25fcfeae7f)))))
(br 96
(br 88 (k 7 15 0x90cbc9f42c468de42926528a540d8440cf65d9262ed034cce6248ae2ecca24d0353155195852ab792546d4f5257092f4e561528792070248ca41fd36479034cc7f4f92e3654737296ab9294b5255da663848d24d464a61eff) (br 94 (k 6 12 0x42c6b26cbb48c935f453976498922bd4c1bd23479942ee26ad8a5604e15392f92ca425d764f94e49a1e24b214dbfc10a8b26d4e26db337) (br 112 (k 7 13 0x87a6c9724e8792e15c8ca46af1b525948bcca67a10f9496c6f99a4c1fe93378f64f9024b8caa706d2267149916378b902d1350234a3cb63290a4b8855291abb0ff23d2611e933d896a3cff25d4a32887ca541614a6a83615e51ad9) (k 7 13 0x11e9b13f0b15e4fb647f91340d3e37a9c4d9cc4f94ea317242dfebb0ff1fe5c91e9ea95293f881a954e11e58652a56c9ecaba165390b3fd76810a3214fe4b5296c9768d1fe6046994834872711749520572267434e56123c428ae83a66b9129a193685bfd4a93))))
(br 93
(br 146
(br 129 (k 4 5 0x57d0749cb6a625cc5c3f95eb7) (k 7 15 0x42d47275151474bd2655a461435f13b6f2472f27a7f859334fdfe4cd238393d8c9612e4d58ad5caf070cf4392c46ac56ae94af44c579269533fd3342d622175322eff2acd59e8b93562b2d11724c7328d3315eabd4c49a2f6f4790b4d491a1285b85564fd154ce52d9))
(br 137
(br 151 (k 6 11 0x2176f217932bca39314f5b33f544554954c4af9ca7a8cd5c9eaf64f6ae6cc9c6cad251c245e9425793d6caaf33) (br 106 (k 4 8 0x1333fdc22650238a4c98af40de38d1d2703) (br 161 (k 5 9 0x3f8ae4cd1d3313f2f52637c5ca997294c8c9fa4693a2eab133aba2f0b) (br 140 (k 0 0 0x0) (br 171 (k 5 8 0x156afcc505454708fe85c84a693aaf97255c9d23) (br 176 (k 5 9 0x468fe7092745e724cd21d3a3cb4a66454ff4ce737f64c49956a3) (br 186 (k 5 12 0x3fdb281a2ee154672a3d54b90fe54cf491a9b31) (k 7 15 0xaf40d6d5cd5b555312d299d34b9ab699933c297298ec4708e15b5554c6739d1c298972aaada2069968457555312bd339ce241fee1154a99eadba727e91e4c45d2655a46a31397fa7ea3a625c8ff54edb7f))))))))
(br 92
(k 6 12 0x41c47a0e0df214c93f2650749d21b29434bd9d99a4c7fa0a25f2152d2785a2b5712f50cda1b4824bf1645666294b1838250de7f1b5332d28e91a2ea1c0caf)
(br 74
(k 7 15 0x4a72281484b111745682b8a42356a2589044090958a244be52365fe6a9c4264d92a5b5a087f54502264a542642295633d1094568290902588b1d48b1448cd295594267b8512da1a7aa69ab7908ae45021e49928836e4562204793641694ab12c921bc86cbfc9d354e36d16ea994a55921cc9fe6a90548e5331)
(br 83 (k 6 14 0x4242399af499aae8bd4d432a6a190c22c9b21c8f5e9cc3996c8ba2ad90ab39a14af16e668c643c0ca3) (br 56 (br 182 (k 5 9 0x20655c992bd03b0a044852b4b61684a2aff16e3b8f24592e4ca7424879368972d8fed5) (br 173 (k 4 6 0x12142481a128ad54848ffaade484a4731) (br 209 (k 5 11 0x339465bd54d555d7920685a4e84d0d0721281cc483a4f19) (br 218 (k 5 11 0x4bd432c2399027f93a9792d6ae450720eb0de4ca94a669c23364f19) (br 227 (k 6 9 0x4253122b731177fd9d4341c45d15425fe6a894c5d2140d0998e446aa0ea1acf7912998b2ac5a4f19) (k 7 15 0x55d030ff5bd03aba5e6ad54949ab4341caba07a91097fa526ae748ba4240d21669c284897ca4aba042f6168aa2e84bfc84b56ab9114d7fa526aac3790d94b62e818d583cc4ca94a66921708d54b6623364f19)))))) (k 7 13 0x9360d63126c1a86b1a0640d3b6f11740e864865ea6d4c8ba468abfc46846a4d03409523cb544b62e93a664b6067f92149e0e4850349e123fc979ff3d28779206abac6bcd55319193322e2a45d0324e8b24e8b921bc90945eaa452683fd53b6c845b58c54a748b90990d84839ab790b6b1af35522a4e8b6b18633847f90af248515aa934535b)))))))
(br 102
(br 88 (k 6 12 0xb64ea5c7723cb70ca2da8c730851dd2e39946ab26c9990f2da4e3f8652ad460ee991fe6d4ba4c43d2324d6e585074d90748d4703) (br 133 (k 6 9 0x991fe274d52952e9326c43c8b3fc7f49adc25c67ab88b9394f594811ce1eab10545d2613a6f4c94aaf) (k 7 15 0x49d13424559322a4992bd4e3f9122643fd2244952a749cf423284a2693a884c8f2a79e855a4c72294ab2692d2b93941cd626ca3194793f8ab4e87944ccc4b93653845c0c572bd2d1aca726d6e2e48f0e254d84ff122a086d4cd02d5498af25ca326ca724d4a09b409229329d5715)))
(br 95
(br 88 (k 6 12 0x1b27f0fe3fca648c369713a7f87f972971729d246ea43f4225f1624e7f1475c9fe97838ae930913993aab) (br 108 (k 6 9 0x24c43d27291268f09743d26ff2ae3fa1e9fa1c45652b083c9c4a94e8a37fa7c8791e22c939488b25dfebd1131cd1545d464d61e57e4eab) (br 138 (k 6 14 0x28c4f8868b2ac22f2740d161b61e398389b5462e52e57a4c24d465795c5c8ae579126b10e355265496e55a7428c36a4daa40d6e7f) (k 6 15 0x2065195f5b1564351c43d03224a336846a5a7340d2244d252e52e25c91d088b4fd0325ca3c58a557a4c28d265795c2955e494da2b94d24293cbd39449ac4994a5b9fc35526252a3a4c6b5b9569d))))
(br 91
(br 85 (k 3 5 0x87a7421d054993a8b) (br 73 (k 7 13 0x1761e0be9e4cd577f93e8b0e187a9e1f9fe6706daba6621e067f0852a46345e1e4f817c3d4f27d1615d072ae96a1f333f88ba0e9f1629ec3e0621f290d70b565152c2b6cf521115408fe45a55055796c3f92258a34a1) (br 69 (k 6 11 0x5b60a9ec0d2d2bc085389026b15c5399a870b03c91abd99a4e4ccb64283caf4c64f44fc1606a70874160640d0a9d) (br 53 (k 1 1 0x9b) (k 6 15 0x50caba53230cbd7c2d8fe8f27d0f10f4e90b152bcf607f2bd22c6a1e9d94c0c57ccd0b1221574e95f41c6d48c0c81c3cf6b104ec0cf6a70429fd034a4f65395263)))))
(br 156 (k 0 0 0x0) (br 106 (k 6 13 0x6b5196c22d4e21e32ccd29455465589941d2e93146559a4225464989399c0c2a497498ae25d1210538a2c9753af49d) (br 88 (k 7 13 0x24c4fd2d2d86d13c6342a062068788a9918ca8a1631c1d2625a31a4d6540ce6970fe9d90781a7c4b8974983fe46399950a13e9798c27a1e7120ae12da8c25ab2a2a8524d2e43d6525ce60c68538546ab10a1bc8f42d0f1724ca0e934b85c9fe974f8999229fa1e7310ba686d97975a1a0e9755892a4536bd) (br 94 (br 108 (k 6 10 0x2bc9f25c6515f3726633a7e29e1eff12e5395e49543499cc2351eb08ae3292f0e34d496527b0999090e9b21e25f3358d0f3991342d1543d274b885a2516ab) (k 7 14 0x11e46abc9b21cab049a5eae27e4e9984591e974dc732355e87846abcaf0b090cbd43091426d32549ca492926aba871521283a262e90e2332d42616a39134de7a38491484579c44b93e55dac90d84459564bd0e5225c9f1c4af8aa241c4855c909215124c87fa2cf248489384792652e4853d495571272f5788710e9326d52a7)) (k 7 14 0x7b12d4587b57845d0d078188aa242d95e9d51a7c28b020ae999c6c229a6b1a495a886229e62176420e6458fe5496d0220b4d41d2570a4c49818d272906349c2d2e2bd03458a8a8e53a4c25d263f1a4ca9912f4b94625d3383a9439a4e4784998d274646b4962a11687a4e4ba4c6994834a1e49a5c43d268b858930fc859128aa154eab)))))))))))
(br 97
(br 112
(br 95 (k 6 14 0x4b4bd2bc4485bce666a4e7f2bd225493f1f1ac48a4e87839a4e9162c6d3f873669469e92957a4c213475bd4628eae8f8cd2a61e244cd9395ea721eb1) (br 135 (k 7 14 0x465094b4536daaa93b12aa5d06628491b8c86aa9a8db35751aa8dc4d219a921112cd96c7c50eaa11e4eadd4346e6250d594c6c2b109badea5a074daaaea332aea82d8aa34d2a6628c8a6c4d4b2c4b7b098247cbd4b637291214a52d51e9a6a93723e870b) (br 91 (k 7 12 0x11e37aec90a5a8ca0a849fc4ea531b0653f96a3793f0311e4ea52af16227b0546441c6cfe29cb10a723eae48a7453972154ca379fcb58195b0de3f9c41fa528329c84c95762ec8f2755f1f03fc7d292c4a781a362752920d5f37) (br 87 (k 6 11 0x92a1d7729cb0a7298a3292c9c4eaa647d5d4f10e3b8a6ab91e535394948f939255acfc8590b92a46908a942e3e25b4d4e60a81cdc23ca39caae23d299290b2756b17) (k 7 14 0x1691253a9096b1b224c9afeb182eb787e44d05486367f16ab4c0c23f16ba9321ec3f5d4de16c9f16f23e3e1945b20d0a3ba5a7f9383385b3da8727398bd4b421499276ae1f91f1f5d8993051908f5d69a4c9579cc7e0651a9c106939482dca512ac8a38588f8f8a3ab24088e7f2ec9cc0ca320d4f17)))))
(br 106
(br 127 (k 5 10 0x1312ae488fe8d9471f16e5f9a451a2a35a1628d4e7724cbd) (br 95 (k 6 13 0x14a4f894912a89fd2251c7c24a9128e3f3d0b90ec7144a7a6b0ff150734ec770fd221c59aa708f8da81244b612238c7d29348a092238d7c6d5d6069d0571b522448571fc9d3890293) (br 91 (k 6 13 0x9312667098972409225ac9e3e49e5a499fc1fe3f1b21ed0aea2d46d5d4409227f8f89d949098a927030f257c3f96b1f4087f23e2ebb) (k 7 15 0x2ae47aec1ecfea92745d96c911cc4891240a8c4e55f549369aa331b06d38a624b522408489bc8f288cd244ca55c9c4fd468d87f93cdc8f89a81a528593a5e92613c37a6b2d0a9274a3244b62368928c4618c7c93146bd53c3c1124c97248d1c48a948153a471710f5392624d3a23647c3c2050f549fe3e2249d24d4624d6a9f))))
(br 95 (k 6 9 0x13b0af29e9a42672a1cf456d6d26b1329e9a45cff9c882a7443a0a8920a938dc7c44d3d585022068246d435352216e812464315) (br 87 (k 6 11 0x1bc5345a4e52d43a2e812a441b04991525b84e92a8306f85a4e2aa24692669a60944b09662729d93a1e8b9174e6a613b3913a53d366e399825b) (br 127 (k 5 9 0x4b4fe8525a6924c49ca33f8df1f055d5ca33f9dc9392d47cfe31a3c3ba5a46e3eb7) (br 91 (k 6 15 0x2b8ca87cdd5321e49a7441a3c4e8fe3721e4321e4f26e4e99c4661f4b2c24eaa62762ebb09db795743ea611f1fb095f265619bc0c3789c9392c4de1796cbb8fa1f1b) (k 6 12 0x206ab2749fc6c1bc1f26a2d152731963628c48a424cc6d3a47c7c2da0628c4cc0e3f3711e26c49a9d0ba681450b42926a7a1837c7cb18d88f14e58c6d0f0f09d46c428ee81aad4f17)))))))
(br 155
(k 0 0 0x0)
(br 91
(br 95 (k 6 14 0x244b5498d659c7c24d23152127fa7449a9c818d6968319349187eb915c6b8f82e95703538245198f88190e3fa04e2538d24a9b44b8fe5749b342b8b30712552635b363e53b84b1) (br 80 (k 0 0 0x0) (br 94 (k 3 6 0x9338952e141479) (br 112 (k 6 15 0xab92f1f1fd273fc8ccf44111743d2c4f5648fa072f14b4f63e3b9ac21c9b40c144e9fe4ccffc892f54416ee61088ec68a23792f1f3feda1c46511cff144abad8ff27aa89631f4194ecd) (br 102 (k 7 14 0x29c9520c275612d8a25587f328d554d6125aab14465ad86a93a5b144ab4a881d851b23640c5337a171f27b2f41c57a5aff41a040cb5b0b632a542da0d02289a420dfe3793a2d89b2648b12fa99aa47c4f1fd2fb096c4d9bc65409c42751b10aff3888f90b4120b020a31f40c85b08a0e44411648190b61408a9ac3654f4aba669d989e446c8f3fc479fe3bb689d3fc8fbf85bad91f41c42bfd06b1) (k 5 8 0x849fe7114434a622091f40e12207335a53616c691dd0352a04498937f894a0b1f40e12a9))))))
(br 106
(br 89
(k 6 13 0x28abe8724d0b1154392e21c7915c6f23c972949a1c4d2226e112e714997aff17623e4ea7a94cc55138512275413c8932754210e83c9c9aa830924e83b85b2bf)
(br 95
(br 138 (k 6 14 0x139b688d92a7a8c919d0893c8893b0a041fed92f5031fe93b09c4388a24651371141668cd1547d38a1247d2d40cbd24d735109fb0247d46da29d139e92792a44209133e9222449d24ca37f94aa1) (br 93 (k 7 13 0x2ac870de469560c6558876354d0e7fcb42362e28dfe27e8dabf532a71343c7c0e28129535438de91957031554b54d70819896c1a2e7fc4d532a66340d0e38556d90e2a09721253491244ce26d709023fcae2060e93) (br 143 (k 7 15 0x731e46b224912768b9fc331fe4360c9fa9687a367fd4ca98d65321e93c4c3667f2316a669134893a1643f9c49d204389c2913693f52c52e76a9c3c7fc6c7fc9d03838a5ced2f3fd1348cae930631fe6aa891329d1a2e4cd28632a3) (br 108 (k 7 13 0xa7498f655c3d2346d1711b1cc9da8e2e0ae938793f4f60ee12462072548d1b979258392950d2b4be1f0904f46d3952d039f8a3cc52f28f294f61e8bc4c4c53544c96a4e1e4b498cd44593b39554938d946ff26292ac248c91aaf1644d2340ebe48e0e1c4911fe91c1d2727) (k 6 12 0x122ab122a31fe66922930e11c481244ee1cc632aca39689edd55162d071b5264f49728d7aa70b63497a96a062d49a4ed2d2acae29cd61dd033f8468fe93a4423c6d87a4ee1122978e2574993b29)))))
(br 127 (br 94 (k 4 9 0x4b872d9468a2449533124a9eac298a2a71) (br 73 (k 5 10 0x8719c5310b3850e8311c70902b5234195414c49b1b483439bc49dc28f0e297) (br 108 (k 6 14 0x23429d1a4ba2469054cc50e7124e41045a1ca725c6f98944534a38108738d84aeaaaa6a6a84a5a9eb844a8da3cd0484a6a4f51370a8228a642349770a62a5) (k 7 15 0x1415c4e14c44e5314487225b3328e7a1c62a13343a0c9b26646a9c3fa3c972d49a21c3ca9499038812949912c505311c4fe519bc8f25c2a147174ac4f0c6439466729c971189b28ca711a4ca3c9718c7c449725284bc7c8d708973883c96a8723d0269)))) (k 7 13 0x25e4b57d835ac6312f1992f4cea64cc96b58c71f15320c708e31328e3e5ec2c5eaac20dc24d91f5c99a25e419472d2c651a271f364bd5385ca4e89df44b92cbfa364bd1c898794ba948143866a2693a9c8147c5c13626d1e3fae4a515143b350929d0249ccd424e22e44395640b34a224d094ad1f4bd1b45d232ae6307))))
(br 108
(br 89
(k 5 12 0x11f41c43d2789a1248854e368748c439ed3b70926385275e8e14f81bcfe219272743d56bf)
(br 87
(k 7 13 0x12710e1eea691b843845e9c4953984ad552991a268d11ea312912a8f70a4c14e2e5fa5e57d3542c8717946ac2a09429922e84a16e111a97a0e60af5fe11ab4a83612125fa9e97d553149652132ff15c4ca1c930a73990642526e147aec9d)
(br 95
(br 112 (k 7 15 0x45d1f4250f5bc498b1c5d1f39a0e87d4c4f55d4bd2d4c5258b9255561287ca421e8e24c7ba98b99cd4313149e4a934b4a38b91397a471b116a1a262269719eae44c73878b98e24aa627350d2344e369388d9cc9149c87a2c4a4e289a5d2646c950e36d44ca7518a729aaea5a8d11eb1226935dbfc19cc1244a39fa4e7f92f55d278d87349e1eab) (br 79 (k 6 10 0xab0e22848d9c4e6468aa3e92343c2487a3628649db55b29e6a48d5212e932ad8b9383e9c483d0ca94d546ff) (k 7 14 0x486528dc4d3b2bea1926ff42449c9c489132350e24649a1cafb16919388729c44d0348ebe48f6ec5c9d0f84821c91ba8a728ebe8d317277faac9185aac882afa0e07f3991b312be36d64389041279cabe92aad1b23d0e558984b916438f246ca48f27443aac5584849d3510509389cc4b94349d5f41ce68d1274d4e6557f83ca5a7f3fcafa0e49c9cad94e89a3522b1)))
(br 131
(br 141 (k 4 8 0x13258bfd092aab6a94a950d27) (br 127 (br 83 (k 3 3 0x1369911aa5) (br 71 (k 2 2 0x2c4bd) (br 75 (k 3 4 0x91c9c34c2c9b) (k 6 15 0x9345c38942992c4aca129ca7a2094ac08a24e5094f562a08a598a1c5493c938833f95c418f260942104511c4a14c8714c57a67)))) (k 0 0 0x0)))
(br 127 (br 83 (k 6 9 0x26c26c8284a644d932a08a28d0e660aac89a4293a128b91f28e9a60b84485278da6210a5e70982a5) (br 75 (k 6 13 0x45e739311fb6a62a6a4f7f2fe8fa8c8f1064a8e36b0a3438962c4bd4d94b6121693a6a2261a507397089552d5c4ab0423e272f) (br 71 (k 5 11 0x26649d6ca310e5362e93a0c2c5576dd2f69d0ebba8e234c18bc4c95) (br 55 (k 5 10 0x12f28d0e711477f2c6aba4e49c368cb574e5b31a4ab43a0c9fa8e2baee8b9314f6ae21e5f13) (br 51 (k 6 11 0x11ae124cab1264846b1e5065190b8992aa526c288e2a0af249d4798a7a38471b091359c4c53d9c8bd4f47c6bab828a6270a0c4d0f2712569a0f2558ee5e87) (br 43 (k 5 10 0x4d1c48326c4707f255278da9a15889d5c7e51a5e87) (k 7 15 0x12308a38a3660a9b1716a55a9a4189aa531347d855e4bfa3ea7cc45666a4dabf558d835907571f88351885a26548ee5e8714d167ad879418e24ac6d0e1068712c562669192631d5cc11f8a6470264931d92a419524dc6c3f28d2f4388da1cc15362e4f))))))) (k 5 8 0x1327094b2f0e6b5aac42c4755925146819068f7084493246b854e4c453aac7346d4b17))))))
(br 80 (k 0 0 0x0) (br 102 (br 93 (br 88 (k 5 9 0x23eb944c278ae3b8fe47c1c1332d5bc5145e3e194811cc6f1fc8f49828cd52d4f50aff) (br 85 (k 6 11 0x2063ba5ea7146306061b49d194952e48149a5abf08f428ee204c181c1cb293a9e8b93049949860c2d273865aff) (k 7 15 0x14e41a36891fe8d9c45f95e4e9368103991e8da9d0725a48561505359eaf28abfe3e1c296bfd073488ba466f0de28cbd0725d5e2be06991c213a70c5d2f5791e242478fe831bc4ba4e51204194e24251b41ab689b85fe20455174650da8c9a4890ae579c5135fa4c0dea74ae5ea18832fd028392d0e114a823ca5b3927a1c9554b47944cbc3892e3cae260c1dfe12651a42bf29d073fe36a5))) (k 6 10 0x7f94635a94a7182488ff23ca39ff1b29dc2931028dc549d0489828ac0c77538d2455262047929d3aab)) (k 7 13 0x939ec41e96486f29c9214b539b2961a891b43d272bc6d94961495292ae7a930731dc7d498de24cf65293e55a9c44d238f8911b65a3fc8f49956b111e5c82e65b172ad6512d8baea4864e9347d7e23e8ba4e9342d5e11e6f18cbd2ad4e2aa92ca490de45b4979097e51d94214fe25d7e47ac5febb08f46d264f95646d620c6398ca34bfd76b3))))))))))))
  · exact (br 107
(br 146
(br 96 (k 7 15 0xd91b2283791ff9116549269c24547b4d065be8f2a68ea524949aaa4d046ae449a54cd55dce11556d1ecf4356b21068ab69222dcd55b5951045893e9396e40daa6cd641870b2bd4e6cd145a2ed4730d45181a39864116291364da564995b47b2d0e136499beb2a3a9aa7d26640e522bd071049b25a94996164a62a8d24e99a8a7fa6e40e531d) (br 106 (k 4 6 0x4cd0b29cab28298902bb176bf) (br 108 (k 5 10 0xcaa3274bf2a4ab2aa9684ea3d7eb14ccaf25ac08da23c812ad2958952bb) (k 7 15 0x1c45f976410e25f9858126694a3b311569125a4a4a9276062764e2755e6f8aba068d5543ba06652a655a632d5d89d4a49493ab769896e143fe1684a3a81a2a94caca4ad2499696860607b2def22cec57132a765b65b3d26d862bc9d2ac9ea8f533fc5b8f69dca57eb113b2356257894ac57ee1))))
(br 152
(br 102 (k 5 10 0x8745d3ab7122ab2944e94aaf2241e4915ba9c10a8155aa66a912bb) (k 7 15 0x8e8ab15694a8cdf5293abb06dd4cff839563d8ff2ad534a5763fcbb6989d2acbb13a84a4e87b4cff6fa6eb10855252d45c8ba0576d510342576b688baed1a4b54e94a3a1ec8ea5b532be43e2eff25f294dd6220ab1709655151d20a32ac53a26eb14a4a752854b029355d494b5aab72526c93aa684793a7fa6eb14a4a55b93d22ebb4a5aac3))
(br 164
(br 102 (k 4 9 0x545454b6668a9c484a1e8ad045d94e8ab0491) (br 96 (k 6 11 0x4bd2740d1320689cf54d24693a0653c8f87a9b2d0bba9a9a54547535fea2a6f1d02d29f3747b6a39896a6c772fdb57fc5496a3a3851da690f97ca4859fe83a26d5) (br 106 (k 3 4 0x42c85adcbf282bb) (k 6 15 0x252479c4911be13247aac2d90aff4a5764a5376985dd4c23ca534e7a95937370935d90a48bfca6ca56e252b761ac4588b15b986e11be478515a494c156e61969425769d1412150728ca55d986d9))))
(br 182
(br 170 (k 7 14 0x365152c46a8a8c2cd92c49ba1315959152c75242c6fa13152c497b669e29b373fcab355362c4d98397f9113950513485095d8bb384c3356164b5624b5b2242ff18232a9f378a9c44b582c4aea6aa9b79) (k 7 13 0x171505212c4968d2578d5819b23fcd53b8c135536364d5304cd838e11332126ec1364124aa4c8a24e902b114e44535754e52d589324e8991e49166847ac4c36c86ca5b531b34513632cdd826a96415eb74c8996faeaa69214552d609ab79))
(br 188
(br 158 (k 6 14 0x10a96a9ab737c94b04d5048903895b8b7ba8b742858add32a68bf274a9335be54d4d60848cb5296ae4455d826ac4ca6a5a22a90a5b5760844eaec105ed66f9ab37) (k 5 15 0x16e6f98242dab2d5f425a9da569bc554144d054a582709626cd342ae2aa2a8284a42cd))
(br 194
(br 158 (br 68 (k 3 5 0xbb2c4bf30cd5) (br 44 (k 7 13 0x354d92a2a08d932f64357b29b1626c8c14b4d93289d364d51aac13360e6c47d505095fd6c5b982305be4ee5e6aed4609ab131626c9aa698d96199a4dcdcd0b12aca42a096270ea41e52d609aa1e52dd88d5a08c1354b14ca1391) (k 7 12 0xb12a6c12dcd514e3f9768a8c16c96284d6c979826ac4c609a65596e3554d618d5948ea8a85bc25626ccdc55c9a244995784d818d555caf40cd2426ca3065a305b23546696270a3a990d553a528a8ea6c9f49c99a6cc248391))) (k 6 9 0x96aed1525a57a9c4ca12b13644e4c1968d92345dbe921a6896d45654559b9120a46a9a9691566ea4468bf4559a89))
(br 200
(br 158 (k 7 14 0x1528f1eca313adf1c2488af13a9bc0c84953651ff574b5622c4a752adc4b56ed511d2070958ae26c94a6a8b1265024268229642bb146a6848ac49d384a95b881385aac3112a09153554140ae250d3941c5da648990922cd2425dce1565632071d21681a991d25a819b285904a6ad66fa6e6e42daac1) (k 6 11 0x1aa4e499589811f6a248a42355832d0a7365825f9aa455414a51b7d11558a82609ab4d11290a9aa0a129c9372ae2acd))
(br 206
(br 56 (k 5 9 0xa89b26096290cb4959365f8b15c51b7d1826ad348aa8a9ca122de42cd) (br 68 (k 5 10 0x37c3691a589524e94abb35440a4248b342a4a5519aac3) (br 32 (k 7 15 0x2fc8aa42bb2c4d91b23657e2c60f5b22a94a16589b3970d596a4240cd92429bb98d925a90a6f5236490a6f2e60656a712951582519be979aa699766696e5c494ddc852524cac509ad92f304d5898abb056b1826cd34a334cdf3552f2063495eb73366f3d) (k 6 8 0x204b11948aa166c963371c2588b183d6d130a5b4a52709293858910b39608b1386e2304b1336433d))))
(br 158 (br 68 (k 4 8 0xdf0df44c9958aecd524248b34519aac3) (br 44 (br 236 (k 6 12 0x15959575504609aa9b1266c9944a60a9686cd44e16a5a162529bea835b20aa0939304d55f8d54e5754d97519a8edf55932ed43c9595d4cb13) (k 7 13 0x3546c9946096faf1a65bd9c5b9a6708e1b98e1d7a3c6c882696cf432cabab4a3672e9b1826a9412092d364cba919a609aa2c49d364cd28ac13557e5454d5649ddd589364969b3433286aaed0b2749689ab13660f5b0b196a766c8c13557e56551594a0dd5a54d884ab2e148541d4ed45190a4c9826a92132c4c609c290a82a2a9aa8ab24846a9049bc69391215048357536cb37)) (br 32 (k 7 15 0x94aa6a2b0442b54d32eccd206b7162529826a9a6304d56195722b032bd6e5cc8151d9a2c4af1626aadc6aa52c1102a3b37b35b19a9792921553515826ac4c5b8d54ed2d40cd32accd2dcaf5394d8a8ea55d4d4bcd330d39588b4ce54d4bdb337) (k 6 15 0x478cac114481484e12c42c571506ca3490a908b150606485b29da5bb52ee48d29a0909708c1336421aac1b891d275635b1623064313085454d9609626a9a65356b355396199b37)))) (k 7 13 0xa9364d51b28d1b54d145485832d2ca8aa42cd2c44571a2c4d5a69b20afbea9d0b364fa1b2c12c65a25abb454a766904589b28a86ca2b714e4a2d44b14865a30469214d92a499162a0a2a8d356fa3569a545471530b29d8d2426126f15669c496afaa6840aedaa35586205152eca92fd9a89))))))))))
(br 95
(br 140
(br 138 (k 4 8 0x19ab711e409b694b043059a69c6c60b7d25) (k 7 15 0x2da4699a96b5449a05532ca96c6c9d25e519be4093b24d8f595494b5aa55840b54a4b24a94ecf436ccd3260e9796e625751c2c1184754bcdf5f51e4b6364e844a5cc11264d96e53a5acd19a60a8c1c4f2309029d6ac7c2dd1b495a66d89329d821133d282a8a629d1832d6aca424d362349366849902d54395e28651a0f174bc6aa4c205aa94a1d4a26289b54d34f8d549556bb))
(br 146
(br 108
(br 150 (k 4 8 0xa915c245aabeade57c1c8f95283c6d15) (br 78 (k 4 7 0x4d9a6912f244a04712a46496ab1) (br 62 (k 4 7 0x6545994e51b54548e1484c15a9937d1933d) (br 158 (k 4 11 0x354a09742fab6ce5451e59170a42848f46d) (br 84 (k 0 0 0x0) (br 46 (k 4 5 0x20e51ad5412125164ec9) (br 190 (k 3 4 0x23655a9ab1) (k 6 15 0xc92d4e11c34924e70e4489063487a0aaab4b55294f832b554e5595e30475535620cf4d4a48f5a9b45a9923d))))))))
(br 138 (k 4 7 0xc109d48ab284b2484b7cd3) (br 148 (k 5 8 0x112549034ecaf58b4cdb2969fa3681976c129a3e93a9ea2ed5) (br 143 (k 6 11 0x236b12a4810a36653a2eea62ed2149dfe5357d2128d1f636c91c27f8e18db04a99538db7c44d2da99fedb131424ff4ed894d88daf97150531304538f69193848a746129c935b8539fc6d245c2d5) (k 7 14 0x424ff2bca0a42708bb608bb2ad52292c92a53a54c811be61992a9a74ab22683a5b7d3fd633d1624e9762ec46c9ab1274a99fe8dee44fd1b58e75264251bc79572c49d2ef0246c2c636a99fe6aa4c9d126bba48bb384a92d4d2107a293ab79fea72c676354b116307182589be61c6e5b47)))))
(br 152
(br 106 (br 108 (k 6 15 0x5d892711569112d2454e1372d0a5413253e559b4438b23d176599465d1f44f956709468d10f47d1796992184c9424e11e839a7ce126cab28d1b4d0ab8ba1e89cf49d) (br 148 (k 3 5 0x8fa934d4ed3d) (k 7 15 0xa3a1287a369da921478b96d0f46e5a4f4e128c8149a9c28d224b90226d5f49c8d448a33b8c32ccc229cb328c773a8d216e3894541414774e85ba8c4d93a5b9665b3f8a34987f70c7c28c7f8f8ee498611453d274813486d55c7f3883fc7d4924d92bb))) (br 111 (k 5 9 0xee3492657a7441e429691f9f85bc7d2381d4c53976ab1774523f1b) (br 91 (k 6 13 0x1530a5818d23fa5a146c9385273d13a40c97a98a6a747d2355513acd8d9fe46ca73fdc26dc7c4785b1dd3a385fe8dac425f031a421d62409c293699b729) (br 131 (k 6 13 0x46e3ea38ff54d3b9eb2434aa4b52c4af3845397613a8da4caf58b4c57956cd15e272d8cb54d7f93948ea629a3ea5b652a71f8d8b54f68a1c53ad9) (k 7 15 0x11751cff43c6d8aa924cd2753d476ea13a9ea3b75338db324cd1926d99e9a4f505554a2dd451a0a9d1934d474ba335292745494a47d9266a3ce228d1f334f72f1b28f86c9c269bfd452ad4739010e8ba3c675ad34a6aca5a9536d1f443a74a4cb48ba8db225ac7b64c9334a38f94d1f49d476531b)))))
(br 158
(br 106 (k 6 13 0x11347c6caca8f889a8ab26668327093a9cab83a0a818d941e2e91917415763fd278fcb489a1e60b2221e912968270ca444ccd608cd566a245d1f525c339) (br 96 (k 6 12 0x933649fb846cb6cc912624caf3f8af3856207a96ac6fa2bdb25da3c3351e650f65d8cd324b7386a6810c927ce64089f5d8c96cd142c5b2525c329) (br 111 (k 6 11 0x2bc2431d2bce1334c939d4c24482c2562669929d1622c4e1486721a939626ea32505a6aac649525d93b45) (br 131 (k 6 12 0x34c9d09d134696d956a93840cabe8ba47bfd532756254b6428dfe55aa6c90ff539565d89751d3acd) (k 7 12 0x4b51725aff51d0f162384db324ba476ea1b66499a70a3ce224d1f28cf72f25a2c5413847b1c2b4a82715d65f57070ac4cd3265f4d0d9589c227cc91924f956549b35113e649568119321385473909722c9493a7fb4d623c88f8d296b6d5270850502548f247a74489c2a76684594693594a99fec4ad69ca5f1f11eb5d2592b7)))))
(br 182
(br 164 (k 7 14 0x2ac304df4b6367faa63555353d1c42562a0a7437c8f3256247582bb0708ea66c6cd52767235491a089d54cff8e8a8b34a52c48718e5a3260b1f127a6aca46c70d35659ca8aa08609571b15f0743e5a4253b5152d44e0ad91b237c8f2dd6248b422c702a888f23a91a5aff46d8315) (k 7 14 0x6aafa7fa371f2caa8aec8dc5460a5ad92c425ab133672454cd4b5821628dba9155069a1b3394b5aa591518f926545095d8ff30ce1425b2425628ae444852d6caca588c18aea4b8aa290a9a82a12544d946e723668a304b737d5346e2a2a2308ff1f2ee827128a277154b582ba85d9b32d505096a89dc569b79))
(br 188
(k 7 12 0x13b60aea38c55454a5210e194d3423e912058123f516a982564609b6ff4ee9a57cb42ed1f684af96a8aa0a1290b34648c232562c0a824151d335c2244e15183fda6b12d4cd384c95b88fc7545415414b5156f90950447d3f48cb5296a8cd0ea31cb4535c26aca58349)
(br 194
(k 7 15 0x11f4a51525abb2c4d91292c69ac68fa30e5a4e51566a139122a454fa9699ba91652c5291622d0f45da6a2a23515be890a528adf4fa4ed4596915669642d546515be6aa24588d93248ea52b1504e12eaea2c4d938541334c9a68a6a124ea3ab123a66b867219b0929b294e5aa2534d5047d3348fa531d45449d456d99a6fcb58349)
(br 200
(k 7 15 0xa88bac6a9a90a528aa82354faff08fcb44d5f72aa08d53eb0c20f519ca8e5062acd0cd9096294b843852166c24a890f1a68e8f8b12ec9396f1f1826ab646ad44ab968a8c74e182871186939fe2d5698e94ab11b2c19ca8241446ce29cc761237c589226ca826099b1b274a69465ba825355fa1a469cbfcab8a92f16a70adc70c6c8d9c282b565349)
(br 206
(br 164 (k 7 14 0x1b29486c975895d4498a92945449d0aa29114a3c9b261252a893a6a915415925c5b2275154a4d91bfa1489c469992478d923e0e13ad33256e2775346cab275beb12366c9aaa28939d54d968669962a36cd594b0493aa29caeab2a8a1b34d5d56551612828fa304b58e9395159ae1) (k 6 11 0x25b1f4a515182bb2c4d9121456fa153512c5714865a3869a185454b5472a290c559a7112d6c962b293b56e5256d098a8cd89ea447d092d5462ad456f92d3360e4a5aa89))
(br 212 (k 6 9 0x12d5246d982525aa4eca413a8ed2652b1129a6b1a6354daa890df4fa305212a65a4eb643e8af66a5a1c5411fea9a36daa52c14e69315) (br 218 (k 6 12 0x1c46a91b7d24260cb49ca1290a2acd2fa66a244e87d5049d416fa0baacac4911c541122d515ec19692d42460c559a1c4b13844b68e5d8ff8fa528ab0451b6211eb11a479384c15aa8a8ace63b49) (br 164 (br 102 (k 5 11 0x51d132d475151928ad44454f3410e2a89845d88da94c91962ac10c18aa4484a72e1) (br 142 (k 5 8 0x294c913964d44c688fe557d9c95f49d435c69ab123e8a992515bec123e94b1246d82e1) (br 150 (k 5 10 0x8d9b636c8f366525586cc6d1f40dab271a6365516abfc5b94624471545aac31b345) (k 7 15 0xa2ca515055aa6b1c08d223655aa6b1365c21c4912729da4e55ac43663648ad61247d2b82a822444796eb150446f02acb062a2822ea44506368999555565635c187a7ee11a6534d1f4849624a464c545a963091a69a9d1c294ab21b2e1302349c329a6aca4a68aa09394bd2b4a51f5360b7d)))) (k 7 13 0x9cafaa6a5b1f4a48d9fe94c546095264aecb13646a94130494b869a22a909aa8dbe8d54e4c13e94d304d59691f454bb6696435652a8a2a65509588e1185096c8d21b234a2a8d1769a1ab7d3e8ff1ab3b53c949b34596890a7296c7c84a42bb1718da5b15669c4324d54a4e1a6894a34d5176fa534d59691f25b474559a89)))))))))))))
(br 89
(br 111 (k 7 15 0x11d9690a81ac4a747c7095e41dfe4da4c29d2629d1f4554a29d1555b347f88527a8ca9d1547c7f2064990a9d66adc53a664de3e2462a3fd3710ab151493608c15bb6cb5048a1492c0d6236c632dd4e23645a0642ac49d464cd8ab4c6094a66849b853a14b2d424932154e0a7498de97b842327f274a77094a4dadc992c6a7a7693936c18fb544d94a288ff2bd822bda6bb) (br 93 (k 7 13 0x354c13649d049a16d546d0e1368494ad52753f0713e9711f3250e8394a66a16a708727c6923e3e5189ea1d4d4294118471424424e32513a4b55264cc5aa494c96086916c3fa15a621c8d24ca566bfc36532529826693aaf) (br 97 (br 135 (k 6 11 0x5c55f21c669934d12d32a5223d75515299ea32c126473262a296d96a1694941152a8cc5295367a2175764e32d5162949b31b) (k 7 15 0x398b7271fd1b21c972364251b6cb5423c6c90a7316c1591e9793a06293274663623d1b0e681a371f9ba9c53e3e1254f5194ae3e3550a4a48749c9cfe4a4b113a9489e9fdab1f81824a7f6ac7d294550b2c52e136a796c97085c7e4e42b525352581b2e8da56a79fe6eb712755c8f4dd8242932af1821bc634a50a3549b2d9262dc85b552e39866c7d152c5298d95eff)) (br 105 (br 127 (k 5 10 0x15e42c2c90c549d092a1d3d57c992750a2da76b1) (br 131 (k 5 12 0xa725c7f1476ca1c478ff3311b43ac49d10e4e9ec49db24e962db0fe58adc6c90b0b11e3793aaf) (k 7 15 0x2c49d1a5032364e8d925b3165c4bd0b4796e929ab3d0992dcd55e67a1d4ac8da251953c9c3650b1fc9d4794d5b94614e58adca3276ae14d4b5b24ecc5516a853a7cb78dc3c112539cd3251897a94db4793aaf))) (k 6 12 0x2751e3d90b2f1532763e85c1c2be4e4b9578788f8391f4a51511ab6ac493555fec115e4bad466adc388c2c0a62a08f23fd8216c85274a75bb5423c878786a91e7f28e0e10a7f23c877f92728d4ec9)))))
(br 83
(br 105
(br 91 (br 129 (br 97 (k 3 4 0x4fc9c4fc5d0f) (k 6 15 0x8ca1d6349c70a6e3290252cf464d447094b2923684902529c2b145423e4e3b22a16d0ec5aee9390c329274e91e8b10e3e99a9314abb)) (k 6 12 0x13141d3d464549324e9c26696249c99a6edf1026aa366f2169ec3cef571aa46d2910e9d354ef4929416b2748a8a4663a2a5863e99a4654b2d23aa2a627083b9be87848fa21e8f6688f17c9f1dd8693)) (k 7 15 0x4ec2e93ad940c75234930db27d0b6f870a4c9f47946b52bc24c714ddbe40a3694932b125c8520641cdf4dc6da3c9d57b341fc8f2bcdf57d5325e4295f17438af2161621c17215091176a9329b29442b7d3ebb1461fa36286d546ca33f8a32fb1e1fd1bb79570b19291b214b1564a598b66be4f86ad5d430fc9f2924fa331b2364fa648da328f9395e25a84a569491224ca1cb5299e8938cb546cc6e1ec3))
(br 109
(k 6 11 0x8f1bc7f93ac92ac3fdbe47ac4244ff6f946b51311453a5591eb725d2911a2688d6c92618ca35b9564bb545196f40e3e578991134650b3fcfed5939192aea3c0d3728d6ec3)
(br 111
(br 106 (k 6 13 0x1659da3e26cf493274998c64594626d26b7061384915bb3497192ab09b326661ed1f2147715ce626c7731863458529fe5b49b04a294a84885425febb) (br 102 (k 5 12 0x4124519121245318d8937f93a8cadc971c24c92264aac5b9324d846ce69b49a32c11265292eaf) (br 93 (k 3 5 0x409cca52bcc9) (br 91 (k 5 7 0x1331ac8b0b6ab9166340c931468f89b5150981926c9) (br 90 (k 4 7 0x1ec93464709229f10e11ab130536489fec9) (br 87 (k 2 3 0x7fa4c97) (k 6 15 0x5153e732055346d364b51f21616215fe4589b494774644f91e3ccf45132526c1274475fe49840d4d1b4dcff64ac48c926ab)))))))
(br 91
(k 7 13 0x26ca510a558a52648d14461605713cb3466b0423a66ccd5328e3eaba06c921e9693a1768796d82388a31dd2224d021fca325aacc3cde2ec5b49d1b43c5da368793447cff519767723e9ba1f0324d9226c4dd2b908d59e87726e6232693654645da064713a7f9761fd49939158dce59a1dc8fa3295a6e4e62f0325658a530f28dc2c3)
(br 87 (k 5 7 0x8d6ca64c12ae5181fb04a3378abb048f4bb0cb5) (br 97 (br 135 (k 6 11 0x13632aae11f7b1749f50e7a8cb0493a12c2a52958cd2752d515094a5125454d50c93932a1cb5299e91f21420742bfa864ccb4938cb544493654a8e94a3e4a6331b) (br 127 (k 6 15 0x9ca8c9714647aed2750c28693cb45d0b67d5349d6c99254c6c3069246d179695584b548d92e5da4e4291e4b5ab310bb13248b349cb24366734d5190b44dab3d11b8f91f4f65a4990b25) (br 139 (br 141 (k 4 11 0x10a49a064dd349d4b51d55492db531) (k 7 15 0x10327aa1aae3669aaaa32a314625a8fa073d5cd2b47afea1832a3d45ab957bca32c11464785b1ccbb25d0302667a95dbd1e55a8b272a5b249dc325102529924db2e20b3f4b8e627f5750c8f5d84cd1c810a96cb254631a2c90a4d9fc4f27c6ca3242a3e4ed5)) (br 155 (k 6 10 0x264d546d5f4fc9f23cab903929ab3d25331236928a340c54a4f1bc293f2d6abc9c8f1cd0328e7b1f) (k 7 12 0xd55bd2951d8d032331b06fb78d52763e3049907f434f925127430e6818ff5b4788f5aca0c7c8fdde372711e1dce62d976a18d927298a331f8d91b51d7c46cfe2367faf8d92149340d1e4944b9469ca12d52755346e3f572ae8192b4663640d452752909f8ca1689b543b91295b2e8cc6e4f4727aab93d9c884b548f4a69298a4a146abb56328d885dac3567b4d4e46aa8b252b3432928cc6e4f3f))))) (k 7 13 0x11f1e5fe3fe9242a06992ac8f8612d8a247ce23b90a21c8d54896a4a9ea92ff294854c85d0f4972748d40b5433442bfc5125daac1087ab847c4d5310c6303f7fa8e3e81b241fc98b0699c9ca97fa124687f0e44c98c71132a92350e0c19ea632724e96a12a19fc8d528735ad1f0c1318e689946ff21d36d9)))))))
(br 97
(k 7 13 0x369e5aa32aecb50f68da6e2eefe46edea78a38f91b4f90f171830f0b647e4e3548e34e6e8b85b22f1f1aa60b644ea152e28cde1d46146cb11a68d9467f3b9562ecb52ad3eff23ea1824e3e8a96cb18d86ac7d0f21e9d0deb1818b14b881a7546305312048b89e7fb243563e93b3576b7)
(br 105
(k 6 14 0x3fc9f28db24ea52b529440c936f93e3fc9f127a3aa2df5aac4af25c3550e1257fa1c9383a4e25a6a90aff8b8ee4b48513fa9a4c776f8b14b95e0999390eff57d172bd3ebb10724d76cd)
(br 109
(k 6 13 0x25ca315e1be4f95eb13666e24cd9a290f2bc979491f43d1329b154a51d11d58c95fec10af4e82b8ca40ac582b70ff27458a04ab6f8b12ad3e1c50ec909f28d8221d9a5596ed5)
(br 91 (k 7 12 0x248222693a46a042f93e2751d8fa2e117b78ce93c7d497fb24266a2c9cff6ab04af13215f4098c408c2872663e8b89e57b342053a588b11c5261fe9eac47fa4d82204ff2757610a81a744ea4c2750260aedaa1ec8ca7a9d0658d9aa21d3b1f1024ec5430a324ec2d9adf) (br 87 (k 4 10 0x11a993340818386e339fe93608935a976df) (br 85 (k 3 7 0x106928192658b24d5) (br 81 (k 3 3 0x12eff176df) (br 93 (br 102 (k 3 4 0x8d0d583a1c93) (br 108 (k 5 9 0x1275153e9192685c1c9714d83ada1c4853550e1354d3f92e354859894d3567aff) (k 6 15 0x10b54cff1be7f92e13e4b9fe790f2b49c5092a682c08849c6a24b48d4f49d2a662214491e4428f33d1749d2350225c4b89392bfd82d509f42e0e8b94757c9f42dbe2928516a3fc7dfec9))) (k 4 6 0x7f99240d22b10ff85ad4d5)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 87 = 0 := hmem (87, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, false), (86, false), (80, false), (92, false), (74, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 75 = 0 := hmem (75, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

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
    ClosedState 115 238 (0x800010040020000000000000000000000000, 0x2092ffa4000000000000000000000000000) ∧
    ClosedState 115 238 (0x30040004000000000000000000000000, 0x10ffa4020000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 111
(br 92
(br 93 (k 6 13 0x45c418f643afc85a36b528450d33475318b943a387f978a52bca1918f685b2445e464756a50a6450d338b9328aa3685a3242d42e1) (br 63 (br 109 (k 5 11 0x16647946c353c2397e1bd1c4591e59946509937759c26d7e8719cc7) (k 7 14 0x12340ca34b9065a88b26cde318f699085cb51948c3ea8d2e5a97e8712e0ce6b9be463d8972fd0e25a9748d0f20e16bd27a90851a5d2187881a5e6e48459a5e3212a4394659a5e46137b3b069510eb3b06a327698c856a2553725d8313c6b59c4bc850612bab95a55d464795c47d1ca391c95a069708148d2a4b936875fb0c204752f53b48d0b2163798c87518a35a8c32668742d36c9)) (br 68 (br 100 (k 5 10 0x14d15e5190e4bcec33d3c4d951664e230b4240a4ab0c744b92a52a365a85d4753731) (k 7 15 0x7edf4519944c97a21d866dc64619b631d1791d546d8c745e474b1b645a2e4d9ae278ce6395f3718628cc791cb48586da2c8f2cc9b37c3c26d0e5185721d862a57a22e61a8d4abf04aa042452a909bd864386f2cca95e8618de712166195443b85329711725d863d91926d0e7e890bf5755289b47532b5)) (k 7 13 0x4ad192463dc3c5195ebf17aa129a42a4ac91424ed6a87815496991ec6f4b99248d1943cb5324ea35c972190f3249726864a5c6d9930f48c3365a848d731e1e752b864cf56127a9699b191949198e879d4c30b))))
(br 99
(br 109 (br 86 (k 1 1 0x131) (k 5 15 0x9308da96e154d2350d422954b54d431fc914d94ebf4ccc120c4953150d36529194963a85ad4a3)) (br 112 (br 96 (k 3 4 0x2f51721ca5) (br 94 (k 5 13 0xa9a4d334bd0b08da76bf59d4b1ad2643a1697a8453aec224a75f83ca4d0b4bc875092ea5) (br 102 (k 4 9 0x9dab6b5a66a9a1697a9cb3) (br 80 (k 6 15 0x14b48d6b29a9eced530969dc5d7e539661e4bb294bf29e0a2fd6b45ca735a4d2f27a97c2c45d26198e687) (k 4 8 0x29cbb0a72457e5d89b3d2345f91a89))))) (k 7 13 0x246630a11d481848ad2059b0b1425d96a518891fd328717a7b29e8e99a8d16a8499a13d0f2911f5312623ec15ae84a843e97ea70998e942b55ea4c24c413c8919e52d16c3d1235c48788a34b54484d8b23aa4cbb24427b234edfaa8a266226a4edfa4d8bf46a4c46a1c91a129dc2d4221c571770b25c82a9d5aa5)))
(br 141
(br 152 (k 5 7 0x4652d187872ee97aa6972eea721f671b667a5f37) (br 102 (k 5 9 0x4d94e9ad24222bd36d4e4dca759c6443c832fc9749a6e21d3725d1236d4ead) (br 132 (k 4 7 0xda5ea8494af28aaaaad21e9bd2525) (k 7 15 0xc933c2c74733c8e17eb1d1cae26c99324bd2a52e232b52324dafcc92f50e2325e9669717e6497ac4a1687a7b0c0da5ea84950494997644a16ad9da9499a1e5b54d20a90d959d273850c6a67051b70f9aa4379225295682cac2c16829cab52a4d5391852d22529a482fd294fe8ebb92e9bab42253f56966a12ecbd8ca4ae1))))
(br 148
(br 146
(k 5 8 0x6dc8d412344251d709b6bf26ea0a46bd3048ba16b5)
(br 140 (k 7 13 0x57586679b73128ea1c748593d51d0b61d8ce119a53d3142cdbae8cd36e3a5c4e14c67b3f2baba9319e91d19b3158e074b059ced4b4ad861c33b30d268599e6dc3c6b8b58e8c166887ab4bd70cb45699e30d6a2457afd) (br 152 (k 7 14 0x52aa4476f6a88fe276a5145fa89384910e152b34555055058954853c3d17505c2414bf48dfabd07d135fa9aad40b544a94cf7ea6a7099a0b57ea24e15e9641b6418f30f48c9745d09aa8791fc9b2a4818296a38682ad23a33dfa7092208187a968ba1355081ab94f055055a5ed3f544e13f57a71) (br 86 (br 164 (k 5 9 0x27ab39b70f52d3f3f45f9c2669af0315138a8305) (br 158 (k 4 5 0x84a5c8ba06bf12290a830f21305) (br 188 (k 5 9 0x908fdb491b0f10260c15412d436dc2b0a828185fb84915c61296a4355) (br 194 (k 5 9 0x2765d4af26612712a228922d09c29096470922b8a42891035f8db8785ec25818296b61) (k 7 15 0x244e148470a9e2bb0f9d97520caf266127114a2aa12668a217f0970b424892db8a42891175f8266769342ccf36e1e294cd2eabec260a5ad841c30940d394852d38890b84a515e4cc24cde083893260c1433ca6dfa130f2d6c3b51095fa1ea09358296a122e153d634ec2fdc309aaea482a1e21ee12457153ca1a730921e85a0a9cceeab9d))))) (k 6 13 0xaa8c23cb02b09c248a949933448ad487a4628a5a829234b505448a5265413045243cbf4146a5a5234b54141482385413049a2a54117e91922e13345494e5fb04ca4752150491384991c2bd304e33d)))))
(br 155
(br 83
(k 5 7 0xb38a559aa73b4cc2cd539da86cf136465c28e99a54e76db)
(br 63
(k 6 10 0x48566a9ace4d49ad8d8327b47819532ce860de88acd6740e66c312e478a32d58630d162f48f27a47b0d672317a408a322d32648f72f)
(br 103 (k 6 11 0x1cca5a869aa76c31214567699abc2a55e7ea6a8c9356188123d373116a2bd925e9831d097569524794259b8440a768899309) (br 68 (br 109 (k 4 6 0xaf4ec8ea621ccc3708a39d95c27) (br 97 (k 5 11 0x276a1a2e139ae4b9c45a97a56c646b87520d2e578a340aa4479024b9ae9b10f549325e95ae1) (br 61 (br 107 (k 1 1 0x9b) (br 51 (k 2 2 0x4ed23) (k 5 15 0x20aa513ca11ac992d4c9579064597e4795c234c9578e64d91e37))) (k 6 15 0x1665ad0d030d72054a23d7a64c8c5693d4c4a9116ad2d54a2d53225c8f5e99211e4da94c92f43623c9b138734ec9b35c7e27a508a356a9499324bd258ad2d499324c717)))) (k 5 9 0x15e5eb85351c46515e5f936519925ec64b0a8525)))))
(br 71
(br 183 (br 83 (k 0 0 0x0) (k 6 15 0x48cbf0af9185dc8d835dd0e2bdb6384fd1fd8685d5c2ee46bb9b78759c4730eb399c3f8f685a5c30d8b5ddc22249398a1317)) (br 190 (k 5 8 0x4cc8ea133d25484c944f48970a12a111943dc2294e1619198e93d668a14961361) (br 197 (k 6 10 0x96a9691cf499a7a89212a1246a5cc44269691c9425cbb33cb5a5898a84bf2d6824ce324251d4c52182a1f61) (br 204 (k 6 8 0x84cf484a2484c944255570a844b97eaa8e136e46a0a97311258e91d61925708bd496122f66236d9b61) (br 211 (k 6 12 0x59b074b306a5a8287cac61a2f0342d3333626caf30e965f88e17ee130c92c7488cc54fa39232feee2128ea1d772bcc351c47ab8a14752519f318b94f53) (br 218 (k 6 15 0x9f9216ad3f5ed7e4ff36a5d1c524a14968f976dccd97e33c93a5d9c52d9e9727a50a6292c5ca720a38482c767a256624c4cd386329290920a87b854361) (k 7 13 0x10b45c959139b1554b5123f9265dafc454fd4253f4ceee545034fe8e2128928531496ae495094c62f2314970a4a8e91784957336634b14340d7e6493d4c525a088bc0d438c8a9cf5214c60a36c98d1d1713661b3c59a86bba5a66415198597742ca787d84c78cfc1aeeb59775ac97619094c62e53e1648cbf19e976dc679862392f6710e48cbfbb9865788e33d2f5727a92b028ea631729ea7c3)))))))
(br 64
(br 183 (k 6 10 0x4bc81a1c35d679da669321e64c2d1714edb17e87b0cb28c24b51248cbf568bf25c8bc8d4b98884a66c93864b53) (br 190 (k 5 8 0x242a0aa2ad2852520a9089547519b290f4650544919a88c361) (br 197 (k 6 11 0x5044192e5a97e64a46a5a833124696931a0c94a0a7252d8743d41988b55a50f505395686d99331474e18c8c95064b61) (br 204 (k 6 12 0x26a84a835529691a5aa0c945492a489555054b5699a5acc41c31943d5a4c90f465521194e5c23eab525608c34c51d5a8c31514d6331d425925355d236822b59b61) (br 211 (k 7 11 0x17968496d946122496acaceaa244b0abcab42fe0a2feaaa0a46a5cc426cbf212adc68a129c75d08c244941bcc94294b598935504a0a6b052d55a1fb314853511b41508d715a5a8da64cc461c74aaa3a98b86325554b5064b61) (br 218 (k 6 9 0x5496b312aaa121290a5ab2aa2ad09a3a8c3250ca3e96d468a9384a57e9254648dae9414248494a4d272a0d949ca335156854c65258e8ad4c59b61) (br 225 (k 7 11 0x5e47d685651848922e53af2b2912ad111b6af64151770a6a52dfb310adc68c244923506f32529aceaba8e99a25519494ea464c249555625212128ea4a9ce851261ca5a678323b2b21ea75b48cd071a2670f3254b19b414147ec66cb61) (k 7 14 0x50934679f5a125b6518496a2482a42a8a12546824270a20a85c8509bcab416d4f25e0a6497e414fd968e14d4fd91a8235ccda5cc42fc84ab71a3092d4494b48d41bcc942d4c961d4b415419898d574c69f48d3f4b55084855729e629ac15411ae539130f2d55a234578c260932265525ac7436e62ad1474bf1ab2b3a44a6ab6a3a98b863230ca5b24b52f3695064b61))))))))
(k 7 13 0x1314ec1c29720d9b36d4341036ec2a152525a0da426d4336d358aa06a89fa38563476fa22a88a6a9f9fa81d56d2bf1c2a799a989ae7e92b4ce2e8e8e1336172d1318b9ae11253b870326a96c2c8bced2e15aaaa631735ca70a5bb94e6ba5f5e14a9ac0d3b36c83cd93b36d7f05))))))))
(br 129
(br 92
(br 93
(k 6 10 0xa13247e87ea4a97a1e2e2bcf69728e8ba4620b8b46d2e4152f509929f10e21d4a10f1710e8b4253ebf07b4190b4b8a35099ad7)
(br 98
(k 6 13 0x2249b2d21788295897449372316e28d2e651328b89922ca34bc64858949169528d2f0f12a2ddb67e97a51a84194414f9465b92a6db24b5)
(br 68 (br 107 (k 5 7 0x22e848db45d1657a0c85a1221c954152d6191697) (k 7 14 0x384c59319b94748d359688b8c8e13f60a9726e1c251a650922d2e43a0c4b91651b2441922264a3a7caba0ac34b9316496a1367e9c2973350f1710620ac3187231c30b4bc3c4f90e4c8fd4759227c7b19c87325065aabc28cbd264c34b95e2d9b64393e8f0636490e5e9172d487528bba2f314745483722ce30953d6326c874f827caf5708b4f9029721c21eae92c5d8619db6bf)) (br 63 (br 95 (k 6 12 0x9b8814bb0c26c9761a1c43cbc1b52e4090e66916489052528290243a5d2a254712449756942b70a146c9b2450eab96edb) (br 90 (k 2 3 0x9babc97) (br 100 (k 4 5 0x979469f0faaf25632a32b7) (br 65 (k 6 10 0xaf18d2f05d9b97753d2e6ba7c57c994a90b0c691a179f8299f668a113305336ce334410bc652b45060a91cae5eb71324dace479195b8cedb) (k 7 13 0x40a6aa3b5e4ce6e87a469f12ab728e48c1f19d6757a6e19d378789f2cc4f22c87119afa4687b6ca36b867479091040b0bc652be96a4687cad195ba848484b0de9e27a5d21d0512ca361937465751052f0fa4c9870506d4752d61a4a848fa955b87b26ec5a7c4f1ac619fa92aea870f640aea951864fa8dae17a82b0dbb59c991860b93eb39f44f93c6b0a94b586a78fa9528e1e97))))) (k 7 15 0x11914257c150f16c508ce4399452a6a6dafcc914f15ce18b8f653d6330d3e27d0e16aad4655e30d0947892a124aa5dae2850543c5b194c92d4ea10e4291e57a0ca1324b510543ca19e850cf50533632329acc25bc2d31)))))
(br 141
(br 112 (k 6 13 0x4d4bb1d52d45682a7a12a12922dd5a8cc144ca6e8d12d97a960ff4122d0930cc55ba5c5098a8c9494660acf) (br 102 (k 5 9 0x16f1919b11dc361d378ca9c53a924796f050c354d2f4496e30c9f4bd4e35976bf) (br 132 (k 6 11 0xa336c52d3e5bcdc25e4aab52b26d6e554974dd4eb51315e9254c69ac929297949958ad94c1430cdb364cf29d6e30d2f36d52a1936bf) (k 7 15 0x4dd4b5d4a4a729b8c96b5619aafd050bf366a6a598b26b496793e5055d97889465b65054b23337364c52f52d16e67ad44b5526297a9725ac961cc4bb93e1929a8b7c7aef3161a6c6085bd4c539b2db1529acbe62a513642d535dd6755d4712e5fa9d874f))))
(br 106
(br 132 (k 5 10 0xa699a952d4bd0fe449415b479456461fd4319eb75f941292e12060a5aab448cc96c5a12450325) (br 112 (k 7 12 0x16d52e5a91a1e66a0aad25a8aa6a4565e3ca0aa12925693748e7248e5295246a08c23e986415394b4245336bc8e9e504611f4c32474fc594f20a9695ac3b1cf412a56a7caf2dd9a33e9682851e9ea09fd432db574ce7b19) (br 102 (k 5 9 0x525191052fea21fcbba09022b54948d3c61a2e546324d519a0db42bea2489235747d6b96f63) (br 107 (br 177 (k 5 9 0x4f4a524443e7a82a974f15b5d129829f44ba3282b0d25) (br 187 (k 4 7 0x186baa8c578d66191256b6c94a5b05) (br 192 (k 4 6 0x2eaa353c56b6c44d2d05) (k 7 15 0x1051525797628cfa8b88161a4a146549027f2ee836d1b652d914f4dbb6a44a508736ca36c542b88bb296825b6c217b6d6660ba91394654229491b889cdb4bb2968221e8cdb6c39f0a350922414db2ee9f950915797a61952529762947d20ac3123172e2b0c96db8b)))) (k 6 11 0x2730b26648b3ca390e7f2ec2072a1c752a08d25c55153d22254ad49519c085a95e56afd7541443a2f4fbb84fa5d4713e8745c2a6a22d4a9408872dd2363b6b0c5d986a5)))))
(br 148
(br 132
(br 130 (k 5 10 0x194e22eb616357d67502bcab4568c6a82ad2f6c33d2f6a5b4a4daa331) (k 6 15 0x56df5a115ab7204a50a1995a884257ae248d555a2b4d92f64a2b4bd17b916867a5553798afc2aabf56838b22d4afe7a52c9b98d04a5a6262a7292c8c1ada356aaa48a829898ab5))
(br 112
(k 6 13 0x36cb3a9e1e3354b36e322bc8f19e476b139aaa9a9ea5a4b519c0d042af3d52e3296c5c9697a0a726c8fb3a5456a3a62dd4bd11e51d3742d4ecd36c629825e95279878a92f4b1a3b3d21d2ec3)
(br 142
(k 6 13 0xb530489132449764fd4b54891668915e8912056a60c648ca9682a1f3d14728f3d8c96a2d6962d60b31132539868b96ac52fa2fed325)
(br 152
(br 64
(k 6 14 0x21e828c35f906ad0fa752144da3433c979fd5a9124a8b9869514e5da5e7ea94415125db341e48d87a32c529a7e94ab5)
(br 43
(br 108 (k 1 1 0xa5) (br 60 (k 4 6 0xbd2d487152cd14e979fa358eaa5) (br 56 (k 3 5 0x7eaa48d294c5) (k 6 15 0x46454c15410429fac345d41494c55496a5108430d17494b5448c45e9647ea4a2099e8c8a52f4b5449842951269))))
(br 36 (k 6 14 0x892ec539761e4e21088234ab43ca5433c7ec648c937412355a913642b57e829063e91a495faa9135288623090520c8d549894bd22cd21e8c91ac515a295fab5) (br 29 (k 5 10 0x26c629b2c32bc6191a8ba5e6786296ac321c8d9a96e6d94a73) (br 22 (k 5 14 0x14a7d14a712545b8f64396a5e94a244952a4b5678c2358ea234874bcdb3f8a52d5b2730e2c5) (br 15 (k 5 10 0x15a52904189646912a5a99a5119a5e984710b745c6b33ca7314e6a91aed9) (k 7 15 0xc596a912948718a5a94a6cb0c4392e5ba8e8ba6caf1ae4d44b96b4761a2e9790e4688bdacc551d7a08d3fab4711e45497a5aa9c5ab64c55b90f20cbf414b56d8a74bcd9529cc314ad294822d4b2348952d4cd288c22f4c538861a5e8b96e6d96a529cd52295b20314a4a8e2335226c89b54a4a15ecf21c9aa2e2d68ec30a9539b262adca0b6c7ea94e611)))))))
(k 7 14 0x48d0f21e8c94b7515a8ca93050e260871204c1d4862d4571184c1ca82fe4a62b0f022d6aecf52525492a92cfa96b38c1684819eb0d2249448b0d3629c8292e5a97ec35293d4145aa0a4b8a55fb0d5e97d8c8c8fa4a90f5698a8b862add47048c3d6e8290e5796b5fb0c96a6e3061e46a9c48a1f5d081b098248de6c6cd)))))
(br 155
(br 132
(br 100 (k 4 7 0x28430ae240c94a8cc4c518a65) (br 145 (k 4 6 0x2fd392ba9ca828acbc5fa5f25) (k 7 15 0x6cab49796ac54945e8762b91e4c57d8289f3c9062f49f5096a5f9bc1e58123c979ccdfa11125395e4b97e5a8bf2d58670a04414bf5485f9fd7a66881284832fc971255a131c69356a494204fa0bc9b42a84b512ead6c8a12d58ab708156af215b4125ea12fd399ea62a5)))
(br 152
(br 64
(k 6 12 0x8c9345b9c28ca6b65544649c2384c9288e12bcfd28e53dec9b4fa245499a6115a5fa323848718cd7449ac325124d97e8c9d4334bf4656e4f88ce0d6733586709fc9799a448cd56a32c5)
(br 71
(k 5 7 0xfd6142d5876115e3358a6c8fe9b0c3448febf15db09fb19)
(br 36 (k 4 7 0xcd22492a6c5baa2bf464fd0e1b0a72929fa73) (br 29 (k 6 10 0x57b0ac50dbb0816d4a9c26d233f8ea5394c1fa95538d63f4b2388febf1fa51cdbb094748cdbcca2457565b09fb19) (br 22 (k 6 13 0x10e6b93666d85cd6a44d8160e98b850bc3f5b2531365299abf1fb1914a2dce130ca5538d63a870cbd473f98a73) (br 15 (k 6 10 0x24a529faad2fc9b4643156e5e905619b636d474bd172bd845e551364c55b97a18479384d9618d9315b7990db5385e5f9366c98a594c53f633b5) (br 8 (k 6 12 0xc34d42454e6c98ab718adb2947e8c516a649fa8916a5b8bec22c2a9364bd324b5294a630254d85a94e4a53f536544b71e535294fd5f9613f63257) (br 218 (k 5 12 0xa92d49515e70a840b0742f27292a6c286c29c9fa92afcd917a66a727ea5ec2b149aaca315fb19) (br 43 (k 6 15 0x5a992508160e9b235ce1334fd6285e4d5534bd4745d13610c321cd7384cd3f6c21fa892dcd9178b7544e13f4a785070ac761aaa729294b414c611563527027ea6c8b8bd6195e66afca5165b09fb19) (k 5 10 0x30d3519abcaa2b28c22fcb526db262adc879254bd1262b6ca5))))))))))
(br 112 (br 177 (k 3 3 0x91de4aba72c3) (br 182 (k 5 8 0x4bcdb20a5562a96a33172337929a9cb0c9ea3341) (k 6 15 0x12f5e49cb0c8cc5c8cd047e9613f5394d49b2252d5092d5e55a5069262a33771495092a5e4a7124812255a629354b63395141a4af28ca7b8b))) (br 107 (br 177 (k 4 9 0xaed1d8357d5348c3368ea9a9c9cb0d25) (br 192 (k 5 9 0xdb30c6da0aa599a6516e6194a1f125b08fd55e323b10f6da968299a572968299a81) (br 197 (k 5 8 0x5251949457517272b8c95419e9c32a3ad3f4a5c2a336d) (k 7 15 0x10527a6190e30e0aa591a52c874156e315b62473d52d7b6d29aabb34206daa1a72aba94495196da0a6689c9fb3d2255528241502ad52519496dba920a5859a1b262adeaaadc82b0c62af4a5b6e7c314c1295b66692d3f55782a9795)))) (k 5 7 0x13559d3d2e2a3d849ac953922ea08ad82a5a505178c8a72a6a3d852f50ec6cd)))))
(br 71
(br 183 (k 6 14 0x1170be0fe62adc673990e4d98748e2f311872fe62af0b721ca745e62c316e5794e8794b48d0f98b8442eae43b0e8b94f4f14b26d2b5b95e9196a21c7f364bb5f94f09) (br 190 (k 5 10 0x18ac32948ca7a62b34466c258702e123262a4a4f51952ca12fd052d6c31d0a12fe7a9298b09) (br 197 (k 6 11 0x176af33c972d6316471717f571194b52398898ef4858e8a170a12b727aa7912a7036d3570a868216ebfa596a4d45ecf5318288bcc5495054316f354ce3257cdb42e1f61) (br 204 (k 6 12 0x6d99a4398657937310e24a9364d5438ca7a62a4b1d232e12babdaeab4a2a99d3ca0a7b0903f56a5ecc5864c54f669194e5c252cb8c650f4163a28466c148ead61361) (br 211 (k 6 11 0x30d7e67c5c5799e871bd2163a989c284adc6195ea7a4747187571194395e61a9c619056689ac6497c150f8e92f26a8bc654141461c3e62415191870f708bf19b052d61361) (br 218 (k 6 11 0x26cc31069ea324dabc84986cf27a8cadca7a32a712e43a2e33ccd5bafc989316193166919708a3a86a4a569ac649ec3d058e866c14bf2d61361) (br 225 (k 6 11 0x25e8713f5fed71717eb729c5f8b729d875714145dc22fd054650f8e89a9b7195054b4150f9886199a812af355ae9e2f466c14bf16e40ad61361) (k 7 13 0x14e2f6b4abed661b3e4672ae1296919573f5438ca9248d8a92c7448e7a12489c28c32bd7e187573f63251d37311059ec2448e2e53a8f4f1172fd864159a0fd5a97ac3334af98852e62a1a669ac6498c145bc3e3a1430523a5ec6461a170f708bd17a6cafc5e99b0516e40ad61361))))))))
(br 89
(k 0 0 0x0)
(br 50
(br 183 (k 5 7 0x414b529cbf095c15ae4652d708a72fcd78499a81) (br 64 (br 190 (k 5 8 0x3659160551314c08d7b687da7a3a2d6127099b61) (br 197 (k 5 8 0x25aa0a133d23a70c64c528284c94465aea78c52d63a2d6127099b61) (br 204 (k 5 8 0x14f474e133541424caada26ac3a78c52d63a4f6127099b61) (k 7 15 0x119b6b02bbb5c208aa3ed3c9e98a5ac745696b0913d4760a8cb84cd16d6ba9e8e9c28499a3b11948d056b8e14756e30c61a5d4e5f99b531416b8c52d63a2b4b5849054e5197099a28292a7ad725a53b84288d71d3349ec26a7c332ab69354f53970a1227d898e99a3350927a62d545f94e6b19a84a16a7b50a1415ae5b94e5f91d0fac0a3ad71925ac2482a32e1336c3a7)))) (k 5 8 0x7f21cb52124655247509519095ab3c8ca5a5aadc5a86f4ba9ca8a822f63a4d99abf)))
(br 183
(k 7 15 0x2d5194148b96f5f16f4b25e26ca53356eb3afc465a7438ae33a96cb88eb393d4656e21d572dd7e25f3158d0930ce1539056b8c3b370520ac929e61ad4379c3191574d5518296a64a335f1ae5bd2c1427f42cd95b87f59d365193e53c3c619b6978d95bafec281)
(br 190
(br 43 (k 5 9 0x13d2d45fa8467c64a0c94c50a19ea329298a5b47d35d1d38509336c281) (br 36 (k 6 11 0x1fccf364a72d4c5062c74c3426a2aaa4a426827096d29e7d20ad716b1d3845fa0acd15a5ac26c281) (br 64 (k 6 15 0xbca12a0cf5551419e963a88c31931484a83251394970226b4f26cfa1ad8926eda415ae232c58e845c7d2fe7a9ca82ad364b53244167aa1849054e5192a5c24d4bf4159b61) (k 5 9 0x4192e2d56e25d7e7f16a4b8c3294bd5fa9c8ca0a5f9095e96acf17ed90fd8ca96c5))))
(br 64
(br 197
(br 176 (k 7 13 0x98b24988fb0514ea1c3d192128e99abf24a8ca824e6ca466a252d0543e7a4658a5124aa0aca466a243e7a29d8a192a91fa9f9f4b5c5c4d99abf4f80c325523f4fa21d7e5adb78b9412628cd9487cf464a32c528f5c82a324657e55cd7a58d7879ac8491d87a0a6491d38632852be42d5f87a3389) (k 6 11 0x98ad2a0ab4c514b98a12a0cf47ea87194942a5179197eaf93196ad250e33892629298a5699e53a142fd0e67aae6b94e6b))
(br 204
(k 7 15 0xa8cc4c514262c64a8a12a0cf5251c28cb0252d335766284a8355262505094c6abd716d4d53d53662b4a12a8e24578ceab8a119d57438fe5f9ae2fd4e6b26262a7a8c8829bd5f52d5a85125c088cd3c9bb68a1254b53146296ac3186629f450a1c9b9893126260c1423663410c5988aab6c65ae32495414993049eb14b58e82a682a1254992b456c14b5326124153547509465397093d474bf4159b61)
(br 211
(k 7 14 0x282ad314b4a82a898b19282a8cf498a132527a52e6292a138926242713d717e30e2e3859e6b861afd4e6b1414b51950a0a469928512a466ca2d4a93a8c249512262ad466a23258a41466a3b0f9e85ba6c8babc338fa2ed7e8735c6497ec34f8a966c82c5cbf50d2f1253a8c2495126291d9e947ae21c7d10f312971d384cd232d73595f2629aa7b0f467124f5254c54b5051942484b250b61)
(br 218
(k 7 14 0x20c6bc3c61afc4259f4b07da7986c0ac63f53d989c28499b5513d8796d3f5928ce2470a1266a14b690f53a82314a10e44f29c84d04ae9f27a4c65a9293526365685791849a99ac53653d506aa2bc2715c6721c7f2fcd725e5fa9cd6244a530ccd38462cc496953634250b53)
(br 225
(k 7 15 0x2329a84bb3c8745cb736e62af26a45e62c31191ad89b68a945cc598b5c569318295d6496b090a5cc60a9ca32e125e29db65b8c9428d629d6b3f4bb4fc745fa8282b3453cbf989315a5415855a2b4899298a414bf48d2d9e94f1b71d3863214bc1cc496e05092628cdb49117e99a9d41aa89fb02bdaa2aba973133450e3292b5d09c489b4f4c54643f99e62ab4a7428b397e8755cd729cd753)
(br 169 (br 53 (k 5 9 0x19c472ce8352ca5a1270986cf0ce7f08e578fe438cebf232d723230d7ea7) (br 66 (k 5 10 0x254a115c611d4d9192c527a62b3c678fe62ab48292ea7) (br 40 (k 6 13 0xc311c3d986971866f19cdb0af449766ca1c7f14f579c261a12cf20a91986d72322ed0b3155a6cadc36e3a849ae618894652ea71868e99abf) (k 7 15 0x16957c98b245ad4d98ad292cb498c64338d766d094babe3669633cd95f86299e5fc5cd759c9e1aeb3cc563424f642531466da4f47d42c613652230d2f25faf0d737e6cbf53933a0d54969438c909649313357e35c98a336d2126b9ec4b6becd8661aea9a58b65fe0c6197ea7506aa03)))) (br 57 (k 6 10 0x14ead2d4a13146b8b531662708d92a4b5848bf66d54af9354f51d87a338921e5f94e6b13d4761e82a3285) (br 29 (k 6 11 0x50525465655453d232c51ae2d4a9989c28499b551316491d4f61e8ce248ea6270a1266a1419d571fcd729e1e238b6a597e6b) (br 1 (k 7 14 0x54a2e5fcc45f9925ac24a197f4f21697ad763216678fe29c9a308c9448ad336a22a4cd9e90f629448c89b3357f8914262a32648c98b8cda19528521e5f9ac62912224b55487ea0a9e99b5521e64a0a9f1acfa414b525d5f8b9092d68630caf3357e57) (k 7 14 0x12e3f94e4d18492a2498a335115a4c9526099b3d232c51c2669415352f186a6c5e625347d4f55d3361219b355352fb1d5464a96af91d4f61e4d633890a921cc930c9b989c229e3a3261266a1487906a597e6b1524291a4a88e912c950932708d7385b26090f4658a315551ad6a4159a57))))))))))
(br 95 (k 5 13 0x13506c94e915ba6a6dcc4619b68bd3c9b294af06b30d4a679b65bc749796ecd) (br 140 (br 161 (k 1 1 0xb7) (br 126 (k 2 3 0xbd2dca5) (br 186 (k 4 9 0x13545d515554b525414cd3d) (k 6 15 0x829b69e9bdc320c9722e5bd2ca8a7ea4a829aa6761296cdeec4153d37b864192fb10de418b7a5e9d5f1054f4de4192eafe744192ea5935b0abf89)))) (k 6 11 0x2b48926cb71c25e8e15696e9a94a9716e6d8a72265aa5a844fe6284a5ab4abea09094c696b50af44a166c8fe25d4745d9e0fead28ccd364c130cbd6b8b5ebca570c5b66d4f05))))))))))))))
(br 139
(br 95 (k 0 0 0x0) (br 107 (br 130 (k 6 11 0x17261850ae5263a99e276ad304b9519b248d5f4b14b57ea66a8a35ca46c38a3b7aec1195ca4cbb3669685a46c7) (br 80 (k 7 12 0x1215753945451dbcc3977afccd3f10e9f95e4a93b2669db3d4697cdc496a651ca5638bb5c9aa31d434cca39bd2c51931998a39f90b4ed6d4c64319097db51da994699a5685cb424c9f4dc9ca22876392a5794723) (k 7 15 0x14fa5ab5254cd3112931e964cebe4ce6e16e244bb529274b2429fcec8eb1631e76bbccd0b4194330d334ad0b2d93d1d489315291766391151a0cca13ba5d4d4361d6f23a9dcccaf378aaccd5152d2f21697cb44753ba5bf51b190955798e51863902a99ab4b4cd1a2ed3319ac7328bb3c85da0cde4f55152e3323))) (br 99 (k 6 12 0xa8d4eae97c650520a50a6e31a8641526e12bc3852e50ae4b50a35092624e0a5ac242868282a32cda6f3b) (k 7 15 0x30c4667a2ab3d5061232541a7a761869dabb19ba850d553563284a72a0a4296a5d9b3f12127aa3cb5815049eb02a0a8719232aab02a0cfdc227aa0a7297b2490a5f052d53f84939386d5d0c931062db0e9f572ae829052d4c926e909925acfe122333f4de76a312e5b91e3349305aa64c51ed724ec9b29a5c9faae832df5fa989fcec9fc2546335094ee86bb))))
(br 133
(br 167
(br 135 (k 7 15 0xa90abaf68dd553b94a229a929356320fb355cb34a0a46112b99a961555412553b2834994c14a189aaaaceab44fec251eab4d2c28ddb7024a4d5464a1966b9668b330d6326b290c7434ad3bb7c84c195e498575078368cb35ba4648ece48daea3b6ca1923db93f17b58eaf2914346642bab559a4a6bb3d) (br 141 (k 6 12 0x143a092f41592c2a5ca1966b1b0b5759c8719ca1b46a9abe2dac641586137554159aa71c261b3c5a99282a32414c95c99ab7) (k 7 12 0xc3ecda360c2de427e8c6aed4d230c9464cd5be429cd8c9194148d434acb34b9296048cb34c1a876f908a1ac705325237e8c9506735716a294b96489ad8d575be3291aeca997220c66a5ca9aec66ade5da54b1b4620ea6af8c8d52e59230c9312e53d4e822c6e18b633976b721c1fb3d5ba5c5c90247a7e473f)))
(br 132
(br 100
(k 6 10 0x1394944dc674f99e539949daa66aa6e531b68292a9b1395098a6a9732b25e408caa98c34fd0f9b857a7e9712fa52ed733d)
(br 130 (br 158 (k 6 11 0x12e5b94624d8f6343c528bd509535d1411c5915c97b691463395e10ebb9ae579879376d2e2e52950552506bb57) (br 148 (k 4 6 0xa1a6e584a9a0af2ad2829b93baaafab9) (br 144 (k 4 5 0x54ca8aaf2f15b412c33b) (k 6 15 0xb92b42e4b53557d3eb3a2e9377e8a15057a2255b49554b08bda0d744ec95276ada4d44aeaa29da5f4d)))) (br 135 (k 7 14 0x141534a1a9a88dd4a8a9a2e561a0d9c314628c2e497594d5462d96825069a88b3457682a8a9adb15555e82a8a9a536869dc8495863cfd37b39b7490dbc855d3174194a6e326c320c935ecb34ec62eaeaee0c9dd8ec216f61285517e8c74dd6158d3ba685bae48f31e873d) (br 145 (k 6 12 0x66d55695046da84669423f656510a156963c29369596c4b92f36ccd639ae650cd4bca34b9bc51976b1a7e791ab4bd2e33b0e579465dac68325eb5) (br 90 (k 5 9 0x57b225099b61d5fb392a29b3f4ad2929b41909b7550cf2bd464aa5f37) (k 7 15 0x12f1946da6d2b2b4bda4231eaf3d0873353daa92f2af3da08c746c4fe7b5350ca3508c354d2f33461cf47a27b5350cc3238a32552f3345305996f574bcf4a22855350c9fb0cb612e25c7f9f84b63dac6195a8125e66c44ca334a1cbc9f96661cf4de0b310cc350d2e51d5d7b5bc4baa666986a1cfc97c6cf214354cb621a5c7328ca9a5e51abd7b46d0737))))))
(br 112
(br 146 (k 4 8 0x5b642979b631e7b2d4dcb1adeab9fb23) (br 160 (k 5 11 0x1214e52921e50d349ba56baad2ab8ad36642a8c145b55a5ccb53d21ea8a369fa733b) (br 97 (k 5 8 0x20a9ba7c9bd9c66a0a90a330f1064babc43d2d25a5ec652e3ccfc4b99f1b) (k 7 15 0x20b2146d4d5245963282a1e27aaacb49fc650f58537c3a9c27caf4b90f9b8bb43dae485396390f21f6354c87a4cabacd4e21ec74dc43ec657a5c87b5c5090f24ec6a712e4dd4f771493d4853927e87ac6a71b88798f2d4fc62ce5212a659a9c8a35c87e2c6390f53d8ca64b53f12f2131d3913f43e3262a9cc22c2972c287b5d3710f586c649966a737882a9c96a473f43cfb6b))))
(br 107
(br 135 (k 6 11 0x1375bc9bd756b15f5c98e9bd0459926a71726aa6ec319327b5d30c8615983bdcec27af66393d416ba256d62f6c7a5627b55290aeafb1d4e4ad8f61d8c91ac64a537ae96348d37b5895cf49bb6d8777) (k 7 14 0x92cb41515c5aa974a65b5701cd3253a4aaf96d8c06d4cae438a4ad596aec0cdb1aaf5d49646a08b1d745c5512467b6b604b1a9cb7d052596b1d3b083416f29298618eb6de4c38c8bdaed87232c7a085bd7663de4c349457976bdd0677210c382a6efd))
(br 157
(br 156 (k 3 4 0x50d0497b24cd) (k 7 15 0x9296a53a8ebb105c3b1c64a4a25eb4cdcb4b0e97a09695d57b3354e57c7d2bf41494b54dd8e67c6c26b214f632648c72bcc382d8c66a0b5d10563d44648c382a6efd15e68cb32de9f618a3415215a84f27eba46d8b60d7ba09955776e5ec6697b8db17875388ca431b354b9a388cb3429682aeaa2bda5305282586bb3d9b93d3345c8fb795745993d49a23412d58f0f1293352187921a099214166d56333f))
(br 102
(br 187 (k 6 8 0x2d6aea645e53243cbbb5adc224c54b859a5cfec31868708d4c89741586af08da5e5a468af9ba0aa7) (br 192 (k 6 13 0x12e359069930c793046194e29ca890241a6479b6ab4aaa8265072a8ac2949f43c9218ca248c90f506dac525abca82b9) (br 197 (k 6 13 0x11948d374150f26e87a0a46de4bce8c8c98b9520a91a1e57e1cb08ad2263262d744152343d5ac2ac28ca7b410c54b8973f90e43d1b5b89757b0c25eda4a50f1e5414de7a43d8aa7) (br 202 (k 5 9 0x44551b6ab48915b6113f48551a098661ec71921e91a32c511941682b190520ed6b9) (br 207 (k 6 10 0x18713282de45ba36c323225c792365aa708ca5c832353258d5d54f06464b95e90f4e69a2b4894660b6d) (br 212 (k 5 11 0x82db44d0e5292822f2c3abb0fb1a473d2c290a243064288a831911b4a61e8cb142be82b9) (br 217 (k 6 11 0x16f445575855114e61c84a0a5ad18a7bc8c5ae91961c6c2f52e91ce48790fae89595e99235054650fb591b61863a530f4e54f63) (k 7 14 0x11ac72dc9718e5b8c7aea1c24d36a7061a0899ae8de3e89b5397c6394e50e1e7308d8292e41abc9b937abade54491445aa28f19112ad31636c321e8284f652a99ab572a74711ac7b59992452bd190f46f0e2a319316ba12e5bc3c8dc65234158643d512baaacfd1b4e479234244c14b8f246cb54f63))))))))
(k 7 14 0x43d1913edba725793f4b52e25eeeb390e43da34fd675b84f6ae5bc3d1953ca427a8ca5e1e15b0f46451b254e43d6e1239fa573d464ad4955ed50a95bcae25268e7b0f092a7e7a4da3295cb49094d4aaca64cfd2e28d0e464c94147324282c3d6eb908ca73215d5054fb1e51ecf1b)))))))
(br 107
(br 99
(k 6 13 0x2467b4cc23a4625dd71f828f66d0e4c275e51148cae52c3328c3f1322f48f1e1425cc14a3b5a4c2e4a549a46db)
(br 92
(br 75 (k 5 7 0x14628d8a2cc909472b3fb0c0ec7e19b3b37895a8ccdbba4c1db1723) (br 80 (k 4 7 0x1edb67f3143043ea2db651a4c36cfe49add23) (br 65 (k 5 9 0x22cb3132488db5494ac348c7b0db3fadc36d3f294ce93) (br 45 (k 4 9 0x1fc895995a579164894a6f) (br 55 (k 6 15 0x1665494ac305acd68b3347f9d93b336ee932663986e21932598936189e112b33f8f6081569333345b6d231b691abc2ccfeb7) (k 3 4 0x126ad28c99))))))
(br 106
(br 140 (k 3 4 0x121186a33348a8fedb) (br 152 (k 5 8 0x4cca71264ad4e2cca529d126f27691a5c2a4e133c934a897294a344a0c0fe49b6ca39994ea1) (br 158 (k 5 10 0x1613f42083a951344a97a6506f488d254902828f2ad2ee9d9b691a843f9fa89) (br 86 (k 6 15 0x4a589684e14452125a8928441521679265b9866dd8470a4288942b0a2bb5166279b7a922290921386c39d0e194a2290a2b850db3794638491469424bde49aa5b6d) (k 4 5 0x4d5211466d86514f2b4a91355)))))
(br 155 (k 6 11 0x12119f3b1431bcb367d2c2b4a928d1659a7e60cb34fe96c30cdb5aeeb72d661ccc70cd9b074b2dd865351147666db) (br 57 (k 6 10 0x16b18c51b0c7b24c99b3c51898a9f554fc794766661b6ca599e4994d16e67d2d6b6195f4fd4f62d835d441dac41d6db729) (br 183 (k 5 8 0x14e5192ec324c61a9699adc4994661b6c4ed6b52d8631e59ced2652d6e0ae792dc599bdb729) (k 7 14 0x41a66cf384a524c33e8699adc58e7a4aa42db98fa5a661da7e31a56c308d4fc79296661bc8361b6c25d8616eb5b0e9652cf62d7a766d8f5dd261874b5ad9ead99553c2cd3fd0a6a27e931bccf58cb3c7d8482a9666dae7657d8b63c314b7a5e0c24e976b0de419673b10659d6db663d3f18a989794fd021d8cb574f64729)))))))
(br 109
(br 135 (br 99 (br 145 (k 1 1 0x111) (br 153 (k 5 9 0x13b294b916aaf334e11423296b1d27a66c244f8c5a696e316bf4f) (br 81 (k 2 3 0x8931493) (br 73 (k 6 15 0xa54854d5aa124ccec9de7c26ed6730b5232a5266778313bcb9875a48b52f4e478715353ea3d3c1333bd3b7e4fb1fb30c546676467065ad4da796bd9d6c5ad4d44676cf89fa7e8c4ef271b) (k 2 3 0xb72d4ad))))) (br 91 (k 7 15 0x79136509cc6708d99a468b2d46184cb0e363272b60d66bdad6ad82d5863995f3127b090ca44522958b9c1d3d1d9986195f575fd11919fc1ec6553e6653cbf4f511918b38d9ac4cd3770a3b151c284931426668e96661a46d911d4251b99966cf) (k 7 12 0xc32f670a6a335098de0ca8a2a62ade6a9a55e653231834ced6b7a224cd83b089f2fd096aa36166af2568d92eae6713e4795e23d462d4518c6399368b338671b88da8c4a5612be768db0c8e55e47470519333b5dd3e5793b598449b227d8a317074b04d95c47459835797f3b618af3845754b98b3c3869a9e95e67c766737))) (k 7 15 0xb724cc7a795a44ae45bb0c5ca92b0b84cd14e63a6e4b4ad5c93716e53d3d7d5b52d61867ab52d235c233ca731c61db48d9d89885ba7a9c8331cb766c6423341305719d919494c570c543656eb398e9b8bf464b56199b1129a5aa960c7a6d0c935fa0a6494d5a4c94173a5371abe9432dce12e8bf674c9634fa324892fd05ae99b09))
(br 142 (k 4 5 0x10552c5fa7b3b20a9ea7f3332a84a7729) (br 132 (k 6 11 0x536973713d4866f3b4aca089b52cbf48662a498b1b276282ad364bd2d662b08add2d674858a9eca4448e22a4e12dd5ad5) (br 112 (k 5 9 0x2c682a76a5a67372424aa628cb5450e82b198699c6c4ed2b6193b53a8329) (br 157 (k 6 13 0x51d370a9256a327db71aa8dddd2e4a451a9690edcaec39875385fa429ea2c3b2ce6ec313d538a751e5250e6e9b0ce2b92e9497b2ce6eaf) (br 87 (k 4 6 0x4c52909be0cb398d2c4de6333) (k 6 15 0x17f1b4ad332ae9ba22c7abe4de964b55f51d372ce9bd2ec64c6d64de8629c94ac7672d75795937998972829fa8e9ba0b1b4ceee52c8dd8d6b26f432372bb6b0c4c51b4a5869b))))))))))))
  · exact (br 91
(br 109
(br 129 (k 7 15 0x48c0fd452e4ab4a63a50d258ca472724e5363a8ca47471239ca6a8c94d425394d53d93a4b0724694ade3362b37139465297087f214a361972173354659a1075bdc2a6a75532e492ca63a13650a74b984c7c9488ea8b2923b15a6ad626a40c7cab52d3d4dd15aba0f0f23e385452e4cd424be4751f42525bb85863b4348cbf2b5072533d4964f2f) (br 143 (k 6 12 0x87a0c635ccb348ca7a13332667f133848a12c49f4a63ac726e5ca5219a60a32671fd664dcb999c9c4ad5b4650f3fb0c8eaee618c74a612a3) (br 80 (k 5 7 0x25ca323a93b1d371463f98e48e4f0742c51a7a31a664197f0f) (br 164 (br 52 (k 4 5 0x31c9ec550b25f1923a9e92751e5f0f) (br 45 (k 3 4 0xc74dcabc3cbf) (k 7 15 0x4bc27c4787a166553d3d26c70c6487a6e28e7928729938c12c58e619dc8c919a187131cce2889b1ac5530cee1512f87a4e9998e43d3349cc730cee2325291a4a8ea728aa328487f31cee5f8c4939ae9b97e53557878fc329368c8c11c4b131cee4d))) (br 171 (k 6 15 0x3bc852f4ad3d07955aa6a28625c98f0913d87c746b92731cfe474778797f1529ec18c33b90f0b0fe8eade85a9e4754749e1e5f8fc1fcbf8aa164261e8e9341febe4ad3d1dd478797e5b21e84a1669) (k 4 6 0x93c1d1d20f194244769b0f))))))
(br 107
(br 129
(k 7 14 0x3346683f95eb12fccdb0870c750f45c8bc5519b7a0448c9cc5d4743d03535249190f408635545a20c762492343d274d4cb3706f1fcf25889f2bd465f89baaaa4a7b4d5ae1f2908499a3e9e4e2c0aa24a91926479408a34643fa1e79195c2176a3254bf50a7418265144a120d462749922caf6692ab9)
(br 87
(k 6 11 0x7095b2955c55e465156f54d293852616266a6d1941a04499365191a255429d08b28cb65091925506b912322c339169320d0228c24d2395a0e41a557228d42ab)
(br 94
(k 6 9 0x498c64d9070f51c4e90a568e22aca73c871275321f4831ac875ca2c1045190899308d2264e22b5c21264c93a379e44f23542bb)
(br 80
(k 6 14 0x8aa4c33936438ee318b641a14c11fc7b0ff52d0f4ce3aa685a1e485534da0dc228d2794e8ff4dd1aa30933390620cfe60c9c134a69b4ad274f21fc8d27853906ff2752a22aff1fd46bb)
(br 164 (k 6 15 0x2565f9c46113ae11fec12e4608c27092b3888cb10e2309c260972588c4939763f1825c9624d1c2608955c9625b10f4551d958b13067a4d8b9306328517643dfe4e95677) (br 171 (br 59 (k 4 6 0x4ca743093240aac99a9697a164be1eff) (br 52 (k 4 8 0xe1204a09723089d17c95408e2464ad70a14c1) (br 45 (k 4 6 0x274a3063878be5fa4cff) (k 7 15 0x21ea34cc7f49c3fa2c3faec25493235021e53a24c6328c835c841c3ca32ed561fcbb4cdfe8512621e655c84f5584f54dfe5f81c31a461fc7b618ab14546418bf1fcc3154b917d261511608645a4e1e20e6622c4f518ff5d88c2349352cce6093a998fe46546454ff5d8c49ba566089e3fd4699a4e5d8fc33a6624d163f8ff455764d)))) (br 178 (br 59 (k 3 5 0xa322cbb15641a1519) (k 7 15 0x22c319bca324e5da4651aac83079878fe2f87f4193e28d7e930852c4c141e1eb1a6651841bfc7f13d7623146338fe1fe4e5d8c430533338fe518ff1bd763f11942982baad6a6a724d11766a4e9c9760f29d2429aa12ff2e50a5b15a4250a426febaad660a9a2167269)) (k 5 11 0x1337f97e97917466dea31465b19c609354f50a4cca366c3c2ad164bcab0fc5f33c9c7fa32bb))))))))
(br 97
(br 143
(br 141
(k 6 12 0x3346e4d537ab84293b574a4b59396c9ba6b0f03d89abf26d2b4a8bf81a329712a4d5399089d5f9627f0fe4a9099099abb2729b8bf3884fbfd09a0962a3)
(br 156 (k 5 9 0x1a952471384a31c249c58c0d0361176579476f146a590928e0657a4f37103b496a51a4329) (br 146 (k 5 10 0x9b2b47d13d81a2a90a828110290a829d15e5dade8489f2d64eff0e184ca4b9) (br 176 (k 5 12 0x2ce58946385265fcd54b4ad411fea4cf454ca35bcfeada073710f94a7aa084fcf62a9aa434d) (br 181 (k 5 13 0x54d6f709329d256b924eff15b3705b67a94a56ff2e6429aa3a4dd8f54d2b879498a8a8ca6074d) (br 186 (k 4 6 0x4552126a90962ff4a4b9) (br 191 (k 3 4 0x1352aab4ca519) (br 196 (k 4 6 0x7fcf43fe7b2148c90cd529) (k 7 15 0x3841fd3a7f9729ba645556994a7aa0a6a505518a866bfc9d5bd292e6434d1fe948712be6edda32ad12138b82da93dd49535bc55e7a9abfd37c8a522b44a6434d6a70a4dd29a49728cec43852142941555324655a24f292e6ada9687a4e95aa69497321a6e9c9aa4eb79094866e425277f97249d5194e749a9fe5c93d2b66e24f2913a93a525cc8440d265fcd69b93)))))))))
(br 87
(k 6 14 0x275454a44e95b3722a85d342766f5719258a2a8ea334f03ba5641a3295214ad27c97409192d4c94ec5c515372549f4096b4ea530f0952149f2749740992ff)
(br 129
(k 6 13 0x26cafb1ebf9fc6f11948ca6a528da4b6f63cfe2649bafc9c51a7c2748cdfcfe27a7fb793f170e245d0264962bf22e93a569b8b1b0293a8b294f5154769b0f)
(br 164
(k 6 12 0x14b282389631b2a24c9c2588b13c8ff5d94d94c9c4b9622d4e12c64ebf0f25d97294d1c455463f92e53c9f8dcdc8da6e95a5249d2946d4d34a7b0f)
(br 73
(br 185 (k 5 8 0x9cc5d470977f93e5fc9ca327a4f69a4d53da1c3c535febb) (br 192 (k 5 10 0x8bdfc4e535aba8f4f29e5f1729f2364b946bf17258935abbfc7f9728da530f) (br 199 (k 5 8 0x49cabd3d6f17c9f236bf13aa99728dc3c4d6aeff) (br 206 (k 4 9 0x46eaf4f5fc5f27c4e92e51afc4d6aeff27b0f) (br 213 (k 6 10 0x5c8fea3d3c5f12e8d9469f0408cb274a4fe274b14b946bf2364769a1e5972eeaeff12b269453fcf2aaad68da530f) (k 7 14 0x46d471dc2f2ae59dfc8d84e9fcb946c3faba8f4f17c4ba3651a7c49d15334fe2752e51afc8d9214f51da68995349ec5eaeff1274d53d4aeae1732147535a68b954d43e3947475358d94d94c3c09b27b78b519a7f1629728d7e2ff2751d3e1e469204b12869ea6b577f89d2e51b4a61fb9))))))
(br 66
(br 185 (k 3 4 0x2eca30a753eaf0f) (br 192 (k 5 9 0x1215e490c6427d5abfb1355232add848ea434d4e485a9ea387f53e2e28c9553e1e53c772b5ff57) (br 199 (k 5 9 0x26a8cc6d4d4e42d67f2ee4ea3a2e53c652b4777f8a74de1f57) (br 206 (k 5 6 0x4653d48490d3493ce493a8e53e2e51d3d879434d5ff57) (br 213 (k 5 8 0x2ed293f8b94a4de4fc9c8d8b946eaf0f0add5e7ab0a4aff) (br 220 (k 5 7 0x2331b237610cd2e6428ed353926e938de2b519878772b5ff57) (br 227 (k 5 15 0x48579645554654327b936c5895fd755ad4d4e457e6ea394f8b93d53d378793d194772b5ff57) (k 6 9 0x2332726f0f2429aa331b13d90d35390fe9ba9e37a8e2d65d9fc6f9392b4f53753e1e29e41194772b5ff57))))))))
(k 4 6 0x991fc8729c7f8ca43a8cbb)))))))
(br 95
(br 129
(k 5 9 0x2acaf9568121e5ecb543e4eac84ba04a1a2a6c4d8d2a894258c2440982cd)
(br 147
(br 145
(k 5 7 0x12955d492f49507949a5250a927f1565ea924ea528b)
(br 89
(k 4 6 0x4b93a9313a94d248d9fe4ec7cbd)
(br 177
(k 0 0 0x0)
(br 41 (k 5 9 0x2842d8815bc9d3fd294b8ab275294592950cfe93) (br 73 (br 201 (k 5 9 0x1e49d2ad1b4bcff0ffc31c2bb9fe97e043f92f6b) (br 185 (k 5 9 0x8d96c43334c13023cad694a5c4397a55a5234a127099a8b) (br 209 (k 4 6 0x12e45a7445a3e814a4ff) (br 217 (k 3 6 0x28f65675492f51f) (br 225 (k 4 5 0x2f68ba5d0f09e3ba2e7f) (k 6 15 0x3050947cbd08b5ee8a958ff2db3a50a925ea3e14e92cac5be99e460d023289b4e956274abbba5e25dff81102248ca4ea8655daca197b29)))))) (k 2 2 0x1dca1))))))
(br 135 (k 6 12 0x952046117a22a4ba4d492f5fe7d1154995659a1ca488aa4d1f4a94e9b17a43a3655a5309116a188b1fd5d25d2655946e12b611d4f9e9211a51d4d6caa486358cb328e3ecd) (k 7 14 0x709423da0424e2e97a3e47d2f59bfc3e8d2849c266936a316d5fd2549a925e838a9292a4d638f936598cd3852912aa4a2aff518b3339292748145d2c439362728aa4d9a22a6696a932cc2f652669358aa8c4997a97146a999dfe55d233368e21d4f3fc5eca65e15d4e49749d947fd6c21d26addcc4baf4cd8389353c9b3fc49b3466a8e3f1b))))
(br 99
(br 87
(k 5 10 0xc114d5650ccc2c53e669564393310e58935424da0caaad694c8c5888d2c58208542a3)
(br 94 (k 6 15 0x3ec743e93a46c2441bfc9b1244e89b4c98490a9b515047f9446912e468974d90f3fd2743a84284bb7f9c41ad064589b439454251d51ab220d42b9) (br 80 (k 6 10 0x1562ac53359214196251bfc23a811a4993c8533591d58d595150951a6c12eff41891c75463fd3620ca32ae1293a1c4389a378e2369023f906b9) (br 143 (br 147 (k 5 9 0x4f9447d0ec17287334fa1d8970fa99274a22c4cdb7acce197733) (br 132 (k 4 8 0xa0b347928ca0aa33d24a9ec842cca366ac4b9) (br 142 (k 3 6 0x13d334b9204c1172b1) (br 127 (k 5 9 0xc2a672148d4928258a93250671f4fe27eb634cd466ada34cf529) (k 5 15 0x117cf915d9b1607f58a42a8ac3394cd494f535466c64d93348cb312e8326e9ecd))))) (k 7 14 0x16621d06991024c8e29d29e8b28c283212b339668cd4d8794663a56dfe4657253d2713a51ae45d92e5595a4693a51bfeae1724da0c38982588a2b319a8ea8f1e21ecd29e8726cb93fc2c566a1c9f0256c710ffb2ae525b9a144d8b15c8b11c59a26c2f7f84c98471146c12c4ee3fd27136771f8b126858aa2a08e2609953d4649b1324e936772d85cd05391c49eb04d349)))))
(br 127
(br 153 (k 7 14 0x15723ea4acaab96555d49125af8831fd191f8398c144932fb9691a0fb7056c952f5954d41cc77b20eac84a3393d1945315eacaca9ba989d8f23a849498da0e5264b2b2caab95b5fc715271e2f4c6526564f14624c671ad02468fe9f) (br 145 (k 5 9 0x24e93214af2f54926a8da9260d951f29e9295b57) (br 81 (k 5 9 0x52493a2a1247e372b14920e569ea6b4b2e6a5ade90a372f23e8da2f57) (br 65 (k 5 11 0x15b4bd5725631a2f8328a97892c7d8351579595158d9215151b4beaf53157c2ab2cda2f63) (k 7 15 0xe12849797c6b2f4692bc40a6c83a3e8da5e4bc9e5fd255256f4bd4f958bd3853e8b89f45d2bd191f45d4546d2f4aea610e71134a108e9526f269322e46d174acabcbea646d072aea8a9684c7ee66312b41c4567aa5a6b1f45cc763)))))
(br 131 (k 5 7 0xbd47c4fa3e9b0d2439570920646e3ecd0874094260a8a24d56af) (br 143 (k 7 15 0x7119a81284e10a21c284947363393364d268b86320c66c0ca31d866a04a324d846692125499a42cd28d3b6f10260a5e709158e92fa7a13531c22749bb7aa66529e90a4e84ca4708834cca343887b18cda7851b35361252f84a4f1b) (br 139 (k 6 11 0xbd10340aa6948834963621d3ae116f53cde4fa6c9792681b34c1956b1aa629a4681840d1940a54bd2868a0a69358d2340d3a1039149652af) (br 163 (k 4 6 0x206e133452dc252d362751b6690f27) (br 167 (k 5 9 0x85edd8f11b418a649d9d7b1c29f4ac586aea5a424a612336164a6372f) (k 7 15 0xe11c31d030a971d48d254851b465c25f206cd11d386925ea1c94a1285a32af20627d2f4e8cac58534b581a169d196de10f5f10e7f2072f1153684a24af63fa42af5592346491c2e8a2bce121d099492f8dc9c3fa5ebf92f66881cbdc22472742d1d4555f57))))))))))))
(br 96
(br 109
(br 99 (br 92 (k 3 5 0x9f284a32647d) (k 7 15 0xab1ed1f28c2b5812a8fa3491543d0bb6ac64550baca9e42e8a2863a9b0a6dfca699cb1dac9fc949dd0d364cd4f4fc9ba4a15dac9b99ce71322a83a2687a4e49e3ea78ac882a2a343d174208aaad1f642949334a63aff15a518eea48d220c8d264ad4288b20c8ea1e8ca347526542d7)) (br 107 (k 6 12 0x2a49d8feb1133398bda67032d9333fa7c40c85524a14fa2c5088b40d3e9355c3b8571e48d4990f509294de06a30819951d9ba5224c77214a17f8754a4a92649b27d029715340921948a9a29febf) (br 95 (k 6 10 0xb32ac94956a2a6c206a4a4aab4a537272525590339c4c97a3e167452ae0e89856a04ab4a61ee116350c6793a26ab893ab689c85294561eff) (k 7 14 0x8eca45fd6b4be6f131158e8dab904a66649ac673938b623a8fc9d3f55cfe4dd4628c7f13e33c9ceeff136518a6ae4ff6257524e3be4c89ac641a076b28c8ca7b2f4fc3ca287393a3a4757249d4b24a85a4f3f7fc1c3355651894aadc21566728ca14d8ab194811c27349c55a6ccd8384760ee14f84960e56a4c9da92ab9dc4f9368524289a2ad9285fe97))))
(br 99
(br 88 (k 5 9 0x24aa8a9290a525251f8ebfc4f91a53946af17e3b95e51906d7) (br 85 (k 7 13 0x27a205234f4ad9097e3644b2052389a6c20536abc748990a139027d08244c9e1f4815f89f284d651abc579bc15b25476265349da836d0f4168822aab47d4764215ead8f63b8d68d2b4a727ca15f89f25d46ff) (br 70 (k 6 15 0x1130657f8dea3242a1226b51ae0cea1a37130a13645d47ce6429028ec841b5426ca3ebf4d91357906276d7474ff47cd92bd469f) (k 7 12 0x71194690833aad44f4ad1b516a1050a6c838991d90a148987f93e91a8c8cc4d218e91306f51a2644d4e5c9f6da146d726c3d9467d9e81a4b95151d89a425d113484ba2d23b3da6a641731f2766910689abc853653e81))))
(br 107
(br 88 (k 6 10 0x4da344693f4cd0339d4c6528c48d25818972bc8342cdc0ea3c92473195c21070211abed84236c271105498eca48aa92b28bfab9299d90aff) (br 112 (br 76 (k 3 6 0x1267fa9c9f28cb9) (br 70 (k 4 6 0x4dab4bb12a5fabc24d2394a6ea321eff) (br 79 (k 4 6 0x3fc36a04b911394a6e7fab485) (k 6 15 0x25cff0af25c7d29cad4086d1f4792565212e53a068a7f97293172519a425d024a9726f15e4297e5d972519d440d4e4d97e204752155e5c9467b)))) (k 7 14 0x4593651c5c51c8c66c2c3e99aff0b923a991c4a12a5062b4994590a9f1765391648c32bfd462323b8ca832148b4f9d45c9422645d13632cdd291244aae451bfd3e7b0ee1b53d27ab68b4a6a32ae93420ca28cc7434ab53e811b2428ee5088b20c948ba91a8cff4fa3425c73a28d2153452331d14669948977f96d534a12557212eb912e39a9ca91723ca8c8ea853293)))
(br 155 (k 0 0 0x0) (br 95 (br 79 (k 7 15 0x2ac1cc671bd1a589524a8d94ed024a51b458f69b04ee428adb45a29a37ca525a285b0dc4b63d81524a147e3a2548d2087b25436aba2ea3a812a8bb43d360674751a3d95a54903295048da4f2534bfc49d217f93f0d3272530f9d8ff1fe9315a409dc69b2843cb17fa4c1bd1a69a489ec5d0f6c83da5f2928e97c6c93bfe3ee1) (br 88 (k 6 9 0xab10f1fd262da6c2052691a2e2a475558bec752394abc246934bd1747e3621e36a4caf55b8490a964b8b657a1eff) (br 85 (k 7 13 0x1b4531f42e2ca4c7fa9c83a4a89a2e53a6c24c6b2076129289a4a9b938ae44c5f1949b8b95b8380b9ff613ba3438455334691f513499461a47d44d1aad0ee51aa42355e3792649d0f15d1741d3626dfea1) (k 7 12 0x1174650f20e730e7450571cd6b0ed2349a5e3662f1b19443e9a3eaba5684d9468d1f4a6ad446ab64246c5053b8fc854592bfc24d4e0be4a8fa36a4c6b22c49a9d6a20e879571ed074a62e7fa4d631ff235784e6b6c8ada46c7f47e4a89a4c0dd0749893318de8b29d5a81)))) (k 7 14 0x4d92133526af0975690a4089099a8d26c9357bfc4bd131ac8999b1757a0e45d0725caf7faac859fe1fe9ea8556a70a492f1d5b43d2343592acd7fa0e1fe55c743d5b53d206cd53a6442d234bd5e28d033662e23b2923a36ae51b8f8af28c5163a36ae60e4951504da34659491f9096126e4b4d24a8adf423e8d90a2b6d0329368d949725490a1e89a92d74a793683c75fe9f))))))
(br 131
(br 109
(br 129
(k 6 13 0x5bc9dcfd2f26b194944ec7c4657255a6ea291f4e5254251dc08ab25e8fa3292ae6d64952f4650f47e7eaaa7c4750f48d194953648d0f465c2496129713e569465892349572d710235d093895abf)
(br 143
(k 6 13 0x1474b16623a8caab3b172aacd53d4f8e14257f0f13e5385c9373b3356f51cfc3fd1d51aa6c715a59b463fcb943f0663c9d23)
(br 108
(k 6 11 0x12529a2cc7d60d5b92a7a2b53f9cc9c4de4297a169592791a1e4dd5355d3f2064ae11214953aa298f091370e29bab6ad2fca790952ff)
(br 157
(k 7 14 0x139b6c751924eb1aae51851c952f49e7e87d6caba7e51a1e466a39726a4fd0f49eb78d14614bb0aa71d466a38323aa0a324fd3743d3549d1948eb779272192671c4a38e95591a33651193fe964952b9f8a2c761f4725e8788cc3cc655d4b31d4fb5aab3d)
(br 80
(br 158
(k 4 8 0x7f9ae7098d6b4fc53a6eb5a7f652d78f)
(br 178 (k 5 11 0x475212724c95b850851c4a38eb5a47541c6afa3689fc8541a6d8519) (br 133 (k 4 9 0x13f24a518a34eaba4c95b8163d73) (br 183 (k 3 5 0x11d50539157a6c8519) (br 171 (k 4 8 0x1471d5ad355052314552e4a9ca5691a1f47) (br 199 (k 3 3 0x43d3f21f47) (br 188 (k 3 5 0x29a8ee052321f47) (br 193 (k 2 2 0x23381) (k 7 15 0x10f34ca31a69fa1f471464c9fc9fa1e93a4c8ca3a7f9c293a9c8eb52c8a33c923a56efc8e95bb523aae91a56e849391d5ce4a8c91dc2e5c4c95a43d2327e87d1ee6ea92548da964519e3919dce34428a6499324746d5195a27e87d1d23b9eac51a8e1a9475f43d1b55d1f8a649cf64c95b9d)))))))))
(br 171 (k 7 14 0x2aca312a538e28724a5392a389f49292a3895453ae45bd4f3796f53d273fa7e4851d18f277f89787a145995653871494a71ae53ae5263112e5994e25cd322d263f12e6394e21cd71f4b9499345388729cd72e5265b15621d466b97e639a42b55b268b3388ff31e6e4a8ff9296f1fd4e77) (br 178 (br 59 (k 4 6 0x10f49d1d48d190e24a94e93) (br 52 (k 2 3 0x11d46523) (br 45 (k 4 7 0x1c49f2cc812b434e42878d350e4e8ea3293) (k 7 15 0x5cac44118519504e1146599a691a7e33eac8ca47732328e8faa1e3c25ca322cd3909358785a9923ce4d8334d43938a2c9d0f8ea3293126a7a6e3069393937878a3192858ea568ca46231a6338a7466dea18fa14669c850f173271731d465263121e9f90f49c3cc751948d0a3f0ce3895a50579325554650a4d)))) (k 4 6 0x2334724a8c9a73f43d0b))))))))
(br 105
(br 100 (k 6 13 0xd91652f5465d9366c94225f0949d26871fe8b9267742c4e89d49859cbd0e85a2e162a0c952145d1d7fabc49a2e858b942d46a7) (br 94 (k 6 13 0x1734d565791337f9af55058a43337f9336ba4f25169b088950a43451591bd476464b4126e6464b3d2366389ec951b485457fc24bd937b2ab60f6a11c487ac68f1d14319) (k 7 14 0x10a5494e42d475710e475fe8babc3fc90c5e3a3691d1b47fa5f099ea844962f0310b1665dbfd0fab8852d8d2979096ca0645cff0f5429911713562349421cc972055e819b28d10e21ce64d95e93a3645dfe8483892a429471d5c8b91a41768e58519a8acb1d5b48483b3d03b1dca78e8f41c5729d1724d93a519f53293)))
(br 107
(br 92
(k 6 13 0x12724687cd5171562849a1622d92a931ccabb5895c0d454ecc74bcc65dc742f6821e84ea4d412f4ca1b51d2f49d50c844847a51ca22f49d50a83250bb438ba2ad469099b19)
(br 146 (br 129 (k 2 2 0x2f4b1) (k 6 15 0x48d0b09dceaf4a99feadb46a3b063194799ac651d4651e475718ea5a7e9387fb84b15c6673b12658ce651d478113aa998e5e9c2d9)) (br 74 (k 6 10 0x4850911aa3c748e93a46a84559323d9462c4e36d23b9108127542b4afaa08ab3ff221ecb128c99b6cf44f455b364243e1355) (br 56 (k 7 14 0x2ec8ea7c57b848eac4bd11d4f9c25897bb524e97a8299a1687a568ba43a323a909322b451abdc231d625edb417b6d90a728ee443364e87a56594cd194a15164254d453fe3a2c6137916d534cd2f6423fcc75850f4bd2b9a863c8d2b43e1355) (br 173 (br 38 (k 5 8 0x141242242ad19eda486ab9126a8ea42a0de442535568b1428ab24ccea1) (br 20 (k 6 9 0x1ac51afc6ca064d6f2384b11633d2c99455b52b68af2c9f48ea9aa08a32ac794fcbb9e86722ea3b691743eaa5f) (k 7 13 0x93a2e90d844591a3c8b64128246de4bf0ff20af2ad1624c9646ca0645d21b08bd2c46ccf5612c935bc9945195e1265eaacaf2a6c22f4af2c9f45187b5592f49f0228cf249d0f9f899a072342d2f45d0faa8ab15723157275d97c2ac9f2345b11a2dde4d65f8d940c4fd843667ab09649ade4ca28d61164fa2ac991245d176851268199c90a1e8ba8cbe17))) (k 6 13 0x2428ee445319c56a3aa6de48e8a2c8517476c2485354772228b2143d17476e64773a476f21769d15d53204c70f64caae3243d17486aa26449a066724258a8eda5f))))))
(br 99
(br 94 (k 5 10 0x4850915651abc50a6c3d94645962b90991462a9e4892e6422254238962ff) (br 85 (k 6 12 0x29c3b0992fea2a090258cec2050a58934215fe8499a26d5c429a47f8d24da8499a462994233946af) (br 88 (k 5 9 0x2e4cd0c466972851dca1142af19a848ee57a8c3b89a42972b3) (br 70 (k 4 6 0xbf28c26d1d9091d5199a99) (br 64 (k 4 6 0x173211e4568eecd0d92be423597e9f) (br 61 (k 4 8 0x224b91fe4d9728e8f25199a99) (k 6 15 0x9b23e42acdfe37a168bc84599164d9e44d977831376752c1c427285fe37a8c5db345c83ec8536458d65f899474b92bd469f)))))))
(br 155 (k 0 0 0x0) (br 89 (k 7 12 0x2150eff29c4e8ca254891c49d5c85cc7d034c9b29f1218e89f29d572bdfe8db244393657af42c4f656893bfc6ca8f1b5149d389792b451dfe8d93a71bf849c6c2bce251bfc9d2ad2a24e5d94684a8aa3bfc49d098fc6c9d2ae4abf) (br 87 (k 7 13 0x1ed1740c671268187b48c70a3a931bcc939d4c398ce5197b4514ba9a4652c38c9d264d8bd51bfc9d16f1fea6c1a06919264949551aac7f846bfe66818a69ce16919038b86743885325263fd7a40c431cc9312399a0649a14399264292449a2e535595abb) (br 85 (k 6 9 0x9729c7f9267310a569468723a36ae4428d281b34709767f99a10f509cd03338bd2985097c81a552551851952a12f4f6bf) (br 95 (br 88 (k 5 13 0x22c9751d1f2f5c24da1293c6c1cdc29da4ead204399368d952ff) (k 7 15 0x13a8dc2449a36338935d92151bfc3986345976c1a46871fe3da6c3d84d21c671168d50897568733fd4e14539a368b18d3e22c3fd2ab525c490714b9169f24e7fa9c5d08749e36409fead498674d893126a5a42ff27d1b51b844eaa628d573653b7fb24475093289228cae4e884a42a326dfebd)) (br 94 (k 4 8 0x11b0a326e42484e25092e26d4eff) (k 7 14 0x266919471f3f9b2ff1465c99a9713a0e6268d31f0e699a46a116d90b65fe4d8a3147030da4aa85729f01fd326328d33273238f8a3ab8ee132ff6ca1c1b29f28dfe539364b8918e68dc7c772429cb650e40d9a8d0b91a497c750eb6a7a10f1d1e93a5691d4242847ab693ab94b87313d0926c8517239a8d3e9309d43a121c45d28c48e3eab926875c94e4cc7326c4fa8c671238faae6ca1c50a9dfec9)))))))))))
(br 86
(br 99
(br 141
(k 6 12 0x598a0db45524b591a5fe871fe7d0bd7fa6c2c4a14393634c241428726c7da38b1285ff131624ca3ecd)
(br 156
(br 88 (k 5 9 0x55cb7a2f1fb68874eeb31314248d478fa770922685a2ec088284b5c428ee45e3ecd) (k 7 13 0x27ad4b22b0a046ba9e93a2671224438e641865168d2a1424336c2c8887336a2a091f3647790866c7c77408195366b9046927b0950a64408e2349b2419464b91244ca1485328d1ae1a47d26e2e668a13362a214d90871ccd7b6a7a0336d34a8626246a184aac669ae14350a3e6cdb46cd645b542a88e26933626564cd35e2adb))
(br 166 (br 102 (k 4 5 0x771a4850d24391758c7caf) (k 7 15 0xb1545414a4bcad22c42d8aa8226c6b94389b6c4b2266f5ac50a3e4f8e24c9b21b2991e4aaff13eaf908559326cc85799adb4264d97f890a6aa1898d94d95e45541544164895845b9da82a1c85292429490eb12ae045a45ac85423c91218590a2ea116aa210f3b5cd572bc8ab6d0244c85b5d6359151205558aa7aa0a5269)) (br 171 (k 6 10 0x44d6353c89ced270fb093fc9aa12690d242b345647d899591f44c955fe2f4a12c612146471b65d5ed236b95f25) (br 176 (k 5 11 0x8ca2f271274fd33208aa2f4faff266d71465eabcac899508e3090a71c5ae4d5fe8499b43) (br 181 (k 6 12 0x13727b2913b8aa533524e364bd4d99b2109ea83151f49ec853f7f8712c4a1848a1364795048fa05364ecd96b8a32f55f25) (br 186 (k 5 10 0x16d564ff1b2508a17f86f09282691429b3349089aaab21605412c6da2c6b2285711c46bac61325) (br 191 (k 6 10 0xbd284692433b49c50a429b2770926aff3341f559156262861247ca12f5fe16aa123e814d8d90a34f8bb3b6b8a32f55f25) (k 7 15 0x123455332bd1335d3f52d2745c93d0456642c088d114992f5425647d35caf40a825999c5555990959c08af408ff49e8223f093fcd7589ec5e9564f8d758966a30859ceb29da4e27f5953d3b49cb2db48224a48702b6b5caa43d4f4ed27348429b32150471204fa2466da85511322e97b2110f9da053624b4160571171208aab17f9211564c93d16a84509c40b4555e942b18489a9128cced9b43)))))))))
(br 107
(br 146
(k 7 11 0x1214651542c48ca34fabc2c4da2da42bd4cc9c9474a67e4dd29a5a4e274ff99cec4fcbf55a6e1564c9a4909f5094e851977154853314699c250b7fd5c9b828d0aa11a4991e55614581506524eb64604b14093b03)
(br 151
(k 6 14 0x4cd432aa9aada9ec3c87bfcaaa6ec2aea54c5db06a9946ff4deda9ac852327290c5c2be6ac2857ce67a4f6531305793aa744d379ea4251d3d9ac24899c250a4319)
(br 156 (k 6 11 0x1374a428caf5396d3888b2be6f1716d919298ac0c91a53090c39b94e49d3325d3e57c2c509266c9239f9212c57e4f95e1b257cdd3f55eaa1b227dbc58afc9f2bf0a15f375bc61aaedb13) (br 171 (k 5 7 0x17d2b76154cab2429acdcff1375bcff8a8ab2dac2a7aff54e434d) (br 176 (k 6 13 0x1175648aa2e908ff43c9aa43372aab2ed44eb0ea9e8e861b315425174872245d21bf909455174aeda8c8ecb6ab2669c21b341484e1242b120686a70cd8aa5229a2d3347d90a1271) (br 181 (k 5 6 0x13533abea7b2910f89c643fe2aa090f54569366534d) (br 186 (k 5 9 0xc0882acc847fc5444dc2cab0329042e6b0f40ea64655b1c6fa27ee16558113da3c26524a5ff43) (br 191 (k 5 9 0x13522a9aca49ac8450d55645859089d8a9211c28ad557994d34a9a5319) (br 196 (k 5 9 0x29e9fa67214ad35303291294853548eb64a4ff8992164490965794654e484e343) (k 7 13 0x4eaa721303292d245cff909ec1ee261eeda5320640e5289a2e4a642a30a0b03373fe2a4ad239a95526b3754e424549da075521684a43799490f3fcbea53131fe5f4ff89db4484e1204fa40cca545212c8815b6f2a79e96f13481d4d298cd0c28569555916169a1fe9bd362a21e8bd35374568214d90c4d379e9554f440d1370b2ac0d36525b453a273d5761244e3393))))))))))
(br 109
(br 135 (k 6 13 0x3fd1326c4fb0c6f15428d3ea0a42e1136439dccd18670afc81a5c7fa76939198999b2f1465fa064ba5f57) (k 7 15 0x57c9f22c1ece62d8ce99916216e11045526cc3a683eb849b30ccd539471f10328d4f2f0339169f28e3e8725e971213e8aa3492725d194398670afc93a4a266a1ced573662a12e92c2d5712e53cbe4210e53a8cb58ceabc9e3e24294a5e26ff))
(br 93
(br 95 (k 6 13 0x3fd0910340b3422f1b15c651cd263188d25c897f8a73fcde2a69318c6f3fca7408ff2361fa4c9729d0e46cff4251329d56e1) (br 87 (k 5 7 0x26ca121c7f90e8d10e66a9a9324e8b94d7fb0c48652485febd) (br 127 (k 7 15 0x8da4b172372711f214ab2f636519414f535ab8bd92a1c24f7f52d0f2f1b250aca264795e9865711a33556618ab2f4850d226aca559b25ea0c6b26d0e6724a494fe29687979bc288e223f2544c43a0dc224cab2659a4da5c2651b132c38f84142471384a95e89b385b2a7) (k 6 10 0x24a44b851b274ab26ccd19a5ad4355cabd7d1b938d93f8733365ea703993693a048d2ae1f946c32f48499a97c6d4f1f))))
(br 153
(k 0 0 0x0)
(br 89
(k 5 11 0x49952af43cff0a9a08bd388bd186793664246461a4697c6d6154cab12e5a946ff7087fa5d62bf)
(br 87 (br 97 (br 156 (k 4 6 0x2fc3989d708f440d056909f409c2b5) (br 84 (k 2 3 0x16920541) (k 5 15 0x1291cc9d0b592aae8909d214872274eceb12c9ac2bf870a76d64d4adc9519ab8875393e81))) (k 3 4 0x2524089328dfee1)) (br 95 (br 88 (k 5 9 0x11b1133990e16883292ae87bfc386360dae1948ab8491b49d2911aab4388740a2cc3) (br 112 (k 7 12 0x8d29c9312743e52a992324c9f45e3649d0f55a2c0e63fa4c5b1dd022363fa1e93234d24251949432a2d42b525e87a363988d494a77f956a30899cc8b1fd2646cab5194ecd16b67c67388ff1954222d1297) (k 7 12 0xab24d231029090e8d9425e82d154691f557131215ea524e8a15454129d570912e518a32f52621e9d28d56ff08b40d134094ecd10f10f1f40d3a44887102b52253e0e290a249f518710e6ac99a3fa0526c3))) (k 7 11 0x12155c819fc54a7c49e428994640c7346ca3538730a98d8fe9f28d0f1f1463fabe1f8a38f8b51fd6352ca340c81c6d3f172424296a5191f24cbd8d89d28c4997b1b5389d97a8c956a71fe870f2ca5ea3eab95724c8dc7cfeff)))))))))
(br 81
(br 141
(br 99 (k 5 9 0x3fc9b334792e44f97a8fc84349b23b90a5e9c448d7a55a84439720daff2e5425ea3e3fceeb1) (br 95 (k 6 11 0x9b424cd0c317aff424cdb09c48f9566c91a4f97a64c848b87fa4cababa925a9574688ba347d6c87325d7ae10bd7fa123fcab70936a1) (br 93 (k 6 12 0x12f28ecbaae8b88926c7122f215050e524a12f52eff14745d677fa7c7f986a74641c5fe27e824bc87539431f) (k 7 15 0x5f20c9b438ee1dcbd4bbfc7fa7c4fc3c24d0e8ba9c53a7ec784b9fede5f4c9af9650fd495bc5b4a4692f61e1c3174f8714854127e3e33461d451fec27117aab9b28fc848f8be4d94e3b8feb17fb0cab0a38862ba1c7f25dfe539b2b3))))
(br 151
(br 109 (k 6 11 0xab2ae8ea424dc772cc834bbfc849494ecd97fa7d2347c47c90cfdfe8ca9c84a5291a429d890d6d294f57329a4ecce1e48632d7) (br 107 (k 7 15 0x1214cc9ba8e9eaa29993d2fe4a1c3519593f4ce46908af94c245f8e2266ab5093f5893d21585224bf70c4c284b12752655d3b285fe7097f2bd3555c3c948e1544a14ea43190b94a545498a1be8ab336b317) (k 7 14 0xb944ccd1430f27c6ca7a9588724cbd5c8bd4e8b124e52af069284d924d0e27cce378cd3f89ecdd5e4dd975fd2eff226579fe4e9425484eabcff648733fd134f9293fdc21c290d5c4724a4a9dc66c5d56bf2266692e1263f99d570c92f912bfa9659906872964aafecb94b4263e971b24391a21d7a70a9dfe3fccd3857e29c4fa1e2ebb)))
(br 156
(br 143 (k 6 13 0x9d61a9c13ac344ce2909629f2bcb303ca829d24c8d38a4250992bf23a53b6c5845395eb1505216196650cdc334e29094221caf42535589b6c7) (k 7 15 0x15f12984a42668ab89cfc6ca7c2532351d3b4850344e7eb79234851d40c34d86439b67faf9412ace12c5214dd3ed71624f92327c936b986af13a48d2140d139f98e31e8ebf13e13271284e14e9216042bd478eb03615454111aaea3a9e93ae11ae61ac65252cd714f0328461abc3255e50b4e6e3246bc85512846bac556246ab27c6b95e66ac58f17))
(br 166
(br 146 (k 6 15 0x474b92068ad85910ff2bcbfbd8c735cdb399125aa841273f4f535515334adfe276aba96a1c555b4f62e3fe163fcc7154b98fc844a4b96ba3e44d1d63ac458d3b2e62a85a8b4123ae1) (k 6 11 0xb12669bc749ba7f1722a7fcac9bb0b450a18ea5670cf541071b08c7589c2a0ca489a5231d6270cd430c9b3362e45dae26a64ceca12f61f21))
(br 171
(br 146 (k 7 15 0x23295ae4ab0fe4b8976d95658573598975d92161818cf5aeff1aeaf13aa71fe5395e485a7170c3425337f94e579666dc7c5e941485fe708e155afc6d923225421b42d2f53d2351d58a822c4db2759122642c7) (k 6 14 0x5c93a9bb0cab13a9b956b789e9fa1ed72fab093a55977170c32f53a1256155afc9b9ae8b96344cd79f97ec7050c55415153591a6e36e1699a1e5c5516063a2fd3d89a2eff))
(br 176
(k 7 14 0x276d71af4727e8aa06bf0e15cc5c956adcee7e3842fe969f92e54ced81a2a2a2fcbb81c5c9993b2f446a8612909454862e1326b8ff3f42d334de2a4ce3aff22e8aa66485fe5548d324a14861226663c263a81c7c425154fdae40d0b9b881d7d8f2533f8b8a4926c31269ab5cc7879372f499c753b23b2945cb689e559066dcadfe40c8aa8aa0a7e9da6a90db4a3a1f5b27f4918e7fa9d7f43)
(br 181
(k 7 15 0xc717e63c5c8ca064fe2ed75048b8d781d1c53a8e4f97e699ae63c3c4a50f84a2a8e93f5be46ff18e48d712854148490a670a36f2f3722aa5a7e45489a2ea4a17452e709b883668aa59199f8d78aa87422f7022b2c722e8f98f1523e8bcfd4b5889eab31551519a08b1a26ff4dd1722f6f52c8bcfdc245d1f2aaff4de422c60725)
(br 186
(k 6 10 0x2663367ec7256919039fb5c85a8f0f05fb86531722687a2e44e669596f2fd0991bfc5589b4fd8e44d476b8b12429d2acacb1e2e322a16049ea669fac45fb85412669ec85fe266ff4a49d2e63f25)
(br 191
(k 7 14 0x13f25263a7ed72fd5f0a0df49351e528ea7691a57171a65f98e85c3c23ac7136d729e669da5691bfc7f870a8290a1449207b112148dae53a2e63a670a35cc74dcdc5598eaf94757c9b6b86cd1494c552140e2e283155754525733485fe1fe63a6d2b9b8c726c5894290a263f25)
(br 196 (k 7 14 0x12922f1d0bb8ea124fe53516048ba1e7fb844ae2a9aa52b127a4748d2f5324d4e2a122e87c847f88b8c95f8ee4767a449c6e21733f10a3cc274217e3ba7a4494371288bdc08ff4d5599084ce1290a16ff45dc21375d4f434cab7fa3e63af56325) (br 146 (br 144 (k 4 5 0x1371271727aa2aaaff26f59) (br 160 (k 4 8 0x3e97a4eb1a9ec548ad2c8b9feb9a3345) (br 112 (k 4 9 0x5597289cfcaf4dd0b13f4ce1289bfc5fa9717) (br 88 (k 5 14 0xab4dc4ecbdb1b0ebdaba57ade44e7e99bfc94a7ea5a0717186579671f0ff35cee469128ea7ac7) (k 7 14 0x1927715e63a2454992bf0f264cf48fa6e5bd3f9187726cbfc88d727e4ff22ff4dd1f3989d475125a959474b517a792a6e2a117e9e8ee325124f4894c84eb24bd26542311b2ac88aa97594d55dc886d2f6d28c88928abf28a63cf44747a5e8da46a86e2410ee475126b8c95f8af2ccd336e7a26f594fd492068ab3254dc5425111d559321cd7b81))))) (br 76 (k 6 11 0x4cd092126692389cfcd70de3f93e9fb2f371239f93f1723a48d174758e45d1d6988ed4441645812c541619b6ff0ff6392655849a9cb6a5c9ba7d863fdaf0f) (k 7 12 0x31c4997a81ac45fb8487c844a51d4f6a25090f70ae24de42594a118ebd1179eb646dc0c5ea076d25749d8935485492e290e75912429bdb4a3a1e8ba523358f3de29c44fdae9b95f4fe2e25cab35cc78792947535252a0aa33d555fe2533d524b7a7e87d44648cd2e563b12524ad2958e044f6a2d3b227111dc0a847fb8487c873a85)))))))))))))
(br 76
(br 141
(br 99 (k 6 12 0x10291942204a1a5a1c17b5b4a51f4cdfe849572f63b2111d2f54238899bfcab90c4c5c94ea48b6292ab21d473ba3ecd10e5c99a558cda1a2eb1) (br 93 (k 6 11 0x2f4979034f99b170c38f93e55a5e26ccd8ba9c30d47338ae93a2e10a5ea2f21152d90d26cad50e364bd2854e25f1f2ad452d52e11a3485a50d356d474feff) (br 89 (k 3 6 0x10f27d273fc53b4ce1) (k 7 15 0xca44a1c3f93f215032f45897b0f49d1f2ae8796a3fa8aff61a5c3fa6c7fa7eafa5e9ba4e8b88148d2144c9561a7c9793e8b92f55e4e12143d9aa085f612438528290cac3ca6c6523e93c6586a729234a066caac8b))))
(br 151
(br 107 (br 135 (k 6 12 0xee1dd2e39aac34942832f48b21c11c544cd5c942549634b2526cdfd2e931422a41cc8ebfa5d262f46541a9c425b29d9424f52b4648949916d3) (br 108 (k 4 7 0x2132548d213fc2867a44c4c499565d91717) (k 6 15 0x14122e812f446a84770e2588b1185735e94264c89d1475a48bb34ca7aba773323a2168ba3a8cae4ab2c48ca9d264667646492aaaff48d7a3b94321053c84812c5264f8e12c6929d8612c57a348ee49))) (br 109 (k 5 9 0x156669a69710a3b9b250a069f10344d1993a9d2314f1f) (br 89 (k 5 8 0x206a725c4292eff0d95382f6425aa5c5ea3ea77faec77) (br 85 (k 3 5 0xaba066ca9d17) (br 83 (k 5 9 0xb933489a76819426cc3c4399a5c8828cc9c8fa0623eff9ea2e36517178870b57f45cca95a32bb) (k 6 15 0x398fa364854b8d92d50e3f8898be3599d271b25aa1c8311fa390e939fc5e9b2975d91d25c2550ebb1fd263bbfc908fe6c8cd5d93f170fe242bd284b52c53f0f))))))
(br 161
(k 7 14 0x2522ae6ccf53f8994f27e1681b5c4f942588cd126c35395625ccd5d945365216bc5c6c9574ed491a4d9558d91a53e50949284d95d86bc74cd5896ac71b69f83fd5d2724689a073f6ba6e49cbb13ed31b295b5e2e284712c436d43711425ec8541638424b95e91a8eac458e0481504e17fc950f)
(br 166
(k 7 14 0xa15dbfcdb4dcb335c8eb1c63c7c23abb34dfe9ba3e44c8ea6cb9639ae81dbc29cb38f9b669a6e27b134758e2df0b4fd136be6c2e53e2e45f4b94e5594727cff6192144cb14f58e515216bc5c2751d2f5fe2f5ae174bd53a4c81a3a4dcdb8f8cd2aca393ec38b89b1754547445d62cd639174a5214744eede9f93e349431340daf39)
(br 171
(br 135 (k 0 0 0x0) (br 146 (k 7 15 0xab34e2e7f1a75f172559a73f4dc1047753c7c1f61289a3a2f56d2751d5cb1c858bb0bebe57f1e31c7e2795f3f90344e7e466fed704990a5ea5c776185ab0d669fa666989ea5d762ed0e2cc8ba1c552e47d6393d1ddaeff) (k 6 9 0xa74fd3714e599b69bc7c2cca130a8ba7ab143841ac4ab29d9a504812acfac712142ede48d1d1fd03af903a7a7ed7)))
(br 176
(br 146 (br 61 (k 5 9 0xd73fca72ad1f2cc6c8bd3c90e58b1c5390e6b9fec30fa4e91f1f51adb) (br 181 (k 5 12 0xdca8a795a451504a11866b14e499565997661c8427dae63d2c6b98eb120629cab2ccfa54926db) (k 6 15 0x49c5c63c7c5ea3aff0d743825dfe40a8e9acf5830ba4693b753c93f3fc9f3591731cd7a589daa68fbfd359089d5b53d235b66729646ada4856d4e8ff1fec7c84b15ea3a2356d26658a42bd4747f7f))) (k 5 8 0x42429d86599b71f09f6195621d77170a184a2ec722e94a428e92984a06d7))
(br 181 (k 7 13 0x9b9b71f13a8e936668fac71565dc5c2868a9f8fe284776391342db2d728ead8a72ccdb8f93f13e4bb4c90ade54aedfe25ca72ae2e2e270a83456357b5a449365ae23b3d1567d0fa8e9dc9ea3a3ea243e9545067ad72e42851a5e9028e8ab204fa9b63c950f) (br 191 (k 6 12 0x3357d474a123e6c926235436d6444758e6bd248b949b691f66d548b98e2525598e8d174709027d1c31d4d863a34a4af49d47512242d74755f23aa0c9c90c5e323fe5725) (br 61 (k 7 12 0xdb14e55b5c6b9a7172926cb1c4758e29d871f1b625d337f93e559663fda61fe24d147f484d96b86c97b2136c9eac58e27e9bb5cc718f1718e61c7c282c725d2730e3e50bff27251459e8e12764ab696d5f4639a66bc951a2674748c935e99b75) (br 186 (k 6 10 0x212a29c33d11b6d2829091770a7470962cd13b5251f33a062424299d7a4f4ba1566d9ae63ada5e99d1a2329ed045cc853b25) (br 201 (k 7 13 0x49d4f4dc9f31c5d92f1f05dbe927170cd4747d638c78b9136b94c9389f8b8c78f8a12831f4ecbd7f89f13f272fa49c5c4758e4bc7c9aa82b4aceaaaa695bfcce4fd5f4dc6bc5cc727c9d97aff0db30e7b1f0b92745c8b99c6d9871f081adaa6aabfc5625d270fac727e93b5d1713b47dfe4991f49e6a2833dbe96d6d99c7f25) (k 6 10 0x4fc63c5d370b363c7d2729ed713336cd37fa4e27ca72ce3e4fc9e936ff45d8e3fdaf2523e6b8d4ab6ff1ff171ff1f35e4b89))))))))))))
(br 141
(br 56
(br 61 (br 99 (k 2 2 0x2c4bd) (k 5 15 0x3ba9cff14e508909263bac4a72852e2f4a116cf23f9b22f55266afc5393eb312e2f4cd30d7ed3)) (k 6 10 0x335625d9429709545d7658a7c4ad86a70a749c3bbfd86b3141285fe878935392ed30a7588d23e93ec7))
(br 51
(k 7 12 0x25c8705ec84b550ce606d509c290a7e2661afc5f94eb312e1420da7c8d30d7ed331c438ff49d174f94e28453a2f214b90f27ca749c90a2666bfd86598a7204a169843aad1329ccd2ccb9172a0af58e85)
(br 46
(br 66 (k 6 13 0x12eb92a423ec34b95225d2645ac4909629f0a9282811b3210ee4aac586a714e1ff212c586b31214f92e4849f234bd53aec5e89f58b1ce1) (k 6 15 0x47c2c4fe398ee4bbfc144cd5492a468f23096a3250224c772f56221c972f49b70afc2c57e5393eb30b15f893365fed317a46962c7))
(br 41 (br 66 (k 6 11 0x58952c32425092a58a7cab24287acc8fad2368fe3b93ebb08ba1c691f4cd559665c9415e91d23a5ea1cb933562c7) (br 99 (k 1 1 0xbd) (k 6 15 0x3fc47c93589925e93625d3e25c9b234931163992e1eaba3ea3a9f5a95266afcab12747cff5facc2a4ab24c54a5d7e25dfec3))) (br 36 (k 6 8 0x31c5393e63a145f98e618b93250a611a64298e810c322d4e4f8731fca922d7e63ac427c9b5f90ae1) (br 66 (k 7 13 0x2a4a12c4771625e9764d9429743c449524a8872552745d7658a7c21d3e1e4b92a43693a810ca4a87f95ac586a707f13eb5c5d2f24d4e4b8909627f25c4b93e45d4e41aedfe29c8387aac19b41618c3908ff58acc126599363ea1c777fa4e27c778791d44d171b2abc9d4e4bb4c5392114313102cd5588744d3e0b3ac8768b8ee8711653912b933562c7) (br 99 (k 3 3 0x2348fac4bd) (k 7 15 0x2271f14e3b92eff07d30d6a06d2350e4747d53ad4e62788e91ab53f889cbce113e55abe91c9c7090eaac5d1611ab11dc9f24c4fb84790da4f926a12422daf52e1f55266afc49c5721c775f94e4facc2f57e1cc974bd174f850d84599934d292abc95fed3))))))))
(br 99 (k 6 13 0x414747d29c3ca269e8da4ea3a3eaac3ca3a8d2e45654d4f64238a82bd0fa8e94e5cb6c698e6474a61551d3b86d47479285122867ab1) (br 107 (br 140 (k 4 7 0x13a9ea04a108199a4ee150521) (k 7 15 0xd9b1a667345cd330c408e65cc0c7fa428ba1281a3a53172a093a9087439986818792c487484a62f109475175593a25cd34cdfe771762c521b78fe1f89e48533579039fa5e7fcac1e5624087f9571d1566d2754290a833d2821491a508f29b)) (br 109 (k 6 13 0x3eb16ab274b993a9c81a3b374bc9ba5c0cf1f285491e64eb1aae1fe7e1dc8758d3f399574b8a1505a6ff) (k 7 14 0x283295d9629f0fe4b82e92a9f21d76ff0ff21dc240d3e176939fe7f1769556d1940d86a722e4fa062e5175d8958a644aedfeab0ab408d22e8ab4391a49887649415e887485c21ff576347fded6916270924409b4a68fa4ea7b2161abc5395e1ed572bdfe505215dacc266b1185812854149d5e4a4b98b83b9294fc799e912b118458e0446962a1505fed3)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, true), (137, false), (125, false), (131, false), (143, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, true), (110, false), (128, false), (101, false), (125, true), (98, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
