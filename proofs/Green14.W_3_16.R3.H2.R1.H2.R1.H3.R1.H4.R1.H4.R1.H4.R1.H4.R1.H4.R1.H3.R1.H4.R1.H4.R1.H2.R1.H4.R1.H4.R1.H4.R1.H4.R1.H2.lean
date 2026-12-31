import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 1), (134, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 1), (136, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 1), (136, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1), (110, 1), (108, 1), (134, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 1), (136, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0), (134, 1), (140, 1), (132, 1), (136, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0), (104, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1), (112, 1), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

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
    ClosedState 115 238 (0x2000040080000000000000000000000000, 0x6fffb2000000000000000000000000000) := by
  exact (br 102
(br 80
(br 136
(br 84 (k 4 8 0x14f22cdf4946f9166294656a0422d0259914bd) (br 140 (k 4 8 0x46c5ed4f9b9859c8df9dd146fcb4a7a4725) (k 7 15 0x5754d4944889fc36a2a68dfa2a4a28a86a6f2d52ca7cfc6fc3ed223693d04a0d154d2d34f37d2dd492520f2d46f1231cd546ef26915d2370d25f45acb92a68df96945dc9454b7324dd69535595748dcb4d5bc9e4bd21a8da8a6993756d434ae8226d2b24f5d41d1625e95c3489cdd4d52d5da78ab1472d34d4b5394b44cd346dbf39)))
(br 82 (k 6 11 0xbb0af5e5aa435825e4792250a8b1aa41cd55990655a9ca9a862184dcdcdd466271711945d5b410abd355b090c143ca65788394e53558c141a26df) (br 94 (k 5 8 0xd531c2330763919185ab2324a45867638a38d91222daa236a34961281) (br 106 (k 7 13 0x569ec63156692c460a3459ac6518b3698ad3dafa318c13490f5892c29ab28b1bece56924f599b9252245b7121e513556fb398c8895ae1e6f1162ac8b9caa2a6a1a90a3248519a790f53e4b230575198e44d230fad343d5e81) (br 88 (k 7 14 0x4e4b6aaa90a8a42a343c9121be819c96b84969425393786509c459be811166fac90991d3463887a1290d655686e5446cab194de4848dd3595ace245155a156df29c91c269b7d11737c8b40afa2051b31cab3788daca462146d0c8569466fce569348ad1a6df3c88bd34afc6d2f37e134107149523216d22357d656b2bc959434f371) (br 64 (k 6 15 0x10728c9babc6faaca931418ea334c5190e45cacd61b4af31cbb314ab07f569be51aa4b2d64d7886559bf090f66f9e5363b828e72ad42479419af41) (k 4 9 0x29a65166ac94e5498a60c6d23084c8e9aab)))))))
(br 110
(k 7 14 0xad44af23ca125489ea8b4dbea32a508552acb590559868d2b612aca322048d54d04a1a3e2254a1dc854a98a584771131f2151a2949f0a1e2502ad2ccd214a4f95a813c8b0adca337d8b57c6fa4651b14ad54ca45352f5b9136fa36568b7236df2b5073b8b737d073494d2b462ca54196820d5fa6ad246cdfaeaab294b50d15b418fac4564d230895314ad9492d8c8e22b4a6a5a913c85694a36ca56311)
(br 107
(k 7 14 0x85166b72942cd5e8d89b2957723166418fe578bd444a550577191625289ba523da36869038f25a42d4c774d85b485411132d45a5c2a68b9ccaf5b98248c73888a91c48522446c6cd559c3c48d2546e8294a22529073556244483cb48548857add52ab)
(br 98
(br 136 (k 7 11 0x1391522cab29c94d4e52d496460ea40aa559a0a5c9c869a0982494c354aac56893a2c9754843aa5393889f25d024b5414fd2b48b4c32a36409562576934b12bc945496530f0951a41697bbe8ea91a2855d158221e913064b19) (br 88 (br 172 (k 5 9 0x15a6f94642a0ed32bc304a341e76c0ae6ab18723) (k 7 15 0x212752128d0c11be42a0487adc96aaac8c8d1a2dd231a4854ecbb2905d25aa0add2394eb44251ba10af47ed6a090f5be54ca85d94e2437e72b095a3891f2bb3b0ee34d550d1bea295a9c9832d2be537d087b7d2541c712b4854083495687a777d2e89695ed343ed643d6e4b6474d21a2049d9e6523496b2052354a1371)) (k 7 13 0x12115630d03390ab09b9cab44d90655986569e44d916388f64b956a940d043b90a13689906af21582214b2244d2234f210a8d2b4ba54869b7c951232470f4d842a6d2eb712d5ba36ab0d313f0f6faa4878af6988555ab50329)))
(br 89
(k 7 14 0x53b4cab164ad2948d069879169f8692c4922b95946529698b4a831106994cb4496223a94a96c6556186592b27d46a4446883235227111622296a528f89a3bab5865389f2448b136c329c5909a71235627917a1be1e968bd8c9193c83e94ea3468b11d48d10ad52f5a689045922d388a322c6525285bc3cf215c691dd071ecaf469112343ba2284adc8896252c1d56a9)
(br 77 (br 86 (br 84 (k 2 3 0x10f43497) (k 6 15 0x12743cab0e49717541d0d62d431f55625b1f50c7d87a4625a839ad8b47d0dcc9e421b111dc853cd644b4408fa792c5564bce45063e3ec2519)) (k 6 13 0x792448894a1ab7d15f59444a59b8a5a0a5c3c8a54492254c642c48d2f6a6d1906b198647ee654d1b31e860d63ea3f294dd4331e570f085488ee0ea86c4562ab)) (br 74 (k 6 12 0x1391e430c614891212b44da6558e503291220afbeacb2940944464794895240c443c92e44556a51228c87944b5412f29225aa5291a1d48b2947960952a7) (br 68 (k 6 11 0x4b5191a687a46c8a5ab10399495237a044b946d510687946a50d32befab58d343eb2232b5c7c69cec856a8d52c4af46a525e8c32354aa7) (br 83 (br 84 (k 5 11 0x4b8f61f54645c444b9463d93e43916b10c5a0ed350d6e3d9466195e8d11abd) (k 7 13 0x15656a14a516e1d95624a34234ca5595b0908d1c8925686b39272194ab4694a5922215ad343d2d1172f0ad9d86588a5aab9486196e3ac448d296329115645846ca5a6444a5236326111a879227101f62296a45560e2b11d485234488fa4193e42ab5a603f1dd224fab48d619e43c888a44a51e6324a4792bcbd2161e1227d20c9f22c1f6226a8fc3ca1556c1)) (k 7 15 0x41d568c840839a04f241c7c7d69a7c7113e8ca1c8f91f3590697041a06722488194811d0689a0612424e28ca8c5192e8cb0496896c7d13c49414b4720faab3c9114ec7741eb24b461c4559222aba3f412963291043cf31f44c7d146916992ea9))))))))))
(br 132
(br 88
(br 94 (k 7 13 0x5198a56df4810c5b48c5328a32312f46e4741136629ae59c3c0a32ed66ad26c46e4ac513242b5e464bd1b2061e8d0a347902a989ca9a92c8e362ed8ea118a8f8d589881355064491b5988146d42d30bb6b942b5) (br 86 (br 80 (k 5 13 0x2dcab48d0f055aeada9e94fa6d041516e2d12e450de5be544b94655a6c59a1c6391ea5) (k 7 12 0x8f2cc559a6878a524489d288f2ad1a4ae820deab24ed348ca6b4b0f12e87994a6d04d34923647869558b3aba14a5b3a4d525628855048d2ad66166d3b3cec2ecb7177234b89cdf4b8ab741195a65d5a552541879495c54129b7d46921b680f6fa46a824e4d5c788d5bb4c1e465236526aa830fa284096f454e64b1f)) (br 158 (k 6 13 0x9d94252c6c5a9a6b737c518b335e362864a2d67229d132249b345be6d14e4d9ae599422cd8e37d561d142699562d075674a54d48dd3541509a22ccd135e1e5a9a64d15526e765d) (br 46 (br 166 (k 4 6 0x1dc8534cab17655b5cd1) (k 5 15 0x5251f1a61aa8dcdd4f4fd454e4d38f90a46d399d8d543e935d0d3524ee9de346d)) (k 7 13 0x30c3290a52a84419a650accd11231bd3246d572056e2ad1e6f8c52ce764953912392a737d5046b9a34d5b63e26cd72954210255a84c535d5e7153912953eaa329a34d0a1a79a295a73252d2a6eb46294220a5668e7455db50a8d2aa929352945794aa126c1ccd53b9124dacc4895ed7246d1a683469aa3156df0f2d5be8b51aa8dc8c6fd04629064494259b4eda6d)))))
(br 94
(br 137
(k 6 12 0xdd2351f2cca10d3bd89ba84d36396a42ce45092329b379ca8c9cd848ca465ed355be6f2f1ae639218c8a329c915a89128d192cda6d513f6e894c8d6a50a32cb)
(br 81
(br 80 (k 5 10 0x2ef5e43886bda046512f9ba3c26e9b1f49921d024de465bc6c4b89e53976c7) (br 108 (k 3 3 0x37434892ad) (br 84 (k 5 11 0xa723c81282a4ababaa9a9eb748ca46409ba6511e53a34539bab511ed3) (br 72 (k 5 9 0x9713659c3c87ac29e966510cb4bc6459a3465a3297b741f50a8c92ed3) (k 7 15 0xdd26a65174b514a6d11f2567d1ad4e1f4873751e4d8dd234d35688da52dd465230e642a370f65a0440826c8e3e85246a05ba878ca2056a69924599ba6594e43c87a9cdd409441cd666594e4d8fe1ac8ca9c8f26cd327add409645288cb2d0269)))))
(br 144 (k 6 12 0xd529c535258f89b2ddae59c3c47cd7a993d4d58659c646b94f9a88da6c8c584c797a929d91b2dc899e93d94b74599bad324ac52a64f5258d98ea1) (br 151 (br 46 (k 5 8 0x288cb235a4b4c3d191766594eb5083a4a9a176839488330e7add) (br 39 (k 5 8 0x3556b1aa9b98f230a7245aa63cd494a6e638b3286363390aa511653966b7) (br 32 (k 5 8 0x6b2c6b72cc8da6e6a98e8ca4b2310f21eb39b98f35) (k 7 14 0x585394a45aa1e31c81545bb7516e918a4b7465bad34a6c9432d6a87cd426561a0a52354c79a94f52e4b9108f1eefa4650f4df665f4724dd19286d632c8b2cd6e9acf441976285664d4a5618d531e46090bb22e4648d35295862d4dd364a15985c29d6a1ab35469236e9422845bacc7b30c39b2cd6250a7c6d37354c7496462d48328450d354a1665dcdcd531e6a33)))) (br 158 (k 7 15 0xa11f45a942b335c92a9a9cebc6390c6e9a7610cb5a90a0971b2dccb6e9424b88f4acdd2cda66b06b619a628566170ca6e942375a6b0865ad45bb74d328469942a935894a6a7210669284915b89ba1f2532d4d9a8ccbe95aa6a4a1a4a92456e2b4cb5366a4124a294b38d8d35b91943d964f2d230c838c8b732ca75a8cb1871b2528dd35ba375a65d) (k 7 15 0x534aeaa2a7a9a9dc9469b546ea4650b2c9aa724d5239293550539ba94d4e52563d7d48ca5d68928916acd4a5c89354ec9194b1b19cabce47b27292ab45693653b544a534d54e5250adab8652869a9ccd48da94664d5292469ad351b26a9dc948214b1b19c7b4e44d94ed52786996b2529b1b1a65ace44493653b54bb4b))))))
(br 106
(br 86 (br 166 (k 5 11 0x3449194947cd94ecb36995647cb3879e443d233463e3591e59a3448e3e5251e65) (br 174 (k 5 10 0xaf25c4a53991a1ea59e43c97463966408c7204caa31916991a55c4c87) (br 146 (k 5 7 0x2bc8f9672f23287a1c23502449b248a8c8f91a4d6fade9452371b21) (br 182 (k 4 7 0x1792cd5e2e2c4c65b265a1f35) (br 186 (k 5 9 0x57d0f52d9d2569cdf5910f48fa9690a731917d674652d5b2a4851c64b5195792cd5e43d9735) (k 7 15 0xc89918c8f3592d77113b4e6b2a8a8a2e2bcb12abad5cd695910cbacaf2a2a9319cecd48c8f3951575e54991a6e1bf575e5498ca1e25cbb37e8b8d1511c902466e237d3b46c87cbcacce68b7d3222bd6b85)))))) (br 90 (k 7 14 0x125134d91553b9558fb6a9295e6c8cb1968923cd72cc711e44ba44aa8af9ab44d93edf45595e25c43a64916589928caf598579963ba04712454e28c48abda225ca3344d9146992441a1966b8cb59a3e89132538fa71344913643a1e4d92645a268d11aeaf3651b6d) (k 6 12 0x5347d24655a341546d8cb4a1b445216aa32c8f26cd7328519567d3c9550f479ae8ab34c79a682bc85918388faaf2166ab30855995e6f16637a9d1a990235a26594e7dbe8ab25d0f614351369aa5)))
(br 148
(br 82
(k 7 13 0x56b2d86578cb598b38d8cb2bc8fab5022bd8f0f1419d94165a6e57aac6594156c8c28b2f46cfa32c9a1f44d9c9321973d29cba1f45d2671a3691ab51062ed0a14f4508f2ceae53cf53f4ad416589ecaca7504df1675746c8dd548dd167655ca74ad69504408f2af95264533455563edd)
(br 76 (k 6 10 0x4b9f48d25ec8923a0ab44f56e234855984b95259b2d3b47d5add15944d1a554ba2dd1b2cb2f6e9915055ac50cb2ce7a6293d5155a25f65605bab5) (br 52 (br 98 (k 4 8 0x11a912b456b4cab1e456b3a3e956a925edd) (br 104 (k 4 6 0x2acbe9baad15a8d2244695691) (k 6 15 0x15d4945790b4d15e8fa451a32b223834d5753da091f4ec8f94d46a04f234c9754ab443d2354887a46ad48b2cd711e46a244793d25e8995c89e2d5f54912dd))) (br 98 (k 4 9 0x47ebaa32d48524a42a44495454bd22ad1e4dd) (br 40 (k 4 9 0x3594625c8f1e85a2e8da469bab5) (br 46 (k 5 9 0x2a4b533ac0ab44d176638815a9dc0a72a6ca18b756a56b2c85) (k 7 15 0x479ae8d0b3a3f0f3c88fa76429e5a65590f34caba093b166c7976b592e5ba471f2144be3e23966af46ab42bb1f23d022344522646e2d5f54b74569121bb3b47c8546b441944195e31be8af636ca32c6b22c8f21c7a168da146af23d1f5684f8cb519c4ad6e857c953911f2be8a9aab51ab5)))))))
(br 154
(br 70
(k 6 10 0x284d90ad97afa43e9a929beab14d429426cd4c6f9179c94b97a9b450abd64cee0571302a8e34364a1568bad8df65e59d0f52d131b2a4cbe9a284af5649d95ea34be4b37)
(br 82
(k 6 11 0x32ca323cdf174a09911ce46878206fb2f9b8979977d37d79e6850cbd5737f1a1571921ea1ceab443d37979966fcf41ce464de1f4d)
(br 58 (k 6 14 0x1121488250ad4c519638922549422a58a4c8cb689f46c9a24d1742bd5244932429a26c9435d1565091e4be6e639a33d142549a34d) (br 46 (k 5 8 0x1dc4f56a56b2c853644ed5a5a8a6aad5351596429b299) (br 40 (k 5 10 0x32d253e8714971ab52445994e508fa9913250d744d16b3d) (br 34 (k 6 12 0x5067aa5a5e908cb8988f20ab4d1364b516a62a9a6c8a14e4d9368a9cf48f1bea6c4d211424ba1c5ab22a09055a99) (br 28 (k 5 11 0x35a0716bcace59ab44cb644c89a568cb3ead456b4432d5ac5) (br 22 (k 6 14 0xbc8fa47ab4d70871e55aa136423d5a42b4456b1ab6b7ab51b40823568437d813c90f2850e90e35cd0ee4f9022d4336d10ea5a275d5688f2869a15ead2867a142b529c7d4f4da99) (br 16 (k 6 13 0x14269ab49e95ab5364d10284f2408e23d184314ee4f90265152555690a142ad364da15e65ab4a119642b14fa99) (k 7 14 0x41074f248841448e2364a132caa0de772a49f32ab48528a1dcaf32c8956843b1d4232c85629f4479ae508439bc6392d5a6c9b41f455549b232c51c944bf7a929c5391973d5a90aa689a0fa1a89b3b214a10835e4878c8caa096a50abca08ab8cb2d5a2da9eb2cceaaeb391ead4ec8515aa116ad936a0419457942c72ac0f45799485359428156831cd650966ad18e508a140ad4da142ad1b49a15))))))))))
(br 82
(br 166 (br 145 (k 5 10 0x55d0f5a5632373f04aba89e3c9362b49b51a974126ea4aa69fa3f3925f21) (k 6 15 0x9b95663acca1059c3e5e9c8acb5aba93b55e7ab360cc328e6e4dd7354e971b25e9ba731725f1314b44d42544a7d05496e94b87c7c584a4a8a9edf48fe1d5f52dba376aa59c63c7e1f21)) (br 178 (k 7 14 0x34489ab2a5ce589584509a27114e5d0811466faad5331c6596653c6e1ea58b5166ab286824bd398ccf58d2c24e5555845dbe90a8d11e2ccbb142ab23ca32165e5148f24e51aad964ad1f6f949465415545994ea798baacf636dd) (br 170 (k 5 6 0x14f93a6e8ccf49c9be46d199e91a4ed234ddbb59) (k 7 14 0x10f50b223ca3252c8728e820f24394741c6ab421e5e66546a586f9572b52d1345d1925ebac8445e5f37acb74c895343d1350abe265395aad24dd276e8bb8c8cb25e9395e65aaeb359c8f2b2c6aa2c8ad2a1a09134e52746d1907d23ca18daa695d07133d25ec8acea58351b4adbaa724ecaf5258958459ab4a19e82ed4b56cbccb25edf46c2329bcbd5746d5b3d6249babea5a4739273612928cdd6b37d))))
(br 160
(br 70 (k 6 11 0x2d4d90ad5b67247dbe48d1ba6a8c4e4ad51e442c256c6cdf4ad39aca1c6fa9b67246beadaa2a7248e9b4b18d2b57d28a47db56e2a4d923ead2d56d4096f91851add7d15aa7c8e9b2f) (br 58 (k 5 7 0x2acb3132d90e24f5454c83ea0672b50faa91bac5) (br 52 (k 6 11 0x3e8aa42aa4911b4baacea5a5eb6a7a1048f5d4b6d9c8fd2d3da688aad3641ba7d154851b53db28a5947230ad97a7a51ade9a2b2ad5352f28f2a99) (br 40 (k 5 8 0x1b55d4cb64ba8e2b2851a96dd4f5321f44d9cad4115ba1eabac5) (br 34 (k 5 10 0x4652b07d2b54d5bcf4d68ddb2a9b2f52d8f29697c8c6f95aa6a964ae7a978f281) (br 28 (k 5 10 0x4be3eb38faad04be3eb38faad18df4d915a9ead436a7a6c90a37455166ad1b69a5372a99) (k 7 15 0x15d5553d27b590cb4e45ba472f3e90a28c595a8d93691b31d619ed943295d56e54296ad2146d918ad3756f4d0a147d5a6c96a36851ab4dd36485aeaaa4be7a312baa72b52443e9baa92961a650aa454f05512cf19a2ada9eab4d9be8d9244284fa6eaa48d9469e8dd1b5326d53dba96d35e72b5b2842b74549224d1b452d2f8fa7a1a71f4bd23b39422851ead3669a81)))))))
(br 76 (br 178 (k 5 9 0x27ac68ba6e91ab5119aeada6eb14a2aaaa8a42d90b75ad236e9b34d) (br 184 (k 5 8 0x1455b55d2db250a2a4292b4ca4a4b235688fd15bb4d) (k 7 15 0x3cadaad1b4509b242d7450cf4dd0d94ed4b4ddba92aaa11ead2167a524cb2153b366ba5d236a892f46e8a9cadaaa89db14af2b64a8d2ba1767a6e9d412cb748c652055a11e59a1eadd2891ab51a06591a1e2bda6ad50aaa2b45d5548d5492f46d1f25eacd248da26aca5f3d6ed34232c5aeada5a9395451923345615755b525569455b5556e897a26ad174dda6e546c90a364baca8dd3a9553769b89))) (k 6 14 0x92acc16ed343d238f9374fd39a48d39d9232cd5ead35c5163e42a76a49665255248b748f8d647b645d95e5b8a31ad02a1149495399191b485bad1)))))))))
(br 107
(br 135
(br 89 (k 7 14 0x2dccb0b1aea9652d525745e9a28552ca5aa4921223f93c8b2d46152cbbaa4ac8863fa145b1b0832d64a2b3238d893cdd29516222c4dd364bd2a56e29ca9364bd659cc97a4e9b8d1364b52a636214a92c495bd88da1525a58b5214a91591b2a57b52c6e2d4862a488ad4d12c4e606f4c8f71b495112424aadd16ab17a22c99528f24a879255423f9624f5214450a284bd2355ed5) (br 101 (k 6 13 0x49d2302ed75875047924a77c7927bd9438bcf42e72750d239ed9c418e61064f618449cc7b53830ec6d58e7676dd7b4b83b57cbc495068b917a18a725c9b1fd8630e4721) (br 97 (k 6 10 0xa1a6e1dd9d8f5ec8b0d26c97ac7af62d4bd458d98ba645156f584ca0776722d179488729c978db0452a3e4a9322257a2f54e44556d5) (k 7 14 0x9298a5ba6c5398a5a9ac7b1aa5395e30485495114d98c2dcbd25ca12bcb545888a6cc625e909125aa2ca7430b12dea68ba222f49b13654adca72bd167313d5b6362c4b7306a6318ef23091214af5b86515d8256622294a726cc50d94c9365292ab7242bd0d6af45a0c4c879224694292e54899495113556a265235791b4458a14a549433d1aca1a472f246954856eab))))
(br 141
(br 145 (k 7 13 0x17f15363d365dd8c56e7aa1d644352553543acb024b6c757159a092956e961a35b52e7b27282688bbb596b506ae5ae965eccb2eec72f27a2ceb33710da099b5ae5e2467a50d2f141526b258a429798c31a5e35996618ef4612a3582613cf4b11774b4871e26cb12ac4bb2d3e17b3d4952927aaca42b4d2527506a74f) (br 89 (k 6 12 0x6c952468a937c640ee9932d0d3554aac92f25622b50da46a7aa5a5e9092a58a84ba9370de9bd5e7a97a4229696dd159a594bad848d04a72d4c31ce5ea18912428b1ce0e2dcacaea9e92a97a2e6eab) (br 97 (k 7 13 0x52a2223c754957b0b68b27e6e970952c5414b8b622d4347d2737897d3c894f66e4f65a14aacd6c8b93f43a5ad44b91653d173b88b2ed1e4b54b50cce52d37445aa505214b596ab26e50e9613c8717a43cde7a29eaba5cab52e5e90c640fe3998c7722d174784aa958f2c5115ad320774bcbd96dd) (br 161 (k 6 13 0xde4ba6e8b19c4b8974dd165318a5e962632a68b9cc9ba967b0c664d07c795952e9290a2ea98462c53d484a639aeca6aee4ee0e3662e5656f52c4fa2eb19baac2831755e7acb) (br 57 (k 7 12 0x2ac3795b55a2d7b45c1b3594f51625cab26d3e29f2f564cbbd8bd3646eb2e2f73116bda2e20e8b5ec4da7d17b9ecc8f8ee2ac9b4faf68b893edd17b1e4c4dd7f5bd1f458ee97a2e25cabb1e0c5aa964b9ba32cd92f6328f96b2dd214f65b53) (k 6 12 0x588f647a42bb19c8b187a7a4e8fa5c2c69e83a4eab12e197415592f6e92f9686f23e3d9769724e83aaea64852d4bf4649d1f45d2fc98ab37519c1865ad4a0aac9ea5edd25e83cb519b998d37))))))
(br 147
(br 145 (k 6 11 0x434b730cb32aecb15ba99579495d2f53d9bce468a6ea7aa29ca5aa0c44a0afaa9c1ca0986a79a25252d4f61b2f15e2bd6a30d2e4d5294e51a2ad42d5) (br 110 (k 6 13 0x20cb327a90a26b5b2c6585d4b97622ec344cce388f65990a18653c5c9f2cc52a6a4f09e974c8b35bcbc30cb367d9160d754a89b2ecb358847b0c672ecb397a27110cb2aee6c9a26b1aa707) (br 150 (br 137 (k 5 7 0x32c9495365ce4b59a32f2d6beaca5297b070a75ae8b11) (k 7 15 0x22c4f27cb9a1a5cc8b55942b32d6222b516e6c916ab28567931665090c156b397a7a5368cd1a7a631672733d16aa0ad72f52ee64353723f468312f609329ca4a15647cbe2265b0c978b1b390d9ea976327292925a599753)) (br 155 (k 6 15 0x1130e65d8f645966b516c2c586a9a26652ae4793db59bc60a22791825aa4a0b15ac34bd88a0c5aa7292a34b70b1256a659a26a116e9288f2de22ab) (br 160 (k 5 15 0x272949074e52555a3446a8420e46a4b8d2926ccd56197a964a96250df4a59635d1433d16abd) (k 6 13 0x494929672f12a899394ed3d37889c1d4f345214f66a30d6244e3e514acb555325f29a58839bcb3aa694ab29ecd4b147c6095383a7b4bb989527292a0e6f2c49dc7c83a5e92d2ebeb5))))))
(br 93 (br 144 (k 6 11 0x375194b52327a6ea5a91d8c97a463f84f1fec657eac91a339f32abc9a292a2f9316d436465093d8ca5a22cc36ed5c4bcc36e8bd3763241e5b6f0a55e8baa6a7a41d2f4965a41dbb4b) (br 150 (k 6 13 0x1134f54b17b5a9a2b5a82928b5def266dd675eec6a5cbc28373a29570726e94a1b1f32a2c68a4bc91d9d3d86a6e1d9635dd1f57) (br 165 (k 6 11 0x354b14a5254d5410d252af448daab09576d24a91a533d2834d26a9ba3e94a5e928a14784b91eb52bcab464996a98345) (k 7 13 0x44d351bb1f465231113765e89a3e8ca476929ea19259babe45d29496828c897aa6a7d053737519a2dbc8ba4a8c91948ef75d12f41d17226a9c7d5d23f5f5a92f0b1a0c5d564a5ba91d8c94a6a272b5929378f91f509ba516325656d4be475711f48cdd4aa7a47d2343919375235ee2751)))) (br 165 (br 87 (k 6 9 0x12311348d321cc8344cf6495374287348d216aaac4a92d2f5a360e423582b41c71215068b0b528532428a1345aab3) (br 57 (k 5 7 0x8f3b93ec326c356da5b7024f521a7877a2ab28b) (k 7 15 0x3b856378966091e21b0c5b44c6b1aa47a0c7b1aa47982a9a6c6a9824786aad46cb04b6af686c98bd3052db9820c970dd1eb529ca931425d1ec12aec619c9ba3c55c1ea61b28f97a34a6454c947111ec11565a97ad561855a650728a90b55668b))) (k 7 14 0x145b9cbcb350c9bc4cb108b5a94f55941afa47631a327c41a868b32cb397a7b2d27a4bd1f4ee5a8ca472123296a424b6c68993759a477b0955aa329196296923285194b4a1dbc8590937374a1c651f17b618c39cb66c98d5b98ddb1cbc8fd45230bd4f632436464bc856ec844d51148cca48d3747cb52f57))))))
(br 137
(br 147
(br 151
(k 6 12 0x2ce9faa2cb254c5284b30b361d6ad18a4d9d5b619a26f99bb5cb49e94556d514fc5ed265b5f17d9a935a2a1a15b9ab0b512c4bd9694f665598893d51652dd1394ff2ac3939546d6355a25469f23)
(br 101
(k 7 14 0x13d0bd4470f2d2d6151aaa9c7f30caf5adcc54e5a4b6e6a10ae987614a4a2a531196a5c889535f5714a51141e5aab27a595714a56b28aa8c465b5f0a9cd52d8393f4b6222bed69cc8c2e761157075ad239a97a86a52514bd4a65a284b39e92d48e7e2ad3f53d594a622dd)
(br 111
(k 6 14 0xd115294b742bc911cd4e379063d8a121462abd0e29c571cd294353e2a4ad47976d312d5692d565116eb0c514c750894cb4a1445ba9b)
(br 131
(br 104 (k 3 4 0x137135a4cb4dd) (br 90 (k 5 8 0x23ca731c4dcc7889aa5eacc4a95a50aec1ba91889112048d354fa5295eab) (br 83 (k 4 7 0x18a279665e58ed326c398b654d8eab) (br 167 (k 2 3 0xdd2ecd3) (br 181 (k 5 10 0x2666ea148cdd06ab64a1599525e9625788f2858ed3) (k 6 15 0xb3aa35d18a6e9715653757d53aeefcdf85e9abbfae9146e9454e52dae984629663718a531426e8c63d96621caf69e8c6e9113752daee54152b32bcc5ae9bc48d2d374d331aab1bebb87))))))
(br 106 (k 6 10 0x18668a739314e508a7cdd239cb268f2ba8b9ec918bd2bca72cda7750b369a6f6126e14247acc57a9da615e3fa6e47ace46619376b) (br 136 (k 7 13 0x14f30cd11425a94e26ef256d865e54f30f4e8f0872956a4db0ea79866894c285322b56a53a9e56c91d4587bb1665cd614ac9b2cef213256aacb35a8a72cead94d8668e4c569a25394f4ad376e857ab4a1374a2a5621ca6a76989bab4ade5d85584d14ad66375376b0508ff5dddb2634c9b376d6167bb64d6b5a94e7b) (k 6 13 0xab1a626c7e2e96b5f4b1565292996b3896b4292d2155548cce4dcf62a6b5a532d5f4d3554b5af261c8d1e18f355ad2911e5ea53234dd8339)))))))
(br 144
(br 131 (k 6 10 0x48ca2956af2926c8995e8b5355612ad5f4b0b38c899918a745d566e8d52f56ac729e8b9a2bb25617735356325a9ba65b7c5aab24b53db594e6f939a7a2e91a56d3) (br 139 (k 6 13 0x4a55e4898627a56ce4c13556150d574b2976926ab2b1abe8df29e56ce6da295359e8d550d6b5ec6452d5a285aa284c56fb4ca693b6f996dd) (k 7 14 0xa6cb53d2cebbd0cc7d4d2b286b0cec5ea1a9689cc652d34d4e2b2cad0cacaf3395aa9a2326ed6463e3c32d3d8c9a66eaaa96cd4969baa56f8a1a72b0cd565534d568cfc9cac234d4b1ba77bb8bb52cdf34c6e91ca595c6f99677b39234ed495952e28aa9c64ab27650b4d4f4f2aa29c619bea6a5cbc94ea1286b5968d52737d63d356989ab7d4332dbb1f)))
(br 150
(br 131
(br 111 (k 4 8 0xa5a76958af451cc5be96a1ac28f136c7) (br 104 (k 5 8 0x26e0c6a32cd574b156bb58c14e48d2ca5aa248e1d5659976c7) (br 83 (k 5 7 0x14b2ac5096a4d839d0d7352d56c716b63ac2c7a8a15f7b15eafe4e6ed3) (k 7 15 0x9da969bcd511052a84dd2b695b4da763895a5ec7558cbb08bb34d9318e6cd2ca59b94da28598de6e9a6c758d45ca8ab1426eb1d45c3a64265665e9622655e2cc9f26d8f6b0fe9c88f2ac31532569833715659976c79ab1214b35be857dbc9dabea1a97371a745122a2b1e52b1e22588c732d7ab5))))
(br 155 (br 151 (k 4 6 0x13970db76ac30cc75192f6f186445a2bb) (k 7 15 0x1e94b2914a9fd24639765e46395f6b5769631f6fe18bb35f4bd58bb52f2616294ab44914c5d21458b2a94a670e153585458caf26ccd565534a59fd0c61d6b52a9a5ae522c5295347b23efb3914ab59615aca294b4d9ab04aa852922a126cc52cef22d57f15a53c38afa72a6aaad331ed62cea1a1aad26cc52cd8625caf296c734c5c58357ef2c3cfd4e5855f10252d35a311)) (br 143 (k 6 13 0xd30975195e5d9676f9a7292ce4d897b0a3c50d2e5aecf532529facb0d0a7a193557d65b0997a6d144c8534bd4da64a750976599862cdba5a9a6c7) (br 159 (br 166 (k 4 6 0xa7344ab14ac0d85532f345) (br 136 (k 6 9 0x15d37cd11beae94e8f2ba6894eab1a64b9816a4a5b3b0e28ca553c34b0b7eaeaaa50859a66cec71555a9bf45) (k 6 15 0x5e569052ce4ad3058e31dbe97841ddda14ed8fb0961a99614be8b351655755554cbc9bf619ae24bca8ab118eae94ea9935294a7b0af42deab585459a97a584c12f71e54e4771))) (k 6 14 0x15328ab5ca4a5594b48fea2d34a5a9a95c44688a3b1827387539a2ab156b312ec3638a515ac321a63b457630ed5afab1adeb0a1b6768cd198cb394e9f31dbf2f)))))
(br 156
(br 145 (k 6 11 0x2ba5a9a661cd1575539f8b5346dec70a9d767e9716b6393d4ff0f2f15d4aede2eef6574bd9f8ae8d9b5a64b530da7370c72ad7f54c5ea9b37ae8ad5b5874f55d5a9371565ab1da307) (br 140 (br 136 (k 4 7 0x14b34cdf31d2f4fcbe97b37) (k 7 15 0x8b96ab5dbd4b14a142a59ba5eb58d331cc329efabd2fa5e92f9ea8a2db4b2fab6dbcdf4becad52c2ce82aeaacb2ccd111a3ca84a298e3d1a24d0d562d45509f4c591e5992f4fd4f50ab6da1a74f54d2fbe8b7afa8f27e83d4c4394ed531d7a2e6b29f455516bb35)) (br 105 (k 6 11 0x81564be8de2046fb2a225169b1f0c736545a5a7e5ce3f3522e83a22534b7ad6a7a7f594466e0b1b7cdefa14ca75ac6737d07b9cac16b3756a7653d3b5396729) (k 7 13 0x59a7f2f47d291a222e2bd4697a85290a1bb94658ad45098a97b7895a3e2ee2e53a84b5129cca5ec194e95aac28aaa2d8f245ca7509594a56ab5e4c5a888a8cbb50ded8e2ca4aca56cd654d4451f9fcdc2ad45366da2776d6454f5cd5aa697a5f54d5ccd916abd9b94f4ee5217ab6ad63f4b))))
(br 165
(br 162 (br 143 (k 4 10 0xaea77110ad3551194d356150ca137537) (br 148 (k 3 5 0x8babd1115d88d3d3b) (k 6 15 0xad574dd16d56d5d9aad6a9c1c88b36b5aa7675bcacb7c5d58f50d6b9ad3c0d5535438133a6f9aab5aeb653666b1709ba2307586333b182becf55f))) (k 5 12 0x6fa9b354ec2b3373546a95edf9aa7aa9ac29dc646aaa72329b1f))
(br 168 (k 5 10 0x12f5c54d14f9ba5f110dd5366f350a6abb2b30eaea9f234be222ba97adb598c8bd5267a48e6b3f) (br 174 (k 7 14 0x57d3b45d4948ca6cdd550d95666e16f9bacf4332cb3d3647352473d26a444c1639be2dac3e4d67b0aa69e8c72f5619586ccd5599bc649ba7a3326ca3f375ce6a4345be6f355f65620e6ca86adaa6a7cd4b0a6f3f1619fc453d4ae3223ed353cab4654d5ae5345) (br 177 (k 5 9 0x1294d4aaabe4f529a2b7431e3e8ba569e95f9fa0ed3135b398f23) (br 180 (k 5 8 0xa7923a6c4488c646acf44453d9ba5247d29698a19969dca5076e92b234dd5b63345) (br 183 (k 6 14 0x29b234bd5557d0d4ad491555b488e35530eab3dd66aa4c645851126ab5d3d5b57c9b9bb4354c2866aafab288cfc88a873b8c97d1aa659beb5c650d9589aa23373765e4bcc745e5345) (k 7 15 0x1673720e88c643e96a61b7415a5ed654ae1aa6d9d435ae6e47d296ea32c71aa2d7374a55b4ee224ae0ed31354f494df5baaa8d3af883ac2a1cd4a1a229ed3cb3cae32df0dd8fa5e344609aa9ec5ca6a8a9ecae6e4debe15b6a959638dd2f56d5d6c250d11a2aa7351539a911376b2a4a7b374ae325953529aaaa6a8cde49ee1cb3d3c436ce3ab46473f)))))))))))
(br 97
(br 147
(br 101 (br 144 (k 4 10 0x2b297aa2a4a8a9da570f26a86a525eb7523) (br 151 (k 6 15 0x6bc59a9c878a4a827310d7bb988fd188fb5a7626a9e93c8fb1a47670bbc3cab12edd50487b9a4797156b9abe5453b6ea475b167554c56ea474f) (br 158 (k 6 15 0x29e43d54b388ca78d52465db390e7d092912ab1fc9f21ece1794ea79ac2ad23b3a3c46d223f95257acc96e750d) (k 6 10 0x12b2b4b327c4956a9711e86c8ca70ad29dba919454ad4f2ab3548c516c28dd05393cd64879ba28add48d0f75)))) (br 89 (k 7 14 0x17ab548cab256298532b4c7ab864ce76715cab4ad0d3384db74b52ad1f1116a879572535e434abcb94e31cabb383f97baf15686e5c2455621d8e5ed9d5a47cbc2ac46ab839edc9f9ba3f1b16a36556d5) (br 83 (k 6 13 0x18e1d93e25cdd0fece18e1fd9ee634e3ea78c12ae562a447110538884b98f11ab96797a361576733897c3cd3389aa5b1214b91a6eaf46a9821fb2633a5eaf) (k 7 13 0x13e29b5e55ece86ab4c50d32ac53569a26ecac21c9f5689f6e8abab4df375071f1565e92d2b6959a692c44bd1a65ac7d5a6c89aa83112f4d92228dc7c162891945388a7a56cddba3652b47da28f1ba918b19690f25c8895add3166e14d5737ee62f4d945e9e2acdd9590f25e3e9b))))
(br 162
(br 110
(k 7 12 0x14ea8b1d0f252ac96f52e5e5dab425cbb97a3c4ed1f568694cd0c4a4a54784aa943ba05331b25647a862574916e9e132b111e41ab4bb132a58fb7c23c9b2689b2da8c5189746cdf08f4b8cea3528a3628aca644526a5d0a34c8baa55ab2c23c9b51a3646d96d9)
(br 89
(k 6 13 0xa5a3627a56d2cc72bd2b9b888a6ac746e3eb520c2648f35516338fe57888d2c56aba96a7b371bd8f19056cbd8e132479ab378daac21c6729ce6639568d84191a692bd326a9970f)
(br 101
(k 7 11 0x1e444911a7a7a21c79a0ae6b491b47ebeb516750e5e4ad678fcb455e2e4f69eaf9218f92137d3d56637191436bd6747c37ab89eaa55d1cd4e4f4a19128fd9c3b18a8fcac8fa7d2e15d9aad3435bc53a8757125a1d9ce1cae2f0f)
(br 108
(k 0 0 0x0)
(br 98
(k 7 12 0x8d1d44a4921ca72b1122469a46113544451948d271236569e42c49f26dbe2349b21c5d2c55a25d1e2b4f2811460954b9dc6b26dbe1755aa931e9aaaea49358f897cd4819694d174ad4362223651cdca753c1e5031f2d959444d299)
(br 77 (k 5 7 0x29f1118e8bae6a796c77132af91a418a98790f37d56ad) (br 74 (k 6 12 0x20e8634c77358d386cdc2bd2d3582955e9d9af16a1a1b2b0a32447940883258de2c71e4650f52841c3e231f292968a58f8ab88a3c2ac23888d325cee34c8d25d5ea7) (br 71 (k 5 12 0x11a699372d4d3a492f9686991a3b89a8112cc79bd352963e2d4ab20c51b4e22ad) (br 83 (br 59 (k 4 7 0x9723552992946995e4191a55ab4d5) (br 87 (k 3 4 0x43c8d15a54b4c97) (br 136 (k 6 15 0x418fb678ca37375cc41d0c569a64192e8cc7c2a543879064bcbc2ad5a8c81d4f0ca36a5a868544188c4b956419a63f) (k 4 8 0x1675cc25f351bd8f294b71f1253051b28cb72d)))) (k 6 11 0x10f2bc5d9a621d5e8b91b31c4695243aecaf3bcdc9695e34cab3bcac6fa5e37d1b2ed674acc7438c734d3e52cdf21d2f5786996a892448d21d471f))))))))))
(br 167
(br 141 (k 7 13 0x1294bd394849ca42754953b2868f91e32d2e1de6e1253b538974dca71de8c4799628677bb8659deae21a779be3c25d3b3b88f344765392128d977b26e5392e9f196a59b24a5ba32d6a36eb7cecd99b9a71710d316b62f876a1a3e146dd4d8dd234ab19da28b) (k 6 11 0x32e9a868dfaaabedd2aad32af231be37daa55c642aacb254ad5aa6e13d6aa6f5737e3223d1f23ea4a9da7392aa2f56d6f55b9aa7a2caaaca56127a5eb56434b))
(br 172
(br 135 (k 6 13 0xb3a86ad37c2b4a3aeb02279be4bcacdd26e50e566ca6c1bad92bd3231c39abd5ab32ba4acb3579672da9c5bd1b4a62e37eae122979cc612bcc153839a36a5354b53052ecb) (br 144 (k 4 9 0x13b1439194e8c8cb6ea972f2875711946d9717) (br 165 (k 4 8 0x11748c45cd9a19364dd4e59ab71b) (br 168 (k 2 3 0x13748cd3) (k 6 15 0xcba0c5d572af3712b9bc8c9ba2e53b4c4954d4f4506baaaa9a86a7a2dd253b21a56a9b111565a9a6d99b8b54dcd38b9bf1b)))))
(br 182
(k 6 14 0xdd8fa5668936c70c734e3ea765d6718e6aa375725ea5a36df30eb390e47ca7638d546eaf0f2729ac5c90a7aa592f29d170cb53c3d564f54b59daa4f453aef1f2cc9ea23438d92f4856745e1b3b)
(br 187
(k 6 15 0x5ed6731e5e63d678fa572d1a38fa575f2ad1723e8ba36dd2ceafd2c257398fa2ea5b4c95a368fa970f236518d525648a0486a5aa52f695a4b1197859c3ca1c6e7a2cc59d6d2b90a9652ecf3b)
(br 192
(br 157 (k 7 15 0x3548d14b468eac4d345eac4b2b126ab2a86a9a364869aa5e9a5890e486ca4b1bea944dd0d2c4bd21b2952e842977d655aa58ae38f24259d574dd4a2969a1bf7d58b1e6f15753642a8a969c9214e54b59d5696a6f352ae4965e4dd1fa5acf11) (k 6 11 0x135c3b6ecbc7d6f59c6ea3691d5c31e5a91a972f14e4d99755d6752e3e31cab95894d9d7b18d2b65c3c699bb17))
(br 197 (k 6 11 0x48c97a3f3b13653ace59d7b18d968f8ab9beaecf49ea52a4aaa88cbe770f2868fa775116a8f9a691897c64d39da6f390bb5bd176e9a691a1e435194d50f34e7721) (br 202 (k 6 10 0x96a372f5d42ed398fc844b65f6712f96a36df32eb3b0e26d8e4391babc3d1726eabaa29ca5a4b486aca96a944b55752e8492c465e1bd35909194b6cf3b) (br 82 (br 207 (k 5 7 0x2428da97171aa8d9675759c26c8f638cb4b94b4e54e47e2f63) (br 212 (k 5 11 0x14b24297d0c6b5e453acd1f434a5d9c3746f2acb5638958e23bb2c8f26c954b94b4e54e4362f63) (k 7 15 0x47cabaa29caaa8695796cbcb12ae5d9be8dcf487a2e8fc8446e6e8fd2caba976723e55ca7979629ea42b3f1c21b1f4adba43d1f4d91f6886652f671dd962428da5db72cf4b1568bce54f6310f638cb23c9526d2e53a2fb3))) (br 72 (k 7 14 0x12f2aa689aa94c3c59a868fc6c94c8497a7a4ad1f26ca732e1ea594990a376308ba6c2da9ccb879178d897e4c8fa5f4b908d52968da42811214f652589bd8f27aa5ace90cd5119def496ade8daae6f89b31c8b87a2fb325e0b6a732e1e55d2f45e362479352d6f9089eace90a042cfa1949bc6ae3c90a5b3544677a902da9ccb87aae52d6f90a368b92910e8bc3d2d46e779f) (k 7 14 0x21e8dd5c699bac725c6ec5c5897a23ead28ccb3550223462ca49bac4de354992f5411bf1e59d294352588cec87a464f53597a3ea592f8d92f9ca2e111496969ecdc55e232f27b0f0b3a5a5e9ec6d399d91b1170f45f662466ecbca1c7cb3d2d1714e25ca765a3f0f23f1b17624a8dcdd1fa5a7ab38814465f3bd4891c3d1f4bd5725f4b1bf3946d172ae53a7a55d1197a96b3cef3e7d))))))))))))
(br 147
(br 77
(br 145 (k 7 14 0x4d4abadf5d65587222d127296a7b6b0bd3663688aaf4f1622eb1b444d9a7a438b26a9e9354f69f7329286a7a4449ec6d4badb16b314ac6957237bb21a6e8cc6a96e6093c5d2ae6bac90d4d7060da3fb1a6cd650e5753524562152a4c6d399ecdc9b93d4ded652c9a97b3dae8b15752d5b5552c73da0949445210a1a4a433da7c1c9aa829ca7e3450f9e95e53e42cb) (br 89 (k 6 13 0x3c83f90c6aa7a8b43a5a3569658a8521037c6c7b2dc8f41f6e3f93e64e56ab0b152e222969edcc9ecde36dd3265baaf0f) (br 65 (k 7 15 0x315ba9b95687d64ab96e3dac53d2ae3d9bf4b21c588dd2ac55cdd0fac90f90a975321e5892a438df9ea961076e9569ba1f5921f2152ea7c324a888f66f99683e8c2829ec3ca14b56f408dd9494b55a1b6321a509076e95783) (br 57 (k 6 12 0x31cab43d1715632d3752dba96a1f531ba55a1e4bb165399643e3e52e6f9325a8f8979be0c6e8dd43eb2374972ad0f18c9f45d623767a3548bc6e9773) (br 49 (br 185 (k 5 7 0x18edd43d2d29f4b0dd2850f588ddac91f5269753) (k 7 15 0x509566ea1f594844ba1e9ba0f4b0bd2eccb3652131dba32e1e52e5b6315632dba32e1e4f65bd311b41dba968cb87887d652120f4ba9f0c32cc76e92e4f65a41e6e87e8c2c4c132eb29093741e9621f2b52c96c1d5b47ec79313d96a6e37dbb83)) (k 4 7 0x558bb9ba1f594b496a6eab8a14b4feb121f21))))))
(br 87
(br 89 (k 6 15 0x9b94ecbae75732e539ec6732d07137889aa354c783d2c5a8d52b696918de879077519683887a852334cb5345ab3d24a8890a285aa354ce31cd583a5441eaaa5a1e91c842fb2eada0f2f) (k 7 12 0x41c732acbb0e643a42cb21a558ab2ec870d643b2ee627a90b2d3729f864b50f4df66437464bcdf2ec62aaf068306b95a0e41886ac53d21d215388320e319bea74a91141d8a484434d73d21a8fa555ad30ab22cbb20e0e63ca7cfd9723))
(br 82
(br 89 (br 90 (k 5 8 0x354449a3590cbb98cb689392f4d983cbc2f4d9839a34b1964ca56839ab211356597b3d) (k 7 15 0xab4b4a137445842a2d4222dba46dac468dd2350f0bec226e264d75947d4b1972f12295568a10c722e5e4aaae0e196ab23e56116912867a58d04112ab1323cb748d428319aac722d426597aa70c74348f44486cbccb1631b6e90d4dd0f4191f1a50f32d1a2766ccbccb1973d48556d1)) (br 93 (k 5 8 0x4195b071072b1536ec7c223372c50683a46a103ca050620d6348d0e4f8e6cb) (br 101 (k 6 12 0x10e478971d844aacb721c9e3194157e7e5050f1b62e7309727d023992f558279cd0f37ec61bf63d1a0c4fa3613c9f4ba1f230e629a4650523ac887ba8dd48e4353) (k 7 13 0x6ecdc9761c6ac3c4a9ba8385b5398c4854ba9aac509124a9a2214bd5395355dcc299a2838852f54e558abb98cc8f90c4794e0b7428b6a7559cc8382f4b150a3c9520ed14584792a68a2e6f2311e4b92a539422dc8f264a15a8a76097a2148b15a68b04d92d55683))))
(br 62
(br 67 (k 7 12 0x4b92a6ea0c83c8ca99632ed064351b5d52f4f646cb20e53a468b0ce458ea6a97a354bd26542344bd4adba2d47f4690631e1eb318e5e9762cd3d5493e4b92a27a9589944acd4f20d07508b56285b0f2a12154ed3) (k 7 14 0x22cab15a449a28398eb319691906459a65997a50cf44f0994d6b22ea52469296a835596999e9e4116735391e13cab18d1758c8becc9f68d960f2ab60d061cc8322e4643c431fc8b31c4f1e5672f222409aa95))
(br 57
(br 72 (br 101 (br 169 (k 3 4 0x1ba96a1d21) (k 6 15 0x2ad0f04f18cb5acca0c5e5e1563f9064b9ac635ec472cd5b9e8dd25c6343dcc2cc8f9e90e90e4c1824396a5e9523d96e4fb38c623f2d57e7f63)) (k 7 12 0x23c8322495344a71624b9524f96e0f24aa3cb75689553b4c254ad838854b42c4d52b65e8da0e5b96d4eab1324594e0bd88a652f11b252d55a2d4a74491b29cb54967a688a0852ab14468a0c79234b53660eb3)) (br 101 (k 4 7 0x2e64f65ab716a6eacc8f16a60a9c5aa7e97) (br 93 (k 5 10 0xd92f56a3c8de4f46759d07699bab311b4946f59d0747d668f1124c92a83) (br 69 (k 4 6 0x1525a97a4aacc87a425ea8aa7) (k 6 15 0xb642a9c34c511a64743c79234834c86390a993784c93e54b4c8d20e4a374836894e4a4d536425e86b668aacc44bd5aacc97)))))
(br 52
(k 7 14 0x5592e8311e9b9072308f11eb75694262b4c264d191b2c41d2b225160f635ab52b4f5322848d928994a5a2b30c683a4611e56a3697b7415cd545a345ba226a98f0f598f64182cd0723106dd25d7641cc51aa23cd5958d583912b369825d3268c8d9687)
(br 47
(k 7 14 0x1111a65d9965990641e476721f2f48428566919965d8a76990643c8334c3248ccb2ec831b2d316e0443d66919964197629da643cd320db40df0f374d915aa15990618ea1365a65d99759056acd428790644495284d969d1437d0f65854d965b962ab22d0620ccb9182dd4ead92a4295a41ac4c52f5a61052b132ad3456691)
(br 42 (br 72 (k 6 10 0xcb0d12851e12eb5184d165c8c7b14245a0c286364798eb3094c7d2d444a1166d9a288f12e6b20cb3ad92ad3) (k 7 15 0x1525e98a8f11f070c62d8da3c90aa70d33750a8f8d331c671fcb52a5426c8a75eacc26566539ec29cb3314bd6992e60a0c284632f54e2146aa84bd59a2c17aad34506364bd59aec37506198c65988318cb34f65a53d3d34646cb)) (br 37 (k 7 12 0x5a9bab320cd30d55990669db431c8b43ca1598a71426cacd07698b34184ba148391ed932c8359056a846ab6566658b330507450a122d0614268a3ccb918b5374832856611f538ad629ba6c9422c52959d144a4d5a2e746aa55a691) (br 32 (br 72 (k 6 12 0xab1ec3054e269ba5e8ad254dd344d955a0c41aa6cb0b5345414b45acf596419172308f2acb7568956291f4b5112149553b4c2693211a99314dd184ad3450a658b55e9b2b3) (k 7 14 0xa72a465ab51b25c65b6434d0a8886aaccd36c92365d6423cd54c8992c65229d123c952435b2235251970d4f6b3a90a72a4ad25cd9b3965c1925596ea48d0f97a426757d3746cc36b39518a3548f59962132b332d5a34d4e4bdb42cc9a20cd322cb6375b22cd9745)) (br 72 (br 105 (k 6 14 0x6e966b152e3e16c4d4965a314ad889422cdb3450892b52b4853da2e744492e549624196e2dc795089097a8f1e4c72c4b7568889632522d675b0a13ca4229cad2cd62ab1aa6c94295) (k 7 14 0x50a3c47a0eab1ec18b453054e508ad0992b62242b74d1364a15592e8308f28443ec6ab41959486a6cb14211e4bad4d1659062228f20ca1314d145c8c234b1265562ac8d9486e956670a4d910d1e1ba5099e364de1e2224cad4a1638dd234bd28516b3)) (k 7 14 0x2c51121a8dde4d508334d3259162a09ab89166419a7491a73936431c97235429d90a6c88513421a844c8ba3a9aad959831a9c42942b34586ca0c8f2cd760bb418c659b754116a68c8d9629c4289a509b2b31428b2ec91b2c0b5917357d1b18d965d92d0f31116a45952a116a6a9bad932d6626a6aa853b14e59a0f11365a62d4b12dc671b49715abb16e60976cb2cd0745))))))))))))
(br 87
(br 167
(br 144 (k 6 10 0x94a1a55996b4abeb513d4354e5e98a23f4b56b4c4f4bda18ad4f4bd69c6432c87c3b4e436ae3556f27e0f23) (br 162 (k 6 13 0x20ca5b46a314e29d464aabea09296295ab513695aac45d2bc1ae73714b5190e9e8874f6e719162a5aea8692528d8a0d74b1bea3569654a67ad3282af90e9ea32cb) (br 165 (k 4 6 0x1612229dca53726a5697a2ad61b68d54a67b39) (k 7 15 0x5bc6328c519425694e9eb4d4308ccdd0d4a4acaeb2b47da626f2bc1919a18b128c871626a87e51cde473f086ce56a2dd1755abe4f5a691d8c9ba324644a9625190f23247379fd744ae1a147234666e5653b94a7a5042c5415ceb2c1a7ad312b69cdcb0a6e69c6673571494e54628d0e4d539ac9399ea5f51))))
(br 145
(k 0 0 0x0)
(br 172
(br 162 (br 89 (k 6 10 0x124ae95a528755aa6446942611a68894a2bad531d0d29542691115a94a8918e9114a88a6a90a5ed9) (k 7 15 0x41c486328796a558a15d9974325e95a1e4f632948a5a7f3743e864bc4bd5fa5a7f43d18b52ad0fb193743c9bcad3545d21c1a0c8395a5384f21d9673031aab254fd351069fc5e6e2de9fb069ccde56908cb314a1297938c89bcacc529ccb5a8a141ccb5587352e1ea313765c4717e561be56cacee4dd5f43ee637eb66284bcad7337d4e1bea129d553160ed3)) (k 5 11 0x355294293764ce64babb0f52c287418baae69a973914e599a62cd5795cfd07))
(br 177
(k 7 13 0x12d43cab17b41e5a9fa1f2f20f3d21f2152c53b4c958495e4d9418632eccb296a31cc50a0e5a0c61990639cb52e1dc4ad46a7254c52b44f65aafa82cb5a94b2a61e4accb5592b17c9fa966b62d7323e4ad6cc51356f92195ae6a714195c1da745)
(br 182
(br 162 (br 88 (k 4 6 0x654f52b27244932a71569b272148d2c5) (k 6 15 0x10f083ded859ca1e8b883ab7199aa5a5051192d2ca1a7e95a4b7510743d1fa5a1c2848325e829692b41cc55594987cbc5992d34c699671943e6abeae2a6c842cd43b2ae33d)) (k 5 8 0x11934c4ad1751a0e69aac879a6a59629eb5497a430d))
(br 187
(k 7 13 0x1371a349566b9a872f10fc1b2639ae6a19a6b11175761f3d166a1c844951734e6e83d2c87a960c7a5a6ccb14265aee8618f43398bb32f2627aaec649cabb37183b79bf2d1174d906ad8a5445b75ee0f4b43d4663d2b31c73b98aea4aa110d8894a949aab525e52a34a58e654c3d6625b374ad1f4444e546839526fa22a729a5354e94a548ba5256d2b90a7a4a93952cdf51ab48395a47e22c526a88acda745)
(br 192
(br 162 (br 88 (k 4 6 0x1b48d4346aa849b152c5) (k 7 15 0x12d5550f252889499a94a47d5b41d3914e8b9ccdf518c5208a726cb33149f4b29a86dd429ccbc196b295114d69687129418c532cada18ab43d462656b4944356b1159cbc94a6aceafa4d5614965aa6a1b21122264a9b2ae22ce533d)) (k 5 8 0x21ea5a8ca5a1c87a96b12e634566a1892acd4388cbc4a61f3d13557d4b34daa55a1b21))
(br 197
(k 6 14 0x8ccbc22f5750e7a5a55797c3d3f21f211beb7a56504d5294a30da51df4871a655d350dba8b525cab5550f978a11a74d11b5d2570d588a4b54995c459937292c67a32a1bed5bea6b1943e4345)
(br 202 (k 6 13 0x2ad2d43cb7cfc546de6faae4b44b4461e9fcbc86c8447da69ba1e14a51ab4870f44d5350dba93720c9c9beb52869718aab43e5e088ce54986a84c55888d1354d4364345) (br 162 (br 89 (k 6 10 0x355414a4469254852f6aa536b12b6aa538f2969795b90cd450542468a3354d95aa1ea515d4d5254a52da5aea2969cad50f20e5f11) (br 105 (k 6 12 0x4cc7d214353d2566fa0ea31075890e51a5628f06908d59ea845a9322584a4994096f1f4355a950a38f91f45d2183a56c5135bda7e9dabe28e6ed18830ef2eb99172ea9ecdd1f8393d48656a7) (br 81 (br 209 (k 5 9 0x3146b29c6ca6c839174d94e658ab63a7e4f29695b069ed748c956df) (br 193 (k 5 9 0x2df2d0a1a59064f4ad9c8e73718a53996b52ad0f) (k 6 15 0xb5d2dc91ccb58e655b7caba6eb5ce4adad665dbc14e635556ba5a7a314a75a9968c92f32d1a87957932ba29c9b31e4fa3f4314e4fa58c529ce652c8cd0cab6ff0c2dd068387337d3653997b3))) (k 7 13 0x4ad0711c50a1e6b1ecab09cac5429b2b4cb1365689b5389ed0c87659cc65863a1e6fa9c8c9174853d2c54287a6cab0b150aeccba198ca59714a50d536424a67a29d625265e52c872d69acbd3d069524895094eb1b986b13662a5453ac487d994922519367462d4ab1424d996569a4aed24893670683)))) (k 7 11 0x2e6a19a66aa0468df4c98e651ae669adc86c444fd0f20f4b51869d2d0e4fd0f52d294a94325a86a4b11146a18e6b7979359e9f4a59be4ff06c9ae6484dfa18a76996691090b2ca74190f5bd572c5394868647d3741c952b5464dcd543566a5)))))))))))
(br 82
(br 167
(k 7 13 0x13f296a8a423550d4df06a329690a6e732366ea7e5a55f90a6f531398dade6fa96a89077313d8daa290d0c11f4191bb9aa6a1a08a0a7acb27a86a856a4fd1b52ca9ae76d0cb51a377d2533d8c8a596297a2f3511fa0a868ca1b2b29b214f453aaea49573bca5ba111a5a7e83222a39bd1523)
(br 172
(br 145 (k 0 0 0x0) (br 157 (k 7 14 0x8dc5d6721f3726e838c12c53641d765cd965311b37d0f6586fc5c9f59e864597657d3f4da6e4660e732aeb7ac69ca4222e85504973176f879539fa9683137689124a841c5c7d344df56887b445b95a58b753628287a331721d5728367658dd83a8c59cb729e7e8daaea592b8394b9b88b156a5b44b55061eb3) (k 7 12 0x21edf2f26f887aceae7706fa6e863190650c40a1a8354d7618c8358c9b558a7273412d566a12424ac6faae5dc5dba1cd6f146df1be97878dd5f53d8c92f46d39a0b2c15a6ed06568da42d91418692f9ca3294a9b11)))
(br 177
(k 7 15 0x45d1f2826ea3641e5aa1cbc9523e97ac4aa93f29d2b37d0796d9d3d05a94f2d57e7e8fa2f211361cd9632d4658b062df4390a3f0f20e55d2c4ad07a0a1e4ad6723d4341c2d5771f6e84dd0c6320c5a9baa0aec47936ab5093f43c9fa0eaade49fa1f6b0ee8390e9eb7c59d2b41e5e55d0751d05960df5598d531cc830ee9b12ecb53d1523)
(br 182
(br 145
(k 0 0 0x0)
(br 157
(k 7 12 0x59c41e5ea5a7a59d07a99cc2ef0660d1f87aaea5a0e43d4bb9a0c5a52d57e429eace97d0c27ab520f4123287c5cdf6591722c65916b52c5124d860b2d07688df3449f2f55aa31214f636b09412d579a2897aae83c6d3f1d8a143daa29d3f21f834f54b59d0755a1ab3)
(br 160
(k 4 6 0x10745c95a5b674bc9aa5a97d2cb1)
(br 136
(k 2 3 0x8ca9cdf)
(br 166 (k 0 0 0x0) (br 106 (k 3 3 0x4e4a5a1f35) (br 88 (k 0 0 0x0) (br 190 (k 3 6 0x2b5c5674d930539) (br 208 (k 4 7 0x13552c56a8ca99cc55d074d6a68360cb3) (br 214 (k 2 3 0x8ca1f65) (br 220 (k 3 5 0x28d395d49ad2d3d) (k 6 15 0x1395a47936443d4b5cd0648686a9979598cb2ccd951a644d68650d73398ad51884665494caf28ca724e66bd125e87ae6a5ba2390ad286d653a2e512f28ca7269232a4a72bc8d3c5))))))))))))
(br 187
(k 7 13 0x20e9b4fccb2ec8daaf432868313f52da28b8b3b2c95b756a6fa8c50e5e90ace9ea96d1967bc91b52d0f2366aa8da2214b553acc2868fb7cb5318a726ce62c4b5418df1bedd08312d5318d42b55d841a872f2d66acf596264df30e9eaf2b5a2e25dbecb26c95296879bead519654a5112e7b118e5da37a314b4c963791654d5114a56a308de3edac63a9d6745)
(br 192
(br 157 (k 7 13 0x14b46d3f2beb9c3c8897a6c90f4f59641dba25d4e435424bd0750f46b513fb38dd284b5a5a42588a5a431b53de443ca352d075590f6a86cc3e6e86855d35118db442ec9736506b9858c3cbb46e8646ccb26d47171aa4b50f39a9635546df) (k 6 11 0xa32ecb308b18d4e28dbe8b97c2444f6591e2d5665685b32d4e12ecb23cb32b4a7c59cc6e92e8794232c8f374a15a86cacca1458cb285be53a1c27b374fd0fb58a143cab6f8a132ca38b87732d4e9b))
(br 197
(br 162 (k 6 9 0x9b32c29d365d8a6c852f65d0c37c734d97665d4c4e6ae5cd43b7a7e505be87a0c4191e265b246507659364a9391f4df56a8c284ab43e82b58cb365115a94eb3) (k 6 15 0x252a0da4a1dbd57545394fd0d25ea8a7255a6f4d4d49ca1eb11172ecdfb48b346eaea8cf45261eb4abe4f6332127f67))
(br 202
(br 157 (br 144 (k 3 4 0x2f54d4b50d) (br 179 (k 3 3 0x37d571673f) (br 88 (k 4 6 0xb3979cd29292afc34d5) (k 6 15 0x879a25a94e83aae9f976b321e9fb46b9a0d433462cd3719c9755d1741f06e4965dd93745d07d695745d07cfa8c55d3f43ca7345664190d20e7335546870a7598dd2cd4695)))) (k 6 13 0xa320ca72cc0cb11e0c5999683d04a7298a732c72306a0e7d76535aa7308fb1d3f2431b43d662ecdf43d06364972b5460d54456ab328ccb5e48b21edf29f668722e2850f58919376ea45e429b))
(br 207 (br 145 (k 0 0 0x0) (br 157 (k 6 10 0x16723eada0eb39cc4322eb3aae83d0cb3a0eb9a8683286959178face514ab46e0ea327e41e36869aa4fd562dc8761e1eb3) (k 7 15 0xc1d057687a0c6ea8ca714eb3094d0e4258a7a4f6e6a5887c853d52cb14194643d669b146598dc298d66596a5d906374b5518a72d5664b10632cad5191f41d3f43ca759a1c4fd2f41e8250d6b59d6f4fef223e65d0d1b4bdbe41d1f8b86fb2d4e73))) (br 157 (br 89 (br 188 (k 4 9 0xc3a6eb7abeaba7f4b2968fa7f672af21) (br 104 (k 4 6 0x27b1b1474b0d552d468dcfc90a966a9570f) (k 6 15 0x56d6755c8dcdc8fa370708dcdd8755d075cd439796226eabc3e7a41d57a593fb3d04282a3a5a7e878b3a96ab42977a310a399165aa72a7))) (k 7 15 0x25aaaa1b3d48567296b38659be8bcbc86cf567b9b8613665a9c912f7662ac9b2eccbc99674dca5a1ea4dcd07c19cc83a1e57d079e91790ace978ab32c6655d3759c87431a5ab957a2a72b7a7ea595552d1f8794bd193920f4b43ee62435743e868325621f172568390eb537c9ea0e7d659194b4ab43cbcb750637d174486fb74b14854b4d92a5bc83aa46e996854e4df52da223287c5c6f272d137d5aa3)) (k 7 12 0x23d0747ccb2cc3ea526592a598e42d996a72a65cd964588b2e68d9b2b514d4ca5258de48d9529cd04a7598d9232a0982cb1b2b32b546871be9fa2e3750f6b5625f59d63487d34dd2c6ea1badf29c8fc5e4250ca3282b354e961aadf146a9c5cb122f299e8b5d5d994acabb0695b7c8fc5c65a9f669b)))))))))))
(br 144 (k 6 13 0x63d594a57d2b68f996b18e64195765c4d3468659c3d5f09faaf452ccab9a97d4f5aa4fd7b190a194f79344df87abe9fcb54b) (br 165 (k 6 11 0x43c54d1751c1c45c8b1cc8951cdd7318351d3c4951151aae839638fa9eb9a0cc3937bfaeeb78d1aeebeaba1e43ee69fa3eb3) (br 158 (k 6 11 0x50d4d143879432ced31b232bb146df2a6a196650d532ce375721e83d8d5125692a32beaca6aa53450b75f4d15061e839bf2d) (br 88 (k 5 9 0x1465dc34dd2ad2d237371569fa5646d579b92b8790f6ed648d9ba55a5a4a61f9f) (br 74 (k 4 8 0x991ba4bc44d50ad8c9baa89199f8c187a7359) (k 7 15 0x46d6553d0d145aba7e8dc64dd20f2d086cb6ae45e3737050c6e6e1671b559578c9baa88aa967199f8ad2845baccc1878ab9c8d935455976d13049e43cbe95b1918add2e837c612149750adcad2acc12ae9fa0eb335d644fd458c9ba96a3646e6e4648dcdcdd43eb287))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, true), (103, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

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
    ClosedState 115 238 (0x400040000000000000000000000000000, 0x2afffba800000000000000000000000000) ∧
    ClosedState 115 238 (0x8000042000000000000000000000000000, 0x82efffb0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 105
(br 139
(br 137
(br 101
(br 94 (k 4 9 0x1729d1724493aa58d68fa670113ebb) (br 106 (k 6 12 0x1394f52d27c1773d4cd1f2bd9284a025ccc44ac6d47e029895264a134d1b216717d5f39809015f98f23) (br 100 (k 6 14 0x57aed474ccd90c71f0514ab98a8686cf4d90ae96c7ca6cce5e229194c63aa70892568a9994652952538952a53a4c53329d1f869569f) (br 79 (k 4 6 0x10934451d27113338094eab) (k 7 15 0xa940c7cd93d91a37a249d15e8712fa29765ca1a4eafcc712f4748d6c88131e12a704baa4b514a4aa1ad92351d57a9e97846aca8e9b2af4bd3a3658e53d2f53aac2051d5790e2bd3a5c98e18e4ecbd1d5383752380a3a1ac956cabc6f4bcc729d5699)))))
(br 106
(k 7 15 0x17a8fa6247d9e6399927f19264915792b4fc6d2568fb3d4d1133153c04405121545ea1a8907b33ed6c7931a3a46b19c9791633988896c45224c498ac48fab6122ab018c8b1445094042f6f2c5a87196cafc6c92210a891627b4d96a5691f51880976b59933113949e02255768f9b3235792d23e47c8544cc44592d44d3447cd944cfd4eb9)
(br 136
(br 110 (k 5 8 0x9f2fcbb19e5ddbcaba9684d84689363393233c9f56aac4263e679b2c70b1366730d) (br 104 (k 6 14 0x59cc726693c342953f99a8e4fd274ee025fd018facf451459da5e95d855906cda53fa29332953f404d95598f35464a2912514c7999335da3f3118e5654552d3f6c9772d) (k 7 15 0x26ca36794e4b91a4faa454672b11624ad9e559464c879625394646793a5eaa49cac49956856b3cbd3e8cf2f50607f27c3b2ad86ad364b12d415e5d96239d150d2ad5acf2f5122d4852ac992728c9524cab537010d917a6cc252db0969424a91647d555915845d93a274ad58cc4679766cc645899f01a28d909d549b2cf27c2eca333d1f54a94546721ed5210b395e51256ac61a212b13658ebf)))
(br 86 (br 151 (k 5 8 0x4c4a934519177091a35133c535518497b4ee631f) (br 156 (br 150 (k 0 0 0x0) (br 92 (k 4 9 0x42ac47b204992aca51634baf4af) (k 5 15 0x40d968aaf31d0d679565e9573c93301101274856797aa905fcc6764297ab11bb09))) (k 6 12 0xa2c04a92c5352e4b0972a295e5ea773115e5ea771928a99aa28fc2447d43435594c47968952266b130cab2bd724ed732bcbb33c30d7263c7e1226a91b0cab33c9aab25893255cfe034d))) (br 151 (k 5 8 0x256bf29c86a624ee3ed111f5c9b28c94ea884095663d45a299) (k 6 15 0xc7589764093f2bca7514b531e0299ae49f0a9808af27d62dd1861b33b3351f0b13251298a463269aa7a3eaf15ec7186a75c8d942429d336193e6794b391734d5f87b13f4b5aca2cec4faada2a3))))))
(br 134 (k 6 13 0x2bd6155d5a19ea72fd6e282cd30e366a99701266b79964ed572bc6ab2e02b9099cc56158912a8a02d118693a36658cbac857b2ea2d90cb9899ec9) (br 128 (br 101 (k 5 7 0xbf29cd12244c4999ad56365316aabc498992755e3556e63ae429c9f31d569b) (br 95 (k 5 8 0x4ad4f4f4515218d9aa88d548dd9c225792e5ab31) (br 77 (k 5 9 0x5690a4cd0c2b59e538cfbfae663c44a1c6c56a374f) (k 7 15 0x2b4b93445797268a0c4ad5e4393f6716e6793e6e9a2770b731e574f0d59886199a5c9e5553453fa194355d11364afc58c32633b16e679ab2bbf898cec8b1ab2bb98b7264a33545b9ab2b54e9e2ac8526498aaac0b56ce1116e99ec32e636a7)))) (k 6 13 0x10932511454d90a56ca468a82e545a1aa29e8c995a66a714e42a5e88a2497a22b198b448484ed72a2d0d574bcb098f1132e620cb2dc5b972d9b0b0268a6667c24b1145a1a9a2cb2b4ee5e65cc67add))))
(br 135
(br 128
(br 102
(br 83 (k 6 13 0x1864993e58956ad15a7123c6199ea3276b585ccee86998d6558b1344852cccf8dadc16667adc712b4f258891948ad688cf54c444a52217c852cd72388429273b46d12d51526a956cb) (br 104 (k 5 11 0x11ea928c9115248adc585568d21c489529f2245691a54a2a44b0c5689f5ba36b1) (k 7 12 0x244711e4a926ccb0f6288beb927649e86b399611e6755c559dd2721c6eade9e6f2b2aaa9215aa92043b95a95ae68221cb7a79f43ba4e32cb35b90e2e4af21c289726eadc88af444972d53087749c59adc8715a4396e6a97a61228ab27d4346cd50f6599bab721cfa1ec9f21c27dc75b9dca1c9d6729ccc569128fa261123c96ead479362dc9f16ea90878da257ec3)))
(br 92 (br 91 (k 7 12 0xcb1cd8149c6a8436187349c8558c8cbeade2c541a1861d0ec22f4516a977355964ecab32c871510e2fcdbb2d162fccb47ef650e7e126cb5851b639ec3ba7ab09a226293d0d755351b51e8246d4dbb853d34995d56146d62255aab3) (k 7 12 0x18ec32ac9189695e6ca3d566196230cab53d0c91a269d96248d864b4a755c6c61890b655624cab578af438932465721cc35f85d22a931bc4cc999daac4c92244b0d4ed51aa49a761dd3b11e3bb46c7af659d1c47c9d56cb)) (br 97 (k 7 13 0x24d4ebb96f4558e11f4799e57c9c49cb649a9e8649d29abab448d3b5f959504aba9b3149d3b9592b0a353cee3e11e4f99f2755c2ae7693a8a9899ea7a1c4426493ac4d96e845a3e4621854a74c78a8f6b704c912ad364a9a693b44d456e873565136789b50e471b1128a9324a5271e429e4e8aa24995686949c39a4e8aa248ab657ed5) (br 137 (k 6 14 0x1123daac51d272bca728d57430b365d8465d5c5ad571b15b4d28627e36b10bf2cd0e378cb26294ced3e32cd94ecaf55857b2c952ccbf91b542b54e46d6acf) (br 87 (k 6 13 0x1112f4cf17e53895a6566d50cf162dd23cd1958f61a31f4ae76b7246378994a53e1a2dd5a4a9535151ec8aced454c56ecb099112a91154cb44d52d596ab) (k 7 14 0x4ed7e5ad1e53a57111662654ed514e62559a690d516861cd812a485888a751873254a7604856a848d31a1adc27ccf31d664491e2f4cf5f94e6ec44277291a4893657e53b564e912865199617b4755c5aa9c8716265946bf9d82b51eb321ca731c4a49f31d712ae22bd0a788ac55733c31d8f27ca755b2e4e9b))))))
(br 134
(br 108 (k 6 12 0x42859ced23438b329cd14894f565294857248d8657adc599a21524e9929123a89ac69256513b098190c6c579225888744caf598b8d6493c8572d510a6a8ab579368992134572cb) (br 104 (k 6 10 0x25f3147d51262a8ccc2769695f2f156cb53ca447d2b50d615b95a16f292b5339794132636b10a723d2197a3689) (k 7 13 0xd5262a0cbc5e55a52459aa56e979aa0bf29c8124d5a1ba5ad6d2b5bcbc48d7e59b5652b125e50c89998b74bca730d3a53cc35e5335882dd23abaead52b6b38cd4c65630cd589cbc4eb2e52b90733369293912a892f356522dd2733497aae66a4f295cc848fa5248529598b71669799f315652116e4bd6729539361c4812673148596c9)))
(br 137
(br 104 (k 6 12 0x29c6394e15ea7454d94a5332f1434f98e53ab4113153655622aab48d8e3f897aad4e5f840a24a731c1fe2a53aad3e29d92cb11f2cd621669f2ac9fb0d4e30d7e3658f1b) (br 100 (k 6 9 0x12f16284c6cd51aa7d4c4585314265e47caf454b1425aa29cc78dae458481448814a84f956a79888927572cb) (k 7 13 0x659666ecbd573544a95a409bb1b12f598bf989bab10c32acd5b8859cbd622cd2250c5598691b545acbccb9886acbc8715eab30ec220429daa65cc6b24bccb2869799731a4ae448d3b30c4f4dd97a366aca51227c87196ab30d4e2e4a314e5c98f1b35449cc75994ead09f30d5a6aafd624bc17b475dd12538b3569bb1b3559f0912a449726e94330cab4792f55d4329d322c2b9254b34a5096a8a52ad96d9)))
(br 110
(br 152
(br 101 (k 2 3 0x97ca4d1) (br 136 (k 4 6 0x4eac29113b48d3394ac2b1) (br 151 (k 4 7 0xb92c41632b59e52c34244ecaf53962d1) (k 6 15 0xa4ac4a9172b0a8a67d0c5ea3c2aaa4ab2a2ca56556d3d33e5627676162b90852bd729d5168650cd1426c227a8fae4a94269ab7))))
(br 158 (k 6 11 0x1612448dac29799646d574bda34918e2772f25e8e936cb6cd444991b4bd8646ca34393e1a240aa2a724ca89a25cb656e5e92f67c24186d12768eac442dc6362771bb0996344b124f6724f5523e5f29) (br 161 (k 6 9 0x16eb3a4f15242cf19f3314547563688d1a89495161269d87172cd4545b91e65c9e422755346e231f) (br 143 (k 6 12 0xa2a1290cac264c358ae25dd5351d3b689b2516124d49aa7673212cd90c6c95a36cb21253c8b30d0990d3414d5b1a47d244c39d8a98d194ced6d6693b51d2b28ea8acb298489498ea9ced2b4ce4f11) (br 153 (k 2 3 0x11132d4d) (br 138 (k 3 6 0x2b266a4f1153ccb) (k 6 15 0x44413b58adc9dcbccb25f614849ac46aa4bccbb38b748d67291112dcc32f6536513b514b359e535b1b290a12cf)))))))
(br 143 (br 104 (k 7 14 0x334ad2c4c988946ab90933463cee360c79da95969f222364424af94955a298f119da6622aadae48f16693ab7454fe8627f2bab93b51459c24cd8dadc4ad3b889154fe8618f3b5153f5dc7b14ebba2636c32b63b9b215a66ac515366220c9aba8e89455962dd8751e8723) (br 92 (br 101 (k 5 15 0x3651b2f58ebba8e4c9aa648fe57cec6f08b63cc713ab39da668d8b32951535656b726323) (k 5 8 0x27691ab4bd30ca6ac2abadc5b92991986d52765b9871b)) (k 7 13 0x3352725331127568fa4a92946c4ee62d544898a7a8940c2430d0a6a96e88846d4339c2484c9c849a40a43784a6653a9453b0d5ab1056c6e5219e4eab5558891153662a927a4aa22d915a24cb748c5395791a261229c91a37292631154898a7d3b27b232dd921133d14a64a8e91a55b2cb))) (br 104 (br 149 (k 7 13 0xc92acbf21c2ad6613bb4ca56f52855b34ad25f3d989112bd3d9f839a9e93adeb6a70b746d9a44485468a756857cbc98a834346e7ab114e43abe4c4b35dd6ea9ccc98a924ed6315731277278893154d354f49ecee5e4ecc95dc6914e63cbd2365c542e4af4256e56d154febea9859ade764ee5e4fd15618bf2be46d9) (k 6 13 0x32d2f16118689a1843ae58b4a4c79dc5431d7f65a9e14a8a912a8a7aab186b95168657d2f26d3bad85b99261c44559874399a9c15ab9514aba18bf9796748d432fe22b1)) (k 6 10 0x2f863a4d4a598af19d132925ea49aaa08c92acb794a9c2e662908993255d88c544bd234aa7a2ad72d909d1bc8929e6249abf33)))))))
(br 103
(br 110 (k 7 10 0x8db6428e7298a0213ad9244cd296227d19a4454d4e4ee4bece17a58923112b64e63ccca8a668da5e8f8a32bc55a74952228d946a56c8ad28d6247e02c309188aca578914451b4e57a668a346d5228d111c5b309) (br 95 (k 7 15 0x4e95b495553123e2255f4bc91c7e92524d5336aa546629e85ea253d40c244ae4ea38bd1de131908d93aa2d255509fa3aee93a5f194c45396a99aa28fa4f0d8882f99b1b516120bb97a735146c8ca1acd94aa42a49117c875a91b26d4e47d87012028490d4c62224f094ccc329d5a4c529425aab11271dc3ad1ca78d8b32c4b50bea76a8a725d464fd2f51c5492e4e9630d40622d9) (br 89 (br 132 (k 6 14 0x29cb0d1d672366ad3d1f146224a96acc497a373d0a9244856043368e8fc444ce22c0c9caf3386e22257b028fc9cae15248d1d4f3b98ead0d938a622b52319) (k 7 14 0x91222d90a3549224a9b25ec0480a22d510e237192b68e10d54c44bd2c4d993a3e11b435531112288b648db24fb331920ad8d9472936562a8871244c93ed3c4392a5783e95b11489011128c95b115488cc451b28d924444a88b016cad42ac5890a55c6c58abf6b2b625a36959572f0fc4f974678892b52c6ca02b5c6c809b2ab4791b1ac8d86c4b518d92a42f88966ac5aaa7)) (k 7 14 0x25e8fca414ea9226663e8a96192757ed65ac4446d4d8fa86b39672997b31cc24fd4749caf244c75a9432d6d62cf4f31c4191f27618d546c198ea66aa34714b6a91ea1a23672375f04f4acc70fe22429b23554b26d4357c9c479468dcfc26d4353696bd93f4b6371f53c051d))))
(br 143
(br 97
(k 7 13 0x123abc04518891363b9fcbbabb44dd1bb2715226a296231b4a50d689154fca54a5315c896d353526b154c602a70a3689064a9114bd4e971aa4788b26d1bab89dc452f46d2e4bd5b4ec4fa6d4e09f4fe235b3555f46e4ebf0a759e7697abc8da222131b0d927da2539064d9bb119d957918649ac84a231b22d3b979aac7)
(br 145
(k 7 12 0x9faaeb385895b574f8fe570c9b3966319152af454f99c27e86889922e5aa770f62b53e8f25e658c617acb4049525e65accad4fa5c8889f1ec6322c4597677196574feae4553fa38b14bafc58996405aa4fe2256e5ec7)
(br 61
(br 151 (k 5 7 0x55d3b27c59a8e2b499acc474f99c972f615e8e237573392ebf) (br 157 (k 5 8 0x534a2a2a9fd1c374cb324ce9f1aaa3943579dc658ad4fa5c0778dacc9f4fe8e4252ebf) (k 7 15 0xcb354c92361d996c5d9c8daae772af9725cad95bddb6e99adeb98cbd1b272709d4a622a18bf6a8d10ead1afe363459747262c994a6e8c94264e4bb2e23ece32ca4a031ba3ecc64909938bca131b354cb4cece34509a3e9c848a399c7725da299e6c589925f8b54cd5a6a9978311bab89b46cee4cd3d9392e4fc80c6e8f77)))
(br 79 (br 151 (k 6 13 0x11b2d45994e4a8b3569966ec2456ac2aaa1a6ec446695e094a16378317e4b4ec8b32d4a5db446896ad1a2299a12c9045976a5444c951e12cab462ed6b31) (br 157 (k 6 12 0x971a26e95b7f133889326499c4b98ea32c2cb0d1435615897a648ad888bf12ab3949472f6031b1454554e4bb2e5d5514568f4313f2a68ebe93f88992d5) (br 187 (k 5 11 0x14e4ba4e3fa66cb28c99c44d526b1b1aa84a2a445018da7f47) (br 193 (k 5 12 0x29a9b0a3b134932529265a286a031b1928097aa3b2c94992d5) (br 49 (k 5 10 0xab97f68d8ba3c6c55c47d1e228b14ea3b2cd524e46d4b56d3fa3e6c32e4e52c4b1a31b32e8f8f) (k 7 13 0xb0b2c99c454328d1b2226a946a19968dd1c32d4e3bace93a8fa72924f61221a4eb2c58c451b2595b17e6e9a2bb32c84c6e8fb324e49d3fa3927212a4a7a9fd1f678f13388a6a648bb296cb5ec9ac6ece3b8a2a965dc44d532d1b9392ecb868c45432b406cbb68a031b0c71fda2cba391b32c3386eb78efa765d271a2a796750e13474cc979b)))))) (k 5 11 0x2ce5984b65a9c2cca553aec2cc63166b3ac54e166a76497b3b0b1538c69723c59afc8b)))))
(br 99
(br 151 (br 108 (k 6 15 0x166cb19d1128c8f0a74354688ac4689629921a2bb240de95274b1445668ab544797ebd0cb29cb33454a4c9aa5e98c5fa5631ab62959723196688d55990d3454eab08f5c94e435a2c3) (k 7 15 0x15a5193e61932d114a4c986b93242b5114c8ab27d312cd0d244af68857acd9214a40932852bd72a70b34c861d84bd4c4915c9929d10d688a312e91ab4995c8ad34422d2b46cde918c655a145b05b3790f3b08d9bc68aae5217252cf4ad9ccb499c456615a429a288cc4989a2b34357eb1)) (br 147 (k 6 10 0x53c3f2bc469aa6494a3556253d3f32caf55d1c3a9629f08f2bc9f4fe2227d3f63d4f5ae366ab0c6495b15e029e9013a94d8a9b25ad6323) (k 7 15 0x88b44dd15aa6ae46ca668a9154ce373b29a88b063faae47c8cb2a3a32daa6486aafcb3588d5324ae0fa4d96668a648f17a6496268a8c345631114acb16658a0265b550e1ab01364b1166658fe197652c51d3545e32c7f1637f29c7f6f1aa3f93c56946405966a8b327d3c688ad0ad66345573fcfc6aabd560fa9942491344c917e68ac53f47)))
(br 95
(br 147 (k 7 14 0x46c65898b465f55d9f9174725e57acdaa444a3966d558888ac54a8722a808ad5882c65eb34fd4a6a9ec32c6a92f661f4b542484997a73d9114e4d532cc61626ac44bd32f3657f0628f1150d392b4cbbb8630ec4b22c7b66cbb32e5e9f0d55ad1627ca5356b64d915294d965909345772304e8ea58a2c549a29f4feb60b199b4e406de8bb58d54455f9596b4be36c3) (br 163 (k 6 10 0x6accca52c46a94a58ad48da9c9996a53a7d23344456569f9662a2d92757a2ecbd4f853ab51b589310ed3f162b348c65a7dab2f) (br 167 (k 5 9 0x30c970d59d91e8748c10e7f4cd5babb0e4b88b27d4f2f) (br 171 (k 6 12 0x98c45629c95a5197a27d5d1ed336acec889a246db258b0c61c8c6ca126883193ea722c8db0d6b2a333aa909364bb4789f4e453c253f9892927cd53661b2f) (k 7 14 0x30c871a2971aa2ab293d91e6596b16265946d122cc34b8c34fda325f4f2f0406771b23d0e30d2e30c46c25cac8b32eded58cb46f2e2b93f2cccb22d15998d5295768797e1c528a6a8d4346d864f8a51b252cac4c656b12b661c4b95b0c52986adb2e6598c8b0b65da366586e9fa7e5ea7)))))
(br 87
(br 159 (k 5 8 0x61c44a395a61d854d247434e4344a730d7625ca79d8a72d4d130e562d451b45572f) (br 163 (k 7 14 0x18b17648d6627a1c63087599ec5d9969f115234b13571e3453eab0beb2cb1355572b1663793e2cc3b18c9f355960c64fb2cf6344cb18c65a7d56294d52f42b16c5898c2713c2942719d6664b2e589ecab0f655d9ed60c655c25572ce98c56572f) (br 151 (br 83 (k 5 12 0x23ca343acc8d0bb1bd669906f658d61662ba2247b25764f19284a2b2b13144566d5132632c4c3) (br 147 (k 5 9 0x31ace6b13a0e6992b4d535acc999aa3193ecb1b24e8763193eab1a29993e6ed66bb) (br 75 (k 5 9 0xd908f6c8eb3d1966c90c61a745ca22b11a261a12bb0d65d9b315) (br 171 (k 4 6 0x13247b74d11b25db2cad) (k 6 15 0x4cb44ad1295291e6a93eb3133658d61ab67455332ed66418b359d332392b18cdd176b347933a7895acf6f0d7ab11ebb4cf8e545154b4bbdb859ccc4310647aec6bd388332c6ca2a5dacf2e87))))) (k 6 11 0x5bc589095d8cb1ac7b1aa4fe2edf230bb91b56c5e0c2fea79bc3f3594557cf61af561acb3336599eedf6b16b12335597c79ad3365aac2ac7b4adba17695b76226889d52cafaed2b569aac3))))
(k 7 15 0x1111ad671b2ec32e5e32c8b4bdaa468d54c8659665c9772f2354a1bd2f58a1cafa7e12d1b1dc59b2f66197b3c7888a2c7732d8f318cbcd92d266cbbbb06236b332e5e9f173a791b9f896b7699a86b332e5e2e74f4ff664fd2fcd8b3454a54fc9f9672fc789f1a259cbf063647713e2ce5ecb4b6ee0b3454a5c7a3c37d3c689724b48f32d665dc59e4d15c78b3319161fcbed6ab0ad445a24b4d95ca02c3))))))))
(br 137
(br 106
(k 6 12 0x50d865a94e22a9ed664f012a4c1044a34acd0d2708ab2d654b68697aa662d127a8ea2a80b646c982588d11e468a44c136491ac64e14551d976b46d5329262589b265858cc5455f9454c5a309)
(br 96
(br 104 (k 6 15 0x99d45594dc468db4b51c32c93c7d2d94b32bc889126d2ac8b232cf2565b36128a51ea25e5696752d9899d366b34325a9492921cc36ccbc80a531b) (k 7 15 0x2c4974d93f012fc519ec8324c2aaaccb0bd4d926559296695e0b69f65de45f956156af65ad42fca2a1acb98a533304b94eab98a1a6c89729c8d91b434972ad4e892d695956bca0c364bd2949353a6c95808ab1530143497a3691ca55ac3))
(br 141
(br 128 (k 5 12 0x12d25a9ba529b316575552154d4f52db696b62f12a914b65d2b4bd3f5390ec3aeea3d7c96a7b43) (k 7 12 0x2a49b32ca3997335acb513f4bd4e3b8a526f0e9b93557d9b2bf1da398ed10bd4369251c8532c42d656150e7a10b495a63a1756196b64af856db4cb2a55fa48b6996afd269a29ac4aa4b113754dee7a1628910aa10b159ab421477a4ae66cb44bba5e61b2e6b091ba224ad23e969b2d1374cb9a9534ad2f4cca9a673532ef6524ad162dd14ebb8cba3b46bf29))
(br 101
(br 166
(k 6 12 0x29662a7151999bc6115153dac1ccaf98ad4205a15855ab889b528815a93112f9ba05992ad4554840b75922aca29a49b29543090a2aa586bcabb01)
(br 161 (k 7 12 0xa1584b525a25a8ecdd6f584bcaa291d1692d109d5389749d6a2b44b946ab296815150d6884095686b454233ac4a9cb50b33261a2b66e55b4553311a250ac24091da8b64b19464f4d18690d3290d399025668a456c301) (br 176 (k 6 13 0x1842055e5f9562bca325d4a4a559164795688d5453549c5f2bca55ab44a4915a8a62a113549da24d551bc9655dd2fb59274d51d5ab244ad374d8a5abb3d4be4f0913e618895a861a255b01) (br 186 (k 6 9 0x59c774ad891563f88a51cd3772929397ba8d94295a2c30a8ab471215a250a34a8a8e4d581a2aaa26e4ed44feaf9559391b2f) (br 191 (k 5 9 0x12b2ee91a5659d55979dd9761c5565e9eaf68fa56a5a5c214ada8a8aaa955516d737) (br 196 (k 5 11 0x12f5553d52d7d27a177a4a6a6ed744c552809b355546d72924693ab2aaa565565f0d24f45) (br 201 (k 5 12 0x51d4b688c3236e26c9426494780a12710d140692a5a8e8514780a12ad) (br 206 (k 6 12 0x29dad2157764cc4516630936494ab2a3a8a86b4484a8451e5286a8b010284b242a12a957d35a493549e8aa3aab2f) (k 7 14 0x23468b0c4ce924a6a24ce8f2f13557e924cd27a8a8a59e8e525692a268ca531404a4b24a4c265e292a8b0680d95ad2aaa3ddc38b0c40652649492f6132f1a93724e9bd15471099baee938b5a3cbc9251ca8d9484ddcc326e9eabaa3a1a4268aaacbcbbb12d6545490b3a4cbda22b2d13c8d1408a4cbe125ac5265f094490950886b44b530cb1dae02ad)))))))))
(k 7 14 0xc0a3e47d4926c7b2ad665fc24565870115a5a8a725ca48a155ab45199ca4b3a96a3e7b2927113751ab2a4a15a212f3719d47136a70c328ed6ada964d89328556ad1a2858086725ca72d5926cd0c959371ec54cad86167092850149901284d14a509558c72ee63d6cb59ec4dd524266aafcac63aad472f)))))
(br 101
(br 132
(br 149 (k 7 12 0x1632586e58cbe625415289ea74ad224d1618b3c8cb357aa49995e5851b48eda18717bd96146ebe9b1452ac7fbb95e4d868cc5865168230caf97cd44cc356b23788ca52be1b94a6a956c625c932595e284bd12e7b50536b726a284d9a0855d857d4de7b27) (k 7 15 0x6160d795b53356c4d15b9d1758d4f49495d5148ba5e8ed35579bac24752f1374bad933aaa92585339eb745366e6aa8a35426d61989a26edc46a9a545a58b5cceb71f0b78f91f30c9b9ba6b1b2522eb1a514d14a5ba515494ce3f23))
(br 142
(k 6 13 0x484d94a426ea925cd5584b08e69b9ab4b1aa94ccda291cc49d1a2aea4ea2a7a15798aa4c913d346a290b64b2d26861926ca9343ad9418da52135414a6670d2aeb0a9ac189bd268691a671f)
(br 97
(br 108 (k 7 12 0x12b40480a827d25680a949e9a2345ba46e022a61b592026ea3e86e5486e2c6ea1a91a378124e43666a5a37772569993d5cd33564dd47e6e6aa1a436376d2028fa56256a1a976b11d2f9b92b52d1bbb92724ec195d23b3895a025749eae15e529572b48c294ab95dec95a869a94a469368b27d2f63) (br 96 (k 6 12 0x12d25a50e4eab48c405572b4f51b2569e8d72928290a533726e94816876974dca78dc7c2b8d11644690a44ab44bc04a7558d19bcc44b9412833154a530d) (br 104 (k 7 15 0xe24da14a31368b0592b8e655a5c26f7b2fa42ada9ba639513688aacfa3565a405312e8aca02a0d0d7f4bd1b86aa4558d5215528d11b9b95f5b54351527958d63552912da1a9737989434c5278fa543791a39a4e539665593e3d92a28c6749cfe4186f2b2a548d0a2147f2a55ead) (k 6 11 0xb6c446853314f4988cad3d2529689d35453b1a5ed7a9eca657314345a97a46cab52893aac73163a6a470d14b56a2291ca51b548a2897b1a4ea9348a521a3999548e528daa4e20e655a36a9354f301))))
(br 147
(br 82 (k 6 10 0x59c04dd4f51f4dc51d3ed6b12324d9979014dc9d47e83431ba499375f63e86ccc624d24851a51537276832b0d198959485298690d4a60323) (br 62 (k 6 10 0x95d8c531426ca0c930e636aea41d0c68a82949b288ccc9ea032310618c3310c83a19662d71f436664cd4320cb39593150c94c34a1cf646af) (br 57 (k 5 12 0x4f45d483cea023f8d93255f4324cb31a25aa836311751d01a1ac6b98ff5b21b33) (br 52 (k 6 13 0xab22e2a5162995c2b4c199a2e688fe472469708b504b50cc83a1863b18a6599432ce561ba8fdad2999894c353140646af) (br 47 (k 5 7 0x266a716c7f10699a468b10d4f64647e6665c6cd568622656af) (br 42 (k 5 13 0x246a1b4449ae71729c88a533303586664a5f43319062996620cb3959114a6661bb6711e46af) (br 37 (k 5 12 0x218432255e198d12d5074324cb31432cda25ad8d5b152608fe324d94a55f331369996b23) (k 7 14 0xd55bd294dcdd2870d19294880d0d234dd142cd522cd929496711e461a23fa03431263fccc4fc8d373113315d526093a158864592e3f9114044047fa18a659a6691b64c94a55e2d11668a86b98a60cc7b999264c6463704f25c7b1fc6ca0e862821bdae6627c8d919632cc6c8b364913432d694ccc4a6ce23c8d5e41))))))))
(br 87 (br 172 (k 5 10 0x2432b43501152918dd998a9308e648d2e25d37db96b4cd41a5a2b31) (br 177 (k 6 11 0xb5d2cb5296bcb46c3ad7932235d50488a533312ea1a46a594b455574af462965ae4695b46f20a968a2b43c39815a8a5aa5494a52ba08a6a86a94566731) (br 182 (k 5 12 0x296d1a1966b9a668fcdc95a670d1936135445d41a5ae6b58a3959494452191911223935766745) (k 7 15 0x19357494d2d735ad331578fa1b233125066a4068690cac449921166328a73295528a89e9bad1506965cca350ed650ca32ce561aaa6a52aa937b5aa49bd2d1599899aa45aa2e972674b91cc490a5222aa5d0e6250ef629731b993147ed62d7319984cd524ba9731456478b1664f46aa533191e04958a8af731b59114a48acc66777)))) (br 152 (br 62 (k 6 11 0x1434cc15d523891a5f08d6896ac3a8299d8c405065196699ddc6488d999cc99a222b48925451916a521aa92dc3f92eab68891b44a745ca5ccd922ae029b) (br 57 (k 5 10 0x2865494ad1444890a745d36c94040f655a6da2ba9aaa6a2226d9333) (k 7 13 0x2d45ae1d4127c4fcccb1a6695a824b0961ba66a5ddc22f2b5192655d1f51d3722ec6126a952d15a18458fe49946dbaa4559274b25315998c0d15291a250a028ba668d27e469b115a1a56506969993327f6615ec645d4b4ceee21a4e95694aa5b7604b09574b253154d97c5ada25ab0ea0a6619d5745cbe2a45a9c4962bf2bbb87725255a6ed1504a1a571713754a2aa58ae3bccd3669))) (k 6 10 0x53a669f2357750494a8290caca893a408c95465290942dd242a49930d11f4a5524d96ea8a6a95a8701)))))))
(br 110
(br 97 (k 6 11 0x8f95e435a2147454dd0d80d0ca4a6294a126890b2f36495844cae6ab692b9396d4d696a889b49e4656531058cc563a4912ac9b337a1c444dd4347cb3b19014a4d1a2a3a57e131b) (k 7 11 0x4bc97cccad1279ba3e42657110d94bcad26f1199d0c84a5ea18c78884ad1f2feaeb7163114bd4351c8c2f54644494a9d1725333167772436d66828566c4aa44dd1f4ad66b724d5f2429ea929ba6e121a34926f094a63b1b))
(br 128
(br 141 (k 6 12 0x14357c2b254a529b28e8257d752b3415997e28c4da4c39accab26f59538919e469224a924cab8bb3445c97a18ab98ea1ab63e9b93719cc759850d262dd15375654e23f6d4dc56aa57ec3) (br 145 (k 5 9 0xa1ab49b58cbf2cc5f93631d1f2fc9b618c32dd67310ad2fd868bb342dd574d92f2dd6727) (br 97 (br 165 (k 5 10 0x126ad2249535cac157435692a8324e55873354aba1a9c51a869b25ea19aab3) (k 7 15 0xad66d1f29c9babe869569b2ae63a5297a226a911354863051621a55d0d472b13743686979aa50d837b0d526e6adec8b286a395dcca6a5e515826a916518a35ec7361d3759c988e645c9e876b15a4492a65ca1d9d0618f2b2392b2f893cae6e2872b22e3e50ca329a86a86ad4d9435997f630732aca3a1a5e47ca750cd160868d0dab53)) (k 6 11 0x444d505fd8c5f5de62304d59382a4fb4145ca7668a1a849357aac286b722e68b04499671155a6c5599aa3))))
(br 134 (k 7 11 0x2bc9b33494ab4535615b8af335aa324d94ae86b31364ad1f1469b6886a8fab75fcd150caea672f59c8c16b54b552f68894ab5626c85f256ad4dd1f2549b2866ca9d82c30bf609a2648c314ac9a49b31b) (br 143 (k 7 13 0x1431534d8e6bf1234ae22569aa44439d0c918a748e96d568b0c5195a498c725c9b92aa1afca72b5775b5862b45bb448b24cc3848a12b4c366c6cbd9aa95aa6a1a4661854937093355330e362ba9398695c456123a6ad0c618b784c6da2b3) (br 149 (k 7 13 0x17cbf0a14b511988d5365119391135612254834252759d3717d5eab0b72b499a62a295ec155a6c558ab49e222a5092bdaa24eab2bcd5a1acc6c86b4c65a214d99792d1369395aab26a93b1d2988856946aba1859c9c9ea5a56aa496a35aac313da4a226ca5ac092d2ceee1675911eda1aca72cc9b166c3848b326d2d30e8b1b) (k 6 11 0x2ad453545586adb4fa2ea5b1112d49e2214e51aacd52b2a4953372ccbf15a9a9569ba1b0c5f9864d8ab4a4d550d6723)))))))))
  · exact (br 136
(br 107
(br 173
(br 76 (k 4 8 0x584a2e655d136a9225595246292e54abb29) (k 7 15 0x16161c6556589225494a5795aca4af294d74a2a834f05fe8db90746b625522f6b2948ccb12a95652922c94304d2a48c1948f21829b5cc60d3d52449f425c8954894cb545556de3562a2634f61d79497025b57b54495374a1356ba8b))
(br 145
(k 6 11 0x16729f8b282a4a5e2b967526668fd4c53c892fd522a6f60834f1dcbf5b8c32658b1b096aa712132b11ed6554ebe4cd314ed8b2918a30d36c7131348f244a52d5)
(br 141
(k 7 14 0x262a4aaab2a9b696e5a925a98a9399262a4931aaacb891462cc8933d5247c6b33c8e28caa112a7aa4c638898aa4ff6d0ca5052f4cd1f3b8c35f828c9acfa6ec13769eb7292304cf548a0de5995253253652265495b68ac529ea0a529f8a95b4cda28ddb295553e5a505294b6bb19)
(br 157
(br 151 (k 3 6 0x11549adec350533) (br 172 (k 1 1 0x129) (k 7 15 0x6251957cc9f4c9aaaab6a9aaed3c4c556949aacb25251632891454dcd58f9569aa6629eab4de5a8aa622bb5551653ad232af929659335751254e9e4dcd52ab194b5154c46aaa729d6f5caeaa2aaa9aa28c14c7324894d5e931a08d58a894b2da725255a6f4f2628ca2777c91aa556328a8d59895d5165383)))
(br 177 (k 6 9 0x9fa826ad6f96a4b4f2df2f4dc305521566aaccddae8dd2daacd36de1ba599bc599826e984609ba7d66862d857d32ebeaacd54de2b33) (br 181 (k 6 9 0xcd304bf182a3312b113760aa4ab22a196bd19b4dbb93f5472a545675cd37ac9414fcd54de624de8b33) (br 185 (k 6 12 0xaaa53355252d29f3f4dd2f30651481355295b8b732cde439971465be6f4e29eb1af8d531d37bba5f33) (br 189 (k 5 9 0x96a3f4f62d815b5594bca6a6e5754da794153553b694d9896754eb333) (br 193 (k 5 10 0x1254d5294dc5185188c5bdddafd1857abe5beeca615e632dcd62dd66505514fd9733) (br 197 (k 2 2 0x27f1f) (k 7 15 0x9b14c15251a3dad2646314f536be79bbe8ca092923f47bb19a8aeacc3a7e69edeaf8bfd3c59d7c7e53d6f2995f5bcaf91c6ed3d6e51e6ca8a92aca8b2f1351e53f8fa6696ada5268a47d294b52fc0ab2b39819b87322cb8a5238a6ea6a8c99adf7f1829ba9a9fade9f5325296a5e2e2a0adaaf9e4536be97e5cafa9e6328ad9a5ea9abf3f2626eca66793)))))))))))
(br 102
(br 101 (k 7 14 0xad4ac579be77284a7af2a0a4a24698d3d41494de4bd776f8c56187d30cdf4976e53d792eedf23262b0d25d388d314a5ab69595aa9b3a5c949491a432a5b2946522464e20ee9d4a4ad0fa378ea913c87b53c61a5d52b70ab9994262a32464de929bec7) (br 89 (k 7 14 0x4643d91aa09f40fe8d136ab5bace3b90f330773c8b24acd2949458cb7c4f91e4bb0c504679e52d56929958951f63211e8725cba4ccea4641d0a47d46aa45195e2772b1dd1926dbe3564a23d1b35586c10774ae4a1bd674de663142698a38a6c412becbcadbe2b52b61ac44d91a54a3226caf24ccf4391b1e4633b92ea1) (br 110 (k 5 9 0xb74dc23c8ca6e9e266b7315199b9bc60942579846094257aba7d16e6998a1e5294da32c3) (br 98 (k 6 12 0x26661ac424b054128453d6d62579b2a5a92937a29a411e871fcbe609be26cad4ac8f4b91f67aa45a55ba7a6247e8a07a7d30eca53c8f4de5a102589521eda64b2929eb88c12868abaa4b19) (k 7 13 0x18e47cb734d5a3e9ac5ba9e8c9194ad427718e464d32a55a830771ac8330cdf6991a1ad6e143455d5258ccdc548978c9a61e44392640aa460c655a8f232609522a542951526083591e792a5025883daf48d13725dbe37ac5429b)))))
(br 97
(br 89 (k 7 13 0x99d15594ec1ece68d9aa47c9347a1cd5b2ec186adcc8f32cbbaa72b998860d5bb87326f3ec7afec1cec398735949fa2d4d578fadc2a6664ed534ccd652d5316e8dcee3f372561d92b6a94546d5323cd523647997bf3f92697) (br 101 (k 6 11 0x17a6a98aa32fc34a8a3ea62a917e9f2bc374c512ed94553a314d54884ad3add25d15365321ecdd265155687b54adc4ac94a62c7adf4b48d2f67) (br 95 (br 162 (k 4 5 0x4ded2891626aa5c5b66731) (br 172 (k 5 9 0x4a9b248adcdf13ad52f45ba32ad14d235895b9a6b1) (k 7 12 0x12325cb726e5b8bd3152f3b24625e77950899da478b1232f44aa5e8cced237713b918f64b8ad1a99dac489245ba5c44bceeee6929a6ea460d68fcdd1b4a4d59de046e96e4b8b755c62a5e776d12b4eeae4b8d92a56e2f5024ec8725cb78d8254ae4fa5f5721c9712a4898a5495ab79493565d1f0c526cae21a3f4b15221a3f1b297339b8952b456addab31))) (k 7 14 0x2dc2dcb14bb145f16e4f89751a323151955cc70f6b70c7a7d9d5a8f131266a59638aab51e15cb112bb7b14892549daa66b41cdc2dcc72bc5f568c755c872346f2bd124c48c98e5b8c198ab4a598345478c54652b1f11e3390e6396e17c2b8fe9762a6c31cd626a98a668fa784cd6e23c7f4bd3d3654d632b29dae64eed621ac6a9a6d334ac8a9ae6e256998bf4f0835bcee3edd))))
(br 87
(br 162 (k 5 9 0x1826aacca324a9bb4d6b0c74de97632bb3b1aa354e6589824d69621d372dd5333) (br 152 (k 5 11 0x4392e5b9bb2915d605155ba6a69b1c2b4cb304b3255b22496d2b56934a52d516e4ed8169a6b37) (br 172 (k 4 5 0x55d37246c19261ab5d52e674f) (br 177 (k 5 7 0x4bb2ca12cc50caca0cdc6098e3554231dba2dca925d974f) (k 7 15 0x65add574dd331962154b2a4a8c8c9328d234f30e5ba6e12651a469f9f2829989328c5e9f69fa92463556169d9725d574de779526e1b761ca95bace63c8e9f8b2d628c6ac8e9f811611f53a6aa6e11e5bccca31ab23a7ddc4cefad39aab089d2ac8cb56776d)))))
(br 152
(br 67
(k 6 11 0x18e9b8c530ccc1a69ea09aa46a3e9b9bc2a53534d7e6396e9ba2cdf16e2fcb7479692de8a9495669d77638d34d66e9b)
(br 62 (k 6 14 0x1dd5715c659669705155a65c7c6f4d6ba4591f4ae666f8c1a7adc969bb3728a4ea5225c9f55899b14d34d66e9b) (br 57 (k 6 12 0x54af53f564165772c56eb3a6e3158f3311e32e666f13e678ae3b98e23cc532d6e8b37c2ac5eca5455b8ee11eb75176e37d45bb86fced4b4ce6e37d8e9b) (br 52 (k 6 12 0xdd25a33cdf4106ed752d30a9654a2a29ccc969ba8b37c9d90267933a286733d45c586e98b572de522dd562b52d3766e4cc8b37d8e9b) (br 47 (k 4 8 0x1331dc574dcc725cdf26e1bf37516ee2f58e9b) (br 42 (k 5 10 0x12aa91641fe9e6f29eb1a773329eb1a768b37c4dc972dd1e328a922502a28bd9498e9b) (br 37 (k 5 10 0x2f55929e65aba6e9a66f18f3317e8b37c5b86eca545abaee314cf2fcd39b98e9b) (br 32 (k 5 10 0xb34cc8b4ec37ddc62a974f0de9737c2c8248b2b127d65948c13c9125056527db29b) (k 7 13 0x999bf2b2cccb2deaea965486f4b9bf4f29e6fddc35537a09166f894ade673b0ee5b88b37c8328d2e2dd0225cb7a28a7a4a6fd5c25d624fe9c5697ab7948379beb7559334ec949b2c52677b2c659a83352eed3a76d39b8752f58e9b17aac88324cd337854d3d3b99854d3ca653d634585d1b5be48d734cd4512537eaed38bd5bca42356eab0862996641a6a69cdc569825eb1d3637)))))))))
(k 6 15 0x14f2a65593aa28b0a8b412c294e249f2c72eb701a75aace2445266572675327c60ac56fa72a6a0a1cb6873a9a9637d3a4b68b7716e4f89f2fed62349f54dbe4668254e9f37246aca9757))))))
(br 145
(br 141
(br 107 (k 7 14 0x2047930455a6489252b28992a6ab9ff562b96d50666c18bf22573678c7b4e37aee7f60c6195c92b3f2ea9254c2ae621292afc8f3049954dec9f899e1d3fa4aae2ee9fccd5d426e65ccbf54f465ccbf4bc9e97f63c582a4ffab15ccc92db6ccc31986219063b8e6518c59cc54a04fe99e5e9eb71655e94b6158b1254296ebf0a93f8d74fa08a7a64c3a683fa674f30abeaeaa6a5a92e5e52c5) (br 101 (k 7 14 0xb930c14a976199a8d19e294849fc6b33d2e4ed4fa383f95a9733ebea931c4fd3b9e95a5f855b0eb8dbdbf17261d1d331865c9fe9e53ebe424c5af2aa9434fcb93b266afd3ee6b72122f5295c94f14cad6192925c752359ac5) (k 7 15 0x276b19875769c9e8ee4b8699b2c32e4a51526998b090c369d657f670439dd6ebbaae4b8ab98f094ecb9212a55face1fc84a4abf41dcc17e6195d334790930cb92fc7651c2f10dab4cc7f2390922c4b68e3f8ae8fc594765ca3a3c5755cc72985362cbf2fae62fccd2e4c55b4d335909294b90b784909438b75c94abf3b82dd7e5710c6b061add7e7f57d074f)))
(br 146
(br 107 (k 7 12 0x252a91528d2a2664a0a5b7d2668fa5b0d4a72e771294359e2533152eb69998131d094a5318f92925b0d4ff2e146b14a70a9b27e28da732c66982b72a63e5456d4d53fab85c98f351919aca53fc0a5b4f2ae4a55e0fe8f2dc855e885354c11ee3e618b196afc2c48510a5cafa28af44d57254a870232ca12f73a2e52960577c78b131e5b3d) (br 132 (k 7 12 0x16e54c7ca8cac2dc97b98ee1df0a95acc86956214af2c4d92f5355ca6c2acc72e57a234d36a8d95b92942afc264b92a57a4a63e6cb142a4c59488931cd92e4549126c9a66aac8b76a97d113691957acb0b12366a5e8a7d4e9aa1) (br 102 (k 6 12 0x162348b154d0559159a0a345092f2c572a998e2e55331e82bd16da9d34624d23c8d34485eadcd35cb545786396eafd8d814c5593559632d7a2e74f6063f29) (br 97 (k 6 12 0x14f4f467096a5cc9d5cffab10cc715c659364788fb38b152da35f8aeb2e9f470a953d9651c949aa9731d7b9711e599973316daeb0227952a58a3ca58b2dcd59898f1f) (br 152 (k 6 13 0x6aa825eb648694b25cb75765263a6c162af94aa42f55d94941869694a5aa6917e5992931d367315a4a91e598a0ca50d4d9f494a1c354b14a43dc094d5443dae858a6a9b316965054d4a552b9) (k 7 14 0x13534ab4d44506562857e5751565adc95aaed30bfc0ada32cbfac8d2a5a1ed742dd62a0aa68552ca95c886afcac952a116327485304a95b94b3bae4d211ec72f4952fc47afe151aec7d732a3812a56eb93986a93acb254a106954cb631d53b193ab93e84d4d22a54ba08ae4fae50f4f21a638aedcd5716eb9aae96d3c5e96381079556b377282acdb451f02ceae6ab953a7d8d729b))))))
(br 151
(br 153 (k 6 10 0x177536925a577b9973cf8bf5cf2ad7152b794166d8ca48b723535526e6b388aadc8d546b75921b09) (k 7 13 0x12e2f5dd572dcc72aebb896a7b6fb394d2656e7f2eeb39ae6b17e479a365a27471352dcc52a454abcb998895dbc6b65d47565864f45c95262cad9a1aaa693d4cd6c9e97ecf6bd0466a5629295adc89d1cc761e1c54cc7a4863cad49a08c7356620cbb79ae63cc51352553a682be5c89eac6b2ce54d4b55e56b9dbccf9a85fa56b73161b09))
(br 166
(br 96
(k 7 14 0x27ea3c4c6acecd71354ae266b90d3552998a764ec9b4acadbc8571ad1f1976fe6863a8f1335c37653311ab3b58f621ab3b5670e2cccb2529b2b72ac31aa6395f4fd536b9962dcc735d53ad86aad33b4c6fe54cc74c63f330d72fd5f5bada5bca325e6a3358a17a95ca5532acb95484faa661a64bd13386aa655a34b14d84faa661a64a9aca619d4bd136b13543254d6f5b4c52a65caa49b4f)
(br 106
(br 105 (k 5 11 0x2fc84ab261a26abb0e6706f57b0e7723ea7d1c508c35f85195966b72265f942c7) (k 7 12 0x365094c4194a198a7a9fa665f56928541a89fc6194a449ae98a124c509b695b0aed744ef6213314ad3fafa346b89735c5c9ae4d74e9e22eba2c4d72ccc72e4bd2361225cc735d862a2a9a52d799cd49487917e59b6529999592bab799a1a92f4f378cb47caf3658632cbf458aaa626b96f55e3ebf1966ba3e7717e47956c392a2ad876595d6bd3e12b7))
(br 101
(br 134 (k 5 8 0x1873b4cd3d15b4118b290c34d8c35056ea513230db28d) (br 148 (k 6 13 0x989333de259b0ad2f48ba793284d94334b931462914512f4993f84e51ca7a56b7298976bb0c619ae2de12988cd4c58b41) (k 7 15 0x5c5871fd5b16e3b8b46191a4fb36a08a5234bd50452a66de13e9723eada56b7e1a7408935d526ca754a4695c4c8cd426de650313668290890abab70fe970fec3ab68fb7a04b3a8e1aeb3d049fbeaac618812653e65d3f55ca52656735e825059761d67e1ae42953e2dc98b1551a0909b2b1c84a661336f2ad1a4850912e47dbc4cae587a7)))
(br 81 (k 5 11 0x27c2bd62a991a4fa6426e3e959666f1363b8776b87759c248b30c59a664592b26d86ad) (br 76 (k 6 13 0x2e4c312e63a8e31e9e61c4d3b021a56b93749b25ca5a791f365592bd862e4ab9d86ed3c9b5ccb384877604bd284af2a454f4e46a15aeb7) (br 71 (k 6 11 0xbd4d4b12948d0c7436634111f63a8f3314a1f92a4697a57b0c9892d47e6626cb34acd73789b294af45899d3c1ce9eb1e5c9b2cc5f9371f35e1229eb6a128a99b1f2bd86b7) (br 66 (k 5 14 0xa7a2d414cc94b4ea98b335cde16252a830d2e4ab70da723f2935c47d3753849092fd16b7) (br 61 (k 5 10 0xaf5bb0c2dcc743662669aeb6d042b266adee66389895eb7336b68fcccd789bbf8ee5f9af09) (br 91 (br 149 (k 4 5 0x25286aa7410d38f95ec3) (k 7 14 0xb89564a90cdd25cb9916aea822ab6f2ac529426cc352984986bf0d6998556de86a530922cb797258a1a94aa73330d7f7f16f1bb5d2a441936cda79415253f51c4d97e6eca61219bcfaeb6f2aea3ca6622ba9adbd0d9dc7c61aa64a5531b2c3b990915d4d5abb7ae686cec5ccc63eb30cd999412c5725955663a5286aa64c56d58caf4ed592fd175b2a686a522526fa09534361222b1f4b586d7)) (k 5 7 0x31d8699e4c4bdfc2f4b945aa64c54f4ee822bd8757))))))))))
(br 101
(br 171 (k 7 14 0x1355049944c30c8d9a9321aec35e899a0a74a0a42b2a5a810999a97a2f499a0ae4a4a5a16f5d5d4a5a7f652272d191549fcaea5a8996e9bc485e95b655057d5d4c4d74a7a7689cb58a147aeb0d2d596be187314ed632ba5ec242b93e5b9ae8f8a52f4852b49a35c674f9aca4265099494a564c5546830d24294a62636a24a6beb691f2ba8fe74339fd870d68fb5e6ad5) (k 5 9 0x94cf5474fc84a62acd456d18c5ea5219cfe238aea2ad731cd44c666a0933a7916848a3ca586b7))
(br 96 (k 6 10 0x22a9aaa33322c5cb0c992766a97225b2954cb911295b55864d4aa91f9aca494df4b916252adb0d35486d469f57) (br 106 (br 191 (k 6 10 0x53d3317e25cfe35d8731cd45e9426197356d2b578b36c93f8fadca78bf1ecb35bb0eb3b4c9da7eb6973306d759d2b47d4f9a95d214cd69abf57) (br 196 (k 5 9 0xa117e50dcd8f25298a6b1f17950d94a7a1289b649a95b4ad139d8eaaf95d57c56cd6522e53357) (br 201 (k 5 9 0x66a131f4ac30d5b1328e4ad6eb921261afc5056ed7226508c3255415f96d57daf57) (br 206 (k 6 11 0x7f5b450cd4a398e3bb4c4f4772fcfeb68a19a9a7bb28c47e664598684adc4d5156193b4fd4b257358492923f35456bb57) (k 7 13 0x4d4d3133424a530d7e598a16b8d9425298fadcc8afaaa8f2508a3eec94ade3e54459adeca8f0fe284b35b8b369a8c595b96855998a7e8a91f53d5119ad3a095d16f7b57e5247d2b29e8fb5d879ad5c53d6744d5e1ad474cee653d95575335092b44db24c509435554a63ec78accc52b4fdb96857d2bb2945495a9ec3cd6afa7))))) (k 7 15 0x53d5156d214552d4ad3551c23f719aaaa189aad048fa9335486fa8aa74a0ab284a429592b4ed47b7a044266a5e93ba0915ac92b4d6fa4d5592f74e334a9ccae4b1a76a7a92908c350589566baba890ced4129e8fcfeca4ad4947c6e97a4d95b4f9a8c1d3d3b96ca44c5554b547525625293b5965229ea4c253164559a0c344263e4d65753))))))))
(br 148
(br 105
(br 106 (k 6 13 0x1e444d1f579beb923e7b17d6917a6388f5ca244489522573311332651e41cfc15eb1a68be2b49f27512694b4e04df98a7ebf08966a12438955c9322655eb3) (br 111 (k 7 10 0x98aa454a74b70898fa5a9d93b98ae45c986204b117e9a1e43d1949d8bf4164662ad1625c91f5253b17e62c509b569265189b589565bb3c89b16b192b23d1fab93b4c66e4b51f4ee8e58c4893e4cced314256eb3) (br 146 (k 6 9 0x4797e9321498a126199abd1364cd1e5f941598c395abc26e625799a618cd56e8a535695161219b45426a71f) (k 7 15 0x1134c55919ab18ab988a9a2ab2812de4299a5119a5d22627d865ca645f99eb113284a9e61884b747b33cb3a6861d4d334ef4e30f3a2650930f264253b53f121eccf2ceea1dc8f2fcb9b58dd33cb3b0adc4b53b9988f98eabcc53b53e822f45497ab32e4c5166dd84887244b94c85f98a2fd347b16e63cc458b75871b))))
(br 154
(br 110 (k 6 15 0x992a4b114f9dad65493bb0a66b704ad36b9ac74fabb2ac3932bc8a9153abd2ed699959b0b04ae92b58e9e1cd4b3045b9aea9b586193e3da5699564a5b08c327e9a30e66cb) (br 152 (k 6 11 0x125304d50c5a58af2f51f32a27916e460a4aa69734254d576d64268ea496b2f4d0b635d9da27552ea929916b5252c55a66d5530cb1a6aba79) (br 159 (k 4 7 0x1095654f125c8a33534b45ea5b3315db0aaf3b) (k 7 14 0x5d451d2b9da26acd844bd5d25079144654655a5ea5a30cdf26575157294b14655a276df55e5a791beab0b361a5c5cc9726c128a26745565132264ce8bb9424f2197453288f9974a4244c94a294f2c32925eac42c626a5a7ca794a8487b89be91354cd728f21565632b34b42557aa82e54b4f4ccd751462933568c76f9971396d3432d3245a1244cb156545295096fa4acf))))
(br 140
(br 146 (k 5 9 0x30c9b53c618a7cf5336b8893059acb172850f6cc94f95a82af166618892e4a9669ae5ce9ebd) (br 151 (k 6 12 0x37d4106bd2d879dab2b1b1a636fb552cb750c725cdfa4a6ea3a7e4dd5b4fe772d17ed193b6fa833d) (br 111 (k 5 10 0x19a4d97265b0a89186c2a5c8f93b44db961636b0acc1d586b29aa56b048999acf) (br 106 (k 3 6 0xb92ea61a82cd2f53d) (br 141 (br 97 (k 5 10 0xa2aaab2a7adeb5ec114a599824bda496aba5ee1423c9328ccd569662dd452b582dd) (k 7 15 0x5553d11faea9ebc93b9985c9a4812645c99abd10d4c53d79a9eb431cd7a9e6c133455d5555753da99141ae7d22d33a995c54d89ae916bca667b27ec298259a26528a566a7caea9e4c94b6528ab1a9f41)) (k 5 11 0xa7a7e54cc39dcb57555496aca4fc7b33c53eca3da7ea0b5c53d33505ae7728b47b5aeacb))))))
(br 98
(br 189
(k 7 13 0xfa379be504692c4dfa7b16c0b3499a96c31365994fc1ae652586b592fb1863ae4c38d8a0b2cbd99cc46096155d365053337d9a26eb337531618c11b53f4c4df5ccec51cbf2f5663687d1b4bd3350d678a96ea7f090bf37eae534c14be6e4ed534dd2f4b89897f832f58f13)
(br 196
(br 152 (k 5 9 0x614c897adca834d29b5559432ca34bd525898286a9add) (br 132 (k 5 9 0x1255a451ebab2aaa2f682b3146459361f4bd4c95248b3c506bab2cfc5957d435554ca5edd) (k 7 15 0x14d3742a4c1658971b4dd1be99b069e244c1c0b343698259986b902f77a992a4c13e922505334959a5c92f4cf2a27ea0d3f165254b25b3f4952fc0b5c5e9babe8a797f1b1976b37d57ae866da555376ca5061a53d73434b2d865b3b2ca2389735e769594d978471839959692998bf6668f13)))
(br 203
(br 97 (k 6 12 0x752f42f69a974ec2de3e576aeb28cd434eaa48d22b57a9dcc4658ad1c4d24c8975eacc46c84d55454bd0d53532dd) (br 151 (k 5 11 0xd713f55d475161292dcc9d909495af931099dacc9dccc4ddbe84a6713) (k 7 15 0x976591e6faa4c12fcab15255af4ad1169988b4cc6da688b8d94d2b4a792e37b344bc4cb96f86d2f50d37e1255c8547cbd92ac4548f26f9026091b172df4245ec95625715760a4a4c5be3044cc6ca7a1298a5adfb28aa93bb2c6d754975a131b28ca5fb7ccb49736691634ccb11a59a25d336b8974fe9e46c34972df496622c4bd848a7c6e7741326335094c56bc1966b993142666304df89889d5e769f)))
(br 217
(k 7 11 0xc12366f9a44095c4ca6684a366fa4ab11aec5a9e84ad69dd046f9965ba4ab5b0c66a7689a132f23e304df495854d88fe14ee59cc344d5a4252f494c3b995d675855f5752830d13398a274d4965618265d351b276df4969f5f)
(br 224
(k 6 10 0x674588e25ed34a6a7642a042ae9ab922684b5295a9e991624cb046051fa7b525fa572511b4bcc1b98cb23d1f32889d34df305254d8cd44ca396ec356941227654354d4965624a6d24a973069f5f)
(br 231
(br 210 (k 6 11 0xb14b467d04608f496a82472669da2655a56512c28991337a565b26260994264812f742204992f56e4ea5c5b9be60afc5e999605094c9655352f5489958982dd) (br 110 (k 3 4 0x186cb4bcc1) (br 85 (k 3 4 0x14759d1316ed7) (br 75 (k 4 7 0x27cb32b45697ba154c9d166b7) (br 50 (k 3 6 0x1624fb3d311b4c1) (k 6 15 0x5754b37d221cb32ab8c7959e467d04aba8e639ae29282ab8c7055419597a4719e369823d16e618910e5574ad664f944899ae3bac23069e506565b))))))
(br 175 (br 94 (k 4 7 0xab0d261b2c3ba572f186ad2125cadca0aab25) (br 76 (k 5 8 0x26c6ba12cf304b0a5e95b746ba4b5b1aea29734d2133f) (br 88 (k 4 5 0x1251728b15ac342459d6637a26df) (br 58 (k 4 6 0x2ccc10654fae4ab09b4b90a60966a9) (k 6 15 0x494dd15a6e92a4b93e559665498365152569565cd342ae69426ca978dd61df456956609722a498ab4b9409142e48abe861ab4ab2e502511ae23f454ed131965bb5d02262695c9825d))))) (k 7 15 0x12e98966a916649552690712cc695497e5593a451be97a4ac1156a0ae4488b2244d23898251090b0e36608bf6fa1292ac426cb930d1353e5a1867dae8b3304cf8685cc369a25d3a35d1330d81425ba99152c59ae6186d5c8249534d15271496622366f97361172999da042de9e89899676765c92f84a4abd))))))))
(br 91
(br 189
(br 173 (k 5 8 0x1254cca4b7ec6cd157305734f15db19666fa673130629a66af) (k 7 15 0x37d4f30d5942433cb78ae8f99e9fa4583506c22437f263373074fab8c358ed62a73732d7397cec61b26598b32fee65cd53a797354cb38fc6c9d9db1dd99244bd1949bb991e4ec54adedbabb7368d7e3065ea94c13769e2f52d53e6f33))
(br 196 (k 7 11 0xaf1ba609335795718641956a55cd3c4953337eb646d33a7b349f95f29353a7a66d714659986b193d596562bd4999cc4a3a7aa795d53d41958a7a4abd47ea62f66709262236abd05665a56355eaa5f5415561a46cb333eba12e609660ada4b1d56ca35c2feaa9edcc9f9834f96861b2cb114f34aa6619631b15aa79539ea4357186adcbdbb3b) (br 210 (k 7 14 0x5fd4f47cb7b068f99f2b2e68fa9f1b1675b27e4bcbd2a4b14adba4bd573318357e9e16648587573057f3552f9d867ceed651d8f4eec613fb2b4e39b5c9dc7c4c972cb2c651d3e3658cc32e4a0acc3d986dd95896acc9697aa51ec6518658b7497aae6797) (br 217 (k 7 13 0x45d6d7364c6ba8cb330c95b1eb5d8c95ac69fa9f1b1492c6d696b1e4265f33236a0982bf8b327f41ab88b42533589556a9575556b5cd094ce5f3b2feb9a9e8f864565a29ae9dc7d4fa997353e362cccb37459aa6cf60c98a9e9dc7e565cd531be92aceb636e6bd6d4f4ae675f) (br 224 (k 7 11 0x55cb9a9f1b2de67b068fcac49566b9d6c6ba4a51531ada56a7cccc1ae65982b9cca36196f5ada763d8324ac7d6ec662c6597ea3d8c65b0c9fb5ca39474f8d858eca4f68210d4761d5c60b5432dae5be3eb9a9f1b1872f9d8752f46fa4aa7dc4a0a5e53182d54266797) (br 231 (k 7 14 0x1fd1f51c969ba33ca5a08f635d621fd476ad8c6b90c531366ba8c51e126facc8f895a3edd4c5419d95ec31563546e8e4929559a4b525428d5ae94d4bd25549bf332fea794f26e5658cee4ad5b4797f4ad5b5995b6b9532ce3f5f) (br 203 (k 7 14 0x14f4dd2b41e0c95b06d19aeb3146c3186addcc26cd7519876b2de55ed6d38b3c7b0655d3f4ad8f51eb76306eb0d96083c1d95632cc9f166c1ac7412ba90a56c3ab9556a8b35ccc397cecb198760d555acb7d5d2f4fdae276c328cb38f859ac47b3552fb98659676330e5632ca3d8ca3a7c6ca091b4952fb89254bf7e4bca613ecb4ecbd848af23ccb6a9bf33) (k 7 12 0x2664dd3c4cd726ecac33d5a3b936186831dd7f5ad4755dbb1f12b4ee3ead9a751e66374d52f4b9264fe0e2dd2a4652ac974e96367b2c33d834ce562af7f1dee630f3bad93b8facc5263e9fa9e585574be765852553e664ccb329f734c6b6d7))))))))
(br 84
(br 189
(br 75 (k 5 9 0x24d966e966cd30c61ae6376c637637312feb984dd5e9ea3a6f3b15357eae97b4e9bacf13) (br 155 (k 4 6 0x1654f489a634d4bc8fb7d25) (br 163 (k 5 9 0x2cc8f33c4f66284a76bf23697b7465936ab19e6e9563723e5ccc35ad3398a7667) (br 171 (k 6 15 0x322a0cc54d1be57e4d5b4fc2717e35186579367b0df5f89fafcb63ca945797edd33c61a36a995389a76672269d8c354c6b24d1f56cae47) (k 2 2 0x4cd13)))))
(br 155
(k 0 0 0x0)
(br 203
(br 196 (k 7 14 0x27f8b67ca4acb316051311e5990644cc32cd7e23cbf37c8f57132849094ed132768999d7e44cb355d1c5f84741a6289a5644d2b3e91247861a26a691ecb37d254d88f264a34bcc16e88f2655a265669712d5045727a4dad669166c365899b2d1e518c0a12cb2648f978994ccc360a4ad7) (k 6 11 0x55cc328aa4aaf1319e6fcc53b13e27cdf23cf255d1c1f5675559632d364a95a4789959a5c504692672f30d964796560a4ad7))
(br 210
(k 7 13 0x47d4f17a969babf1365f860afe8e6e95c2ae8e57533264df89a12670c15f9662feae6ea1c53d96898d629ecba38cb4792a0c358d9144d25abb2d36305255f8991d566970b33750e23692c24ce182bf25edda3e1c2834d124711a5964bcc34c982928a6ac2cb1c43496261a6461a8c4497e9ecbc9eb045fa7aa7c9712d7)
(br 217
(k 7 15 0x51b748337c61afccf19e57a8a898c35f8bf33eae37c99a2698a7789d3b0e6719e30461d5d7e598abafcb6418b3558832aebe28cc16e8bfdb8831ecc325a6e90692e274e264a3156a08f3253126791e5597edfb3a1c4269a4265e2cca7dbcb795c59a275b0c15f95a59e0c659669333d5faba5c55c7119f6b5359626d32519655353d6086522447afca0cf65e928cb55c44a7b2f496bed7)
(br 224 (k 7 14 0xc333513136568a5224c15f99e6e92d33d5c4b57e2b4b6379566ea1c2cc936fb2a96a262275b1fc89a5b6f33c89e0d8fb38df44d2dd3a5c6fa5e9293b33e1caea4a2feaa4968296884afcca4251355931425bb471323898fa693d608892fd3d978a7aad9592b5c44ece21dbe55aae32c65a36dd2ae8e226cb23c952b4b351c47d5d2e32cc1264ab495af5f) (br 231 (br 196 (k 6 15 0x2251323d2b1ae9b2b498afabf2cec39ae6f256ab30adaa6253549be9699e947929945953db4afb9127aaea4b411ae998d78994f9dcb4abac2aeb1ac2afa9ea5a0f64fb2d3251a9a5689960a5edd) (k 5 11 0x665413749295630d0944ece1bb67d3b0e6719f57156872ae9d93e971612e596a6a4a6091ed7)) (br 175 (k 7 15 0x27cb130d995048db744f95ecf9334d98651d3d89967848b3266dd20f4e9d9134253bc399c27ccf33d5c4d906559666ea1c8991e59895ab6cb23c952b4b3b3849b2c832cc8faba5c5052f12e5994ac31a59629f411a52f30d329292f55d2558582d7) (br 107 (k 6 10 0x2824f4d261b2c50469659869928c32e5ac2afaa6aca9eb04b0a5ab29125fa7b2f33ac0a3e98a9f25) (br 179 (k 6 13 0x186bf3744ad96449064797e5995a9717e60d2e67d5c5f966569ba870c398b02c5b3e4ae26670b337612669413766251d33a78b92ce2647) (br 195 (k 5 9 0x47ccf106494c15f95a598c16ea1cc0b3e8999cb1a9e8995747) (k 7 15 0x53c8991352a6284afc8993654d135f9ba27caf33cb1aa661afca9946ddab8bf2ac9da9f57db98333c44d7f47d395c37e7666a1289956604a0cc495ceeae44caed5f4e670c15f95a112bf1bcab6fa4a872e646e9e55626112cb20c44d969b2b461afcb322695a3cc1d3eae28ea9b1e9b29e7feb95346d131553290247d5f8e4ec576af1319f2bdb8cb2b4bf23d7f44d2b2cf4e97))))))))))))
(br 77 (br 196 (k 6 12 0x67b2cc137c3057e6ed1ca7b36a9a7689a5c4be9c2acdda3b4ec70c76fa4b872621bac725d9628ebcb0eb0b0ca6a974f5ad3360899294ab2c4b92cdbe1af695f44c57a3d4ad555064b5f) (br 203 (k 6 11 0x15953d8f5ad6323ea7c4ca0acb5b061b06aeb0cec2758e4b86eb1cd725d9632ec22e689b2eae35cc725c52d8461d5d8258d7356d339292b24cb353d4756d134cdbf5f) (br 210 (k 5 10 0x12ec353d6b13252d842b8ce3b92e5058e6bb2c5fb7c6193e4c68232e6695c94a3) (br 217 (k 5 8 0x1dc9731d870ce4b98edf18f2519b30eaed3b2c928af33eae4b86eb1c97d3b0e495af5f) (k 7 15 0xcd33cc30c3ab98e4b899b0b0451c97599562b5826198e5c93751d7edf2c66b54154eb699c944ccae338ee4b91363b2c47a3e37c6e238658ee679be792ae8e494df439474b91f12537ccb3c92f47d3957494dfc38cf274cb2e4dd18265c7d8e0c26692ec1495af5f0bfb0d9561d4f2f76b4cd8269c9713ea0d1c61b36b2a83576594619eadd5d7f28f4d2af5f6f96b28cc358d2b4ce4bc1))))) (k 6 11 0x3ba7c8f2bcab51c870f2ab8de55a8e438c12f4d56152eb30872cc9f25d828db744e95e5597a3b88e2ae8e2cd2ecb15e2bc976a89760a4ad7))))))))
(br 154
(br 157
(br 171
(k 5 11 0x14f4dc6e5a557eb2eba7b2b1729bcc49e8b9988b93666f15554b8a432d)
(br 111
(br 176 (k 5 11 0xb3596e665a3ea7a277769c2cc97296ee47d495669a3159f3723e99a3347) (br 181 (k 5 10 0x30cd39ba9e9b4ac26e6f132ee44ca39b9dc528936093798afccb) (br 196 (k 5 7 0x262bf1aa7714d8f97f9594d4c69eb71566aa5d47) (br 201 (k 4 10 0x514deaca4fa9e876dda723e95a9eb725d47) (br 206 (k 5 9 0x2fc9b47d2b0a2dfeee772269717f8fa56b719ebba2a98aaa56549a6cdd47) (k 7 15 0x1aaa9a8a2ad715169b771515655a4eafa9e8b8aab796a5595269a47f9f3716e6791f5569a186ef8711546b7a4eada9e9375dc99a6f14516ee9bb0ea7997bb0c34d898aef7f598bba2a98dfd375f997b12134722a9884cde489d25092ab5932e9ba7))))))
(br 166 (br 132 (k 1 1 0x113) (br 153 (k 5 11 0x529826eadc8761caeb5c62549a38d5305af1352cbeaa715226a7aab2d) (k 7 15 0x1592c4d516154e4295a5a9fd3c5ba9e519966ad741726badef2a78bd2e4b135ed6518b9609962cccb25cd76aa641666ec7d314852b4b45cb64af5b9464dcb32e5821aeb917361515962b26ca34b919479555aac3))) (k 7 11 0xa7893372ac42932b9061aef613997d51490a56ccd853a26489d3c4f9bd334255630c4ca7d7213b7d1af6f2ca4ad3b612c6b0ae712156a28c3b0add8713a5c956d725efecb179575335993353d4a4f5825767e2456d4acb11ae5c97ec12ab311af3f1966bc56d6d5))))
(br 137
(br 111 (k 7 15 0x34ccf314b932c4e9726aa3e958c1a78b9274d5cb9dcb399f872668f99e471966795c4999e47d6514b4fbb8a533f0e870b111c6326e9a162c158d2b4bf264bd53bb8b12f8b911c6326cbf528bf8a84fa64a52c59e4bd1f98b1cb38c72765e2748faf867d9d77a994d2a7772769e9729a6554db7b7ecb92d5cd65c1877178a6cb565524ae2ccc14c4bca934d8f88326cc52cd9f37) (br 151 (br 132 (k 6 15 0x2cc2f4b35098a5ca64c0a92b9d344913aa69744ea9a672a67117e5c9ec5caa6850ab6b8ab5152e25d8ecb2dec090ad5) (k 6 11 0x33cc164c5498eb7b7459ea2b1abeacaa69bc54b7a2a8b0969baa6dbcc2c98c735e2a5489d3053728e8f31d2ec31aa31c85c994d292a3ad777376de2c3475362a28ad716db0972a2d1d5333)) (br 106 (k 7 12 0x2ba30361dd8c34cd09cea3c99a9e84e9c8aa62cb2ba555479994761a12a7e4c9ea56a9ab2a793354d7953d5db0e2499a12a295db0a9f7f0bd60aba55559988c732d5935e2b6b2ba9893f4dd8153d5dac8aaa644914279bc8a10b5554f461934d32b5724c6134d) (br 101 (k 7 15 0x3d93e9935a2ac99bbccc8b53d651ba8ab0c4ca62459862baacc566651e3eaf94595a9f6b132133474aed6a79ad5de6619c9761a13930c72e56fa3ace8fa563769e56455ae455a948db0e2499a3ea7a7f7f2eecdaca6194a57559544a3afaa4adf1f57d2b1bb4f516d7751ae304ad296c2e1b4e3995651c7735d726246bae509be8d751e8a27d8f4d) (k 7 13 0xa905ca7d32a99862e94a4dd474694c5ea5a5caac5c962acd14536ea6c8bda3c95dfd936185c8a3d851e2e4f6bfc54b09563d08d2acb9b0a1455972a9998dd2b34d625752eb935fe9e2b258ab4d72fcdd13230e926e4ad5c96dacd36d6c1)))))
(br 149
(br 132 (k 6 11 0x55cd50cd9f25e2ef4b54d51929be5deaeb30a2dde5eab9aa6fa9417471978bd658ab6f9411948d6acc45598ecf) (br 152 (k 5 8 0x3546aaaea6d3c5ca8a639aaa6b0c5254b5165e515ab4115f53572558b130d8ea29aadf) (k 7 13 0x1aa50a6f4d374ab9aa5e4895669a9794f5053337d4d52833dbea6a9537450d55998214a99a68bb95e5b9368cb2c8a966529b27326689506b21aa52d34a6a246ab069eb912f4dd9732f572ae63d662a304cb6e967585495669a54d4955ca4d3432d7a58706a6d66ee32cabb0e63c55bd18edd17b77536da25cc12c2aca6f4d3769e3077710edd162acd368ac3)))
(br 153 (k 7 15 0x2e6b715c8759cc70cb374c1b0a922e4a56fad632cdf968d4aa22eea99626aae4afbcc7e9a97d145cd49b385baceb965a8b591be16e514ee63d34df8f9492dea8b04cb29adf968c116f3f92d3c4fc9fcb455c557565865c7cc152d15a69192deaea2b1f6a9675b5494b4a6aef7325a556e79f2939525ab9d8c52d15b9acf5929345978c147e4ad70b335e5eb5a7ea686aaa74d4fe4b09) (br 177 (k 7 13 0x2126bd9c534df96a3292d3cc18ae67a8e61cdc6aa8e6f8b9997092bc5999660a9ac334e578cf65b5d4f9293759cd7364cb53d739886b996a7ae725186b5d36421ae43a8e9bdad4d8a8d75dc32d19b9d1c6fcde5f4b) (br 181 (k 6 13 0x534a7b5eb3b869310d6f51c98a9a8a99fa326e4fe9f8312546583a7e4c6597e6b8bf30c9ba3a6e31d9f7312d2254d18e9bcfcdda78b6d355735559465254bdaea2a1353) (br 185 (k 6 12 0x1150d70dfbbe9daa63afaa2a4c30f4684a4b2f06aa6f255e4df988bf37c9b84d1ccf26e678df5fd25a786e702a8af34d2333fa294b61d792335d53d2f6b897a32b335e1353) (br 189 (k 6 10 0x17937c9351ccf564a399f932ee4bedeaf99749a8ec32aebea6ea7e0c6aa9a92a5e5352537e9eaca1353) (k 7 14 0x16f4bc849be67acc84d1c4bd6759afe9353c2b65e32ed72fdaf68d4f59d264954d2ba8ec3065a4ccfbf945b38d5abf2555e9f9326e0b78fd345cb54df4969e167a6967ab94b1f524a6cb5194be8a55c8faba90d348fa32d52af254bdae4851926d4f84d4c4b5194951f4de9e535574b519a28b74652528dae848a7d5d4d1ae5fafe5f557a7a6f2514f4de4a6fc64aba9a9bc569783)))))))))
(br 160
(br 151
(br 153
(k 6 12 0x2dc8f6dd8731d670c358d775b8c35f95e3387730c67b3acc66a12166b715c672fe775b197b0a7a67d69ad8aaad2a6ab68aa7ecb27b7b436762d6adadca9464c54fe92d7)
(br 97
(k 6 13 0xd75fd37196c9ac73b196bfd2c4c7472b16665d636ba56b398e930cbadf3b5ad6361d57659976dc57adc4719e56b39fc5bdab9d9ad47)
(br 201 (k 6 11 0x3152ea3aae4c53b58d6f5b2968d91b8cb0a46d199eb5c499ae2ceb6b5a9635e3659ec69295b6fafcb3a1a2b6b32bd635b9675484eecb09334b94358a2eb65336332b) (br 177 (br 149 (k 3 5 0x1192337731f6761d37) (br 165 (k 2 2 0x17723347) (br 141 (k 3 5 0x5bd7151cd721b37) (br 173 (br 159 (k 2 3 0x16146437) (k 6 15 0x22c45decb0a6eb79348c9e4bd8d745a94585375497b8aade3737c4dd524656d3c8cd47adfa35549beb45ed37d5aae9dacaaae644645fa32a952b5aaae3c4257e5b67a8cd9d0d)) (k 1 1 0x137))))) (k 7 13 0x15b257af1dc65dfd6723c8ccdc298eec2a32d711933daebf82fdae5455735e1298e8c2be62ac9478494cdfad89b9cc464864659e35b5e3632d57093d1b5cd9cdc1dd376f957d1d6e764ed4b6fd5b4de56b3)))))
(br 171
(k 5 9 0xb9435373542f7975fcc56b8679a7836ed599ba9f1b1aec190dada9e56c86d3e7b2d)
(br 141
(br 155 (k 5 10 0x25ccf2cc32e8fe8d66b196f2cd877b19e59b149896667b4d19) (br 107 (k 6 14 0x9917bb0842946c4e5dbb6bd8b9e97ea914a9f82a4999e97f9759b162cd9eb712e9899ec506b5999e9fc646191f4fea74f) (br 95 (k 4 8 0x11f53c0c35999f1fcba9eb729e97) (k 6 15 0x5fcb328cc36bdc358da34b86194a97cb89737e9ec384753d634cd6ecb065a948cacccf5b8668b2dbd3f57d7b5994a2cca367adf2ec38b333cdf2dd0f1f))))
(br 111 (k 6 14 0x5fce6b2af71f14a67cad4f17f5adbb8fa3296ddc1dccbbb95c5856b8fb16bf9966711fbba1cbba5ca7a32bfa562cccf455195be1cb5a2a8ca624c57ba6ac337) (br 101 (k 6 14 0x11925a5e8bd5654a9fa6267945435662cdaab70b34fd6323f334652b33d6f610b32952b5648fa6296a565ed356fc716f870eea7a7a98a3253d3d968b333d19b0b5cb0961959aa6ba2a8ca6297) (br 106 (k 6 13 0x4fd455badaa8ad6a5aff1f0b78f9af3313f2cd6e4bcac3354a8ac645753f52e3e998b72e4bf4de5761) (br 81 (k 4 10 0x9f598a59b9864ba6698a5a26d2d4f62ab7) (br 76 (k 5 12 0x16695a7e52a9eb725cd723f3716f3323e9bc552d) (k 6 15 0x2eec9a1d3725ca7a1a618bd0e62ccb9554955499aa521acf8f9bd27d0d9985cdbc5cd752b9890d2a3378a93135d4f96adc21ab78fa6e95a5a85)))))))))
(br 163
(br 151 (br 137 (k 5 10 0x1154c545133a6aa498a92aca8a84a9a99d442f56baa85fc24c3b2861d55aa30cd59ec645ea9ac5) (br 155 (k 4 6 0xb995ec3232a8d646f986a8cc545) (k 7 15 0xdf185238ced7ccc6f9526295951666bf14c315190de665f28ae397f531a358d66b58d52acbd156bf998c358ca2afea7671095156799a366b11928ab7ccd66b39dc4242a61299598d5294b94c4bf6fad75b0d599ad62fea658d53119848c23e8a64cacd6bada3c5cc4b93e5f91fa3619a36fad6354bd37c995aeb65b4b0acf638d95951666cb))) (br 171 (k 4 4 0x5658324296d6c90a2a4266313) (br 141 (k 6 12 0x30c9922cdf60ca329227eb0d94d55354590a331f0bf6184b96ec36594632e6669d3c5198630cdf599a73712657cd34f8ee2a4d331460afcfe314a514abf43860b0d4f575094b89917e62c259f13) (br 176 (k 6 13 0x2a30d5242268fd44d3172c5a688d1e6ca6e551194dda295f34d099ec8490cdc6eb0a66afab6aab1923333) (k 6 15 0x17115699a5a5756d52ca7c851544d332973186889aa3214cd154b6dea29151b2b4cb4b5a9f319bd345a662aaabaa28a2c7d314dd154cd13a6b544dd1547d626a8d55bd454de9adf)))))
(br 166
(br 151
(br 153 (br 99 (k 1 1 0xb7) (k 7 15 0x109b689e8d544c5212a2a4a8a82130d46dccbd4ed49b692daf9496292d52ea2d761c4789daeea2ac6cb598cb3128d986b31ada36b8285673d18aad1942f27a3291c2ccdd9d95e530cd599dc186b3b68f66b212a2972b1986bf0af86a7a294c12bd223297ad7b9886cecaf166cd35eb6b7)) (br 132 (k 7 12 0x4c54a6c9aa44d3b54cff5124ab08cd364d52accbae6bd30c46d7a50afeda15e61b5ca1afa3423c952fd2e988bd50966338478ce42af451ac4996baa468c6f5998619e35b5cb1afee6050e5ccf4897b739daa6b7) (br 146 (k 5 9 0xcb2cd371872b0cb98f6da5dcd7b0a299bab33e5763262625592cd936b99b5b28b53) (k 7 15 0x54b46bd0865bb2cd90b32fd2e58c7354d4b6b98e930a9d5ade6b226ca9134aeae54d2bb391b54d2b5b9fc2a5262dcfe9b86bced37cb93b36537b7ec4a299a618b32e4cb28a61a3463af8d5236a22e499629522933126e95ae4cd30d6e31c89aa76712eb318f2b4dc95adfb644d454c45b98a54ae465b2e9ba56c3e68a916e62952b922698a7749d1b7cb1a569d97265d6f24cc74dd8787))))
(br 106
(k 6 10 0x25715605694c5450d92e4796191545859ae4796f8b31225ec7e12b723e9586ba64d94251a48542b4d4489966213772648b3bb2e4c66e2ceae2cd6ed3)
(br 88
(k 7 14 0x1af1b37c4c9152fe66459572bd8622b495a4992e459aa7121224ddcd4f1231f8485ca653337c8b2af09d991b4c5374cd1f4552dd2adc6f8d74dc9bcc5334b5155b9314b51554dec989454cad230cdf265693c95237d72c50776f8b955e362f6df28d1b264c32be6e19ebf0a29dcbf84acd6ed3)
(br 94
(k 6 11 0x4cd091095263655afa9ba344c946425562128d8d9095ce24bcaba99a135309240af2b58492053246d5384d942e59660946568972b4d75f95ec3)
(br 82 (k 7 11 0x4542b58625d576f93236499318e21ae9b3fdb4619324c48d6fa6684d4425d96519322ac99608b36faa45fd63849466f886dcd632cc84ac6309be57b29332655137d09a98a354c6ccccdf05fa9f738da3f094688b23f0937d3e485154acb889126e131f4b4d92bd86b7) (br 64 (k 5 9 0x13e6badcc52e43316f530b66c95ec30ad335593c912455526ca128d) (br 58 (k 6 10 0x3752d16f531729f2fa629a63c9ba35e5ac30a15b86eadd32518d92852d21b31455964c515514ab609156fa128d) (br 46 (k 6 9 0x629a6a8d4ca2922849729f0d35463e96996499b2c30f22c912244cd515315485b1dc55515326ca128d) (br 40 (k 5 9 0x2bcd9619aeb734c5b9a7530b2389823c95962532448af6ca128d) (br 34 (k 6 13 0xdf42445abaa99ad999be61a13a118254ad2449b284e242ee6bd2579626da364a92b52227b1b434aaa291f4861228572990c13351a2e58759) (br 28 (k 6 12 0x1e61a9e8b9568da6ea7c4c50da7aba1ba6c95a65a6c86abcd74c931455613130d5145f9af5399855c55be262a9366128d) (k 7 13 0x9735c579222dd3684972304b943a7c35e3e9695e25d966c8d7498d932cc625c66c31526ca12262a9224d9427122628aaa455ad2549e4519be8936509b885452315605213126ccb4284d98695496a434542532455311826cb0eb28d098a2aa91e4d9426e2136579ae549b284a34659214da26849729f10e9b8dd3056e6bb0d3213146d1a2badcd74deb22d))))))))))))
(br 169
(br 151 (k 7 11 0x126218fec3277331ae66c949ec24a299a1fd6f364638863faf58629290af6122fdbf651374697356ca8cad375b89ec253317b258cd6492884b5cddc4b6659499212cf5f4ada6f715b9134254562899acad71bf134aebeb111a266d725d378c86bccd6e59d5b44cfed5) (k 6 12 0xacb7c9b88f97eb761d376fac44ba6e5556d4355d4f6c2d52f42f6ee4b890a931f2fd4f5b8bdadca798699c644b57a58aa4c56bc6c2125f9bea51e656356266ba6e96a3757))
(br 172
(br 151 (br 140 (k 6 13 0x2f4dda5aa29dc25872969bb0cdf1a53356f52e66b59bf5513b59e666fc542b4c122aa8a648aaa2d599a6e355be1028523655a66133d097584c735e96bea6e56e7b25) (k 7 14 0x30f3d5153b24a970ef5716695aae6e99c86a2a90a622ae6bd2e4a52531497125253fbda6e8d2c64951a6193d89a67512564eee62133b4956619306c43366de3fb573b6195f5eec628b094acdf30d378d9255aeb61855ee7a9faa2a4a4b5b0b335d559ea8a92dce66b7)) (k 7 13 0x98a66455aa60adc8aa1aa2a32d74dc2cb2b53cb32fd875b8bf4b8a8c853d695199bb7c90a7aaaa8a8cb2e999216ba6f610d51bb0d5164237cd51ab5d9e92b4f62a1a686c855d4f66e304a5b56635717ea7aae4b833d6677133b9afc60d3d6e26661c644cee64c69eb76b89ec666f1b))
(br 106 (br 151 (k 7 13 0x3653142457d7b546d257e126ca341dc97af93dbd933a89fc6f95b929865151599861a67691c8c34cc9229531594b25157d204b1684a8dc7323c9b2435254ce12b706ba6f3b56d33a890937d33686969f8b8ced4b4feaa52e4a56d515967b19) (k 7 15 0x1b33151455cd798a42a2a7b5f08735ed64aeae4853db08599af2147d333fd4490a2a23658a3f31515212d2bec55722cb3d514b247d21455b23c8576aa86cc54584adc55eba9e8994cd662f8da10e9bcc54544a7e5ae2ad30b4b0b1b16f332133faa961a88cd5f565a2a2a29eb1a96a2c6e7b19)) (br 94 (br 151 (br 178 (k 5 12 0x5254b2641671b63cab31e92525638c8ab31ca35ce42a8a630909723ede9b98e25cfec3) (k 7 15 0x44d31264b5926218973fb0c4c9878727a9fa962273da4aa25a55f58d554ed3f5465a8accc35d31adafb250a9152995d5259ea63091094cd25a88c34cd25aa925276b4aa333ad93342525a5eb4a4a4261a628a93f525514566684a4b9509731d865442de76b6cf51599a4a2bea8cf53f52d214c61389)) (k 7 13 0xab2e48491a52d4f2649ea635d0b7a4a7a98c26ca31454a3262b5cad2fd86589555255d4b5094872a2e35552521424b6ad2b2a92a5cf52d0b79ea12a4d771252d215552d576fb1b2fa569825c5094853d8da6e2dc992423666284c6ecb57)) (br 178 (br 76 (k 6 11 0xb1aaeb72ccdf12e86b0cc11beab9a40dd869169134e364dc48c6cab6f861a131babac437cc32570935d5b5b8c34263235cdd548fe30cdf2929ec25632f) (k 7 13 0x568ab609968b312b095aab88695d82c305ba44aaa8b838daaf090ab46eeec39519baaedf2ae8daba236b7236c12b5861a65fef6224a94097babac3372631b514ab6f88fa9e429471b236ab956df84ac4b1ae6898bf334c72e651adc8691e55ace122922a67aa2c256216e54b35091694251a426a21e5095b952a56f8c12c5710ff5f13758cec294d63f926810932bd623aa35872f)) (k 6 11 0x96a63570a4aaea7e5d6e4259960d57bd8c369abf1b28abb92ec391b5848adee6e4b6aedf1666e95735d7f56c9fe95375b94bbd854c4c84b5ebe42492987577144f4558b2f)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, true), (131, false), (111, false), (109, false), (107, false), (133, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, false), (135, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2.main

end

section

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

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
    ClosedState 115 238 (0x42000000000000000000000000000, 0x8aefffb0000000000000000000000000000) ∧
    ClosedState 115 238 (0x800040000000000000000000000000000, 0x26fffba000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 137
(br 145
(br 132
(br 101 (k 6 12 0x8fd5c4bcfcab9aec1a3e2fc9726c8632ed5a9eab9fc5747cb60873f15d1fc9b1c0862bcbd8e67d8c8fac68b) (br 106 (k 4 6 0x6991b1f2aea3a7ebf15eb1aaed728669936c7) (br 151 (br 66 (k 3 4 0x2ecaf55d0d) (br 61 (k 3 5 0xaf35cbb58d3f) (k 7 15 0x1350c75fb0aa7d34314b14d54d638bd1534dabce43ba3e4643ea9a86a848cb74c5639576ba64525315e86ba666a2da62af5590c75e93b359c87f4d69a3f08cce5495e96286943a68d79a9242659363b2e2bb0e5be8e6b8c7ab8a6b1cbf55c5735e7e5330e4bade31cd9b1aae9f97458a1a47e9a9a99cb2a1a5bd53434c7a69493666a71))) (k 5 6 0x2ed8f3f173638bd8cd1c3146763af6cf18e5c93aa6a531f))))
(br 167
(k 6 12 0x63d354332ca1996cf0bb33d635358e434a9abcbc5f9112a7432ded3aa68fb2c6a9967d638991f50e5366e356af3f0cb13fc0a5b4355d8e9b943304cb4dd9f21)
(br 97
(k 6 13 0x2ae0d546d5e3e69abc971575793a265113067226a17b1f69ce5195693625e8334d72c704e9aa94d5d5e2be6ebd93969afc8f98e5fcb451d8e65c841739c8ef574b5215d91f4bd354658ed7)
(br 151
(k 0 0 0x0)
(br 69
(k 5 10 0x55d43ae8b6a868caa35da3a4296b1c2fcb28ae4f962c734e72574cb2af3950e5a31ca1cb70f1f)
(br 76 (br 195 (k 6 12 0x589aa7f0b6ab339aea7f471773715d4567294a6aa89114d67e96c7c97050d8e48d767eb1aae9691990b5c5b45b58ebd9b35d9c8c55d58265a22cf) (br 107 (k 5 8 0x328eecb9135748435537b9a3231cd54dc6aa4557ae919222aba272b3f) (br 103 (k 5 10 0x1434b4c115da3831cd9aecfece15950d8e6cd766e31cd98fce4cb27e58a5b11) (br 99 (br 155 (k 4 8 0x566726aa2aa1d7447e72a8a7e5dd5d21) (br 143 (k 4 9 0x13552434882cab025c94b392aed3a8665cb515) (k 6 15 0x9cac6abaa35d19332c50eba658bc1bb78cbe9b56cbb7e222bd1bd676ad9755cfe53557a386f6fd76594a6d4c3fa8e5da7c9ca2a8cb572b3f))) (k 4 7 0x142304ad32dbaaf14757b4cbb))))) (k 3 5 0xd555d115452d)))))))
(br 136
(br 150
(br 111 (k 7 13 0xa72fcb312b26d665797ec101e6daca9a47d5153160a8459863c64692347950902cd2da69a6a17ec54d48db4cd2235353c9394c8d31e4bf94ac4b19a65d85999f3719e59a9c87249872e637da5934fc43f0c9b94f9f10f8d2d8975353f28b31304b316649ab89bcfd4d4c49bb04b399894d5d2f53cfea9) (br 103 (k 6 12 0x25c874de3621d3757a7e2ed1b2bd4332cde2c49f50ca194d1b4bd8f4f14f8d9a61624fa652f63dac4fd2e3389b638868b697579634fda6a72365d98e584c79f9af5d) (k 7 12 0x4cc97156a70432ed16252b15de6615c434cd8653cdc339565f93ebb8af9b861afd2e2bcb353cbc30c996e8a730d2e4cd8228653dad3330e624654332d57176991335d15ea729b339f8c337499b053f97b1cb0ae62a719153612df739b933574c35f96b2bab5a6757af859b0ca728b33979791f56118f5d2fc63a6ea2cce7ed7)))
(br 110
(k 7 12 0xd74dd2b4bd194c447d42588c735d16ae8c71831f2fcd72c5862af816f497aaf6d56533392ae53d190c78fa3297db4822aab266d446196735ca696d336730d46e3e47d8e31e9e4d559979310915f99a6b97763d366f33119a79194c94d465314d6673f)
(br 105 (br 111 (br 159 (k 5 10 0x11f4c68abaa75355945892eab9ab5d28b4d119a2aca4e69acd) (k 6 15 0x28a9aaee5dc87a6ccd1f4ac4c519a2cdc9da6ea2d5c99d445b56553573516ae2af1faaa324c4cf5de6f390589865fdad5f4ee6ec390e2333726e95e5d8753937b7aee334b130ece4ce3f1b)) (k 7 12 0x4e498a9c8b29a4c4b3a2ccc4de66c38afae84fab58626f3326ec35f85c47fa6aee892aaaba72a2cc4b0912b353c7c1874d5de6e266bbcde624bb1c538c3a9d63545459bb3c0d9aeb3cc72fc3e99b9529a66a33795395d47d322fd370b1a6a8aaeb1e673f)) (br 140 (k 7 15 0x514a2aa29995d9cb7cd705698f6933c66e168a30e6a5ecdc23692a7a722db69aaac637e6aa8a672f27218eb0aa735524cd544afcad39aeb0a576ea15aaed7c586bb354ed53a292f35d355e45654e4e69ebd0d99ad76ab3f) (br 170 (k 6 12 0x775456126d4f145b79456f98eae92f4ed2925f39ab9392f535a886fdecabdb453b14c3aaf5f8d89aaa2a72baa6aa2df9fafc29eaeaa253e8a8b0b14e91a86b7c8697aa75fa8450d355466eab) (br 85 (k 5 10 0x29c7722d4f33cd70c52a5438da72a894f4c67e17ec526ca9545432a2c799a6b37) (br 95 (k 7 14 0xa6ccc62a633f29abeaeaacacb3923e5ecd962d149fa7229b7ba2aeab2aa4a299e5967f514d44a5be1af454354f26e8f90e6baef4d99aba4a51f4ceae29b33a8899a5f571533717c67a6e690a99b92e738d9652f2a4d34a28a153d745668ab2abaa6b7e7f5f2669f8a6a36f6d98c5cb952a88df28aaea9b3319e9792eaba6e2a8be55cd239c6caecfebf69) (k 7 14 0x98d145699a1329f2c553a6a842c6664ba36a2df4be9455443d93ea9a869b75139545452858aa18334c799a85370d10d2b6d2c893f46d3950d94b08974dabe549e462952a193147e8aa895f50e3653e7e834d44cd7929e3e2c4d5334c56f9ae13653b7cd74ba6a8d))))))))
(br 148
(br 140
(k 7 14 0x6997e6fd55754dc6b8c31baadac653986c717e539af33979962a4cd2e4c16fcb55d19e4f94e439be524c34cc3369ecf37d8e4cdae4bcd7b38b4982df33ebe4f467d768f1b04b986ad9826ad3dbe6ba8f45)
(br 105 (br 111 (k 7 15 0x4ed2b12d5a5665a52e3d93d50c5fd552dada9a5554598d5c516ae42a9296e5c272a1da6ae46edf8713b59549af83498658ab585585399696155eab672ae4394528b57a689f4bab61624fa9c8767d3ca792d50d4e56d69abc7c12f6933e424b5499994d33e7337) (k 7 14 0x2b51b35429f5751e9a4b58e53a422ae9961d471bac729e7230aa71ecb34c4c73763629cad14eb36ac7c46cc729cd58fafc9ca864c4b347d216acdc50d6b5869e9084f91f4f9c8a731e3613657ac48f28a9ca668e46e12133395366ecf)) (br 110 (k 7 14 0x266a926f4357cbcabad2978cb4bebe23697d853da197346cbb2fd8a4de6ad70a1b5d674dede15f57aa543316ae35d438dc7c5694735d438d976cf05e956994bccb304ad1549b9099798c9ba184bd56991e4c162865aab4730f1f4de6ac7) (br 95 (br 154 (k 4 8 0x14e63b7d1f23e6bcb53133d37) (br 98 (k 5 8 0x23d2d236854e537122438d261ab434a6eaaa5adf075459bec1) (br 84 (k 6 9 0xcf4b93b1171fab884c7d33a39af5f1be99a733732247cd7968998922fd7ed29be5c534bdaa8aea9b554ccadb495725ca735e5b89) (k 6 15 0x33c12f871dc4b88e3bd5c98936a72569998c999c5be65e9e262a2d5cbb8f8c5b371ba399e6bd7c6f9ab37)))) (k 6 12 0x1353155750d390c72a69cb2cabacca729e4d95ac56f853d3ccd54d3b59d37678df2cccb1fc2b4b36faa4639be61b165e18b574bdaf2d18e6b8af575394ce6eab)))))
(br 151
(br 110
(br 132 (k 6 10 0x234c52cd1927a989599c939bea8a86ae2a517d479962a54357d334d2a2baada284a99c97d9e95f9895f11aafdf69abd) (k 7 14 0x4b51511e6a38a862f58ac718f5746c8d852ab3395155746d322d32d51535564fb4f0ad2e6589666697b4719d57578bd174712145897a99304672ed1b6b9471857e17b592874d1559c973aca333563ccc57d574dd5e5f9ae4b8d72b57646636272a5334bb2728a92e5daf51b2b45795a4bb058ec3))
(br 140
(br 106 (k 6 11 0xc737c60ad2ad8c156e6a31e7b331696b8dfbb98e528bf60c6ca386bced352665e98f47acaa69e9474f5539cc542f56daca922e4a59ac24a4a6a31eb24c869667552672a6f939526133f) (br 154 (k 6 11 0x539af3321299cfc99a7f6154c2edae2cd5eb91326789933cd9304e25e9394b53f2d8cb30499a66c6c70b96391adf2ee5856354d755c53d51e2b37) (br 94 (br 178 (k 5 12 0x2854ac733c5f2e4bb2bc4e63616d8f58ccb6395f0909763b0c8ddad4f) (br 172 (k 5 9 0x2f71b5bd1554484b1acacfc3dccc84aa36d26755) (br 196 (k 5 9 0x2a73d2de9ca67495855b4555514f9eac2a493faaa1371) (k 7 14 0x1614e4c12b5090971bca16395e99a649c8e22bd322fccf6595a692722e8e24c99656a049f867e1d335ae5a4f52d5862a0a763e1d6b53c63cccd9aadc496a724f636998c18a9022d699cb6e3c509fa2aa7c38c72fe662fccfb5a13b90993065a84a369cac254eda8aaaa1c5c56749eab5614dee3ad2a24ccd9aa8c14e499d56fa1329ccb571b6a2b95)))) (k 6 11 0x19ea725a792fd8f875ad4f0c79e91b09024532a53067a14b3dceb1a2ea8aaa29fa9481b6852c548131565568b4c55556351b59))))
(br 155
(br 85 (k 3 3 0x16b53caf9531b) (k 7 15 0xbb0b3579aec353c7322d1b18a9ab7c5d8a9314c1aba366388aad24d58e18ac767a36a7c38c73343299a8da1a4093a63a9cb3315be5550d1b2c5a7a5c2f4d996a628a93d2754d294bd548bd53ea21a4a94e559364bd628c353d8758d514566abf062953456f9314b6c60a9a2b7d4f5d94d5a54550d8eab94fa8898b14a98d9512a672a1))
(br 150 (br 154 (k 6 10 0x47e95631c4b314d56d7b19f8763d3cc316333d5b4558f6b1565f81faaca12fdae4558f331496668a15aa120cbf63972df) (br 166 (k 6 10 0xaf31c569524b9065f96955d4546b7cab0a9c4b2e172a2b16f65ed63af97ba1d3c2a4c55457e46d454695733) (k 7 14 0x1b2b4aa27f12e55d0c6ca344b9aea9286b88b216914dc55225ca14c8c08a462ec4468ba99a4943315729c8c52a4468ba99595994e7420d24c9525cb32b6a87714e72a17e4b956a9264b9272629529ea869fa9f65c48a1da5610c5348f24cb33712e539beac4364b91b3655388d25d325dc57d6c63b3cc1a78af31d86524992e666172a712e9917e5798f3330ee2bd))) (br 180 (k 5 9 0x15a53c52c269ab8d7cc513d4c545afaa262d64b693d45531afac4142a735ebed5) (br 185 (k 6 12 0x1154c54517ab2aa4c52669fcd48aa3646f2e9fa664fc509528f98b0930d6b4ceae4ceee3556b30daf5f) (br 190 (k 5 8 0x9cb328aa8b6d1394557b510df99cd499933266df2eeae535771ab1533d4e46d2e4ccc3305af5f) (br 195 (k 5 8 0x22b6d315514d4cf0bb4cc67ab8aac55774fccf5388aac5652f4a2cd52f5f) (k 7 15 0x1314554529ab8aa44c69a5eb14534d729d4799a7f3526b512c64366637cd908649a3f091bf4546d332ec84986545719997667ab8bb454a2c6d3f4cc429768a8df318e2a895262d5c5d935294b96fa9e61e9c998a55dddd4e26adf22c4ea9c8d82f47b0d4f4b957355333056b30daf5f)))))))))
(br 163
(br 154 (k 7 13 0x84cfcbb92e2fd399f8bd574c132c9cb548aab743638cb5ad4331d9f190bf90aba998a6a6684afe7f5508cc54a7aba61ce58e31ec63044f986c7999339fb7423e9f99f734667231d5f47d55a188caaac72e6aab3e9fc7daad328aa696fa19456a9615ad43b194d50da737) (k 6 13 0xa6a8b33575091328d93325d1b4fe3222c8cb54c35fb5c46cad53b4c5f9a73719628b193753214557636a1a7299215a64e54d5767e2f4fa2331b2be12cf1ba2b4992f44e54e4fb55a657a7f1f))
(br 166
(br 154 (k 7 14 0x13f14ebba9ea499e8fd7cd72eeb39ae4857b4fc91a9ac21e4bf4e58e18779a28c735c539aebf5ccb4639aeab13b59d3f5ddbe5159e5cd5f1726a94f772be9fa9f678f86ac7d8ed318ebba66679ae265339fb74a297952559b7aeaae8dfa8a2a5e5154b549bd9a91826ade54f5667f37) (k 7 14 0x1a74f5549fd9c9094596aab571779f953514aab7eae4b509cbafc1214cdde9e8494eb39becf25a9fb5c35c7759dba31e67d3f46eef7355437eee56b6f6913f46ee6aa91bb4d9d9769c7c8a86f9ae678da5cc6ef6456ba46d3d4aed2abaa22fccf132df968df3568b37))
(br 169
(k 7 14 0x4652d53aba84cfd4f0c3d3ca75dcd78d976a1b3d1f4dcab9576aab29b8b3aae9bd965adf14329cbf9f8272a16a632286aa2bac0acb395865b3f59d8e32cd5272a19aaa7425ae58c60cfc9fb566e1bb3f8f8a4d7ca4ac2b58c79ccb45cab29fa2a96cddbf35)
(br 172
(br 154 (k 6 13 0x18e57c64d33655f596869ccfc6a97e9cb5c17e79234a2a5ca1afaaa354b95843555aaed14c78cb7c6fa86aeaa25854f37e7f37) (br 155 (k 5 8 0x1a6afa871b4ac3768ab4c655130a6e8a5264bd584d5b2a1b21) (k 6 15 0x145b3d7d4f25d192428ce1c98a42a2d5cc3884a9f1b4e4354bd625652c6369ce1c979f898b7d4f376ae61f2ebf08dcff0eb39becf2369caaed7)))
(br 154 (br 155 (k 6 13 0x574c30c74c91661a9ec128669daca4a7a53d5590ac6aeaa231d215865a4c68a2a45fae457a5b199fb7c58cab8aa62a4a769eaaaa7aba4c68a2867ed5) (br 143 (k 6 9 0x1334fc5ad8ea28df5ad7e584832fd4546cb4354bb5fd7c6a92d6f97357f0e19edfb38d563b4c26661b1c9dd167215ac75de86dd) (br 167 (k 6 11 0x25ca70c1c6702b2ae613339514c1584cb96b1c272c1272c9ac35b4fe5a4b6aa136b3b3e63b04978c89769b7c699beb5abebe8cb29d5625bad594b15ae8a4e4c137d8ecf) (k 7 13 0x285aa65a9c974244b67e959434feee2fca50d58c93996cfd315392d15c95a3c9d4b9191458c949beac35f5549fcb6cedf09eb06d527d778c8c132cdf5865a4e5a62ca4fa65336eb1ca185852e43a64a7424df2c2ba919a1d1460a126fb1e7e95b3c374ab4ca665392da195d4267226684c65aad7)))) (br 106 (k 7 14 0x334c12eec3945b390e9fa9e4f545556aed31e42cda65c982a114ebb955464aaa738765d779f82b53d98b7d5553eaebf22aa1a3234d192fe36a2cdc55ebe51632a1a6ed7262a2abe4d8bbd557d57c53e1d9723657ac2bf9bf67699215166f1f) (br 94 (k 5 12 0x17e57cfd4f47c2429724cbf21d1f29cd78da7ecf0bf35caea1636ab98337) (k 7 15 0xa297e376373f35d1f0998daae57cdc8d91baa8bf5c8b0d45439bb7c4fd1f35d3919e6ba6636272d337462a72bf14e4ca72cf569692d36522a9ca34b2e94a2a84b2e1c5dd6769dcc98a72b0a8b551732d292ab9435555798a7a4f5439095f5854396a8b376f8bf1332d1ae5fb74ab6088f9af1b2b4c10a12fe36594bf5cb7f1223e5f9af1b4e4b2aaa53e5a4b53d4566edf2d2a4b06fab1))))))))))))
(br 145
(br 107
(br 155
(k 6 11 0x4fc4ca4a61a66a92e68d18612e6b02d8b20e9eb98c35fb14a793f33c92d3d7a4cd5d49542564a7d8e9258e7688c645763298ae743)
(br 151
(k 7 14 0x1635ed5731c9e9471acbb12eabb3e9e7d0b72a5766f2e6cb97663aae51c5db14b72a490a7b19a7a64b997eb3a9e193b6dccbbe8d675b85f9155354146db577cb95919a9cd26f60bfaadb4b1cf57753d522b35552488d3cbf6286aab2bd5051544633330a35a49131e9290a72506620abb174946ace98db454acf7b29e5254f5fade9a2dccb3161a8ac242a52e2f73e63aae99976c3)
(br 159
(br 146 (k 5 9 0x94aa4b72d2c49aa55e8294d3c94a83190972cd7a5094b9dafd3d) (br 132 (k 6 11 0x14fa0a2a9c94f46db45f9537b17e329412f69e94b14cbaaaae899d254f5fadc3f977195762ba9f431ab19) (k 7 15 0x1572329e9f6b2bba775d1555263290a529e88174c9eefc94a7a40e5c39b3c6b4c92933e3599e991484b919ae9fc571ac6e4a5110bbe98813587367a648a27ccf1ac572992117b3d30d3c32863aef55575598c9655369e5f91953cc3412ba29341486da2e2b998f5557632b39539e888d35554f69ebb97759eb333)))
(br 171
(br 161 (k 5 7 0x3bb3e9d99f975cc4a59f5d886177714872e5556d4955d4859f4f) (k 7 15 0x32e67a665dd3d732628926661a12bf1122457e2b33b52d4917e4faef33222b2cb499a5b4746db416730cfe4bafc895cd537b185bf99e4f8478eecf14294a7c549fc970b16788c830b16149f2752e6b2ee9e146cf27ee625c9d27cc7284bb5fb143b865b986f1dc7f30c33cb65db745da84b9a8c54b02ae8de3591e83a794f4f83d907975cc61d3d7eb7))
(br 179
(k 7 14 0x8cb0a9ee3c464fe4652e9edfc4cc999873b3f92e63afc28c6e63894933894ecbd46543175c694663ad24c543cf903973f9194ecd630acf9fd6931c2656d3fa8d765d56318496aeb9f31d69a38c52f5970fea9223191a39ddb6674f)
(br 187
(k 6 12 0x50c5763244b0a9edfcbfa869ea7c5a6e286a42ae91199a962f559355115049a1065193c9731c5ea3c9f0c9714ec9917699af4662dcc7242c52a70b4f)
(br 191 (br 167 (k 6 10 0xb4a97414cc5b6d251b3e99aa4cca824897ad9933b685332f2ec504d204cf9ea4a446669da83192d2cfa4343) (k 5 15 0x17b50c272a15f4cda4b1e65acb6d26692e7c428b26ee558b24b81232dd87f25d7f0918692a673b)) (br 195 (k 7 15 0x27aa1b3c8caa78f14996a66449691bb33548dd1995c55d486da650cb9cf26db891694a3c08a35daba7724a9ea429da66410bb574ee33cdd32e256e2829db3c94d1d332ec52ecab4aeb972829d8a9336665d95d32db58a0d5565292690267cf525576324b53b146cf25ab6ababb2d2bae5e874f) (br 167 (br 185 (br 219 (k 4 7 0x2425198e5faec8cccccf) (k 6 15 0xb763cfe4392ecfaecbf27c67d77a719f25d764f8bbd38bc4667a98eaccf96967f4e6b312cf9894674f3333e8ca861fc870fe4399635a44ab28f4e5a4a36352ecf)) (br 197 (k 6 10 0x12d49486d053b2e290abb1925a8d0cfb492dcfaa425aaee34fe51b6e525116ad814b73e302615539733ed2b719f43) (k 7 13 0x1433fe9c5a6cb976dcb4a429731c20cfe63b2c52c86a8e92aa7755756d6293d4953b506324857152d5da18a3297692d2a5e7d538f2829ea8e88a5ac0911408cb902cf9fd471525bb3d33658a3b27654b581e984bb14b7282a3a676d464d66fdaf67c5de9db736e4b73e6392e4f531504a0a4a98a5b9f3fe5d0763))) (k 6 12 0x23244a7b8b425a313b58cc7a778b54cfe0f92e63afcc1a7c56682ae9414a61292b3cc7b2e65d9f43))))))))))
(br 103 (k 7 15 0xaba7f411968b0a322e9edfa829ba6455cbd12e63a6e658fa91a793731c48d5e821f65f31494a3aae299572dd7e55cb70abd05254c69e8f4bf4655ca7aaedb96ebf358dd097a396ebfc5957b99472af7359854a5c5069eb755cabcbd97092c6928a92acbb31cb10a9118d620a3229b1496a228cb744096252ab69e08b2b4471bc7d4b96f4f12e861bd2542566cd) (br 99 (k 7 15 0x33563425574c408c698ec53a3a665d94765d3c1fd9653ca6119a7d1d6715f172f01857265a3e9e979dc9f87f15d968327e99b2ec1dcc495092e4a55d8fe577066586992d66d3d09172c30c3479de8f43186978c358d834c45caed1e2862e586bb41cdc464d3848d35c94abf) (br 151 (br 95 (k 6 11 0x14f2fe9ba9ec307f4cd86a529e5298d3754153d8731050ac432d6ebda94509b28d196a9a687e30d1958ca3d3d155e95709) (k 6 15 0x998c32ec76c59336598b238be358cb3b8cb15c431acbb41d3c99933ab8c34cd0965d9c99dcc33531426ce33509b9acc52972459322ed8737)) (br 155 (k 7 14 0x2cd33172598d63b9bc4f19a529861767798a3c5c99a618379dd732b6629f08f284762f972b9b16359974655f41d3c9ea9f3f0c2af92e54897629a658d3b3646286e8c9a64b95c431b3474cd860f62f4cc6b55c434fc9899cd3464a95c9331525eb0d4abf) (k 6 11 0x8ca833b0b15bd3c54a3232d3b1cc39d3d6e59d0e122371b5214b93b53eae4eddb08627e7c29e2e8f0913b99a9e2cec5adc429965eaa4274dd2f56f4f46612a5))))))
(br 141
(br 136
(br 107
(br 140 (k 6 10 0x4cd3b2ca4b99f5ad826e8a0a8d9f4f2cb6728253d41aa95596cbc604bba28c14699a6e97a96cdc304a1669594a539ae8bd576ab3f) (br 155 (k 6 13 0x2654f4ccc32aaac8bda8c8358cc34ce9eb08b9a5cdd2acacad3612097ec52c6aaab2d48b1a677ba7ac2208b330d335fadc3c9616a4a62b361328c34cd1343) (br 150 (k 7 12 0x5cc1dd2ecf2fca1e7c2a7394a58a4e5695dd4d4c45fb3d6e29ab2b3c4d67d2954e862fc5fb3c519225fa5d534f2de5f894b1426d0cbbad2a6a62b705e5f92ea9a7d9c55467d3d6e265396295516367d3d532f) (k 7 12 0xcf55c650cb3f4bcc2a5e7719f4f0834596661854d4d574bc67d3d3fa0afc28aaca625bcfd4312e67d3e82ab17ea7ace4c54197931ab84c946775844c9944c904bf5b8a114f9ca8298aaf6d3f8b1284c11a45897e60ce45b6729929a4e6ab296293f2529c94d98a834f58686dd))))
(br 97 (k 7 15 0x53cb327c98a8a29d33d293b53cb7cb96f10c21e0d33bda32bf29e95a6e131b3afea7a6f3b2aa8aaf46eca57f2f1378ca8669b1c1133b4c498d154e3f98e5b91e4547b628b30bd6294b4dda6c4cc4aaa96a08b79ddb43d91259d154f5f87f34d4329eb709169a76bf29e989a6c76e8ad364bd19ab3304dd8cc7c26eb38c99626ea91379d87e94ac4d55f9a6df) (br 76 (k 0 0 0x0) (br 102 (br 111 (k 6 13 0x2acb716e62cdc4a68b2d14e41a3e479422ce8f9dd6695b4c23e50acccb31cab2dc59aa48fb068ab6a5b19) (k 7 14 0x1ba27e663ecdc8b1568c9baa75749ba326e93760d3c4cd4f9bcfc2a54e0a6a2a9c8f698794e5296e8aeacc6d304dd8c840982dd1826ec656f1f08cacc8f47d434ae824dca61bab59428cc7d373794328c5311e8f9be9e16e69ac44baa4a12f54e53c23ce73747d16cf09129c614cc34d058a4b4dd1e549388ab3756e28b3f37632c7)) (k 7 13 0x29ca1b1c4cd4f29d7eb70faa194e4b4ab374bfa7b3c9996620d4f22b332ccd35f8a2b4cb72cd4e504a753d9e52d8f370f214e63d05695f8a794ebfaa85fa36969b8a74cda634cc56ec7c284ab374c9afe823754e3769f2f17e5b8c6388b1285a625d8a1f552df)))))
(br 148
(br 105
(br 103 (k 6 15 0x2b4a7a7adcbd06f14c8f22495374a7a7b3412ecd5397f3b19a9d97c5f9cc9919a8711f629122a4b127d7e5396709) (k 7 14 0xbd09353ae42ce12619312fc9299b3f37499276b35b861a124c966b7478cd2646299a59c2498b0d3e13fa7a7698966b90da599bb0906d4269a515096ea62c3131cf93b33b354f1f0c3335091ed3f2cc5bcc63e47d264c47747c5fb16b3263439d8cd21cc3266922ce5adf18629ac31ed090a761cc42f586dd8f94f4c54521e7ec7))
(br 140
(br 107 (k 7 13 0x2fccf27d432a6ae8992a5ba245535758228b5318ca350d9f4f0dd64ccf5a69f7f15da7dbc96a929d8d0b75935a69f6716933d7a5a5ba66867d3e5aba9419ecbc515596594f50533615255ea773f2aaaea7e304b2a65753568a516771f) (k 7 11 0xbf51d450dd2fe8b1f4fc5045bd3e5e32d2d6f93f638a515da297abacfcb34ee3eb923e2f52f47d3b9f982224a52cca72f59e2a475305bacd0cb4acc7978b33757e12ea3acdbe304b30ad314c12ce8add1bacd0dd3368aaacee3ec3))
(br 95
(br 98
(k 5 8 0x5749d2f448952244a98f8ad2752d6fb0c305169284bac49d27ca961b5c488bd1b56309)
(br 91
(br 175
(k 5 11 0x257630c11ee3e678a79fac7731721994a21d4d332cca7a562cd313763ea39bec3)
(br 189
(k 5 8 0x9f9bf4128a999be53a949e93a5e88b274bd6ec248faaa21a6647e5ab925ec3)
(br 210
(k 5 9 0x60cb34ccc32e290aba6ea7a5ed542cd3a9997b411732d)
(br 217
(k 5 9 0x35cdf2e71f4fd8325f630de929beb31313763e96b0d33)
(br 224 (k 5 13 0x1574859728eabd8dd370c331ba19e8cc7aae9790c55d06b1e0c6bcccb313a2695a6ea5ac3) (br 231 (k 4 9 0x54d8358d33a0a5a731ba96b0cb3) (br 150 (k 4 5 0x2662f516d7182b91bac3) (br 110 (k 4 9 0x99c241a5523a97a52b5cc32c4c1) (br 180 (k 4 7 0x32f2f5d5349d2f455e7a5e95b41) (br 185 (k 4 6 0x1574fcaaaae90e2533282b3) (br 190 (k 2 2 0x33cc1) (k 6 15 0x14d0f465cf44b9669d2f44bd6353d474fd22cf95358d4faba8a99d046ba66619944e95a792aae68f2dce1d91))))))))))))
(br 56 (k 4 6 0xa52626fb0c245530935c849877b) (k 7 15 0x574aea7b415f4489943d0ca1eda451cb62ceae48d2c61933304676bcb484b746786ecfd4f33cdf988b930cb230d1e182298f639dcd538f9661096fa9e8fa7f6755d4716697186a75491f2ccb3aaea394e4baa472266a92cc99c2454a8e6fb0c8f5f14aa29734ccab94ea98494747cab94ea95c8a91cc54ae48e37d877b))))
(br 110 (br 107 (br 161 (k 6 12 0x2e2a9a774f242cf2caa9a777f09dd4e9f6f52466d8f4ee9ebfd9c96a9b4718752e9e5a54db9c7c5ceca98a7a32e8b3f) (k 7 14 0x2c4bb55cb33049914fb4a7ea3aae599fca3065b9b860e773cb88e17a4c994411467770d0653ccf5bd474ff0e2a499558a39dd8528e9fcf78227eab93fcbdcdc361cabd9855f137328e9fe1c4caaf4ab728e97a429fb0a2aca72f44c8e247946a9132b13072e162a34cc4c962c3e788f9dd85197820fec5ae74f25b2f47d3fd997329e84a62532138558460962770999699712c5)) (k 7 14 0x1fd7b33440b1466aa45159a9da6253c549333d535458492b32d8615a958a355e9ecd157afb5ec315fa7a564ad53098fa8eb733e9d866a12d7ade3f3f1963591e59a5c6198253d6321c3e90e9930cc15b82cb4f8fb0ccd515634c53fa183490e4bc25313058ac7143a294e16653aa4c5668a59883faf6afaa451966b7165515554c90a5eb1612cf)) (k 7 15 0xbd6b98ec5169514b4e25432f5ae6faa44eccb67c4c6c641aa651d3d3f5b9be3158e29eb716f3f17ac56b8c735e865268f4118e6f9722dd43315ae166df29cc70cd53996cf27a264bd705b36958a53d57a1b5d2f2d)))))
(br 160
(br 151
(br 140
(k 7 11 0x9dab385277492e65f93b6bab33f0a3276b358e12a79853758638abaa446ea8cc76b835d66bd2b5736515953d551eeee5cd37599ba5d59f3d14b51d5f8495552e76b1ab258d3bc790914a3cb5ccdb8a7f15)
(br 98
(br 92 (k 4 6 0x1ecbd2653f0d9a6cc4ab) (br 102 (k 4 9 0x4fe724ccf2a4a12b1244a91339c922c495281) (k 7 15 0x17abf285b137589534710cf29d22a298e1ba48a64a91445d1a4b15186794e9131f260ee5ce9eb2a8f7b63cbfb189ca92dd45666d71b214e4798edd4fc9d92642a5d1521aa14c96d435624c4b1d957b0906fcec3f1526cd34bd5f94953e5a17e91205bac3)))
(br 91
(br 97 (k 4 8 0x13958932dd25c2671f55c4bd24cb364a2bf) (br 153 (k 6 10 0x5facccb156509ba2aca14fcdd6b8d75383facd3f284dd0cd962ae45b5c3358d7f7315f2b5ba57cad195424ed7f1f) (br 81 (k 4 7 0x14a4c962dd1ae48972a125c5cdae41a56ab) (br 177 (k 5 9 0x2f6aadccb9afcbdb5cab947bdd3c51ef73729f8f2eab6b132b) (br 65 (k 5 13 0x55c39ab29d9fc8bb792e5d97b4dcd731e72294b96f99b731732d91f2ce8a5cca7488b93f98f93) (k 7 15 0x4ad4f1bb1f2de678cf37f2e9bafccb99acb176d72f647d7aaf9322e7092e4cdc58bdcdd8b2b73e19b73bb8b796fcbdcd3747e76366411dcbf6bacc6bf0cb793747cbf17ed759e8c5f8bb6ba5607325f2e6270f732128fafca6cac5fb5d67931618f97e9b9ae4313b2e695aacd74b5661fcc76e92e63))))))
(br 84 (br 175 (k 3 5 0x5c986a74dc97) (br 182 (k 5 10 0xbf19a61972a72c699d1c15650a5a53b9832aac5eb7497b08a34ce7a30e9e2157ed7) (br 203 (k 5 9 0xcb1cc398534f4bf6bacc930b12e4bb6ba3ed9a8c6b97e6fcccc3) (br 210 (k 4 5 0x23f2d1ae84afca7a569baac98a12a1) (k 7 15 0xa7b5cdf47ca39aebf23e6fe3d492e6bfcfd2b26e59899d8499dcd494c450cf54f6b9932ccc34cd7e6f9154b63f7b1378f8a364d6330d336bf3caaa9e9ea929f9315cd492c7375fc96c7c5cd9367926dfb56a3a3f4fbda57c10a1168a51f8a125cdf318d75e933b3))))) (k 7 15 0x5dc5f99e972c699986c755c4b949564d94253130ccd53933a3829dccb9a3e7758461d3c99a8abf6b853b3cdf2fc676dc9755cb199a61cdebe26266a7650d24490ba429a4a4e64286db09212cca64d9cb9975dc6725d570c3336724ca126cdb71253d1f5cd571873732ea7a3edbaee2c499af4b330c4bafdae53d1fa3db6f68d)))))
(br 111 (k 7 11 0xb362c5fa9ccb50c29d9314f5330d4332f0f4f1336985f2e4a533c87c3c7cb9afe5fe7eb7a8652e9e1bc555454ff76c1b4e3f770e2a69aa4546acc46aacd720e659ded5d58caca32b19b5456691f2ed8657ca950d4b37) (br 143 (br 165 (k 5 11 0x698b8db51957d5da2946cf9b3870bf4671aa2ad2d7) (br 207 (k 7 14 0x53e32a19bcb4efcb997b34e337771cb9a32a2edc6e9425dd19b996f4fd335a54571c8cddda6b72925a69ab0aab37232e394f195195b9fc29f878cb125cdc75ba6e872e6cb97360d1950f0e19aa769b3cbd830c8b366de9f88b99a8ab7cba6ebf) (br 214 (k 7 12 0x1ba529425154f8ca9c5290e69b3c65afc8c90e5f99f3717252a6e4dd9fb7232a28a34ccd9285195176e3fadc2b4a114abf464dd5b8b79b8aea7eb74dd9f970ddb985e208eea7a6eb0955594dd456322157ed7) (br 228 (k 5 9 0x1ba9b937dddcccbb4cb4abe69d3c59d84618a7adc5be0f2e187836ba6ebf31abeada6ea2b19) (k 7 14 0x18770ca19878cdcc8c8cc50d7d371192955f5390ecba6e6b95f4dd6edd1973bb0e9b8a61667929a5ba6f554fd4e67b4c629a68cabe258b7b16afadd4fcb9ae9bafc2b5ba5dd4365ee6287736a597c3a6e32eb7a7e831bdaf61d378c8772629fa9c9f33da61a7872669fadc61b5d375fe0c65d3f1fd6e43b0e097775fd871a7bb53899a8a9fb06b75f8a1b75196ecbf6b86cdbd456de6fd7))))) (br 107 (k 7 13 0x17b4c45cd8b65eaa929ba652929c831b2f6d5ec99b1556376ab62d595bd842f4cdaaa4a58559a2c6492afc9f861a876f4fd3952d46665854352d4fd4b488a54fc2d9469737451b3d59bd8a36cd9354cc32f743b4d3cbd8bf628bf5ba9ea1d5c60c678c73dbd9458c9614668737) (k 7 13 0x364bb30c8ca7c5aca56acb31acbb4fe3c464dd539775f2debdaae5292e6ed3c5c9662a54a5756f29cd561afc314bd2c6122dcad2f59a528b755d9629cb755d7e166a1946a51a6598a63890a51b366ecf173519a62953165873358b9a9c19ee6bb95b7f2e6b755d6612669a9c712bed532c570835399c53a5c0a7c992eb7abac1e5ee634e9eb755d7f3f)))))
(br 163
(br 157 (br 106 (k 6 12 0x1092ccaf94ea78a7a1b7c2aca7a7e42a5cbf8c962d7286afc7c47e32cbb0651ac6afa873723e6fabf4b0b36fa7e8f8ee2cd7ed3) (br 94 (k 5 7 0x27ea597ed74dc8c9ba5b97e69c7c42712424cd35eca424d746962cf) (br 88 (br 172 (k 4 9 0x27eb4afccf53d4335ca1cdd4b) (br 166 (k 5 7 0xd33752d143b4a933717e6b84caa9ae6ea5a50e6f6523e9b9af4b) (k 7 15 0x1791a489264b9242a2da5494245a577455be3763e4259e53cc32fdae9fd94494c15f95ab0a7a2f2a7264c325a9eb7d09b2ee4455725494f1ae5cdc6d2bca724f613ad0d34b5be67a9e34ca13763e1bec32e66e2dcc56be844decab4aaa59569555a62fd9753e5a525215a5bb9509eacabfaa8b2afebe6ea9637e5b8911f37d8647d9a25cab2fc7f6b8ab2fe137d))) (k 7 13 0x56c64d34dc33e32a5a6e2fd8629d0937cbf26e6f92e25d7e6eb0c37ca9c9a4c65966a30df9b997631be8fa6f43b2a945c9ba69a126191f37c96a6ea5b5c9ba5acd4251a5556952d2d4dc96a6f7b2aaa5db49bd0d4b4d)))) (br 140 (k 6 11 0x30cb94241af4f424b889737532c3b2a94669632cdae2fcd731d8653d5999853eb2a4a72b1d956d17e59ac6accf612bd2922e4cdaaa2a334d730e7ad5) (k 7 15 0x514a93142fd8666850adca95285597ea730c99588c35e945aab745599e4c85f92ed72e4cd5e963516e2061dee72908cdb3aeeb2ad34f55549a6cb4bf96d5163e9591f5fd554ad534b2c66694f18b63bdb2f37)))
(br 166
(br 151 (br 155 (k 5 11 0x32f4f37c5b9beb30b765ef6c314f66972308e64c9be5993b29d9747cbb61b14a79875f) (br 165 (k 4 5 0xa94b454e1c54b7c548bf8fabf09) (br 150 (k 6 11 0x13353cdf0a94cdae266a94e59a1ae58afd73893125259ba530e36539a7acea4dec48a8a66972c50c9aa6bda66c35cccd182b9a794f5cec75f) (k 7 12 0x266a50d95bb0c53a6661ae4d722a98aa42f5866bb14585594cc4bd3cb7d8d8629ed8b0c73294df988b99cdb34ccc9acebda66c358e1255cc718699adca95cd7c14e8d654816686f6b87f2dd4a14ad75149133666514914c91f35cc73141356240932b76186b97e8d1325e942b717e5e8914c94a47f0eafaa612dd)))) (br 159 (k 5 10 0x272a50b34cd6f0935cc519a90a8a84b746eda45f9ba62d2c8f90617eabac572d3) (br 171 (k 4 6 0xd312196a96d72f6629a66b99f37) (br 143 (k 6 11 0x6249cb02b4acf6d1aec51555a6da5cccf2fd8a4cd455a5555ba86dd0d75fb2e2fd8b4b287371b2aaa9684a6e132a71fc9bafcdf2dd8615a6aa9cdf33cb74dcbd66828569555626aa9cbf2dd72d3) (k 7 11 0x30c509a64ba7c61d3c29d6f618a95c94abf1864b890e144d5ae5a4ccc323543314bf6e8a7ded439bb5c28d4ea18a36b97e6986ba8cb3099566ba92d0cd39bb3c5397e0f4bf6985fae459a86cd12da1952a530e6edf)))))
(br 169
(br 151 (br 106 (k 5 9 0x5b44cd4a619735f1662b6d233582b6a7e3053f9e8c747e2b192334b) (br 172 (k 4 7 0x2dcc514fb29675cd2b8a8e2c267b192334b) (br 94 (k 7 12 0x4c53b2da8cd3ca7e1cb4a9709276b1a9e98a13711394c6ca9e94f96f149896584ee4aaa1298a729e94f58e5bad21298a72baa2a53e5b9522ab0a92baa1290a7a9689897266d3cb5e1c6b98ec32d290a9709b2e249d93d4e69e35d1f31d862ccc133d1552d9a4e55f5a5155b52116635e333d52e137d) (k 6 9 0xb75b4a929e9e96e56cb44edbe61afd4b1635d4dd5a69eb5a131914a619ae5c8b4d9d7347d4f9697157e9629c6bb0d33265bab1)))) (k 7 15 0x5bae4a7a94b29625f8334a5539a6bd17ab12fe9e53eb2cf59d571aab9acaac835559aaa7ab2c64b2b74b2cb69e4b6ce2cb2dabb5caf8b2a43195ea962cebd5f9a65dcb72854b35c6bb756259cd72aab2a42a2c654b13f5397e4556ed36ac7c2ccb2d0d3f53cbbacf1f698a72dd1f15f52ab3675f8b3d965adf))
(br 172
(br 151 (k 7 13 0x35c61adc7f0c32cc59ac61a0fea52c53a5697a30d094c51b5f3146b8d71ae61b157eafd2c619be5ce66a785b9aeb3cecd1946b9b1eb3d3c6099ec2d26ca172b88912e57a4fd02852b42ccfa6fb0453d726b98684a6452ad2d59e8bd32cb39af3b5546b97ab9ccc95d2cbfa5665cfe2b1916b5ccc353ebe9e8d727a53d7ab9334c35d63337) (k 7 13 0x27d5f53c6194abf0a55390eb78a74676e50d6e1875f0a1ac66259932d3466ce30ccd24aaacc4992966edf29e11999afcd3b3aae0d3b3a9ebf5bcfc8c9a65fa7eab866ac4992966ecf16933cbfa2aa2cfe32a5aae19f1950e6ed7))
(br 106
(br 151 (k 6 10 0x5b5b36944cd4a6e58d47d864e5454fd15849455cd7c5c57f4b186b18c353ebf37109a4a9e182c313fb6a94b916652a7e60b36aa5955558c529834f9ea2b19) (k 7 14 0x29498ccd25133afa968cc242e53e29e9e294b330d7f370932cc599dd4baf830d33b3b0f5f464b75f899986bfa794fa18509a65fae491294c39bb7c59ebe538c357c59dcd7d5b94f27f5561c9897e5ba2b5f22a61df5a60b3539bed3a58d32fe6e19ab6e14c2d14aaa8aa7ddc5c97ec10cd5c6ab3f0cda4a97158cc7c55543525151834f1335c6aa8aa8b3f58e3229f1950e6e2d290acaa2c6696d7))
(br 94
(br 190 (k 7 15 0xa1d3c7f2fc28cd3a7b3c2959e5fcdc69a6e2d349556328a94b90a4b1f1ae538b6d54aaa5b499992d1af3d5544cdaf39a789722abf31d864e54926661a9f194dd4b6688cad33d0dd33d852acbf2c6cab4d25574554b84cbcb291f31d8633cc766a135f) (br 151 (br 196 (k 5 8 0x29f19585494852d4f4b199a988b933531a789735cc76195f4653952e1365) (br 202 (k 5 10 0x27e6ea6f552cb490dd5a519a4aaf0926eaacc49fce4aaa669ca9ea4cb515) (k 7 14 0xb18c258cdf4f2c4a71ae5ca649d99b8717e4b9196b98ec3031d334957c816ead2a594953e330919a5de66618c35dd336bac65ae621bb3d5855548531a79494553184dc4212909634929f2d4e531b2a2a292b8c65374fd6155e7bc50c358d336ba62292b1a96abd953d84ee46165ab8aeab694f4cd37aa8b2af74f98a7229e84c655f2a4c5a5a7e5553f5867bad))) (br 196 (k 5 8 0xa7b3c50d33a79339fb5c42539485baa59658c9a71f) (br 202 (k 5 11 0x424d90bf35e9e4c8455392d4e6ba84d949f9576ba3f7717284ac48f97ec3) (br 208 (k 5 15 0x1094b429d9759cb72fcd38faae142b99ba7e6bd949fa3e58d336bddc5f9aeb117e4b91f2fdaec3) (k 7 13 0x464d9424a7a13651446ba6e8f86142434e9e4e6ba84d956e5f9a445943a7a122e4d74c914132a7d95ae6685fd9515496128d143315ae5fac48f93735d7ec317e335096794f6b8bf35e7e233554555d424b4ce5214963fad))))))
(br 178
(br 76 (k 6 10 0x25cdf31c558b74dcc397b5cb9424678fe6ba7e464dd8f9be198df6184b939515ba53cdd30c9796adca48914ae9e84c646eaa65ea5) (br 70 (k 7 12 0xab539166fb3453b5d0929e539be84a3258c832cebe37d1935cc6a530c548a725ca7adca7b7d9a2dc972fcdf6194f10abf2ae1229e44a9cc36b85f99a6586ca0cb35b8b7b5a9c538c6498b751a874f23e6b8c6c3061afd195b947090b35fa6e96b7d4b3b) (br 64 (k 6 13 0x4b5192d6849ae73232af98a230cc66a126b90c5311952a0c8ca8c930dd25cbf52b0c2dca347cdf6193f22572668bf849ae2874f106a7424b194ebf0e29c95ac337d4b3b) (br 58 (k 6 12 0x2fc8fc64dd1374b4dd5b8bf5493d8ccbcb493996956509ba34c869e4429823c9729ccb496da453b746ba8676272d34be12b1) (br 52 (k 6 10 0x11984916a537c212b7558fe62a336b2325fb0c23ecd6f97237c9761a126b8a1922abd3cbf17ec323f0937d4b3b) (br 46 (k 6 11 0x18cab1bab7187191522fcdd5b88ae8632a188fc64ddc4854866a1aac84c64ddb8cec5597d52c454f337296245094f5a7691a69bac2a797e2e5099ed543f8df305525ca732d1225298645b7676b1) (br 34 (k 6 10 0x2a4598b7558841fd19558e48a926b18dd37d095986eadc711fc6ba3f191bf431c90d4f4cd377133b1ba848b33759e5589c952cd2946fb0c5bae4d717e55c2676b1) (k 7 13 0x4648c90937cc610b122fcdd425635f0a31ba635b9098c962ab0bf5496e8c8a737d0958884ac45acf1064b97e4b5371fca7c649bd0cae37c661bea914ea7a131913eb71be84a9f719789727256afcdd618ad19e5b8d32852d2adbecd17e5bae42fdbea514ed71a62fcde49b0c42a7255c25633b))))))))
(k 7 14 0xa4972b7292dd27a6eaa49e9bb692ac54d2d2d0c335ccd2e56e10aa946cdc4366e96d0c29cbf8f9be2fd729f99e53d3f20d9a84b4c6ead2968c6db6969b896aa6f61524cb7455676a296da4cb42e746b9ac7375bcbc17e50acc8f6f916538df1155f9ba96cbd86524a92dc834bd9a2fd1f4fd2f5c8abafcb92ac5fcbe135f)))))))))))
(br 105
(br 136 (k 6 10 0x1371626a8d5a5a76af29a368fa57cc429c9b285624ec9b285522855e54d2926f3b4c56628ca929c835bb345498a2fd36c3) (br 154 (k 6 12 0xb32fc4ed5a5087b54962af15e9108f2ed29ad8635c6ee4ce7e54d2d35537a689cacd154fe76b907ba2b0ca3a7e67d3c5ca9254a5331) (br 160 (k 6 12 0x56d2b54d0912b54e8acd30c67d3cad94da9a8f31166678999e5554fcbb19cbde7eee1dc4763c9488ecf13fbb84e67a9ece17248a12b34c45fc5439b3d6e495455466f3b) (br 148 (k 6 13 0x589ab4529a9fab695a32a193f2de9eb91122c46967966cd145448f6c30cf9ca429fcec8697da694d436d309169a293baaa6f31) (br 106 (k 6 13 0x2ed1a50a9cbbb1f672dd47272a2d54bba8eaaacf8710926d664e51251e2b7d27e545498ac6459a7e98acea3d2c92a9698a4337) (br 76 (k 3 6 0xf246942aaa6f4d) (k 6 15 0x26f25625435843b9452844ea354eb3a8e2dd77d79615bf4a5170e13a790dc632ec5da06fa6258759cc354e9654d61aaa6f4d28aaaaa69b890a62b92fab4d14b3d4ca2cdd6365)))))))
(br 140 (k 7 14 0x182678cf354bf1aa5fae68a2cd1561cd433e8a97d042974561c4456d43444bfa295f291aa0a32649b3c942d54a55a2e8d5445293e8c35954122281186d52829aa2b3746cec284799da820a19dd16225153b94b3446ada66abb09) (br 95 (k 7 14 0x29b4524454ae446952af058982b930c34a934596953aaa6f3528a5151561c441fca94d4635c9265995e5158729141a68ea535555052b9a98d5b54d8894b30e5296cc4a98c35a672a88b98aa66a2a521674759e9659ca89dca7012ce661ddd4a8a8468eea530c9b59adc53e1e825454b08926d66a9987219bceca5ad6958a896ed516636d04a8d36762de5309) (br 148 (k 0 0 0x0) (br 150 (k 5 13 0x52a92348e7451459a9f4873149b149a2b0c5352fa294f09ca94c1a7cd572a133531) (br 165 (k 4 6 0x1512a49b9dd049da6f11) (br 170 (k 4 8 0x13ab721d67b9945c3ced37) (k 6 15 0x8893397d14adaa6a1d3d314241bcad2756e1988e2b90e53b8eb39454fc87c3ceca1a66989355c99a2f74528b5157677371435c5330b721ee6b3b0e9bcee82166cd2bd314de2369)))))))))))
  · exact (br 103
(br 136
(br 137
(br 147
(br 104 (k 4 7 0x599972d57455a6ead374bc9aea1966bb) (br 90 (k 6 15 0xb3b1ebda572d6758d5f55d3749b95666e8a7b0a75597a499769f28a639572f28ab10912c4c1a48f26ca32d5) (br 83 (k 4 7 0x4653716b4bd8e33aaca58b65593695b4cbf) (br 167 (k 4 7 0x314a120c9332c244b6a2a6eab156bd9366f) (br 181 (br 76 (k 5 15 0x52d635758eb7ab6aacb5595452b4bca5cd5371a745) (k 1 1 0x145)) (k 5 7 0x31d37204d915627d8eb095fa29aa2acbba64df5d))))))
(br 150 (k 6 11 0x2aca2d8cc4ad6d3b36bba46afd2c2d54f3466e3991e53e8a55aec91966b59235ad4b55a56294d1335762d66927ca74db1ca2866348f64e56231d61ae8a2a6e7b2c56a4dd2b2c54ed3) (br 165 (k 6 14 0xa1da559314a9364b5ab3195254715f57632a6cd53b16aa3a9b3109aa3269b1cab169366caaacdc5666ea6ac7458b86997e55c5d314ad49539455a9454dcc76886987d2b94f652c48ba9269c3a9f39) (k 7 11 0x95aecd32869a94f4da56c714769adeab11734543aca8e246aca5ebd376aa1a2a7dec45ef653b4e9b370ab9b93721e321314bcf6b6ded7626abd96b374658e1365dcdec6464a3ce42ec7b3562e5396b3756da7451a622ec3d954d9b95626c45eca9796a6ecad8e4bd3b4d68b51))))
(br 105 (k 7 15 0x4e491cdcab31cd51426a8d9a597e5886acad2343c9ca593735523439467d069162ab464374d36356ca5a929bc8c2eadaaa96343938ab5853796a4449d39a5b3ec1aeab3ab23550e51abc96a4e2ad61356ba53a4a24aa6ab337354918bb345751766aceac92729cb5a6443ad45664e8ca8e8fa9a9ad74aea6b4128258c9466c5e9626296d2d7559d5923e96a4acdb18cd49eb745) (br 101 (k 6 12 0x2c7272bcd74ac5be624d9ae2ce4e4bd5eab25e43891c9cbb5f856ada2d6ba5ec9e962fe2ad514b438a8b1f2743c22cbb43a9b4bb982bca5a5ad4a143cab598439674b51ab652ec745) (br 145 (k 6 12 0x5654f2ed2717d3361e9c9762aabeacd8f17da585d6652d9799a5b9394db7aac2b4bd4b6622bc2daacbb12a9b9389ca2d174959ac719a2ec9b0cd59b1eab93b54668bf17b753364ea6a4b37) (k 7 14 0x5796ad515e4199a5ab1c8f10fc5936578c1b26d9b4ec7ad6b30bfa09aa9331f439388b14c8324caf9daac55a8c2d4bf1ba87938dd4d95e575174959a344d717e5096b4524eb1a8616a8314ca3408922d4e73717e5ab54669ae57a4ea5aae76bb)))))
(br 139
(br 141
(br 105
(k 6 12 0x1222ee69354960d2a1314dd29e9f090b1356125f0a5a7b412f4d58492a7d1096c9267314d4857aab86aa8493604244bb4aca950af662a2a6c2e68151d2312d426a89b2fcbb2dd7acd)
(br 102
(k 6 14 0x28c212c4a6cc52a5423c8e62a4c545c8c5baec2aa9baf4a551854af4a535646234d522ce65dafc0f258a350a268b63b88d26ca95089b2a4a1529aaab14a5d962dd)
(br 132
(k 6 12 0x1765a8eb41264bd2c44dd7e90a7a58895afd3d2c521c4923d9921354b124258e274ab70a35f85fcc5219196a6e92b26ca9559977b1566e9414853191db44ca422fd314857a2f562c5)
(br 107 (k 6 14 0x2728aa8a9ea422d54198d9491e3c77263732a648c0d6a32ec6791aacbfac89196a5fa8cdd2ef0628c9b31553a5cec2fd46d9046aee46bd13153cbb19e4639ae618aab2d546cb) (br 82 (k 5 8 0x16d50d7b5345fa6ea5c54bda973d1432a696aaa6ea0d145096a5f8bfb996d564a9aaa6f31) (br 62 (k 4 6 0xf2a5a84ab3745e9ab31) (br 77 (br 162 (k 2 3 0x17b50cdd) (br 152 (k 5 9 0x2b2448b19c9523cc8cb2a76485595ecdc6a8a95e8a355f0eb4a829bafcab) (br 85 (k 1 1 0x143) (k 5 15 0x54912bd254b1304d5aaaf2bf1235fb153750c50d7bac8d5c0922a129aa0a72dd)))) (k 2 3 0xb12accb))))))))
(br 101
(k 7 14 0x1ae9dd4c6adcd2304d5214ae96ab1aab5156dd89855a8b4b4ad064853991abc0d740d4c388b690a9b450a2adf3515b4100ef22fa5b5bf4a425353169a424d731642aba5a8c9da9e9892b54e8a9195e6ad5c40a564af064984d696c3a04bf8988c97ea360d13398afab92bb7a4648daabb)
(br 105
(br 132 (k 7 11 0x11f485372ac909813666e4e63f4b1355053947e977306cae737a5daca0a6363156638ab568c72ae8fab536629ba5fc8c4d4a0cdd53585023293d2c58e2c541558ad2aca76acac262ad314dd578b14dd4531d424dcc73557a355b313) (br 138 (k 5 9 0xacd2c2a765604a947d3695cc42b2b150a3e5e9aacd) (br 156 (k 7 15 0x4d69aa0d153731cab28b595cc5068b6310255cad230a91bab157831d5eb14d47d509b217b4853657cdc28c854d95e58b1d7b131594d94d578fa14d54d0263a6caf5ecc4a694d55848cb758d95779b8a2d9557a9953c495747efa2c6b215340a857acd) (k 7 12 0x18116364e26bb125349128cb342eca9575933025d9532b5792247cd566aa62bcd515c691ed9b2349bad28cd94d989d144f46a962a694690cd49ad068a12257a9b354f4d91225797a6cc857389892ac4d52f59b4b))))
(br 137 (br 99 (k 7 14 0x1aa5294e559464ad77651aa58e049c976558aba59ba850486cb4b4be6aa68554c54ac7ac693050a326ece5364646f5192618b372d52353531b1850a326ea6d2bae841a6ca324e9618aa1374b5176adc6612bd14b55927731aad9) (br 93 (br 177 (k 3 6 0x1312a254a873735545) (k 7 15 0x1ed3b9b8a2a733b56cd95fa467f137509ba91abc9199c48cd52ad4f4dd5e4dd452797753ccf4b08cd169652ce65fa462d4bf6a96555e7c9b8ab355454de979314b9b9566a86526f4ba2e1c9ba561359b91e55a8485b28b1357022428f2128c9529acdcd55e9b36f)) (br 165 (k 7 15 0x24337409aaa148cdd2de09ec395f375bd6115e6cd15023284d57b875bcd947a8c47a4cb496a28cb59c9354ac57cde8a2be4211a60932529aaaf2daac5152155939485535bd612325ad148f5199c319524d891abd46595262cea39d937b99b273) (k 5 7 0x1aaa148cdd0e6c9aac9ba3290a46a3123272a2a9b2b56d4763)))) (k 7 13 0xbeaa69ba8e126389babe8b4b5bd3b2c618e6ad8d4a4d99a9895e52d6129737057d2e6f833064da4d4314152e8a50e6e2fd436ad8c19a57a2b166ad5e76bb1761425fda5594659a6b9372bc39b1cb191e506de4d58ebb8484ed2b84b54a331e9642498b1c4c536399af5326284cde7249939212c75bc50612a78b4947399dd2c5798ea5926b2c855723)))))
(br 151
(br 101 (br 169 (k 6 13 0x4695ab52fd19374354bda592713d875bd7d4f63295927919275fa2c5f8ab91a767f14b4094b39956a3) (br 85 (k 5 8 0x1531312b90a8d6f166519cc53626919fc273231ce425345b5194d89abc27e4659a762ce2727) (k 7 13 0x4d420ca3b9b0649cd18ef4bb194bad90f2be562eca32bd0f89857c4d5b1474bb7a0421e8aa68a32cd83a5959506c6ad94528b4117f4d9d9cd2321ebdb062f70fb185693e59c9c13e56c9cb6a535e4629f275a5155bc7358e264565635c8c97e732daa69235e97e8ba589ea649124689a8450a328310e8d5788314a4995ab52fd76d5))) (br 137 (k 7 13 0xa2c3c24641dace62b91eb315358eb63d96727087d6d263149395b1c879a2ad95bbda9ec3ade4ad8ea30c59b895cdede59a9a264d52d9462a2a2adf09109d2a6f6b34454ad61e05b63935355594fe9496a92b393aac4093231cab5296231d7a6a89acdc6aa6b190ab31d69a4aa29b963a6c8ca697add848ab22ad50fa58b1da2142a1a4e6e9a2c725ab09aaa2a9a9bdec91d8e9ebb) (br 157 (k 6 11 0x29aab4e4939634ad7b49e8a24ebf14393ad256697196a84254f346f7155252b4966e29b7b49d56bb) (br 93 (k 6 11 0xb196f58cbf0921caf4c4cd0cd50a5a35d4f243275bd5658c4f6f65a9b32716a6c8d993d2c5aa9e68c85aa0593e94a39967094c4509ba59b358e53e6f23) (k 7 15 0x25c25313345f143509a26eabc212c3d2d6f43c73a994b22d2b63a6e15e3b927655cc1defb494b451a1e6a927a998e5b18e2f0ad3352bb2848a5765a4a5b2119a6ba9e96d353755c8c8f85799a8b0edaa22c7f28d1e2136b1e4b50ed8e19ad51cc8f08f15cc7938e7532da6e3651f17b52e4e579aed54dcd61655cd2db5af72712624ee78b296d75586393d2b497092d6cd1aa5191e8708d6aabe56b3)))))
(br 145
(br 106
(br 144 (k 7 15 0x50c52a12becd5311423889a1b2a496b31aa9199aaf455dadacafa53d79344b54c6ca2d6eaad157606126baaaa7b12a1a92a39494266295d345951629ea39a549aaa3284b342d2a6d24d9a79315a8a558c52d3c9135d333d) (br 135 (k 7 13 0x4f424dae3492a4f5419da56b346c35c692549ea833b12b2b59a0c4a95e8b179536cac788916f35505274f47f9d8953455eab09ad2cb73593d3c8a55f93b53547135aecf626cb15e59a122ccbf8999ad3) (br 132 (br 102 (k 3 4 0xad2c4791ae81) (br 88 (k 3 4 0x2f45d2b54d) (k 7 15 0xbd08959a345da0cb49225aaac2455ad30528db594d6fa5644d1b6daae9414d55aa69e41e55a5a97b7515a1a26baecaf22e96659a767232574bda59742ecd92455a6896a52afc56d4f54c34d6a48d2e6a9ba8e9d8aecd5474eeaaa6865d9c754ee621a73551d3749e3313))) (br 147 (br 140 (k 5 9 0x505852f4acad68997f7d5d4cd16aa0db4a0a9f3d) (k 7 14 0x159544524993654226e3791e45a86b2644f2aad74c4a926cab34f132576926caa2b52ae254b134692254b14c94929448b8663aaf593c93d52c952fdb34109e89e2e9625fe2702a08659f46d234f254d372c4509ae9bd3d412dad1a494134553132aeb0ea09a2b32d6ada76abcdeb33515d50692348aea6a9ea85a51168d5554153eb2069aeaaa9e9f5412d5b331)) (k 6 14 0x504bdc64aeb1f250a1234ab458c22c64a366823996a4f4953ecc498a9439956658b55db5caea9e1128b53e628ca4acd)))))
(br 141
(br 160 (br 132 (k 5 9 0x1b15d53916d62696ba949ac8bd5fd74ac963551895b6ea58a974d) (br 107 (k 6 10 0x14632ca327e3c3b162dbb1e55996771466592755a7c2934b645594693d645594c949588b15eacc55d733f8ce399466595753) (k 7 14 0x5b4b6b2b7163ca5ad3494e49baaf5d1b22352506c455696a2d4ea245535889295b6916599525593657a2b24aa346cab2a5af4fa312b6a6d0f312ae526765b58fb1a9eacaa6a514b2c749598ab2c6b3db95555d3e52d3d2c58e52f5a234bd3753d2929ccb732d1949c78a4a872d5f56d2ca58f333d5d555b88265225ee34a5d5cb531eba564b152ea727))) (br 94 (k 7 13 0xa12fcb51ae5fd3450a123e96a485715654d468609b284dc5955348a2cca31526697659a84a7a4a5361290a34d3ad16a424cd244d74689092266a354d2288499a6ba4e8d34e6caea4aa794a5a96353d9a848cb6ba4f53091335164ca129296ab12629399a5654d5252d1af39466ba4c8a49b33135ccda789135d6a2f6a9b0a674d752e92b9ada8cce4a6cc4a4b1662a9e98cee1365) (br 88 (br 178 (k 4 7 0x1214b490de539264668c79ca4ea3a7709142b5) (k 7 15 0x52a632d4857516b3d494cd42498a9e669ae9294f4c9a208d42cc477262a1495474e54b4ee134d171968374d284dc5499d84ee134d508d7244a54c5093be244e49552e9a90a7a9294f49ccd968a5424ef7d27298a7a54e4b59)) (br 82 (k 6 11 0x17d5b4cd4f448ada6e8acde5214c89eced274c56a0632348b559469155e9e4e6136529e0914085b3151d374e6124c9a34d) (k 6 15 0x2b2c4cc5214e4dd364a94954f24a9cb34d7050afd4b484d93366292a8e9b89ba8c6d1fe730927296a42d111ab8aca4f52116655977596b9374861250d394f64e99)))))
(br 155
(br 144 (k 5 11 0x66a62a7af4a4d6424e992d73abe94f2d57a66d945aa13750af55d5abe9535e9bb35165a7a6b3d) (k 7 14 0x2f4b12d4a52ba9589f5d96a529a2588d1aca9b1324acd5049c8b5988a4d94b2e4452481b2dd682555492b3392645cd6f4e6b26c6eb41ae85a91669966bd564b12caac9b29da93419e89daaedcaa44cde4bda7a9dd2430f656057370ed6ada765ad3babd666b272ae5349dcd75a171aea3555294bdd373626b592f54d3349595651ac713a9939554abd3535588a8aaf351574eeb25fd74a8d368309))
(br 99
(br 88 (k 6 10 0x12b20c244a53350925876b3109509a25996a69a2c314d157a12214af489094959aab0a12b5256694abb) (br 160 (k 4 9 0x5297b314e409f4cab5365292a27c9c2ed4709) (br 94 (k 6 12 0x113028532a7a129b34e26425766691426e26278ba9e9064599a19a84a84ad51866a84dd5d9a442484d3d36519769f) (br 154 (k 6 13 0x314a11d4b5132899163aa6c4c8ea9117934626ac91328e9ea52bd310ba90947091365295e98a123307917556519769f0529027913ca350ae62b531a4aae42a3f53) (k 6 15 0x1392bc4c9e9a454d7334672a5a928ca4e7d2429f2449c93e90abd090bca645f65b4f2d4d10819ca4298a9f09b2a945e4d153e268494f34498c254b4d)))))
(br 85
(br 169 (k 6 11 0xa5142335a6cc94fb6a576524ea0e3c44cd787965939a6a0a4c44cd73361e6993912735296aaacf4193d245071a16ef65adccc993556539504b64d54128e96cb) (br 183 (k 6 11 0x89a128d15c4ad4b652129391a992cb590c4c4e5a578426da48c84a1e3c84aceca24259d94af351366690a3b892b349b5084ca84832249526cdd3455eb129652e12ac94da7a4f41) (br 204 (k 6 10 0xa91463c97eaca428d11a90860d9484b16572428d9aa649e94f49d09be891425334118f5e55eb9a765096d565094b4cd286fab1095df44aefa57b2ab243e82a5) (br 211 (k 5 10 0x3350962e9ab8e24a5212d6b173515eb992d1dcafbeac49cae696a4f41) (br 218 (k 6 12 0x1210852bca1b28b6a4266a1365be9254f6b2b11a6958bf0e66b95ea34685b6fa8dc49651366ba64ae6bc84b13832db654f9094c563350234aecaa51094c61e96a725d8a5c25316997963cb316e4f41) (br 225 (k 6 8 0x66b174d29449e7628d5e96cd45da4e284af312d7df66a9f13649d5e49e7696ac449e7649d9649e5b41) (br 190 (k 7 15 0x4843293e908c695a8c66a2c2c702235433149ba5aba294af2c5095499b0f15e4ed477b2d22956a908c6426f6bb052509b2db45727c90e266a5894a27cb11c8b13297963cb316e832714984a5a2c6262249526cc55799ad3) (k 6 13 0xa14eccb2825ec8b4ae1229f6532e4249abc205892db659a94a5893b63e830f2722b93d2ff124d5622136d2c49aa869ea6244a128ca4448902c1a96ca0e6b35e58f2965ba0c9c6692618d5e2c702d3))))))))
(br 71 (k 7 14 0x8b045967274854f4d99a29ea0af612bb176338e74b0b55dc4c4b66a284b32b4992d43f96a8d5e8abc2682d30b548662aca9e53e26a32f61664399cd744e96b78fe4ac8752cd7ab80fe9b5190e90c254f17acd698a0a6ad344e4f53) (k 7 14 0x2929b0b74b0b6d3149a5af6ada8c2ce928b1a651a4c599477314b5bd7b56d4669b64506131f1573664ea7856ade12668b12952106eaf4b74d8e7093354f09b215625b96aadb5d4643c9352c4dc9e262c689a9e6ba8c7f1579aa969ca832765a04698cd35eae424cd212d7a590935e1e93a26424d726aa5c9d9665)))))))
(br 105 (k 7 14 0x14b2964894b4d9565dd655b0bdaccad89257491624668a4885396a409f49b245421fcbb2d4915e85ec3d0b1305994f134ad324569244d4528632af112bca8aa4cc49093258848af55724c90922af568851cc95abc87484ab90a792c56624d7f09) (br 101 (k 7 14 0x731fc8b2ec43c8b2ecaf51e96b3122579778305fc9d319da8e87a4a17b4b8cdcd5b126c19672b046d2e322d4af22a8ca8b3b59d5f4ac8cd1e1e3f8c7abeb52b284c3cbf939192fd771316aa097e4294b51d6f4ad16ab8ff53) (k 7 13 0x19d24f4531caf21e6395eab2825597e9b1274951f5faaaa0a6e559452f71555e32a1a42bb2325a956b9aaa2f745485155d859c64b524cab1664d95650d1c5aa429bb4ebb9565faee964848cd2d5563852d2657ad45796aa10a4a6d43372fe4e16c6b9ac7b22aa2cec30696d5cac2f4afa59459d8af95acc50a7657aae1f13)))))))
(br 106
(br 105
(br 136
(k 7 15 0x4895ad98b92655d2cbf2c426d7e3e8bf578912244e8faa489244a846cad46caf50e174bd2b563311e4284b529cb14395f52cb15595e21caf19695ab699afcb15b8afafc792c647271422c64ab2a2aa28a1244b12d3453485164b5914240d7565665155e4f2284b111a50a9e9251d1748e32cd15e3f89fa97312d65ac9ebe57533a386cd153555c57557b4b52ccaf26ccc452d7d5c68a9accd2b8ba4713)
(br 139
(br 137 (k 7 15 0x6c9773726e5dcd52b15e5f8bfc9b0f2124695d8c9ad742ee4291a57571354855e1ef3e4853748e9eaf8a15557f4b16f52e6aa294750e6215643abcd99ba570914e638a15f85dd5cfe1ed6b1bc122469eca726d021c8bb9a956334decb0c2aead55f332668ca622f2aac8531a385ca32a117e6b3f) (br 132 (k 7 15 0x5da5c912645db26a2a9655d6266ab4469328312e5598e8929a669572bd5a950795c976162b92ed5e6390e9b5544d702cb8afaa8af5da9c29c99a1e964ce4266b2ca0a8e9ba6a335152466647c9ad0537a58a0a8b314de365151550656bf) (br 102 (k 6 15 0x12350d2b4cd6d5151522a5753d3293151429b484568f315dd8f5154f2052350921beae44c6668da4a5a62acca8a5f572892e28a9719e9e49ea8b19) (k 7 15 0x9aafb4b48c4dd4147ca3a33254d6969584f574bb99d145ad7d47e96a9a46486362427d5355d2ceab8ee578b24947d50a873da2937135a2a7f4b54d1b48f0227a8ca429ad16ee2c53d28a8723e2cafeda23e50aaf45b1ae45f90e4a962215224cc572ec5a922569424cd7abf1744cd7a2e95aa6ac495050d95254d57aa6c8443a9b3d5c93d2547d1694da1ca2ad25aae51225487245b331))))
(br 160
(k 7 14 0x1274c509212a2a9f4724a10e58ae4792654993a8a21eb952662848b157aac8ca3ea2a8e51531426a62ad4595ab6a1adc4cd721493667a489ac79172952c4bf9383f8b15caf54d2ae6215f4b13656ac456a54a6afe1323)
(br 163
(br 145 (k 6 11 0x9ea42b923290b34a7a4aa59552934d99cc45795d5c95d4a8aaabc8f15cab24d3611a3cd355d568bd5fc24aba968797f13) (k 7 15 0x54d5b4cc2ae96a1a668794b2fe328aa570923e95d1417b0922515a5a8695a933121e5156f4cd0fb593f23caf558cb2fd5bc18af32c6615eab1969f9562e8cd831fa9227e7f2fc9632d492b8af116cb524de15e9fa1e8723cbf524f713))
(br 145 (br 91 (k 6 11 0xd921e90a66b91215450f4cd1f5cd3c3c9b24cd73271722b52a58abc4ccf2a4a4292a32cd1212fd726c96309) (br 95 (br 49 (k 5 9 0x43c2bcb99aa4e958b99bc242859a5c8bb57ccc6695f25) (br 73 (k 3 5 0x84a62bd13384d3475) (k 7 15 0x42492a7a99b1ebb86914d1947c7f3793d63d3315a479bc66bd1370df495ee5411e6f5ee0c3d86b149348a68c9bd7a3f24a4c5378486f99933425131fd348ca4a7506b10d971fd1f5e9274af2a2d7063a92c4ce9a1f8ea57))) (br 99 (k 5 7 0x9528498a6c2792a58abc2ac934a96265c2421ab63f865c3caf13) (k 7 15 0xbd2e4852845747c5998c50972930b11426598c8999ab3166b3b1e138a68c93cf618d2b558b949abc24d7a4e96a2e49b5791f1325cabcb15989b659bc5d8572ed1f598bb2265892a259768f89c5892a13897772ac359624a956b7a3e6f579dc558ae2ccc64986f32c2ac6fb389c50acc7757a367f262668b92f4cd0ee3fb2a55acccb84884a446d3664e11e57c24af8c637d3e4297)))) (br 91 (k 5 10 0x48963534cd490b143abea49e4ada66959534ce4ea2ae4a4a87311223c9725f9630910e95962af) (k 7 15 0x539bd0f23caf17a65a9257296ad93f99a568710943e56a184c9625c942a723c7f2ed5b89d7c8ca9eb9a7e2e487878cb5785dab713afe3c3790e5251e57843c4d4bafe0ca791e57a1e4ad4f56d4b50ebf771212c4a72fe4e4847f2c4a72fd72484b152e12645190d24cd56a4c9c56c9b32d734f23345166b3c245164e9ba568acc50f53)))))))
(br 107
(br 141
(br 145 (k 6 15 0x17a4696a5985aa6efe49c9731d562dd276589b464b7d7a7c5f136659566f1964da4e2189e63e3c6392e4196e3995618cb72ad774f09f4da329396e3990631d565dafc998b7559970f) (k 4 6 0x2d4425414d976bf2874b))
(br 137
(br 145 (k 6 8 0x1777b58d571095798f4b1114c6ba4d52f50e1252cbb32cab5a9a3270cb2ae6aa6a622d25ad767b0f) (k 7 14 0x4452f49c22ebe2be934bcbb93afc2bebf54d119395f31aaca1da4af943524b5ac69fd553d97aa64fcb7a7f35a38aca8f3322b3f515579d933888af266ab13a57956bb8bc6417f2746493a335f5dd56a993550c486333d197338b855a7e99cd68e15e4fabe9fcd5319dd2c15ecb23c9321e5e46435aee97a355353556ab84990e55cd6770f))
(br 101
(br 145 (k 6 13 0x57e4e791ac1fcab2bcbb99b34c0ac6b4cbc1773366d45570af93d2c9385d978f266c244693193aa25b86b4be6b0f262566661438d2137d9a8c4a6b4f4cd179e93345e9b21) (k 7 14 0x4cccc3ca8497093cce5e9ea42b557c1262d8ded78c755cbca2a8eb0c5d11999474eec614755ccea7190932ae5e1272f9d827cbd219ac3ca9a8e13a66c64998d62e4bd498af0f2324e91a2ba4eb50af46aae5e1ac8710e55cbe762bd7309b3790e4f9573354e2f4b))
(br 93 (br 145 (br 144 (k 5 8 0xa4aaf7d1325a956bd334bea929899b652673d29e99aaf4d) (k 6 15 0x50499344b526a8c91a5357e259112ba2e5a9175b8a7c65272dd573316a53d1f4bcbf2d4ab99d4499d5c3b9568b8f74b0951e47fbd91f2f58e4c541b4a96524a6dcd1f9996b09)) (k 6 11 0x11f4bd2545c8ba4eb516b4122e889175fccc5babeab04ea1cab9796e26693a7ebdcbc5fa7b359d89ea8a5595e5ea23338bc649996a3d93b5588fccd631ce2f4b1565aa7743)) (br 145 (br 77 (k 5 9 0x11f446667324e7f132af16ac725c938b62549128499578af6392eab) (br 73 (k 5 12 0x5b4b98e57d2d3b09ec845b63c772cc5998e4e4ce324696eab) (k 7 15 0x2bc87a4e7b1274655e87a664663ea38f649caf4b0b7878b799cec998574cc2ce662b93325f2ead91e4e87850c3b53d5b4ee1ec990c90a1e5724e8cccc336666b318879cc6749c2cccd93a8e972bd1a13a35c3c35abd6eab))) (k 6 12 0x2849b14947ca197a8f4b25ea3ad424c728a97aab14b2ae5ea9a3f0f25e8aa1e8faaf4136a5647e43d1f4554d516e6297199acec55a322c68311))))))
(br 101
(br 145
(br 147 (br 158 (k 6 10 0x2d50f2bcbf2aaa0a928c9415f96abd0c763cb399921a78b9a096aab0a1556ba56cbba78bd5ad7c2cca52e5425596a4b8632ad5e99) (k 7 14 0x14f42511545315245599a5eccc525a35fa96b3a233b1532fd4bc6d044ee325568290df4a08bdaaabf751558c9672fc54d7e97d5682204b998db45b4ad8496d5cab22d4ad224d1284b9559493450912250a825c9a2ab3186b2964b9e4aac844fc4d32265092e57a2cebf9dcd4545599a899d24d95562226655afd4b3355998a835d)) (br 141 (k 5 9 0x19a2fccdb6b4ab714a9099a8d19a46e5c66973192322fccd98a8f5f) (br 135 (k 6 9 0x4ec97a427f262a0aa28d09da7cfe4698f5f212a7a7653d3b528c71fc9f8995e1fd73352c6528a0d8e126685cb369e4f4cd9d95eb7) (br 132 (k 6 11 0x4ac8645b276f1414d6de2fd13ae99ac710a66ccc97a3e3f8ca5793e4cd6f5f96abb04da2c674cd7e558de3b84d977354655f4b14b9a89ad2c97a6ac72bc7e2fcaf55d4b4d756336ba97) (k 7 12 0x4f55f4f0b9a6a7a537129acc42ee6aa4a8e98a56afc4c34a925ca328bb342fd722e4b71fca597eaf9d93d27ab72e5892b25cd45490f2a4c449ec842c7555d53d5097319668bb27a92abacaa9b511552bca52ed7e9e99a5cdb66333)))))
(br 139
(k 7 12 0x2830927f3b1195052f8499a16139cfe7773212a2cac9d8b7b9c6ca091b31d7e2dd6a2774b55cc78cd4c2ed7e9e8d927a52d3da2c654a13da2c655e2dd195c94116f4be6a4dd2cab28aaac66121e4b7234a114550973196690950663331314d942559874bcab2aabf9a93f2aebe2aaa2abea3a7f35057c8542a292135cf53b1895c6aa9aa7ab08b8d5561abccc336aaafa9e84cbe3313)
(br 136
(br 137 (k 5 8 0x1f67e5acc48ccbd2b09f2ad7e15eaba59458cc9c8ca5f33) (br 102 (k 5 7 0xd2388f240d2c194a1ac8f30f2a214f3352e8abeaeb19) (br 87 (k 5 6 0x13f2f2ac5a8d252d338c933465568709d4bc6f99956bf) (br 77 (k 5 10 0x11650a1e76a38de4f9574b07f2ec8b9da6652a8a3775368ca5a3298cce4ebf) (br 82 (k 5 11 0x87aaa4ee339d232879331bca73457f6d068c9d3f4cd63a4af26c955ac9593668b8d) (br 147 (br 62 (k 2 2 0x2d50f) (k 6 15 0x15b4ad5358c3cccda96644ed2b54d335fe24d9276b3853976a8b2f3bb9ab62748d298933185f97a55a325a9b34ba994bb18b53656613b2f682bf1b2b529644aad1999a5687)) (k 2 2 0x52d33)))))))
(br 157
(br 154 (k 7 13 0x44d1f099c9d094feb29ea6215d5fb0e55cce268fd5449d7e16793a2692afd4f99aaea2893906bf53caf4c499c4d6b4b28a12e9f4fc46abe9654d7e52d7b2d55725f0664d87604b55ec99af65ad2c5dd16262aa59cce7b1924e95933257835f85cc65274c696233339e8a71fc772ccab0d6558c6af10a2cd318aa7e270f) (k 7 12 0x55431b731573358e4e95a3e5462b41141b6b66d293d586f658d33a8abe4f509455455ee4f0f24abdabe495155564f4b226a98bd43d09455252ef3d59965505492c8755053d57ca0c9565508a52bd1333466a275faaa3f19))
(br 141
(k 0 0 0x0)
(br 160
(k 6 15 0x8ca4a98a928f927466e6c1cbd4717a43d454251955b062da5267a1565b5beab274248fd165ea3a633324e51d3f6669763212a7a8b5b109516668ca4a8fd4c60d6eafaa6a3a5f2b)
(br 163
(k 5 9 0x5554f5154b2633556c9aa97531338c899224b96249f96d2e666a2c65499ac4d2b)
(br 166
(k 4 5 0x15697d2ca5d544cd5644d339796f0f)
(br 169 (k 6 12 0x4253f9a8cd4d667550bd57d835f821c8d49a665398f2724ebf978c72349fc9c9718f2f55d2c516662665cc9d4f3348fc265e2969fcd62719) (br 91 (k 5 8 0x515772be5f0f05ca1266c645597b0f9782f63287cbeb333) (br 175 (k 5 10 0x16360c59916499764fd0f13306599274bcbb2fe269f24e14f0f1fd2f89ae6ab56c4d65f2b) (br 149 (k 3 3 0x11a52e6b2f) (br 153 (k 6 11 0x4650f0a7cf54919b554d6322ab19b49272fd192ae9628b6b6cd831d4932f4ab87cbc8784997a55c3d6917a5f9574b0bd508ab2f566334bdaac665f59) (br 173 (k 2 2 0x5cd63) (br 151 (k 6 15 0x14f2d6a7a8b552aa9ea8b0f24e49c8ca4eabb984e97ab6a9e438aa3891a8cdcd26264bdd98a7a9335467074b11949e9763) (k 4 8 0x14b08d2bc8360e970f29652d6763ee659c9d3f))))))))))))))))
(br 141 (k 5 10 0xbd284d91a25f8bf4da1226d9a1fcbf3457657d6687c8d13) (br 137 (br 139 (k 5 8 0xbf29c5fb12919fd6d1424a97e6895b1909f8ca465a91948cae4cd4b2bd569b17e4f956bb) (br 151 (k 5 8 0x459bc48d19458d1ada4c43e6e9192343e4e1a26b5cc88ab632ab4ac34556bb) (br 145 (k 6 14 0x55a564d9776f0992d6d6d1a9e68c9d6958c989319aa235d55c49d56d397aa6d2c6894d5fc242b95d49cbf499670f) (br 85 (k 6 15 0x46406f2fc5727ed62feef4b15f0f0d737319374d845b265dcdcbf15d773f9454fd4b8ccd4878ff4d) (k 4 7 0x264bf2f54d9aa4c2d4999aa9a9b))))) (k 7 12 0x3349b88aacb715f26d35222b755cac24e66d2c66a2cb724e66a12ab19a57cad672f45c84a4e5799a57c994592733696958a12fcd10a193a94285624652a4657eaf07f49d1950962cd166998b65797b09558bf2842964e57acd262125ae0d4d57c990bf9389598a1266aad3723084cbe66889338b9362fcb72ad196685f9a3271624c926b28bf26e3e12a90a5ead2fdb22ad7b0933646bb))))))
(br 94
(br 145
(br 136 (k 7 14 0x1412c4ab54c99cdc4388f275372457e58a5b27156af2de55a6e4e54d496a6bb96658b349ca5a4b6ee589569bc4c0f64fa8d2f2c6622ecb1938a5a7d4d4b4b14be264b59ac70bf27c7b5052f5593144d2725eabb78b5a63332954f44cc6a6727a989394abf28d133358ecb0b169a26598b11ed4124b2f27d53558b1334bf44d8ed7) (br 107 (k 6 12 0x51d5b31c67d5ebfcccc0ad647cbf2dea626d8e52d6b5c899abd4f55b4c31da713266cb11aa098e55aec438de5b95619cd60ce9b3d89b4197f2ad8f53da621d8f1ecab31e8f5d86394a9f65d971b) (br 105 (k 7 14 0x46d335ac5d85891a9b5644dd9458acaacae67215e489b25cd35599997726e3731131177599c8b9b1aba2e6aea593115f59998bf8db34aba36a5d3ca6a6e63919484a1d355d4d44dc093548519b58a0a96a68dca09356bcb977090695dcb15c95d4266e1fcaf558b152d8f13) (k 7 14 0xcd31eb7c4c4da8c25d1f5c94628d3e29e9356d6f47d8e31e663159757e36cb12ea7a364fa6613f1328cb13358e47aac55abc27e364b8659572128ccd63adc4f8b11094f963131425b8f655b358e57aeca9aae5c95655d534ba361335053662a6b31135a6c248fa323fb34a5c4d8ebf))))
(br 151
(br 107 (br 89 (k 0 0 0x0) (br 101 (k 5 7 0x31d532aca9a26a097224d136393331c9344d7717) (k 6 15 0x9984451f4193a63ccc99d0daf23f4b57e2ebb09cd854b5da22a9cecb906ea329d8d688cce2e2671743e26ab))) (k 7 15 0x1564899a4cd3f8bc4d4b16384a9e294c589a4e1566ea6f133e99abb29652d5b5194f6aea6bd8b6b7a56458b93345b99976638b931cbb2bf091baa6cce2644c93a2666d857d2968c9bb53194999134b8872754687aac93a564b62666b1e22cb))
(br 157
(k 7 14 0xbf53d3f19c7f1ba8d956bb177131414e9724e6a624abf47e968a84ea8c51aacb919a679f84e926a3afc7729c9f998a5a2a126bf20e669d2e5162a48d65c6edecb73163647d3f27d1b5db2c5d8cd16a52ca0cfc66c9d036117e8c96a4fd4b19b3349d035324e10d7b49d2e334a551a1eab65c4537)
(br 154
(br 139 (br 101 (k 6 12 0x5cadf0917649b5c8488d11a6fa593e5fabe2e44fb1e7e1465ccfe8f1356c4fa7e6b93f27e2627e133317e98a3f2b) (br 107 (k 6 10 0x11952d41444a0ab284aee53d6f135552ed3fa585dac686d30c757e969f9334fcc75584995e63d2d334fd761ecc7265a713) (br 110 (k 5 12 0x26d42459765295cab24c4b89e5da7c9cd958f13) (br 95 (k 4 7 0x2aa9b9a713084b1e26c52ad31) (k 7 15 0x558de5c9a5651429f8c850c66aa58a6e5ac4c2ac9931c15cb163ab6269895e5dc8cd9489a627b14b32942b150572d30ab8983f8b931e7eaf95f1329689d3cb798e9bc2495cc5a634d765bb1427c692c626c1))))) (k 6 8 0x139a9c4ca59532beab51e2644d79524c798b2c54912162ab2de4e2d658abeab89b4c21cb1699766594731c9fd4e2654c9f2de86d7))
(br 139
(br 105
(br 137 (k 7 15 0x52d37a6a8f39424b0959aac8519131aac445366684a228ca6e95df4556ee557137529a88b32be9552c58eb0db44de72aa9774de32566635d051264466fa81686ee31f125deb24dd5958cf451d439c9314aeae17f39a593950d2b4c6124de7f65) (br 102 (br 136 (k 3 5 0x50aad254dd19) (br 190 (k 5 9 0x2aa84ad6bf13a57a242af55606729ea32a92d61c47b4ea6e8d956a129695b02d6ad6b9) (k 7 13 0x5b94f5bd3f556b3532d637837554bbacddc1943d1457221c9750ac4b58b1a3846aa6a1224b12e6b25beb4554a12ab59466a60f46b1c48926d55285620dcbb556efa11394de9a2ad3746eaa8a92b92aee8ce54a9ad6b19532aca6ae666a195f2b2bf53e378916e284d78d9562b2a19b898a7a95a87690f49ca857365))) (br 132 (k 6 12 0x4855d4c54d28e2ad37a5ac68da56a99374c4a9a632bc08dc5a54b57d379ea628ca436b2728aa3e8cad698a424f5394c498cde9a2374724d532dc814de824d1434ccfe57a3ebb) (br 107 (k 7 14 0x9f997314951f0ab9cb27211414fe4a27a5da8f5f2fd4f4fe4251d255f54153e3f4b5ac2c577b08b1b791f4fea62c58e5c89e96e90abd57330b710a6596e4f0be7e2dcbb31cfe16f6f379214cc99cc57f1b2668f94d5f64343) (k 7 12 0x1372b44f543a6afaa092b52d2117f1b17f3324a8ca436b26e99a3290cfeb2b92a69b8b5926a18d95628d8e534a1595371424feb369505722e4fa54d372ad2b46c4dd42b4a82b943855a7b5312e54c6c54ccd21488b92fca0cad5f31)))))
(br 107 (k 6 11 0x2de3fa0d632ac98d0c6e8dd13f4155ccca19565bcaf52d1f4445b2ae66bb266499724853d3358e5d86f13c9f4ce36cb2861965dce63215e5da7eacc64a99e9214f45fd351199a6313) (br 95 (br 101 (k 5 7 0x99946bbb345ba3309256afcc44598e9ea66958a957e6313) (k 5 15 0x4cd21aa921316969b829d634d926c59573952d3f565374ce331309ba8331424cd4d98b1b)) (br 93 (k 5 10 0x13f47c9f46c9094646e9ea59625284fb75372acb2c662666b1caf) (br 91 (k 4 6 0x51c6ccd1094c6669599acb) (br 87 (k 2 3 0x5596313) (k 6 15 0x4cd2b6ea622ae6e5a89b53d5b50cab52d115653f4dd338cc4c90ab2a59625197266c6caf842ae49b23489aa55644d414256a33453d4b9ca8e9fc4c84cce324ad3346dbacb)))))))
(k 7 15 0x1f49b294a344ea69317e4192e87a7c98adc4c61e4c65654d339392d49d3328e26ab12655822c6f4392eab2de4e21ca33e9530bf2c47fa9a4c43962ab4d95e2cccb196ab266488ee418fa9291e59add9a11e3795e58dac9cabaaad1e26d3048c9d7e518a4c9d398999a69858a265914a892265291966d4d56334bb50cd3af96ec70872dca9aacc76997665858b4cbba19334b626d7))))))
(br 91
(br 145
(br 136 (k 7 11 0x24e87122cd4bc99a1eab24e5592f530ad4e4579372d9896712aad4b45d95f2f2c64e254752944cc839ca043ca928ca44b166b1c87956bf25a196bf2c47d939272b55e2c4d11569b8b192ccd5143c43ebb274b59ad30af5052f999a6878b39389b1a69ca4eab32ea6d7) (k 7 15 0x266ab62d5309daee9e4d95647c6c4ad1b5188fc249b335762bccd55b1c2368d295355192655afc589320feb7ce4bf1dc935445f8b921ccd53c99afc6d21b29214cd5e234996ca3ed3109b7b0e2be425d89cc84cd638bf2e56f15ebf97eab54cc7999412de6f27cbf57e36cb))
(br 151
(k 7 15 0x88aec95accb908cc24b9234cd13b31eaaa28462e506a51428faaa5fd34a29baaacd6662333331ea6958a29577324cb310fa29159d8dd4664e4b59b3328a21e66d16776311fb0ade22f3360d575b267534ae22cb26647a2223d454194527686d79434c556b9abe4ecab05cdcca08de1accd57aae671754d964cd66d7)
(br 157 (k 7 15 0xbf17ea7aacdd0a5073a093d355fa3e28227afc9f8d92e2375960ccd9f89eccccd57b2c4189d2d92e55aed2b176b38ca4cc496326ea1f5960ca292e8c8974e90f57d1915c6966d566e91957ea6cd24e09d45ccc93cf93327927334fe4b8a9a8a731fe7e58545878a91fd2743d56bf65c4537) (br 154 (k 6 11 0x24e5595e98b4cc72ec5fb2c69d0c2fcb160cc793cac212a2b2e66162d7162a0ae5090b16b8b1a28cb2fe13336982bda66898b09057a3ed3a08c79bd14a298262cc4bf32e5717) (br 136 (br 149 (k 6 12 0x334af11754c8baa6874c56314f776695ed31562c4af335a65dc9cbba6293afc54eb221d539395e4c57e594ab31c6ed4d9acb) (k 7 12 0x26cab156d71ae93a861779998b5c6a6cd266d72bef61235335c92b34af2f635acea9b1f33ad81ccd7a9b342a59a6b2bc3da823355935d31a9ab6871ba50a8d56d315619b176998eafaecac92715669a3296a1e661ba96d348760cab45c98a2a9ca4e466666ed4d9a1775151f99b3499c9c9695369cc57ecb)) (br 101 (k 6 10 0x47d9a6b95ed32b298936bf2664cd5b54d2bac95526cb94257e4ce7b412b221d4d998af958a0ccd2b9ea429917318e365cd1927a5fd0666a5) (br 105 (br 88 (k 6 14 0x23645a56b9424d70938d98ea2a7290a6eb1aa6336576515a1ecbb6b84d0f6a0a752b5ca84bd84e99b335d94195c7c9ba3e1d95947e66a0976284d137656af) (k 6 15 0x8fc24d7334af0b935e3655b36958bb4acb96c86cc2545d58d7c793d4dd632c72bb28a38f8ac91a9ecad5e2bc8d3ad04a991aa0aca364de4cdae48a3e15695a4ca147d725049ecad5e99)) (k 5 8 0x6bb6463c7cb29656b8d7b99266cc6c5088d6cafc4c9632b))))))))
(br 105 (br 139 (k 7 11 0x18a8d634a096a509365fa74a693a56923312b2aaa621465acdcb695ec79c85a66e63ac34d9984e95b374fd39177334d68b1329abcaea2df4d54eb254eda2a6abce559b2851ce55708b1527254d36629293757c79125645426898a692a559a2b34a9851b368a515235d8af5598ed7) (k 7 14 0x9b11a6eb5c256a9cc4688de4594ecd2da6ec4cd743d1c31cd7b594735cde35c5e26ccd35d8f5fc2fa989b3351335c6b8bebe62d4356d2b54d47879133f8226a721cc735ebe3f99c6693689ab4a32f8d14c4d727254b149b2855eab19a44cd1335412d5319c931a58cd35e6657cafd564e35c66a2693aae5b23)) (k 7 12 0x6899aab3045586ed04cd8b8a685e9790eab51676bb16a6693349dba266b5aad3b96c4c96a725da4e4cd27a9c8c5582658a3faac55a8e4635ccd5d831556cd294af0af55c9e562565dc5c9aa9693aaaab4bcbf2d42d36b55b06a6aef2d16f2ee9693c8e26c7))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, true), (133, false), (139, false), (131, false), (135, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, false), (130, false), (109, false), (133, false), (111, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
