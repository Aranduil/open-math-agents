import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 1), (110, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 1), (131, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 1), (110, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 1), (131, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
    ClosedState 115 238 (0x2020040000000000000000000000000000, 0x9ffaa802200000000000000000000000) := by
  exact (br 105
(br 91
(br 102
(br 104 (k 6 13 0x109404425ba49d0f8a96625b1d4144d15c612c60eb91055c89321c852b4a95891a651028f91f83a1f5323aaca6aa8a5a3083aa045784a033723a4e4694654a56952489270d) (br 100 (k 4 5 0x5c92b0714e4ac54828ee4297ab3) (br 128 (k 5 13 0x2e5858fa2e93aee97057ae47120d2f4d2542c47f2bd2ead29c3549d8facc588f282a9add) (k 7 13 0x1c5454349928a86ab28e97a4cd454124496a6687a2a0998ea0a712a286a2a819c82cb694ba9a59a2b39a0ae44562e59a0e93a5e8fac48693a45d1f43c47d178290f5ee04938dd8785797dac97a3e8b91f8297b555c810915aaae49d172a6d14a54cc845684c8eab2a2b41132aad4447532829c52112e3da2a59ac572132ad2548aae4b14088129456ac5ab09))))
(br 132
(br 138
(k 5 14 0x27c4f4a34cd9f52d5e52ede4ed3e52d1f3713f671966ad3c930b9a6a4a6a925cf8b13558f27)
(br 110
(k 6 12 0x3e8712054a99069294879baa6a28a321d8e0d32717c8747a84a6a4249d6f52e3a8285290f2f5ad6194b4423c3b3594e21d26a921e93951484b2ca4a5d165e14493a6929485fa4764ab9)
(br 89
(k 6 13 0x354479524747d2f57223d1f639aa7510513ca33a95c3550a1f996508eea71012b5aa5098e20d2b34468a028528572b10b94a4d531e7653c46cfb161b99f47cc74dcbe354c74388525ed27f)
(br 82
(br 180 (k 4 5 0x4bc1f5a28ca142c5421ad9697) (br 166 (k 5 8 0x14f1c55525494962bcab431d42389294acf49ba6a99a5e4de3a908cb4de52d1) (br 201 (k 5 11 0x24ebbc7caf31d2f15b3743c21c795092a4bda28c97275142389aa5c95ab10b619cd64f916a7) (br 208 (k 5 8 0x5b20c8b0ad40a42264bd5090565529689ac21d1d509a27f20ab1) (k 7 15 0x4849e8da3ea3ad12b44746d2f4ea9ea845093456942571425c929414992f4d66110a509325c9fc5cac42e44e2fa9c256568c9575852f688d12855a344ad308ad588ad4654f771964bda2568ad309625385692a9ea04b0b02a148456b44a4ac70baf)))))
(br 180 (k 5 10 0x68a155d52c2526b4048ca4d724a8958a6b95892f6a92f3559697) (br 75 (k 6 9 0x24d1916249ab4b298ea118ecb29e404a1b092f244af56a7b4d23eab98e15a9ec7cafa6a4e5de5f93069569724f45898ead466ef85) (br 47 (k 4 6 0x17749d572bb3713f2f24f4f) (br 40 (k 3 3 0xb91a2345726d) (br 33 (k 5 10 0x146c759c87d4c3485a2086e258aa4890e355726d) (k 7 15 0xb11026915442a448724ea588322ede6aae45696a589a2508aa2855e43845ab453345727b12a978d216897abcf61b882258aa5390e3547b5c864808aa438b79aa6d5c89c688c7578aa21522438d55c8589725e974a132d652d4f635))))))))))
(br 92
(br 147
(k 7 15 0x1ba3cc750d414458cb5270a414538ea86ee5493e93b32cb129eb259c3b4ac8b498dd455254ee2f211ba9aa5a8a94f2faac9749190d045988ed255183a8241d47494d58ab24b395bb096747c8fc850da690d6a849c84a7a930d97ca48ea4a41d5b2ce424acb62bd1fa28c7a3d1f2bd8e19650accaf24b0799ce4ab89722d67ad94e4acd159a9f01)
(br 142
(k 7 15 0xb38f95f3929315272970d14663e2d28a9bb174ce9e232a0cb4c94e5352734f8391fa3939345499bd2c4de728c91f22b0f94dd415ea7c1c65a1e68a95153762e2a33952519b8896ce54943e9a53c54a2b0f94d64115a7ce5194b62e4ae0e8fc1428a9daae376974f8ba1f21)
(br 162
(k 7 13 0x17762c25a53634ecafc9c7d4f1854eaa294929e4cbc20e978c88293a972ce0264dbca7a3e9292f47d4f9094f949934b10745d0f8c86eca64a8692580aa48baaea3a6ea79213f5654a65e202814de3f39)
(br 172
(k 7 15 0x32c456fe7f29a6ea2aa5d3c4ad4fa694f8aabc949a2293195052596a660c29489f8114257d2e4215e3ac36732f2dea7a5f470d5a8939484ea127218a8722734f2188f0fa2ea5aa69d4c22b93927391272590fcfe214a12432d1a3495892f53c1c5bd8f67e0e57aee47aceab88fa3b1c325355245894f297e941929574ce033725232ca164d663d8fd529ba46501496de5362a2b4dd345530f)
(br 177
(k 5 10 0x47ccb59d572724e63f4f4cd4728ec712156e9f0f2428fa8307)
(br 182
(k 6 14 0xaf2425261a65a732f31d474dc9ca431f43c9aa829089da83214ad535bd198b8a5aa7214156f3f63e296b0b03210b290a3286ce5339789ca92fd5066e87a034f)
(br 187
(k 5 10 0x4ad679798ea3a3f652cecb15b97aceab98f0d14b4bd1f43e524bd1f43e3225e974554b90a034f)
(br 192
(k 6 12 0x2deadcbd6715e6e8a797d5cc74dd472731f1970f08fd3497da55b2cd079ca961baa6aa7172b6a69672f272a0c1e4245d874de2a4861f4f)
(br 197
(k 4 6 0x25b3747d0f1299ba2e8fa1f4f)
(br 202 (k 6 12 0x296536deadcbd6712197d5cc725f3751c9cc7d0f13747d5b534b341e724ad019998723e8bd2c5370ab5ce6424dd178aa1f4f) (br 207 (k 5 9 0x25e57cb5214cd0f45452d6929652999074bc9ad2e4287899c1e2b4f) (br 212 (k 6 12 0xdd4085d6bcaacb70aa8cbc8aa52af31d3747d0f2424548ab75078b9394845867242d5d331211dd2ca9979294cd154066e48490d463e2a61f4f) (br 217 (k 6 12 0xaf36e435168ba572f59cc74dd4747d0f11f9c9b754e428a92f23c8391e4f4dcafa58a5a6f2f41f0e4dede243074dd2b99a1f4f) (br 222 (k 5 10 0x2972126a94a57171574cd299c83ba59532f29697a033747d0f) (br 227 (k 6 11 0x30eb7c1c90b7494a6e97d6d1543c9b87f97a3e8789748cec3755b9798e9ba3e242dd56d074569e5f11e63a1e8720e8aa56af) (br 87 (k 4 7 0x25d5b45447d3756d2e4ce0e43e2b4f) (k 6 15 0x99aa290ba69c9972f2ff5731d3751c9ca431f2430f0b4d2e524651f4dd1741e7299883a3e971fc9ca5e86d5d874cc8bd2e424e53745e2a2a61f4f13797a1e4650f4bd1728e80cde9e87)))))))))))))))))
(br 87 (br 104 (br 61 (k 5 10 0x15743d174dc9bccc4beb68aa9b3b20e97ddc8ba1e83a5f6d23eaba2e83d8c8ba1e97a0f59) (k 6 15 0x1494a49b9026391e2596f54c3b23d0d21ec708f21d8e95c9cd62b86b30863c75211064290e50c35624e505214613fa949b94f4de9a53e73152a68ba5686a6e585532670d23b37a79370d658b1e4f07)) (k 6 13 0x22ac92942e89735ab21f60aa940421b210cc875296254890a3a93c1d15648a980a840ea43a94a925e4cb254280a3c549224096a908184998ca94b12a542809269513b8c922456424654225602ad)) (br 82 (br 104 (br 147 (k 6 15 0x34ca443a1a82a42751531510a1b23e188d250894c5ade1bc9f21d8e86a6e2f1164f8e4432529ca924d10d31cd657139639029b98463902b1) (k 5 9 0x2536326e8f97c8fddc8710f6392f27cc74de1a2b9214e5153fcec43e529b93b8691f4f)) (k 6 12 0x29c9513b47c6913652ad25296a3e26b741fca71f6c243d8e27c7f8691ea10952b5629118e991baa909f2969cc7d4287843cfe53a86761399eab2a18e9220d6cb2555319)) (br 72 (k 7 15 0x2f90eb35350725d21142569575ad2510d5893b2f21baf6856625eb3bb92ea69213460f271668392e9094d25c90c1d0193d3c14ea92d63264a422cc6d25d075364f452962b48693eb3938b3bb92eb4a9b3b) (k 6 14 0x296aca84992b2a49528c8b326672d1133210992f60e59b2468a324dc4dda28087e90b4e37c9d3ba79274dd191674f478455432116701464d187a5e87)))))))
(br 106
(br 99 (k 7 10 0x1f450a94915445895a65ca4438875897a568ad2852252b642554221e3a1bcb0afebacfd5745e27191424594e2cc972c4bd43851cfc37962b317a8789c044b90f47d6641451a0aad478a510f6ca768facd2a47d0f65852c7d4f09) (br 135 (k 6 12 0x4a94ab34bd3d28c3357265992425294045fa688c8ae89ad851962b90ad8cb367e19b19529270ce9792c8c98d668aa9c17d274557528d724a97a4056623284a0242501a38d6b92d4428ee50acd4e87) (br 131 (k 7 15 0x20a544a1ac9354be9eb90a959850ae452ab54e0fea794aa14bb3496a4a9ec74b0972aca924dc66a5ea48b9acd14acd2d33929338690d7e8b0a93453f63a47d2528aa4a2e5665f3f4ce32e112eb1a9e25dc225a8a9c3592669bd3c92a0a8cd150e1054ba4a47ae4cb488b92d4cb05d43accaca3c4bd3f43cb5054564e464fd52b6452a4e669b2c9) (br 139 (br 67 (k 5 9 0x1b49920e5e5554f4de7eb927e2fa5ebd14652b2c285725a996a7) (br 63 (k 5 10 0x4c91f3d94ab905f47c7b5c8deb10b92d4b13265e339461f851ae4b1324dea7) (br 59 (k 4 7 0x32c9f8be8fa9a4ba2aa7) (k 7 15 0x196534a5979cc5e8bbc7d3f2b853278b92c4be1d4a72c47e2e4a72b56b31a5c6707e25e1f8a6b5ae52e2b43f65a0c5895a1932f53a2c9fa9a8a82fae4a72b45c9965395a574ba8c8f9ec10ab9538a7658f629d460d629ae4a71ec53a8d62419922e5166f)))) (k 7 12 0xfccb19c459668f22b8f1bc5aa8b3f0c62b8c94a519232519f894cfcda112b932cb12d45fa68a314647ae42fa4e51ac4cb4b88c91349cde46df437897474d466b25662b4b92c54b1f19f398a495a94c2519bba7627294acc4f8982e61b293242cd5b70c9456c264f2f)))))
(br 112
(br 131
(br 87
(br 73 (k 6 13 0x105434a98a5c853349d1f9f886cfd258b8a0aaea4a73054955948656b9232465255694e484fd4751949572b52425190528d72c9121475193f572bd) (br 55 (k 6 12 0x19a6c95a409a2224d1649174752f659630d09923566589929d08d53899232a52750d5991f58d334bd3f4347365d14958ad3f6b2475252887ea0e2e204c91d952b9) (br 67 (k 6 11 0x5859642e159b25e9fa6f1719c1470a2e62e254cb339525d2324e5218b80fc5f3646521288ce54a0432e1a232a1a28fd9b8fd5c91e284a9335035922e9c92f8c9fa102869654b2c642a5) (br 31 (k 5 10 0x2049f966c90e6c7a6e5c853ae450ad4cd4090d46937434b96497a565624b) (br 25 (k 5 8 0x1eca926e869724fd1f3988127eb1d656b3dc5c9f9664fd173dcbc59a2f77) (br 19 (k 6 10 0x11c3710a6593c6587338a9c5396c4297c3890a2355a659fcddb067719c3f52597a3a23c4f908a52360a2848d66881519627b) (k 7 14 0x8c9658d584b12428c9ec4f537409374354a475194950d3f48f9fa86a6f3f10232e8a505732125c5cb795228b214351d29f394dd258be9c8b8764cd459f96613b194f4fd485252669fa9f0d171b6a9eb913db5ab2869fa1729992d1452e4b37259172cc4351948502469925892c372f25e99a6f77)))))))
(br 83 (br 143 (k 5 12 0x39a72939534527482a4a90a5eb93345cb2439a4eb3126c58e693ad43f5215c96ab1) (k 6 15 0xb9334b132c659bc65a421bd45486be7f28aa4aae9e9969ba669c9fa8b8cb909398ccfc25693285725696a59a3c51cc992a727ea3221a4eaccad4dd962ee93ae4ad32d0b2f)) (br 71 (k 7 13 0x2722790a5492707390a3e93cfc3f946accad26b904667e95ae48ea4a8ca8526b5095a4a5c9cd4f49d26ad24256af41bd7256a5c3166f1dce69384c8ee730fd922b8f646892a32a3b6477438568878c9fad95292721d7ab3) (br 63 (k 6 13 0x10ab9224a1574cd2d46c94729542b31724a9425aa4c0e45d1bd66cb09fa3e9ca5f2147537495722e55a13249ab4a128d9621d6697) (br 59 (k 3 4 0x32c5e91f1cd6697) (k 7 14 0xcb166498b36593c9ba4e07f2107e9ca0b274de7e9707eb98d25e827542b92b450accbd4b84389e93a9e9765851c9e8751cbc1cc3f15e8e2e49d16273498b92754a40c7c2957250851ae4a94999a5e99614a309122153ab9172a3334a9172518e24492ab14b97c5696625eb3334bd32c5f4399c0f8e66682a572328e6d9598a36586c9263490a4bc3f214a6b912f22572cb1b253d968facd2e6f))))))
(br 135
(k 7 13 0x24f2109bb349528d5e152a3255214f8ad534a553b2c871a2335292e56f8c894e0527514cd90cbcaca5eb3896d652f428a7278a730896a52a2a254d29461c0abab7a3afd15e438931725897a66d351223cf725)
(br 139
(br 146
(k 0 0 0x0)
(br 187
(k 6 12 0x1b74bae4d10de27e6f0cc3f2769b95d5e3bb2c7e8cb52ab49f84717d2e4190d545294659610297519172f15e2bc9d284a315e2fa94932f596871fa5694a4bd2e2bcad25c57a9596a7)
(br 180 (br 101 (br 83 (k 3 4 0x1125292eaf) (k 6 15 0x2f499172a52a45f63e416c264839a5d32198971f852a5caeaf095579224c952649066f28c9f97a9306f15cc95797a7710a0b839abc9328cde5ea1c47c855797a9f)) (k 6 12 0xb929c9723294a1a90cbc225722dab3a3e5ad574be9e5ad935e6e64a6c2b94f52e14ab92c4b5538b92d5a2fd)) (br 75 (k 6 12 0x2d63dbf4a32b52f9fae47eaf4569725e8ad334a115aa5126a728ca91329094689a5eb92ea97af67e13e579524657a5c8fd9bcff26cb) (br 83 (k 5 9 0x2355ecb15a464264cd9fab4c965a94658cb5294409d56cfcc92a59689) (br 68 (k 5 9 0x2e4ad14f4dd5e15e5497a7728c939f86f2e50ecb) (br 67 (k 4 10 0xb904fc5ea7a6ec9a9409c5d2967e7b5797acb) (k 6 15 0x569424aabc3d89d214952943735946498cb1b53e25eaf2b8659727b27c9328cbe196358beaf37cfc13eaf2a4bd65946499dc17c2f9ed5e7f))))))))
(br 143
(br 87 (k 7 15 0x1ec3599a3da941ecfd529743f4aebba5fb32ae7e8bda7fa765b7e2ae418fe3da96be2cc4f4ae5e4bf664b27c0ee95a06ae939bd250f6bf87b27c6f658a99669fb2eae32c859c84149565a948d205614e51e484b17ea4b7d25e7ea4ac912b27d5a7ea4a93) (k 6 12 0xb34dc770b33399697d1c5699692c9c6494a0debb94aad658274a556b2c3f9f8cb288be0e6cb0b96494afd59a9c4964e9b84494ab92d4cb1961facd4e8f16640852926b932cb32c54e97))
(br 169
(k 0 0 0x0)
(br 87 (br 155 (k 5 8 0xad27294a5a8eb2ca692ead9932521a849094e5295350d95895d355b3264b2f) (br 159 (k 6 14 0x19a5ac5990b2d392fe47ab2b58449662fc344ad33bbaf6b5d1494a0b6128a948a254e1c2590fa753847decc3ced6b56d2e4acc79524aeb264c3490d16ae1b2a2c34b54864f2f) (br 167 (k 5 7 0x1669593ec3a1cc789e4fa5c65a5e15a9f24eb727) (br 171 (k 6 9 0x1214f5965acc91be4a56acd8f24b2b10d11f5919ac92df6b59886acf6e56f1e11eb311ea5536572f) (br 175 (k 5 12 0x8f166d1a56a70b5b2c8f5992556d5a192b397a721923795ab3bb8b59dcb3a6886acd8f52a5727) (br 183 (k 4 8 0x32d05334b11554972e2f95b63e4ebba572f) (k 7 15 0x19656a969291eb34ac9ca4a95dfcbbe3cad86f0fc33ad64b0ada595c66caf5b04b1be96ad892d152923ed68725d6632f294376e0ad23e96bbab6b5acf4649d7f5dd5b25c762eead95ca5ad62f92c47a1ef649c974f8516eec3dae572f))))))) (k 4 7 0x4792f252145c96aad090cfc43a3c9f5995acb)))))))
(br 100
(br 99
(k 7 13 0x5295e16cf45d2e49d23459c744fd3745d5e23c955291d43572a30fa4794ea29722b7134ecd111e37ae51223c4fa8419e3e57a9d4a23eb948447d723b8fb1d3d8296261fc7b2144b57c7c3dcdc8ec3d66fd2260ae31c7d3749d4721e2b8df69598732e45f15c3f27eb628cb31728923c9561444a1f693d9132e62b2521a7e94b4dd172731f2f63a23c479ec3dab6af29e4f07)
(br 79 (k 6 12 0x8787915b93c8505b08a751c84a1a82c9e5ecb16644a2a9922e14a8ac5c7757a8c2649096b3f938a51973f454998bce48fa2657858ace4e8b857c9d128ac942155e2bd0f29d660cb8babe7e2854afd) (br 87 (br 131 (br 73 (k 5 9 0x4344851f9faa62e62e1c58b4f1218ba0a5ec74ca97a2e60a58a5727) (br 61 (k 4 10 0x994141d4bd266422e96282c9c50b345ea0b1d) (k 7 15 0x4849aa3a8fc649ea0a9097266c5c8ba4fa7232484cd8be3c2ce9e66a4f2f10219a9928c915c8d12e4c54e84ec157119b17869bc264de8297a28d72264a36689919e4e4783c29cb93362e53d279789d13a51ae44ec34de4786c30697b4f4f49ccd3a92f2c4a32e4cd8b8a32760a5e91e2729e66a4e4be6e32ca34161a146489bd72478cc539423991a4766e334b12448d8691e3f))) (br 126 (k 6 12 0x23f3921566958ee9fd5c9c89e9f93f69ce6a71622582bacd5b2947b97cdc9b94e39c3c658e69794520a9092c6f24d12486ee4fc853694b17) (br 146 (k 5 10 0x90c5d0f4dc6dd8f3b87e49af6a9d6c1731fab8ee878cd9b89ed6ccd93acc32e2f15) (k 7 14 0x7b4dc9fc9d171299fab65286f599272ba82acc6b24e93478171ac49d669b86e8f044a7a8f9386f3f3d90b2f13fab8892aa9ec54a58ba6e0da44ab659a9c5999c52c5d3797a8c49d1590841c849e22515484d697915828a511e398ee509123f91ab3454ae2cc7e05793a1e1b8ceb34dd3f54c90a0a773d897a1ea719c52a2b171dcdecb)))) (k 7 14 0xee7358d4f17c8fad61229f94aaec7dfa224a53367223eb31614f53b43d67474dd15928b933437cec59ab63354b1f97a9c658b39792f4552508d15d6652852c85299fa2acb53c9c7e9323694a8ac5c29c91294be11f1d3991dbb8a732ec62843f0138de1fcfd535ca4e9e2e4a92946cacc9b89917572a71de4e132a10a35cc7d9b07))))
(br 94
(br 131 (k 7 15 0x995a51d334455260bcaf5cc3f4389d4551e53c53d124e927911263f4b92763ae466843a4e4e8e8ee25ab95798eb112e12f2119c7731c872468a28ab92a55e2e4af668a599b2d8ec64a295e8e825d724795e935f4a590d245e549494a7a8b915c84392fa7ac6b94763258d049091e465254868a121a2ae42eb1e52acca2ab55e4852d415255264ed9) (br 99 (br 146 (k 6 10 0x84a264a519425012c6fa4ed1349f1e5d12747eb64ba9a2e5495052943d1d6ecd425d6f5351584a828ca0347) (k 7 15 0x14a579b25cc84a2ca4c28ceb7c241471f23e264f95f010a511f4b9468791eb99089f2be8f55d1f43e1227eb0aae870d2bca9294c4cb923f098091708989cfd578cb2c23e57d852b5c8ca388ee12eb94491e44d0956890ae59627f215092d4dd4948490c2602fd)) (br 87 (k 7 11 0x12128d134f487c2487c049f8d61d92b479461275ca132122f19568b94f4ad46509232a5598a32058b2f0892b45cd351531494a32b32e87d5356924f5b9a83da2ab928c8f22e8a946ad49c94ab853d2eb92b458a8290d5e5e44cb12832f9b890ae4ad8ba1efd) (br 135 (k 6 13 0x732ea6a49a8e93c251d2942532797897c9e4251a3c3991e7e8fa77059c251e8c893a3a8f9288f7ea1ccd) (br 71 (k 2 3 0x4064b27) (br 67 (k 5 12 0xa793c474dd96abcfc65a8c659465f4943752590a3244d27948fd39a6f2f14a9f) (k 7 15 0xfd10146596928a551529475fa25313474cd1fc7c112b9a32b98f99a4f08987f3f659fa5197c296769399a89cbc484a9405190fd963390a09e1fb2d325195a4665f4f2263e8734dd47848fd5291314a9ba8f0997884b2d2f93a7c28e4a7e87d8b99a77)))))))
(br 88
(br 131
(br 108 (k 6 13 0x8fb4490a6e99a3e24c9fa5ea7a5c29e736452e45966519fc998feafa7ec72beb2b9166306b8a0ab94b95e2e4a52bd8f27) (br 104 (k 6 14 0x1592951d13a10ea52549d26697a3a93a4ce23f50a1cc7f21c6b1dc9d4dd3226aa4ab68fa6f1d3dabc8b23a2e482c349d1033757a8c5cacc2be3a2be4ec7) (br 102 (k 5 10 0xa72848ec7c3fabd330a7a5ea14b8a15194e2e50d9689d54e3e28c7b07b5caaa9e9424ea655f21) (k 7 15 0x4e98f270fea795f1d09390857c935392e9390e3f55f398e88ea6aa114290c7c24e72afa788727e97cb43da8451abc4993f4be5a25a28bf55e4354339ac91f4b418d3f3f6b23f63a93ce6a22971d4fd2723a96ab321a491d0872be3b392738123b6d58c90c9c436ae25e4257d3e82b9))))
(br 126 (br 99 (k 6 11 0xc59692d6c88fce48fc8487a3f299dae4224a555c7b9dabc9daceab9359ba8e2e4d94063e928af90c4c87a5289a4251cb32963f090b92cca71dca1506c295a422cda31d) (br 135 (k 4 5 0x11d10a29702aeabc5ca3aa7) (br 139 (br 104 (k 4 7 0x1ba44c4c3d87a4296b398da1cd12af) (k 5 15 0x112959252c214ca34be9e4495a95ce45691229c849ac0457a9e8eca52e2b52b53ae4b5)) (k 5 10 0xa51015ca52528e6a70973dafe5194a27e892a29aa8294a132b2133d3465eaf)))) (br 86 (k 7 13 0x12139cbc55c49a8d2f5c98b1f25e8f921172668fc5c99b1f4b8298bc9fa9e3b3145c99aa737831ae4a722ca324cd13f8ef1714649a5f0f07b21ea324676294919386f5fca35ae262031f43c6f5ae1257d1f2273fab8911fc849731f43e4ac72fe92ad63da5e14251e3ec743d6b4e52f8483dc9d4f44cbf946b5c24b34bd4a9f) (br 146 (k 7 13 0x12b2ccdd15e3762e9ba1e2bcbb6b26e86a2e4388521d8e8795f5722e8793e2155f2f13e5990921cafae58e531126e9669788953515374de2bcbabe96b14d574be8e499c44f90e4261e0a644ae58e2e4a1579ec2e49d2be3e485158ba1e21e44a56b924437abd8ea3) (k 7 15 0x3fae4c53648487b1fc8b5c90ec727c3d9424babc31eaea705298a17c773d9271711ca722f375782fa9ca543847e3a41ae4c526ea74b917314b34f93f474275139fabe8fae4234de438f68ea6e8fabc5ca7a44966a54258ea315e5388118a94a656f2e6122e5292744152d448f65992e948af27d3a9990844e9a52c5e1b2f)))))
(br 104 (k 6 9 0x31d4f4fc23c9365c9c21aaf21d9649c5c2b4a965a7c55d5e8b9732f18e3f92f1fcafa7890cb63a15f2118f419399b07) (br 84 (k 3 4 0x374b514183ae491) (br 108 (k 6 13 0x1967e899d3d2f83a4e41e3e3f4feb906120572939ba8f093c1ccb129b0bf5724aa32c727c44abcb5) (br 132 (k 4 7 0x5c99a5a8b565a9c48a4eaf23ea3922c7) (br 72 (k 0 0 0x0) (k 7 15 0x56996c7334b52cc32c5126481b090713a40c7c7f23c65a5ac729e42185151269699721ac89793a971fc8f47c4b672c7272a7a0832d2d90c1ca751d2f47d41a48cb28290a75b51d5158c8c794ae412d90a3240c1d1f45d7289))))))))))))
(br 99
(br 85
(br 135
(br 147 (k 7 15 0x15b4d294c127a9092a668175fc8627acecb182532efa72dcd397f69c66a42cb2dd67b30a12c69a32d4aad85357d5b4ec9a94acb276b759e4c1b3931eda72dd678311d659325696e8a982293092c4c14a51da68d9534c14564b33) (br 102 (k 6 10 0x90a12426ea80b2c424a75293258ab44568664adc8c96280b5432d2e5995e8ac94566024d533476134d) (br 132 (k 7 15 0x50cb1162632cc4ac59c96b2494fd24b439e852ab659a9b93ba869e8659b2d25908a1cf4a996721db892a542b67a6b21c1d54a3da8c52a9b752c492aa7212cf4a73166121659466aa247b2cce64f09fd0c6354eb22775959b06439194967a5884494a3d9cd475d29265899acd53ac959c192b909636f0eeb297a1edb24fcc1cdc92a3a39d0d9697) (k 7 15 0x534fd1414b4fd4a521324e628d21b78994baba35496d0c25521a1c554d142fd9da95250a1484c939aba2871554ca1a9aa99fa734ce76af15e4d89ed25924f4c5254b19484ab2cb72ccc135460bf5a2267250a5ad92e60d0e3216e6092f435351754e431d))))
(br 159
(br 147
(k 7 14 0x609acd559c8708e4a94eb390e7b13e2f94c5790e21ececb165244bd4b4e64e6c616550a9217db393298c12b4c994c560fe63f277f37f671fabf8277727c2f83e4fd1cb6b5e4894e5ed8d9713196ad8c12b4a6a731307e538fe331ec17cd644cfeeb93ecbb198c3566f63da7bfa8e0acf665a26b32cebda72122b390f93b18438875decf630ac43658cb65d7ba3c8d07)
(br 102
(br 131 (k 6 11 0x232a14b465a5a464c94cd532fe2c519679f0c9518e6a9a66af13364a329b119a9a673b0792463345) (k 7 15 0x7318c4092f4348cbfa86d794eab94329ec71310115c9d508ea3e92a2c43ba654d629baa309c94c6728d42286c2429014851996901b293942519ab92d59686ad139264bd90a1a2b291a653515e4ea94bd8c8aca9a52a6a91a64752f481102d1848a6a82b295ea52f602cb048d4330afe8b9fc37a75423c9194550d64922589652c4bd80a12d5))
(br 132
(br 126 (k 6 14 0x4deb2aaa0b234f49ac4c2c4d182a869ecac529360eebf8be1793e37e4c658f7db2923795f772a664eeed387bc92efa5398cb28d2f21) (k 7 12 0x594bd5249ac555d25c50a7657857a929d91ad10c6468faa1518f7391436cafeb09435e91557543aba76256a14ee72ad0acc56662274d50e46565614e6324e65212ec0aba9cca5134cc9cc667a15f61ce74d5bc9734f6112e57d5e42cb1624ae92b292944e762549b6c84ec4c8728c956597ad5))
(br 162
(k 7 14 0x56f271321c9b2bc5790d7b1194a4c1404c91fd4a464c989901484c9579194a50132792730829465f1fd4a29b213f505287198994d414fd41d5e0e71310539abc564152915ed93247b6f1078ca02949014a4c91ed741532fc047f528d946496c062697)
(br 87
(k 7 13 0x1294d72630507e1b66d19624ac42a2ba39089582a8c83d4ca499683ccc4dac64e4a1254c551852a46a107e33a6cc56095d214628674ddb5af55cbd7e8a5235172333b54d235f5712ba46d3442a72d7b0ea99228acd59713)
(br 82
(br 63 (k 4 7 0xa719c2b41c3f6ae02643967934cccf13) (br 137 (k 7 15 0x4e47eb64c9272d11424ba7253c046092e32cd55fd470ee67398435977f0736599cd5304fdc992140499136c19987325ec609c95375465f0a319cbe118a3304138a85f58eae5e83c244a717ec609889374ad5185f9987c6c992112cb50c992b4d568829e725f809822f) (k 5 9 0x15a22495374bea318ca69aa83ccc56e0a4392a90d4c65a0eb3)))
(br 137
(br 72
(k 6 10 0x16282b0425d83571a34d10a6c946990bda18dea6ab43a97f685895c532ab901a697acb1b26893d52602d5)
(br 77 (k 6 9 0x5e83fa192d524bd2985f454a7339cd5703fa183f25eae6bc9f5b4bd0be4bd5ca7630bd32582405ab33) (br 67 (k 5 8 0x2c651ce4bd2daab97afd0fd404754566a5eb2c6c9622f602d5) (br 52 (k 5 12 0x121404c12f4c91d4dd18a3786b1d6da178fe4f8b332f5e5353919d470bcdd1d47f27e2a3257a73) (br 47 (k 6 11 0xc12da8a94f2d594304fd50d242854633cec519dc689826ab2c44af4405aa5e9822f5922f4c9138c12f4c93a9ba7d) (br 42 (k 4 7 0x6ab44b1242c1324659aaabc64d9) (br 32 (k 5 11 0x6b1d4909928cdb425eda2f1fc9f29265ebc4fa9c64af45252d80a428c9826497a7d) (br 62 (k 5 12 0x65942b4a5b0152480ce4285ab19133212f4c113ec9) (k 5 15 0x4ca923c8de64a3207db423497b68bc50ebc6485b1529c3594e9f1fcbd)))))))))
(k 5 9 0x64c3f9cc29e33530c1354fdbfb26abd8c6accc456665992b07))))))))
(br 87
(br 139 (k 6 9 0x1071eccb153659ac9b2be17e76a298f57ce74315fa1d8c55cbecb94355d4d3059664d5b50d5733a6f1304597d421a25f65d07448d14a88a97d9741d8a2af9326f4344d96a3) (br 131 (k 6 11 0x82b44b1464c90c99b93756ce65bd3791862a32a4dbcbbd5e871d286a98336ff194552599b3e50d333270f3b18230643450cdafed1198c94cd5b39a4727) (br 171 (k 6 12 0x4ee3a92a56a34b428c878ea5b8354c335a295937232123463b3307e3790f130c168b2eaa8cb5284b6c6bfb05152df4d596261dd2d58dd304e4727) (br 175 (k 5 10 0x8e996a8a76a2a8cc79b33315d4cd0951afe6599aa2dec26cf632e6610e3bb2e4727) (br 147 (k 6 10 0x32c30443a9597631054dd367b1821ac5722a730cd963d94d305155bcccb7a9a39c8ca69376094d4553748d9713) (k 7 15 0x94a56d7b1ebf84e5a31d33545112a132edea3145b78b133559a19cc23ad10e69b4aede50eee1ceb723065a13294b5230ce4ff5c91e3edf130cb3991689d4c27ede50d25c78a5306fe47545bb98fa9ccc51a8a668e6a98d119e477b))))))
(br 79
(br 131 (k 4 6 0x1cd5350d3b09139a67272669b) (br 147 (k 7 12 0x304bea11364890ed91135355a265ba1bab99cdfa136734cc64a5a5ec4d837f2462b14e2cea6a2a9b4dc5f29ce6306663f4ad304b7d36467b16367d0e1ac8799860aff630a73321e26123488fb635ecc6cb) (k 7 13 0x1334dc6899248a6e9d87d399361fad151d0f1d12556a724dc9bc8dfa2feafb64bd5193365c244e5afbface2cf435fc1ce87371436093256ccca332ede2fe65cdf3e2929d9976fc98cbb1c4c14c6319ccb50c9690a5e996a38e83394665dbe2717)))
(br 175
(br 55 (k 7 14 0xb29971d12332d5750d634ce3b470735dc878ecdc2f91d39c1c8ea6e83cec68a02908cb8ba0ecd33e9db2ebf94e32d6f4cc5550ec5d5d3b9bc249998313dbb318e6598a12474924a4895a42983572e6aba937f299494ec77122d93d98348e0f27) (br 39 (k 6 11 0x28cc9a464ed47574cc4cd3648a8a14ed53f4a34f6121ec5097a5f66d1c26c5e8ee5f3d884b54998c6b1c94c13f6ae284a62b26698ca6cccb30ee2fc8d972710e4da4f17) (br 31 (k 7 13 0x1152fa66b190f470958aa429b23a90a44a3d1464a4621ca32c53da3c245197a6589b4ed633fb346590e1963359e66336bfafb3332443266be99253c9b06256a3d34c1b196391c9c2faee4da8a9da4f07) (br 15 (k 6 12 0x2865f2673b11533546b98feabe2c334be53d8c9b0f63245f1ed663183d98ec69192318d63658a132ca7270a5514be9d93693af70711d244cd2f86e43a4f17) (br 7 (k 6 11 0x13b2669dd5c2fd0ccb05f65852cccc948eaf2728c0e65f0de3a4deee4da8a9da4f0726e284cb66936594a32f4cb8ea4f17) (br 47 (k 7 13 0x11d565454253b256bde7c60a04356129db642c699b44b117ac94663a28cfd2c7751fb3d848158cea128c50c94bd1a2cb66d1c608f61ee662cf260f663b1858b64e652460a84a628e734cd63658cb91c9c284cb8e936146a132d9a93c5c39aba66aa27e8508ee65c76724d8c1a29579da4f07) (k 6 13 0x77214cb123136539eccb41c364f6838ce4e8bc8458d4a488434d9e441c80b5467509194050a41d2365b34668d948ac4218f6339361cd9687)))))))
(br 94
(k 0 0 0x0)
(br 199
(k 7 12 0x4ec89d5d935ed632ae26d136083796eb3c287b2dd4a335136ec9c49cc61596ea182b49e271712d9b93752889a4b3748936404b3c6521668b711365a76a4cde124ed9b09b4ee86c5d1eae0de5bccd13123658de5bd8c8997344f77479385197d378b94349e0f6f)
(br 183
(br 47
(br 55 (br 131 (k 4 6 0x1cc912fe3bb36cd49ccb) (k 7 15 0x1495952d4ecd91dc5ba4a44e6d2b0a350ccb898d52de1266d1c968b7509b265dddc722622aa11de3a66d9c26e45e7e3ae3aee9d9222dcd532e1226747898cb66d5c2fefd29aae9297f6a850a44a555cb36087348cf65bc9c968b7509b23359717)) (br 139 (k 0 0 0x0) (br 131 (k 1 1 0xb7) (k 6 15 0x13348daa929827e8508fb132c42b37686338f61223ec4ccd65d1c0f0c150cfd19d4227069484cb3348619adc3d96f37))))
(br 39 (k 6 14 0xa1404c9244debb97f28c77a3c4c96a769b996cd1134cc659ce6f09226a3d5c14d571ed25354b732e1232d22354cb66c9c4899a9b8ff172ae2af13a39472ba2e9b) (br 31 (k 7 13 0x113226399dc9b2124d91989dfc32d7766a7648d471aa7e9963347dc287d246926f89937370a2a2b4769e2628e90c4d6348901325194859a4dd9c4cd23899131de8ebb937572fe3785318c3399936174c92c57351c999bce632d5751cbf9be2691c9c48e3aa28de48e4e69d3707) (br 23 (br 131 (k 3 6 0x11d32ce6c59bd45) (br 139 (k 4 7 0xce64c7322cdf1326d63) (k 6 15 0x334a4a5b1d42449597132573b31689dfc378314d137b2d2d526263644e2266f9d88999acb50eee5bcdc3793b44e8f670675668e9b0a34cd7f898326266f9b93757))) (br 7 (k 5 10 0x27689a866f2dc2853b0acb737c9d5726c3fc5c3799a9393707) (br 55 (k 7 12 0x11d4ed130b39d8a314ccb899dc898efaf21289dfc1ce3a848736697f50c6725284b2e2628c631ccb344e773717f89b5e44e6f572462392b58d47298335662ce9a6e98253bf8bfa8f3310d633767348cf621266acd6348d6f2711d335270dd4a52758f2713bf9134ad27d7a6f170e6a293348e4f07) (k 6 13 0x9d936358860ae861ac9b3d89b338cd65d1c2cc9b32c659de8e5734f070218f63b85651c76b30ce4e91ac6b7033a8f7f1ae262393639a0f17)))))))
(br 131 (k 4 6 0x5899a90acc9dd4c524cb939364b5252c67733) (br 139 (k 5 8 0x33676630d93d856bd9cc3db66c98565bc9c58c8bab85615a295426e84c9b18ccf13) (k 7 14 0x21cb750d3323a969fa848b2c4c8c99b3b426662bb334b4fdd5d1c99d9c89acf9f64c4ae3a84a66b3ded63166c1a8699a264ec475164266713a3d5c4cd13a38598d6ad3548558d33438de374a71cc239366e983131826eccc7e1367322d9360c4318d63203333d93344c39a6659a1c57103a72274765832da284982649215090ab30514843b50a5a428d63358d6f27)))))))))))
(br 106
(br 132
(br 135 (k 5 8 0x119146d10ad5193f688c92dd671f0b34aace5190166b2c21c955693a52962d9196bd) (br 143 (k 7 12 0x56ac456c144387325ccd5697a5ba8c4392e5196e9505d414e6204c951a9c2f4b52de9a54d139f8b52f466ade469b12e9fb1eb58ad29c9652a465bb2c4e92e46839af64b09e8e67c9b918792d54a2c56e34592b3) (br 159 (k 6 11 0x12b4552344c265664ad6253d25650b344cee0f85e3f8b73b0972750e5994652848c4ca33354e21d135ab2c4aa2651a0a58b6456a32bd) (k 7 14 0xd932c9dade2c5b24ed96364cb1b265dbeae7f1139b9154e666b184db64bd32ede364bd4dc65e7c899964ddbeae8f292b9aca9d89bab5b25e9975f0b329d962c5b2254b11292f43fc7c4d0547865a76b348f3e5253b32c58b64689366596e2b8bc32d5a5896e3f0828c68f5996e5893c599625f2f6de56d4d68d9360d6348ebe0c6358f6af9dc20a8f55c7b1fd66afb64df27))))
(br 102 (k 7 13 0x294bd5c45ed441cd4e439844388949507275662cd4a44c31a26992948b5391f43d235ea845664a2bf599ea1a4cd2b48d1f8cc045295a2948d50901a88a53496e284b73c89fa3ead4082954ea14cce422ca3509398f97ab11429faca9d90a4963e26c8b28ca52de32c9) (br 137 (br 143 (k 6 10 0x26e72a58b17ea0ad10a526d4e478d651b24a4aaa4a8c192a0ad928a93ca43667ea4a4e5b46916a539827d142a59c94d4d68a82a5301) (br 159 (k 7 14 0xa515a5ea1c29c7e178fe1991e298ad1fcae2f4b543a6c2f4a52d480a9d3626d5a632324a95a6887529c7f4d9cc525b207d295b2a11b2b19c9823f53968868a8d93276b8d5c8f8c88f55ca780acc4394a23256a8452a47931d567808ad2549d244a52d4a368852acdb2cb) (k 7 13 0x183631674b5aca194ba987f3724e6f18294865c9d3380ddc495b248e035746432d321bcea4660a5ed1c4654a37c5c29b275dd19479375deae1968f8b85ace4b124f014a51943865ab4b345cae32c4ccfe4064eb337dfc1f9362cc99e3c658fd7709b2944e5fc4b1f901bbcdd1e1b248e028ca3e8e26ccb28e2e1cccb0755088e9b45cae0e6ad344cb23a91a4a528c92966e93accdf6f))) (br 142 (k 7 15 0x13d1025ba6ca510a9da3e2146928473144a524692c908bb254a43ac4c49921cc968deafd2ca5a0f1513d598e691c9e92244a5bc893d26e232496a2a2ccb72c64f49b090724ea59fb4943eb249d3b12c2cd4a5f1cc5b96a9b13baf8732ce3e879cb4486962196b56891f64ca41b90f47e7632c96294be34852a9c7f1ace623e478fec126492a84d14d8b33450f19) (br 147 (br 67 (k 7 15 0x37a64792af5980901a4839917019c915948328f28f55ccb0a27b6cacca4a729487f23d1f43db215b809b294acc9729515b994c2b282b64d140566632529c9b21e57d2842b25cb522e038327e9c84629a526c897294632c4953d9164dd8c82a2a94a022ccde3fa1f33) (k 7 13 0xb159942c9344318954ca2f012026899653ca52d20242942918a12c49559996fd4548087b0fc635d4b73c8d1544d9b388fabe794fe961667f274d929e0a2026cb3eb7a3d1f1ccd607f2358280acc3f2b4a72dd2a9b0ae378ad3d9961e505197a32c4c6c1929365019988b32e4691)) (k 7 14 0x27a91a66a5c648fa56aca7a999478cce451ab2a5cd4b7a972d11f52602609926cca496a52fd0a352e7e4a6be464fd8789ec65298f93741c94a4a8c94a83a9a3054d9cc7c2247e304bd2f8e228d4e14e44b04d14acfc29cb33d8967f4d91f2652914240b643fabe87a3ea54389f8fe8fa6d233b))))))
(br 100
(br 89
(br 91
(k 5 8 0x20f3b49ceb1f0ee4291d425628f24b0f12a5c5421d716286767f)
(br 131 (k 6 15 0xde4ae7e4e53f8fcec28e76af04aa7a82e3d3f09b25d7c7b47a3e20a573f890a0aa5379054f55f2722a828af5dd279093b2bd1f8cb341f91f1fcc647c7f9d93223c7f15e0a415631d) (br 126 (k 7 13 0x8f1fc9ea26af27684a8a4ee56918a4c86273f1239fd9c9da7f5f226247395767f5709b4ec7b2bc4e08b3ec4c4c9452e6928ea6c7e20b132bcae15f3bafc7c5284b5ac53099ab8a6571bc829b27b3e973415132c6de2153b0de3dabcd9acc9c364f2224a7519630f) (br 96 (k 6 10 0x364851a4a193a76912761ec8f938ae1a5b21ecfe9b09ec9d0f47e4249d3b9287b15d1d51a0aaf23e49c734fcae5fd5723cc713) (br 81 (k 6 10 0x1472f9b35f1b28f2bc3a8ae44d12589b33f0c633ade4e45f19a3a9b29b2bc7d0f2be4795e3651348e7e44e3f57) (br 76 (br 171 (k 4 8 0x1dc4a8c245a84af2149e92a8924ad9) (br 156 (k 5 15 0x7948447d4789ab284a4f3d0fa8d43490c748f90c8f95ca3984436269092a890da4861ad9) (k 4 9 0x1dca1214af10c3c9845795c890f2869bad9))) (k 4 6 0x8eabf1f364af0cd476be9da5285)))))))
(br 81
(br 79
(k 6 13 0x23e23e81268ae5297ab907b488f29d02fabe3a899220b73b13aaf2df1f5ca242f5728f11f5ca545e90a44b74d9)
(br 91
(k 5 7 0x19a84c7c3586b509a2af1438a9830f0a13763e87883a46a12e55e9d0af47d0f5c8ee23542b1)
(br 55 (k 6 14 0xa72bcd119ab93f4285726c83ba855e4e54e44ed62e4a72e28babeae45d0f92c542354e3b92a689ec14f3b3455e2751d5c89566c1c478855c92aa5292428ee529b2dd0a75794ac1) (br 61 (k 7 15 0x16762da32476352c338cda1945425fa4ed833f27ea3cdc2e4cdaf8cf07123a3a6e4ed479fe3c335099fdfc2f5364a9a217cbd1ac575cdbc5c9626093c868e2448a4a247120b0d9b85f29c9b3f4bbabe82cdd724dcfd6897709c53ae4d183abc10b294d5726e9a28e822572338ee53ced6517268abc9e8ea6eaf686608af2f64b0f13917a4f5bd3629d3b3455e5296f52d728490b1f) (br 31 (k 6 12 0xfd27e2f61e1ac9b8fae49fa2e3763ea722a204851ac671ccfd9fa1eaf0e657b04b79393f6be4555b48eae27a2e2e489364a72c5393f67e2e53f48cdd8fa1e474479ba53c4d8263) (br 25 (k 5 7 0x145424669099dcfc68c3c4fe2f1f0678f8cd294c19f93f5bd5747c9fc5d5e57) (br 19 (k 6 12 0x2468ba0e1cc9b9f94748d834dc6cc5c53cfcc6514cd4ed3fb797c51d574fd1729e26a28b926c738e8d984a3c31a4a60c3c224d917aa7398ce45a1eaf) (br 13 (k 6 11 0xa2a128b85c94f4714f574dd1789a3cb0aae928c1cee0f1f04dd0d4e5ea4a60c3c183130dc9b0be3e494c18782390a46ce4fd4950f14e5c9a24dc5d5e57) (br 43 (k 7 14 0xb1d1d0722e3f4dd5397a839831f0bc839ba919824f23e5c94a41d7a60cfc33a46529822328697a82c4c46c24cd5144690afd3067e1fa9c9829fa2aa72e417ca744a2a60a6cd18babc8e945426864564a295830f) (k 7 14 0x51c50e8f8f11da3dbc4956f5fe8f5717a608e622aa1a32b1a47472f891a6e5f27d7c3353bafc1c509b29dc5ca19fa295825885f16c2b11c990dd7222e5f53860ddd4717cfc528a79cad64fca560ec257eae48e4a4ee0f1f01788f435394a5ea4a295830f))))))))))
(br 61
(br 83 (k 6 11 0x4fd0f1f49088f358f28299abd07db1c7c7709d97307305274fd0f578ef3320e93a7e8785d116b141426e0eafa6e87a4a45b355e3f57a73) (br 104 (k 4 6 0x1393f45bc747ea668396f3b16f09) (br 110 (k 4 7 0x8547c1ad3e4caf45ea944d92a4fadcc1) (k 7 15 0x2b36d5242d4c132c94579b30d09f14a9b7e9054c847cfe4ea6c9f8388b2449f14d6eb9136289c4928b7868e27719a2e8d624b2116f0516e87b35367d132488d629441e92929732114a579726b1e40e2991d55e5297acd4d962172632c4534f916891231cd5e494928ba829f490dbe4e848918e6af102358f282af51f5ca3c16e8547d7295))))
(br 57 (k 7 15 0x449b299058a84b952a466ebf444d052541953e6b509bac124a15c677e9930fe57a7f4322693dfd6b60835a7d0f298c10ae673f453138dd9fc4f3642bcd66c94e9f838a13651e246af2f4fd2d48bb050705797ac141cd66ca7c7e4fd2745d0f41c662f4b505f8989e3cb04d929cc69b) (br 53 (k 7 12 0x4d98283adca384dc954387a7e83ccc4289b4944b47823d3629e1f1d608434cccd8398c214dd454b709f1fd1f43e3ac106350e3a99c1d361dc8f1b9074cc96530a54d9ba27caf1fa6ec7c31cfd823048f1bc609bb1f45e4b13) (br 49 (k 6 10 0x1425a858ae47d4790b250a752a466ebf448889a854ac11fa41cfd2757252838a8633a6707226fd53852bf5255a820a0aa12d4a529d829b) (br 45 (k 6 13 0x9b5bc3d0715d3f23e93857a3f0723d431fa479823f2869f2dc334dc8c27c334d9093347e938de5314e3b91e9f84d982af29c671dc4e90a608cf3f2b91749c338a69b4f8df13) (br 41 (k 6 14 0x92a4e8ba0e8f19c771175c96a6c917365167f47d0f1fa929822f4b5365369f1828f96a878ce22d3e2e4b53f8ee570a127d1f4dadc6f) (k 7 13 0x8f2dc9b2ee5795ca1857838ce4793e5b86ec942bc66c11ba36982b745ccc19d2550c2bc1c83a4a3ca3cc115e8fadc864950727cb79995915d432dc663f4b715c9f10a9c99b1f13f2745c8c15e538fcbe51e8633891b0453c5d6f5fc214c1ab8cf1f458af37833a2c8f4f8771bca727d6b23e8ba6e4da3c9713)))))))))
(br 88
(br 89
(br 96 (k 5 9 0xa4a5a8f88f1fc331edb3274ec47839aaf1f4fc5f25c4c6f) (br 131 (k 6 13 0x739ccb4a1524d396ec7abe8fced7704ba0b395cc9c25d731d2443fabe9fa3ecd0524de52abf5939aee4b5578e86f57c8f4fe4e8fc842464ebb82564e6f28577528b929676d9) (br 126 (k 6 14 0x2246ce05a993a1c4e6276d56489cec21da290c74b9aae21e736c8899cd7b48cb78fc2412a4ca3c7f4fd0f96ae60f2859d9b225e3e23b2b2436150ae4468530fe8fa1eb7509b2a5) (br 146 (k 6 13 0xcd10e10b7f5ad57378f65b9fc89a3a8f57c214d91dcfe0fed91dd1e4eca12b6d9afc9c5691d16f093370a55f365acb748ede2e50980a5b1f11f8495b2de4e66a3b0f) (br 156 (k 7 14 0x10e3783e1791e8fc9c43a3e52c4c50a7651e3f092ae96a761793f1fa3ecd1b2ab8474deb933437c4d574eedeaf8cd17252ced0907e43c4e7e51d3b57c91a9652a1c7b8fa8c43913b68afa1eb247e7628e4ba1e3a2848723c91a8f1f8489fa149747ca15ca6417219a8485938508ef27b792719a93dbe6e4251e424c9917274ee3eb7) (k 6 12 0x11f4b4911236ca3f09212cd2133b23e4784f1312d93a7627693dbeaec79014268e55d1d4251e5ec5d48d3b8f93b87957212bda471fb588fc85014a6c2b7))))))
(br 81
(br 96
(k 4 6 0x22444c7453c4c8f294ad)
(br 83
(k 6 11 0x23c2067e27a3e47ae42f84f0921e8fa6a1e88b13b34268ee910cd4ed1d424be87a3e1748d204275787a7b04e44c83a271d11aaf3347a6f)
(br 86
(k 7 14 0x2142321d57023a5d1f5ca1e5c4de27ca51bc5e488ee43cec1426c94c230bcde438ee27eaba6f8b4cd1e0fe3e4553b2f48f4fc4c3653b9f8bd4793e878a0c063f0914255cb94ed0937abe879090fe3ecd)
(br 80
(k 6 12 0x9fa3e87a02cd04e40c24b0a0eb9112a690247d3f2be462be2a0725f43d2e48c9792a1c89a3a5c99a44c87083ce5726890f1d107428ee43b35092987708c531ac8f349bc5c95e84a1eb7)
(br 104
(br 131 (k 5 7 0x276b91723bc741acf61996e1dc275c4deaf0de8f91acd) (br 126 (k 4 7 0x4490f3b0da4ec750944c8d) (br 91 (k 4 5 0x45c9f26eaf27684c7d0f) (br 166 (k 5 8 0x22eaf4b4d94ec4792d47cd9299094ef0e4250db884f87f1f57cafd1eb739) (k 7 15 0x2bd2d3653b214a39b2991494ee7e5c46ccdede4ecd9af8d9a38d94ee2e24652c75094863f3921266a2e87a3f8915e3785e2991e252a0cfd715a51528f5b9cdfca188bce676a49b28fdd48e99a3350e47e276b0a3ce6b69f83d14c6f529133362b6109a902651e48d4395f23d3b318de23e8757)))))
(br 71 (k 4 8 0x8a92e5356d712244fc1d2b) (br 68 (k 6 12 0x4ed1d4a43baae21d5e8fc242f826a0f5b16c698fabe0be17cd283cb489c7c454b6af4f82f994329446b10a359e4f643843a133f0b684a7ca6b9) (br 59 (k 3 4 0x202cd23e87c24af) (br 56 (k 4 7 0x9dae44ed0914d732b4f42e59b07) (br 92 (br 149 (k 3 5 0x17c4be1c650bc53) (k 7 15 0xf45161c4d5c42707a6f07a138de5905f9ca863583f4e49f21cb71029196fa908c2f0c65b9aeb645487d6f2e4e54308c6b34994b08fd9f8b0cb4bd3653eaf94c2153b25c819ca82195b21bcb21b26f4fcb727c3710a6c9cca707)) (k 3 7 0x9ca1280995614ad07)))))))))))
(br 57
(br 61 (br 86 (br 102 (k 1 1 0x85) (br 132 (k 4 7 0x16c4951e8793ebd24ed9092e144a486031f) (br 157 (k 3 6 0x14a9f21d0f11ca7) (k 5 15 0x1074cc238ca29b648511f268b63490a23db25e88f0b852c7c852f726118a522c8e538d991a6727)))) (br 96 (k 3 6 0x8922d4e47abca5) (k 7 15 0xb93350947caf364366125783b055050a43311c5125c795c89721caf628894f45ca139350d4efd099328654ad4e38837a9caf21c8d2451247832ae52a47caf62c940a64d1a4852bd7215eb9389122e51e2768f90a32ae52a4eccd2bd8a2bd3b335a20de288f232ae5b307))) (k 7 12 0x1425a8ba8f27a569a29f11e05f3b49d3f0711e2d4c125d3e3f11e331424aa4a2e95a6089510ab92b4a183885284d9479bc5855a16aa525dfa9298249ccd13e5391eb917266b44c13660e8792c454a53051e83abe22e93a3a5c94a83a84b54f94c25ca687))
(br 53
(br 137 (k 4 7 0xde50d3e8fab456a3c5286f27d124bbf4c1) (k 7 15 0x16f0dc5f23caf16f0f11e579ec24e87d35615b8b7a193749e721fd69928cd839822bc5f43c539ec9f09845dbc60a0eaf182a1c3c9f11ccc0fc27cda6285621a667b276bbd0d5a4787b50dfa474cd839826310e1b909334961828b4ce4e53))
(br 49
(br 96 (k 3 6 0x11653c9d13474c5) (k 7 15 0x29ab48f95a29cfe3790b5707f47c939169d94a43a7d0f0a73fa3f57569ec1fc9108b43e4e7b56a3c22e37a1f3b5dd135691f431094ed135694253829ab4850b6b792e4fa3e479ed720fe879ed9b250975c8ad29d4a55d0e4ed2717c4794ea524652a1cf6fd12d494fdb1b16bb8afa3eb93467613e47ae4a72668b9380df6350d2345ae4d18e93b4883f8de8b25d9b07))
(br 45 (k 6 10 0x2b2c5ac69fae49fc24cd22e9ba1e9f909334a7432f62aaafab88f1ecad2de4e11ea1d7ca1a7e8e0adc287625e030916ecd8f92724ead3067f2311e1725350c8f4f88f27c9647c9f2bd0f13) (br 41 (k 7 13 0x8f19f47d1d0720e9ba4e14aa13fd7c689431f0ad23d725296a48a7c3badc25d327e8775696e872664b533364852f57223d1725c792d4d1528d92f53384842ae4d14ce3a2f59a0bd8eae4a523f09336a617e867b) (br 137 (k 5 10 0xfe3b17c4b0449a37f4c9fa0fc77569bc9f11737d0c3793e8f) (br 161 (k 6 8 0x14e3717c60abcb70ee5c8692847720e60abcde1fc3fadc772bc8f3d90c0cc434fcbe41c434fd5f23) (br 33 (k 6 11 0x10723c2be46b70fc8712d4fe466c97a578af4784394a9556cee7b0f69185e90ead2845092eb94787b43c46178fd23cc12f92c478be2bc8708c2f17e129d99b53) (br 169 (k 5 8 0x11f51cb72b30708e11c87458c14e55751d3f41e6633) (k 7 14 0xf647c9447c1c83a7e3f91ead14ac10f68715e87adc4795a5b94a60a7e23c7f5bd3f8392c2ef6767cde4396e2569e9123b92a41da25f2b441d3e5ba3e473d84a98a5f13c7711c1fc8e1bcb73b90e8b198872dc8b16e47eae3360e231d88f2bc3b85e8f95e2bd0949d1e8b0a1304adabb760de49ebe8fa2c7f27e0e2303fa3e3b45883a2c2f88e9f1184c9723))))))))))))
(br 94
(br 81
(br 108 (k 6 11 0xa507d2048f4b89e247253f5433989f9dae44dac646abc3f51f27c8f4b8af47ce68ac249baae247433f67e8b92555cc18f95e4950f13) (br 96 (k 4 5 0x5295e6b40440a3a8995ea7) (br 128 (k 6 14 0x96a66cb05c93e9bcd4a548e7eab89f8ba8f43242a4bf4a4a6e8f9474dd8727c8f55c659fa3f7933f4b8ad29469274a1c0891286bb091965094ecd) (br 132 (k 6 11 0x3e93a514841f44e43a465ba844ba465b9a44554222ab95388f3593a8112eae9e440a6a3d850a5d156293a9906b3992e8a8a1c8cb76293a91) (br 80 (k 5 10 0x1723c93335172a4df56b21c4fe8640a4a8390f1948cb7) (k 6 15 0x9b28ea722a25c9d48902134269ad654540f3352dd234b8d6c50ca358d27527642375614acad466a24555124482c86924acad1234ea2a62c668243c7ea863f67e8bd1452c748bc4e52b9))))))
(br 101
(br 96 (k 4 7 0x23ea543c44a3c7b0635291f89a9c225229f) (br 128 (k 6 11 0x16590cfd0f16348d494ce43271199fa6648e4f3d24699c1435a3e2785f0974495ab0c7d0e1a5714651e4fd1f5389f96d7b4cd194fc4c5096e2254ecd) (br 132 (k 7 15 0x9e834c4d054f64e8f2269d93393a7c13b131ac79478f64b93e43ace1f5294d56b5346750e7a29d9b3f10e15af649d835bccd3188621ca723ce610e816cd8f15aa55ae2644d05336471f3061ce869999b0f) (br 148 (k 4 8 0x29a5e423ca268ca0ab9) (br 92 (k 4 7 0x44c8ac148fa1e25d3e45d1f4396e2251f21) (k 6 15 0x11f57d0e5391e4f88f52a46891124e9a44f94e62a645296e91d2429d9b6914282a3a10ea1142a72dd9a51c50e2e23afeabcfe271923341))))))
(br 61 (br 102 (k 3 3 0x29cb714f07) (k 7 15 0x26691c95570e6fd2dc4b8c691925399821cd5e1827ea7e879cc87aaf434ce76404439cc80ccc80c8e4e2dca19fb3f55c9296f1f24a5ba6691c9e1243c4bc1cc18ec849d97230507938c18e8c12dd0799863a1899a87214757124ea2efc6d1fa8739894ae4d930460c74a74b0af2951547519609432de122472780cf4608a71ac9db660e0e691ae5fb05)) (br 57 (k 7 11 0x47c8517c225320fd0f2bd5b7f19c48c5d929328f1194c95a13e87ab4a62472547a6c4f91e1326c8f29f5694727e87a8ead2bd0c5250914a57b662652d2349c4b8ba52a464fa6e428286743bf433a865793f14c8e99d3626d23478662bc2ea7c7e23d3f3188f2bc96c1) (br 53 (k 7 10 0x16f4d95e9fccc9f14721d1e23d6f12547cce4e27e0e3050750d339f9253f5078f98c13ec11366ec7e3a4fd721371f4fe1223d1d4cd0e6694c849479284f95eada190a47d374fd47608b952444c04c136456c241f8be4393e57a2dfb13) (br 49 (k 7 13 0x21294c4c79133438f247d274ce42918a3a3d6b0d94b5218fd5c26e126cc9e272504fab53f898f290d0c42484c062649c84a7693cfe4282bf487847c4d054db048c89b49d1d90893c85199ec1c2e60ecd) (br 45 (k 5 9 0xb71e4cd0874f95e47a7e66c8c8e8fd2de1217479a199a5316751d274f8875788bbf5433067f13) (k 7 12 0x1163bc1cb716e4790e43d1616e3391e8b918cc8288f1e53d21c8fade4641d9a4308a90e423ca464fa9666d0c5790e0a3d5e3e2f95d43459252b51e2868b5ac8f4f8fd2b4c167d8f5bc4e94e8f11e4fdac97131b25098221e9fc84794157209f83a1f21464c18e8b74cca1cf47923e9fc8505848a3a6e9f1094a4d992909485fa60c7c215fa60cfe26285072dd9a53))))))))
(br 91
(br 89
(br 135 (k 5 7 0xa5334609967ea4a7529a3ba4a7e996c50cb5ca024c9429d) (br 143 (k 7 15 0x10ed9c74cd19a9c89947505cfaded9c2430491344752763a5c99a1335784a6c0cc56a1c909e4953343ecf4b3996ada6f052528284f264ac668ba2b2e6a390cabf4c176aea3e9ccbd593d414cd1dc5ca1c8fbd97319b39175163452da5c9c21921414cdb796f4e516d59460c4750eb39276973b) (br 71 (k 5 9 0x5c9827525a3b9973710c4d41c3b90a9d0d13064e4f7167f) (k 7 14 0x4ee8eb9294aca0a90c24cd0cd60f169daef572464de765c583534c9cef165eca3d5d0e7f12a8299a25cad1dc82a772b51c32c695c8a56890525501485422846960dfc5291a32c772152d82a5260efcaba565255b5cd57bf843a387745ebc2e656dff261a4cb51f56326b9dfef645e7c4b8b9304918299a4aa7b8f3fc9c52a4e66939344c14ecff07))))
(br 81 (br 98 (k 5 9 0x22f29172608c13a8bb1d10f6894226caf60a349d8c11542951c66a1223a76978f9158793e99) (br 78 (k 4 8 0x21e8f90a26c6b57ae45c90295374a1) (br 128 (k 4 6 0x43c529426ed150909b52922cd) (k 7 15 0xf68fa1e4a4be29ae4a10be6eb041ba8b52936428811446ea959a4dd1702545d934d87f1f2770f119346762fa7c8a8f6af5c89c90aa526ccd468b984825e3eb91a48f8d2a50978fa6c5c8651c4691ec7d4dabd824ed1f22a83982af43d426b)))) (br 145 (k 7 11 0x1014a64e2f9fc2f91e7b24e1b8fe8b26c32e8e9b99f93927425632d91608d369f18726ccb4ce6e41ccb26ede22c5b32c7b21ccdab8770469b1365b1eccb93abc8492926e94c260a8e8b18be25d3665c252db389cc767a4ac68a03394b5451454243343b2d9b1f) (br 153 (k 7 13 0xaf27c578f6879dc5f2fe878af4b4a121a3c2bc4343da243c432bd722bca527d82509ac4de2a60a0e2034d50d25878a141cbe49d6f51d0f41cb7afe8795e9690d1e4fa6c57947479292661e23c3dc9d3741c9e99b0f219071eca523c93aae9babc5790e478cca6c3c96cb0ee24ea3a0e3771e7f27d0f6589f23ca13590e49d494b4874594963c2864f732df5743c87a8a66cb53653) (k 7 15 0x62cb51f11d424cd8f89f50a5a9b2ae43a3e14296a3c3f13c5ca129f19b1f4d9ac27c7f514cd96aae475093363e47c3363e7f43a2c2f90e19b1f41ec6cb0cd9d8be26c4d97d1e22f57578cd60c2fac64dd9d5723307486de1a45719c6f23c77284af19f0cd365b1361b8b99d95e6b15d4555e11a76cb12e8aa2e1e0ea94a5a4b53e27a90c3c4f27d429b0dc4d97ca743)))))
(br 131 (br 108 (k 6 15 0x3fb3e28f1628a7e98242a2ca332ec6bb87ed6536b9316cf936bbaccaf0e6b99465796699cec26d726595e2856727) (k 6 13 0x4f4e699966a7274374adbcb1a8a8a726cb34f5158ca84910ea869791d515186424cd4e4e88a93a8ec853ba48cb6552d4e68245632b913613e31a6ce626ca6486669199651b04bca2a32cc2524ead1)) (br 126 (k 6 10 0x95cf612a14a41852929c9d9092929d6d40942b92c2204512857257b645c95a254591c4a144e7ac1) (br 101 (k 7 13 0x5bd5f1a29f23c599825387729c6b12aa2a1c7b5793d344774793f2708757abe063b1a26918ee8f2be4f5712728ca7af93d1dcb0c651e584ad29d3f472be4795e399464051989c5c5853da2ad648d35ab8cd96957908b344e4f1f) (br 96 (k 7 14 0x89a5a6caea57a3eb0a3c17ca64786ca3c1a64e8a9fcc648cdf5713bb7abe8f99c4f8be4595e4792a68831ccd1f539ec0cc6b478ad34457dac538f3613d9cc4ceaeb5853bf8ce14ebe44cb51cd238f86b4781ccf22997cf61b22d4d68f29cc619c8f1ed3e9b0b61b47b8f88f578d14648d6c8eaa3) (k 6 12 0x2e619e3e91c243094e8ac84ac973010af52602526124ed495c89b2cd426cce45c95e53866a270148509142469722cce49c9aca75684b1ec56a3c5f47d375721223223e564dae4af2b672a3)))))))))))
(br 135
(br 91
(br 89 (k 7 14 0x26ebdccd472b6d5a8eb997315b5bc98b7afe4f19d3751e672709ba5f2725ef6c9ecc9bab649cce4be7c2f75b55e4e3713a1e49e4652a66933979190dd2f77306b989099a6770d8325ef64f4cd2193d336674f0f63b8a5334ce4b8cd3f884a3a5c8d16693c3719e6642490c7490ae4cd294873b) (k 7 14 0x13da7a6e97a762429ed3d1f49ec69f68cbdc5c0a95c91e9fb1a2e67c57ac6a79dc202afc9b3e2db56a7c5c862bc4f20c674313e8ba4e530c7c24cd6e94aa68529ba8a90677d184aa952f33452abef620d931e53f330ee334b90ee435df26bda6693))
(br 87
(br 100 (k 6 11 0x27e4fe5e7358c9f95d49e5f3327c13f5d0fe7a5cacc4556349ce659c842acee1bc679b94e14f8ab66d1aae2e5987e214732948ea9f15304ae2153ea3) (br 89 (k 0 0 0x0) (br 79 (k 3 5 0x1274a92790b84a3) (k 7 13 0x2867358d331838ba0c60a8c1b4aba25153b92e1828aa7f3308c762aec3b1e9ad0d934a62eab09eccc839fa2e7b073a1ac6254cd4fd63418cd999468d11768d3f63c9f92e3baae861cec61273baae660ee2baad469932639a86b984beee53ccc8358c55d569b88ea39f9294dc49cee4baaf1e22a4baaf460ab3b94e9bccd6313329ceec99cd73bd835a5e15906ab60c378c140556a35ce2ea5))))
(br 79
(k 7 13 0xb32a4bd1825997b1d0a3548a35984ec852f26ea35ec2425c9116e4225cad518a364ae45e9464b902a532631a6625c51a463a49c59a5ca78491725c4ba6e8ba8d72ab08549c974a8bda0d634cc53c1899a0c93b384ba4e8ba0d255cd932dec9d0c13f2693909439791726eafa8f3b276232769ba8699d3c11d8d46e1)
(br 83
(k 7 15 0x18a2f9425f4a32761b8962fb3e935e82a4e64eb74b3648a31ac956ac2458d4d374b384c9c6486e8da59b261258d331474bd66568c6b1aac93939aa9124e9d8d64ee420a155992790ee569ace64a8b6142734ba941331948501425569b8b08bd50a0319425aacd16953447521cfa77433982952a4959a909cc4fce743b189799a2fcfd4d15a33a94c19989da4ed9ae6736ad7b09f334988930546e1)
(br 63
(k 6 14 0x245092e493aace111d0ec7350c8ea8d5625839aad021cc533d91a334a324eab498cd2b4a91dcb512639aad3209e3787e2ba8c9320dc297)
(br 59
(br 75 (k 6 15 0x28cb3558f6498ab4c8962f897aac4b39c2455a0290b349109355a943c946668cd8ca4228ccd80af41bd5a2b4a36282791262a8ca1a4d56e1) (k 5 9 0x475152d49796aa523a52acc84a4252a3abd3842554a3e9c2b1aaca3))
(br 55
(k 6 14 0xb9304b32ac4ed565095a1576339ae6468a62ac2713c752048d518734a4c9af6ab498935ec39a8649cfd4a1cc5324ca32a40ed173986ead6a82fa76c9af6298e6ab17251a64932356697)
(br 51 (k 6 13 0x2cd92559c2c1a54354ab488951ad4a84cf4938ae8bc84a3073078969384b1ec93354ab8b87624c5320ca3279170ef465cd8320ef628c8350e7e2ee1fa8eab28ebd19a48a4d6697) (br 75 (br 112 (k 6 13 0x59c2c39f39ac69da9f4360d7314cb1b46bd85b5ec730fc7b8ba0c5ed736697b13e429327e2798a29e39c5c4f2b91759c7353d26a3) (br 106 (k 6 9 0x474a50a35c94a4953b49d1f66c0497849a850166a3a52c6428c4fb38931d92f9f967090b39792ad9) (br 82 (k 4 6 0xab19a518a7d0d57175ec49829aad473f) (br 76 (k 6 11 0x50e2e1f8f6172849224f49c852f1e4a311284a6e4eb3413c57205461ac2629a4e24e9fe4d3b53d43499173988f1cd66ab) (br 70 (k 2 2 0x334d9) (k 6 15 0xec53d2f4ed3d474cd5ed0d8302739dcc28f3f0eec6530d5d9d7b45f064fec63da0c45e3a5e902a307d26aa39cc8f55acc65d67c9b46a1909172792132f334a193dc993c9da86d1a8d7a93)))))) (k 6 9 0x16631c9c0dc4759a7e4f12721b261c37350ce7170c65709d2857a18d525c96c53e2e45cae59a6ea3))))))))))
(br 87
(br 91
(k 7 15 0x17b41c41ef62dc5c9f23ea7a769ba0f5368d2709f93aa627e9eab89f4063f630c7cbd4f2188aab6c9c5d53abac7430a6c9e9e9ba0e4dd1520d4f5a52f41f1ed18a54553726f074f89e0c9434fd4952141c1d57a98aba523366e8392f4dd4b8f4b49ba0f7b21ccc29e4320d8764d635bf6e83a6e53d4529f6364c27dbd1f55c9ecdea653d2f5ccb5ab63d907270f6c9dbd6347d3f23)
(br 112
(br 139
(k 7 15 0x90ceca090f270c141f06dbb461f93e1b7c99bc9f9f8571726faba8c25f574b4b7c84ab9ec3790ea361c97a5a9090e9c9465b26ea793e3055b5dd0721eaf7bc18e693a0cbd8f64e6de4a52d4ed3927a6698d4f4b5c7c8590cfce75313948486518a2972a9c853727adfca49f28e7f43)
(br 143
(br 145 (k 3 7 0x19320d635bd3f2cd2f) (br 57 (k 5 7 0x16b2964eb319a41d77b1cfc20e9ba1d779fadf53) (k 6 15 0x439324f8ff6b04cd5d3f32972949bc4e91ea5326f62348325c7f26e5ca529fb466f218c915acc41d3f632d6529921985621c7b10f635bd0753)))
(br 147 (br 79 (k 3 5 0x854242544f16a12b3) (br 159 (k 5 9 0x7717c9719cbda1c7b2d6a793d3d88496d0e559672358c486c673) (br 89 (k 6 13 0x1b4a1acad619a7720c7352a468d20ac908f82a424aa6412ca1325234c93c64c913b89e2f8489dd4e33906330a8cbc4f9984f399ecacad6529934cc2e12ca568d934ccb223ca584a4687) (k 7 11 0x386d5b2655c8d632c683107306662ee73b98460d63d83592c7b3b90e46266305564f41e3c27456edf2358cb190e833be8c9794ea08acd3443c1e6612c86b197721d6341dec58d0e278f614e398a5438877b13e663b)))) (br 155 (k 5 10 0x146a9a46a2d5c9ca5ac398348d662ae94c271e4f9254a6f72f16f92ccd3f) (br 159 (k 6 9 0x504998732cea7211534ce430d3f53b2427ece45acc927ef62330729d464852999851a9c97a18ab21c9755e472f) (br 151 (k 6 15 0xcd21d06bfddc63ed2a6aeea741c2cc8350f2e91868d4348cb321946399dd8f3077b4ceee082c0a8b214e49cc660f6f0a3db83bedd4f91a66b987628c5cccd6656c3b53d7328ef757) (k 6 13 0x2bb5928d3d2b2cd179b7c8450442d4e33052dea8bf4535455dedf0d2a45649a173597eaaaa6c945bf1ed198f69da32144cd069eddcbfa9e87096438cea61724eccca359c8c58e7299a3b3b)))))))
(br 100
(br 147 (br 137 (k 5 13 0x48cc115709d5fc9a2a91acc59ded174fc9faf68b8fc4e52f9fa2eab22a448c24e9669f) (k 7 15 0x117166999062672191eec4862e5990691921998cc84a2e1076316cd95cc9f9cc83cccb345e4229c8b93f730fd5dba889314449b253c86b24f2f63f93e3d8adaee8387e3ddcce64190799886c850991cbc83a464182bb450d3bb461daf614ea52643321a7b59a2e48cb34553f05)) (br 139 (k 7 15 0x9d99db71829fc1b46a30a3c18e68354ccf8d623aa7a77394854514519e86ab51ae6242a1f0c332ac8aa8ac1a8d06a9d5c1217ea2557b495727d83131392aeaed18abce48568d463995789dec152aed0e8a4869e9db26121a7a8b7b1cd3ba993d4e53526a909b2fd436273f) (k 7 12 0x2269e972b34fc41513b7a7f37146a714524652ba7334fc99a46b99b789d5cee4e489cfd5753884967575ed399bcbc7e84f6333347d3f2669bc5446a7b213f69e4648c947634fc53e66b19fb3d4951f2672f9d9054f5154863b07)))
(br 85 (br 139 (k 7 14 0x5cd9faba5f43157a1ead5328689abe2ef43abab6a329e62dc357d77a9946899cc4feb6bbabe334ac92a51d5e86b9aa64ece655c7389e4c20f5751906454e78725a9fa9ed99062db5339ae77b09ba7f8b70dab28c5353f96a6e92a539389b462329298da79414952d4a6b6afa5e73b98528de73a9882d4d076f0cdb6e33b2ea79cee62190727) (br 131 (k 7 14 0x43b0619cc54946608e1f8ce628cc6b0994f90ccc99dbc33b46628863b0a33468348c7368833ccd8320d23549dc20e669f1ab506327e98b8a959908a6b35450a38c9fa8acef460e6a0c64fd45527c98cd4f44386699c86a73f) (br 169 (k 0 0 0x0) (k 7 15 0x157518e67725c874cc919151063dc8c9722641a4677c7c9c3b68c14a9adfd6304e4e0cb7755c99ac641c9c973bdec24663e6a42d8d7b64c3b88e60a2b335cc306c699c4e4e4b9469f2f6bbaae4b86b254cd0d6278e68710e3588c43135b1c4c2bec7a64a6a953589887931129ea9e4f54fb1b272393cfcc78e61d93ebd8afaaf931cc2793f3313e3b90621ab699c8e4f37)))) (br 139 (k 6 15 0x96abe979394b6a63d8ae899cdab13ea3286b9aa689b5644c8751d5c9baa625b130de43a8d53abe4c51aa639e1ca7a6e21a5193a43a0eaf7b13a8694d8990727) (k 7 15 0x5dca727c21277bbdbc899615148fd197358d1320ef648f1e1ecb5234a15996d4553f2711593d3c25e37c4c83bd90d23c6fc7d5c91aae2277b63c8348c68acc9f93cdc9b8a78693b0712759c7c505214349d4566691889d5ca78fa6f53))))))
(br 91
(br 153
(br 51 (k 5 12 0x870875984894a43ace9e17ade1f891122359fcee1f4872787e92a92a9a912953f27) (k 7 15 0xb93349121d4d48c66b7441567bfb7eb7868b3487c28ab4155dd0859d3cad4f5a327c7791890d5ca4d85258a85cacc9f1de9a1564a4d309132cd6ec9c5993e19a43acc9f93d1c5669e9ea0a53d9a4547b3749643cdca0a42438d170cfd5c9194859b07))
(br 177 (k 5 11 0x4e835ed3906aa534fb3ade4793e062ae4654b9029f1dc8f41c9d43) (br 147 (br 45 (k 4 6 0x83a9e978b9294834f8ef23) (br 145 (k 5 13 0xa7a6ea39fd6f23d664fb464b887ab17fb385cadf675fd3f93) (br 65 (k 5 10 0x126b923c570508577b172134ecbe2b9fcb3b569d90c3fb4615e3e67) (br 185 (k 6 12 0x29eaba8e7f25e3fa0e23c6ad72669227f5987f4bca64304ed5759dbc19b3b55c870ad677f3f95b4fe4c21cb8877558cd4260a47652439fd677b1662f6b3a784eacd3e67) (br 41 (k 6 12 0x9d234cd29a913f956438ee4f9014bdec20e2f5fc8759b6e15b55dbfbfacef63bb1e0914b90e3dacc7f8f84bacd3f93) (k 7 15 0x16b27d1f0cc3f87fc98ac1fd3d23e2a1fc8723d2f07f27cce4391e2b8ec51c132f8ae33a4c33926158339fd564790e2b8dc4f92d662cc677b101126b9bd88713c9e97c7f2ac8f93e83a4c8fc9a5c5edc33f909978962b89e3b91e20e59dfc90a02cd1671f23f2642459c7d4f3394a43)))))) (k 5 10 0x10e86b98a649d3c8f30602649e4d7ba9a471f16691cbc91a8737))))
(br 139
(br 147
(br 65 (k 0 0 0x0) (k 7 15 0x1573f13f7094abfa4c8f127730a92e48617243529560e1294abc9cfc55cbd269712e1b96b1575fc98b6294e120a9744dab0dc4f49a7c24cabbd886226278569fc999327d0e2d94c4f90e6312615d97dcc9303c572f87e9f95b2e649cbd7f4fd4e4396b584949ab7325d1e10ea72af6657c9709e4387e478a789cff2673))
(br 159
(br 57 (k 6 13 0x44a7643b84bda76a1a8eafc4c558da4f4cd2acd527a9bac243b84484cd5e90e559aea6418ab519593854fa1886a42e1101485192f8deab89a5ca99aa4194707) (br 45 (k 4 5 0x50d9354c21aa3b852f13) (br 51 (k 5 12 0x5f5dc8705fa994c4320d430e12f90ea32a74f087c9aa73b0e14bc4c29451af4d54ba0e54d0ecd) (br 33 (k 4 6 0x519061c3772d6d5d3e862e4808998caf62697) (br 39 (k 5 8 0x13589e4d4317266aee9d9569320c5be76bba9e29e862f4932be9f29e26a3) (k 7 15 0x1ac7b2ac3350e334be2e4cda7a2621cac97caccecb7c4f26530a7ab27a66956334c5aeea790ee102f2fa9eab10fa3bdb563850d89a4d4320c70ada12e87a288766aee25c9f29e76a79392a455a5c8f192a78981b0fc136dc8327ca7a1a8c2277b29906a197750c8723c50d3f1351a0e37))))))
(br 131 (k 5 9 0x47716439471f57c16d7b5bca34b94f835cc41adf53) (br 75 (br 151 (k 4 6 0xb929ebb90ea31c2a297a55c4d73) (k 7 15 0xa3384d519f336dba8dab16c2db5613a18a63844c9aa287215e97c8716ca3419265ed43b9a274f306a9a265151d60cbba3a41d4d135e89d3269310d8328f132d649a0dc26ac7c53e86c58e12f4ab89aa614a7086e2e4bebbf0d7b28d532ee8faa6a19ed068f)) (k 1 1 0x115)))))
(br 131
(br 75 (br 159 (k 6 15 0x126b919b193049d8873353b49f265154f4eea6ab0cd4be32d50931cca353d6334642d4e429d8c5a9e9dd4c90887638fa6e979639399f58cb1c9d3b4652f4de1a33ea7c853712639c9dfae1) (k 6 14 0x27f2639897a3e3f93e49b8425b544faad664ed0610d939189fb1c9c1c26a93e9e21d473f8b3316b1d4e3f57)) (br 183 (k 0 0 0x0) (br 79 (br 147 (br 45 (k 1 1 0x7f) (k 6 15 0x15c770ce2b90e298977b0ce97a6ed1967c98ac5fd2f63ece14e9f3304e90abfa9e9a99d677318c4dd6bc990d99c8c8312a2e89133a4d6302b18c834cd637097a4f)) (k 5 9 0x8726787092a4254b86667f13c485c2670bd5c92f47dc33f)) (k 7 15 0x11f33e27aae3384f53ccc21d47631c2242e1518e117a484fd4e5374bdc2a313d0e384ee1c2a72d93333cfc24d638f8be2ccb52f49e1cd1f08739cfcb992699cbd4e2dc9c55a4e99927599460e62cef7274fc9fa8c24e4eb196353d2f99866c85394dcfd4bd2747e7ee12650e24eb324d631c33313370a9daa4951f49ca3475927f))))
(br 147
(br 83 (br 75 (k 6 9 0x1470fcb1b26ab9f87f0fc7b3bc4d73242265aa5e91a4fd2f55accc9a26a3a5e399932b5131ce3e93) (br 63 (k 7 15 0x42b043d90edd45421cafa8e635593e305c20ab1f93e4f59d936314757d564f9c26488c3becc13d93a32e63d8e143e4c24284cfd565496a27eab27d828ac4c13c7739ccc468f6438ab234871edc24f810522508ee44aac8d0c69f1ed92b3) (br 45 (k 4 7 0x44c13d33978c9cfd1e2fa3e73) (br 39 (k 7 12 0xafdcd1313e558c597d7f47c5727d26b995f15c6b2ac9f89e4cbf9c3331661837324c59ae7131baa6ccc559826ee3e5e18c3324c874789321c386ee64c84b259bafc4c9eac2af89643d8e7e204933563e73) (br 57 (k 7 13 0x89926b198c42acc10e2b8bd6621c43acc771d97309117accc62cc63c7acf2f090a135f59d9b5ee2659ac697cfc60b8649ac612c5d2944a8824498c875995f112bf90eb318d2f1d835a8ebdc4d639fa3c59ec607d6317d8f51e7e318e1295671f) (k 7 13 0x13f1569f09e4c4f87e2bdec2e85ed7c428569f2589f5fcae2be9127c32a3c77558f6b327e156912147b59afe2ce3e2cd3f478cc598529c2b35fd3f7305e13f7b89b8613e17acee663089cfd7f224772f8a2a1ae1294574f82ba7c6303eb38f91e9315612244e7caf957131ac2324d3e1269fbf89327d1f33)))))) (br 73 (k 4 10 0x5cc84d62e8973f60a4a8b927e4c279fd13) (k 6 15 0x44c295ab1ec5b89b269714c6302b93a4b21c7f20c534b8e11fcc91589eb30416bf9321c94d9c43e8c64c4c0ed1394a6e131c215d92231ec709922b59913298c667)))
(k 6 12 0x192a728e9b8e14251327cb33246692284992a353cfc1ccb324ca3126a51729493aa9a6e2cc9370a7c49946d59fa5c1c2c3a5e7e9bdbc599922ccc9a26934b91910ebd3254757)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, false), (109, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
    ClosedState 115 238 (0x2020048000000000000000000000000000, 0x9ffa0802200000000000000000000000) ∧
    ClosedState 115 238 (0x420040400000000000000000000000000, 0x1048209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 94
(br 112
(br 98
(br 132 (k 5 7 0x27e44a46939cc4ba7e91ca49fa8e369124ba469d) (k 6 15 0x585490b99fa1e52e8b191458ccf4204ad516332d12e25d7759ca748e33290226b61e8a69329a5d36cc948e5215e4fa24c9a291932cad4089f5cc849189748d722bd025353348e5325))
(br 80
(br 126 (k 4 8 0x5ca932d1731dcad226b65c5412e4b183a4725) (k 7 15 0x4f56527699a574543c51e8a123615464e368488f2891b5412e549a68a0a93454ce0e23c7944d2e91c941628f44e9225d3f1aa55a26332d2941965152e53c7d19b0851a873f296561573d5064ece91f4646a9191f43d2748e9a1027b13e55a2447a8a9748e4a2c55b09))
(br 92
(br 144 (k 4 7 0xa32bc35b24970fa93b4c48c814b94a4f946cb) (k 6 15 0x585493028991e1eaaa64945b0aa32521e92a6741246204db48e4b2d2469394b294fc4b5459f92e83a471916196a92928d549ca732652fd))
(br 86 (k 6 11 0xc4aa3254f52d3f5612aac8955bc93392ac2585fb2927a3065248c4fb049a25cae10eaf32cab27d12226c153c643052341e4aa912329c89658972c4896994b09) (br 140 (k 6 10 0x1134bce29d27c2ca8c97883274998e641da5123247927a51266b18c689a267e242899b689164794b89eacad525a87a2699ca5611034560851ccd3f4860ea7) (br 146 (br 83 (br 56 (k 3 5 0x8918407102c11ab07) (br 62 (k 4 5 0x584892429715294b0507) (k 7 15 0x7325c5153440a8ec12c22499290c1d4915e3985790edb354cda699224d4344c40a0eb63358220d2183a2464a921cc8733512351296da8e6498241112a69825154948541839342a4cd448be25e94b6cab3352e24d824cd4128e0e59))) (k 4 7 0x4bd152923c23c8744aaca3a7ca3)) (k 7 15 0x2128eca56123aab1214254e3aa3cd509f328c925284a3a65538fa4a49a28b214a52d0baa6c267a475212ba95a0ea72133dce99d1f4ce8facb24284cf72221349545294b465bf70a48484cf6f24ad45064d167a95a4f1d4cd294b4fdb0a2555)))))))
(br 132
(br 110
(br 72 (k 6 14 0x4cab52b1dd154f4b08a1a7a569e8ee750ab27cd63917228c9f35934478fa3b947324813595c699846385d295568924664b145193e4095693) (br 80 (k 6 13 0x27b2b455274842064287a2697a4693d3490a9b9d0938924e89a2a91945454691e53d95a5e990e63094a49ab42de9a44efb25) (br 144 (k 6 11 0x949f4ad29449ad69194a89156529a45c9e45389334c972b4a544a040f28b5391a498851dd3e51a7a3494ac9) (br 160 (k 5 11 0xa72a4934394a990d63a9a45185ab0896208be52952810815189727e5e0ec612a50eb914ac9) (br 64 (br 192 (k 2 3 0x14b44d05) (br 184 (k 4 7 0x624995854d4551d22725) (k 6 15 0x1672cabeabaa6ada92cbd1352d0514bb2afa92a9a8a8ab8ea8a4a51d5160b61161a2aba8aa4bd114394a2a8ea4a47525b092f95f04535614956d5165e899154760bb124a91a4ea3a57a1))) (k 6 10 0x28cc92e4a91325c99254879224c92a6c252d1325295d8742264691e4b9324a9c886d43f0247463d46e261))))))
(br 98
(br 138 (k 4 8 0x4fce7535bc93d844896244942c724ab928329) (br 145 (k 5 9 0x14336d7544c9acbc7e95a97d04a0a842b449a296e50d7257d2763a53211416395e5ca52b1) (br 159 (k 5 11 0x1ad5d2b465b665c906b1a86a9daca0a529a9295693458a822e9938525224f26639354a6a667) (br 68 (k 4 7 0x5157159448ca51d614287294f5629094369) (br 180 (k 5 8 0xb5c7d5f4bd4712526485488b9588fd495422853a97) (br 194 (k 2 3 0x94a4f5b) (k 7 15 0x1212c5410ee94a32133212a491284b14bef446561de9192d69aa5c90962a0866b79327a8ca522533d253614648fa52dc8ceb5a5ca0962192425889eb7a10b94a4c72752e3518e2a4a12c52e4318e4e89d2e4c7ad944515614a4ca298ee51e7a8c919162508d44e972512425096294ef49aafa6d96faf27a9aa8294e84499b65be4d2e5f0ee9ea321e410a8494ac52e6d)))))))
(br 86
(br 106 (k 2 3 0x81244b1) (k 6 15 0x3192243956b129c899aca18fa5394aa3086138722ea2a919022051248cab204a5308a94994ecb52caf11f51cd62e493a6ab656c3cd35122e54a8a962d3))
(br 92
(br 140 (k 6 10 0x4d52525cc2ab7512a21c89b234fc9da829aa4b1527e4d62a75115a085bb2483489429d1654951da8a8a48a4289) (br 68 (k 6 10 0x156486fa588f4928ab2a50247545525b9308a6d251d589940cab1a4b0a5f6c251115474a391069d256279) (br 149 (k 6 12 0x6454f15d6529c9d0a12649d5b95e4792e57d8f2324253a464ea94a0a92506da7ecfcb0a4a9aa9315) (k 7 14 0x2acdb32ca1b1cb708b2accb4b88791894a3ab124ea15070a48ca2a8385cb99494a8236d6b5cd47a68948ea8151e7e51c8129d2e8a947505452d6a3d34a2cfc973294d5a49d4fc97454a50e84d1526a985151aa7527e2f92e3a9945e4549d29d84dab0a3e88232850c8d3f27eda2a5851f44bdb4675855249a1a96f356da41292b694c144a14b994d61944bdb53a1a6459562593e9721d27455634f))))
(br 80
(br 146
(k 6 11 0x40d6d855a523454a393e9191a1a4b16996f4d2c28a96211ed32de9b9532463a9a91cd44b8772de9b89)
(br 140 (k 4 8 0xc725e90a565067eb4a2b6113389) (br 158 (k 5 9 0x22a8fe850514ac950424a7e5292f892a629547559276396e69d3424353ada5e4168a6396e99) (br 182 (k 4 7 0x99534a4a86a08993254390a4e4fe5761) (br 188 (k 4 6 0x49d3541521534a2a4361) (br 194 (k 4 7 0x28297c7ca4cad2748d15) (br 200 (k 4 9 0x1412645163e1899fd957d90a56a0a2b61) (br 176 (k 5 15 0xada76a3a9b452932f0cb410af9333fb295b53e0aa5a9aa4a8aa19452ae5f2129aa4a83274ad15) (k 3 4 0x514b9a56fd2e74d)))))))))
(k 7 13 0x52b24691e4612a449a4430ae2909020a59ec84a89457119128af23ca448165852c85491044752bd0932b8a52610a23ca4481b0a242ad124f9462455264951204be9032108925cca468f226ac4438faa93254f250289029d27d3220552489125851d4d5710a9326c2a28c9be9612dca920d44334c744993215054f19))))))
(br 140
(br 142 (k 5 9 0x204c52e49118a5c9229750448a8292a7a969930718b230731e51325a55b3495abd4ec1) (br 102 (k 7 12 0x22a9353c91a8c3da0e918ce4ba743390e83aacc70d5165323c8851e499609522ac87135164f6439cd42a71aa08360942d5538a75493a2858e57a2416e971eca1a4b23a889a9f4792462a28f3f4552341c43e8250a5d3a5c521505514552d3a97d625714849144ae431d423c9124889348d563a89d2ad5227e972ac75225722ad82cb) (br 137 (k 7 15 0x579a665d5c3705193a875c91e6591c4552343e5c21d4665ddc9f13e49d9c91aae48e7e97a5c285464b9b64f95e25d96771214cd5717caf6092e033b0cd67e4fcc12d57b5755754460cce5ea70cb9a9926da464eca363cc948eaec7) (k 7 12 0x3049927e52d8228d1f6da9c51642c52acb09234feaabeaca2564cecea34862a13b2327e448a35ae0f6724629e0e44b6c50ac2a0d2c2b525be92d4aecaa0c868a5944896e559424f9d44ba9cc2a5e9db684a68b672cf9f2cf912ce79135a2b6c5068b4bb1ae424ca3539216295655c9f53d1f41caba5a9993334e7e4fcf3670f2268c69fc844fd6527d4f51ae6999a74b2b69f96e64cbd733b))))
(br 144
(br 92
(br 183 (k 6 14 0x2bc28ccb31502b5a4652a5c9194b8712f771022593e52d9c4cd43b0ae64ed5a95b1c1ae9e5794fbb899d3d734ad0f8e899668a39d81d29e531952b5cceab70af8ea9f07) (br 150 (k 6 15 0x41c4c9baaab8a92a9a4d5ad29452d954db0861568a55f512a4a53452562de4b3b05793f4383a1f1d2eea986ddccad586ae29cc7b393e15a815267f13) (br 161 (k 6 13 0xc3a7ea5d3ca7a772f43c4ecaf2babf575dc4f9465594b671614acad3991d4af2244d3b4493ea72269d9964f9b6c709f1aca9b169e4549755d5e1474f9dadcbb89727c4ba795f07) (br 62 (br 86 (k 1 1 0x65) (br 146 (k 4 6 0x5154b4ed49544a8a0f35) (k 7 15 0x41ca5b2afa9aa3b6111d32a0e95ee44551db0ca4b0da4b0a0e66a9ea2a3a8aea4a791295e44948dd3252b19489a799a2252b939b989d5452a0e429615d485d4ad36d099674715a555286ca5d561bea3b49))) (k 5 12 0xcb36c4b95e479b65bb4c6312e4795e8318e65c8ca7abe9dc4d33266ab)))))
(br 80 (k 7 14 0x2acc72044ca9264d1423d263adb44790244d3c479225592363c9cb284f5653e92389102a544889348b6b02a294a3ed8463a8b3d13d2b6dac514b794c8815bd5331d9214a60a7e91df59511e63d349ed96931314531c814c83530592204c744a4acd) (k 7 13 0x1e46919a894941237944891295455e652ad07d8ea26dd1292258a4789149dba56ac42452f6291e0d3132455a16ea7224656090299112156474af334521f8d73d5382be7a8ea9ccd32889a8a2259aa7928208f2359265b883b054e51c742aa95136e833a0e9320e9f2dc9915ea728d8ac9)))
(br 148 (br 96 (k 4 7 0x224650af53c9414b612460a92ab4dd) (br 88 (k 5 10 0x4b5271a4af29e93893a053548cdb8aa4ab9172911bab58dd499b71d) (br 100 (k 5 9 0x4f46592289a468ac94938fa8ea26c53741f54ea792f5ba4eb9) (br 76 (k 4 9 0x3f4a8ac248a82348a32dca58ea5e5a5fab9) (k 7 15 0x2e51506d947153f5254bd7361115494614bd734105693e54984752743114e4e95a715cd441f4af8e94a1ba6d98e43a8ca923ca525c32a9c44d2e53b1572812c21b6b9a891d2944b98eb94150289056a4a795f5555057291))))) (k 7 13 0x125414ad3751d0c54888ac4ca5509132bc44d4e6ec7515608a51536291eaf3368244c89a5f4b283274d53f3f48ec16c247463a4e53c4ca4abccda8b24b12822854192aa25466a9f8a7d062a4d51d4fdfab9))))))
(br 106
(br 92
(br 80
(k 7 14 0x49d1348dfa3e8a766915968a8b347d928a786ce48ab04b2a7258a1a92b8418365545159685a9c32dc68899f6fa24697d64e1869155c426a669fd446166c645665687a2693a8a1e8653e99a86a4a3363301)
(br 143
(k 7 14 0x10707b89ac63997726c7358c56c4c8541a9c5899a979069748c0de8ea8f2b0de6328edba694a4ec5884d2154f630ea58e8d139f87529c7b15aa7b6eb61a2574a49791a8c29463398ab922b129c6b4b89756c5741cfe1acf625c6f4191e29c9751b4c4b94a4ad062193625692d355b51a46b7)
(br 66
(br 150 (k 6 10 0x4c8ea811566d96ec12775121aa4ac23049718444c79daa2495d96324663ae129286aaa4fe324dca421d4647936d1) (k 7 14 0x4a5094d51529684c64335358ca3a8aa533b23a8aa524d51521b19b2eacaa9928c9292033518c94cfd539de748aa52869fa66929475159de3c8c9299de04455566996e4354d456cb73040d8466a3b511c4c18c9a219b198084cd6586a9687c65275451d70d5c489824a519709296894d1751d4a5334556349))
(br 52 (br 164 (k 5 9 0x545291a2a8c5439095688e2609c24d0d6571468913949e3a94a7e3262ab1) (k 7 15 0x49c93ce4a89a3192a28cb8493ca44b90e1028715c95a5d4625c8749da659d530d3a7a2d6f3b094a1c5725d466988b5b895ce4a8b85194a65bab25a949923463270a039d1564d9675188b5b89712e572dd2741e5b8f28e83a4e21d276996e385194a65b8110e4052e479366d9194056f7316d8ca524e48aa0f1996d945189fa8d534b9a628d534ccd35b92f32286aa260ce5193865b57)) (br 150 (br 31 (k 5 8 0x8715c9726aa3a9cdb34c4ee7287a5293adc8c9c24663a25443a24a72c6926da0e4d) (br 24 (k 5 11 0x9da04715454930529112d12a2e10d18eac429c6b519b629da626d6e5b) (br 17 (k 5 8 0x8b1e47f15a35a1c2c5566994689162950ad41c52a8e58a254e4d8a326d6e5b) (br 10 (k 6 10 0x30471156d14a4e118497897519a68910270a9c70a52b108725c571ad466d86b2c56e16f193854e5b) (k 7 15 0x8c8ea9da9a811c55913b8ca9b5123286b04b152430aa260963290a5559a621ca7518a74db8435856a1d464d8a326cb15bb4451d0e4b8ae204573a8d62246d1367527294ac42ea1ca3a6a992954e6d858a1c70a9da64654927697ce52949d6e5b))))) (k 6 12 0x44c55d674be268b1cc6b10e29c8e22aa7318a72b8d62fa8c18d4645a5c1d54e29d0e25a6c2245729452a1d4ed313354eca2eba622d534ad2f49e72b7))))))
(br 104
(br 91 (k 5 9 0x1231d45409e934db052356ca52529a85f246462c54a4ed658ac248a94a3f8c12131549a4727) (br 99 (k 6 11 0x2842526f21ca158a94c10a556a6c589365a9ec42447c74a144d62a314a4650929676524951d63a2965a2472729542ab) (br 85 (k 5 11 0x24e33a6c8729224cb5aba44a512958b845895b0920e2b8b143cec8e936529832d14a8c9c2a1) (br 100 (k 3 5 0x29562772d457) (br 74 (k 0 0 0x0) (br 86 (k 2 2 0x202b1) (k 6 15 0x3ba4c6b1fc8f1420d297ab6770ee5089eeecb88ea2a77b388aa0277ab84990ecb901ab9dc8f1bac41bc2f8ca4491e875891c5a8a12d50f4715c3f48758a8ea9)))))))
(br 86
(br 112 (k 5 10 0x14a9324652a8cb526c49a5a50912ab14d4fc6d49a0e4094a5ab4c84a0a9ea5ab1) (k 7 15 0x24e44d2763c044ed8e268d228cb78f927092a423ec78492389c6452b4c1b4e2308935089731ca144882d647920ac88f2294ab50ce57911319808a11850748d52113a6a7b39415255887f43c407724d523c0b3a1e4ab1891548c7e4149a25ca548cb631cab34d5c92a2a8ca033b1559ca0a8cc7e12cd20244e32b5))
(br 80
(k 7 15 0xc710536d36c10c72d602a51692956a0899c94a208caa726d8313024d4f3925c9b36d82cd2a49394a49d1f23f4d4159a49e4ab126a8aa0a22b273361a2931323e4a43525416c24950d416b2a8b2443946304f29f883aad231573f5ac20d4e4992e4d9b6c113f41d2355b1d9a47844a46b531c5398ec189c64828594644ba8d6a2d5a64d95255a1ae1)
(br 74
(k 6 12 0x11d4349c8931a51f4ee4a2c4d3a4c242ad925b90319055a9d8e25d5b5bc04e114a25a8f90a899ec3f14a9698c70a0238419cb71326e328384059a7096d1293538a9a4ca75b8a744ca52c58ec1)
(br 71
(k 5 10 0x52a4c4d4b54eb51923490aab1254259238a02b1086b847d244a55389b55b042154ec7)
(br 68
(br 83 (br 100 (k 5 7 0x11f4ed295548ea2652d24a4c3489826d268fb059b19) (br 90 (k 4 7 0xb121ac112947e269394b0120319) (br 99 (k 3 5 0x4244295701464c1) (br 85 (k 1 1 0x93) (k 6 15 0x4953923e92c04334911f5261188ca4d2d318e61c2acc4c7d2445f45827a4c9fa0e632653605d66a4c7526481418832151f2383ea4c831cc9b4b96b51c8132b048d))))) (k 5 9 0x294a90a533a0e43a4c8508524d8264aac64a8c5594a84946c7))
(br 65 (k 6 12 0x8394aa770a02b52accd052c7c808f63a9562e94a8504f89a3247d3f6ac9fccd3683a4d4e6db042954eb7) (br 62 (k 6 11 0x64ad4b716e2dd26c10a5648a5334b78088090ac74c89b22c1649b5a8cd8ca0e932331f1138ca52856089741ca523e42a5ec134cab335c2a7) (k 7 14 0x44ca4aa2c94a4e142453826a7a8aa6c650935398f136084093246a9cd3274a3335c3190934a5822922ca4d9214ecd8c832a9dc30d156518a5304935b98e47c935a8c1122709326096c5b91360a1460a4d4f0116a50d3324d6e2958e424e14b45a93a2d5524c90e70c6470c34428b749c054e710a770992668a728c91424a5638a95b853ad4d3334b78089741c949c2a716e53c056277))))))))))
(br 88
(br 99
(br 85
(k 5 9 0x123142808a1135016894ecd2451d0919125f65d7f29d4309)
(br 109
(k 6 11 0x56d4e4a91e569dc64a02a4ae6851214a5135c94a93a3a2e50166cb42f8e68e83f89a4f1f095a3e7384a4e5355f2659a2432341d7224e7ea134d1d54aa1)
(br 61
(br 83 (k 4 7 0x16c774cc1450147d2d2d9cc426b68087aa3) (br 104 (k 5 11 0x1014ec43e5a1faae9d8b68f8ef1d23eab8a39d8ef09146468774c93acd) (k 6 15 0xbf0709997c97348ff2b14c4857266a129ea4a8099442a3e6b0cd96ade809c4ad8a67713e488408d211ae21389e35a8c7f21c9f5ca244ee12192238a62f9cc84c8d335ca542da3e8f)))
(br 57 (k 7 14 0x10a3d1dd7111e690d34947c4795a44d429d9bc9690aafa928f8a53b91e8727c5ca3a66a2693a02474cd44c870543791a2317266a4e898fe5a2248f254c53488f09c5f0fc3312a3491e6f2fe35a1d42246873b83f51c1ad2e52a1c638fa2cb5) (br 53 (k 5 7 0x18c5321c12e6f21eae8fc4c8491f8983d9d9154ed07378972856e2453ea3) (br 49 (k 6 14 0x1070972347a21ca6609348f8aa3054a4790e5b1122f91e60a144fa7a47912629a428643c7480a7f1396887475134282fac643ae4912950944ca7a483f213478f8ad29c3b93f71172628be699da8cb5) (br 45 (k 6 13 0x11f17c7743b66bb93d1452d93c8d3b087ada96272c8af62ea466f0fc87aba3f131399daee9184e1f93e198a689d0c55d7f89a7628452a2489ab42323c879dd0e1c4772856e4ed3ea3) (br 37 (k 5 9 0x284876cc6694947e128e896b44ad93c8c21cee434eca483bce57b11d23ab83f21e3f13) (k 7 15 0x12b1dd0e5f11c12a3fd5d673793e8fc4c44cde1f90e330508abc8c66058464597c509dd0e25a42a92509a53b11e4750a9d8f4de4fa8c438be143919bc9f898ec1bc2f9a51623c890cc1bcbea350856d7757e468710e52ab6a31fcee2e4a321c7e08ea1e467711c3b942a35b90c48d13508711a54759d2e2849721d3e5b85097c3aa0a94c4c425135090aa48cd4756751e5a3351d8fa1c5c942b727d4653)))))))))
(br 92
(br 102
(br 128 (k 5 10 0x11f4cd130b754e7299a1f2b49c195550d23d2869b2129a2bd2e44c94a6a7e288412bd2e4cd132d) (br 132 (k 5 9 0x4b94e29d0e93abc4d14e5b95ea18b7b7a1443a4e53a8428adf1f) (br 104 (k 4 9 0x90a8d272dcad2ac9b2745055e968d315) (k 7 15 0x8fa4620eaf226a147e4aa691f2d32596ce53f12d24a69266af20ec2a4aa19cc5426c892648b578969a51f2844ec5b47cc63da8c9b2bc57aad2e564a1214af47c5595e4dcb43b438af214a147c2e9132d0c7435384dabd2d4ed1f5ba4f21))))
(br 100
(k 6 9 0x92cec8547c929fa908af47e3b074a43fa3a579428fa9c4a51d8a93b2851f6ea46b72524d5253f51d4a6b327)
(br 104
(k 7 15 0x4281f95b2d43a3e1021fa8e871bd779da8c51e5a295479da7c968879daac358462391eaf02d8d242b124087e87518695583b23d5f570dd23a4ac8c53458872154a22caf3d93e2463d9ba6b17c4394d460d2a347caf4dadc1bc871955e5b827e4699abd5669c9c474fd4851f2154609f459466f57893cb48acec4b64228e3a7eabd5627490a8da707)
(br 85
(k 0 0 0x0)
(br 71
(k 0 0 0x0)
(br 109 (k 5 8 0xd250a2c852448a8f61128b18c6b5385f5195ed3) (br 110 (k 5 7 0x12d5251f1a450a3f211218f8a72dd1f2d88749c47d2f2134942d3) (br 105 (br 91 (k 5 10 0x1092561daa645a5d7756c21ca190a12a514257a5a9cc542e8ca7b) (br 83 (k 5 12 0x44902489cc9717c8b0ca569ac5090235a1c3322a8392e3f13f295152d89a63) (br 87 (k 3 5 0xd6971ed270d687) (br 147 (k 0 0 0x0) (k 7 15 0x2fcb4d21a67651c278f9774287094c855083c8d24295a8b1cc7f082958a64b51f5dcbe631f84d1a4bba14de47c2694242d84458bc6b27e533da5c1352e3729e70c1c4287e2f869214a14b89711d161189d0a12152f8b1cca6215291ccd687))))) (k 7 13 0x7ea26a116c4ed2721cb63484d3f51350a2c912ae9387ea2e0eaf0b19ece6a1a6689a9c1a4a6257233dadc838974cd6e8f94e1cd135791f2bd229b115534da1e8ba2255938444c4e5a48529425fa2134711f31a564fa5e3aa3)))))))))
(br 71
(k 7 13 0x53c950125496a3e89ab489b745391d44d2729d124a90749cab5092744dbac90ab53aaa928e28092a6e8ee50ad4871365856f54eae2bd564f91da381c4958eab2af27ca5105579464fb860e26c7f25449aae4ed1)
(br 85
(k 7 15 0x9289a80ab4268b280a9c4045f4393524d4e4860ea10a1349524cb7428ccd34856a76669372d136931c284a8423abd0e0dcaf21c5311c49d849195b29939232753b49c579ba126af4ac744852a56942e1142cd83b4426d0e8392993ad424d36689124295e49d42092931754ec924a5792649c978093b24ccd6e90a24e669c2932154e26c9ca52e13355ac1)
(br 78
(k 6 10 0x12558542569bacd2d5290b7509ba27d2ac919a5282f8e67741c87519364bc6f2548749c8ec1d5e0eea52bd3ed1)
(br 148
(br 104 (br 91 (k 4 7 0x2bd2756452c75090ec65) (br 147 (k 4 7 0x2d4a91fc8b47c45926af15e9b) (k 6 15 0x1c2a306ea268eced9d4b54951a1c8b14a438e1296929f14639a6c8fe5caf1c28494a046408e6a31ac3b439164d83b2b6979dd5f77))) (br 100 (k 4 7 0x29c8915e4d89b9394e5bb145ba4e89a3edd) (br 105 (k 5 9 0x14e2464e49ca789a3a25d1584b14dd2b46e95eb7) (br 91 (k 5 9 0x13652c0493b7453c814b51f4d94f1272f5793360c6dd8d2393a12c5) (k 7 15 0xa51954f014944b90e226918e72721c97a48471dc49a1c97a3e10eee975789da5b591378f5ac235369ea4c475334552624cba654d493a268153848cca16a1d771138fa5aa4a5c49a6aa725a8e86d4554e4951b1429c476092e4da3e0de16ced2d12546ad12d4da4e8994add12d47d8adb)))))
(br 50
(k 7 15 0x28d123c95264b346491254abc3351d44a1c54a445b89311d5e538c6242c530466c05094d91d4244729da62134d1d5b607b1b58a449ba272935ad476699260a9c43d4726cdd5395e4f96a60853b35a6970d149adea1c1c29cdd2d4234992e4f89311da229c2369a1ce753)
(br 169 (br 36 (k 6 13 0x66c1c80a12a72128087e3aadc69a1c0f228942cd3742449318d9a4fb4cb527e8f93f57b0457b254e23aa7abd4947d3b15ecd838a714c4988ed134d0e73) (br 29 (k 6 9 0x25caf142568eab729c538c6870d34b88e57857b149fabe4fb04bba8ecd3254e24c972bc49b450e73) (br 22 (k 6 14 0x1014d90e4894a8ea12b712d299269f1426892a2390eaf34c84a9c27e0e254ad404a1374b5132c534d093254e29cdd27cb514e299366eb34d34b8a714d0e73) (br 15 (k 6 14 0x5a992890bc9b2b52622cf63253ea707b2854e5793e69a5c27ca24eeb2b7c1c34cb5539a2871a22bd365095a44cd3325014254e81) (br 8 (k 6 10 0x874dadc29a7ca714e9318c4495a53b4c14ceaafb6c325364f89711d5e16a2658264a4c44d2696a3e6327d4e334d114d0e73) (br 64 (k 6 12 0x21c629a22390eaf0299d5330cc66a66874d84da1d263dadcafb6c629424495ad31825a96e699923262680a12a7) (k 7 15 0x132931eca1668cd3c9ba15e17d26cd18c9f6996a266932953f59c4765aa4d1c9fc7d822be9fced49284af64a9c0bc3791d5e6991d5385329cd14fc1c2397751cb5539ba6d93e0f6a72bc53669a697026b34dd34cb5538a687))))))) (k 7 14 0x224a72b50518249d1d2458a09726dba6295a92a2441542aa98a56ce59b2127249542285ba62b244947162a2a53a0a569ba47593412daac84491a83ce63a227398aa0ad1054a729b2b59a26b39225a2539392a58b01)))))))))
(br 112
(br 98
(br 83 (br 131 (k 6 10 0x99d149d2e4a29732524f0d146498e693c743191f398ae3289994757214af32e1a2e69318d5350ca3a297321) (br 96 (k 5 9 0x14756426e26398af418c6811069f0972068a26692ac2732b6a6464ad86838cf4794ce5293) (br 75 (k 5 8 0x15951cdb0c6810c651a3436c7315e8a4091351d19475258691f43e5293) (k 7 15 0x1614944123f191dc1cd434cd138c873328ee36d4721d369e89d266899ac648fc66954389935d126398c689a04f60cb7f0bd472a699a267b1382d4f66b57490a05472b46b3f0856c5758c8ee32a7a146db27c7754c42ac2baa02db8ca66cfcf6511363bac29e8931424cd157121b5b13a950a36d93daccbcf74d)))) (br 87 (k 7 12 0x234811467b1238f8939f88610ca324d1247cf62a645ddd5b4fc7bcba1c5cd434bce69189f4194f3348747d26970f6999362a68725d0621cb9518834349d1461d95c1da1d27570834cc99a4e9a24d824a52d475099183353d427269332d639fc9cb7ac2329025c8a99cca2dbcc928a812e642267214f451cad2748e1a193214f63a1ccaa89210d4d0d2e64b07) (k 7 12 0x9493ab522424d2e9f8394fd1283849e967b41c9b5aa7c26c96a7612a2620ab53ec110e37a0e4ed072853e4bae44fa1a9493a2ee2c9367323294a029d5a94759c9f41ccf9072268e871424fa5d72a31324f84ec1d23113175263789320d0e46a5c4ea7d5a27451d0e4bae54612e4fab582cb)))
(br 96
(br 83 (br 73 (br 148 (k 4 7 0x5487d279133d69427e2c79) (br 134 (k 5 12 0xa8a928c949596eec5a8b21267132925487d4495a8ca8f2d226a3a671d49441d92558f327) (br 85 (k 3 5 0x4941ce329cab489) (k 6 15 0x2249ea4a732b64287a725252599873968738ea0b534645684f96a0fc648914497324e7451611e64a5148f6963281)))) (k 7 13 0x1573f25a9ea0aa54a44094a4593f49c4094b1f4bc8b3d88b2b827b2c99a15564f9cc4bd270fe5aa48b6204a58f835a5e811eca557a0c1ac7323e9b22c834088fd4d3f26c7b4c90d4154a27e93cb53b0b611b2d3f132521068127ca510d4154a4f96e5a4fd2d43c336c6bd8b639d84170b61682f771224491eab9659663)) (br 77 (k 6 15 0x4b54947c4a50d23d2651cd615a9355912670934b51f224cf970cf87093559137755caf2762669f8e6af2153b4486b308fe157214ed330b2abd4990c351d495268fc1c97) (br 101 (k 7 15 0x47d445595b3d24f2908327e0e3392e89091225565695e5288905c6f2153e391b62791e3190c398f64195e479345592e4a93e5695e5295c43d2e4f87d3351d2b53d4b52913f1941512610912648d4a497558ab2055a18d134f8a92ad1e7f1254a55e27d72529d44291a478fa4486720c6f5692a4b8894c93e255520a683c34952b54a93) (k 6 11 0x12d095a0ada934ec4f89392e39a523b24e8f4989727cd6af1075792eb9093ad85224d0692842c852f06b909a435abd72ab))))
(br 102
(br 100 (k 5 10 0x24f3f29542ab36cd310d4267e83956a722441912928d61cc83c3450a754e23255c1d36af) (br 86 (br 85 (k 4 7 0x1010c33f56ca524f23119659255086942c1c97) (br 78 (k 4 5 0xde40a244c8fe87a5d07) (br 134 (k 6 11 0x2244fd12494a94ba4693152691266f12e83a46db0935794e4da6444a0e91a04185323fa0229ca3585015e512a5) (br 64 (k 4 6 0x26c9ca5a2253992a034527284a4b61) (k 6 15 0x24683c6449164692a4448932bca3348de484a1504d14e53d4b519425324f44ca0b2d4e4894250152919405091bc80a12a5be94541c8ca1299b78891bc99296c273))))) (k 7 14 0x83a84572328ea74610c6832544850749e7e3189e6b0ba52926a709d1526b65a4a49d1d48519494d13b849a948d4189d54c2b6a52661a408ca4eb45121d48927426556a9b452a1254093255c1c974d8811024c94b0d24b532ad010d1248d1999469d508a114ab09cc27e9341c974a9424c8592654b0d1b652a754eaf)))
(br 100
(br 92
(k 6 11 0x474551123fa049f8ab9194b4759c486cabcaa2495194750d4492152cdb308579430d1f4ea4353b071166993e578ea4ec9c8e93f41d5e1f4518f942a7)
(br 90
(k 5 9 0x93579465593ed123a8ca7e36a4695157252522ac9d8394a9b)
(br 84
(k 6 11 0xd10954990651a9ca2a8249e1249e0a28b274cd414ae1a434d194cfc8f8ab2064a4f4953463a829274ad1d86c1c93a8e226434cd26559b64946da855e51c8c3e8b26892aa5)
(br 83
(k 6 11 0x12f47c1654b47d122f8a35b11a4e88d5086a28c73448a33f126bb87f0712b4850586942a504494aa1398c641926ab)
(br 82 (k 4 6 0x32c9526c852844490568942af) (br 81 (k 5 9 0x12a4191f0727e83a842748f2ac9327e0e238772ae8f32caeaf) (br 80 (k 4 6 0x49c6741c41c89829276d8d6af) (br 77 (k 4 5 0x41c838f66712123f05838eeaf) (br 87 (br 131 (k 3 5 0x2ac9d52d3d2ee8f) (br 147 (k 2 2 0x34525) (k 5 15 0x1024190a449164693e4e8d31cd1e1474e7727f970ef8711c67))) (k 4 7 0x3fa4d3b0952760e9189d9f84e95d12cb))))))))))
(br 90
(br 75 (k 0 0 0x0) (k 6 15 0x1ed4d24b071458ca524fa9a11949a3ca383ab44093aa72944f89f26ea613f49e0e52936934ec4d9a44dabd5647491c653a2cf3f535272952394b4496a7657a3e41ca529da6b90b928e0e3d94adb))
(br 104
(k 7 15 0x2529320e4ca747f27c1ed07358a541d264482267e27a1c4715c9f20e6b5186721c9f4e87b24f073faac49d0755aa428e991ed671124ea1d07519074f835a1c5749c41cfe54b2c3f9126955936b90de48d2f47d0e14641a1d7b1124e9deae63d7b4fc9f938752249d8392347c4ed5c15b3f54c4f22d0f772472721a3a93b075c926af)
(br 77 (k 0 0 0x0) (br 109 (k 6 13 0x4b452a9c4394eaf12a4b92725ca75085192242a042bca3a29127354c4c8d28cc3429d2e91ca444a529d569232bc8f54844a0ea324eaf23d72cb) (br 101 (br 92 (k 7 12 0x2a41be0e18c4f4384398caea3091a1d279faf6a9abca990e938a3a3a3c0767f1ac4ca249db3b46c78559fc89276a610e3d9566b2249d9fa5c4ba8e8396749d0751ca5b0883a4f5924e83a04a551f465353f295070b8de9f) (br 86 (br 145 (k 5 8 0x8693a94929d19dc274ef8f27a26a5230897544a14e9133f12e5792753) (br 131 (k 5 12 0x143334ec4ee8ab7aa699c94fd4150d15e99a9f2127292a7a4e8991a4a986c9c9faa71f) (k 7 15 0x93c25475e4508a296d65390af28d025593a585795af5e2189493a7714e42a7d53ad93b2cf4d54d1fc9855a9d8355f0a8909d3baa64a55d4357b59d5310c51a6ddcb2886268c24e881274ab53c9944cfc436d60abb389c49a7c77adb260abb392a5489c4392ad1aa63b28e9f13a77c28558776763d531deee2c689d9c4e8cf3b08990a3e94d44a19fa5c272849ce8a47d33a992149d5644ca3949292661aa5))) (k 7 13 0x83a467f244b3a7491a7f2f27a4a89f8291f97abca321a4a8814a5128093a2842ba0e8921a44a7556a50fd4087350cd3529462049311220a0ea555a9c27cd62e8a14060a4a92305c519269712e672669f8bbccd7b63d3f27c6320e4e91c1d56a9))) (k 6 9 0x4ba1c8f1123593aaf11241c894385b31a9c2849d838da25a86a0512750af224a31ad027b0f68391d4852e11c6b518972254e9921a9ca524ba42a5))))))))))
(br 109
(br 96
(br 87 (k 6 13 0x8f24cad2e4137131cd1235a4649c9c3704f9ac759391c49a4667086918b55bd774bce649a5c508eaa9a46b7) (br 91 (k 5 9 0x22d32489524fae452a54628d220d738f9052643f1a45347cd69b14a29572a1) (k 7 14 0x2951d24e50ae42164f130fe17e525c8931b89e3784989d3e47c96a3f272392915b0d1948f3383990649a651d4146383a6c8e8a14da5c9394254913568828c6af93294a4c831d54a5c883ae46f4f86725d1ecb0894c8ea948c592a4dac67f1d54a29505325674a456ace4daae9f8fe47c7e2627c4a62699a6e4e0f2a4a7cb52963ac7)))
(br 92
(br 148
(k 6 12 0x49cb723c9b31cc913a2b6b64059b5be9a9fa471f23e692322b49b4658e49da72d0c93591d29712534ab4924e5396e4fd2764abc13a89a2453464ad638ae578b1a469f20c39abe4ecb)
(br 100
(k 6 11 0x119434284cb2be1ab68a76693b5f09b8fabe2750a6598c428fa2e9194559a495154e8af5951932e1a750852bd9a84a2a2bccb8693a99)
(br 82 (k 6 13 0x5395b2d90921a487f27682146a1a265b56602849014551d525092884094f210734d8a689c050950840c851d5ab1c29c6928cad9094d47612d3) (br 142 (k 6 11 0x4e52113951d0e408c7319193aa432310e4f93969d021968154485244ea196815ce43071213ac544b541145499c8811d6434d) (br 154 (br 52 (k 3 5 0x4646695b2149501) (br 46 (k 3 3 0x4048ca0299) (br 40 (k 4 7 0x122cd3ac65094944ad4fa695a2fa7f01) (k 6 15 0x1514044269a91a0f7124a8ca03590428ea62aaacd1f4ad90a9228acd1f4ad8ca124fe02990ea4b44cb354d90aa2a0a2aa4a4a8492d534ad808e440712ac9214651529a2fc053245)))) (br 160 (k 7 14 0xa329c91a0e8aa1dc51074fd1543df45bd2d90a2aa19438494558d0953c5f80d346595f5f22a4b5154348ab34ad276ca1fd013149dca9214b51542484c069a9914321e9aaf89d233014c9144051549d09a690d2294dbe896c05194c9444269a47ccb2bee2af896c8d074c97443abe3149d4053269) (k 6 11 0x2b6436551483aa291cb444c3496c554921a96a2b394045656f50cb7a87732b64296a2a0f72d8089cd5569286134d)))))))
(br 100 (br 98 (k 4 7 0x12341c4da2a83a9ca31cc4da3ab5) (br 90 (k 5 11 0x48abc7f20ca322636a7e93a3a48a0ea72949fa0e52a6c95) (br 84 (k 4 8 0x82a3294cfc9fa532748c66c1ca5) (k 7 15 0x18d1328c899471f28443525226ae33923938a5afeaba4e8faee8924f151298ccfc4161a4ea954e14abfaee2267e69d778fa9c671dd1e1d5052b69194a771134486b9f94aa721a4ec9d4229d271dc93c5536af)))) (br 132 (k 5 8 0x9394e254a152b2c9b050a04a71469d57b34508a128d4ec704ea654e5091212e91acb29548e6c5) (k 7 14 0x434b726cc73145196e578e6cd11326d5a5790d13589b1d6a5b8b569889112af31ca7669414d453c4c9113246b358a4145babc4c98e46b3632a14a48e96e6595e6691e314a52bcb534cb794aa412e4328c73578130cc431cca6aee9fab62612eaf5490d1124a9368114aad2a59a698205365494ecd5b82b294ac63ca255a53a945692d4ceae112ad8f99b136384bab4a911a3ab358b01)))))
(br 100
(br 85
(br 87 (k 6 12 0x9e6b2252523c0ccd6b932c2fa469d92b8e875474a35c8b966c1c13e9b23ccb14666ae60e472a61fa7e4f99c90a5e22e0a668cd4e8979cc834489b33527271535089589e6b5c936b7) (br 101 (k 6 13 0x4cc9320d2312b631a2828b59092a14f210cc4f1ac954894618c4f39c7418ef6c78a7b3aa651e7ea5123938ce05e731fd1924d4f09097d1cae484951d60e4be4eb9) (br 80 (k 7 12 0x8321255050a3154a99f93968892a4edd4fd237e91f091278289e8490935a6c4849e359075192ab908b224aa5153952453c260a1d48b2452aa50c741e469794f595730c79ca1e90e049a9388c9372e31c6749c93a4c3d906a79f84553d90a72849fc41a9d4acd) (br 66 (k 7 15 0x66a0a94a42dd1ba9eada4d1bb49164335ba4967a7d11da4a4b190ddab89b2969292a328303ca7c3cb1d3652a2449d63425368f126424936e93a44a541d46b90835c8702a8861a0835c846241c751fd3b2dd221fc5b9ad02b9) (k 7 13 0x60a4a58d371d04da24ba27a5e3c93a4ac9c4f50f49cfd8eb442de42b8aa2a08d6b91ba8c890a0b4946525375121e4a54a85ba6c3aa548e9faaca4289688b75ccec424cd2d4a55390629d124792a2444a946a512a479070968840889609a2c789c489ba449824f0e633a0e9398ca4aaea3a0e93cfd3693)))))
(br 148
(br 99 (k 5 10 0x7317d674fc5b94aa350d130a344d4e5b9dc28c9d5c94a60a1458cc68996e918b726d85295471f) (br 91 (k 5 9 0x1272e4a7121a7ace93a0b152769388549d362154947d72dd2126e9728fc8c4d9bac1) (br 147 (k 6 9 0x765c936a710a8f99626cc549891c851357954869ba51626304dd978f2811593ca5f5d21a22aaf1fcb5689bb05) (br 179 (k 5 9 0x9f32c4cd3f4be7621a89a4e920fc52a4e3e29596a70dd4fd525a94a77) (br 83 (br 203 (k 4 7 0x22a52abc4bd5f8125ecb4fd0f) (br 195 (k 5 10 0x4f5194aebf3b4fd0f2769fa1e77106898f649946979454253b9fabc529ba60a7f1f) (k 6 15 0x13390a5e89a0a4989332cf251d7cc993d44ea6b1953a5af69988b5ee5f775fc529ba6096b56d7bbb96b52faee3ac71f232464dd9dac6ac94a849733f1270f23e3ba7a8ca56424b99fa1fb7))) (k 4 7 0x4bd964795d1ac8162936af1466e936a5))))))
(br 157
(br 99 (k 7 12 0x14f1313a2791f5394a29d823056a630951c52547d6a47d721dd5316c449cd4e7b0d2428a739a269f0e6538294b6a7318a727e2660a2c0fd120a2890fc9e3793e27d3a3a8ac9ec3da867747ca15394aa3286344d391d47eca6689a4fb755b1d546b7) (br 92 (k 6 13 0x59d59334408be4593635913116aca8cf6146119ec3b50c7e1ba9f96cc64fa9c53b06999a7271591fb4351a9626d2a66c1ca992113b81554d18a8a793ea354d3310dbab7) (br 78 (k 6 11 0xee93a0e49abca3294134cb31a266991334ca357a9c539261cd365191357b14a89a252ad42862a335bab7) (br 64 (br 169 (k 4 7 0xb093644a56a719a69add07) (br 183 (k 2 3 0x60a2ab7) (k 7 15 0x4fcdd3046e9075798a5b92560d84579466096a732128c8dd20eaf2326eb0460adcc5b0a2bc3089336b62dca96e8cd83a2bb52128c88b27d5749d072a4dd314b7306c3a70cdad8cd839828ae6462a322255537519344c5b0e2c9f9ba6088955525344dd2dcc1316c37d))) (k 7 13 0x2be48533bbace9fa9c8a96a7ea4a95c1c3f4abc4eb624eaf2a4b59f8a92dc896e818d4f13608dd1ecb5294465252854e65b044fd2f53a4eaf39854b74b72d44754eaba8e9396ec12945a29cd31092954e1ba8e93a4c8b0932954e93abcb71d9133f490a333f374c12949345)))))
(br 130
(br 99 (k 3 6 0x8f942a7294c123eb5) (k 7 15 0x32c9b21a83a8c52a2a43553688d111f0e1ac9d2ae8929515509363389b27c330fc931a31d3360e424d193abc435279fad26ea0e0e248cf4a494a83a2aa11459091347507a4c34267454367e8ac655ea70a8ace89436929e96f8c92768ad49e82f357604a15399739869ba334cb8cb043753a2be1ab7))
(br 76
(br 132 (k 6 11 0xdd464950a7456324d9455bd5350abc375152754ec50af23ccb2b9364f92b26e4e146a126caf53ae45c9454f5ba4ea2ab71425b8a7294eec7) (br 140 (k 6 12 0x4fcc15396f450fa16eaf32e1a32c8559d2f4eae42bd7386a3e4e98e4a8af2157231d42cd0cd276ae33ace3349d5397263c4c5453391a0f1d) (br 144 (k 7 13 0x8ea6c629a2910a732c9f609466296b1303ac354e65829e2647c3486cf4fd5095b68abc2848126d5e15f0d205825bb345b8fa334fd5093f13faba4e8393e5bd6c5bcbd5e5bc7d8f996b9126254d12e4aaa5) (k 7 11 0x1492269394b3909156551a298f3d504514953069216ed10ff5130672306831d0cda993a56d13254cd5c8a11dd8f1514793a2a918a5979154bd2b9c9398e92f5851d23b39ac91d2dda219b234e52f15f2b476830d))))
(br 58
(br 175 (k 6 14 0xd323cc71528516a4d9469314e5193663a84539425c90a4d98f730a1c85334bd252132b5cd4e26c8e12d5d2046f5ccee1dcce28a5cc845c9744fe4284c4ccd93abc48e1268a7244dfa869092e632cb) (br 193 (k 6 12 0x2d48f344dd314b7182529528514f731064793663946a119a8987716e8b5ed53ab8b715c67a792b9392753ccd83abc23cb931ca3909457e863c8e128cc7c5ed535794a84972cb) (br 211 (k 6 10 0x21a8cd8491344c115e9391966d0431d452a965c48c72dee635c845167286a6a92a2a2bcb949ccd9085ca7b13172cd8c85ccfd691b45cc8d153761371) (br 220 (k 6 11 0x15954491584d130450d45b9b12434c72e4aa44ccd5dd09514d72109b41e4a86a2a6689e93662c9ccd2e642688cd8c9694fd153761371) (br 184 (br 132 (k 3 4 0x62abc40aa4b9) (k 6 15 0x26aa8a7b774bc670fc9341cb7242a0a724355f271fa869374505729c9fa2b275798e60945305531307d9aa8a928ba4e907284cb869bab91264355ecd)) (k 6 13 0x5649aa3361232911ba8cd442e48cc254547d464aa4e3c91966d044ab44c1172638c7aba3e5dc931bcb7b985961aa28e655c484fd5e5ac34732ca8fae6b931c7e2e57723f1353d09514d721))))))
(br 49
(br 184 (k 4 7 0x31492a3e65ae4919ba83aa43354ec1172b5) (br 202 (k 5 11 0xc71071deaebfa9e93d245ca145ac7c83b2c608b5314ee304a94287944ccd28d26484a344d975f) (br 211 (k 5 9 0x19a771468519a51a4c92a1ecb0b92d4a9519a641d0f5393e29d9783) (k 7 14 0x31cd318ea30c7ab9dc136c749cd35c95260a14539460fca32d58f1f14e4fa0ecb0fe628a92d4c53b84d9a6b92a4c14285394a849529513f4cc9553c4c7934c608ca69b34a34993949d2324e84973512125cc9493c3d975f077aba4e878d327d0a2463f15c6f5de3e14f5743d076589d314629dc5393a5492a3c99a6994693172549828522693b2ebfb9))))
(br 175 (br 22 (k 6 11 0x27cc728caf314a719a314aaae8cba395c2bd3e52aba4092c89a125299a57a4c6289b44ccd2be1a39ade37453b068a41ca75c98e3f) (br 13 (k 5 7 0x1a69f20eaba8cc7196a724e1467b12ca553abc2a53e5195e26cb95398e3f) (br 31 (k 6 15 0xaf30448d526096a578c12d4af0fd141175759573a2924538d2578ec102a755d5e5a95d6f15e7311d539464d8c13462628d9a08f270ae518ba4693f4ac3b3da9d5f0d0cb4f9a65195e53ae45a94ec7) (k 6 12 0x24429d9aa929432d4ec114a48ad427d4265ae44852f174cd9388e1b8ce3b8399467b09c5709e66a4ca553abc5090ac7)))) (k 5 8 0x12154460953132a629e2693a8aaf2929ca1a8cae44492a6e972cd095344b99fa4632d216ea2b09)))))))))
(br 85
(br 99
(br 132 (k 6 13 0x3745f0a79d8a354c4d676bbac743ab95f919239f9438786348e4ecb09b29d4a0fea54d48d4149d6887f4910e4ab76c88a59ea0a9092b496a64949ac8453a18895185f65e46a1) (br 142 (br 104 (k 6 9 0x375414a51912149d0f3f5123fd2456521448ff2d0ea21cfe48d434f5074493350d271cccd21cd6cb) (k 4 15 0x34a5265ac286a7a5293653866278d63ca0ac1)) (br 102 (k 5 9 0x1ac39a9c1ac7590a0a8689c9fe5ad108d5085f26ca7275331924a9392d52a0b01) (k 7 15 0x95c052920ac110f4fe429ca5260a32294fd496c60d2c1344a122a90a52a599921a18d130482a8432e4294982a521c86304d1294c62250551cec65a9242942174331e480a554a20ad14a5014853632ed14a4448d701438a4b452908765942a4c072614ea53052911543542a4996d11966e9824a693019986b4152160c42cccc6345293064727))))
(br 101
(br 132 (k 6 11 0x1535ec9f891cfd53aba1c43ddc671214a67e4fa5c0d66313c8727d3fb196364d4956e4648d7bb9c9cb1aa61ce8618d26a7) (br 92 (k 6 14 0x4044d41793923438751860e1fc534ba04892a619a9ac650d4068eb38ad15e4e1467f2260e4ba644e52a5195366ace25d072c28990c742a697b3a4f2910e21cea21d12a5) (br 142 (k 6 12 0x13d4169241d3243493d26b220e9952682d117b09c4ad4c4f6893f391a3290c647a5252891c9d0768c8441d2768a52a913f19) (k 7 14 0xd12252927e4993e99c04435a2549822649fd060258d2394a444bd974350f80843ab3013064241da24852f43d234569e21cb38a60992621ac63b48cb1a4663087256c73f93a94bd8d14050e3394f48d3b8392e20d7b2433f27e4eaf2b293a0a9c84cb12b4d05594e62a92850d6539264236b252a724cb464224f4124296952a524f058083192e9f89e994d429cc627c1632cd))))
(br 104 (br 80 (k 5 8 0x23305294990d63094aaf1224d95e52adc891274d8fa2642741c8d6690557921455055254ac1) (br 87 (k 7 12 0x20a5ad3c334b923e7e45ddd5f4bc999294ad0d5a9592e7214bd724cd9b270d63d88699866519264d44ab34b94392b93d5cc68b252a6a4153b6086b2759a12a439d573070a98ce4390c5f4cc9b0470bd16833a88b49897a4f2b1263d93cd6b7) (br 73 (k 6 15 0x4649905349d2a418be25483438fa488dd4dadc8941c8f1222dd274d9054852f52893a0cad1f59ac103b13d7b18e3a4a64eb5) (k 7 13 0x879fb1d12f94b4e2dd23c5c9d090a32b50e1b8ae4760e9399a6093328d6f3b09b3f8a1df56f35912224b5306935719a2e49b1215c96a5bc7441936cd10727136938fcfe334b5132b92cebe967aba1e83c7439c9cd62523746f26cd2b9305132d)))) (br 92 (k 7 12 0x69214a12829fa8616e69264a5a4839916a72de7655d0f41e5a4a53f23d5e50c8418d3216f331cd9350e522854b2f12210a579426b04b8c741428d2509fc7540829c611d64284a328512735abca14c86365c792332d4ec6906b26abe3acd) (br 90 (k 4 8 0x7d225263495e9b37424d36ad) (br 91 (k 6 11 0x14154521204912a42ce4f35a56a9906435011f52613611a4e854ec935387912120a0aa550890b35bac1) (k 7 15 0x348b2a52644cc6450c2440c0444a924ca029489924f2951429e32949674fe4f050934ccf536132469029ea6cfa0f27d4348f25280a723cab49c93220a86c9d0129cf215b2141482a15289391a15d4a4ca0ea110750a0c7d282908fadd0b29c85d20e3240ab44c8ea4350152a9d9a4349ea427d08524d36890934da3c4b53b90921a4a52dd8eb042326b1350129542294838ce9b25d82af)))))))
(br 91
(br 99
(k 7 14 0x3a8ff2d284968c18fa2c969422e41f9324589e3ba6c4d9aeae0eea3cee1e4a4a7430a128e878864a46709b145c9d49d18a4e88d361372d28477299152b49f2e519404a113e508fac135ccc21c7761d6f23e17d1d770ef2745c8c4258a8094a6e84da646907e584be299d42673b0dd028ea526b27572374b9508814a4854148d2848eb15a2a3)
(br 104 (br 92 (k 7 15 0x14ad31ec76144810fca6215067f2021025490a2ea8cad27c8726e5226e6a0dd51a673b4a4878e8dd22a94c8c1b62a27e466ea8c9b34c42a0d326b14a489365482190b434ccd39d89390c7b17c9b1364fa0cd357a3e75) (br 134 (k 6 10 0x14d4a424d3282a52acabc9b08b26e4e3f946a50993747bac92d8289921c3b9367552b3449d269c8c148d272955f1d) (br 169 (k 5 8 0x96a7284a02cd23b5952c2774f47c659091f1950f29) (k 7 15 0x105405595a47922a7ece509149a7a1e8f84f938b393e95d3d0f36ed1b1ebd93f27d3849a8d2f1094991f3ac17164250f4bede23e7512393a3e930f8af245590faac9232722a6ec74a54245a4bcdd34c8312d41d8d4348c77292d29ca123c8519a63dabd0912d418f651a96525714f4bd1d94849a47299399a65)))) (br 96 (k 7 13 0x349425310d230ea26457a7d8a82852932b94a84cae5ba2e5428309f41a9c2532b15e9f419ac0ccd6244a6173292444d418fa528b91952a1f5ba10b2753a2c234993033b0f227a7b296296f13f3335840a0d4e9b18a3e94e4a9ba8c857c145111699868af13e40a1a9b3765293) (br 102 (k 6 12 0x534ad374a5415022955301264408d28cc84255014095309212908b8a763ac85254348fc250140995485b95c49cd34464f33b8e8518dd4593621276969198f89192e6b57d5532b9) (br 98 (k 6 14 0x8e87125e812465212a97a05611c4a39c821d5e9da3e42a044ed028f9149da3e579d48aa3e9990ae44c91a8ca840a651a5d7247c9757a4e6ec04488914ea0250850a64511d57309) (k 7 15 0x294af40a1b211428ec64285ba4895f0114a2a6530922a6e89dc547b25ca0a1280d3502274ad2042b4d251174489524e9d652375158e845946972424ac54dd4c83fced2d47c312141ca84431343f95a5703b3f984a72754ab9))))))
(br 96 (k 6 13 0x9f26cc71064a9a25691e948a14b9074d95e931026391e4a942752766892a5091348c571bc631cc7b639fc80839605454767a406b2566d2434813c90d254a14c84126c1c9064b8f2ad15e8ec3652a7) (k 7 12 0x28450b2d29044ab59648b4c6591e2841a471264ee4fb2d5f0115e5193608f4487727ceaaf65b4440509224d16592aa9099224a180952204b3a4f2968894b44a769ad41134c92250a9c65936b580a5222650a9e121fc7568946c7))))))))))
  · exact (br 143
(br 91
(br 92 (k 7 14 0x7d34c4ece1306826492d504e1a494d2cd2384941515498c8a3ada6695b7b17e68d26627f1234ba06519030fa2aa5c95a06a3618999fd1b296aba5d964ad8f59d7b40da693296938c38d8a3245a6a712e5156660a9a9193349e624662b0112e4da06256cd40d5d2b52d3f5a6b1) (br 132 (k 7 15 0x29a51d242469b4119a2e93a46848a744d90254bf4648da5d2352a254b1268912c97b3116d33491989f42749329d2214f31455622cc9748dc2ad0712b4cd548b370c642b662525262b55d589764c62ad1) (br 100 (k 5 9 0x45427587191451f4c38cc9c4889b30c919e8a8c9d333e9334553a5169b312568c8facd) (br 84 (k 6 11 0xa08aa8aa62c3244b129298ada7e8fd4b5a23f542167414b440ae73156b843f66270942c133430e4e9da8a115b8a56a0a8ac3988cb084592b59b19) (k 7 13 0x282e13344ee8a8ac044c4cd589422c4911424970848976e14c4c3688d1284cd2c4bd3cd24284d0b1240a82c1b69035268a26cc198850c9d31404fa28a9890ac1404ad2d49d618970923093d094f29d214d12d429d3a3ea8441d23b3a0695ab42067ac17081951ac15259b19)))))
(br 99
(br 109 (k 5 11 0x29ca128c98ad444d4e5197a50b642d6625ec241479fa0ea74c9426cc649898689b0498c04ad) (br 97 (k 5 9 0x304a7b645395c6c9825d1829895a15abb68a03230a4a32a72ed2a232952d499454a7599a2c9) (k 7 15 0x20445613475acc9192a09a27d1628c8fa6099331283272444c5022cca36487b32ca12f64ee4e46a32b328c7ea4f13a392709b23566132b3b994689d1ed608cc9d313356747afa1c2124899a89d1d0f532d66485d3250e63084a4e89a638f60d02d09091f49160d924c4c922a83df484976be58c98d4c4db4ca3202a4c4e8e9f2124059a48a2626c9141d3e15a589a30924531404f723)))
(br 111
(br 109 (k 6 10 0x334bf2d43253626c50accc966c641129b9897e27a35a2a44a6cbf8cb042b4792059a4897e60c045e9225f99309) (br 145 (k 5 10 0xa4a32e1424cd44c5e8752c49d24dc24649366a26b30649229dafe1266a26a32c63992689a0ebb) (br 151 (k 5 8 0x2ccbb28c9723298931534b3848fd89a4c599765f9574998ca689328cbf9892e87) (br 157 (br 67 (k 4 6 0x16a5fa4c5fa6c97192bbb1eb1a8ea3) (br 49 (k 3 4 0x17715cc931e93a0e93) (br 43 (k 4 6 0x147109938ad2d4bd2fda693) (k 7 15 0xb52f48116651dac51b243f16693923472cea4aa617f13b46a9966a761c7741c4cd6727d3809d4fa761d672fc7f1dd0725c3fc79071a73f59cb3a3a4ca383f54e3b8ce4ba4e3f9a65f89c304c953a4e5f9a63f51d264b)))) (k 7 14 0x49d76732d63da8d032124b854a9284993a706489f4fb753aae1933153d45839492622cd492a67e96b84911499fa5acd0ea5267ea0c245fd759f89e5f96669c9e8ec189729d0727e968b398a9e8498393d1ed693)))))
(br 131
(br 109 (k 5 9 0x28298b86b318d831cc5ed365c99a2828ca62bdacd83939fc98922549926c97ed3) (br 105 (k 5 9 0x99b8470d14c92a264a8f311935f49cbba9e49cbc70a4e7b) (k 7 15 0x1c266a3693a5c25d72649525ea7c51d26276931fcb78ff234bccd99aae13e51d273f4b8afb84cd8d864ced6b93afc99a5e49c9746d263359641a9c12697a599a8da4e3349746d275facca394749ad697a469399abb)))
(br 95
(br 109
(k 6 10 0x8751ca70b344ed6658c144ccf272a22631330e4f5719332e4e49eae61d671972739ccc44a2a919830320249cf62992715ca7c991e4c6aed3)
(br 145 (k 6 11 0x19da7119959195467ea3346a9ccc4d996499870313689aec5da0677266ab8ee819776713fb5a9a7ea5e27c935da064fcbbb38a32ec259ecc324c98a5a3f6fd2faba5c4fe9abd87b24d13aba5f47) (br 97 (br 100 (k 2 2 0x10314ea3) (k 7 15 0x12725aa08b9404e16152e59436d4e7e225013456649e628a95346d8357d2f127a0aa697abf6bd98989676bd0880972972368759ca7c79749e9668a8d1465539f92755d1b40ca3b5b1e6f0c2a0a0211309405221b48925cb3709a293)) (br 151 (k 5 11 0x15d5552d2fa29f1e43a8e499934d126970b1324d184a7634d337094789acc70a26c11a731) (br 157 (k 6 11 0x49a2ad30f615c6327d46c9cfc49abf274cc64e24a4a2a24e7b32ca349b1e34d3f49e8f750b3939264fd476b) (br 79 (k 6 11 0x10949afa46d932719240a1d9729a8aa82a4a7b670bbd393d4b63634d1e65947471924091332ca3a3ddc51dc298a2753) (br 163 (k 7 15 0xc9b58bb19b4625accbdac77354d1355c89b2c84866c25011a2609c319324da1cc9b21d4f44cb3a48d346d57afa4c44cd34995c1538d9fcbb59851a273f13d57172bac9d266f11b3993689a4e55d2725d0e7b) (k 3 3 0x55c69a9c97))))))))
(br 75
(k 7 13 0x2e49548c5c90e1bc8324dc293b2ca3865d1c969d8ba49cbb49a46b32445d8f6a726c489835052f237533793f59d874ed2749a46276b8aca9790149ce137df423eee2ba5e464d92e4df6b24e9353b0c399474ed2f32d264ed2f1454c6a66f24d86384ad1667349c9130d3ed3)
(br 71
(br 83 (k 7 12 0x7f0732453e1cca3c9d26d306d59aa6aba265186f4ad6b97840992a38cca392c89d4d3ebb0d32eca33787f28ed62587eaeca3146d932d920dad3214c128d26c32322f986112c32cc6197c84c4da63fb6cb1) (k 6 15 0x51c585135367e81ac62e4e19b8a399c19897870ba64cfd0e424e144c753baecdb26ec3075a3b4c1a6930935d9866f204c9afb062cccba3c9ca1))
(br 67
(br 109 (k 5 11 0x7f28d030c344e4ea5a0651d84bfaf6b5996ab8b9cfc9fe4c7f213875ed5726eabccd4630e4ea7) (k 7 15 0xb9324bd1031cca340992bb8ba25931318631cea697aec51851d1c1934d44a632f5da9c8d9462ed333f8989c2bba3a760468cd53175774712c544b14c576c94f926b30b92a238c6501384a5a3627be837c9d5752cbb28d1b09ed64fcbb28d1b649262246d2cd151468db253ec3))
(br 63 (br 79 (br 105 (k 4 6 0x4732c899c24899c77131978ce8d996a7) (k 7 15 0x28e91a6d371dc7358c8dc9c46e6e5fc2b46e4ec3226938e63192f61a9c2b586a31363bac63994e18e4e49c7729c2b46d2f61acc7b13b49d722cdc240d1b49ca761b2ca38b31ccc344e4e29e6681946db)) (k 6 11 0xc788d89ed61a68db248ddaebe18d5324f672cc4c6d6c7cfcdec351c2cc61a266f63d479f86728d57699579993344d470ee4edb166989822ed1b34d872f)) (br 59 (k 6 11 0xa32b44f90631946b58b5a36bb0ba44a8c7361a9ca10979469f5ad76b30a3aefa7109a3c6ca34f851a36a7618c31ee76d30ce518abb4c69c9d4edb) (br 55 (k 7 12 0x4da7ebb32cdb1234bd766d9a66705ca26671a251cfd7665d1c59992589524a95a46c2b12631a8e675dd762e5b646d87271015ad7d326361828ccfd462628ab0d472cc598ce9f145448cd385135994798cbda6334e127cc36581b4fd05ed651b0c8d9974726219a70b3e7317d13599832f5d93344c33aaed314d57d372fa8db6a7) (br 51 (k 7 12 0x70a7c5a95a5185c9233b17c9b1225566689c9d4edb0939469f6dacc2fab68a8b56d96636d5331a5e1c22eaccc932cbd4fb4c1fa8cae42f8e64dc24988a3b469280c4c4c43344d9b12e8ebe926e10b924d026497d5468ebbc9d3ebb) (br 83 (k 7 13 0x1264f97d2276b32636c309311236b2586a3966a32361faae4f8cb0aca39d88aa4cb31cc6ba38c924e5e0da8aa4c98a2ac961b4ccf936c3a8eab85617248cec334b924676630dac31ec9b29a4d8f69997d4655e4edb0b32f8d6398c65ac3eb2586bb) (k 6 11 0x4d92a59b4c29946bb172cb1924a829a4cc9618d3598399a6239ec399a77f6d99666c471729318d1b0b9a3b2d7730d772714606e5f246631ad6f4fd275d9b737))))))))))))))
(br 131
(br 138
(br 108 (k 4 5 0x1334dd3b464a09429da3327) (br 140 (k 6 12 0x4fc3f8daab8b9346d263cc541524285366ba933d18e9f8c798a933b46c9da922f57d5ca4e5b4b74ed695259b33) (br 104 (k 4 5 0x35c54c9c93a6ea9d4496aa63e8b92a55b31) (br 100 (k 3 4 0x13b544b68a166cc4b9) (k 6 15 0x38d2489122303475959d4ee5a16e9dab491d69654ecadb684f9236d284fa2772d2accb2859a22c8525cd35eae434cbb5caa48d04899a891c4a998836e5b3157572c1)))))
(br 141 (k 6 12 0x16248b453d49ccd3242eccd999ae9ea4f1917e4f966659a6c196e9193d504ad4653a58b84a3aeeb5aa68ca46a789190e4fafcd370870c8e4ed9) (br 140 (br 108 (k 6 9 0xaf926998b331e76918b30e6b1b6c97a8aa0b4c97aed0f27133a2a82b90a2a83274fc8b24f335f85acbc931eda6e1) (br 93 (k 5 9 0x17b2f2dd5f16e98a6cd727e98ac2a0a8a65a92b9292cd) (k 7 15 0x27e7ecc53b26210ea71f64e55d4b4fdc26bcf417c691f4b93349b458c9ade9399abf2cce6262a2a4c4996a42b8527276cd48dbe25e93698b7afc9f19659a9cb71675267666a46df34cfe638b7a4e22d26bf1c29399a91b7c49aee97b4d1226c32499a8a62cd1965bb853b33))) (br 145 (k 6 13 0x5e459266892a4fd49d6219a65ccd925145bccd7331093b5d7624ed758b4413b49d7e4d9669332cb7998b79be5bccd2758b841379ea5a1c61a9b2e64e4ccb349dc2d9) (k 7 15 0x2ee8ea99b3331522ed72153312e582689b32d065ae298aa4991a75970992264a932562344c9505762b33d344c9ad9720b9a0cec5c9932f9994550496a8a3e85ecf54d48951c2ada5450d536aa5654d4b50db082f6c286cb5455c8a12e682db17e649525e982708bf4fea2254a12a4b12f4b9a084cc934aac238afd66585412e59663cec2e4a1a0844ac287244a1a8cbdb327)))))
(br 111
(br 138
(br 152 (br 147 (k 4 10 0x109665593247b1929f28699aeeab192b736d2d) (br 137 (k 4 8 0x4ec935acdb54c53863dad8f54e766dd5d37) (k 6 15 0x55d494b496942cd2925ea442875750551565475396d2f93980a9e57cd153ea65b6933b0c78c8489829b99aa269a873f13e4e56e6d99337))) (br 132 (k 4 6 0x1495056124e9ca4664c649ba368ca92d1) (k 7 15 0x68a83334b53713348c4ed4f50ce489246a8ac29cb06325889d8b7a4ccd1b4de022a29cc6592cd0a0982cd99a469127260a021b73946cab99b238cc4c06d58923495854168a7213d4e5432346cd18c9394de02d728213b9eaa301ac860db57115f5d5335093233583595956119b4112359eae63d463227a4eaca36c659327)))
(br 128
(br 141 (k 6 14 0x2dc4cd147f31c9116e16e43d7d2f54d2624cd2127271272f2dcee42dcc8994760d775acc1aeeab2de4e4656997a6e348b73b9414650b652729793fa7a8a6b92f54e2749) (k 7 12 0x1572a64e6773f514a486da7f5759e773328a9fa732f15abe93b53c9fb865e04aa4c819fcbd4b89a8a4fcad304b72cc60b345a976ad96e59b84304b39d8b397c4e6719050a7f399787b2ca429859daccb68dabea262853b66b04a3a5e2d4df902adab2a3d16773f8cc9c979b6a5a6651d2f28eabce64f0d))
(br 88
(br 137 (k 5 7 0x15f48c9f12332662a48871ec9f48e733d063cee62a4a5f33) (br 141 (k 5 10 0x49c2674996a7a56b84c1324285c2939125699aaace451e929c95a18f47575a309) (br 132 (k 5 9 0x123a8893a389d336ca5ea7731151449515b46d4a9a3490ad2f68f41) (br 72 (k 0 0 0x0) (k 6 15 0x4b53f1514cc71a49495095a4dd499eaaae1304c909bcf53b554ad70ce450a729da925265a2932d6bcc4709a2b6a6264c9c5095acd)))))
(br 93 (k 7 15 0xb71c2871472dd4970c648ccbd37514d726264a720be5992aada4c59a7e691dc4be6226d83572f633270932b29ccb45fd25c2464c16bc6c465a23090298a72608939069321441cb49e9665fd25c3232462a323505394c6924c57a9b97b634fd2f4c7938bd8dc2416660a4c9f1273d9792f1bf06bb8931bea624eaba4c9f9189ccbe6713) (br 83 (br 137 (k 5 11 0x55cc999cec871c2a48abacf339da4d6b27a609c32f54c939338cb6d09) (k 7 15 0x4e44fc286fa7ece68e27eadaa29318c18347b9a867334cb3938d7272cd3865e4c41cd2f5e92f5deae2a33f59e7650692cd12642942e1066b0526304992a4fd42a929b99c6470870cc6672d0932b55793a9249d7a9da6f09232649ae84a7b1b)) (br 153 (br 73 (k 6 15 0x1390ce4ed5b4c55f1f56e26c6dcc4b356e4e2b4b349c56add9a2dc6d1c28943c652f4b4708e15bb2e4ecb7aba4e49cb766c8c26d6e2b90f1b1b64392f57c9b36eae4be4f13) (k 5 7 0x50b349b44c9916e48d2f44e0642b8466a2648936c9)) (k 5 7 0x226a107d509e4890bf89b24a912748d6a4c5272ee37a9248c8d6ee1)))))))
(br 107
(br 128
(br 141 (k 6 15 0x163a797f3d050c64e12dd4353ca1d24cba3ce4524bb2f6473f55c5b98631244ab33d1973991c9c93a86a4aae5ecdc54d552daa7d253950632205475ac9cc8dc251541939393056f2f) (br 145 (k 7 11 0x1b6a39cd5c73056e7357479395fa5ebb09b4dc6346672c727655c589c2a331e8e0aea4a767b27c5cb6cfe1fca68b64ea8d2663c5758c9d2ca5eaad532929ec35375dcfca1acaac97b6149daaf5d1969daae63b367212665ce52f50e7a86a2a564b94e66327) (k 6 10 0x11aa1cfd2f1c3392c66092e9f89355ccb988ac9733117ac14fe27275042af3f9da6e18f58ebe36b435907d57682b993c549f93f52e7627aa1a771525c9dcfe4e1465dcfc9fc9e5f19)))
(br 138
(br 104 (k 6 14 0x848c23fadca4a4e8cb7aceafa075216daced254126a6296ae440d2d5c88d9fd6e63976ad09ed2489968ea2621c6936d4b4da4255ab1232c10752acc73063256962a1) (k 7 14 0x2725b8b724ecd0cb56db493cb49396ebd5ccc41799ea5a894e662a08e24c5395cb04224811fd4e4f98e3348d519230bf9195646d6f571576695ab0a7b8d1243348d6094e5b9fc559066594e6096ea30fe53b1d424ec558923f946b4b358d1611c4fab6df44eccb9898da0ab444ad224af5731912bb0aa22e52bb6923505391732ba48a0ab456ac4652ca89196429272dd7ab9988b2cc4a0ae63309))
(br 93
(br 168
(k 6 11 0x262a4a7a4c93d52531708a4d15314f5a24c583232aeb3a4e5265f2d14991c3491ad2989496898319)
(br 173 (k 5 10 0xb728e5598697a5b131865bc9c98a4f090bf559865bc6c49ebe55d7e4251b49e5f23) (br 178 (k 5 9 0x384c146416d4d2752630531919631c27ed34709629d4dd5613f709fb1b4650e3056f47) (br 183 (k 5 7 0x28a49cbc4b94d27527471398da12524bd8caac60adcc3) (br 188 (k 5 7 0x96a364652b4b51f470ab21c91a4d2da3afc91a275f) (br 193 (k 5 8 0x1198da4f2f1fd5f2fc1fc9b9194d1149d4987724cbd55858c8d313056f47) (br 198 (k 4 7 0x13d51491a7a1a3239396197c648cd0509) (br 203 (k 5 9 0x12316d6321d4d126b191b438bd55a2489ac458a7470a82989a25888996d63535833d) (k 7 12 0x5253121b414b4136a496d4d4991946d0e25aa2b84413453155a245f45ad9c7570abe4da4e5bac4465312b5c258a74ac9234369258a829ca62384895c531504d18c88996d635353760cf4274b570a82988ad68962465416089726c4d9fa48cb64c509a693a9308d49cbc4ad2f8ca364be26871624292749a5a5eaac91a6260ade8fa1)))))))))
(br 88 (k 7 13 0x2250d70d242b5c3395049caf2b4cc440d3f4e4c7139ab98f319184a9a3494c4c78484d8fed1293094e459ca155b84b78d8e157e264c5410bd98a730993d1c70891926e1a3abe5b89c973314264f5b070cb4c14e6462732331d4b4fe624fe5e4e64e5254d50463a4f314be1351) (k 7 15 0x1236589fe05a9a4a84619192856a465315bb844fd454e451ced438ca5a465439382e66270983270ff3f0f6a331e26464c18d849d725ba4c44932bd84849d3b4be629fa8493a72a089316d798cb0493a1ae19e8a598e96c4d2746c93a3709ad8978c193c64e1426a2a7)))))
(br 99
(br 147
(br 88 (k 5 8 0xb74ee724e66287262a0a0256a4464932cd141aaa2a989a309) (br 108 (br 80 (k 5 10 0x9f60a468a92e59a6c7d246910994cd5f4ed6687) (br 128 (k 4 7 0x2d6ab57c9f1664db0c4f9763e92a5999723) (k 6 15 0x2549e9046093484aa36d1815c5519eea40c11852a4890571545419e9949c964715842cd2a246b32ad3a5e91360c644e46944d8229d230d))) (k 7 13 0x14240983193449d9965ec2450b24849ac61861c6532509221b6a16489924612a7087508a14559284a744ca121668564aec5596e918ab48d3221c9f2df72d48c134491a67122464cd575934891a1b59555413c8abd1d5f33489aae66c8e320b34cd235593e5ba8491a64c19c8992f58701)))
(br 155
(k 6 12 0xc94e44e5869899b2327266ccd2d4ac3462a999b295c243365a91c345bada3461266c6c4f8d12ec84b66da589fb13)
(br 167 (k 6 9 0x109919fc9d18684b64a990e409b689a63012c48aa1a91a3624701324b1668bd366124e49cc653d3f53b48e2747) (br 171 (k 6 11 0x84ccc99ced6346d53212426c6425369dc8cd308a982ab21e324d91926f2e46dfa69c4c84a3651e264ac8c90e99aa71544e762c509514b6ced13919094b52b48db60a78cc54ad345873f) (br 175 (k 6 10 0x273154f4d929b3319a5b88acfe7661a132b1870d1152ecd161a024659a8493967484d34fda3c8c849871b) (br 179 (k 6 10 0x23695c245fb3499ade9da47131b64cd2d48e26b5a8a8489b4cccd5fc91a66675ae7623291b65512ed873f) (br 183 (k 5 8 0x2ed018cb3491c245fd618c89caff19a39314b5fa69c4cc3) (br 187 (k 6 11 0x2c28da7c8ddfc86a2691afc8a92d6c9628092b424fd465134b51b5392344d4d46e662029b545773f) (br 191 (k 5 9 0x13152d3f115366333b119a3a9a86a27334b44646cc268e9da1a61cac3368e8993e61a5b1b) (k 7 15 0x44d2d0df2311b89a129f23291a8a8d8d94ee1248c699969ca33332729ec6e264650966afc6891b4b52b2da5dc8c91a373313a5da6680e9484a72b0a37974eccb90153a6634577894d95348c3362698a123363747257611595b62aa3ac33b8c89dc4cc369891a12d92c5fa176a3c8d314cea33f))))))))))
(br 95
(br 147
(br 109
(k 7 14 0xc12cc2f61248896cc53f5c89164a9c489833d0b39e9425c8b99ca5a16aa1cfc9728250acc4d972c18ca9a4e4b92a319919515054d84830c912269b514b56146430e9a59ce61ad91925357256c548aa82455618495a9d)
(br 153
(br 157 (k 4 6 0x5553d1559cd9cada7b0322aacd750d) (br 151 (k 4 7 0xada47390b39cc65511518cc2541) (br 145 (k 5 7 0x119404a6d4509065d370a59af731157aaa329ea6339) (br 175 (k 5 9 0x2f77f22a98a564790f5732c499426c97a5fe0665a7c2763284a2ab7) (br 193 (k 3 5 0x16555cbd40c6caaf47) (k 6 15 0xbd32cd340c286298f64796e93284bd119566575732e622feabcc5415754d8a8d955d824e46cd356747))))))
(br 54
(k 7 12 0x852f53b32491226c11652f53f54662227315550d9c8a8cc50d64ac4608e19c8e18c931544cd64aec4c61264a3268c54304d18c8d21c3194550d4c512334abc3673011826349ddb6a258672aca9a182a6a5682968a6d4555565394661a8a9392454145602d9)
(br 186 (k 6 11 0x32662a0a722629ca131334d4f472744995b9195632d57a3aeca3a7ea2aa2a0a32605652d5459c97b010abd1d434fe62ae8c1345094668224557a8a9b15) (br 175 (br 138 (k 4 7 0x122465b361534c1ac65b98691d5d3b) (br 93 (k 6 12 0x5988e1ba4c24e6259a1c630b330581499096c8b9819969f0378e63bcbd5723ccb4987e3349b4f4c61953f23) (k 7 13 0x11b899a69eaa2a70a6c24c9546629ca829eac433869cfcf65bd4724c84d6d8544aee43509a68a09c31943513599032cd13608a8c6585534a88fdac8e15957d32e733d43646d90932f6b8d6ca0e1566bb9392729f4ec4e4b349cbe7e0b74d99ab369563609399893f2d5592b7392724ecf50d4c64701))) (br 32 (br 219 (k 6 8 0x898b369d1c3d9138d9969f2dc33976c1a072f0ce8aa0723069a9e8e425415457654509272a2c65416c90d515414c60248e2ba1) (br 230 (k 6 10 0x1230cb4b5764e963472c238470983398ca1251e82d915d334ad9ca1a364b732d3ba2a8298c0496a6315) (k 7 15 0x6725cd3a394756c5e16655d1d834bd2321b64584a16ca74197474f9569d96e91c0491c5489a9c51cc95dd6b438c651cc94f956bb0899a6a72768e32c65d1d2d5d887166b9945899a74760ca0ddcc1ae669a7c8ca1b2f13f8caee96a82c30bd8ca9a96a1b236c84e99b394354550531808abd1cc348e2ba1))) (k 5 10 0x13e438cb9796e2f25e5b90c325628a8b5246022cd1348cd34ed2b6cd1c89a9c4f956bb)))))))
(br 163
(br 159 (br 141 (k 6 12 0x13639b66cfb2a4e557c5b02e11818c982649c29cb346cd14568b2c8c8728b33b399b0922a8ca8abfaaaa9ab69ea7313) (br 137 (br 105 (k 3 4 0x4c57d4bccd) (k 6 15 0x26ce1464fd5fd2f2a6919b648c4b10c5b36c563f5194e5233d85b4ccce299314cd1e4cefe2ce5e7f12f27b398c93127d23466be12301364a77088c94e7b4d97d285faa31394befa25e935259abb)) (k 6 13 0x1332342569ea8d2fd192f69ac6a98669635dd5d2f99c652d1399da8a2c44daec9714693709573f54d4e6124e4bb2025dccd9b2327a9990995a7648d2b4cebe4ed3958632a8931335a715))) (k 6 10 0x13955c60ccc5154f99aaf234b52b181c5a9e53d9aa2891d24ad464d184c6cbba5a9ca9e98c347eb2eb69398c91b21f0e31ebb28d53ab8c12ce66a18b327da713))
(br 167 (k 7 12 0x6193f2354cdb276559863b9b78717510e33cce765450112655a36818cf33919b75716f27c934ce469dad767262b788759e677711b6c93d588d92c6b6466a22ce6723259a1cb79983351342941c69631b545450ce6096e91cce032f) (br 171 (br 151 (k 6 15 0x4ec9cb8531232a48d3386724e4daa2a9a40662244e160c4ca49829ccb44e63298c252b19a898b770a630d21256c80cfcc1899871b21298a8a8998723) (k 7 14 0x11598cecbb4f416a70c66764f6a66dccc8aa665dcad2d257090a99fcb14f55b34cbb9887f34cbb968acced5f99c4ca9abe546770d46c4572e44dab26cdb809014551b40c9749915545762c6bb95cb3cee6723)) (br 175 (k 6 13 0x99c64a2a131b30ebbc4cb396f23266ad9763b9862369591bb3ccc89a3697d6dab2ecadb565de9c89a3797438519a65d9dc9997687bb851977194249dc546997628d2f99c4c5ae5e61c6d4f3f) (br 179 (k 6 11 0x1334b51513bb7a063b85730c771bcfe4997699c8c1de4661c6c2673b8ca562ed338489cc24c391a8a316e10b237d1462e929ca330930e372f) (br 183 (k 6 12 0x45546699773f17630d468d8e11a699c4d2d267094ac3065b0d0c161e2684c6e5ea72564053d91a361271948d1b97a5c8ca36b7) (k 7 15 0x2872346c439869dcbc4c533a9933536764ad2db590946c4667a4655399a02a8a1e5f87043cbcdbc39dc46ea634ea39d91bb59330bb9f9a699c4d2d267094ac99c3461e26a2a131b23254e36365a7a797a9c81a669dadca892396a8a4652399a0622a33a072311569946a70631de46bb1b6a191997aa691cce7f77))))))))
(br 147
(br 79
(br 91 (k 5 15 0xb325d313063254a12e14548aa02b92449b18d2462a808dac312d40d86305151b536bb13adb) (k 7 14 0x5895b3f4c5152249dacc212516e5895c460d64ba29647a36d91dc39af52d3786d304b3499095453145592c31c2609521932f2acc3033beaa3476c8d950cee51d7a4bd4796aec3248143a127089361b2c4b4ce158f66582db0e8632d162d4ad2cda6db))
(br 75
(br 83 (k 6 11 0x8ca128aaea3429dcfc8f2b8da21a8092c934cb0c424d915cb91b49961966bb0c317db2428eea39969d92f49b4c848fedb) (k 6 15 0x2c68d9fd7b0fe5b24420c053d2c41e482bb0c128632849722b0bb456328494734cb15c95c5de2c589b4db))
(br 71
(k 7 13 0x2cc6596b1962792d668718c8b1ec44d76ab24c4fc42acd2b438c651d26d331e9f87e978ae244b92e82cefa36aa2d9378d94ad924ac7334d26c319a5c91653509455a640586819621368b22a1da1abfe8c304ef8f29a8acac60c0d76b7)
(br 67 (k 7 15 0xb344c636d97663d7b59cb336d867f0561fa366f0db34ed630e361fc5f3dcfc066b3c4c635d91655b269980d4de2e992bb599260db3f22c6c9963653342acd316993d40464aed872f1b60db3fcc458acd15af87e1a6a751c7f2783f9a7155dc45cc436cfe69acf1e10a5ea0650d7cde115404d3b5b2cc336e9e162b32a280cc65eb7) (br 63 (br 91 (k 5 10 0x8094ee145454b3480ae42449d8088ad7c579e8dac32c4bb13d5393adb) (k 7 15 0xa3992ab09f9ec6363c318ea4cd648daf8af8da5d1fa5e4f531455924fc80cbc96097cfd152cc66b3aa236b652d37b0c6596a1bd33318b92accd32e26424d92e5660fd5f16f6ca5a6f61b6c61a8e5353732556bb)) (br 91 (k 6 14 0x10321a84a2ad326c24cbd40d36708fa6595253aecdb1a629cb93450abf97a968bb819426f116819a638576609872f10122d966d9622cda74f) (br 151 (k 5 13 0xc91b2aba5a3a8ee4090a4e91a6f13149b4c2f8b349b2c8c864a667a305318084493a6f32576c3) (br 159 (br 93 (k 3 6 0x6d37abec317d47) (k 5 15 0x5443313ec2a6b67268db364f515b5a76671cc9db4c6ca7a3193d59a26a39a6db)) (k 6 13 0x27631b2c8996669b6cbb08ae857504eacc634acce19c7b46ce6698c15dd7d865584f56698a2abf99db66f)))))))))
(k 6 12 0xfa568d64ec54a740484a56869498d866c551bab909456065ea5abb0b921cc33349d8aa1a53976cb36c52c60cce3284870a5c70acc912e4c1202c34263614f8daa299c047099a56986bb2c6472f))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, false), (130, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 1 := hmem (149, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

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
    ClosedState 115 238 (0x2020040000200000000000000000000000, 0x9ffa0002000000000000000000000000) ∧
    ClosedState 115 238 (0x400020040400000000000000000000000000, 0x1008209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 91
(br 132
(br 138 (k 6 10 0x247332f63fa6651cdc4fd9c1ab499bd1c4fb1ca497abb98e31d29b395edf246218a6b19266998f9998f27) (br 110 (k 7 14 0x49cdf4dc66c7c5191a234a355a3a1029b98e3e9e4a35e94a1f49bb5c9b82a842d53328d7aaca3a52a0a2f45e9ae65a048e8ee52146bd558d74eaa45597a18e9b8672320c95a3e933e93666b2490a7a4091f4acdf8e99215a43b2c9347e52d1) (br 75 (k 5 9 0x26c8f25469906479461467d2b48720d8a991466998aa1142b1) (br 166 (k 6 10 0x6bac50128492a0250962ad16a4df0631c5fb689ed126e9389c809420e5a25697a3518313c80db5a2510715155a29e0258942a5) (br 82 (k 4 8 0x5870a91ab4669be6ac04b111f6394e69a84a9) (k 7 15 0x27caf1fc870feab11e3f95e4d8cc4f8de1324e2d88e50956931424da8c3ba56832a63b827aa6af3349bb798e2cf1fb18d1bd8c79390c65936629054a5a22a6b3dbcc758d7b49c8619272514d59784d97cd79b9559389c4192651a32a7a564d92f4a5a233443a0a55db43b91663e0c4f142bd218d495a32465015088ca64c9628a12358d0fb5d134ae91ad7974fd335a251))))))
(br 102
(k 7 13 0x7d43486a54a7081124ab8ea2a86b14dd0b249a3e3493958ab212a53956c14cc8448d7712ac141cdd8e86953ccb0ab4c8d2af8a826c834cd460a4b4af1154ca730d54d1f31e42d117a6a9626892543521516b25153349ca2d64f22954d26e8fc8c82b0448d5ab1346730120eb494a4ba2a434ab60a024555347cc768c6448e4a82a1a8ca0e8a9ba47cdd4a94ec9)
(br 107
(br 128 (k 7 15 0x8112aac93a43a3490af5051e4a125a93a2eb1105458bd8ba6ed1aa6b984322f935de8649a66c108350cc197a6e9397c97a6e3062e96a4a2fd34aba9e8ca6e8bac6d1aa6b992f4dd17a188b54e66a509e4d95e1566acbc7f4a4ee4cd37a795753ea723) (br 104 (k 7 14 0x23a86d1c812b5051264a893215524cc9357834a3c8d4146550b04436ae5ef3e4795313efeb3a5e9ba524ce9e93c8c12669e3d9f47893524a1a792141519578ab284956fc541a699926299076f48d1e5bd2724f2f53c3babc8755893132af4b61a465ab07) (br 140 (k 6 12 0x41c41d7a9ac850524282da432ca720c5f1fcf24be0aa545429ca13c8a5908a782b045a9173fa7a6fa5ea924683a2a87) (br 144 (k 7 12 0x294abd64694a4852bc94a1b2d14b4928a374c52b525ac8b09e6d2474a54167254c9d24b6f348290fc47c1692a10a29570750a4652a648688f4a50d1f82612a8f1950d0fc13b985b1e46921426dba3ca4abd40a0ac1) (k 7 13 0x23a92893205fadd48d1511d9692557ac49910d495323490d54849a5b0d284c5496722c50524a990a13ca5e58a0b39b091541492a2a82ce6b2254b141492a6739a891512545434d5a4854d0699a46af2828aa56932f652c1)))))
(br 142
(br 67 (k 6 14 0xdf1be8a9ba839072f8de3f91e8f907454c557b4463a2e8395f2111f17d07455a2929bab11ba8c94ea9) (br 82 (k 4 7 0x639964c9bf211526ac64c1) (br 87 (k 6 12 0x304d11155650748da2345423452954841942d137d8295129464c92a5a2344c9609430528695b1e9384fa7aae3062e345bf211071b50d20529689be9290548d2964982b1) (br 52 (k 5 10 0x1a2790dd4a5a28c9924ba54689825092ea31a3211494a5a2346428c9929b) (br 47 (k 6 11 0x27236a2a6ea52d11565ea526eb244a8f251b048398e6fc6441d92609a2639bf2112748c4324d1e4dd53a78c534468b1e3e09ec16f89348d3e9b) (k 7 13 0x37d15304608da152815cd476e92f4f19228d8230552370d183952485ba8aa524b92360c9c8392e2c4838e28bc86de4dc9b93e9e11ea11dcde2f4934cd234f86a91ec11fa9cc8d0725e3e1026a84ca4e1ac1375be9b0a96e8da142d12a62a6092e17a5308c3320e93a4c60ccd364b0da6ea524b879254a36094b415921026e9be6ab048f9bec91828fb453655))))))
(br 147 (br 82 (k 5 8 0x28465ce458d25292646588629907011966f9a64a9626aaa46a94ec1) (br 67 (k 5 10 0x20a4dcc79192183855d25298a8d36eb44a71ba91a72a90c7919aa6992334dbb01) (k 7 15 0x13334c5692350c146598a330992b5a2549825d12968a541a70725323455a26f894c8d9260ac43795e6fac6d192b22cc71be835145399977b981dc83578de8b09db759c60a7cc79194d41d59515232563bdcd269b0d19092a588bd116639013048b19c472310c8394c3a9328ba4c45e529ba0d366912324d1e4f9be8f84ba0d231929334d5e7d))) (br 77 (k 5 6 0x1424fb1cdd182d518250858d3d921831747da253d1547dbeaf) (br 87 (br 172 (k 5 7 0x48c55b7ccb2f64fc1c69926a1aa7174dc809526f98a6099345) (k 7 14 0x43a424aa96589a469893278ba2a50e4a9f48097a6f98a252c523d82284cb64d1447e02509626f982a525e5894a4650737cc5304c9a2e2c43a2a324d190a9623cc158882a84ad3168b8122a808c91a4a5908c9a2ddc274ab54c68c36423452a438d1404df324c15891937cbd31501304182a182b268b6d14ba7aeeb7865a0cd38f94583a2f63)) (k 5 13 0x11f6594e6ac0416365a7a6f9ba812acc790a02a12a4c1))))))))
(br 106
(br 131
(br 108 (k 5 7 0x10f49254cb2b4408ea588fe22b595451943ae4a5) (br 104 (k 6 10 0x25a9b9335264e8708f8eac2b4ab2415593f91d4550d6fae4969fa9a8a5cb63a868fd50d33acb5c96a2a2972d48c96cbd056ba3b19) (k 6 15 0x294b9087255754145c5513065b595f47d2a238ab50d25e56a1b4f5c92d48d3d0b999a5a8704f2a559306672f415ae2b25284f61132ac8e291d448fb04c9668479bf254d4ac90e66cb63b19)))
(br 111
(br 94
(k 4 7 0x7d18291a7e8ac648cc2470a12ad)
(br 143
(k 6 11 0x1014e5291354e551808e18ca133f21208ca3dd4499a727a6a244a60229d2b84a3aa51c2529732309b3394ec1)
(br 150
(k 7 14 0x24ab15c5610fda4ac25ca4e48e3a525694feb2d12d2476475108991695d5d2f4fd279cb05452568e9254151da6882a269eb5d2f49e4626ca72e58211253c34b92b539528686b30d525399fb848a982979459fca43068e0575c94e56b85452b29ac4e7e35e2b19)
(br 73
(k 7 12 0x3bc8d15152713049f8b18a94a0f22e89e6760a6c438ce2ba0c4751520c9f94a8aa6d0e454d3338ee8924e55d2763c774da3c449279fa466094a951622c47eb4501466ae12a58c8c82962c1296da48cca304a58ab5c44ae6424899188d8a94aad)
(br 164 (br 59 (k 4 5 0xa9162a52548aa6c64952a7) (br 45 (k 5 6 0x2a495294d70c6439729b0634d8875c9ae21d4e85) (br 38 (k 5 9 0x9d2a4a523c951c243ade9b34c8c9fab911a5299258a0a85) (br 31 (k 5 9 0x424a914654ae47120c951524ab5c9fa9a1750d2362a60a6ca7) (br 24 (k 5 8 0xd11c48f10e52a54708c643a6cd30fda38aab91ae4a8555c9362ad4e85) (br 17 (k 4 7 0x9b18c572ac52a1c4a8ae5c8964d85d4d50e69) (k 7 15 0x22c731fc87344711ae43a0c2a5ae8f10e52a543190eb7a6cd311d534fda38aab91fa29eba1bcab21f3e3f7122aca7148e12ac87a3a0a22a8e9fa5557469d1d05ab8d7254b926ca7c789b29c6b94eab21ee68510e5190635d1e4a86321c6f0dd554d9a6162bcd1c58955725381c3054e4a9a24d86896347155722247116a38952d149495127378c643a6c7eae4d215))))))) (k 7 13 0x6bc8c709373f4548095264a9484935809c28c89fc6493c048eaaa8cb86ae4553d46449e0270d5f724a5354f5154647092f4f5354754b8cd5f5646551404e130495127809c357ce85cca53d46515232809c357c79294f5191c280d5f02850c6439a64d5153251d385194250b73))))))
(br 107
(br 151 (br 145 (k 5 9 0x125544aca5a82a57390ce5ab6f095144e60296a0a84a8b2709e3191f33) (k 7 15 0x4cc55c53d362699a86272e627a66ab93360d73a6ebc5648189a869992656493a6e4cbdb36536e62df13c998f4d57318f06a190c898c641a8651e66257474d69a51145b7a66ab94759c96a4b7b4ae9a5f2523076f3077b4cd5744ddc2f49354899204bd53962c110258982419194ae8697099b861a60a529a95767d6f4a420497c2c9d17809334d54b4b632a5)) (br 167 (k 6 15 0x286bfd94772ff490fd40515465234ac691dcdf5710e6692acb17b4aeae55c535fe92455963f2f44cef6c7aa62c6568b866a889545a3c2476b5fe92465015e91545d964f) (br 175 (br 63 (k 4 7 0x24f4910a43d5c7722a26d47608be52a4ccb) (k 7 15 0x5594e3ba261990f5714c4399c91b2c158ce2dae614e33a1445487428ac5bab94364d6b14cee19c53498a548d966f0463bae649d265e9961f0c1455232563b99c438accbaba4e8b8bc44d1949523136c1456ae55da732e4e8b8fc808659bc8724d12bb8abd4cc74ae4649d574cc6d31e2a0b195a4d828f)) (br 183 (k 7 14 0x18c5745c8b9965b58319468a0357144cba694324c634b90119a96c65294ad4a334b1415826f07732cde4b9824f04b82e6fabb4ec9afe49ca6658ce5f15745d4d5dcab24d121bc5724d8214d2720d2e8f) (k 7 13 0x14b226a19064b870957399194b8ad5cabddc6586629906558ae20c57a5cdc91c9d1728e2b9573194743a2e45c5748cab24d1e1fd2718d171f94745c9e21c571268f2f95368d4749d8f31c8b45c0fcd2294a742927499967f37dfd45)))))
(br 99
(br 143 (k 6 11 0x1cc7f29c5992e2268f32e4652e3c589a34712e47c5c48f1eafa2e631369399a39927318fc3351d36828a325aa0535175124b8336d6be92d35175664ad4a87) (br 71 (k 6 11 0x1010bda3afeaf86932cbd9fa6f094744a946406268e9f44f4ad40a0268a6c9f87345459e7d3f938b127f0189a3a87) (k 7 15 0xa3c4d5958d090d132cde4d8d112ccb2ac689966fa394726eaf6f0cb1151fdfcff2717f3fc5c2c63a668bd32e1255ccb00c530fc6f93a2f5f0408c24b5a3194150d324d92c41f93951535464beb3c06262c4d912acb2f6121845ec0465c24b13259a2cc4394e398c659a46cb2465edae4f3f)))
(br 139 (br 104 (k 0 0 0x0) (br 71 (k 5 9 0x9fa9a60c4d1d182e149d15286102b92ad4641a4e97) (k 7 13 0x4f14a25a4f2f25a6597a26cb91f8bd2aebe0f8bd32c9ea70ce3993629854c5328d369731c7c69a865185e28d9654d434d91349c3993689c7c60aa294a332d2265188539b2d4e6f15a4a9360bd4494ae1324a9539dc09693a9c9526d0a349271299fafea79694d2949712e638f9b27f0e1405299f866c0529a6856a1ae14a5012e54a8a89b23e9fa5e52a0c4325e519362398c978de3fb4d2e87))) (br 161 (k 0 0 0x0) (br 151 (k 6 13 0x19ab320ca344d0916652a9a958c6d352c3b8478be3fb2c854b4bd5985cacd2e525394a4b9a68bd60884c4c6334e7f27) (k 7 13 0xb317a65ad75f1bc4a90e2ce268f16a23ccb599a689cfcb5a8e648e144d09c992926b01101669c3192a7099f8929724aa02b30cd28e8a4aa246dbb8b92ccbba6ab598c8328d2e15a5ca929cb85292d69ac04a3c269a0e13263284a02cd1971311965a1c95528730e6b1906519bd831f))))))))
(br 112
(br 111
(br 96
(k 7 15 0x1f8522355a29cd727c844969649f3e4351949722c187fba93355c6d1fece4a52597ab224e9f2aca5909e409d4e938ce2f6be978a72345eab4a52b87e2b4992949b13d264fc4c12665c854b1e51386849c34ab9ea7224251e930d9692d07f4924f0d9492144c549573d8e97414aa726e1a2ae3232ca720c631a46f24cab2955b0515ab1)
(br 82
(br 100 (k 4 8 0x2527d15686a9c7121a55a249b2e4a1) (br 107 (k 6 11 0x49c7944d3916922549869732d12f7eca4b10992e4ab5687940c8448527869024ec14434572ae5aafa9e2be522e4a75064f01) (k 6 15 0x10d15e49ab48fae43c962a1252848b90de41d9c5f23f931d4a1a291347d23c389f8813bea49f0ee41869a1c833793f6721a849125c9d4a197897a428fd5d2751ca6cb142bd2ac9b)))
(br 145
(br 107 (k 6 14 0x10f53272a2dec90cac5cd57a99293ba575f2564ad19435414e6af8f61ca9af6afdfc9ea66bd9535153363d7babddc58aea82a7b47151909434f0c63bc9c4ae1a20b7b4ae8b2f) (br 98 (k 5 8 0x11f0a34386e4852d4fcaf7715e2bd0e1b88e274ef572428ea132714747) (br 100 (k 4 7 0x479dc671974749c898ce434ee93a8493a3eb9) (k 6 15 0x7751d2721a4ea52a9ab4a9ae4a125a8f92f47d3fbb94f58c8f2bc475195c93a8692b47ea68710e2f8dc8990e4721a77ab884d6465c153d4be8e4352993b444e942bd))))
(br 159
(br 54 (k 6 10 0x434abaee5dc6719a4e21c7719ece50ab41d61a1e8872b8ce93a044654949da249d93052568fa4e58a0b47) (br 90 (k 0 0 0x0) (br 40 (k 5 9 0x649543f2ae99a8b5d0b6a2a428141547094926d2ab91999a8a414ad9084729d4689) (br 33 (k 4 9 0xaf28c872ae4397c4391cab90e572266751d27) (br 26 (k 6 12 0x2f5052422ea0a589477d0939324224cc532cbd2ac9251d9c6894e5c95a5e99664d448ca1290a0a7524ea10ba5e93351521408a316d3349d57516ba2c4d382a8e5f) (k 7 15 0x9328c9b11e5c97a659a68711c3b90e572ce4399c64956a749c41666a9d1c8f9574acbd34d0e938d1284ad314ee284bd13ec92ad4e51cbd29d2b33a24ab8c26495e414ad438cba3a4e132c92ad4e28d511248e51cbd29d2b338c904c499925512d2e9335153a5ea050551cbe190933bace238bd2ad4e5745541481438ce93a8e10f6911c64956a751c6749c174494388751d2b33a4e651a65192768c051227))))))
(br 166
(br 47
(k 5 9 0x2750214281414dba1127d09bc4cd2baba4ea7df42c5053698b592e699a8747)
(br 40
(k 5 9 0x1729cab49cc149ca054715a4e9625c97a285a22e4a16598a89)
(br 33
(k 6 13 0x19c9b0ee43a04aba4e9334649e575924f6b24a65d1ca315a8289cb5d0d0dc6715d27408abd2d1f50d4f49d264b496ab45525773416b255d27b58cb4e68e6d)
(br 26 (k 6 11 0x1423f1064d942811545aa1a50ab450963051421434992aee9cd1c1251e8a193a1a81d08ad5cc51a0505be92b4b527b5850ab4c5ac8928f5275d50d5de8e89) (br 19 (k 6 10 0xa350936810fcb9954bcab29cab4ac95a9cc144ce929cd1c509624e9725e9462148d274a1688b9274a1659132e58a89) (br 12 (br 163 (k 3 3 0x4cc52ecf77) (br 187 (k 4 7 0x14f6b91f6898b7d149bd94fb3b475924f6b) (br 201 (k 4 5 0x4753326689d5c4394f1f0df2f) (k 6 15 0x558ae810e46f2cea993e93256d1d64ab86e0de4e22d2b6b94e25ed71163787e1795e2791f572562793f672ce928dc56a0a771028295c82c9cdbaf)))) (br 5 (k 6 10 0x20440a1cab27c408e426c098e629a25024b0e627ca6199466f14f49ef6b383b15c67a993e93127bd943b389e4f92722657592f64cf9747) (k 7 13 0x1af5f61d2f47c49967acad75724a371dc6b8eeaba0a571394850282c9c1a687ab8958ee97d5c6e4ac8b1de4e53d274bd2b6b94e8915a2437d40a0a68d67ac927b5967a3863564b391647d1c49efab588fa39bc438ce3b9ae930636baad137723a9993344eae08f675dd571dca78f95929e5f93))))))))
(br 163 (k 3 4 0x1334751f1a651a672b) (br 83 (k 4 5 0x17a815ad590c64f956c9) (k 6 15 0x27c31ddc8faa6d1893566cedb8935af4e59f2ec3a1c274ef57196344cb2f4c54389c59d5143877ab8dc4391c47d2fb389b32d0e672ae9593350d2ba79595ae5ed7))))))))
(br 107
(br 96
(br 49 (k 5 7 0x2df0522f212c53d0f25e89e58d3cb9a66a1a472f) (br 73 (k 5 7 0x2f53d1323f91e791170544c55d6b14c8f86a52b1) (br 43 (k 4 5 0x17aa72b4578fea520a9b) (br 31 (k 4 7 0x15ea7d4c3b13d17106b9a666f) (br 25 (k 4 5 0x8f2bd2f45c2bd169588314e2e6f) (k 7 15 0x8f2bc8611a66298e68b0ec4f2263fc5c58845dbc1355e8623c73b184f91a6613cb14192b45c4f299bc4b8b626d4348d3314cde0f18f27a2e2a5a32058f246d193d173786c2c51e2787349d234cc23578be0f28115ab1294de27))))))
(br 145
(k 6 13 0x57d4749c15e99575274ce1aa2a6f2f50c5fd1ea795e97a86ad2be5691e4b95e515094ce5f2531eb387768e662a6b3d5f262bf0eb187718e4ecb)
(br 82
(k 7 15 0x14322690bf48bb2c3ba569e91350d33568a1365322de318ee8b9bd972f19645d2b97e7c077364a197bf4ad32cdf8f2de05b26b4aef7f09e942fd24294a32ad32cdf5f0fd26e8cab490b2cdf4f094a4efdaf8774ad3d142959b2999783b8c65df1f2f6597c2b95669a6641926198891dc991c4ad2e962af05c903572fea794c2f99dfa6bd9325d5a7f)
(br 166
(br 75 (k 5 9 0x26ebb8cb50c8fa3dbc90d3c22c8769ae631906a1a8f2f) (br 160 (k 0 0 0x0) (br 47 (k 5 11 0x4042f4a1af8feb795efd50ccb494215594589e318eeb3a5650e8f2f) (br 40 (k 4 5 0x1425abf457b2c2264294a1aad) (br 33 (k 5 9 0x12b4dc37c9c65a87470fd4f13c82962af226a1a8f2f) (k 7 14 0x1dc4f25f2b29f53089a85fa56823d5b7f2be4a274af659214353d14296ab4cb448b9d65b351e5faf0afabafeb3957af8cba7a8e5ed674ad4797ddcbfadeb3abe142448ee27acf594ae5f930a12b5434e52532c3faf9393f6de2793d2c55e2b4a7564a1d1e5e2713751c4fb797f23d933f92b59d53256a98eec99febe2c55e2869e0ee31decacd9d2b51e5e35))))))
(br 180 (br 101 (k 5 10 0x20a9093a812f48724c5e92643a5c9797c5098a5e9264e95e6d) (br 126 (k 7 15 0x12f5597a43927af0c649ddc285025597a43927931723a93a5a97a50a5cb7afeafa5e5789c5096a5e8d412e8fc7abea79055788151d599790c5097a5113a3b97a50a7a25f2b44d21475294497c26481274af5c9b25e9426d) (k 4 10 0x4488913344abcd9285325656b338973890b2f))) (k 4 8 0x44d6354c8708b37b4c8318c2c55e93))))))
(br 139
(br 96 (k 6 13 0x4d8e6519273f57c538a719c961fcbc4b9271f12647d4e6f14e7f09637826626a192d4e49a3ca7a4e25c655c93628d8a50c6353a7c5c8ae378731be862048d294b128658d8d064f856c95932e526af) (br 82 (k 6 12 0x21c50596669a64d9bc2731350e5e32d2f9fa9c5c837a26cb4bd4f1f14e669b2649fc659fa2244359aad285a6b1a861123bb2c8632ca12b50649abc4152124e7921d9610ecb519369f) (br 159 (k 6 11 0x14358c65b4c931216597228d8a4da7c669a613293a4d4320286c4c8728d962b31334e5e97042c856149d372c32d4a5016594321b1334e5e89) (k 7 15 0x49abd4f47c485a6c994689a872f0de8f0285924397aa77e90a47a8655c39aa6a1abd9651843962fd28c89cbd434f858bf4cd28c16cfd28d42285b22857acb19658a3c24c9f6592f32da6b917aa726d2f691fa4c99647c31cbc8f1fa51857a84bd27596478cb365724dda52e10a2f49d2e52ecb26d3e6d))))
(br 143
(br 79 (k 7 15 0x4dd6b4bc34c531cd0258e8eb592632d394bca20e68124d472fd3424d96205534dd425ca5c51cc94c92623e4a2c4877e843ded875bd2765acc10e9d204b965a94b194e93a26978892e5193c8b94660a58b049088744d96829833f) (br 83 (br 67 (k 4 7 0x39aa62fa262949959b2cc5) (br 49 (k 4 6 0x494fd26eb5aa6b1b2d2f) (k 7 15 0x97c4cde7308c10289266d225d474bc6f2669a1968c8ed534ac8b52a7ed315e2f89923c7f398a11dc8b264bd234a525acc8314a9fa5e17d3f6985f598295a6a6ac6418ec4f4ad3f17cc11826591eb3378cc69aa6599063f))) (k 6 13 0x49c7726ec3a4ea5d7c59a6e399a72f166b1a464188e3b8e60ae4e2cc7320da39b9bc4dc8b37a4e332a69f856d4d2e2343920c26572971524c9bd6619d2f32c8f9194a870ce5dd2e4391e93)))
(br 87 (br 155 (k 7 12 0x55c6f2ac1bd664b94a91a7e8752c33aae658e691a67051a699b34b114aa68664392e2972932664c9443cad6615c9f21d8752ce60c959c945990f2b69855cacb363c438c53b90959dec565faa2d5e4663d4b27e872f) (br 159 (br 151 (k 6 15 0x12d6b52cd310e3b88c698cd2b16cab11e21c5749da67310c4392b598861dce793129538eeabcccbfc8c0de2ba9ce62192f43) (k 4 6 0x2b4c11a639ac69193ecb)) (br 167 (k 6 11 0x166419a695d5c59ad652a1c4a51959a8641a5d2314a4bb964854b25e658cc5c9968733566d78cbd09214bccd2c58263c84ace4727) (br 171 (k 6 12 0x125434a5963494f452ccd21d677331e59ccc3049741d8c2b566c7a56d32932314abba56c78fd14b0d274b90968f11e52a1d6632e5590f83418b363e662cd734aca4a56b991eb79567791cbd43) (br 175 (k 6 12 0x64d874ccab24647a1c52d663b97761ef695a9cb18e649a6610ecb2b2b58de49d34cd598d34cc9325e648de49aceee13ecb5292b4952f335052c5825264727) (k 7 13 0x2f659b1ea703bb2f7bbb92334f0f6b11e1167320cd363c4f2cd4e20d2f4b50c5feeed7a4663d4512559982419a62ccd3bbcbd23b5891a3c91daccbb18304ad59b6f2f68daf63c20e5e47a2c9fa5c9c6591e5585deb2b5acd2334c834b9052c499b0669ae691cbc91dad634ae4f6f)))))) (k 6 12 0x19269cbc6f1fc9f05f27c7f6591e32d32b31965e99a62d344cc8344c9f4289f5e86327d96c108334e5e9706598a5b484b552e263184859660acf4669ac73f))))))
(br 100
(br 111
(br 132
(br 82 (k 4 5 0x484952c44a962a1196b9) (k 7 15 0x570fd2f5dd6731d2751c938a731d27398cb47c6e24aa147c8228493274a929c964a52547caa284ab29c5398e939ccbe284a92ac9d348934d972dd27e9aa5215e8e2851f63a4f232a6948a1639365c95f15))
(br 137
(br 83 (k 5 14 0x73c4cfcc14545f2e49b2948a9825295c0aa991d5052bc81609368a94a335cc3f0fa5c9369f) (br 99 (k 4 6 0xaf572aea4cfd292f51f) (k 7 15 0x525214a45a91f4d8be348fa5293f454a53b8dd454c11bd9c27f21b3a73970ee4723223a738715c5850d2e6421fa992f692456529cc9c4d97a528961f886a848f25424d5e99274a32e4a52b9495453959e4f57)))
(br 92 (br 147 (k 5 10 0x12159d2f1fa868ea2bca1559614cae294d644a944908f27d) (br 167 (k 4 7 0x3193e9fc1d570aa4095ea395d29) (br 162 (k 3 5 0x4aa851f32caf) (k 6 15 0x18b2e64da1442937570994e525869ba25936a132d1f14eaf12351dfb8111d90a537714955d0a6595e8f84a9628514ea132c58abeb36d1962c54257a3f63)))) (br 87 (k 6 10 0x55a53271034f67ca0a521a4ab9090729eb2a59743b94e8393c3b8ce5393f4964f2f14e838a13464f051a292942b1) (k 7 12 0x449cc832923775e44ccc39a664489777266399070745483a4d3f0fd4860e32cc591853c85ba608931ba2f905839dd1f4d8c5374c10dd304c63451982a6cd229ccb2f449d269b39c752f21a9aa0a8aa5254d0d2ac9c929a2c1486a52a2d654f90858a24712544a5970d099c164258b763aa5)))))
(br 99
(br 131 (br 102 (k 5 10 0x5bd73594771275087e42a335f26e9993c4ceaeb1aca93cfcbd2729aa569fa4f1f) (br 142 (br 143 (k 1 1 0x127) (br 71 (k 2 2 0x1469f) (k 5 15 0x14e60cfe259575f07cabefdaf15f45cfe5394655e7cbd0bc3f94e4d8fc4f63c3390a5197a9f))) (k 5 8 0x11e854343ea84afa7e4fa3e1fca727d72478b19ccb34cc23e424adbd3727))) (k 7 15 0xb7abe4fa2e9384db348d4367e27e3ea113e8f96cd90e66693984972224954dcbe2788d204de4f82f98e3ea3037a8c5f27d1f8986f4dc7f27d1747e3a233394750566a4e851426c8b94249b51a3c10b73a39b2a4817ebe3f91f47ab915938d98b85c99a84c8cdd24eb38fc945c88f55d5f49c27e269ec7e46162a14348fae4a7529090e691c9c8fc4dba1fd2707eafc7d66fd))
(br 131
(br 102 (k 5 9 0x1567f14293cfd2f2f51f09d2354e16c5f5c9369196628556af) (br 142 (k 7 14 0xd2931cc4c97a7d0b34d9495c95c95a9e8baac39b0e2cc7324e4e2e50d61d3727a7c1cc9b4fa3e2754a6709b2b9560fb2719d3e1787e278be8f94a7709945d2626c7d53cae558599272758d1f4f9fc518b34f95f32cfe478b98fa9c48490aacba50d2b4de0a30562af) (k 7 15 0x21a55c845597486936b108bd3d262d8ab429428f8a132d1f4f89f47ec643432e66bda7c23d2642a3e65db48fd8cfe09f21174b121a7ec144fd8d5e0faa153ae45795653a944cd1e9bade525398693a23e49a7c9cc14264ab4fa0a7f5c8b95391f17a9f5288693b2152c4ccbc91aac59a7c932aa9e9a26caa3050ee4fac55f27)))
(br 87
(br 139
(k 6 12 0x58571284b15449aa0a94b4432d0282c84d90894c8e242837c849f4a50d65cfc44d2547d374d850c4d254dc8347847c4c9f659631424591f1320d4ec11824159715196a5)
(br 143 (k 5 11 0xa5a0a66acc23cb959cbcd30b37e893972b34c9376594a9f937205826f22693a7c9fa4e93) (br 155 (k 6 10 0x1b294a928aa1ac120a89962fd49489b2c9ca8257458ce61a9aa0a94a965164a256a79a323296132f) (br 159 (br 101 (k 2 3 0xb1a2727) (br 96 (k 3 4 0xa72feb5a5f27) (br 161 (k 2 2 0x1dc85) (br 171 (k 3 5 0x5f29c8f1c485) (k 5 15 0x1c52f6266987316c5f1fc8f19c7164c834cc47c4d4f2f21477))))) (k 7 13 0x19b2b44d4f32c24d326591eb3304a5092a3289a3c4cc356667166529962ad1e7724a65a0a4999a1668949459c3466a26a132c9596665ebd823054a12625916fd04f2f304cb0cb2e88258a7c44dfa4289f659de464952932e2b2708b4ad828a9130734c80ccfa46a647132cdeb324e89b044c99660a965ea7)))))
(br 139 (k 6 13 0x518a39fa84bd1214343f9f98252a3a93b2c1f4c18994a5c9364194631c7c26c7d5e852c4d4f4748aae527658b9294dd4fcc126e3e6ca7c1cd2750a3e4f9fc398658db131cd4e8a9724d9b28f) (k 7 15 0x13f375254e44359a52936c11bafd09f8993f4561252b2c6599a7707d44ca50fdb3a6cce2729fc4c9b9b93f93832ccab33753f304cd26ca50a251ae54e49c5ca9cfe3f55714a66cbc4d99b25214ee4fd3726cb91a72711322cbd16c9f34c833ea9d1f1f))))))
(br 94
(br 132 (br 111 (k 6 15 0x1845593e5394b211892b64237535455233f60a48d472094652a84584ad49542790ad295ba92a323742b154d350a0444a9a466462062a2854a99040b768a285125167e519fa52aa45095ab1) (k 7 15 0x47a529bb2cc533421c2650e4b8ce31a95966299a374cb2753f1f50c519fa6595a21d1e246cb2929ea8f253f63e51c569fb711fa692ae4e47c2f9324f91f432929e84fa958f5f6c228ed6a1b2e7ec7132429fa3655a4d94e2b4fd6299aaf12e25cdd4564a2472f4c8a7d3423dba4ba472f494af568a793c5f29a4ba472f6589321c90a0b69535fad7)) (br 128 (k 7 14 0x89a7c29acb50cfd89b1c408893750ea724e07d63d8f138fa2f631fa53abe4f9823063e93a6c65a2e6393ea51365398a58abc44c738b936528c52c55f4f24629ca12a52d6584bb2e4e4ca4a303294dd8210e970d2b4b2a89305fa25ecb3f4c153caf52b5c29cc765982bc946214ab30632cd) (br 108 (k 7 15 0xad0ca39936929054be3224aa7a2a5d5698a48507414b1b1abc56840a6f074b5154a4fd4394a183214d96282c9c3165e294dd3162e8f98f1308ba569351d6b1fb8f47860a3efe1262b9568fb796f1fb8f279354b5293f5054665e485354a5153f69e5b4b141458a4c52a0a572ad5ed7) (br 140 (br 96 (k 5 10 0x284479131e54fa288f2bd4fa992f94b5ca3113415214bdae52b2c39956cd) (k 7 14 0x314a28825299b2122e455ae4da3a2659a52a8429542a09642b64252852a646fc94ad509a429596638a56b99a26d1d28ca533542712265299a22ad747455a5ea5132cd508d722f13909e44ba2a1430725d156b93647d4a25b0748ca54ce3a57a0427c3565a5e9291e6f95a1a47d26caf18ea520b1d18ecd4ca2425b074bdae4d95e8994591a7e8a94aa9)) (br 144 (k 7 15 0x35c60a951d21c5295a7e84f1e7129299a11e399033d2b4ab11dc499b61495828924a334a513f1d508a521cf36911e39956182a6c8d6b29543490d79eaf2a487d24f1d6eca49e8ca928afaded754cdf29c6ba3e8b857539cc8f9bec727c4da3d429910e264479a5ae4d8d757883946dd2cca18e8a12659ab1) (k 6 10 0x28d258eb746bc8d3f4546ea946f98e6b93657a3ab119a3e8cd9295a6e824e3add23b3d1af2529652494fd23a52ca692c1))))))
(br 88
(br 111
(br 96 (k 4 10 0xa38de4fa3c1268f2bc49194816bd4c56ca4ab) (br 107 (br 132 (k 4 6 0x2a663a532329257d34a495f15) (k 7 15 0xaf285252c2929ba11e498c6ab11291a9f5331cd215693214aca84af4b45a414713753d8e8992249521c8f142812b57210ec72e49352c842be7299941524b98a863c1d231731596855aa65c8fc48e3a968a589172ad9092d4d54b4bd2726b215060ad1052c8666a0a729aa5e96a4e92c0490a4e9994b4cd2f18f27a4a5b29)) (br 99 (k 6 10 0x25ab1a92405428fae44a942a5272809499f83f2465ca1ca5aba3e94c4c23d154391f23e8151d731d17217cb92957350831c8c31942892963f09) (br 104 (k 7 15 0x25a8fc75090919bac0a92934b51f8e88f5785ca52b393e7122c2317c9b8991f2bd2984a1c4b50128f8b5c896c54dd4fec21728ed251f4b65327057a06c2475094e8c3abd09949dc2ae3ab793a938ad49c96a3e57c74559bafd4557307) (k 3 7 0x83a4e5790eb9284ad)))))
(br 107
(br 96 (k 7 14 0x41a2e8511f2d3644dabc8690294ace57d4f4a6a649d2d8ba4c0f0af1da2e2786c9791e4b8932949726c8f126ad3789c45d1e55d5f22e8f0acde578cc54d1713d1e24caf36502132cd4761a49e523f0af138feafa9e53d5368c7694ace1cd232792c204fe1787e2389ea7a5e20cde2b4e61bd260dea7a5f0d4a4814b93663) (br 131 (br 108 (k 5 10 0x4550a56a0ab923c96a0a31dbc9ca42828adacb2ac097220c34c7) (k 7 15 0x5ec82a4b69257574ccc70fe479612b4dd4953d5095f5bd7f53c4f2be439feae48d05564414c7afade4b89e3fa9f1d2969263c8745c47cbc7f9684f11e389dc3992e47cad1725e3fa2e9357c845694d2b64215b219689d31c4a8be5c9068f13a718e88f2b60a1dd2d2be1ad1)) (br 86 (k 7 14 0x14348c68a13474dd2745c55ca61fc893747f5f0c7bf87e4be3cab98e3b856a194352957448a1b4f4d4baee6edbcb5a86436af4f05526c862a250c5505484a24492344d2e2868bc85296ea3c938ee1deae2946e1f8179b4412652e55c974391f2f) (br 82 (k 0 0 0x0) (k 7 15 0x24284dec91e3c48f1e4393cabcad170af4b92f1dd3d9195f2be2a2ff152465f1b294b7491906974792322a2f9ba4ba3ce32523a8494f4bc9ac145562547364a391e4ae5e5f50e9a28f4dbb8a153423e425a9b32f4b95712657a3c9bcbd4391857a5c97c8e4a99)))))
(br 99 (br 131 (k 6 11 0x27e8f8a147d3e1989f64d8350cb31f95f4fc96b907f23c9f47d7268c74ab07f2f9214763e68956cd) (br 126 (k 5 8 0x91c9c93a9451a86296dac186f23e87296af131a2a0a4292a531d1296ca4eb993d2963f09) (br 146 (k 6 10 0x45c8ba531317127c955cc9c4e5731d1426ca6e8fc245995a5191e8715f509465995ab98ee4865a2645328e3ecd) (k 7 15 0x1a6260da3293a6f175728491f66dfc0feb927ce66690f6b0875c8d166d5c58e7e294735c46937869439564fa8c5ca1243a3c4791f5c829a7fabc9d1f529570739fdfc2cc7e3b8a67f10e8f47e262deafa7f575cc80a423fcb496a429aa0b1f6693723c80c7cd984ab48e92d2ad9a84909475130be44a56b95184fa8da24a91d4251e0df1323d5b43)))) (br 131 (br 102 (k 6 12 0x90a1d2797cb4429fc485724ec7c1fa84559dc25c875c8b920c7755936af3042648b20ca12ad5ed1) (k 7 14 0xa7ac6b949c132935cabc264855ca1ca492d8ea3e23d2d11e8547c8f88750d0a7f11f264ca55a7d72505154b50d31321415631fa2648523d8990d64102932751e285321548120ce31d57b4438a4e568565268fae51d68b745666eb78731061a4148722e2b50f5905124d1721eb28f14638a7d7213f275784f9fa82ae4812bd4a45c2834d5cc84545395c95f0d3f69ed914ac1)) (br 87 (k 6 15 0x44b34346ae21c971fa8617e5e99136528aba4e15a6ea1a5e8fd349b97c97a87236892f2844bd375ca5ca569bf44bcfd17d1568a3cc1) (k 6 12 0x1271731321c24d1f5ca02508a34db34dd0ad26d9ac11434bc93bf4a35c8b952b643452f8fa4a1728bb45466e9a660a7c3053e8f))))))
(br 85
(br 99
(k 7 14 0x45d378986f95aa593a3a4fd2710a8bc64ad494c5a3abba4f076687e9bc4f242df6ba852927e43abe6fa2e6b843a66df4964e2b52566c048ea260ad34b7d5f6b99a14656c4c9c85f8395a1db343f4adaf87319c6f6fb5d421bc7f4fceed11a2494df2b46fa8d4228cef090a12545f529252b53f848a555e4e2be6f13daed9)
(br 111
(br 96 (k 5 8 0x80880c15422848553a3aa50d21e50a50850a9e5eb920a97972af) (br 107 (br 80 (k 4 7 0x3f4a915a994d4a523483a5ea3a4e91aa705) (k 7 15 0x404458871bc7e17c871192753d4748f5622c6f23f1e484b5c086f21c8fb989ab44a942501b29026908920447a65392a51934d5c15a4a8e44a9125698c8d68a12809ba5494a9304c8ea5295a40c8572548a580a128518d4252a103214bd724693a5494aaf)) (k 6 10 0x871cd271d09a9a63b570952c2a92663b2d1324e91d49d2aaf10249c4d63a94d24d24852f57ae44995f09212a1)))
(br 107
(br 86 (k 6 15 0x15750c4494a6e83b1de4624c8b1ba2b94e631a27745c5e2276f4cd270fcbc29c9748e5e83e3c425babba477f1154654a46a535f0a54a4994dcdf4f0671dc6363d2b9792fa78fc48d320ae0a4091a8f) (br 131 (k 6 13 0x10ab90562a96a46a3c17c3f19c9797a9e1175c9cc675791e9911e2bc8f4cd04a925ea792f19c45a2e995782352699a472b22d171dd1ed125ea795e5bcaf4291f19) (br 126 (br 110 (k 5 7 0x1b2484bb2f0be2987e37d7c8291a4bc7e851425c96a8f) (br 82 (k 3 4 0x675fc95a7b2f202af) (k 6 15 0x485351a29ca1290c15294745de5e5bf262ae93cbf5e2de6f0fefeaf89921467578d1254b92d51e139011a92f49c865cc5551cd928895cbd430fc5319c8f2fd3450d139791324d5e44d1e97))) (br 76 (br 146 (k 2 3 0x9ec8c97) (k 7 15 0x21a4ea3a4bd2f69193979210de33a84d9ab92f55d2d1a4d92f867578d9bba9493a8e4789ea337b59c4f21b2b97c8c55ebe57957a788d47899a2d9360d1348c89a47b712ec1a46db98c4f30689a4693d9c436af2b45e5f4d1935292e91a5f43)) (k 4 10 0x1354745491a0ac952d48d2a48bb752325e5e8f)))))
(br 131 (k 7 13 0x4f95eb946421c7327e3a2b445d2696a3c9f5c882a6a8f06d2f8fe9920a48d33271334f1378286653d374a90f1d57b444f9a23155ec10a323505609a225a8ea4ed143b74a509920d5e2bd4214262abc52a3aa7608c12863207f4cabda2cd) (k 7 13 0x24ed92ae968ee4a89399a5311c9bcb47762893a26c159529405ba49c9506e89a4eb921db29711e23d722469ba2e4492347cbc13f232264e8bbf5a20de91a8489897974331051393a2ed1608992ae158ce20e5e8bb0449d1711d32d166894a3a22697a0e2ec123afd62abc077978ceabc9d8a24e8524ea11dd9aa7)))))
(br 96 (k 6 14 0x1bc6327c31a9c5090614eb920529af89316c69214a1204fe4850146529978a157b5d3f2022c2a1a7b392a61a40a52df0e627d6d3f57235d2a809292e632d920e4061a9b902cd) (br 128 (br 111 (k 5 12 0x4b5354e55f4a52147d63565271334d62694a428f8a13753f93b1c94a5a2864ed7) (k 6 15 0x514b53665e3f95ed727e37b1c2475767d6f97820ef6c790e59cbd5e4f8a75bc9710eaf27e4e639278b927225198fb2c5cd2d47ccb6389957ab4a3)) (br 84 (k 2 2 0x2bcdf) (br 108 (k 6 15 0x8131caf35c638c72e5598392f6b9194a55ecb2c2449725d13e49cd783a142e4ddb092a525095089aa8699a5694a5edd1bb6d5e49552682fd0b69f4fd50912aaa64188751250284a26a3) (k 7 13 0x2745799a8110290a924a912334d718486c845790a818ca644f8de4b92d47d494a50925a65a3f2109f83a722559741639ba0ff0710aa76988bc844292665d7c1a52990cbc4990a7f14437a5e3fd04816bae4a99be585ae5858e225baa4a1a47c56a0ec720e97b5e3237c569be65b1ccd848994bcfd232cb37572a1))))))))))))
  · exact (br 138
(br 132
(br 104 (k 7 14 0x3ad25855f56228d2254994510d0afd4b59e925b7129c9374ed334e54d576e269702b09e41714e5351aadab16242c46ab6a6a268fa693c93528e44ba8a93290332edace935577224e70ac913ba4ae2a6aa2489515e592575495c95305) (k 7 13 0x2d23c969c2969414cab15846b9326597e1fd76710bf28a0a3c8ca912922f4abcdd4950c5ea932b4ccc8ce6c2195915a4408c248b24a1a736d272a1b3b61526a2137b4b1a653229ca928f93949db44ee929cb8385588535b5b0b224d2066590a4d49aaed6ba499499a0649d234ee938554682b90a1a6e17b274de82a8a736132241682a8d25727d))
(br 104
(br 156
(k 7 11 0x899fc9b26a2ed6e1777b5bd4b4cd3e187355449b2dd8f1f1475f91e4f89fb3ade4cd3baf863ced3346e9ed709b4b58e5498665861d7e3e16ea16bcdc09781aac93a1aa253d1f44c559a93b27c9da3f3331ca34d8811f4c12956edf)
(br 152
(k 7 14 0xabd24692e4c9172d4b12415a55ed89a49495753d649fc9694250d936d0abced0f3fd441234729692bc87f649542444899440922556497952542a09415ccd4524b95052d6f986324896391f5f9ae9b17232a5abc94234a7a64adc5d92e6196e2dcb187a0e27a51d052d285aea9)
(br 160
(br 84 (k 5 9 0x1461956260972d70ee4193d6badcb31ae21d6e83aec82946cb) (br 92 (k 5 12 0x2eca309a8e24d0e22d328da24c7f3e9e45194a5d962190fa52b0426f0a3e8da910eac896351) (br 100 (k 4 11 0x274551b4651c481264a113ac313a3fa44a5) (br 76 (k 3 5 0xc743d0737cb1) (br 168 (k 0 0 0x0) (br 44 (k 0 0 0x0) (k 6 15 0x274a10a3295224e9425d962cc9822fc35c6a32ac45f9f4c12449aa84f2274c12843cac4122849d2ec321638519452284910e2368cab12947349)))))))
(br 176
(k 6 12 0x27b792a496ae45ba6a2fccb31d420a3588a2c4a6a792e722545434ae0a152b730c8fa862de6f5396d2533)
(br 184
(k 5 11 0x4f447d274153daf89aa6f6b5b86bcdd2761aa629aa19dd2533)
(br 188
(k 6 11 0x639be5f9ae9b26e83d0c5094ab72c73513d5b9ae83aa44d543b3aea4ed354b57e3267a284a982d4533)
(br 192 (br 164 (br 76 (k 4 6 0x1368fb1d2725a82b7d07) (br 52 (k 5 10 0x43926b31beb791e4baad07182d71629eadccb0f23e982bb) (k 6 15 0x2e87a368ca790634ecf2368a238a747d284c12941fc9d64a446486413a63a6ca52849130d925374a96a0a3912723ebf37c5fc1d920e21aa7a1d135439945d2956217e9a8f251a269eb271289))) (k 3 5 0x9aa7ac9192d4a2589)) (br 196 (k 6 13 0x449529d93a4d543204aad4b25051949ea6a14a4eafc8fa8d4b44caeb42794f592324959e74a28d3d052911c5b12e49eb62a527448946791472231d0735e0b49) (br 200 (k 5 9 0x8f94265a06c9095dad2741d43a889d41cd09f6ba34a8394b58e865bcdd274f70b49) (br 164 (k 7 15 0x13d24696a6e838fe35d075493d59d4b93a6a4ed3526b5726a5bcb5274f7636d14b5b52b5b91f41d529d96752e4e4158344d8dafd745b90e58a266e67a2dca9697422c5134f64693a778550c50d3d48d3b1f8b3ac74757d354ed6b296afaaf43146639ceda24e9ba5689e94514f448c14a1a6860cca20e65da8fb9527693e1496b0693a9ba118f99aef445ad436a4ca3eb422fca359d4b4153d4eedb51) (k 4 7 0x19913b49d2b4f5924b5736d)))))))))))
(br 100
(br 92 (k 7 13 0x850ca91d8b226c4da52ac4b494648a849daf2aeab21766dc1cbf1a70f1139db7ed2176853346d204a5d886520451114cd1b5233128693a7637d1f26aaec3e63512a2818c8d45a1524b14c63e9bce4142cd5348529b916d49ad485194e812b28528448ad230cf25f97749328a15270a30b692466341) (br 68 (br 152 (k 6 14 0x2fca126e5397e4ee0e8f90747f4acba6c47d37891c4cb27637e5654d5d4f63e87d445f8bf83a6e87887cecab24d4e509974306db1cbb8387132e1e9ba3f35) (br 80 (k 4 9 0x40d7e60946538c741d27275565452759d24cb) (k 7 15 0x1512569a845c0ad232ca329cca1a8c093a459e826e9b49f2aaee04354f5621c4912c4cae95690bf0a52214e14974a258e7493d74ce8d4389353da898923d812fc452144ed366199a28ccda8934350524ccf583490c1624aba6f43a4e1426f434d551a4a1f79))) (br 152 (k 6 11 0xa734cb714ec1aec5bacc1cd91b6a7a1aafccb057676c2c3d7e6993b27d8e0e2208d22686a870d29d2456ea10fe669763690a29c9226d524885894ec72dc439364899abf5098665) (br 182 (k 5 8 0xd327692a8c7c9e963270b12769265949b4cdd0f) (k 6 15 0x1815340e953c9065cdc6449d5fa7a58c9f0231ccb2ff0aaed24489521e956244a9a4de44d49b34d8e5b9965fa1f6912b838539634993a1f59102b98aba87b557493e753da4d44a4a3e2de6f39)))))
(br 96 (k 7 13 0x524a49e4995444f4393c93233552a115271191a6961644fada9334dd3bc2ae44152d448d74dcab2ccb747cbf5083cdb59161496933495cce409b2d2a4ea5295950d512a43f84d4d84d54cb5124b4a90a4b22a4b917b49664e22e47a3e8daae47da089f2dcab2cc5bb1d4331) (br 152 (br 84 (k 6 10 0x4146b9956d4f496a0a8908f27c9da575f4dc66d3dae36e0e415418f9694b44f9b76b1b63719b9710a8f30b132961eb9) (br 80 (k 6 12 0xa49cc1a6d22c8c34f27ca493f591365999a5ea245b97e66ce427cab3fa6a1c9493893635d6e5994365843cbf4ad3943d1d3b2765eadda6b9) (br 92 (k 7 14 0xb726cd32aea89363d26a1fea2a185eda4e269b725129e41d0f6e52620e9b98c9adad972a6aec4c89ee6762ecbf44cdfa49ad07a34e5d132ee3e652764ec9b98e865449ddb4e247c9d956df4d9330ea3289b952573b2acbd5b883a6e87a1d3b2f5a72d1265d99536c5fe0c8fd7d3b3f89b064615a47a5ed352dc9b55937ad9b5615af411a65b824b4cbb83a6e2edaf05) (k 6 11 0xa72fc5d96e6b9a459184a1a6aa8aeaac89b544574cb35b4b2226b69195392885ee560a169caabb5150e5a89)))) (k 6 13 0x58499d3d5f30aa0913b09534715f656c25ed9fc8881aaedad0551184a15b6f22c4a1a4c7c2856e40962a0961524898fcdcd0889c0d1fb093ba89614dd9161682df))))))
(br 143
(br 104
(br 93
(br 149 (k 6 10 0x25d072dcc31235f9be6387d2a4c15b987492466196fa312e478fa978e6438b721d07499869512ea98c6918de6f986b9) (br 160 (k 4 8 0xa92e5490c36096691a63190c92a4c15bc0d07) (br 171 (k 5 10 0x871374d96254982b72329710e44ce197a8e91afc5bb1d07) (br 50 (k 7 15 0xbbad683a7c4fd1c4b9be83cbc8398f2330c54adc84883a9b2f48ca5ce53149e9221d2713e972470737d72534b341d236589f37cc789e6451d26cd896a98939789f9187f23cbf25cde24cb325d07439865bf6d3512f44ebe262872272a1695f1bd2330ca225f5f318a8d7561828a970891a7cdf41d33c5) (k 6 11 0x82a963865e61d24618e3a31c239b2c4ba4e839beb92626f98f1309351ca3dad3e464a944c47a6ce1918774dc8f25d079789721cc76193d35)))))
(br 111 (br 91 (k 6 15 0x97304b52a4a31f4a514687244610694a8fa489d4519826b1463c96a9b0b94b9823d9463e8ee52acc4a8a32c69293) (k 6 13 0x16a9329426f3b98a8ec28b12e6464d54a0b92fcca58b0a4abf589a6a8c18cbf9d98249a6c2764648ea6a389d224de25c7f4ee5e14a4da4f495fd1349acc14749255134de76a9a46c7)) (br 99 (k 6 14 0x4645bde49ca273d18659d442d4a5438c6a9a46304a54f986891666104b93e4dad50e6196e6b28e3d98259a466196e751464c96628c972cd869d14a358fd49ce62dca551a26b1) (br 97 (k 6 12 0x4d6ae4ba8ea32cc28e96448fe465453f64e9f09751d379888f60c3c28eae1ba96b786d4ba4e2a487de4a696660d453d3f8970a5938b3296067f43cc2358972067f43ceab7) (k 7 13 0x12e49d3e87ae44bd2e87ad44bc49d5d2e0cb49ac699ced479384dc8c8732c7ecbe06276a39ee1e126fd28f1926c4da747f51afc9793a13aa34fa1e2d4a33049d0a4609c493a0651d2470c4d7eb3093a5d3340c9549893518a559936296974cc81aa649a66599fd96126974cd62b7)))))
(br 140
(br 68
(br 99 (k 5 9 0x53985310a36da8e9193ea110250a64515030913b48cf66d93e5e932c1) (br 111 (k 5 10 0x41d310b9599473b126631bc98a1c2cd2643cbc60b6cc8a92bf9315257323) (k 7 14 0x9e07eb93297a9f28e4fa9c20e91a62b9384a54f89728d4e87b2c4bca343a763d92610e4da4ebb4f94b40d2725e91aee0e87acc21e51b04a5146a9d6d315390f0caa34fb0c17265aa4c14f94b49e0e49d4b28d4edb0e2989511c5315c97133b511c61227c6d93f3b1d505609571fd332ed0f708518a3ad8cad270a28f464d4f4519b6a730a9ca7aa8b2d42bf)))
(br 78
(k 7 13 0x13d5b429cb7618d24393695282988d25909348c9b21d7e34c9b5b99621ca763a844a8b3091234c67a4bc79b681a4f282acca73e8a726869acc9f43c204695bb2c5ba1ec329d2a21eb729cb32d542e11412860e28541918c2ce50f4d66252b244f56d29ce231cc9204fa99)
(br 93
(k 7 12 0x14a35075438b3978f25fdb4a2a9693a673d15120d323c9022947514499415820d33d09b1a6a23964a544a9523c875414bd6084db6a9eb05c24d14a60a12305c24f4a70e4754c9f44aa0a56d9324c97c1cc348d3230d52264cd7099470ae24c4c141cc320f233ab9228e51fb6518df9514e83d7d71a8883cbd4730f1ab9)
(br 83
(br 82 (k 5 9 0x634248132487304a5a66a2a72265026489960cf44393264a1379) (br 96 (k 5 9 0x931bd2f27c28e96878c993b0cb72cc546769796edf0852f4816193ec7) (br 131 (k 4 9 0x12ebf2cd272dc97b4c69b6c6db7cc7) (k 7 15 0x12a428fa61324438eaa138428cc7152649c2b30f643d08611344c90275c2b7a2d6610943913475288699b66198eb32fd6c37ca359ddc5c9022cd32c29b42d6c7b0d534beb654c6f4beee970c326ee2a08c7124873354228502284bd709396493921e75724bdaa6bad457331))))
(br 58
(k 7 15 0x2ccbf26c9f2d4851465a9364fae41ec795f9465a9664f96e6d9a6a113e509362dc9f6d89b6faa4619bec126443d664d8a36589f21c81c1db66981e52e51936a1214b519ac131e3890eb95f841acca32fdbe93)
(br 53
(k 6 11 0x304b91422d57f790c1829329dae35119630cd337d8d5c98431ca334d421c57e65cf43052e918a1bc834d2e83a4698a845e932c1a88c3192bf1c2cb9e8c293)
(br 48
(k 6 11 0x31c265be6d8c337c63a8509324c112a66982e13facc4f942409924c89f5496a52b2c839661fd0f32d6e27c8f2ddb625da66f83fdc4a9a573b57ea2b9)
(br 43 (k 7 12 0x4f98e5b97b070a149a5ca4a5e96b05231323346498e5e9349c8454379102388d328c9533542849924ed824c88526238a54b513b5ca05092be98b24c1264ff510b732cd350895709924c86598e5a96ea11e48127682b043c8b7509025a982e1264ff3d) (br 38 (k 6 12 0xb72f4e118263a8456d0748d425e94a8489d85a9314505609c2bf142529c2cb097ad8da24ce1838b736cdf6093b1875f5c4bda894ab9) (br 158 (br 33 (k 5 11 0x6f9b6b328460992bf32c2dcdf548f260895708c750936304e15f9967f) (br 28 (k 5 10 0x16ea12d4bd29479204991426697a4c96ae1175515514a82d2f6dac1) (br 23 (k 3 4 0xb318ea1142bf0bacb) (br 18 (k 4 8 0x524650c1324995998e95192bf1c2cb) (k 7 15 0xb70992a5be6dacca120a7094264afc70b2c638a50b7619bea91e482b04608d2e15990f34c41b1d4218270a54709c57e4c57b175967f1c2609924c860a0e5283a95b68762f906123509c260ce54549e92c8996070ca37ce21fcb3479422857e65844549c24c936386921fd065251e16e51b7cd316651b0cc74a86fb04c95f8a4d1d7b508e12945d0a5961b))))) (k 6 15 0x5299aa1424c9264609325c8990e8522086a3e96d50899328351047d0fab6a8465178992a4a11948619aa1424c912a5c942c12643060a9d9327f1cd442e49919432aa44c5525c9324990260a56a225)))))))))))
(br 132
(br 146 (br 100 (k 3 5 0x16683d4483e4561) (br 200 (k 3 4 0x17728a93c1d23) (br 190 (k 5 10 0x1076155b585b168430e0491384167815e571276bab6a72b1) (k 6 15 0x5b88230dc5a1273813841c48126cbf588fa225bd549515c92227371163a10e240e04e13c8a4dc4e14e55114e943d1c2511321a499388ceae5022934b48951708a8a72b6afc8323ca722562b5)))) (br 74 (k 6 11 0xada47415353929ab8d443ca0b792829caa2bce459d0e27e9c25452f515374ae0a3847a60571544ca3c9275ed5752e8349) (br 68 (k 6 13 0x5442c552af9fa2beb1c08be994b5416a24149a3e85f8fb7d415c3490979fa93a6f49ce8fb911c385292a2a9a384fa26b0a2e240ae491264ca3c95129a59ae60a1f56b61) (br 176 (k 6 12 0x1e4a9294210c441534810ca14e6541cfe498cd5d9414e76a6117a26de416b3b83a9b5115b598b583a9a75) (k 7 15 0x651627ed7456e82a495d2e2add04b8ce5622c7936d2938d0cd52efad289597f955c54d2f6db512829ca921756da89f45e87f56e82ccb12b8971aea722c4915058d0e2488a25ad4693b52922dea9a5f6da8865282a8a736d58ea44cea2cca6e24693b4b51a4a8ac4e7458b1a3a89a3e941624ca97a93d4539b6e44a48beac672a2b22324b5065d9536a379)))))
(br 112
(br 156 (k 4 6 0xa12542556230ae448d76999bf13172a694303) (br 152 (k 6 8 0xa12544a92330d1389152a8a1f79226a88895454b7e8b144e5a5ee1eb91525a942a5982a89715b65b49) (br 164 (k 6 9 0x37c6fd2c4be0ed32ec9b8b9699be534c15dbf4274b12ed6e16e5cb2e0e2e4896fc0c7e95f83c9c589422ccc32fca7246df0d45da066f935132d) (br 160 (k 5 10 0x5e5b5268a95e4ca40d0743edab91f4bca54938d330e1f252f33d) (k 6 15 0x3239940d0f41c5ef25b92fa5ade4c496e5f9991679aa9695a669da5f511824d4a8ea6b72d09ab6b12bcd345ed35ced1573611795468a4cd374d57187a272514554571c4881d46f33d)))))
(br 156 (k 6 10 0x1bea9060a54a11f5936d28e1f4a15ed925cb4c1a75b5ca47352a292ac20bf5bd6caf933235ca7a176b760c0c2dc9b2fd429696a2c46116230de48917f31263615ca925e452b42c2d8450d2592fd) (br 152 (br 100 (k 5 10 0x2f75144d6157422702d8854a75a12c4afd4489ae9a5575575466a57ef70f) (k 7 15 0xfd4152d2ae64c6fadccd1d4899685aa5afda88a8b12fda590544e6636c5be3ca0cd434e0e44dee1eb91223f50f1aea2538d332cc23a86d8d330ae562a11624894244a26545fb4914a4ccfd4da4a4492a21e26d2b539777926641e1e7516a82a25515caa44b4a1549515ca92c1)) (k 7 14 0x2a52536a3136d6d71accb52c88c2a889b92ae4938b181d242bf575ed4b49d45928abb330f4ce7a2cd5d58cd3182254b928562bc8a14e8df44c0cc09834509d244a950982fda485c934850cd30af24e962a14f42aaba22606a298d275fb49b0860a9b255b53d0b5acea5d7c9981a7682895d7d3b113057ed26a2c9)))))))
(br 153
(br 93
(br 129 (k 5 7 0x9b304a5196a190997afc55ca6d3e4624ccba390e2956ed7) (br 150 (k 5 13 0x2466b96ea398e9bcc54116e4c68e9bb44a0de5614bc2f6c1294b39798e50e8f19) (k 7 15 0x15316655d1c60962649c32f1be6b98f2314a53adc466ae51d2f48c4c4a543d5dbe25f5714d432ce92b7c8f63e4e37d3e26260a46df4bd6e68d674acb48f2bea8249632465fa89d5c91ad2848f2305438cf1c2dd23aba4e97ee4a8ab22963298a139d6ba4c49d7e5ba6e14b2f48cb76b8d12dd8ecb12356cb38c9195486bc658258a8215691b5cb731e62464b32de12bd)))
(br 88
(br 150 (k 5 10 0x5846fa9e63a6ea393b51e1f3121f4130444a8254859224a9989a2e1) (br 129 (k 5 10 0x1279c90d49612a0afd4743ce1043918a2385123454a60b5c50e724e5c2a0ac29ea4adf) (br 94 (k 4 8 0x6f9a65f9ae63cc4b4952e110f35cd35c91309) (br 157 (k 6 12 0x1735130569324638d7869fa82ce4614d12bf133f5bea79422c3692a2c987969a3cc456d3d879be93d0492a8309) (br 80 (k 5 10 0x10f4bcdb35c5b9b6478acc9d414c57e44d4f49d8e6bd5c989a39d24e2feaf8f) (br 73 (k 7 15 0xc194da3a463455197afcdb262b3a9eb0a7a89a4adf14186a266fb5c36e6284c3c2b2a09a7275f9b6495be878ab9fd2f49cdf43dafc70fe35d676f92336e4e97a1fb917e4f96e6d913495be3465e425ae87eac4c5516f8db87a5f9d0abcc498a24d1495be699b78f) (k 4 8 0x2830d675852736d5846bcc53d)))))))
(br 78
(k 7 15 0x89255250638ab6ba851236863a856618ea150646528b34c86f9972329593190b76b863a274743d4243c9d94edf4dd933124e87881accb529cbd6f93148c896bb842cd6954d7da8a6aa2a82708448c7511848f1e4712464a31cd7496c3090498c643c9d0f5f93e9b819d27dca4c31135376f89f2ac992a5ae32d8ed1)
(br 68
(br 83 (br 132 (k 5 7 0x811c4913842f633610bd5f9662f4856bae46b98f0d) (br 112 (k 5 11 0x4bd5751d3749cb30bd4b72edf35c6597e599bf131be93a6e979666b98cfd) (k 7 15 0x37d3743cb32fcdb2a2989b65988520dbe25ebf2acb336cc716ad749d4216a59b7ccb17a669965ab5d524cc646f95613e55b7e62598389bf196b98ec11319d94265b246081cc7d60902df12760a62bf35d26428bf2cd3735c4fb1d424c4c92a59739))) (br 111 (k 5 12 0x1192d4ab27ce1264c9344928af2717e7097a871824894a5a9925e99cd7) (k 6 15 0x40ca14ecbd32e4eab8a52cc6e2b90ebf16608f2715d7e9f12d1e5464d883659324c5565097e2e4bf9c8bd2fdc21c4e14361228ca52aca96892b25b4d1c582d7)))
(br 63
(k 7 14 0xb31b47b4c468a122ccc129464cf64ebf24e98b6cd327c49d7e4f96e4c59669c3c4c4a54d5a249d361e4692d470aa4d129566df24648d523694a5344fb7d82d715343d4759dbe97a4e6b8e1255194c4489333d4288992a9ea4a98ceee631d274bc6ba6e97b4e3056a70d5c70e746397f8f1af7350870acd4d1b464cc5962b7195049bcc65aa7)
(br 58
(br 83 (k 6 11 0x2e4a126567191b54d0df26cd75484297adf2fd0f4dd733104f96c96a76df8ca625fa7263b046b9965b8bf37d82342beb7ccb3d8df59b8459a9b09) (k 6 15 0x34d31304439a22ccc193afc98a1270893afd830f1a20f25e90ab33047d3449126d6e1b870accd13390edf05b5e47137cd191a9a43c71534df608dad7))
(br 53 (k 7 13 0x2a24394a93a7abcafc9f17e438c15bc3c3694a0e3511853d53582d716e608b74d9ae5fb7c31cf61c264b7cd717e9ec3d37988508e28490264c652b5e58d0a18ca7298902489333d5286f17a9696e9da8e95b7c1424d18cfda8a7abf31d82a7) (br 48 (k 7 13 0xd321c69adc3694a60b5c3e94a2f4a9709322dcb3689aedf2621be63acc5c5092e481d0a944ed2d6f98ec11be8798f318c89ba1e6d9be63acca0e154d0df5457270cc4ca099599413248152983191be87cc435d266597ae19e8d731c5eb7e56a7) (br 43 (k 7 11 0xc9565090d731d8291c649194a26491325be87864b7c9894ad71ae6fcdc8cc3d4f790c18785eb05ae2cdbe10f436631926265262bf26c96cad4f510bd2cdbe2f4cb6b9313261e183194e531272e13254f3d) (br 38 (br 83 (k 6 15 0x7b2ccc11f5b5675852549c9970d49417a96a76df31cd760c64325be63a1f312944c57231d92848b3708b354de41aec12963237e6230672548732ae63a4e97ceccb649c33d) (k 7 15 0xc93455949468c2416edf2b2d76094191c6469946608b7182399a72721d7e2ccc14c61e29b230e2a6b046d6b8bd2cdbf510c148e3270a120c12157e69c9c60a630f0da98b5cdfa8e841932721d7e4f825582669463890a54adc689c292c9c876fa1e304a56bcf4369662f4b748c6d295ae2cca52f5bf79)) (br 158 (k 7 12 0x26481142a52765eb0465ce487cc489b8450996c917e57ece2f89159d4e40cbd3390e27681afcd336c345238ca1adf9384390689b7e9e0a727dbe50a9ac16b8609a269ce46096652c665e2f4528d7609031932436d8264cc61e93) (br 28 (k 7 11 0x21e3464ebf1a27e8cedf2461558236b5c1c26499a48addbe1b4a56bde42855b3d8da5994a2dcdb1ec6fb8693a1e9798c284bd3188497bf6a2a70d7709a21c284e5c6088418e33d923270eb4fd346a38d) (k 7 14 0x32c852863295a3c5ea5a5098c97bf40c6e19a22d91e399a7275f87b2ccc187868b054d48c68acc7b6f83884ac148c6d6ba4c10a488e6bf34e4e8786d29ac16b8c9384d1495be1be93a1e6370d2f0cab9a568f3f54e43)))))))))))))
(br 158
(br 93
(br 129 (k 5 12 0x304a50d13069f2329e8718252adc21c8f6ba5c9f2ccbf4bca396e16d576095658a5f07) (br 94 (k 4 6 0x8db8505544384c193c6531) (br 101 (k 4 6 0x465414c46baa439b445b97ee1) (br 164 (br 66 (k 2 3 0x60a7319) (br 52 (k 4 10 0x11b464e172468ec56954460a3270d154b18339) (br 45 (k 4 10 0x4dc97a8e9ba575758d5152d071238ca0f27) (k 7 15 0xd1075609a33924e95d454b1a3451a31b112e11236f92e25c9f34e5e5b9ae5160e931a218d71534ab609c21526e639192d4c79391931e8a304c98d84770a96230b5124c793ac6abb62b4aa2a58abadad731e72311923068214b60c9d398c9c21545d688fc24dc2384b19ca96a88529127f2ae499398e3868a4d)))) (k 7 14 0x24e43a3689b7c974bc9792eb7226d70b19798ea1a6e4e4e150460966adc664e8391941e8a20f318d82c6732f51d4b50d2b4dd2741cb64e4c752d0725f272dd1b34d5c0b38cd5d8228689a6f579ca3685)))))
(br 83
(br 112 (k 6 13 0x12f83d2483d442f2b4a0ea4cedbea19af19312b8932a08c0d5cc8d147f2d41f4b530ec44909a5eb06325454520e6089319a4c9d130c15364e6b9bea1a969ba2739) (br 140 (br 156 (k 4 9 0x50b22b8aa256d5f60c9d4352c979bf13) (br 162 (k 6 12 0x12744cd743f02a11811254264f4450f04a4ec4ab9425e8ade05b16267660732bdaa641d5344e92c114960e44a9927b3af751) (br 165 (k 5 9 0x6f5715d5511839918655d6e283854d57141e7641cabda68e5d52541ea70f) (br 168 (k 5 8 0x13b35c8730c52567214c7ad8c7bb8cb55cabd260f27) (br 171 (k 5 10 0x135668be52ced131be871824cb5c2158264932c31022ccc3608c2b2d675ee8327) (k 6 15 0x25f5b4c5070bd5ceb65c67618359a1a82a3860d6e9256d49b3abf272a799060d6d4393acea9dd43f98250d756396a16e61abf43286adaa64cdd52587d8d69)))))) (k 7 15 0x1572142896b4918ea131a838c1284cb8da8a16ea15cc50d24699be9332e72a8b250f0bf37e36196435539db261f4125e2c4b497a6096a50aa61e30551ac89d99616955d4b9ab0b3b1859d98d4d2af02a8c3d924bcdf46e7331)))
(br 73
(br 88 (k 6 10 0x48c868b5839232721a9c8d734dc22fda3031be97898afe0e4f87f16d664bc68b7d6e699471b0a9989930f) (br 104 (k 4 7 0x1272a49892eab22697accc332cd7) (br 112 (k 4 8 0x2a4b52ac9b2ccc30fa4ab7c6197ad7) (k 5 15 0x1c45920448d315f97a4d952519562fd665b907698976ba84990fa4a9231ed42c9))))
(br 68
(br 88 (k 5 10 0x272c924e9aabe54b32a88df31e72d11514d4712a61e9ccc4a8a96938a4c6d7ee1) (br 112 (k 3 4 0xb4af459c1cdf) (k 6 15 0xab2cccb1ecd78ca8561083b2543490c987a3731244710718ca646f902a90cb37e3637e0687aa22a662d1)))
(br 63
(k 7 13 0x32c9b35c5064621d2a3da62a10c737e4628898c6e0e3d94ac92641e4592a56698b44644255b8b76b8ab2a4cd1dcb76fb844a9a23853125f39508c94c50a37cd7b98979531babaa218268d245f9bf7321557939313461e2630f9d85ba4e87ab66bb4606b1)
(br 58
(k 6 10 0x16421c9b5b9966ba84991525a9865e8e234cb350b849da928199631ca950b44a4a725246fc0d274e5c24e66225582b1)
(br 53
(k 6 10 0x1565b9a663a841ed2350b24990a93ba0631d9650b445b9a6619964a8e2688b72ad42e11a6385424c57e18263a5525195316b92f27d2743cb72fc93b1da2b1)
(br 48
(k 5 9 0x16ea120438b84910718ca64659be4653963b4468b24988e24ed2a4c5422dcb331da2b1)
(br 43
(k 7 13 0x97414812554b1ec43e32b0aa2a489b9cb4415187a86328dcc4912644b93e4d824add96619074c5ae2f5bee117e689422dd96c9127a4aa255e7212224aa3495a49292b39708954947160939988a11428552592b1)
(br 33 (br 88 (k 6 10 0x344e10ccd25a25e86fad349708a7a84bd98c6ca4a1a688c75090b3912a928e27097b68c0c344bda0a630f) (br 112 (k 4 5 0x35c4793749ce2b717adf) (br 104 (k 4 6 0x5590ebf31c3188e38c3cdf) (br 84 (k 2 3 0xd737d31) (br 76 (k 0 0 0x0) (k 5 15 0x81892b4a1ed8c6464d0571584a0d4471205392728dcc491)))))) (br 163 (k 6 13 0x14112743d4264932c890743e831914254932b0ce49ccc450a06d11ae98a0e2f5bee111ba4881d25a228463b46721c5825e95749d695e44ace5c24e662b1) (k 7 13 0xc91526bb446ba0ee119212ad72ccbf70a6268ac440da2250d7689c226ed736d62391424c8a11c5c22859240ca118f5b688650d72fdc298a847121e5b9666f98ed11423893b68e5c38542388df31da383588bc688c37084b9a75728cc743d6217ec91aed11ae83b842af1b6b98ea8a9683a4e8196987ac6b64d))))))))))))
(br 163
(br 93
(br 94
(k 5 12 0x44ac3091e59111370963491c47d3054116e4b50348cc16b9236f8c18398f1925a928fb31)
(br 129
(k 6 14 0x66962b9848fa257494b52a86a826092b14f4bd0f2d68866cb5358cc1c25da24dc9c1bd266196e4383ca4c2fc8c5730c871fc6faf92312e931be9e41ca5534a6c9eded7)
(br 101
(k 5 8 0x70a4ebf15252add3713e4c9a2549930717298952275c2d716ec7)
(br 150
(k 7 15 0x5cce4268bf2dcca546da20a7ed273ac894938b8426c87264c3a4949549515c9055f4b759d9120f51bc84496349ac94970979546829cb445b97e63a6e5bd6352d7b83cc45597b63535b4ab61a2d38e68724cb72ae0e638c795a4f19)
(br 164
(br 73 (k 5 8 0xd3246df1572d4fd5fc9c97adc44e724ad6f25e124664ed72de306baab92b4d63707) (br 52 (k 6 11 0x25cbf2c698aa2aba723863693a1c8da4e4b97e63c8c4251b6fa6e9392e2249d1d45492a93ac5514c5ae8398eab0874a91e4d9a6b7) (br 45 (k 5 8 0x5bd5d635745edae6397e6fce441ef65f98e6fac70916e4398727) (br 38 (k 5 10 0x12f564bf2dc5590ed74dd07162c71c235e72a8886d5d7b1247f938a31fe122e4c97e98e85) (br 31 (k 5 8 0x3625a1c83a7cb748c6b94eab0c1a8883956b94c5623a86b94eab27d1285) (k 7 13 0xa8992511c464ac48daaea8a4e9c9fae1305310b397ab221c55c9d7e26d6e0b14e88aab21dae9b9093f60e16f8f639dca88b9588ab4493a1a238ac551274849579ca24ee1512330cb72fade978fe2949d21d7e41d3e17eb11d49d146a7a26978feab48c93a7cc32dd0a231624e8ea2ac4b30c9f44843b5c9727d372dc7ec1cc7b1cee31))))))
(br 66 (k 5 11 0x4253949ca89325899270a8235d4348cb731e725064e8dd5c2b689aa69ad5e3381) (br 73 (br 192 (k 4 9 0x6157959d5b20eabdb56144d2525e89a0f31) (br 199 (k 5 8 0x84cbd2b49d0725697a72a5a4e8dd5c55daeaea968d93f13) (br 206 (k 4 6 0x93c64e146c6f96e83c245baa331) (br 213 (k 5 12 0xbda6b274bc5bcad1328b070959672744d1b5fabe9791b8396e2cdbf57) (k 7 15 0xbf29693b5c5165e4964edf28b07059afd5f9388b89a364b8d335e5e4bd6e46e0e49d2f41d256fd5c84909615a2544e18c90737cb754489ce6626912748dbe6ba26839312336d20e8dc955b44eafd51bedb93593af62273928641ea29ac64e1ab89ad5cdf5ed4b4e663c7))))) (k 5 9 0x4bd2325c5f92eab30c97adc9190e5198643626d72622263258b1d07))))))))
(br 78
(k 7 15 0x285250c735d421f53241ca564c642847187a7244a6a37c65c3d93311124e52a225194e66244e92e112a9d93b2448f9297b090a90a9829fa3094292ce50f989c23893231c4ac94bd8493b20650b5c9f41d0f2cc3887125526189034ec9adf31da2b1)
(br 73
(br 88 (br 111 (k 6 10 0xe14c6924c527b0a24968210dc304a9c0934a523e92950be2246d264a5a49233887f23ca94ab445f495326129c883d263725) (br 107 (k 4 7 0x47a8c7f4b44b5474b2126089768c0c3f8b727) (k 6 15 0x14aa12541ee1eb926ca59a6478a68e24391b2da2c3be8c478b64f1fa9f4ac2dace4e0e621d2f1b12f4b34e0e4c4b4b8486c261ebf2129c90f9d9563057adb))) (k 7 13 0x24f49282a8ce434e1e839ae10e449570f64cc46489741d025a4b341ea229507a095156434d02a950421326622ee83d8541544699bf3130859c9ca310e559665bc3cd350c648d9369388da6ca96f89b54c51aa6bf5b9660993253b8cc3d8625d2737daec12765eb22c089938a821f489255251124ae05414350248c247e86fa241b9fa973061e6b8c125cb393a5609a7eafd0583a26e1))
(br 68
(br 83 (br 132 (k 4 7 0xc730c48902589c33b16653586850e661966bd) (k 7 15 0x96b043f54265b247e95328cb330e5a9c90f549421ec9f2acc36090f64cc41133fb1d4b27e769597e97896a76c32cc55b1ccb87860acd4330d5193a0e1ccb328dbf19119938ab27c8713eb3aa6c3879460e659aac8728dbee1)) (br 99 (k 4 5 0x4c48da5a7f49c68a12fd) (k 7 15 0x4749c7f14d722e49581aac5ca4a4a9cc7e952939ec4fa6c5583baac6f4bc873983d84e2bb7c7749c9791a26bf0e15ca4a4da8c93a1e4b9493058556539584d14c5256f90eb31a24f90e27d2f48d4621b09304d13d91b37d2755a62d71512d5912545ac950d84982509923f662db)))
(br 63
(br 88 (br 129 (br 104 (k 1 1 0xdf) (k 6 15 0x1a693accd71c29cab6a18e1c2852b7d2f2ccd32dd2735e92b944c1c2b9326927127264a8435d2f49dc2a095b9cd84849c255992879670d)) (br 150 (k 5 7 0x414fd5cce4a4b22e110748ca5a4aa7310d24a8eed1) (br 80 (k 5 8 0x31d3735d071c29cc6c639aea8a82689c3271c30f) (br 66 (k 5 15 0x2376b0dc8f44d2a254c9ceb0b4910444e9265584711fb3118f0d) (k 6 9 0xd714c5994a3ca26bf26c9ca121a31b54486ce527a48b9434d1ab9a435d6e12a92cec756d9560e24ab6cd12aeae77))))) (k 7 14 0x3244b58283c64e14244b6629c8b4a72a1264a98c8972cdc2246137925a65894bc8ee34d421c24cc64c965909385319da5a23260a0e98a84cb4ed2dda859a5a60a0f1938509c698420ea126481645418c9223f6622cd0725dc24b4a49c38d0efb560a127512d4ee1e639aea19315a54d9785b9b6d383a4f51))
(br 58
(k 7 14 0x2b2a089721d1335d42409075c933192265085fc3d73310a32ccdf44e3292a9244e722054198b046f86a609a659a0e13254b0d2ee109a5ea92479fb091a618f2d44d0f3f66213e8b26cdf20ed335dc2206c897a42ae45998f0d27725849492850368982b1)
(br 88
(br 104
(k 6 10 0x11b49d0324e8790f4bafcb30fd28d0f2d65a1672dab8a49a67630a9b23c52ae4711365ba5606df262939097e96ec7)
(br 152 (k 6 11 0x5092a4ed575cda444eaf79564a91131cdae3f58e6fce4256fd6f98e9ba7637d4b83cb4386d2b0a823f6b2649525a4a99a8b3bda1b0f) (br 80 (k 4 5 0x35c2de722ae82c921e25c9f699aee1) (br 146 (k 5 8 0xe3094e42d612606369ca274913984cec1726584982bd) (br 134 (k 4 7 0x4e4e181a76d7272a5a3687afcc7) (br 176 (k 4 6 0xbd4b8bd83966e10df49cd756e0739) (br 56 (k 5 9 0x64d0481a770903723ca50a58190ab9849826496b49) (br 164 (k 6 15 0x3c91e52c25130bf2653669ce4e1136838c91a57eab84a4886e57d515ec4924557b594a2451e8998e950d24c9c2488c93852a590c7849c247a261c285264911a67944d7265) (k 6 12 0xd0aa2daa830906bc0d2db696d196a2dab855913ba79365fb6b390bf9c8d7849c25ee4496ab39d28385)))))))))
(br 168 (k 6 12 0x10d35c4d662a6c3c466d22f7195266260a9a3b8975fcbc609663f4c943662a6cac4656630d4360a9b270ab2ccdf39896996872a6b736da707) (br 188 (k 6 11 0x122c92e5091665b93ee114a4ba72549395c854c3d1b3f592848b3709346597a968949c869a848112e87a663250539649397093b2f61261) (k 6 15 0x5d4e572609c2851ae55a9a82a8470b2cbd4b42848512e83a5ecb4ed2d12d60a0e4d1724c8944b4bd60932398c98132d3b648c9a48a4b054d2cc8c985c22f6138d))))))))))
(br 93
(br 183
(k 7 15 0x5252d2f41a32f96a062972fabafc68adcc753c2735729cbd97a064be4ea7b5c4b64697c1c96abe5ecdc5598640ca7145a4a5a81ddc73123ab93e48e8a5ac9d7e212d126d6e2f58e28b23a78345fa8ca132f53d0349dae262a696660cbc9697b236f94940caba0696c8c91aeeaf90397aaca4a0696ade0f51)
(br 188
(k 6 9 0x13eafcdc2fd8f53e465babf07070afd4f9194f95abe2af2350dbe0d196a12a2a0b232465bcae0f51)
(br 193
(br 168 (br 131 (k 5 8 0x4ad4b50cbd9a693909304d1819192e4cd96cbca4949505194c525cca1b23) (br 111 (k 4 6 0x29b2f50d2b0c9a4ada92a1b23) (k 6 15 0x86c8c21349584d14ad25819a6a5882d5d452d64f2f54c29ac393a56a70fd515092129c9974b97a562af2321cc381886c8cc32ae4ed709f30e4ec7))) (k 6 14 0x61cbcab1492e6b0cc443512a6a470929249b465ea78fed72925ea7c91abe4b470a635734c4fd2cb3e4c3869268a631b97aa640daebf0c357e4e9bb1c4f92d4990e57d563f5195a52d64d4b34e5f07))
(br 198 (k 7 14 0x97a065ea929aa8b09304abadad105b9c4813065f1917e5b9096bb84afd053714d29ab766d8f93a962de565b4c8d250d49646618282ab8396649563bba9b2752c92c8ebe40ea640c4a95f2acb164d2484c94c10c396a1248e4f193865f51) (br 203 (k 7 13 0x14f25b2f16e6ba0e63931344e15fabe6752d40cbde49d48394e30c44d7e6bcbeae5ea244c65a2625bcbeae8197ab11627090368a629d15f25a658fdabcbdae4f85b9a72f53881cbd7e6395321b2352d434adbe2dd5757d4b4ac81a632f839032072f26b2330e4f51) (br 208 (br 168 (k 7 15 0x206b715758c37c9d7e4f907a794f6fc8d4b20e9396ec7cac93b0c599a628b2329cb330db33b8829c34942971414ab53526246619a74924c85c0923659614665a5b5614ad0727cb7496072f12d4650940e5f53) (k 6 8 0x186b5d3c63e9e7f24e9f12791afd5320e698b735c93a9e921a72752d962333949d1bab8c12c4952928cb465b2f)) (br 168 (k 7 14 0xb1415bf230d791923a1afc17adf91d3cab94959d0995a975f29ea1c0c2af43505354c468a832d91a962de57071a2988a4926b9292d1143b6a932d2f5fa24c855854b32cbd2b659cb6325dd4d2cd7b61cb734cdf16ebd8487ed2d454b60e4e561345251a3072de072f15ba499621b2357ca0ddd4d2be43c1eae2dca19a72f30c86c8d6a41519a28d12c5193258f27) (k 7 14 0x97d8498ddc5fd2d091329697ac71ae4f98e8392d214cb539315e852d7e6bcbeae8914926a7ed5cd3978bf93a6e4f92357d2f8398e25e47b5d6e5eac4af8b7a7868b5cb741e5e25531344b34f8a0b457e9d))))))))
(br 135 (k 6 13 0x9a32ae489255254349d9b6a1ab21952d5c892cd6d254cc4c115d9db2492a1b412769aa5e50e4b092c25985f98f3b52d41ad8c1b5f3b49d2fa1a1a324b94b662d1) (br 147 (k 6 11 0x48aae5a88f64d25412ae5a98ed117a68a762d6920cb815b6fb091a2928d158525ab8b336cfe195612252548c0c849124c952ccac305212a4a56609a2536730d) (br 151 (k 6 14 0x92b06a9a463f696bf04497292c2539304d15fc0ca3142b0a4a98b4c2cca72e692b08b3534b921da2172fd98a4adf2063f53169a5b07092d5ca3848e6425bed7) (br 131 (br 150 (k 4 8 0x60d4d4ad234ec9196e63b4541262c1) (br 126 (k 3 3 0x16d5845cab331) (k 5 15 0x254b9a49a286cad4f5354b5045ccd46fa973b4943467692a929aa962fc9134cdf23e56a1c0d31))) (k 6 11 0xbf246a7c0d6f4ac1834f81cec9dd7d4b31c306a7d252591a961a34f585315267634468a4b0940e56b3898cec84caebedf)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 0 := hmem (94, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 1 := hmem (149, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
