import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 1), (131, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 1), (94, 1), (108, 1), (112, 1), (110, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 1), (107, 0), (149, 1), (140, 1), (143, 1), (131, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x20040400000000000000000000000000, 0x1048249ffa0000000000000000000000000000) := by
  exact (br 145
(br 107
(br 128
(br 159
(br 93 (k 6 8 0x23349494bd2322fd2fa891b4359a32e4a63047aae922d8ee57e06571321b5655597a1b47fa98992acbde895149ce12ae1a93) (br 73 (k 7 15 0x13abf3341d6be4cb04cb2e44baf4275469392eab15f3853b5f99a28d2725c675593b1d499608cd535726586744d7b8b172609574cd7a4cd561c29dafc993349392e33aaca6ae44cb04cb266bdc5f449d9c24c9132fd7a13aa34cc9755f0c558e132cc15448d26e9a384d132cc15448d26ef249cb9228b92d8e30d06d4b8bf2e4cb3fa6753) (br 153 (k 5 9 0x4ec9b2764fa8c5e8fc4fa5e4b32c27e069d95c4d93e51a6edb09d2c4b531e9231d7a65a76ab) (k 7 15 0x398994ec9e5f98e9b28c4b97b2d6365198eab2be9d8cc31d56308fc4da4e5592c46a32a9b6c558894d99651a7c1f8462d8a13b8c7c78a349c5b31e92146b52e4bf818385474749e765729a9d93ba38bf31ccbaf8b131cb932d3e57c3631cbf198cd31ccb13eb91f8bf1729d9969f258b1334b931cbf2b86096aa323c4fa5cafafcc717e519cc4ba0ccb318c131ccb2e4bf70ca6d4db67f))))
(br 151
(k 6 10 0x16a5349d4dd47090bd67d3984aec55d395b8b7bd9654f63221aa0a7298d349ccf5c31b16e4f873499961246d2d57663d572729aa7a4a32d572eca38c93d535578d94d4f5255061b33)
(br 167
(br 141 (k 5 8 0xee6593350aacd3b2a992b22dd9a5897ebd2ceb6a874d063c7aa6b3a06e1) (br 161 (k 1 1 0x127) (br 166 (k 5 7 0x4ec4c6c631eae54e670928270abe5766b03133af93d9a96f15) (br 181 (k 4 6 0x15355cc721b2722a9aa9258e7a55e7703) (k 7 15 0x40c8197b330fe70b2c3860663ac6a326693adc8caeebc96e36cb15e9374c4ea4cb2a4cdc24ce775713d4d55d81b0e6390331e4e40e66465310b747cd6afa72caa09279ba6240d73998932dcdbabe4c8c9354f6064c6138909f93a064c6664249aa6e9dc0cb736eaf7f)))))
(br 155 (k 6 10 0x9b31cbb40d270d6a38ae99a7c4ef1e7f1561fd364f9272dca4b06a3b870a68dfc81ac6a396330c8326cfeab98e13f0331d5736cab9988f2ac9b1fd775f) (br 171 (k 7 14 0x995353b29b472378f2dc51d7744903455368c9a22c4a3464cd26383206db44f1e334db6ed5944f5e40cdb13668a338fcfa3c38b1ebc931147333a84daa7395053320699add5134e61aa735a691b49d337091b31d034cc935e86dcce76bf17b63e4e564bf36ccba8f915d4499962f97f83818bf255135d87b32c8326cc32ed8f5f) (br 175 (k 5 8 0x99b1c9c9599ea77030b59d935ba8cb362bda670319b199cc9d53) (br 179 (k 5 8 0x1196154d266638b793afc998bd60cab4ecbf63e4e9f) (br 187 (k 3 4 0x2669f5fcbf) (k 7 15 0x24e89e558316289af493aacb1a068d9832baaaded735acd3b3ac4b26b5d8d3b93e3c5192e1fd1963840f4e3796f634e56b4cd3b51cada72b5e7e4e2ca5ec6f1ebf2aaaeaa62fc7f8d939605594ee065ec9ac0c51ef62793b81afc2ad3b588975fa26aca7e4f7f)))))))))
(br 138
(br 104 (k 7 15 0x54549504755344e852a746d435622c48221aa0ac49e4e4ba2ae99d3d27358b15a509465393ce0c4f8754ecab58d9c50939af8ea5b50da68a6d2551464a6a1b414e70649d3fe4849a7681a5ab9232712329397f764e45097286c675a464710e29b2dece1d53912da4b1636aac9cd7f3ebf14da4a86a8a324fd7d536733d0abc9d352a6928c9355367313) (br 132 (k 6 11 0x2e4612a42fd5936ea2911c4af8a23aa9ab9aca5ea042be28a9a4297ab9408e3811725e94d2acbd56912545255661a5a692b10a7e0cab5361a5686691a4e9d4bd2ae3341) (br 140 (br 96 (k 6 15 0x50c86d5d272b29ca7aa4aca2b9653091244d3d335775f2aeb2a92818b4284fe308d6510fa2ea7a669d49993f53d4669d0dab98f3b2ae9998ebd) (k 6 10 0x2f451977214db28d735114a5f4db2b4cd2f573410aea38a3498cb2dcb93f8a325c5597a9d1fcaca7a75d08aba9f356543f8eabcd676228c9e9fc75276820fea0b357559d594f44293663a8ea2a1)) (k 6 10 0xa12a325152a8c34b907d92a92a69254f4615091226f5f0c6afa77432dabca7f3515a49adca95cce49d))))
(br 88
(br 132 (br 153 (k 6 12 0xc7a4eac3108c4d16c28d0a268b77355ca0931a4ae6aba4c434c6a08ea36e9a4953270c0c56972bd) (k 7 15 0xc649b5ea0d25032f4534d64beb64fd2721aa6d5d264d42fe1a5cd06065f535a48ad50493ae57b51156d7adaa084ea644eaac86d7d4da88b95057b6514626f4d564929a37d504b9a48a49d4e1269492d94d1d4992aeca2aaa689aa8d25812ae40dcc3a93255d950a16e5db844daac994994d4e541818892e57b47)) (k 7 15 0x565c29ca631b27f1318303276a8a9a4c8a7a0e5fd2428a5a4be83332935b2933d13da0de4283499ee044f6fadcb4aaa8ca4ce8296d44aaaa2968bf9e92dadd65c20b5a6a7b5115151aae9998f4168899a76b56454146c53dc29dcb6630d))
(br 78
(br 146 (k 4 9 0x50932c8a833d544547433342531) (k 7 15 0x892b531206d15e44cd944495a989a3332061c268d249340d765ed1cb3a36b4913a2868942a31e444afccd4c45fd16661a298cceca2672f59cbf11250b36a21a240d3b2f5c25d56b4e52f17a9d8ed424c8bd4ed076d16b514cd6055150a824c8754eda227f694e5c349142cb272a2c4e7b19))
(br 158 (br 146 (k 2 3 0x609c2bb) (k 6 15 0x5245f20dbebc9971910344ccb525c268860934e13449920683182a89a270d24a09c2cb28b138c94932c60d967227ee12a5413466a2da89c64cb98aec0ca95aedc260a772d)) (br 68 (br 140 (k 5 7 0xbf28ccd5150d1829889655860ae4cb49ccc658ad2f4cd0935e957654357747) (br 80 (k 0 0 0x0) (k 6 15 0x99b84b4a365acc4709a2988e110332d333189b2587923526214c755e0c4f26a98996650ad436a240a6270cacbd5dc2499aa32d))) (br 93 (br 140 (k 6 11 0xc12a4d10cd4990a65a0699984a4a4a1c4dfa29d4868ad5197e89de42ada24be82988b759cad1beb1aad5f2f68f6509925cd6198829288d2b50d518992e59a2d4ad2ad7f51) (k 7 14 0x99292a6a662fea2e1282a8b4463a668dcc41a48540cea3095f41c6697f0332c9a9c349a897a1c34932cbdbc8852e486aa486a64bdb292f2fc93a4cc312642aacbdad85f1565e94667091326093370aa32d262a0982385093a93138509bc909c68e1998c1386a325)) (k 6 11 0xbf708a33366268c343a8cd2d81b4fe2d8e6cd4bce228d7b4fc9f6f85e95a688e292afef31925e5f8cb1b443518714c59b09))))))))
(br 111
(br 138
(br 132 (k 6 15 0x2dc9f408ea5d8c2b91c421a515c9939121a5ca441d4bb5cd04214bd5c912b108ca2499408e2c8922a096d50562ad28289962b316e5f8512af223a856e456253626d1) (k 7 12 0x49c66a4a86ae46687f4d4b726b3b16e9ad657289ce42859a4364e89850912cda88a59c82c6926d5454117e5bb355d43572c917215ab9645629ea4e4e56989b446097e15a575dc972dd466d85c9663392e63a844b96ec1668bf36c31d42c8a82a8b364e2b2a4d5c9ec9e2719))
(br 134
(k 6 11 0x569a22ccad5fb84a516ea34bcbbb164c4c9938b32b56ecd12d14693215497096552612898e11461d48b55a14a898c5b27d135caec97)
(br 132
(br 143 (k 6 10 0x3847096e54c9531099385671929a9d9c23f4a92928cb84b126566950b159976518e12b89dafcbd28cbb4993b5bab44dd4d4ec993f87f2dcea28c972fd125dae42c70638475c88e197a26d1) (br 93 (k 5 9 0x59a8f072dc24d7e529723453134d9456eca772822fcd12e68e2e53131ab693295a8d2456d5abd) (br 173 (k 4 6 0xd1cf8e126d25032ae9d97a81a9351) (k 7 15 0x5f537206a49fcb6a4aa4aa6bea4c5f54d56541a4a6252541aa8932f64b4717a81e5ca49a25ee3440d4d27755a4a722f64a494d1745491a256df6a3832765ea9229b4929b394c68f790bd0ca64d464a5c9a298a82aadbc4492a19aa6d44fd10a4d40cbd5c94d545a365))))
(br 140 (br 137 (k 3 5 0x595772731d57) (br 79 (k 0 0 0x0) (br 92 (k 4 5 0x2245e9d4429fa8f95abb) (br 93 (k 3 6 0x23e49d1c7749cb7) (br 143 (k 5 11 0x2765eaa4c92849915a13a3a93144a6ab32859a5567a978aba4c6b1d450a257ee1) (k 6 15 0x2dc1892a5419eaad3b2f5252673550912545924ca745ba4e266cd2d4bd15ab728d3a4482dcb52f5419ea768ee1)))))) (k 7 15 0x2cc712556244b84b905c923514ce629ec1c40dc29394a9d2ec1a331324e183c7c9ea6255c689773731e3f130709929399a8a384c92e449cce3611b545c29c92264a76b19e8b95d93a1c25c9b74531cbb5052d8fa062731f19cc74f62725)))))
(br 99
(br 143
(br 137 (k 6 8 0x424b6cc52d2db152728aa6e98c0480a9296a4aa2a63352aa989824c53d6c931346124dd3f27cc34d602fd) (br 132 (br 109 (k 4 8 0x13a4f97e5e96a5ba6ccb) (k 7 15 0x3f4ad27cbd2dc4f96e2654615a95449222e8f37516e2764cab4b32ecb74a8a0a54822cc7ea8c9e2e8d1245413cd9c1365dd7c7e4649b1fc9d9d97a2729fa837d5453b494c6bf09b5ed1944932465923256ecd13b27ea22b56e7e97ab1)) (k 7 14 0x1a2609325453941cfd9d97a18cdb1453b2f66258d513f47ecfd572f58641ca0a645153d448c24ea859b194b44ce6266c942ba56a6c7d9c9fa488a4cc5251e45bce53f4659a19a98ce58701046536a314abf36cb1244c39d850c64b14059b15)))
(br 131
(k 6 15 0x1250691cd498490a6694299a5a929fab12325293248a4a58cf4989621dd09649a2bb09f2757e658bf53d6617e5ea7c5f98cdb4d9274cc5697a58c252d495224654ad9)
(br 155
(k 7 12 0x4dc9d3b30db30d0d999986287493664e28cb127a58c9cc329ecd8dc0449e02fd26a98847a7e4fce49393f314d60255c6ccfe1b1324e6d962668d989846c4cb79cc542c545218fe8aab62ed1529e4fd1d33a492759d1328c51a6c952ae8d946b36c87f0c74f27e762b57a226d94559709)
(br 147
(br 128 (k 7 13 0x44cbf334284d9b787526cbba78635f93e1ecbb1f8a3831625f99a1e452936bf33484922b131939424ea4f49533438ac6bf1fd7c9a9598686f27cc3898a14a89158a64c9ad67e9365b866b2c772148ca8452b64c34e868d24d92c699a84cb19a58e3c322fc8999acb16266a848a46d6b2dccb59aac899965089b424915f830a859a28562bd) (br 138 (k 6 11 0xbf4f5a233491588bf1fcdb2c5834916260d64304a12c692d915a68c24344a1a4aca2eeb264c9d2ecc7acea4d5ea3190d1a499741) (k 7 15 0x6c89ab66631304a9a3494cd3b2f56232cbd5d85757e58a27312273529b496cc252d2a2689315253b849596049b1f4c344d0916289cc453e8ea8ab7496c86ccc5511b2bad24d19e8a136666324d15dc342dd4265abe4ca765e8ab4249932cbd5d89eaea9d998a4ab6bf15ba1b6ccb1565ec4db319)))
(br 167
(k 7 14 0x84cc5414f545405134b4b7a671546480ab689996fd0a6dbe2aae93b84a5b4317a968c966a8a2f6131b142969b24fa76405151b25ea7719b7880dbc8619a61e9c80a12a0a934d202a893a8ae548a8e658cecfe1b26193e991a2ab534bd5d866c6535546673f)
(br 171
(k 7 14 0x11330c9d9fc30cde5f18640489275332ef2ae5b062ecb15e913a6a3c26e12a2945b18a3334db61a775f21266a8a426c62f6ee50d19898adc54b19dafc449154e5b21b7156acfe4558d4eaca456a25456244c436ae022ee61a7689c54b1aee89c04b1a394530d76426673f)
(br 175 (k 6 12 0x22a6695c8a9fc66ac53d162bb4ccbbac62f4cb84c046c91543519669435d458c950d3f676989394c4fd5768a36ca3334244812c57a9dafc62d6326db29da548f1b24d9869dab4a4b461347) (br 179 (k 6 10 0x17b09212cd2673b0acaab193f509b7c4c6c9015d8cb3fa8e364cb2f612424a197b014659a25a5eaec89b65862c5339dcfc51d438c8a3a66adaf53b8499abf) (br 183 (br 163 (k 5 9 0x4ed1503fce51580a624c6871313b9ca4aa1c648ca862b57a5ba7709) (k 5 15 0x434b13248a9652eccb3652d495159cab25663313514a8976999136c9195ec246cb0c89a4b3b)) (br 187 (k 6 9 0x13313665b2e60d3347a7c92996a1a7699afc44d156ca5a9d9753f53ba399569c632acbd5d97546e673f) (br 195 (k 6 11 0x30c7b21217e769f31e9d9011f93e22715365012c68e11f4728a9fcb88dd1d435acae3354530d135da673f) (br 159 (k 7 15 0x14530d1358c3193e3351330cde29309c78d94b4bdbd901b1aec6c9625d913808bb5762ba713d544d95952d19d7629b1330f2e4047bb199758f1657101454bb5ecbdc6d36a892546cbd8c85ec4cc3515fb470c966a13331474cdc7b9cec515776b) (k 5 9 0x4b458a7c8493f7b2333346c8499aa288c936a323c8cb2ec64551917a8f32e6617b0933636bf)))))))))))))
(br 131
(br 109
(k 6 13 0x424cd29486a4a8494ad9182505354b63e8ca7a4e9092944fae5b303262609929aa82968284b53f92ebf32cb356ccb8aec1ab69f6c8fd4667a4253b27)
(br 101 (k 7 12 0xfe97b84913252513e08b93a36bf498e1324a14c4fd4942fdc25ca36935bccc93a0624437ae4a54f89f5bc931bd574bb642fccd19a4fcf5354952d3f60608cd3c5f4ecfeb799c7c4a97e23e9f25d7257c995299abb) (br 91 (k 5 9 0x12756d1b51c22d2627a3624e9da4cff332329d47c424b14d899cbcb147da2bb) (br 89 (k 7 15 0x9b24cca9314d8fa0fa952c4795c94a9f1264d99a8f1b2a285dd24b14495a688b2d25795b45dadb558c8e19e9099a94d2acbd4ed1998a5a1c2b10977094968d36d91b39129abb1b25ddfc5ddb61a0c12857f5b6628489a9b1f42852a9eada8fb84a57e8bb22c9746c55c253b334574cd998938db864abf) (br 85 (k 6 13 0x67ce68d8fe5bc7f45a4e245093453b3316f99aae59c9f939254f606b10855f95a5dc6712681a3d2753c7f25c9f5c849a5abf1fc773999a262bf3054abb) (br 95 (br 93 (k 6 13 0x26284e3c98ddd2f27c7fc198c1fb1e97896c9d3f4d0e6929fa3f93f5f1635ad4355d5f4d95fbb8e63f86725d3e5714549ebe2e4ea21a96c9e9a93) (br 143 (k 4 7 0x4991e4bcfe4f87333ccc5c99b03) (k 7 15 0x12714d4ed16478fe398ae4f9273d8939cc398dc4293d1b17aa69579da4e8b0de979fd27332ba46cb7ccd63470fd70a6264a333d09b31916498a12d4ad26c571369327e3664c3854d39856b849b45dbc7ed76664253d4351921ab93f6060e264a4c9f2ce4f9ee4ed914a26e329299a18c31a4c9b2f6129d))) (k 6 10 0x31932b93449b1728f10d3f5195c8365370d04ca54794dc664e254792c44aa625897a9b8494d57d4a1f5a29f)))))))
(br 95
(br 143
(br 153 (k 6 9 0x1d4e12726dcec849c254e62cf85724cdba7ac7570674f96622b4f6cd9f62d3b3f8b919c7f51606b7) (br 93 (k 5 8 0x14d384b1852d7ce1bb9dc1de9a70abe49d5c70a9aaf93f4714d3193e97) (br 129 (k 6 10 0x24d2ebd57caf95fb1b4e2dd6da697ac318357cbd8ca5a92d145b8abce52f53d45af89b5449725eb1ade9a464b75ec2484a3218cce58d6ecd) (br 159 (k 7 15 0x6727c58d7b3f51951997471fa5eddc28a5751c67a686711c7751dc24657b572ceb5aae0898ca4a969fa80b843f632bd135baa1292a033bbb83d99661927771385717a70a7777c78e12ae65a4e8e2f51918d3b1d53e97) (k 7 13 0xea5e87730cfe4fb3f4707e30cae224754f89f5dcc69713b80901324a14e97b3fadcbba62a2b3e4254522a37b1a9e618c33b9391463bb46b3a57090ea709453f57b192b68c983154ba2626c4b1accb1ec84a028a919a7a8c5ed3713338c326c8996631af6b3a8cff57)))))
(br 147
(br 138 (k 7 14 0x2741babe6da2c2509220abebb2926da5c64941bd9a256551a1949565416369a293192ac8cd6eae6d2922a34964951304b98c94132e122af5f2c64eaad3b809fc624668ca9eada86b2692224c156d6d4f6b234612616821c49d55e0291292aca329e9494f682135bad2541bf9495653d5069b3310d6755d2f69296a82526329e826d255b4f69a09f4936e86d9) (br 128 (br 56 (k 6 11 0x596933154444e9335504989a4afa36caa829d9e4a8a928da62d927eb6aea5f595a4a82a8913296ca7ec6454531624a8c66bea095d1b4ad4d4fd70a7709) (br 78 (k 6 12 0x22655eab39544555993ca726ca9f412da50902a0b1331156a097b19175a0a62fd2dac18d91d5225ea76a0cf49c9b22faa89165baacbd4ee122f62735) (br 89 (k 7 13 0x2dc7b097ab9fa5a8976c850af4e14ef2e25f062f1b25a837470a12c4c136556294cd424c6334c33a83a92ea1156d9709579d9fc1d4bd8195fbd92e3851342516932329e94a9899a70a124c55186cccbb) (k 7 15 0x7e99b192b5311417eafa9dabb35292aaaa29dc345b89b2ec7f30cb79763faac972dead8ab3fade0622c7f2ec3f977033b87f0dc97266b75dece2ed5f0cd770fc3f89c4b07eb5aae3f91e6330c459dcb725ef60de7f25d472ee7f63)))) (br 134 (k 7 13 0x1c22696b494b4566aea4a5ab2cc459a9b510e1a4aa219239a4e624c5518cccc4c4d158cf4c0a7a4cd434f6ba2dec1d35654b465cf6b21154d50ccba8898aa2659734d8484acf5518c9514cc44e8ec1a66a8e84aba866069a4fa4b6418270aa399137af2a23be0f422a26d197331a9a226333546dabb) (br 140 (k 7 12 0x399c481b24b316550a827e96a524b5505a219aa1346669d0a1505314e951525415e9415689dbe8bd2cc99a9261a269d3268a505317e8c34c589504a0ac6e19eb642066c90a3b98c93c187e8e46898298db4a4d5ebe0ee6cd8cc927556283554f5c2bb) (k 7 15 0x27b311b24f54798c4d3340c536aec69225a95556d494c44bc6e7319c499fc988ce89998ad15a2f663334e85357d1755d274bda4a8298ac68e13eb551cfd2069791e65ccd415d85352b492e4ad4d44d55d2f897c994da8cc5b3092072d)))))
(br 163
(br 159 (br 75 (k 5 7 0x366327eaf43658675157566333b2ee39a7643586e1) (br 59 (k 5 7 0xa530cfd166e10ea2c556619fc39986a2c6c7094abb) (br 51 (k 6 10 0xbd89b518e6426370113b6de02aeccc28e76969965ec54bd909605194553951a66425458db64399364f956bb) (br 19 (k 6 15 0x4350a9c90926ccd536024e89b8aa8c30d477b09b3853b51d8c66a128c92557d198accc4bca32b870a6e664306f26c61936575191e22aa34cc7bbf8a64f09b519871b156bb) (br 93 (k 5 8 0x1d4512a2ab21a89a7224ccb8ca5a84b8446d19425c217) (k 7 14 0x8c9ec2b1c32f23c398d9b1a6615c96e9d1e144e14ecab1eefe32ecdd8c9dac7331877bab91944db330e5e659fc1cc9b44c3aabe2892f559c257186499c2173f97a43266158a62667bbf93358eae4f0ae2459a2ac7330dc2a2c6c849225299aa29c2386ee898809fce19d83fcec9d384bd4d89dc053d137152de544fdaea728ab652d1564cc2f70a4cae4ec9d93f013848c9fa0bdc29313ebd1b28a9d42ea3)))))) (k 6 10 0x2ef094654f1c26698b84a8a40519a7901365871b0e12dc67c5a8abb95da7ccc9997646d875717713))
(br 91 (k 5 9 0xb981c05332c481ddc46cfd28d5180962576674f103086ad9275f38602c3) (br 75 (k 7 15 0x2c4db434c309ac24b980c0d3d5bc809631b1773193ebb25ebb8ae0db01594d94f44f4d924d2da6919546765453d4b5c257cb89dddd9722a9e95f5613e2bc0484b6486a325e9b73d0d960a33150e14ecae498754fa5f67b784272f4d18fcb962b7aa29eb8463f2e13cec2766dc049d2c72eb79978aa7ba70ea304b140676212d95450170d9c61cbcfe384bb98c7527d773f) (br 171 (br 151 (k 6 13 0x999768da074f0fe2319cbb92c5da36818bb22eee372665891c709625d9dc56d015da7f130809fd6f24e06c3) (k 7 15 0x65d6554444ebf152b29d8df332eccba2a40577a7177771c29d866a7242c044350a9cb642b5429da5a4e44f30db31515f8aacaa8a02672be26b15d396280c0d1bcb89cb651b45756455092cf0d2ee672b2bba9f0346e6658c2e4a555a02a6d3c80a36e144d455d95c22aa8c6535404e1518ce365654549dabed5c04fe202a8b857677)) (k 7 13 0x4250143452c0c202a32b8a338526384a55dcfcbba9e53cc38d866a127f234fd81909294ab3866628d0318697abe7f1c2bb21270b4e9d8a340d3b2b8aca12a7a76d929f01277153f8e1998ab5d99e7f67)))))))
(br 147 (k 7 15 0x2c4a909f162969bcc6a68c93a97a9b1fa99a2a2553624dc2d1176848709431932499c253a58c9aa1b2f59c7092f4893c2e65e6b14a5a9233d2663f9025c922cd8093d3362acb068abe750cdaf944afe9c274b524497819963b94f49b849e93eb7cee0226cad534e15d93d3362ac32128a93adb) (br 143 (br 75 (k 6 11 0x40d7b5bc61a7b3f2c461acc6194abb19a97ace3352f59d2b535861c297a9ac31873d819465886895ae12134d2f576b7) (br 91 (k 7 15 0x70d4c96acc9f0b39da9edb08cb353db185fc586ebb96715a4db343fcf586589451fdb7031b60be7f55d770dc97ace2b4cfa6d9a384c1344379eb0cb136e065b2066714f9995784a2a8ca061b69b5bd0334586a316210260992cd59d3d2c53618258a6d2a424e1688a533596bb) (k 6 9 0x28d0321244d36528b3a2667227375caec44c4dcdc33d1c775dacc899139b8ae8193f40e8ecb26e5d897a7aaf97b474de06c3))) (k 7 13 0x5349ed7c9f81a929dc049e99b151c218c849d4e14d97a2f55abb32c8a9fa4ce1a98b6c09e46d2e45b2e024053336f1627acb6ccfe49962156a6b45b31a2e10bea5334ad5d88daa3014cc658e168aecdba781c31b658ee5187f29b4781c0480a4c20251688ea70aed872f))))))))
(br 151
(br 128
(br 107
(br 140 (br 96 (k 6 11 0x44cc32c29caca2f53b57eb27456528b425b0bd4eeb2d0933a52dabaa920fabd5f6aa92914265265db7cb294ab4b4271) (k 7 14 0x282acd2ca5c256f55cb7c3c51c6c6d96a16a6693b552737d1fa2d4871c57b6513a5acf5120b55b6b35516b65494db692cabe99a5f5492d359505fa30ca0a167a9a8a5c3c61c6d33bba9425d765657351d35176a5558bb1f8b92ecbf258bd4ecae2ec972acc632ca34f840afca719abd102bb2e5262fcb928db73f)) (br 141 (k 7 13 0x131143392630914da094d98a720d369264c0d25399e8a1a2b844e9be2f4b5aac6f30dc37b212709c4304619dc5ba4957344b9428b52e542244994c5415ebf4419466185fa14619dccb2854a52485284bd60adc558abc9b065b95b3058727) (br 135 (br 132 (k 5 6 0x851725ba4c5f931566e626f3544af49389d2f5c23896ecb) (k 7 15 0x56555544d11fa93cf5254d41625a986a54c46d29aa2a4ac1ac96424ac1acb52490b749e7aa296956d4d4fe82929e41fa4699b31535454f50d4ceb28905099aa51b4c126a8918249ac93d435451b525304893ce64ad94a51582344c3306b29905eaac6f30dc227f31435fa9396eb9)) (k 7 15 0x9d5453937c9aacb314fc4fdfa708c1938a49733f17327516625157d55455d766f95b99a7efd0b530dfb7b157272624eccb2854a234b536a6ee19c9392b33f1c29b87e9c37351cc3a4d3531197458485097a65ccc4f5555166327159b39433f9ac4c9f91a4c6123f53d998a4a76fd5ee722b6c9b0a9facaaaa63a50b689e3c49b0689a66df13f4c54fa4a127193a830d03bac25faf49332e1250a7b25))))
(br 111
(br 143 (k 7 15 0xcd38498966609243f4e19c8e14c6829ab32590e130672989a4386729a9e47e9c2891c2994944b97e5d852aecbf25ca3438a5304b35b8b74d5b6b90b34c6a2294b34c56e21cb77094d545454c5fb091fa9a98319) (br 140 (k 6 12 0x1c2bf334b52e45f9a2569766697228cfc5c95a554fd4d67e6d2122853b708e12859a4ec6919aa15cacc5a856a24a16685bceca15ca5c2cca72aca166aca21572c1) (br 141 (k 6 12 0xb310da4a62a0a7a8513e319061bd665b9dc599563891a938b35ba844251a099accf5414c5394245d93e89966c1d264e2cd6e9311a2cdc23056f03) (br 135 (k 7 15 0x86a847ea9aa8a8a70a1a92da4126a5277312ccc1ac964a19c289a4e5554d9d9e450cfd49e7a566aaa8a9a4c68a868e192a24b6a4a1b4b330492a6a79126b22867ea4ea8cf5252b2d0cc51399264898654ad42224b33060651676b9141428438c62b9b655afcb327cb7498b95f5414c67709) (k 7 15 0x4253955d03126d1b062fb49544b0d053551cad4c566a1860a7ead8499777351d67491423296b31142abab33986c9c1828b4f8de6d82248d5395a4cad4c13452621cc11fa9a93f21c7593a4c53aaedb5f8b52e4cd2fd4627a9aa1453d249f10e4c95a935d8becf5091fa939c3394d4938de499b79f32e2270a9e97f310e1aba4ead59c4c03749a069dafcb32dcb92ee1325)))))
(br 95
(br 96
(k 6 9 0x51c98ab244e728ca94389672711a525395b8b31c64ea89258cb34566628990d4947193a445356ea89fa8ca4eb9)
(br 89
(br 97 (k 6 12 0x1e41ce4e3392e9d2d425d3abd08f98d2e0e2971bc772d88faf52b398970758ca6b475bd5b0bcce0c69d90f573fa243f8b54bb8419d3ad1) (br 102 (k 5 8 0x2b4bd0fe4e926a111a3a8725e8e62ec8b498bd1bd0e89) (br 112 (k 5 10 0x97a30ba4a9455529446d1f4d52e519769f1466f146b71163fa7eab) (k 7 15 0x1272f42c4aa1b327348a1344b1b697aa092703a4b97642d5cbd506b25b541a283663281a1b279d9574d4556af2715a4696a58db4bd5066295a1c9d8b51e4b71763fac4d14385a26a5b8de5da1c821165da1c962f4aa0d2b12f8890726daf49a8feb49fab139c243f93a51843d5c51e0c9dcad124ecf21fcbb5887f2d542a5))))
(br 75
(br 109 (k 3 4 0x2130f1869dc9519) (br 81 (k 5 8 0x30c319269d96e5b16f52d3b8f8c34ee1e27d7b1fce12de364ee4b4d) (br 97 (k 7 15 0x3fc3d0d47c3fc6c9a931878a5d6ca58ca1a32cd92971f40f42272b521e9f2e4b72976e411315853d5a61e95a728d8d94e5358fa1a8c8bd15dd43861e93a06868e18d9513f4e18f92b4950347e6a6d0898d852a6309938b72d4a58ca1b49) (k 6 14 0x13b60c5710ec1a9abb1162197681d4c818e66320631adc3191b434d1438b75e858a8a5693a98a1c69244a5334da47c9396f1b19aa9c650da494f4ec668735caf43f656872f663087c9e8c5cc0cae93))))
(br 82
(k 7 13 0x9330cc3ade0a755c6e7e730b5212912769d39c9c5353b499b6618439c3735953b398db30c43a4e7321c3c3b93b21c634990f6193f6d9fc878e62374d21c9d55893d5d4b43d3b6199cab90e19cab21cfe236f644cb930dfa9a8ab5b865a1da5274a0a8b771973f93c0c439564f94e10e49d5ca75dd272f853a4e8915b93ac481be9531570324ece21ca724cab66aec2dcb6384a3bf4b7a68fd2dd3aa3)
(br 68
(br 166 (k 6 10 0xbb1026d9fc84a2695a4a8fcd4246262461224d72fd0999866f12eb228e8e2ed0243d494251f9ab842150387a5640e3f51) (br 180 (k 5 6 0xb2a7b1913d8cd449898f21d72fd2aaa8a329ea8ae1) (br 173 (k 5 9 0x5e96c33522c18c3ab97a871c430e8e43e3c334c35e9229d) (br 187 (k 4 8 0x7319cbb28cb98739991393927818ce5d9473f) (k 7 15 0x2ed1b1866dd5c87a1c3361e9ca974710e4f88749b0613b7b27d87270cd514e14c50e4671643ca3214755bd034e4bb33626466762ec5da4d1393cfc499466daceab881a4e4e1266194622ca3d3a9c61d5c49c9e639334a489c2696623f519c792705ac9cfd24526558935dcfd0e233715f53b85)))))
(br 152
(br 40 (k 6 12 0x51d3536c18d3b45935559766dc4c4d58f559b65be4c459565de0c5dd4c398fe27e4ec3135a696e2dcb62dd3aa3) (br 33 (k 5 8 0x66c3cbb46cb70a149b0689c9c50559488d2364e2709412d5626d) (br 26 (k 6 14 0x30ca31b241126aca6a5bd7c5195c3646956539aa87ac8a1214ad230cab64d8322c9328e821c5513856a6d21e9ca7edb) (br 19 (k 5 11 0xb90a743d3b459766dc4c22c7f2ed265b9b79328d53146c3) (br 12 (k 5 12 0x7319ca32ec51986e110e63292849c45d9175f54489a3f3508755b26c1866e949d21d2661c9cb7) (k 7 15 0x4ec5ae26ab36c93a8eab8cc6314c559b629e4c5de0c389023488b4899a932aea3d4c878ce3f89f93b0ca68b64ea8c89a4a45873214cd8797655c7ea9e3646d255b8ab21e21cfe5da4c6312655b26739397c87a3e43d5722c55c9d1b16abb898bb24e5da4c63c191b4951fa987f49d860ce40d345b2dd460b))))))
(br 159 (br 40 (k 5 8 0xda8727c4ce8eb5b1eab1029aad6bb276a3172db) (br 33 (k 4 8 0x7324484a1d453343190f131266590355c9cdb) (k 7 15 0x49d031263194e7f0cd2e5267319ca393340cce39aac6693abb14724d35a693a2da8cdb2063f97354c39ccd031fd561cc91335263854549d135d9571dc4729c9d519b66d07349d031fd2615a7340c7f558ab5d9b616d460b087398ab8d87393a0620631aac5b1ccce44d5749ca75d8a75186449a4e24cfe818ce18ce15d9466d89c57d034cc9996d265d94d16c9d518ab0e666a4c669c2bb13aa3369b635))) (k 5 9 0x1b28d1c42e61aa2a72a0bf484a27352b223591a39029ab842e61f51))))))))
(br 135
(br 109 (k 6 14 0x173471193f68e2ba3d3713e7713e7f05eacca52c4958485e91a4ea8eb78feb328ca5255861431966a5c98a121e519424b99d86e40d86b7) (br 88 (k 0 0 0x0) (br 91 (k 5 8 0x8324d032762e54a4eed2ada9a98845ae49d28566cb) (br 89 (k 7 12 0x538fe6f2ac9f19a970de9a94a10c67296de0d87326a1397c9aa326708d36aea6fa38b913297498819269da5d3719cfe16a66d1c2e52e66a4c7f4387316c46c0ccb2ce9b9fc4ba4d3e304534de4c95643b644c9726caae5b1724c9b252cec4cb2c4ba4d4ec3) (k 7 13 0x49a4e35e3c4bd353729a9b9fc24d2e8723c27d4a21c994989727a8c9c298a8ccd132c15e8a52574d27a95cc498a32c16ca9c9894a53ab4d112e9395a5e96a31851a069755859c9e81a5d27618850a3cb8c31c4be30ece97262adc9c559dd3e0e62f8966f27c424d9a696727ed298b0c4ea9aab2d54ecb)))))
(br 91 (k 7 14 0x4252b49425e3e49c6ca30ee49a7727084a1a972cca56897256c0c5c88fa368ca5eee0c34bc6d254cd03b48335671b54459c9d33ad82e5094bc6d0d4969a46d0d47d6f49c9740d4a2925cc6d094951f98b2cb4ab6a68795691e5892a49cc36888153884ad2aca04691c4b1988a760aec4650943525999164ba06db) (br 109 (k 3 4 0x14f3352d03) (br 101 (k 6 11 0xc311b425124c942b30e65dddc619662b8b355a5cb993e4987316cbb89a873f0b29c96da4a4a86a13310a5c393156d774bacea388cacca8a6b4d4c54f1f) (br 143 (k 6 13 0xbb20653498a1d375dae4ad256518aba8e9ba5e964663663d35232384fd4d69abba94b594a9acc452d1b61a5cc15da9ca12a619ad6258c65dc8744d3e4b9264dd6f26f4b2968711b4b8e63fa9d86b3) (br 88 (k 0 0 0x0) (k 6 15 0x871dcd925b362755660c4c632ee60e0c4b98298d0d3326a2663286a36364935292546d0d9890d2258f2327160b0c8992a3648d1dcbd4384bb646caae5b14b3b0972663284a6a89af49361acca1))))))))))
(br 134
(br 108
(br 131
(k 7 13 0x5244f1a5591b6286b2b49498cae44f9b74f1965c9b73b09fdbd655ccc432cdb93a9e9d85f9976f60d4798a443896248ad2b08589736551e62ac93124692958939a76f4cd47928bb234a3cc4c92d4612b561206330915a539525c962609662d64f6b26f205a6e1)
(br 135 (br 132 (k 5 8 0x30235289b88adb0d34a6acb5929a36eb6c1a8eb2cc455d3fb6acb19) (k 7 15 0xa12c430cb9a694da3b06ad8afb17595d67a21cc3b2cc427b4d59663810772fe62aa85acc67a96dc45c94228f595c56598da49898211a69afe2634d0e1533161d845f9625c9824945ccc58669b845c8c3305c230d6598a7b19)) (br 95 (br 153 (k 5 9 0x684b14e459dc4609229da73615a5191630919b60d532ae8e42502e1) (br 158 (k 5 8 0x5250f272ee46d6598a7e60c4c4896ac31472070ea98d2e1) (br 183 (k 6 9 0x4c425cea44cc370b064fe778f20650d8b4ed839392730e374d21228e9f70986b313b8998684a32c9) (br 193 (k 4 5 0x14d4c45da968d8c14c64f47) (k 7 15 0x2aeafc9c6490ea6a9c98aaa8ca5aa6aec8993f46dc2236e13f9394c5fa4c6324c4c12bb3f5364ea1d1c60a62a692750c55e4ea5cc4abda68fbf12798aaa8ca5bb519243a9a44c899272746543a397125b651a91934a73ab29249e628ca5a4b53946c8cd2c5b56661d5d89c9e8fa1166b8982b4a3284a62a6892a9b27262fd25ae114eabc6543a3e5c24e5ad1e924fcc18ca4b8d))))) (k 6 12 0xb52c4ad25c9892ecb2e4c10b169926b32ac152b334d3343956bb21298a7243854c95674ec5493243a26c22c3394c72e565392735f4c67a52632c309961972db))))
(br 93
(br 153 (k 6 12 0x147a496e6585bd254d5a50a81b84d119a214cb4f5c25854932e4f19058ac270d264e8da3232e4b090b749a92658fd2de07391196b98f51cb7465037085b9af1940e1341) (br 158 (k 5 11 0x4c465b24a0a62d10d193971a7a63190448f3595a49996a32132fd596922a49965a06e1) (br 178 (k 6 10 0x535490b7a4aae98c9c5ecfd93aaf190a7a4c4cb4ae283ac26094f54d438ccb440d1ba0aae46d2755e3227ee15a5713051996a9a4fe6347) (br 183 (k 6 10 0xa4b029323270cb45bd5ccb25a819312cc97535073a9093045b92e3a9666fb871a4c57130c934b55740d1224d6347) (br 193 (k 6 9 0x10320e752ae96a068914fa099249e3284e346ba0eb120e20e8920e752c6922c6ae14adf2dd07969975b) (k 7 15 0x14d32c689c32d40c64a6232d0368899335c220ea3b2d9d1dc8509970d25034b74232d574b503cb9d493ab62d2b0b865a35d0718298d1e9256eae81a242274724cb749dae4fa0e3857eb10bba7ee2ab2b8ab7490b7ada0695d0525708c150525648a7a4f7330d431c26196f5b8c861ab649d24cb40e138d))))))
(br 88 (br 163 (k 6 13 0x55d654b4498fe55d2439938a0d5ca15952d7e9c2bf17eb312642475535b6b72a424d27548e27096ed7) (k 7 13 0x4c5494e483b849ca82a49c2bf262db24e70b5c20749709a238682525255061216660afcb735e73331595245bccdc25c941565925252584e34425413866614d2d692a0a129cccda66be0c8385cce54109ae15f9416d9ae262a0a9491334e126ed79edbc5f61243e82969494c67b651a6838709495053999b4d6e2dd5f49ce14cdaf5b)) (br 158 (k 7 12 0x119584d11ae89ce54114a6199a5c561aca7619a2bf2752a76a18c8c335e8214240b26722dd1b49d390acb354319165afb069daa6622728cc9ca4ced132e29dcc5824ac32c8e266ca30cb43f9595252234eaf270711644d96a7650bf4b4ccdc2a7) (br 68 (k 6 11 0x1311b66b9466fa37491c260a629ca14519666da84519666dd5d2d0e1509194e50a3853b968d318250c64335825cce492a9238923093452733) (br 153 (k 7 14 0xbf2b48ca12931525c992384d74ed278ca12464d11ae2059f6d677411a30949934a0ac2a4992849c22831942449d26ca39182528a71930728270b06ca14e83d94a0b04726b4e4b0a3264a124268214f19424849c341b2949277414e4727f2e260ac217f3b20e60b5e8268941708879af4149612285039c9846885f538df11b8ca9d66465254b60e504d14e69a75) (k 6 10 0x385092329c907a495344eae969d4464ea70b3a24e9cd8507a4a5ba11ab8c9929c8e1565414e65aab9846d96642531465494b5864c549a9898c9d2da1931555492b62765)))))))
(br 132
(br 108
(br 95
(br 140
(k 6 12 0x16753d5752cc6afb5b4cc4e97a7097216751505313e8e1da86a2d4813249d234649c436ae6da2a2a491b6d1029d4ad9417351b2afa208c2256822e36d50662fd32aa493a32549bea6b25)
(br 146 (k 6 14 0x18d5b4bd2b4b0961525312c56a36ed34d32298eb4c915aa6e84409635914d1936156549244b16464e245a77d292489a532662ada66a8cd4584f228b222b56ae1) (br 164 (k 5 12 0x2cc894c438ac248ab2709514a8b153541644b55c95198c9c2352a5cc4d2b1faa6a8b1f) (br 176 (k 3 5 0xa8acaa6cc545) (br 92 (k 5 11 0x9fc9d0f9adc5b1605514c423e87b689fdb69b412a27ea8b91) (br 200 (k 5 9 0x648c92352a254b52c95d6b49d3f595388fd4495b31) (br 160 (k 4 8 0x6d5349709587a568d8ca56a3f31) (br 154 (k 4 8 0x2f91687a8ea895b3115a89) (k 5 15 0x38b424393a8d146ba69451baad26496aa28c92c4b512b6d2f6ca254b53269b31)))))))))
(br 131 (br 109 (k 4 6 0x119166951194f9a653ae4cb) (k 7 15 0x27c99274a5232a732449ad44959b18e6629f062e48d2b606a1926bb24a70a3249d2b47cfd46576b311949d4e19293a9c8b0dcde3f92e1bc7f258becf919bb919a78954c4ae97b2543cb69fa5ec650ed3)) (br 143 (k 6 15 0x32c698e681b0c61aeca30a74dd3e318ae659b661acc7716f55d1b9891b55c53b6eb67f26e3b8a6b4d4b4ccbb53a3c46d579891959986870892552b465865195a5897a5a9665d9962e5192b53e97) (k 7 14 0x24b732e7312e4245512d6924ab225c97198a243264ab2a9a5ca8249663610892955b4c6ca3864b19176ad1125052a8c8895852b4657226a70c95412e656cc49a95b19658cb2cc7f30cb08c9294c32d4bd8ca1c2f4cb8c95a9f69889464951669f0894653eb96dc3d45))))
(br 143
(br 131 (k 6 13 0x52cb709339b162b52522597032664cd0349b96cd94bb589340c9626681a1cc62cc40ccd034f8d15baecdb145499b6bb96e1fcbf36c51d4e5bddc962dcbe2a2ad97f3e24cdb2de9ed3) (br 152 (k 7 15 0x28a65a5c65e1d9f13c671fa731facfa8abb0c3a7c89abe1bafcb75d98729ce65c55f3fdec2fcb75ddbc5296e28d7e339b628dab5ecbf36cff570cd2cc933254e4b856b0cbd5b919658492dccd5fc6ca88b9326ca29b4169465324b5589715353b2f512d30fd274bd59722535925b4d3a085ed9632df) (br 140 (k 5 8 0x166add45391a24cc9ddf4bda0a7236ac292ab3a8d94c2b427e941bb8a5a66abd96b76d) (br 82 (k 4 11 0xb8952589227e9c2891f4a69fab92b45b9c2d1) (br 68 (k 6 11 0x16633742162b3ae9fa2c4913870a545653f6b657c8d3f4e1a6d24ad0c896b513856657ce15c55d546b616aa3d44b092258a92a8d7ce1a6c94ae9fa5269aa29bed1) (br 89 (k 5 7 0xa9384b112b2fe9295065b0a9e5056195ae47093258ab45453a56aba5869a2768ad1) (k 7 15 0x1492a3612a2ad344a8c94b8aa65692a5c55192925504b9b0a925255168d34a6a4a5359d5694d68e4c4a8fa6a459569a385038ac34d569a2430a49934d4a8fa2e2a9a92b9a4a544752eec34d5c9a25112a4ad721be976897cb0a92688a9102d3384d13f52f5b)))))))
(br 153
(br 146 (k 7 13 0xc49d134bd0bf9f89d838a327ca736cbb44a04464c2d0a925113a9daaea48d2819c44e8a734d129127e62d45ce8bfc7889ab8cda4864afcb781d445cad22fd12d4b422d5695f69234289526b2a8ac465976e1) (br 140 (k 6 12 0x13ae1184a49c4acd04d12a20fb41544d1236fa2748dc68e1505515ed9411b3edf6cb7509d0bd83aed5bb28619fdb441cb34fea2525b138a824fda2fd) (br 135 (k 1 1 0xd1) (k 6 15 0xa4995b51f59d614952b56d28e6bb440d746b84b125692525a22cb4956eda526a22c2a38aabed269a56883d25433f4a5535612b68220e528b138512a6d24ad3466b27058afe92c295a6896f1b))))
(br 93 (br 168 (k 6 13 0x13a8389359a63650892ceca5496ebd32c38596c08cd2f55da483fc1c8f27cb317c9762cb730e0725196506062f56b27) (br 178 (k 6 13 0x5a53930e69a074708d263a53257d506f6c68b93456a2e5417ec9c386925a6631b4acbe97a7eab298a0e20f6d5f4fd2f6b719) (br 183 (k 6 15 0x56cb4adaa696a2249d7e8892c47f49127a6a4a4d14d5a56da49497ee043f8bf5a870d25fa691fa8516a7eaf4cb40d45) (k 7 15 0xd741cd30a713d2b448e14e85d335625354751706384b1c68d15047127466ac425562b0a838d498b1384b311254962d11c22c5a259e0cd3491474fe9252636958adabb493f64e3f632850e14c585585122c64a8c9661e5692c58d514a356af4838b334e4e8cb2d03)))) (br 88 (br 173 (k 5 9 0x322569a2a4c9c68c6d0f2fa35d6a64c94929a2a4a76494d15061f51) (k 7 15 0x2ae2f4a2c896a64c953b0a2329925acac4c57a9d9a30f05c9a2929fb73534994990a5754d2ba66c96924c49297298a24ad5ea0747292a0a6229ab6cc5395252ba8869af481a9351929fb6f2a25358d5756d4a8b4d4495449274ad135c9a365)) (br 94 (k 5 8 0xa2b956483a0423331546e236d0740a24a090230a648ca0ee1) (k 6 15 0x489524ba36c322cb528c6191651d5cb72ccdb0cd4c956a68872ac9944889269312e5193aaa21566126289547022573113255c66ca1c491a4a4d37151a4ac253662099386cb6d5f4cd3f63285)))))))
(br 126
(br 140 (br 143 (k 5 9 0x599a65b9be9dae44fa76c32a2bdb022e6e2c2971ba86c93b7152a7b31) (br 108 (k 6 12 0xc336c2bea49b6a761977271129f8598e636dc4c11a6262e313988a3ae2bacc5725442549d20abe6daea9ecc586bf1725fa4e6da7707) (k 7 14 0xd72ccc3295913445994b7114b412929cab230507296822866243d1b2beaadc49f9be8dd667a13aa516a5eb5cb9b7969305070a9b8942a0a0e60cf6ca2951324e5fb0cb9ada9c61a629ed44898a58e251b05ae28481304b2d049c92642cf4429fd4a30551448a54eccc6b8d72954f30d271a47744eca2dca0a146922677ab8d1504a5b0551a48d1156c11aea798751968d744cc32cd7abb))) (br 156 (k 6 12 0x14ac32e54d1312e4892c4a1539a66d8a10a198ac44a88fcc542e12e42e542c927a8fa66d15f8689933d47d336f868aed3329c99ae5af13) (br 143 (k 6 13 0x41cd10c15dd07709b264883b84c9dcaca55d33a6cf4619338999d1f507a2cd469aae284b122460973492a45fb66362ee0f312629d9c2187354f60751) (br 131 (k 5 9 0x1b3314f454662a2b6cd71499985db64d73867a98c9c504d193cb49e9af2b) (br 137 (k 7 12 0x4f45d85f91222576e11766bb067a16660cf5a3490c19ed144f4b14cdc32d0b8acb3da4949a29499a8892e53587b645eaae1825ca9cb4ac68e5a442a77599e8c334cbb07343cd328ed62145ccd4ce514accf583dcafdb331) (k 7 15 0x5d9a2e130c5f9626cae4a70a76ccc468a7a4ea66a094e4f662d706cae545aaa82688322d9acb0cd135d459e969564ac93b4709d9a2b1accf40ea9318cc9a1d8b5f956598b7a9c9726abf5ccd1973472be5fcf5862fcb330db6d998c3c0c36ccf6825c9a270862d7e6db66622e6d1b06bf0a55facc4c54ec32dc53b5e372706caa268cf61f03))))))
(br 140
(br 108
(br 131 (k 6 11 0x1a62ec5d942b32e699b2cb3a7ed343c9c13ecb36e4f4f24f311434fd4950525938a4cb69e98ae45992743c5fccda6e1) (br 143 (k 4 8 0xc129455ca7ad9824ceeee114e9ccc53b) (br 135 (k 7 11 0xb334c9dae4604852a4b9699568725a9e965544a39b6a8abf3d98b0c9ea5a2e4a51735b17a9eacad2cc6e230f1eb3c9c619a66d8b52e4bd30d0e26a42e05935bc7349d7f1319627c6f6985ce2d7557d86e1) (br 95 (br 112 (k 6 12 0x4d24eadade9e8bbacd313053f4f4df6b27a5d2daa4ad230531b2aaa4b5495064a9ed1cb6aca9ca4a9ea0425d7ab696a4955a50a7b35) (k 7 15 0x126adb42bbacc49a5c5ea82539a73f0fa348b89c49e93a96a8566284811059527a7d1a67e60c4c4e5274fe269acc498a76308b8ac230a82b34fc974c64e49e964f67227b318d8b32265ac313b49e7ead93b49d2e5b4bd4d6624b582b9)) (k 6 11 0x38443acca92b4b926252a76c911350e7e5b539ada62bb0b3225314393b529c2cb1c24fc9758541294c1386922cb7d2f58d5b5252fb3dafb0c5c94a4b8851fd86db)))))
(br 143
(k 7 15 0x584a132566cd225851554f59ac129666c1c6f93366a37770a13059aa529ebbb0cb3aae21cc30fe5ad3d662cc75274da9995b55d4b4cd122dc4f96f5b5289f30d8216aabdb58d2f54927230d8babcf555c2a0e1be44c6d33bbb84aaaa69cade34cc31779f62d4f21c5ba5ca9afcb8ce6aea8939a5cc415a4e912a54f4cd386664cd3141e973b)
(br 93
(br 153 (k 7 13 0x37c53cb4ad1a228881344b98391224c9928d82d7141305aea50c16b951324c18396ecd13f2cd0ecf85294655afc9fc5851cfcc16b8c15bb8460a0e5b94a66907294c16bd3c538cb65d2d55ca75f85c902709a255cfcc16bc4c528a724cbf598934953d28268d24cb2f60e6158f55d493342ad0b3d2f58327) (br 168 (k 5 10 0x35d390df35e5b4f29e5c9124c992acb34c32cb311923f9615aaaf27) (br 158 (k 6 11 0x1312cd070fe51a7296a7e9395728f726f05b609659891349d31565a23050746ca3a0a1425d024b58205bb3185c2a0e3459ed29f93156cbf2cd3f37eaf35) (br 178 (k 6 12 0x13141c5264f5b5a4a3aa7571ae93d2c0ab709a260afcdf30cb7ada0f2d2b617e5b9bf5bb688998693d6d6996afb39) (br 183 (k 5 10 0x18d07f2d67f555a55728f1b52d3924e286d749e8f2d) (br 193 (k 5 9 0x4e56d49470a9e61a272d0c1a4a96a1adaa08b3d6d0796aeb27) (br 198 (k 5 10 0x5ea933f5ed7555d4b4945567eada0f2727e8391330441b84c32deb72d) (k 7 15 0x16a93215252aacb0b610b474d57d4e5555c5613f8da5856b2d2362b2855c54b9694b17a85586b6c2afaba8c935d079a89f97d1a6b72792a24aba96b482974760953a12dab49c2566c3b5969d44d531b496abdaea4feaea595b9ca4e3264a9d))))))))
(br 153
(br 78 (k 5 9 0x7d1a53b334e10fa3485a97ad37099b07224284896689f41ccb2ddc2b31ae5b8812257ea5) (br 68 (k 7 11 0x993246b94a66a84668cd2954371173510a5548cda89c46b9355ca04ab97ac11825285c90777294c16b8d70c655dddc219a529c48111a5e99aa109e41b0ee1156c1898ad19271204b9902a1544c1386764f483983870e151d664f4e64ea7) (br 63 (k 5 8 0x3347321cb94fd0711b2b57e4f9a6a50df708e6334e12967689a4e3852744d96a7) (br 58 (k 6 10 0x6ec1cd4f8f3243352655b7c6b97adb19a28f1323d4eb3126689b4b0972a89c25c4d7305a1334e1968d7334e19ecfc6999635d2707) (br 53 (k 6 11 0x69b849305e9c49937dae899c2c113519339696ca34c5f9325c982a796893be95a1a5b2db4adda8d718264a9e7aa5) (br 48 (k 6 11 0x1cd524c97270acc6d2da4695a66a6a204992e65a2167aa50e169c1cc116a334b9598da334b935d822e4d7838db1a6bf35d4a93) (k 7 14 0x41cc10a50c53953ad28398239042a9d4a83982571990c4792a539b6b3a2965a5e8bd608a9204e1127071b45c9c26696e126df28dae6db071a4d13f41d425499240a82709825045ab04d118268c6cad205260813254ea51aec119a709af072688da8541304c9344e1204ad2bcf44ec9697a932b5724fd07668c141daf51)))))))
(br 168
(k 6 10 0x96aaa9cb346fa729fb5c9fc9d3124ea79ae49d9a49d4f13f3fad251b34d7b88a9b0ccd2a6d7ac8d7336833d)
(br 83 (br 173 (k 7 15 0x12744c1deae5097d33535658c33365a4126293a262b1965c9826d1be65a4e89986992aeb4a7e9c89caa6891d65b4924e89b6c70aef071c298a8230d3121eab96b2724f594ef4624f715653b44cc3204c150493b871a226a1644c14c541429275bca355c5a9471bbb93f55e6b3d) (br 178 (k 6 11 0x5dc7098689a1eb3227691c25ea92c11b73141cba90fb49134c51b5d569ab9c23056941e5a2ae87a141c25bbdddcbbad64e68c60a16733d) (br 183 (k 6 11 0x525590895e9573093b552ab7d061276ab6d4e4709436ba4f2d32240a6273cd72766be3493ddee24c4d7dc9594ecd7d692d4e5c2565816c59127771be90f46e833d) (br 193 (k 5 9 0x304d761496ddd1349d3141c4ed825089dcb53949ee249dc255d5f5551ba09573866b3d) (br 198 (k 6 10 0x22660d85491c24fe8260d5470a4e5ed4baccb46b9c289cd5071274ed1335d424fc974086bcfd1b4b58249cd743cc141e821bf3f34c9fd5cabc9dc33d) (br 158 (k 7 15 0x990c221f815a6b2a1324409c59110f619565996e335be2be9d96cdf6b8df35f5a57f42c14c496aeab4975939699caa6e117587af651ad26149caa73141f4646d27bbdc43335743d7b9394655e37412be2b2a9e067ebab32ab850cfd694c63735) (k 6 15 0x5dd4b157552af3510ae1142409825ddc32d09894371564e166b2a4d5955e9a1c2955be92752e4a2eee149e5a892965c460b34b4aeee149e5a7519642a925e9428391349e4a9d))))))) (k 7 10 0x18d1424c9a3691465aa1e38531b49692cf1b1b0c36b97e19b355f498d061f57083decfe1ff1a192bf37cd7ab94159d7d2ea37dc58d879716356b2719a93a625e8bdb890770cfc5b9ae39b222c8d16450b39)))))))
(br 129 (k 5 13 0x99a3ec910720e8793893c1c23c974fc9f93b4d222468a8f90f61a76585774fcc147e26d9) (br 137 (k 7 15 0x29a60c9cdf4fc2fe7b4547c24eaeaae5da666bd268e26b499e8a696660ccc6ba1f472ba99cf6b28fb84b0b622fb2734f429a9333053f709953872212734d43beb2a9ad2545c08c12deaeaae2a53396ddd5bacad28f8c14fd6987b642c5492ed812b287d5d3f5168e2872760c9aab34743d456ca3f31) (br 143 (k 3 4 0xe6d34cd2d) (br 135 (k 7 12 0x2c4264a96a5622f4cb58666e1324698b32ac9729c1c64ebf34d7228255c9d0e305512d2a696652d4360d6586584ab286cb5049fb4c449829fb0dc2d917aab8a9324b12768e52cb6a82acad77b4fc584a5afd8669a87512f6a8abb831b69fabb5b18b57d86aedbdb331) (k 7 12 0x27b2724f77a4a76c9145438a6cb53339b16bb864933aca1ca6ab3515064e16793b4d224ccdb9db645c97a293334fd961bda634cd75893326659a2c37887a3b4db2e10e14d469b0727516a22926bcfe8f31))))))))))
(br 154
(br 128
(br 143
(br 109
(k 7 14 0x21e6fa1d472dc31d5a5997e5b8ad5754d5c8a548856ae53745145a6ab659a2ac316e2fd0f34cb7132df5c92243c53cfd4a5153961cecc993e5f94e6389f29cc7c485ca7cc7bf9be5e499ae69aa491540ed629ac79cc4ca2a2a51473455b227e735151544a9331)
(br 137 (k 7 12 0xa7a9a266f2a4903a9ad69ca7c28d3e27d630f665c3ca35f9794e5496982cd42beace8794687638bf28cb340d274713f5fb0e17f7761d679998759d376f89ba7cbf29da73b0c734cbb9386cd75275161e24e9f2fe06c3) (br 88 (k 6 8 0x27cb72669ca7ee10a4addc3630c7a39495bc9ca98b9ccb52bca93311676f94e4393e37d495b8cfacf3343d7f3b) (br 81 (k 6 10 0xb74c5632325349126d31a3d1458e9a534a5a3947c08fd17f03bb9155deda14b835c54d51e8a64662c326610e49b7caec3d33c18df27cb721c9130ecf3b) (br 186 (k 6 12 0xa3d14e149c55eb6a6b0ca4b128c8d9575312debeb585eabe931ecb32f7830df498f65bb4c69d8e8e51cafa9b4558c4b94e466aea396ee1a98b897a70c3d392728ab4c51572a4a732740d86bf) (br 193 (k 6 13 0xc737c40d335ca928cabeb5899b8531a98b324c4db4e8e24f4962ca6a2b339d9394542dc8f4bc9c1996e92c0c2d7425157936b170f6198ebf) (br 200 (k 5 13 0x1472af5309fbf55d534bd5c9792c9a9494d2448c35b527c4945384bd8c94553672bf) (br 179 (k 7 15 0x16ee149cb921ec321e4fec26f93b30e8e871453868e21e76464b95b869ddd4d618245d98e56cb36185c51d53a29477095f938df9d986332a6a39634ccd337e765b89151d86251663796e1dd472dcdf31d0e5dd4d6190449a764ee4e5dd4d6193c5c46951519bb8bf2b4d1466b69fa2a5d12e9d9454ee9a49e2a6b27693986708a3d156328ee149d3b18e5db0d0e79) (k 5 9 0xb324c4558b5257a70b0c2f692c5adc9c95330cd3c596ea4cec2de7733)))))))))
(br 140
(br 107 (k 7 15 0x13b0d70f0691c57a688a3adcbf508a113b3edf4bd5cc54be97d6b62a46975516da6667a18792d88b6c3f0222619d096d6b672a514b36d72639765f8ab5a8b5508b52849a156b5344c72fcbb4e8b52ed1a36f1a36d132ed7a54e7b3f) (br 111 (k 6 10 0x13f12b5993b2fcbb9fb84709330913f454b39d9b7130859daca1fc6b8193f515421f481286fa2c31525d3f268ba55c9da5d5ab9) (k 7 13 0x44d2b0ada8f8b57cdb4ce7625d578185b6776128575898a3aa71363cfcb714b40c85b6afa9e9635ed752a695c941474724d87574b94b4f44f676958c34ecb740d47bbd5c899b25cd8432cd984973255993d2a69dafc5cacc3f9464bb6c5cb4cc79f8b197a9dab2c315fbaa86b5c4c5655a9d93b3eafa5eae62b0f)))
(br 146
(k 7 14 0x9fbbabe5555117f4b9895f27eb72724ea9cfc99996d737c5fa7e5b8b12b4b32e5bf3b0b75ea766ccdd2b0cb849725754b619ae424d72895d37cbe564c335c5cae2559af772a66de4d2e18e65c2432e137712ea5b0c30e9ae149d1216a5e93258b27092e451d33bbc9d661b6a5ab4a396eaf9b773157545636d68e1b64ebf9885fc24b917e69b84d79fc3c9f9be6b96e2cd2735d4d4fe1f03)
(br 137
(br 147 (k 7 14 0xbf58d0316169d7f5d56b5f99656d3f6ba1e2b68ad65a94c45097ab927f092c298d253e17659a7d0f29d6b37d275f0a4a72a15f46257f5166259a2a8b5f86ccc5152ce1e2848b43ca76984fad7314553f2adae5acb5dc58327ebd1bcab63d1c31d665f591234798a82cc66bf31c4959eb621f6b125495d662c3) (br 153 (k 6 12 0x13b51c5f84fb2cd314daea968aafe8eb398357cb334d4f0f15f8aa9a2853b9f88acec5c9625fb6e1ed704996653d9cd79da06a49b6df29ea49154fcdb2ae8ec7) (k 7 13 0x4eca2b7cc709f34cdf31cc3a1a96287874fe770f0db639be6bcdc36e1e09f5f96661c3cd734cc7a586cdd67ea2d1c9f9760db47accd111ec30b93668eb3b2c61a9c5cb5e1e53d5f29d4735d7e2726c8cb7d0a3911395268e55a858e206a4a729f172db4edbf15)))
(br 138 (br 107 (k 6 11 0x2fa84b32534bd5c97d9ca92510fa4e89a9ed041f44d5c962651594f4b15e93a2e4a313cfaa10fa244a1b68ca8d) (br 147 (k 7 14 0xc732cdf0d955d0ec18d9b885a2897abf05eafa9bdd6be2f699d7d8fb08c737d5fc182756eeeb5a7c6399609db0afd0f31cdfaf8c7b5aac11b493c8b1848bf2c572b72969e8f221e6cd85575fb0c9b90fb5951566af3b) (br 135 (k 6 11 0xa78f2bc9b229ba564541acb0c448d2bc8bd294c36ccc458537127913cb4a535bd6347d32afaa09594dca7a567d5097ab9) (br 99 (k 4 7 0x55d4f4dd3f56533282c3) (k 6 15 0xa3a9f2b4c42bf5d5457f4e54f1b73e59d46c69592655fabcec2ccd12e6773329e988ada62bf29e773f0db2c5725d85eae498d245195a58c256f37))))) (br 135 (k 7 13 0x1030e649a062fcc761c9c4ed5f0df499895d509a3dde4e276a3c9d0999acc1869de0c6da969355c9de5eee538a705717e93618935ba8f7793a5c1956d5c979365c22356152d345bb0e277a7348c761d7b5d55137d56a285ad755157e9eb0caca7ab718b15f122f54b8496b55d3d6cd1caca1258a7b5f93cc53f) (k 6 13 0x2566895a2fcdf5991216e9dafc6f23d2f771332729faf8c5a2cc8df54ba3854589525755f98f7d4dd86272bf9dd6c598912c72252557c1941644b562d37ba94730e973128eb3a773f)))))))
(br 126
(br 143 (br 156 (k 4 6 0x2c4524d1556763458713) (br 152 (k 5 10 0x2c53b384a9061544895f979ba84da853b899555e4a158ae45f92751627491139d986d9) (k 7 15 0x1b55159d19432b3a895543c962c0862b9162a94f434cdf8994727cb75f824a84a92267a6195b514a3176639bf1341da244d0717ee15cd244cd4589a064ee0ec92929e93b50b6417234a92a7afcb14f5c2649b2b1a8a61a7751))) (k 7 14 0x28298cf49dccc5064e4f49ecae625e5413465b0f21e96c0d390a4b42b928e58b459128e6ccc64f09149a384eca15c8c7588c75dd1e623442c4e12a542659479dcc67a30cbb2630f21e14798a929ca84b993afc2ae6261b1db2173204d9b0b85091af3b29a9fd1c84b6e664ce5b131716c992c0b22708d94ce921b299d25422b6bb4cda2324d91a26cd267a2b6a9b6487cf6631b))
(br 132
(br 108
(br 99 (k 5 9 0x9d2a22f6628913a2e91232c9444eaac4889d546b625564c579496761cca526d3ead09d40a8319) (br 95 (k 7 15 0x40d334c51524b13326b393149586b5c6c1955d2aa32d4662b68ada92989924893a71225335464a4c55150498af45e9345d5c8a8d1caaced5b2709dcc4e2268b24955544855db4bd1345d5c89d2e63211ba69c255d1c8cced5b0f) (k 5 7 0x9b2e492a6289a252b2b4464b9619136589f4644fae5b70f)))
(br 138
(br 140 (k 7 14 0x1672fd135641f5123295ab6dc4449925cf4444ee29cab3c117254e844ecdb2dcc92a6e2711539119a5e8bd335125b502648a354cc42655a4e87d66afb410934ed7254cc32accb4edbd6b49d9977d4e94b44d3b32d5ad1) (br 104 (k 6 11 0xbc962650792ac29146da1dccb1a8a9ad2871453b26a742e4f21e8b9329f4ce8a4a76da32d34ab8f265a76ad) (k 7 15 0xcd2f5516859124418181a726d5349358817f033c8cab111a9332d5b6d2246d986558fa449ad6f4af97babdb45c8635d6745c91381498892b4d25b47d2e6ca2e55d2349d2247d2dbad6750a2bb416943d17f69325962b4aeb7a6519a8d326761f4244b15c95b410f43e9228d5a57b3104d2371a329512c4711973aa6ada17232e766349)))
(br 168
(k 6 12 0x36b3104ed62a3a66ad346aa2ecb12f4cd674d1a48b12edb54de6327126a9a6e5ea924ad534dc329930316abd52562658bd54c5fc0d4932d7651d532a78b99c9545)
(br 153 (br 160 (k 4 8 0x9330aca5d8c72fd3b1949d49) (br 104 (k 3 4 0x851ae9332c93a273b) (br 112 (k 6 13 0x12743d2b20e9f9ae4e9771910f2d4bd274bb35e33790d78ca5689a1f6d02c4cd9dafe0e9fa1e5b9ae27f79225965dc94839af49) (k 7 15 0x38c955513992a24b4d2441eaa87a3646ef233ebfaae9fcecabd1c2ecc735da79fad35f10358b6e4a28ec7afe895e56527483ac54f44d1ba48bcaca932ec6ba7435d2634a06618cdc420e93595571ec9f40e8e5b949489b66745ea92655b428ae4b6ab563a1)))) (br 93 (k 6 13 0x2769a66a244eac4a39565b9878d23692a577913f8da56898b51fe4e9309d5e692b4946852621134792a921c2898c919bcaf42de8f0313ecb11233572688a3c1e3365) (br 78 (k 5 12 0x49a7681ab4d10992e2c4993312049138676a48892fd0a3857aa7) (br 73 (k 7 11 0x2324674261102489c2c097aa4de438902a4a6270d944c61e55966699b62369fafcdb2ce0e2ae4e6ba241b45d52466992719289897aaeafcd74484daf434d7a5d335722aa98c9d1b44c55eaac885325569a2b1) (k 7 14 0x23285276a48e15257b8d1227097a42a93792322f4855cd94292bd5b55d0cda49c64a13b2dc9a2ea144daf489c0d7224abca62bd14d1b53192a1e95a4f3b40d5a68ac43853159676a490a49442ae4d11279dab562819fc6d9272049115a40cc4e19d891a48a9184510e4813857a42893ced73215572f2988d331e4abd17b5d1aecd2aa3c97aad58a0689))))))))
(br 138
(br 108
(br 135 (k 6 11 0x1367aa1162ad2c2b6ae417ea11c51a32c912fc51d8e872e55a2fccb6e4c33267a5ecc4585315cd04988d232d4a2b57d4b4bd5c8bd2e58719) (k 7 13 0xd4cc4a11274f9136d850a7da65d9192e58630c9f36d7d2851e27cc34bc7c9893b5c850b269dcfe26262b96191b5fd4d55c56afadb262bed1cc34ee4ebf12228450a44691cc1b4bd48a1e62043ab28d5055b314649d95658a854a4f450d25414c64e464525315c50e4c97b471398fa6e9fcecc9af2ab89859a2586c7))
(br 140
(br 104
(br 93 (k 3 5 0x2e4b735cc31bf13) (br 78 (k 5 8 0x17e5496663a945face639bf130cb87a3e63b0c5f95a54986d7) (br 53 (k 3 5 0x2e4d730d131be93) (br 48 (k 4 8 0x3fada96a94c92a43eae4ad) (k 7 15 0x47d0737c5ca7a529321e86fc4ca3568ad2fe5a294a92e9fc6b96e8fa0e6f9134f4a52643d226518f2ad4b45d3f8bc2508256a5aa5a7a2e97e3c8e42e8f231e26a597e431134f54b28c79568ba2b4a9266a4ae65a2e4fa4d0bf1e4fa1e8a31e55a1c479204852e9671e4bf44e5a57)))))
(br 80
(br 157
(br 152 (k 5 7 0x6bd5c9faaedf2af432aea5a7f072266c5922b5bd5b6b2b88899a73375) (k 7 14 0xc755d392a56920eceaae9ced45a6d647e72bae649c8adbae2c37cd34ff3ec696554d4757ca9d8cbacfe1e4e4a4b177f596d235ccbab86faae871846b274a727cb763e044e972668abafeb2b33813eb9a5ad7f2d381bcf44beb6a9c89d334b92cabeb327d14e41a265c984639969931a9ede703c118e698c95f8c747cdf6696d5247120d365d5474e56b89838ab265a26ad2274725dafb1))
(br 91 (k 3 5 0x5197ed72945ea5ab9) (br 169 (k 5 10 0x47c639325e8c743d5612ebf43d26cd0935fa0e5393e5596665ae463a1f13) (br 163 (br 79 (k 3 4 0xb91564ceb479) (br 73 (k 4 8 0x4d26cbd5fb345eb5ca5cc48793313) (br 61 (k 3 6 0x20ecd294b935d13) (br 55 (k 3 4 0x262c737c29d56d7) (k 7 15 0x2cf4144c2120469264bd19659dac32d9a52972899ae4c51253aac639965593144864a1d3b831ae98a2623556c193144ee22e6be44cb9289323326235d132acfe2ad4e3f1661a4395055632c89c1931b897a4c92c6b8b33f8c23593a5386ba275f6b48f4ad5657))))) (k 5 9 0x146df43d1314ed713144d4f41d0f5585faadae29253aad8f5f)))))
(br 100 (k 5 9 0x5296e4693254b3461b225ca044693a5c8cd19b79c083890a17f5752db559d89533117341) (br 76 (k 5 7 0x33466b0cc7093668c737e26166c732e767118623ec337e7637cbb30d728118666ac741) (br 68 (k 5 10 0x6bdc59a5d9c44f48d2b4bd336e33126220d646194a810bd17b91408e20c3ad2b2cd2f662b9) (k 7 13 0x362bcab46110420a3e288c2590d72956e598d744c52ced961a57a5d828b34a54c513b09c42956e61a045284eab59b4107d3350e1be7f0e48555903216be2b2852a4790727d334ad49856d847d5f4184ad43a772d2f5020873e8cdaf97b612be43b12613887f32cbb0c2ad23e566767d12665952cd2f6620a2559f4a91635671aad1632acfb7d3025487149af682b9))))))
(br 104
(br 156 (k 5 7 0x29452b7abe9546b947899876d16d2695ab90a11e6da7d) (br 152 (k 6 14 0x58889996ad5b47d2ae65a1f3d34da456e954107d21e6bcf6d2d2a24a0ae44ea822ed241422c83a85224914e8aa3288918e879be5bcf49ac9) (k 7 15 0x6446ba4e64e047d034cb49a6455a3eae40712157250d34a6a94529525ddb49a0a964a967a4b4d713bb493296a947a2c4294a9b49223ccf4ba244288bf509776d3e87d0b45fa442a4916493bb4a945285a48d34649436d4ed24be94f618b9264c952464cf64e2e5af41)))
(br 100 (br 92 (k 5 10 0x588b124662be9b45894d5249b39545410892446d98848cc539b6b355d) (br 156 (k 3 4 0x528c766a8551) (br 68 (k 6 10 0x6684d2349da4ed424461205512853a36e7446a62650e25895d5e483da49198ab209b4e8cb31a899b3d) (br 152 (br 50 (k 2 3 0x8d1346d) (k 6 15 0xa9093074bb38a942442ec7f52a14812c6da6d0a72ece28d1651cccbb6a74509875d1225881d0d53a1eabb9d1023890b3d14a6691a2269d2948d335424d0b13691a1be65ced472ad4259)) (k 4 7 0x32ada8d274498912ccbf55b344f59b4129351))))) (br 152 (k 7 14 0x1690a3495642f6d2ad17a2cabd52466aba5eda4a2b9694b48f45657215a2eaf6690fa1f6bab922549b499417a7d1944d2d2288caad1b456b3572a4a7b410bd274d244a9244ca31ac2fd56a76743eb3424cab66b3a4d0711a8fa2dcd75389a35962bd5ca8428adad2a823296d34a2890ec8a82ad33a4295abd5caa48d) (k 6 12 0xcd29f8111fc899ab129e8992b4fd1fb685a2691f6695a47d8396d84b4ac2a8a822774d5b4cd50de4d093258aa349))))))
(br 150
(k 7 15 0x19aa11428138483907b28a15c441204a9346f22dcd727f4754cb0b6cc256c6b99b07358b89c2b0af33b54cdb3fccc35cb0a9c63d5dc16c4e19d89f9a18798e83a9e8eada2440e8e9f9472de0e1a270d1e66bb153a2881344bf618c8d6c59563adb1b6717f772cf3f7094628e895e4bca859a335456dc7c998bf28cdb8f84b966bf36d132a61e2858ed9)
(br 140
(br 108
(k 7 15 0x1612ac4c5090469515414c425d5a3c902428ad5a942e133abeada4c51a9eb0c99ae49da624fc8f2cd862e25ea634727f3b36c9894a59b0c4ee7f6789b1c18f134f5339fd3c31ece27d3127e9ca673b30d7e27d034cd3b9e8c35149fcc5b71f1669f88251d4b98931204d22848127a6dcc5135285a4554492e52a9c2f662b4afc5e9414eacd864c436cda99db4a0ab57227e2f662bf0ad2857ecb30dc30f)
(br 143
(br 109 (k 6 10 0x66cfcc31795c5b56367e87cec66ce4b68b9334bd2b54234261634a260d5f2f683451be335714ecbd9f8aacfe1f31) (br 158 (k 5 9 0x4c5071c24f95761a8f1b20f032a6236abb8470b3531a3cfcafccd3b) (br 102 (k 6 13 0x25c99a9d0f1668194646d0343d574e47097b3f4c52617b3f4c50737d1c30933498e243d394cdc298cec2b5c2504e125d3254b0c16656a7461708b3a09452a66264972b7) (br 81 (k 5 9 0xa50a54fcbd2687244ae42953f4089768b0c9dada4e97b31) (k 7 15 0x2e48da1e5db0cc737c20e615c89da7e61528b932549285121f4811075deca4d0e23c902b50e13ea82429038d324b2b1aa11c379b68a1468205264f984a51c33b276390bb70a2444cc4c3112a1568d1224a14e8e12e4a72757abf)))))
(br 93
(k 6 12 0x51d5b4cc99d5d03066d1cab30d3268b1cb714744af2b2a7a6892e2062bd1c6327ac32ac2fe8e55cce7e98b5c9f966df17e9ea9e9893e2e4d14c5566696f07)
(br 153
(br 83 (k 6 11 0x3849fb4b3ed71c2b0c3cdf3621c33b55cc21c25cb7c269c24db36d254cfc2e4cd6f96e63acc1b7134ec6d4fdbeabd6ca995366a8a5168e2e4a56646696e599bee10612259aacd867707) (br 68 (k 5 7 0x584a50a1438e2cd19b710a15f93e4fdae83a4c5f9aee1) (br 63 (k 5 9 0x2e4b731ca398eb30cd40d7e4f9ae63cfd5b17eaca7a668bf3368f07) (br 53 (k 5 9 0x49b5cb731ca9a9eac8b7a285f96ee19d94b28abfa399b070cd839b75b) (br 48 (k 4 5 0x692846f96e34cb98385cc1dae93) (br 43 (k 5 11 0x5994ab704d509722b5c240ac2688d13853b3b1673360e9fd1cdb) (k 7 15 0xdf33aae6b8bf838e45b9ae83cf46894a66863b7e262ccb732dc23445f99b071b4669533f6ba74274b56b9a66d93e5fb265b98e10e33afc8f32cd336c9f43c3352636b5cc79fab62dcd332c6990a4eafd591a254972794f4509c264b360e4d)))))))
(br 173 (k 5 7 0x13f55c70d151b18e709531341c41e7e44cc32fe073d) (br 178 (k 5 9 0x89d156355c83d2d1b4e46f8cb645136656d0a1b491b98a0ea787a073d) (br 158 (br 129 (k 3 5 0x27687a37071c33f) (k 7 15 0x2fcb341d5724cdf192324d12b93141e8e2ae54aea8d993310cb66c1d4e29c8dcc507358baa37311424093268da46bc1cfe2a4c9284b491b3266283a9d122ea8dcc4baddd070a7509024cda5270f20e8984f841b1d56a120450a6465b24e153858d13a3abe4f9b6a11bf572b85aa9d57308509c2a722747448b59b7811a7c0e74a3e3d7355cfe35ca994f0f41d273f)) (k 7 15 0x10733e41cbf36e7631cbf89cfc2fcdf5ae7ea1d8c51b07570d3838b89c33b54e7e89a574b13b2655f685124fda13d8b9368c34b9a1529666d4b75b444d4bafa746d6866260d4b83c3c2bea132d579f957b4a9283c6c9fa26598a12051218e59c4f4339))))))))
(br 131 (k 6 11 0x52c6697327565410bf3353d27a44aab5928f515266663581142a4d456227f4727cb74ee3ee10db4fd534ee3e5d8a89c264cfe8f31) (br 129 (k 5 10 0x23ea89be9ca82c91834f55336e3e54527878509730fac93f89a76d9) (br 135 (k 7 13 0x19248d35695656d5058629a59d4541938b389b645469a2974d6c933aca824cf26282c6a96d95467ee126e17abc952b1274c9a38c318689b6caaac244d4bb6d1db215a145792d51258aa2b92a2c91b689b663f31) (k 7 13 0x27a99c9c70a97470d737ef33f0c7a3a67390c76654ba3cc41b69fd6c6dcce4eb3939524c0b4aa5cc68e4c5674fd8ed92d2a09494fd474cdc251d339c89ca83274dc61b1db252557366631b266a6ac66caba9f8d0ae270d6cc3ae2adac6aaaba619b73f9c8a4e057b4fc9fd75639889eb84c956c4f8cd6196f310b6d6d9a9ed0457eb69fce6371f))))))))))
(br 112
(br 163
(br 157
(br 97
(k 6 12 0x10d3f5012dcd71a681c4d3725b0f24e81a6e89cf495a74424afc9d7e9ba1ed912e69a1e52d0f5b90f44d971f)
(br 85
(k 6 14 0x6714c809b2a30cd98a8a96c3d2741c2753d8ca06809fa84a4e87b7c14f19495076facc464fd495096fadc92a4e4b96e4b61e9ba0ecb0a78ca0e4fe26d7)
(br 91
(k 6 15 0x26283c652549c4c4a535e32929fa87a1283a9c93a5a929fa83cf483a1eb11278ca669ba56a6a4a86a1e98c0435d078c9fa87a129d0d34face958d6659362132752d671f)
(br 43
(br 107 (k 5 10 0x4e666a59be9fc652725a7ec0c5f9970d26658a5707) (br 111 (br 143 (k 0 0 0x0) (k 5 15 0x22545595264ea7b1940d014b4fd24b0913f8cc9d2b25b0f)) (k 6 14 0x43d0747c9684c50f4652d518a6939f90f83a568fafc5fa6e5387f8fa4eb317f32e3e9392d4261ed3)))
(br 37
(k 6 8 0x22d3f21e93a7c50d2689afc49d1f6facc8ca0689a1e37e3ed3042b4d3e99b2c81a864ae0e89996d7)
(br 31
(k 6 12 0x12799a86b1a26bf266b1a8621a26a71be95a8c41d2d425be95a268fa6eb323281a3e89a1ed323e8394e5497259b2c2e46fafd264d996d7)
(br 25
(k 6 11 0x471dd26bf060b7d26a709f6fa6c465266fa1e9ba8c47dbeb323e6f88fafcb123eb34fb4c8fa0e4c5274b52547d7ecb13f8ca068390389996d7)
(br 19
(br 107 (k 3 4 0x21b0129c9d) (br 111 (br 143 (k 0 0 0x0) (k 4 15 0x93495374c5392753d40d013f52d4252b49d0f)) (k 5 11 0x41c0ee935192e4652d87a0e93a3ebf23e9bacc87a3ed3)))
(br 73 (br 107 (k 5 13 0x4fc9b99a7b1949d2b494fd405031674fe6681c4d07) (br 105 (k 3 4 0x37d1f40c5faeb0f) (br 101 (k 3 5 0x2fd1325b0f41d1f) (br 89 (k 4 12 0x1dd0714e58a729ea6281a0296a1293a3edf) (br 95 (br 59 (k 0 0 0x0) (k 5 15 0x404be3fcfd4314c87a3edf0d41708e4fa56a5305271b4a4b16baa5c92a129ea1a98a1e8fa5707)) (k 4 8 0xa566a9c95304d126ca3)))))) (k 6 12 0xb335cdf1fad3152af9194b496d34a22d17e6f9a68d21a87a2698a3e9686fc953727f2747d2d1be99be9274b46fa0eb1366b243d2747d2da68e426d7e4ea3e53996699be81))))))))))
(br 132 (k 5 10 0x40e1b2b20f1943d5b237374e49fa0f1f1faaa89fd550156a3327) (br 126 (k 4 10 0x56cc141d2b21b334c42c61b2d25b0f49d39) (br 134 (k 6 10 0x2c4abae6a4c9466ccd31133b28ee5090781cac6baa29e899b5cb35894e5b9514f4a76fa1f2d13f2ee6698a7b19) (br 128 (k 6 11 0x37cd747d374f48faeab6aaa9ea9427b1993a4a9b9772f4bbdb63eb32ba9ba1e8ca7a4650f92d6c1a66fc7d0fb689ca931f43d9aaecfc4f637692da66a7b31) (k 7 15 0x16d52469b65632ceac9b3452963ab6a2938d5da7a47d575258d5891f5dca5cfd076cc6c699075394334cc3305b2634a334cb7335630f145838aaacea5c7e7e28ad2cfe56565855f4cd294c14fc66d564e134ab984756d487a562f49f32e0e93b664a2aea5c7cbbb6252983279ec64ad86cc6e4ab2a06aece4179b6d156566632464b15954966a7b312b66ca1f2d))))))
(br 166
(br 157 (k 7 15 0x21f2b40d674f428a6ca67018f9ae95a0693ce4297018fab28393d47d3789cc449e7a1495f987274ddb28098f2dd4999a621af334de270d1b268945272ceaf2a2a548916ad131a5a9b3498f9491a65bc7e6689c2458a129f89fc1db21629330c58df56b162b78fa7a2671f23f374fcd78093386899c7d3d89c952d) (br 132 (k 4 8 0x809b22c4cd8fcdd3923f3343456aa327) (br 134 (k 4 6 0x80a7b2b2c6a5ccc5ca969ecc525) (br 126 (k 3 7 0x4de7b1b4c5394b50f) (br 150 (k 0 0 0x0) (br 152 (k 2 3 0x10152507) (k 6 15 0x57c87cad332a6618795256f1f14921e5c9b2aba935349953c7907558abbe90f6190f524ab21ec33790f2c4bb404b95256f2523e99a5739)))))))
(br 169
(br 157 (br 143 (k 5 9 0xbeb1edf1a6cb18f5863298a02bf1a62c3194957e9f2de33a964b9096f9013f61eb727ec3) (br 137 (k 1 1 0xd9) (br 135 (k 4 7 0xbf34e666cc653719b2d) (br 140 (k 5 13 0xbf52c5392e6bcfc126bf53c9f40c7f2dcd79993a4cd03ad9b307) (k 5 15 0x12b0beab25271e5bcccb156cd94fe4b073f50140d09))))) (k 7 11 0x4ad3f10753e373d4dd390d98dcc441db280a6e868d987c9427666809076ca7b1910d99a0695a4a9fa1f2d27e998b74acd9a295752d339e8bbc3c5baeeccc6c83aa2be9b345929454f66255d0f969251265296f458093f516131f))
(br 157
(br 143
(br 126 (k 4 7 0xa58df89ce55151458a273120f3d) (br 146 (k 5 10 0x1415c57d5acb717a2fcb1bead65b99b0927e84a8ab1897a5a665b98f205bf071a659d776f8ef13) (br 132 (k 5 11 0x17d1e49d52ccd1755aefa34cdf30cb75aecb49544808cdaad045aa67393665b93a5e89cafefb45) (k 7 15 0x26649ccd4cc1b37dbaace24d9b3f52eab1913f8c91993d255114b59d8357c95addad5948119aa52ea8397f7d8cd146692e699beb7b02b1ad6a5967a2cf437f0a1552e336b660a7e89ce4365658ca7b31))))
(br 108
(br 131 (k 5 11 0x1334c5192e452d274fc93cce4a86a1e49d33204999763298a56bf) (k 6 15 0x80a55091acb113f4ad4e4f91352c9f659a70f081232a88db6b565394b64e49d4155d59928b5ab327809332b695a7e59c9e1234caeb029cd5d7719e2625e9e62d335d61ebf))
(br 128
(br 137 (k 5 9 0x1396fcccd727e36f5757c9f6fcc4224692e4ab30c9f98c3d37) (br 135 (k 3 4 0x43495a671917f31) (br 134 (k 4 13 0x292bf29c9f59aeeadc9d3f53d374c52b) (br 146 (k 5 11 0x27cbf2dc57d6f5b5dc56d776faae53a24974dcd71be6b8d7b5cfd31) (br 152 (k 0 0 0x0) (k 6 15 0xdf53d3f13f2b672ae9fa1fab32953fa0852ab67f55c3cad4c2a93452b6bb91252a8aaba873d4fe3235d3f81c9c55d4f35d3f4f633334dc9fa6f2b))))))
(br 168
(k 5 8 0x14993a1e99a630d06b97eb14ce1b2d1495064e87a8b09)
(br 88
(k 5 8 0x11317e35cb741d2799c3435e664cd4b4fe0e86c9489a1f09)
(br 78
(k 5 14 0x4f8fe112df41cd74fe67194dd394c52b44c8cc3d09)
(br 153
(br 68 (k 6 12 0x7b538ce93afc4fc635f9a67f27d4f43c49d0f5f8bf2acb353c1c838d21264f0d4698c9fadf02b6aaa4a8a9ea4cab8ca6243e5a2fe1ad7) (br 63 (k 6 12 0x14e98a0e6b8bf27cd79fc6437d0735e330f2329cc9c9fa1f2d3f4609ae17e9383a7e4c61a89c9509) (br 58 (k 6 12 0x465394c52d499077eb7ccb10f41d2749afc5fb5c43d4e938bf2ccdf8386fa4dae305029f0d78ca0e87a62969fa92a12b7) (br 53 (k 5 8 0x1275f96e6bc1d4f17e6bc3c305074c63289a4e2b30744e4adf) (br 48 (k 5 12 0x2eea5907c68df55d4f35d07b3a062fc9f35e7f193f50d21e6996f09) (br 158 (k 5 12 0x29e6b8bf35d4f37e0eabc65313f52d44c83a2725) (br 188 (k 4 7 0x86965434725150d26c6487c242fccd83a7f25) (k 6 15 0x1694a8f31944d394c52d3f509040ab3554b443d8283ab252d96329ca62465494e531899399388120ea4a6293add8f86913849095264a4d))))))))
(k 5 14 0x132506bec7ae2a4c9c93abaaba97074dd2b4b53124f0d3f513))))))))
(br 97 (k 7 13 0x1771b4ac8c9faa887f25c6d4c60235e0617eb3544bb84c9c86cdd3f262aea5a7ea124dd694c6030f1453064eada7e46e4a236a58afaceaebbc667a466724f6629683facc974c602296a2acd5b4fe131f) (br 91 (br 181 (k 6 13 0x81a86a5a6296a4e9292740d0728d438ccf5092135127a95a4a9ca62968a541e131f26ea1a4e8f92547eb6b493747d665266301) (br 193 (k 6 11 0xada6259c05514f498966b4ccc80a131f25a8fa4a80851c0572a489d4055b2daaac7d3d8c91f41c97546124cd5b2333d25692c04bb23298a7a92a5b1fd9884a5b3329c8ca4a95c0484aeeb377) (br 199 (k 7 13 0x4f5192744ba6259c051f23ebb23e879ae6090f4b91f5991f4960e930d69993a53a3e5d94f35d0f23f0749ecc4b966839014cc8ccf4bb24b1f31e6c4252d436664667a4952b809258f9ec4de024e94e5daac6096683898ab7014f493ccd1f3d8b341c56e029ea668f9ef664055b4f49bccd1f2ef364053d2ed575f) (br 205 (k 6 10 0xad94791202a8a668fb347edd48fd9c8fa4b3d2b699d644952b809194352d33575999199e976465314f52d4963f77) (br 187 (k 7 15 0x13d27493a5692a6259c0493a12bb2329ea5a92c7c8fa1e49d0f4b919494fd6088cc9d0346c6f97f1f53d2b59887ccd5b4955147e0e930fd6092743d2e136df32d6647d258388ca5a86ccd3d274a712eada6259c04bb1256697ebaa7b1f3186c8f9094e85f56c972ce025d91f43c7eb048fa5cb323f0749ecc465094b50d999199e9194952b808b14f52d4963e7b20e848971ac938093a53976ab) (k 6 10 0x8fcc55b5a44663eb33050713156e029e92799a3e7b13d8c9fa86a0284a4c49cb34c602465259e976ab)))))) (k 7 14 0xa326e6b9ed9b21e84a1a92a32304b341f06364f75926e539ae49519ac8a70d89c84a1a92a1e8da3f6b17e3064e53a0e6ba4c86a328fa946ba0e37d0f35d07498d741c8794e3698259a0e93138d741c6ba4c7237d3743cd741cba4cc65a1e6bc04d92eeb241d094354a13b3d24e539669b996295af0120684aec87b66d6ab)))))))
(br 143
(br 128
(k 7 15 0x13f5bd338c936a30b130666b79fc2cc4c572589862e566a313f5554689e4c2b19d4ed316729e66a584d9666769afca39875350e9baff0f0d3aeea759c5f96747698cd2b51a2e48751ea213659ae4bf8c9829bb7c3393959cfe54ca7ccdbe14e4fccdab266a3b78b930c9169931515094661eb7)
(br 146
(k 6 14 0x504bece4aaa7eae92757cb74085bd35855dd5b4fd5fb08bf37cc72dd625753f98c24a128a84a9663abe5b8d90d9599834160e4f071a634c9f54abf13)
(br 132
(k 7 13 0xb89c4b12454d1272dd51a6afa368a34cd0f41cb76697ab914117d28922a0d25155c9f4a2aa2a499ada858d273a16458aa349c2af2335795ca5499aca8a85b9be9cb4caad46ba19246d95416697a29d9731d472dd51a6cc48a87d45545be9455e88ad4589504614c59b19)
(br 152
(k 5 9 0xa9db5652f4cd4f4a0919506ea31cdfb594b14ba9ae6c737e0e11aad274cd9cc554d)
(br 156
(k 5 10 0x60a82b952460a7e8a89a4fd15be8ba204a15f55a304a166c6513)
(br 140 (br 158 (k 4 6 0x185454c11839398f0737c2d64f6b) (br 138 (k 4 5 0xcd5f4518993058f5119aa8a8349) (br 178 (k 4 7 0x186c4ad6b31365c97ac115aa521f07) (br 162 (k 6 12 0x22461c68eabc9b2a11615e67e3694a83a0466a56b697a6cb046b6c2baa0f510cbb68fa5697a66d042db0725775a8a837d) (br 96 (k 1 1 0xbd) (br 160 (k 3 3 0x3657920f51) (k 5 15 0xbfaceb9b133f61507c6b6abc9b2bed84585b2bcdc419b610a74aefab6dd67e59a0f51))))))) (k 4 8 0x16254982895b4a0ae4ad18544a823e95b51)))))))
(br 128
(br 135 (k 6 10 0x2dcd337c6997e2fc50a125c95c619ad6f2b0bbafcc327da6b69fb1322aa8ccc7e9be37d153f65719) (k 7 15 0xfd13f1665cc25be55e0725066982df8cccd3109f9fadf8ccaca8a32699474fd572ae9fc944d9a7330b96697e60c6451d57b4a83316fc5499a9ea382867eda4a1555bf5751e631322a2d2a0c54a19891595a9e284c153e32b743419a7ea9e9fce6324fe622333f55e4a4953153e1a27eabccd3189b5c35e2a959fa89a8b37))
(br 138
(br 152 (br 155 (k 4 6 0xd352d571a70f12d5057260992df) (br 135 (k 5 8 0x14b2c45298689afc6c93a58ab454a32d7192cb23296992b4aba2c6b243682b9) (k 7 15 0x1755a45acb73f93e5697e65dbd4b0b9325414654e438c14656e2fd3363969424c1325194b68edf0650f451424c109b545123897e5cb252d505bea5d5c44a325699619c2b32c5334d7e464d36fcfc63a961413fac4a92e6ae2e67ed715757e960ff9f365571ce7e63855d633fd7d512a743465bf07))) (br 140 (k 7 14 0x1075ad254b4286b996933b8a4a41cd743e7a212df35e728127e1730f192c7938a996a73512eab2b02606b2b6a5a92a7a9c9654e54be89594953d4b76228cc7a8b0427a7f364c72de4e878beaa77599a7341) (k 7 14 0x1252c44cc83d7d4b93a825ca6e3045cd064a9589e97349a8b2460863b0692bc83cc942364f495e537c0893d25374b6e2b485cc9d3743e82d91336149699b255c912282a8ae55aa4a1b3912754539a4a56181a4aa3274e52b5061a17281169a4882194795a5125cac64b09)))
(br 140
(br 108 (k 7 15 0x5332c33a866586732cfe5f8568cf7f272b7a964293ea332e7ec70b33f9a64fcc10ceb35f85a92a5095a9f98259afd2e2cca74f89f8fc170accb63c9c50d8f4f0c32952e43893dad3e5fccb63c3c52972195b71fccb94eadd8c4fe0c53b0632ca72967ab313e4b93d4dc0d439389b2e5099290f4fd415966307) (br 158 (k 4 8 0x35d250a52cc97939ae294b34c68e2fe0ea7) (br 83 (k 7 15 0x27edf35c59c9c5ba7210c9fab68913254a5ca540892a8a96984a24fd254b4e2224972866596ea52cd4212e4494abca84aaa5a71d8892a8a7ea72892d2c2d9579c09691bbb0ad69ccfcb3a885aeaa7eb7d0d14284b1c5cb5cb798d1d07) (k 4 6 0x668a36097ad708b29996bf10e2ba4edf))))
(br 132
(br 153 (k 5 9 0xb0ab74d5461aa08c72de93270d7b1f4d2cc59ac55f93a7f25) (k 6 15 0xc0acaadaa21556ca446ca75811b351a48a8d542fd3f4ae9347589479c8d9a0c9c95a8b0f44c89cc49f96e6f92640a0e27f2737cb731d075893f41ec24fe62103274fca3c1c8398eb14c5b325))
(br 146 (k 5 10 0x93b65310d751d2d98a729e9b3130525834db660f03139a38d957eb64e53135e670d) (br 137 (k 4 6 0x4c50d4e463a1ed94dd2d) (br 135 (k 5 12 0x1865cd36a230ec30d93a664ad33a0b65311721865cc35b32d) (br 129 (k 3 7 0x29a9ea72bf6cc352d) (br 134 (br 149 (k 2 2 0x4e54f) (br 152 (k 2 3 0xd741d37) (k 6 15 0xaeb0231d4ba8d34a6d852d29aadd264ea78cfb1ebfabf272e60e24e9f53e6ed924e6bccc1b258b04a505f98ed9b6aceaad355b93a9e6bce541))) (k 2 2 0x1bf3d)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, false), (142, false), (130, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x2020042000000000000000000000000000, 0x9ffa8802200000000000000000000000) ∧
    ClosedState 115 238 (0x10000020040400000000000000000000000000, 0x209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 99
(br 126
(k 4 10 0x2bc25cdd4fe569aa8e51e4b0919284c7527)
(br 106
(k 4 11 0x6ca848cab296a4a58a52a8a2a6ca4ead)
(br 101
(k 5 13 0x3495e9f91ea3d8c1ec671ac771cd255787347ccc9f14c4689f2358a2b8cd474c1424ea4ea8c63)
(br 96
(k 5 8 0x92c75635144d9152c55ea31728e9465323a6326727)
(br 91 (k 5 7 0x80a134d109a6a4e531094069ad325c5c98a50962a3) (br 146 (br 138 (k 2 3 0x5cd6527) (br 110 (k 3 4 0x5ac248eca4c9) (br 75 (k 2 2 0x23ca3) (br 61 (k 4 6 0x51a245c9628f2549399aad0d328d735b) (br 173 (k 4 6 0xaf0a7935fc8f112a311e5f) (k 6 15 0xa323c850cd12c9b1a6a9abd6349f263351d42527d78a31391d49c9b1a83f14c6728c862e4cd475090a72728d3418d1229946338894788f14c6728f0a5f0ce224634794777)))))) (k 4 9 0x26caf4b60250d14cd49c66a8315)))))))
(br 91
(br 132 (k 6 11 0xf6b98a6b932c9b1a65c9aa669364cd96a53141fd7219c4328c7f4e91e2c4bd6aacca29965e8ae9498a4e8bd5cb74479aa629662194697) (k 7 14 0x115474bd18257a4a1365295ec12463a15a4dc9d2b282a8853609966ac752f4957249d4f47caf58ca44e91e20c9399a8ab4cb328d7245426d724cb34c523d621424da0ca319ab360c842cc8312d94b06c21831d3364a2e4c1294cd6a8cd3165f191521534553d72ae8871734d45cbd6695f01))
(br 87
(br 101 (k 6 10 0x971ed1519c4b95f55d4f93a6eb314d56e4e3bb0ebba7f6325e19eae8a8a7e0da38ba6ea30cda2894d8c599834f93a7e53e6f33) (k 7 14 0xbd335151375c9422f4cd26e93ae4951a6a991e51a86b613749d72d30b54d94556af438509b5aaa1bb369a5dc8e99a4e973571b33749d663362a17ab324cb54bc94478d328cae2f5573b866a8d7334e2e2b64e28ab3334b510c934b8d39bcbc2e64e8b92e4a48f2e56625f06b995761d37a9ac64dc6723d2f99866c5c3a9633745546c115a2cc93b273328d822252524eaba2ea1648b32b5a6fd))
(br 79 (k 7 15 0x5748552d152c6a7936570b32f870b14ad39847966c14d99c2b58a64a5e659dcd3946baa4a97b162e4e64da9f37196978933d9970ce26c773f8b693c98e61823fca537274b917273599062cd6b20f060fecb1ec734cec669c9c28c73569624251d598fd5a94a3855324ca32cd82970fd6297287) (br 67 (k 5 8 0x26cdd2ccd52b43554659936b90ad518a35999a6aa5c8b) (br 63 (k 5 9 0xb31cd5d4546595c671dd170a324cb3609aa25ea3a4eb52cd9697) (br 59 (br 71 (k 5 15 0x5e9924b53c4c93aa391a649ce12b3284a3166a53849b212529c24dac4ad) (k 6 11 0x2d4ad0fcb1a0c53d2f39b269309d0bd6a99673848d52b4cb6692948acc25ebba2e95e4d6339a8c7ea6c8b)) (br 75 (br 77 (k 5 10 0x23c832b64abd2d43164aa31935e8bda9873b99665abf43daae33847aaf633194659b04cd) (k 7 12 0x45d7767cbbd1c94d3c5e94a569475ad8cbb9495064eadae7931ab5ee9e9b89ee9dbf55c4ec9d3fb1a0c398909ce9eabb86d58b5ab7274ff2693252484b18e89290a7e9aabd0991c4e6c517a0fd3237926cb84880b5537162569cc9d66acc598cd424a538457166379962b9128f2f8cb23c6a997632124899ab339a8c8b)) (k 6 12 0x166d322ca323a70a14599975d1826a9674b454698a3294b94d95a5723aab9362b5c22cca326ccb8499ca2a9e4a5418e9c33710668d6353d4624d3717)))))))))
(br 99
(br 147
(br 105 (k 5 10 0x2753d4a5054b46e92f2509fb58f629aae92ab484972b721243b545b92e649b307) (br 137 (k 7 14 0x11f1bcaf29c970c18f95ec7939136319164fb04fd354439b24dab6fe3f524b7b1e26e7e99884a851f366fe0b2e4d3f5b51c4dcff4e27c7721ed6532fe294dd3063e37925214ad3055f572423763e278be26e9f9cd5e2bcfe3b83fae4c14f87f13c9f4b94ecb) (br 143 (k 0 0 0x0) (br 153 (k 6 11 0xcb0b742852dfd423b9967f10e5b9bc354b732cfe37dbc589922deafd3523aa8c1cb8cb2dd4a32652af0286dea3b2cb7ce52563d5f29939494e69f) (br 57 (k 7 14 0x6ec6aa739313e1fa9fafc1c27caf2face23886b04a0ada9cc944f9366ebf4ad354ceab6031364587b5795a17bf8529babba7f7f2df971ded61fca4a5b3f142a49b296a7c9fa5c37a2e0e182a0a526c972af25d9763) (k 7 12 0x26d5f1bc0309ba6eae3d83d90d96af09b8396e65a7c1ed96219373f0b6ab8de5b8864584c4d8cb57a7e3305f21c3fae2a70a7b1a6ebe1fede58cde2d626c7f29e0e65d8e7e6309baf8de41cb732d934f9675bd7b26e7e53))))))
(br 132
(br 143 (k 6 11 0x11348d4734c80b0a33a8c699854046751a3cab873a9827e9b3f4e5298999746646cb14d574dd9e8c99ce8a616732516a5194a4a96244c9b53b5491ade669479caf655d462bc2b4e5a6b7) (k 7 15 0x2738f4cccfb16b1d7c2dcd54e51f6f0fd2dd426c9fc2dd426ca7c949361ba2aae99a1463d91e28d4eaf232a19c8ac96529b3d5ec85410cd90cd5154e42be7b29112c4a7222686cbc8c9cc659628d4348d134d46cca4524af32ce618c7328d2f217e8a7294b52c5ab3f))
(br 142
(br 144 (k 5 8 0xb93751f6f1fd7f2869f2da5be965bdba9e98b17) (br 148 (k 5 11 0x12b5fc4b6c2a49961139f44c9bc7afe136b93255f3709cae4c53766f6f0cb4fd9c5368a34e731f) (k 7 15 0x1154f4c50af4498a169296c260a83372c3471371f09f96a92659578fc1d7258423d2529cc54093e52c1c4da0e47e7a44b05433911223e8183982b111e3fa3e3055141d1f8288f5bc305159cabc9cc7e2e47d7ac90b929e7229d7a43857997394b62eb38a4afe8b997394b60e182a3ce63f19)))
(br 102
(br 128 (k 6 12 0x27321505254ac48d5344e72a197a226bd658b12f5ab3f22e92a8a89cdc32c7f9fd1c37546a9a462b5052c4bd356271f) (k 7 15 0x105435252feb793908914c654f542cb14aad9f95f1fc28d433f8387317353197138fc844fd1f90d048fa7ea6a2a57caf1429697a57cfd1f90a82b1090a0a86abc952851f2167247e4a23eb92f4a7839aa49682c915f5bccb8ba8e41c1ed4e52972cb19683eac65e3e7e1aa83cfd6f13c571ad7a22a62cfc7f2e65a14665cfd5e28d5348e3f19))
(br 137
(br 143 (br 130 (k 3 5 0x9eb04ad3553f) (k 6 15 0x354155c2d5d495753fa6afab29479ace4535832d172534abab73f17e7255d6f5ad53659454f5393258321272a28a6dbd874e4cb90ca455e7325)) (br 163 (k 6 12 0x8ca2e929a7394553716355e73331194553999b3e24b39406af7f02fce515416668b94348e336f08f32d5791a2e998a4997398ccfc4cd2528719508fda493358d969f) (br 139 (br 155 (k 4 6 0xb9434c9306bfad6a1c0529) (k 6 15 0xaf23c485966a9fa58972609926ca0a32cc1356324850546672464cb96cfc272c0cfd9f2bca1dfd6f90a4b57)) (br 171 (k 5 11 0x18f5fc3790eaf28a64c69ac69729b391978118315909459b93927285575154865a576673f) (k 7 15 0x63c404b5a86d996943544a1ce6536f03793f6f94dfcb7aeebfa879f2decf95ebfb4c6fedec7afebdaef3361c1aa5ec8d37809b21aa57667013266a22b239c89cc065a18339534d52b60a2c4c1325fa2b34d15ac3ce4a6a72c1326b79434ba72fd26a5288f29d7acb9086a9836113223caf29c975ed0cb895b9ace6333f0cb4f87ecd52d454c94667f67)))))
(br 87 (k 7 14 0x21b3952d2d06da68fa969514144956cfc51a87172ae5053991a5a92925af83d4e427d824f07b23d2b57ee67354c92a33230f652b4e3e4ad5711e338574b09ed3193a6982331366990c61296959a69b9cc67c2ba5a7221d0e2e324659fa73286619fd1457e8a28c66219a6ada862b430491ae8c3459faaf63) (br 162 (br 77 (k 6 11 0x4dd1757c6094e7f14e478bf3f25a9f0e63194691c7c6c93745c47374c94790745cfe41d3e1cd0754d238f8735be7eb9) (br 72 (k 6 9 0x3f93e731ba56dbd5d0e74b15f4feee2b14745cb7478fe4fa5c186de1597758f26438cb41ce64dc9f57c43c7e96b9) (k 7 13 0x29cb19173994755d37cfa3c9b94eab87526535839bcc59474e461b188ba64e67f119a3aae9ba2e48d1722f474debe57d171ccfea523292a5ab7a6e2bf6348d5359d434de0e9f1430e7934b865a3ca31826e9fc9fb7aba0ad96a925e9967328781112a329d733f1a6918a5a72b92f94b3e892d4d2308f5cdcc5c93e7f17a52a8f9f2a68b1724fd23d9a8ce71f0abc5d37af87354d238f8733f4975767e87))) (k 7 15 0x25b475fc6f051d2d43cf933a3afe9f037ce696a3dbd67149545159593932d49a3d7c1469b47b16b190e37d5c6c943ab939509962ae51a3e5b1724a5350d9c92596cdc37642a8962a4992a0a723766a484d94e65a524cb948b1aa7074e4ad828cb1f4ad80a333f))))))))
(br 131
(br 147
(br 91 (k 4 8 0x2ccd35c963210829fd66b19064d916c1) (br 83 (k 5 11 0x9b8c586a728ea0a7eb842cc6320cd3a2a1a4e96234c7f5cc844986ac7c4a9bd3f4bda62ccfec9) (k 7 15 0x23e3fa4216768d9348e0a959fd72b30be3786f4fd66d322c45a6c438cb2f8b3354cd34cde334cb3f8659a659c85354b5153f67e19a6aaccd397a5c434b58cee18ac14d724e8cf7b52d662d860acd2e172c13145cb24e6459454dd7b0c5399175b59e4625a45ae4524cb9ca5b0d274365494b4e62348ec615a589665a93a6490d6587314c4f16d7245e4d269f)))
(br 105
(br 112 (k 6 12 0x13f49ae442af439ab4242d947c7739a9eb30b12f86e17eeeb1a9c9ca429f966464b35294e5499a2cd7a5dd6a870875992624aa12b57a97) (k 7 13 0x1cc974e4a936462d6d28aa72dcbe23cb7bb88ca726ea8b3f2737f43849cfc4ad4749890a4e8a8f22ce623c7f10a96a9cb7b189cc65374bd174349c96e3fc844e6429ba1e9eb90a5c7e5a29e5294f1cd634794eb90b93169e879c9621734f23e4264c746294e2dc82a3a6aa9d7229cb75895225f2d47cbd8c992cd))
(br 159
(k 7 14 0x354c11fc8fa8a0e7530c54bb034512f6f1fe427ea0ae145428a4ec84e128a6ac652e10eb3324b13f89d3553753b34a0a6e8b866a1c4399a7f14551a9c9f1465b909059c853d4351c866a28b214e490b365a27d1f1fd394bd354b4b1a86a996e321666594e4f94354cb7598a88f10eb327c4fd8d53454e6b9)
(br 165 (br 75 (k 5 8 0x9ea6a9b97c386c6a79bca79666a96e8f14a9f1c266a9f2f) (br 57 (k 5 10 0xd515a5896a3398a9f1dc8733470a3aa791e23a96a3ec63b99a0dc673350ea3) (br 51 (k 4 8 0x11d05f5398251b849f21ccd) (br 45 (k 5 11 0xdea347d2f53c77013d72d92b5571155c952c9305468f06ec389eb70a3294be258a3b190e9f) (br 39 (k 6 10 0x4fa6cd9a1c8eddcb7abf6323a378ee5b90e28d615be427ed3c9094f4bcb31bc51a7ca72dd73451464f9663792f47d4e28d0ee1) (br 33 (k 4 5 0x28db755cb30de8fa5eb7) (k 6 15 0x47c2fcbc346ab98d3611f4d90629dbcb191f0f97c2ba7a29966648dd5751a3c126b92cd1d55cc15194e6f14e7710629e5f1bd1f51adc1b2a38fabe1faae47b6e87187518569f))))))) (k 7 13 0x9b14358d234d9674f136599aa8f28acfb16bb84b5368f62f1e123439fefe475458f88fa43831215151f43a786cae4bd1825eb843f843ae4a51ccbe2e4bd5151f5f1235cb1e8e9c2a1a7c9ca2e7e94390a474f29e91a9295dfec653c37a9f631454db1650e9e14a5495a58b64c91dc96af6c68f0fe4eadedea3)))))
(br 139
(br 91 (k 6 12 0x9719c7f0fe97c9cc1b261fd4fb195ea31463fa4e535cc9088fae4a794a02284a9485195281fd72a529ed24b929405ba4862ad311ec3a5e4be9655d8752d5f43) (br 87 (br 105 (k 5 10 0x494b51255351553a8c64bf4952f48c9371dd7a5356aad25e8a915928a74555a495152b546b9) (br 73 (k 6 11 0x4eb34d92d4a7b048fa9e17ae41797cadadaaca9e898ca5ca3c5ca5480a524fd925a9722e493c359aa7047b4f4bb9817d2e869b) (br 57 (k 7 12 0xaadaca6cbd9357d5b2729bab74f29eadc9cd38b6b2c8f2f6f6c9ab617cfd97cfc5654d44e5e95a9e8a88f5ac674be97730c1a78ee1425692ec124ac92e51e1825ca3c6697a4d97cf76311e4a95a3b844d3c5095a5c97a43a3c5e972ad97c77b188f93b3f1dd96a3) (br 137 (k 6 11 0xc92e4264ad66982119ec4332693a9a9f8406aea1a7f933db56cb29e304bd324b0c86ae324c1b194d2c4cd3264e5b172649828b0a1b054d2af3fb1833a7e43d594323d169b) (k 7 15 0x16156d1528b3f0cf6f11e33d2cabcac515462db86516b62728a99aa328aadaafc39f8a294a9f88757c9b0e26c952e416d1e33a8e97430cda2b3764d5b6dd1f18252a2b2b13633d2d47a302c536c1254b9a584366eafb051f182bbd3c6094a8ad5c16d1e5388aa6ca733d2d478349c26d824a97210aada7e8a94ac914a8aaf42953f9c8d3ae50da190d92b344d942cb95a284ad0ad152e51ec151d8d73))))) (k 7 15 0xbf89e339279793f374a58f8bed325e8fa2c9f9c24fce1b1a3a4da8c609969b94328ccba78a19974f2f84de86e10c639926cd14653e4cc9c9c233451cd37275964dc4cd39f865a329fc4d4b64d4318ad329e3994aa397a5c2d53669869946b9146b5146b9a3ec9539fc4fc6f51a4e4593f8f8a344cd33f8d326e5493c5f1bc7f4ba1c518fe898a329cd935451a2644ce653b2d2e8f)))
(br 143
(br 91
(k 7 14 0x8313643a9e136cfb16bb921a7e0c84a3b93ab94f29ed1d2edea31fc4e509c590946466c86ee2df394bd572434d3769ed312d101abe4c8ea137b91aa6295a6af29abb94a6e9291ba8b19c92b047f4180cef621ba6e1b46c99fc90b4d6727)
(br 79
(k 7 15 0xa353d3f11d52e6e3babc4a55a22682ca444f4e2cd13c9d1459a2737609b2226c1966c12b42b5c99264c25dec15c7f2e42bc9af6b309dc989e8994c3386e64c269320d972706ca034d5847d294af2c4c55691e51870ab4af28c8f929374865ed3)
(br 71
(br 83 (k 5 8 0x1662d926af2ae8ea8c8b0b354ca357d2cbb8b98995a578d549592d3) (br 67 (k 2 3 0x39b2cbd) (br 155 (k 4 6 0x17717b014a5052bf132ef1d) (br 59 (k 3 3 0xc952c59aeed3) (br 35 (k 3 7 0x2d94a9348ccb28cd3) (k 6 15 0x28cd317b598b92f4b348d46898c944d26495a657146698c92f451b04cb2be9dbf212a5a729aa5a80a432f20a89a135f064d2d6611a3facef645a260ed261eda627166519a637))))))
(br 67 (k 6 13 0xc3afea386e2791d64eae64e7ea349c8b0a316691a4f256696a27ea996d7b14532972948671d8f6b30ce9fa8c73121425292e56727659252d57aaf) (br 63 (k 5 8 0x8118228d965707344d824c846acd97272ae771a6658a332d5e136d528ccb9f8b320e4ea7) (br 59 (k 5 7 0x354ad33c9c6a95ad328c5992f5e96a2b43d94633c95a628d92af) (br 83 (k 6 10 0x1964c9aab320c3d936056cb598992b526af0999295719c8ccbdaa2253f294dd56b4c374a52bd5a2b672978f68b09fb350947492d2cbe0f6a6a529fd1482c24bbc755e1134d4fd36a3) (k 7 13 0xc14f501274952b4cb183530ec2de37a8d96811391672f518bd4155a4048123ab960889966a99ec6b09533a8d9657292a0858b04d32f4cd5dce180a521a6a5d1577928c128ccb4b5778ecdc19d322f4b5334b94b5294155a19c9b24c599cc92c4d820af130ae33a26731ad9727))))))))
(br 91
(br 155 (k 6 10 0x99a4e6b3146695e29ea34cc91c9c99946af34d733918b26c87196af8e939a7869a7c6f2be4f291a65c99a96a8b01) (br 147 (k 7 12 0xad3744d95eb11291aa65a474f4acfe6995eb91a64e97a6282cd967f34c3794269abd722bccd58c8497a5a21a6aa8491cb4fe13eb358c8b2797a1226a99a4dacd6348d2e4bd574b4bd3392357b046987f22caf19669916534ac9b5c8a52cc5094d630b9a7937234e8cb34cbd2be52495ab09) (k 6 10 0x212a2d1c9734c34e1228d72305194044b66ddc4788f5c99a2aeadb4c418b6a1d2c774f62c608abb2cbd304a1218cb334bd918b969946af)))
(br 87
(br 155
(k 7 15 0x5accb033b2c977b52cbba4a8a9820ad3d937ab5ed673317f2f6a5dad67a303db04b9334324ee35b2e6643182669720c9bfade6715a7b59e0c338876585721cf616660aee8ab2c5dd9bafa96b799cbba967b999cc2aec1a68e155d969c850b2cc12f5fb23086b04cd2e4b19c992a4a528a9fb13115568992164ad3125bd90d4b52915a50bf6de3f5014e52d2d713ab8a2c95394a6972f)
(br 159
(k 7 13 0x40a5397196a19a689a3c34d434ce427ea5a8c98b69d095165257cfd4655b89a9c47945324b544ccd5399c44e8ac5ac25cd5cbda96166fd27aaac1515196430cf2615a50b04b9172c932ce632c7ea5b2f2b4c125eb951626555490bebdaeed7cf54f918b91924a52d455967313b13b19394bda727)
(br 167
(k 7 14 0xcdb76ad99b52e66b990d89d5cd322661d57698c12f4d350e9665a5c5988992659d5c2b60815a6a82d5d5a2fe15b04bd2cdfa0e649966c1b590d4d486ca5093f65e09d2e6f61cf16b305ce143b5656fa698559ccc44e9b631664bb04b1d6cb7a525cc8d9727)
(br 171
(br 169 (k 0 0 0x0) (br 161 (k 0 0 0x0) (br 147 (k 7 13 0x11324cd31132cd236593256a744edbc708b332c475fd97609396694952d3948d922b5a70d22643464d6690a9b13306bec19266995b91d14898cb1964cd5513bf8c132d2fcb8ad65cb3166cb438ad3052f32c8e4bd4eb9) (br 92 (k 3 4 0xa714f2b48d13) (br 137 (k 3 4 0x1455bd0d19267) (br 145 (k 3 3 0x5e9dc5e9968f) (k 6 15 0x24a9ca6a84a0296d156f434331926090c84a4c92a4284b4c23c3b99b0d0ed6623d0d52c662cc8f19aa749dccb7a1b33)))))))
(br 175 (k 7 14 0x334b532cbd52ccbb0e32c89e9c8f9996560549a5a9c5c99a4345ca1a9992862d4e3b9b2999785cb4cbd3355a60513295292537f11c8994a94a432f5aca4a4a49481bf92a5699d8227ab348d2b16650b04bd7e84f8fe15ad79313e438ff7b10c2b585aaa4a5150d71e7b332829e97f6be6673166a697f11d83132ee60a276316d569299ec8d9727) (br 183 (k 7 12 0xa4996c92f4659662ccd344d1e22659b34bd3b8be972564b8cbcbe1d7f0ee671455461a4cd2d51456ce4fd5ac7ecbeaa555514b4b599745ad8fd32d2f1722e52f96a83611964a9427713233a6e923f65727) (br 147 (br 215 (k 6 11 0x18763ca4e9dbb292a0dfd7b34e919355254148ec6cb2ff771a72b141526fe4a54152597331824364b4b) (k 7 15 0x21a949735b32ec3aef9307717d66732522e597adc4c56f2ec3aeed348d3332e5ad87d1853ab5a699d2c56cadab56126e726a597585299aa82435972b56197aee2ee73958539ecb0a92cb99895ab697ae529b58ad3032530492d26977f03d913c992ec1454d348ec648ef6bba5e49666494b0cbe978f)) (k 6 12 0xcb33486d2cbbab61a763ed2a684b19f0f7334f7f10d66952aedde664a545324b52e4a69668693a33b341bd66d31a64ba5a9c2f4e621926a18bd6999697))))))))
(k 7 13 0xad15b2f25e1fd5c999a61ab093845eb265e378cb4b53e08115cd549e4c8318c65a5b139f99c9b8ad1eca59793e8b1962cc8318c94c4cd30fe5e22669cbccb2f8b337a5c2e442c25aa64815acc5998d967f))))))))
  · exact (br 99
(br 108
(br 86 (k 7 14 0x1270556a287a464f0d12786a3f3b4954546447d1546ce2a09229b1156d8de55a2e919671315d2ce622cc792373d21d2d8ca72a516128e528de55a46151e6aa28f55455454c72229a9894a4ac9b91d547a5c5514c438a62b1b49614c55108471468a6cc5915868309) (br 134 (k 6 15 0x156591046914e599c4619885d9c6a2952145114e55a4430c9144d4e30d1359956c10a72cce24aa648491343922b1) (k 7 15 0x38982fd1553248d2445e9f6128b8bd3262b3117a1326498248a9cbb2cce25889a2cc952d23689a921c581645412c5311318d9b69dd25fa5748d534ae88d54e9a5043d235fb316444c479a69fb85848a19a63cc25132269b92a5413a71514c112b314d88d3249d0c9539564693a96a5496acd8617b3145523144613062627aa726ccb2344f4c24689b3248d60a54539969d4b54b19)))
(br 100
(br 143 (k 6 15 0x9e9f42ecfb252c49da3a939fa890db26ec28dc644951d4247d2454e529765ba3258a5445cc66da4689946bf2fe7ea4a9c858a1d1915e8e2948929d869196eb3162899318ea922c60a9aa32d1) (br 139 (k 0 0 0x0) (br 66 (k 6 11 0xa4c744e977193f4074a6935122746d6354d68a331509d2ee327e9198ae3c268bb3e8e24a860922389fa892ec9d4de048aa9a7edcc8c9fa2746d535592362b65) (br 157 (br 38 (k 6 12 0x9ca969389e68d7c19d4e68a7c2ce4ebf09f53c3c49cd32c61a3453a7ecfcdf12a1868928c9520c8d53a2a4e96277) (k 7 14 0x52c2debe4f97f2724edf0bf3db26bf8ce27cbf519bf3f09f53c3c28d7e4a87f599361ec6fb6c9fb0d4e7709b449621cc9121ec32ad4e2553a1514ed5ab6a3a4e28cdf9f8b737d7f3f61e28d9319c7f50cdf2dcee230891b655a9cb18693a3463a50d259e9fa310c31dd4e99886308d629cb73a8a72ccd13f95d4f4913f5620d1baa4a9cc355d4762a3f)) (k 5 13 0x53c5854386a328ec9c86a3b635755152d4524e9ba1a82bf53f)))))
(br 104
(br 101 (k 6 10 0x9113a8c96e48c749aaf646a868cc4c056aa1e89d1cca25aa0b0916e8c83da828ec648d4e87d8a92a1c48ac9c9523512a5) (br 150 (k 5 9 0x2862c3435461a9aa2418686a254a4c95b15099224858a895174b58eaec93aa25ba6ab1) (br 143 (k 6 14 0x49d1313a5f8a32fd134685217f551e9272dca244d6ac8c253d05d4393e6196e91c14a8a1e9396f1d080a9535ba8c38da4719) (k 7 14 0x60aa2ab1358da86a6c8cc3162b729a4663a6927aa69378e8fc8a8d24d26e9f93e5b24e5289d2258645e2644d314169249ca52448bc4f1e44d0f1ad33526e6850fe41452927aaa0aa0c344ad753d4748544d624350f0bf86abab54f51347569455122ac7b21c9ba4ea1a465b22a8e9348ca153b3b))))
(br 96
(br 83 (k 7 14 0x25d366b9ec26ce648a269f05b1d52a35a2628b0cab0b535cf64889515c5144d86558542fe4e256a21f5fa8c8ab45f66474911f7422af1e4b0892d4954d84ee3a7b1d5132acfa45dae4897422586c79226b9bc4b4b54484fa6cd730c9a0dec327d2a18719554b53ed64214e6998214e67b22d3e318de8b83ba546f2151361956a5) (k 7 15 0xfe3891a911f48095651a948a846512a31fcb529493ac67628ca52c4ee225154665a11344a7d15264b15eb5c4150112a894558689962b314a3e9660d3491faa6c7cbd80a2a2f46197a8b95647cbd4fd1c1a5565e9661ed465d1493493e4650a96a3e5ec8c2930d4756545d6a51ad28fa2a0f2ab30d0a47c8f5eb6d129b))
(br 140
(k 7 15 0x474ad10e3792a29c896d94a32cbdb48f23085e9f4a5b0a467129651a0a918de47d151fdb68eab223ec335d1d30d4456d15a394a28e4629d156dd045d67ac69fa0e22c89d44a9452ab449ca75296afd6584ccf58d1324a90efd428a553d2748e3e44c4ff02b48fd34969126b2895ec0531)
(br 132 (br 94 (k 5 10 0x22491504b10a744c872d56944a0a22563311625d96a4c87a15baea44b13f68301) (br 101 (k 6 10 0x12a56a4a9d45498a4a1c47f34eaa0e2a6d54a21fb312b56a8909d48a4a869e41ed3a275225043d5696b011254055aa68a786a3a99) (br 178 (k 4 5 0x10d584aea1b3115d80ac2576631f) (br 143 (br 76 (k 3 5 0xa556d55011b725) (k 7 15 0x13129c5a94f0149410f73084a3aaaf280a4a82ab493aa269955288ad5a85d29489c8d1a890b58095abca4ab08ad495627929a8e8568ba3e93aa6d5591145052373a08d2d50598af2ad4077218844ab501474d291)) (k 7 12 0x24aa71d49d2a22268d989556e4a2146d25aa2444a82790a54492a5f94e9121a98a4a2b654533ced550d4955ab1262388a2b496a087aaa4a82ab5623c9342252258aba544912c5814561a2c50d09d87a9e9f9bf5d3f66269))))) (br 88 (k 7 15 0x2f4d30aaa825acec59a469fcb549868a747d49808ad8aa943f4954354b1d5441672744e02388a525cab2cd124191e5646f2dca544d2a0953996699c9d1356a1c25489405a69a8fe4951f4b4bd568851dd4e9124e476a2a1a6a1fc99c9ca350d359d9274d47f3b891c9d434d65a15b2754535154988aa349c57ad7) (k 7 14 0x1a446d234366210eb514541939ae89b2c850fa3695aa6c7c388694d8b544d962469f92f2750d356b95abd14a1968f8ee9d4892a2466d9a69acc44dd657a47c4895acb524a2087a3691a94877eb2cbdb48bd10e3dd1cab30d235aa2430d4f44d278f889a4f1f488d20f6a50ad4ce4e9124e69c4c5db5d9629495429e445c9521e4e294b32728fc8e269289aa4e3e93a7ec7cbd61886b2c82af5ae99))))))))
(br 91
(br 88
(br 107
(br 129 (br 96 (k 4 9 0x6521a712544792648b72d2a9a8692b01) (k 7 15 0x16a519be87841a44b528cdfad891274b5d787f24c519bf5bc9879194b54170a37d5bbb8b5b49ec45d3e49d174785c95a7f0f68f1bebe9597e6fc8c9e93a534bb4e61a4ae3aa510d52522519765493b15)) (k 6 8 0x1e4472fc8314687dcc8da4e99927490d1b0a9249d2386a0a2e63b2d14f4be66a58b524c6b36e4e13a96c55016f827c353540468c561f3b))
(br 93
(k 5 9 0xe31d42440d0e459269b136831c24389d2d5333f5368f11f4da5449e0696a3ead)
(br 109
(k 6 15 0x14a99a8e2fe1e81a468aa3f3b0a72ce1a7ec9c5252a86c75250ee49c8f819be8ba3e9b11d2830d2b6764565a4750da490149d238f91d49e06b90a726e764ec9b5cae6246a6d751d8fa0709)
(br 105
(br 92 (br 73 (k 3 5 0x1ec458e293a5d15) (br 129 (k 4 8 0x17ea5454ad26e8b97e93a3e7ea5c91) (br 143 (k 4 5 0x1e47ea5c4290695a8cad8fe4b8f691) (k 6 15 0xa312b2b584bf49c8684350a92c76ba435fa568fd2b44625c6243d271f8fd2b49a554d33b2368ba0a8a8ad2fe1aaacb48aa4a86a0b49)))) (k 7 12 0x25c8b27c9d22aa714f090ca2ca44a522a52a02832127094a42449d0e70cc4970f6388fea55fa5425aa797f0d7090f938fd2070d40612434592554ab3097275c25356953d0925d314890d4552d13486c0caac7d4aad))
(br 111 (k 7 13 0x3848e89b136624c4da4ea7a711161835d5353d3f53638509598fd53c052d14a70a121c4754db443490a546928f8852944f9224d9743dae91fa69030f264c7dfa45426bf55596ae448c4d4050543d163484b92299a6ce181a5a8f89b295664249126d26ad) (br 77 (k 4 8 0x96a67274ec9313324e4f0349481a471f) (br 89 (k 5 8 0x1e44595a4792e8710e5f1163f92e8fb844292aa5) (k 7 15 0x25a9dd0d332130324f2312e8a9820714ba628a96c8aad69189c91a2a819835f23e4e25cc197897305238fa4c4c4974550e24dc22f845c9d0325d4f45d1f5c94a6317227849ae4429730910ee11a516529ac96a661233b4989da468b1169f1de4e24ece5251baf8215722592243a2c771270fa3a2e0fe9348e3e7b))))))))
(br 128
(br 96
(k 6 11 0x939766b9be931279e9274cd237eaba43e1b3b23693a469b93386d246b97235cb93a93635cdf49977032062d47d236ba2fd374bcbb7e945a6c7c6ba1e53966bd)
(br 104
(br 89 (k 1 1 0xad) (k 6 15 0xb92b4c315a46a1a27a8695a576849edd483526ee2b48dc2a5c2d4914bda44692256d342d53393a6e8ba3f230b565a768fa9224541664fe16a8ccf4ad534c2a5))
(br 112
(br 89 (k 5 9 0x4bc7511f4b916952b4a52f49b919979091a5334aa746f97a5f94ea3) (br 152 (k 5 7 0x2f4291244a964a317a569a430aaa51865146d2b9) (br 145 (k 4 10 0x24e9b9366ba9f3d2546ba8c93a2ea6afd1f) (br 82 (k 5 10 0x86cec28dae569364e9770310d4665e939278ba1e5fb2c4ac7d49) (k 7 15 0x86c9ca0c3d3747cdf16a1725715a4120d491a8bf2e49bde871244792d74232c9bc98691e47ea1a4a95ab9c2a5c56838922ad2e4b54b9442e4bf26d2e5f09d8ac6fa6e4d95c65936834bda42fe1e6fa3e254912b49d2f52e2e4a22f4bf4d)))))
(br 93 (k 0 0 0x0) (br 60 (k 7 15 0x65a922fe7ec9d3745e068fc8c819bf4d0d728cee388fe6fa94970f64b95a5712e7524c2549f295fa3e95a2169a21b5b48cb323f4d294fe32d3b15a3e94a91c7cd6106972cd2648c49a3f4d6943d5745d464eab9) (br 56 (k 5 11 0x3f905184f6279be42cc54d056afc954164f2315a49a5c5f90e6d92aa5) (br 52 (k 5 8 0x154518fa3124c529fc4a9d4611265684ea1b551d5694a8ca91) (k 7 14 0x2561657e4da3223c9b29c828517a1ec411650a652b43f50aa52061050a49a543ea9a5e90d534bd429d41464e429be2d47f2b46fa4c56a129d0953a927775a4f6214df13a7ba691747c4a83a8a29d5fc9e4617e82ae44a9d4934b84a95a7f0b29d52a44459a62950a3f54d2f4ad1f4a54b842944bd16a4993a4f9ec3dd34208952b9066da5c2564e9ba2e8fc8c4695a4aa952261))))))))
(br 78
(br 100 (k 5 10 0x4953d28cc54d48c416626d12ab08a2309644dc6515) (k 7 15 0x711ac168829510a468f68aa9cad22ad7166659ae5f1316baa269030acd2a539ae34c741447b4966256a2a4ba1c1ae712ce32a50a2946b4ace7ab08b5988ad27ac6a3a9514a1fd699e93d9798d2631d4f52a711666b93d6589a32c9b4a9e6325e4a0904a096b31585497eb841fa82cc52ab0a4a56851d55c30912a9194ab0aaa5688a8f6ad16432e627d19681a54988df91a2b252f61291))
(br 93
(k 7 15 0xc326c972548523286a34b529a98a2b1d1ae8e986415594762a35e462554aa923a86a62a691a4295a8a8ad4555252c24529e4344d729d6a3c90a25c6d48d5a10e2ea127128c79528a554b8452841a4a7d27a714d89b4789340c4dd174f8be5052b1963e9b4a87d2a4a5061c7cb66ba554e28cd726c7d1a4a2a3a34aa48568b0498a468a85f206498fa42b05154d89b3051553996c9)
(br 83
(br 96 (k 7 13 0x46c28c639dc3c49c9d1747c1264f10496a3e49a56958783b993273f85b1fc414163621e954347b2e47d1fc9b24d46c321e4649b4f49596a925e926d7126434b92e90d4951f464662089326cd68a8935fa0adf) (br 112 (k 5 13 0x1725a95a5492a1fce27b5a4516625f5349110a4a9165a89548a9454946b3) (br 100 (k 6 11 0x30cb910d474be4353d2889337d2747cdb3116a489734d0878cec3548da458fa51972b31254897315) (k 7 15 0x8f996952b40a31f4aa1a42a95150b31b4a5434208434125aaaa0a6120a174ca4dcc50a10a6d1ecb3294514590524c9b104751454621b3b06536a0b1f4b493144429271548ae4474714c5414350a5942114a9f4345145947194f47e9098697a46865a930d196ad1af3d28887b0d0910ab95a4f61fca334d1b49d171470f8a86dae5091273f89520c9321e1e33b0d66a9))))
(br 73
(br 111 (k 6 10 0x4242a63a70a12d120c1464fb4522608c154b5c489c25249117c83495821a2c15aa6c609c284952b3087709ae4da1225ce148870a5cb335d52ad) (br 107 (k 6 10 0x13e0da60a7e4e97a2c254c12a64e49d4db79fc27d2b53e6697a8c0dc1f4fade48cfe47a4f030ab254a35c9c22558212a38b05530f) (br 135 (k 7 13 0x59a2a6994620cad4bae44a8c2690b34a897214b35c9c41676112a97947415ca12790b90e241b0d668a92ea904f97a41a5d7223abf21ca38a8da1b59254a445f9461e4c30b9244b58e8aebf28d2e1c48323c9536b8424b1953d2b4a9190bd2b5c86910a3e92ab92457ec1) (br 151 (br 96 (k 4 6 0x29a38ae43ba44929064a91e20d72c3) (k 6 15 0xd328c534514c34f916715c91a5a95a8c83a8fa9123448906b52b5a2186cb54a5c2d4ad688f28c9926d1524b87f40cd111a976197eb3)) (br 163 (k 6 12 0x27c7745c9c67d2a9e92e51a962e48713c2da546b93b0c2b52e36a2ad31098d897a58b34cca6992439668b1664313c5996c439669734e4ebf) (br 167 (k 6 11 0x296971fca312e36b4c1fc9993e8dafc59b2cd3af8d33071e10c4f25c4ba2acb2fcd3b590512ebf30e4727) (k 7 14 0x3f8c9549225a91f4b82f5fc9f45c9c40d4bcfade414874ecfe2feb35bc2f1dc5985e3ba7c3f8b3306071f16aa5a3e4e13c874b898a5546c313e2b54d1b456a5e3ed304bb0c8726e36182b9426062e5a60e215b154269a6490e21d0959a2c5995a5a9fc59983031223053b48e923693b2ce3a9734e4ebf)))))))
(br 138 (br 53 (k 6 13 0x2a47d234519164f95225ab95291a569fc389e432d72b297b0906925c855c91e35ca55f936c110514abf3fb44c9) (br 48 (k 6 10 0x1225489132a4ab91f531345190d732d0e0faa51723bab57e17268983614c51982896d84bf4c519495b67f) (br 43 (k 6 14 0x4590a4b8854c546b926cbd2348ca94ad02d8fa5e956429d5724d95a911725e95b0915a43d7e51b44c9) (br 38 (k 6 14 0x11e42b04513c8fab92f48d42465972a9324d110a549315291a4155a2b48d3c842952a32fd0568846cb4774ec85609927f) (k 7 13 0xda1e57a1223caf70ab9173254641e5725491b0d152244790f572650915c9827d0bf4152242952d123219442c743d2950d0d26d5c848b3ac6a3ab9304fa156bf2a44b54a6498254a8c54c15a21c45ca0a914c5192a4d1569fc1b44d952755c81687a36ae49b3289b2a4a3295a22fd5a43))))) (br 105 (k 4 10 0xa512e479465295ab90fd2b5315cc6509244c9) (k 7 15 0x60a76a323282a12166954bd0521cbf8d8598c64fc9d2e20a5f94b5b15242ab67eacd4d1c3238191b1dc68c0cbf5185967a951ac872fca387b0c6ed674f48759855494bf5342b4a93467a9790eb31c323818b38d93d2fe1ecb08d41566359061e443aa4c951b7c528df5ca122a52728cdf60922db)))))))))
(br 111
(br 157
(br 83
(br 73
(k 6 12 0x489c2b50e24056ab134c224ad295c22f4e2808e1488529c4e11c29126d62bf26246a4a8cb24b324a968969329b384d78c89fa671943d153ea02c1)
(br 85
(k 5 8 0x464999663f5875c88b5fa1525324588975c982bd)
(br 109
(k 5 11 0xb31192c56a14aad475725996c54972589345f96a599dd2d21428d723e97e5a92ebd)
(br 79
(k 5 12 0x51d592942448b2d8621f966b90e623966bd18252966b5234d32a6a1a2639916454a5225a6c9)
(br 151
(k 3 4 0x10ad322ca5)
(br 49
(k 6 13 0x266a5a7e87a4e5b47c772f41f8c11123a9fc9ba4e8b26497234b6968b52fcb1305132ccee113595e9ed43)
(br 161 (k 0 0 0x0) (br 43 (k 4 7 0x28c6b22c264b1519052c56699a267b) (br 37 (k 5 9 0x3b90ad344c3b90a731acbd22c5fa0a4fe66c18e1466262c5667b) (br 31 (k 5 10 0x5c9625aa8d531ac8b34d130c951aa6116a9d7d1f899667b) (br 25 (k 5 7 0x17e51a66272b22fe6a52d7d4726a9fa2a47d9234d4a87) (br 19 (k 5 10 0xca4696a64c4d051725e992a31acbf15944d72568b94056a5f97a87) (br 7 (k 4 8 0x652d4972eaf51f0e4c9) (k 6 15 0x294c949c459464c91a428ee1125a93a5d5ed7c40546c1a66295674717a5a82d8629690ab91dcb52f4ba61d7f08d7759d4749d3f1fa311351f648d352a1c529131debea38d31923ba8d0e1b))))))))))))))
(br 107 (k 7 13 0x25c7f48d5344c872fc4c93558952568a588691a24b1405725fa8c44a024b97a6097e8b0a56095a5f8bf43a6c2e4b140515348894d4b12757aab0ad122b15f95215aa92657a2c501344a526c7d2fd8293) (br 95 (br 147 (k 5 8 0x46484a2a8cab53d232b91438aa3e8ed24c5abea4a6701) (k 7 12 0xa8a8648ebe69a4c529ec24ebea7a5e9fa3e4d48d4649b57cd3bb87f2349b2025cb4d19d3a1ca7afe43b7e979b63d869a86932949fcd523bb8adcfd2f43f4e972be979ab58d834cc6b47d0e47469a1c8e9dd2655d9c458d350d2e28d332cc69a5cf64ccce25cb31667b2ba462149b05d2d2f45e89c6755844b4c9f8766d9665714a2726d2636c8b24d834ac52b4d0f47)) (br 92 (br 128 (k 4 7 0x11347c3d13e4da624b94aad2d25a9458ca3efd) (br 88 (k 6 15 0x12e93c25131564faeeb392e43a4f1d0852ee344b934afa8670a4e6d13e4ba4e43a82aaaf44f92e9390ead4b43252747ec2fd) (k 7 12 0x9928c56c6dd1d674fa4e21231a4e9f2b8a334c29a06319469f26d0e26c871232ccb68197a9f3388708726546a5d1caca7d234ba244b4fdb0821b2703c690344d36428fd216122271d2b4a8cb62a7f08c8fe3aa8d0f1f))) (k 7 15 0x146319266d93eb5232209c280aac9ea4a80ac42d53e529624b9191f50155b044bd1328dc24c9522648aa02499629b44c8cb85822a4e1475134245713e634bc2653684b6ca569881b85134257ab30655185291a44a8d6a4d9524744dac5562c4a92ad92608afa6282cdd6720b2713f4725d66d113a24d011e4992a4892456a27c9369832956d15891945448a2643ac57aad)))))
(br 143
(br 145 (k 4 9 0x4957e6dc25352629ebf51941513) (br 109 (k 6 12 0x386d1afc425365f9668999c572267715a5e97e8729a5994a8e9096de624b626a723b3715a4256631eb321ca7c98e669a2727) (k 7 13 0x2feeecba1c474a55fa1259a5c5266284a3adb9134b6eea716b60d465f8e635931294a35d884a3b67262569670f293510e136a628ea9325498a340ca8a1e92a4cde9b84d94e5ea8cbf21298a4e933dd1c2e4d13052e0ce7344d665f8a93f4d3474a544d194993714a89a4cc614e8324c97226bb2fd0f2f)))
(br 129
(br 163 (k 7 14 0x2c51534d0e3f53646d23a292d51702454b1bb95d4b545b1ae45c8b9306329189b7e895ae4933061ae110d2b572344b9589925ec2423cc12d4b3a484aed250eee8912b50d12751fca1a57155cc743d9362e4a92b4b551a462f526d7) (k 7 12 0x2b4832cc4da7d231b68794d4fe5e872a617ea6a7e87978ad6d88e17e609672f3bd9c2fcad2ccac94ab99792b8793697109a9886d4dc2386463265e135326be9f54e260b94d95b1325db73713650ca1d2d331269a94b3f143afdad1b14b374f8a324c49afc974de46d7))
(br 94
(br 92 (k 6 12 0x8eaacb327d23708a919555186622fce248a2434e1e91a2612cdb8e8929e5414b62a18cd349e124752d7eac42ce8e9a9b610eab4bc84b6d0a28e7b10c5f549461ed2ea7) (k 7 15 0x262b4a253f54962871f495a328ea267eb844c5122c915b08caaaa7a92849cbc99d1d231c2ab8c8e1304fad716245513929137084bb84792a632ad1136096229629e5e51c651d247133f5c2b31ae4891d12f92c3cfd708ab2d4a329e32bf0c2488828ca892a5412447d988ad23444e743d0da5199448da64b09))
(br 150
(br 92 (br 52 (k 4 7 0x15b5134497a468910ea98c655a46bb292b1) (br 45 (k 5 9 0x1374fc525554650e3dd1c9f8b14f8c617e51e0cd3504df2f1515054e58b6d23) (br 31 (k 4 6 0x12f36d234355525e54e3a918a71d4c12c5b64d) (br 24 (k 4 7 0xe12c5613448c99555123448d627cdb539624d) (br 17 (k 5 12 0x146a9906ab1fa8ecbcdb48c28d56a993e97a46359b62247f3a8ab27cdb539624d) (br 213 (k 4 7 0xcaab4bd231fa91ac44496315246bb) (k 6 15 0x43a7e4fd1cdb48c43aa6318f6465566da46504d186aaa0a352c9fa3ad689a5e91a246b1127513e559b6a72c49b8f))))))) (k 7 13 0x2b576224792b57f0d474b504dc350546d1d5d90d56aa45d96a2cd5319055aee325aa6417e53b84a5868a7aa870c367a3852f2acdb8cb049e95aaaac449935a991d49d3f23aa4ccd3743e8e09ea0b5ce12965e44d1b41646d1))
(br 73
(br 192 (k 6 14 0x46ad28296b0127a4e9fb19182549930d1765a97e58ab444d19404e15a9622d582474e1295135f90647858b84a5599472bebba8f2744d362ecb1305af49) (br 199 (k 6 12 0x5dd67212a708ac4cabafaee44e5e305b691c9c97141455768797e60b5c49d4e4797e5993624f0d48d1b5291b48d19708a3c9c93c6e3a24727899273f5af49) (br 206 (k 6 11 0xa7a7e87a66ab22a7ea1a99a1e9fd4c6cd6b327062794e69cbc59982db1a26496260aa323122529325494e27a8ec6486a268d555821c4c123c93a269b152d16491d4056226c5f962e12956749) (br 213 (k 6 14 0x43c6b9575f44c44d5a6bcbc26cad9390e4bb6c4fdae89c8c8ea262875f44c9712e5b5e57e4191e162e14751359864d51afb4ecdaeea1a8f274cd134d8529628c952c12edaf49) (br 220 (k 6 10 0x12743c6099250d1b55d7c4261e9fd4c58a0260b6c4c4b38990184cbc6b92e9fc8c5355d8daa2919fa9f99322d512ad231828c95258b6e4e475454c513344d72ce5f49) (br 227 (br 164 (k 6 15 0x25f2721d7735c46d4b4fd43af9b6bba664665ea3d9ca3a465f0b3979275ad2f6da4793247512469fa5f25) (k 5 9 0x10f9a9826493368d4355d7c529ae3461289cbc5996a60b6c6ba2723)) (k 7 15 0xd193cd45719ca735cc114ec9059d7d4393a7e2ce1e99aac46d4a13ca7898d184983504a76bcbc34d0e44ce14254e4b8a76bd4c5895a5996a60b6c304b16ba1249d3135e27230e15a9565893d4658214b2744c48e4e89d7c809c3455e57e24471304e14191e2a6a3c6c46cd3546bebba8f27177afa4f134d858b8493a8e3ba6ca559897d9c8725e91c9c9722ab3d1d51688a0a2abb29cab2fc82ac5af49)))))))
(br 86
(k 0 0 0x0)
(br 59
(k 6 13 0x3240e46f24869a9c9b2cecea8a4a6bd245f94546d2753d3f4de932311ba4a1c689ae292b32fcd7378a720cd72fd0f2f0bf264b3305012c692db)
(br 66
(br 192 (k 6 11 0x1192273d1530d23264aba7eae46da46434da10e36d9d511b8c9c9d5d59c476ce48cbf15544fe2e522519fb49) (br 199 (k 6 13 0x24e5faad9759cafa9d7725d531665f855ae47d2fd0e21d4f2f14e4392edb26293c8c8e8b926cd19386e2e4a8afcae2fc8f26cd14387b2ac5fb6d4e4fd2f49) (br 206 (k 6 13 0x4dd0f28c4d55664d7d531195557217e6fd98d12e43d6947923555529932f16260b6c9bc8c48e4e49c97c4ce1476ce4bd5318c7b23adb167232f8b12cc92454a33f516476a349) (br 213 (k 6 13 0x5f8fd5caac2e64e2ba6e4392edb0ab36d7268cbc46d7284a264bc8c5193a58822d56699464ba24bb2c57222501274bb4d94727d2325d664f5a349) (br 220 (k 6 10 0x10f1824f535559935f21289d4c84a26306b2d99932f212db48c162a727a51aac87afaa6234c95ae5e475136da4749) (br 227 (k 6 11 0x49d37182559935f0c64394355b0621f6621ed664cbc58982db12f231b63f4e1475133062aebe97c9ece918bf136b32488eb6d232f87ed1d355ad2f48ea349) (br 45 (k 5 9 0x25c598c14d9929f0bf29e5e871ec4facf4719260a92db166a392f23) (k 7 13 0x2b93e43aac4d53e3f21f7713d4d55664d7cb48aeaaab9346b22fc5f9bf662e5934aed664cbc4355d5cb6c9392f2329a8e88929cb1488a3c9d1b3f91352d462470d53666465057e93324e99927c1aeeab26e89d4c599929f155acb4259d2ba39932f226db1663fc8c7e24eab54c556b2d09932f0d34393f47172db0ff230db2aece2b92e539234be6e4bcdb9388e9fb5159c8ba388c0f49))))))))
(k 6 13 0x13324e50d8328cb34ce8ebbad6ab13755d4c2c96224f4725d3735cde3185f9bc5d43cbc8aa0a8c88986c8c2d5825f8892c572db))))))))))
(br 107
(br 94
(br 93
(k 6 14 0x1bd234545f4fd2f1e4ab27eb496958a321f4ad495c229d826d061b133f4bed25b2324ca0a60a1345087a3913558c197a473309e875899fadeaf8891b497479232fa5eb510197a928ca0afd)
(br 75 (k 7 13 0x4649d9170127eb3a6e46e5e38470c04db6922a236128090182a369111b43ac6a68893a94e4ed14475094490129cca29cfab5046a2662b0a0a93a068da9208329d12c1504b98c92f46d2740d3b46602fd0b92b5151d4b12748668431d4c83275264ed6b36eb62c54f0f) (br 69 (k 7 15 0x40e327eb84994249126687aba39a0682c045f85fd2d35425122261e2fc8f2196f58d3343cbe13e5a93301494ad2e4a736d6c5853d424912135b44ddc70aa2a09224ca122e440ed2c891baaa26034d10518519232e14491a568d23848d2b519388b5424ad48848a249329cad5c89116a8954cc443d728c8a926c9d4893136e13151471124da4b59454934f94ec1) (br 129 (k 6 11 0x8091a9f2b4b115d5055580a4a8ca747909b27c9980a1226dc21b4bf22562b509b4493a91a2a58aa427a894f9254d8fac1) (br 135 (k 6 10 0x93225152b499156b1112386aa92a7a8ca2a9d0962e98329d339a9b6b5172ad898aa31944a2aa914ec1) (br 141 (k 7 15 0x49ca3a6653cfd8f22e27d4729e4f7f5bd4f06b29e4e158fd4cede6f1224eafcb7a4e9fa6260cbc1368ad9d223c96a249825bcbf53d2fd4a4a370de51e5e5f90c58833125251d5223c839a2443548a76093cb78de5fa5e67) (br 57 (br 159 (k 4 7 0x46501415094552324a91a2b33) (k 7 15 0x12f4552309f4716227b055552d235223c92356d4d5a91556d5260c9ca38158f69f1868ba3d4f13abf93e1c244b5516266193156d15b9947a19bf64d6725e65c96676f080a3284ad48ae34fd4ce4f6328e9789f63d174bd4736e4f4b)) (k 4 7 0x9b2aca713a9318c49c8d33))))))))
(br 101
(br 84 (br 93 (k 3 5 0x8aa466f4bc32a2a93) (br 78 (k 3 4 0x9315a4ab0cab) (k 6 15 0x1c40ba9f2963aae9fa4f4a4a3298bf51d558fd474a55a9864688aa129f2355a890a336e2a7f0890d68d6196aa715643d41bc89198862308892b4a0cc48aa448a4750d174869e52f44c952b4e293))) (br 112 (k 6 9 0x4f89a3e92a9d12e518fe12f194493aad1562755ac30a75293abb11d44a023a8fe2244f5184f19576b9) (k 7 15 0xad2d45dac25a891a623092e55d55052d55a8915a92a1a7e9e4244a325d4a275561c465539760fe7e93a46a247ea1a590fd44984711e56b0115a92a1a0e29d1f48d5350d80a64a893f295233891da089d266028aa63191463a8fd1c4879fa971fc790c298ad460ea28a882a30ba9686f7ea451213e9120a43a5ca34992716b351565189728c3952bf54d1fb0d8088b8e4655044f45576b9)))
(br 129
(br 135
(k 6 13 0x3d946b52a4ad1153d8a54d546b912ec122c405351fd465895a5a93adb060ced464e95a58aa6930c12c5b6bf1b60ae35d2d3751aa7170b5479521d46b1fd461bd0e4b8bf2949d2b456aa526c3)
(br 159
(br 93 (k 5 10 0x236bf88f28d27232cf4712b455595192a9e89382b0c46ca3a393561a1c5fa7b17) (br 97 (k 6 10 0x344a90a97092b608928fcbf48a4c4393a61126751462a53a7f0a33d9054896b46e56891526898315) (k 7 13 0x13b48d1714b26d12808772548f498e149d624ad15548932c54ac12b464d7f50d1b4d892a6c8347892922b14f89d2c52b51ad412295a2525518ea3f50d80870a8d62256a34788a8fd488524547a4948ea324a7920d260f73b48d472eeb593e91899a3a4d2eb92765ad436d94323d261359da4c9f45d46bf)))
(br 95
(k 5 10 0x52d5f54d4306f5b2467f08f5ad3946e4658eb658d8234509a6c9d2b)
(br 79
(br 90 (k 4 9 0x43523a3adeafa2e4f64f010ca38a4ab1) (br 97 (k 4 7 0x33f475dc93dbc93d7c3854647cdc9194b17) (br 88 (k 4 6 0x80d1d5f45d271353854651d9f49d2eb9) (br 86 (k 3 6 0x385165192e8912e93) (br 84 (k 4 11 0x28c9bc1b5ecca2a48a247f12d3f57293a4c9d) (br 78 (k 0 0 0x0) (k 6 15 0x1134757d170b4ab68b296c1448fe809870dd6f1fd263f4f24ec8b67d2e4d64e3f66e4d51548e2eb909345582a5)))))))
(br 175 (k 7 14 0xc32ed3336c931b649aa245d1d2720228cb52a4a56186d8c64391eb5588a35c8c324c875d9fc5d853194a36196a1b4c14554128f2b4787c10e8f5a98221d865d82d4ff47518bca3a2e1ba4e20247ad4b926a529b693926c32ecfe3f13a13aa321d866092630c8750c935da4e5f11728e93163235d8bb608bb304a9295866f) (k 7 14 0x1232a2935acdb14621d771749ca3a4e15a589725dd1c61cdcfe1b6b52e4c113751b0c31aec6187e2e1769b9fc2e5266d91f471865d8cf171f94759d77187171865c98327278529525a9825dd1c5dd9d7749c26ea361983172fdfc5d9824dd866f1469d89b23c4f17d8623c5f18d761fc5f20d2630c2274749aecdf6f))))))
(br 73
(br 93 (br 150 (k 3 5 0x232899954122715) (k 7 15 0x24eb929f892276f2de5c933a0b068a92f958c44bc729f89732a568a9a499a4e9f905a0a564ce2b49292999155267e2754d93ee4a3a5e898654564e91a7fab25e93a7e49d13329138aa564cd274fd2b456939d25e919699f8fd93e3c5046593a7e8ae0499a2a89a4663c6325e8aa2e4e425014567f65)) (br 97 (br 147 (k 4 8 0x25c3992e3fe94d296c9d5349dae70f) (br 135 (k 6 15 0x25e89b6d5f53d5314e4acac53cfc5f94a4e95a2551354d946d876a9a7e2a4a395ee49f89549657ab16144d528a94f54d3f4aee79d29e1d897dce7e596a78129e25d156daa695cec4eca79faa72d) (k 6 13 0x1b9514bcbd2559d47082a3afd5465eafacea3ced1329625d152a54629a4ea8c6e25c9b219054251548cb62a51525cce48d2f59581246a1d252d39cfc4151551a276f2328aa127f))) (br 96 (k 7 13 0xb78cf2f0cf3b44ca48a39d9155369e5bc6728d4d97ccc1857ec654d4352597a5c4ed334be1a91a4a4ed331fdfa808a31fca1cce2a24658a8e0b3f14620cdb54c7f5448d3852e2e44aa8c41a9d528ac3c7ea1e1169f116bf29c87a8a97234e221a3e91a911b48ca1afd43f1e4b69b27) (k 7 15 0x9728c37a5e2332f59d4f4ad2e245453f44247954a2aa31511d52551a8a489fa731467f9f87f0fea323c47d3c45546488ff3f29a52cbe664ccfd0fe4be94458fe7ee3c4bd364e15297a8c54a5c559463f92b22d2f3b12f2d87ae45349d4cd0f48839a1e99a44fe4bd3b48d9f61d6f1725295aa693b271b70f4b85325ca1c9d2f43c7b4593929236a5d1561c70dbc9da5f4b43d46bf))))
(br 150
(br 83 (k 7 14 0xe15a92e51ae49122a4baa4992c451a827089728ca914719384b6c32924aa7a0df2f45cb645c9fc789f9d91730ca5038a52646f4bcc30a9551471943444cf49511b048baec43582236324c9c2559624656a4657245d763112746d725891b28d19264e161897d651729547609763f) (br 93 (k 5 8 0x22e91ebc52a4799247414543f53348f5e4649729523cc9694ce2a6922e61a465b) (k 7 15 0xcab0ae4ad2fd190a323c97244a55ca1ac117ed113568a327098212e52ae4a92b4918de3db04b517e97a7e87b0cb61fa91454620975c96cad2fc37b0416cfe295234d6b6c31f8a8ae4a8a4e9ab44e116a518a32d4f68ab049a384d11c28cafc218dec13ba24b0a9236c52dc2a891393dad394be1a5263a46d3f49e0ab1)))
(br 59
(br 178 (k 4 6 0x43d192b71544c4564e8d9455465e48e7f49) (br 185 (k 5 10 0x58d3f52d0f44c64cfd50e4e9794649d13a590d465159f92f48e3749) (br 192 (k 6 11 0x992aca921a8ea0a8d946b10fea091d46d4158b04c33061ca82bb4542d4ab8095221eb55887b22cbf26c4da7d82455873b) (k 7 14 0xb7a8d2f53c45546c9a46618ff3f2024ac9c4b9825fc3c0f7272b63fcfd6a6c59954479244e12c57e1d44fa247f24e9fac51560893a2515618618df4721ca2aa2a5a4e9fcbc9fc8d774914a55952385015d9795358258889a8691b04c39de7425f1b0ff3f247275a88b1b6a326d8228eb5c6d2f52d3f5f8fd51d2f1bc875d90f09787a4eb51274f936c1246a1afe778f))))
(br 157 (br 38 (k 6 11 0x3043f5355c9c260a250127487ac41874ba3abe978fe4352548c345464ec5461a46419fe7e4fd2f998b52fcb1938b92fcfd4bcdb1b69fb0e1e5b) (br 31 (k 6 13 0x21e9f89e4397ea30ea6749c53d3f2185ea3a5c4d93f619fca3abe978ce20253962a36ad5b147479fa661863dcfc974dcfe19c971ec9b2fe4e304bf30e1e5b) (br 24 (k 6 11 0x19c4da667f1b69f8a94889d95a8c435190cf159f92f19d13a589ab0d231acdb26c6793a66146899ecdb30e1e5b) (br 17 (k 6 11 0x5c98660a251517e9d2c46190e7f28e978fe1128093a53a8c3d9fe7e48e4e28d2f998b92fc5f9ecdb30e1e5b) (br 10 (k 6 11 0xbf0bf14e7e939ec8798c5fcbc5f90edb48c9fa4e4fcfe87b0c2e4c1448b98089b2fcab21d622d53a69) (k 7 15 0xa715e3226aa326aa3e362a9188ab0d7f19c7b3fcfc2fc8ba3abe5ccdb30e5e04f53b56a310cced1e7f4b2b69fa2a91c9c4567e93a5f330975c8a725d825fa5e6d93f61c3c2729392eb9272c33051222d272b901309013a89b404fe1463f8eab93062a2a4b52fd3a1ec9b2fcab21d6269)))))) (k 6 9 0x11b236a8a965367ea31a25496260a4493aa2a59199fad48aa32304b14051586ccc4e8f280a3a82a32fd))))))))
(br 95
(br 139
(br 142 (k 6 10 0x49cfd34c5cc6493a32d11725db84a68d14b93d4654a1d4b160a2b031fa304972960669c7ca8ae21736b36ca5b092a346f22c2c1384d18ccb4147614957298a7a8c9c2bd) (br 137 (k 6 14 0x585b25ec9ca334d6958d4b4b503091af4cb93a96a296917cc1296070103aa46d993996a5a5b0d206a5a7325) (br 112 (k 7 13 0xcb24e4da5a65a3e7b17621936299a68708f9eccb399a6a192c3fa4e9892517ca1d467e6f0be36aeaaf8c3186a350eb6302b1c95519f93d988a347d83472868f925ad9519f919b4a63351b2809764b636495519fa4f23093d9d0f6596796a3ea5) (br 152 (k 6 10 0x4d4a548c5287164a3257c5736d7268b2c24e87c35154890d4951561892d748c96b0d53572d910f1a661a4727809b28aa32bd27f1f) (br 147 (k 6 11 0x13d2549fa46529126498268c6429c8cae5b24fe5a65c3456d3f81861a950334d3f48d96173234fd7b011b26092d869a315) (br 162 (k 6 11 0xd12327eaf238992b916332572689827d28264a0268a1c929a280a449697a9b09134e06c0aca969014663ea5) (k 7 15 0x1a4d90d6bd47cc9233a12a669a478b2969fa1e5714bdbb3e3fd7cdb0d140522244d26dcb1e855f3252314edb24664abe6de7d721b74d454c9139506c723d49632cf23246689b57536cc9ca919404d14d5233271649486a7b234d4919131929e9aa4701327022e519404d132523bbb0cb383ad49968f92d32d3f40d6761aee87892a5)))))))
(br 147
(br 157
(br 138 (k 4 8 0x6093a68d255b43d1931a3f9b343) (br 145 (k 5 8 0x9f0adab2075f58c609c2a093d5893b7521aa4d0d39) (br 159 (k 5 12 0x12d2b2b0afe19761b9a3229c9351e930d0a3a9669a8b8b62539526028cc7c57d8b86ab68f9b709) (br 187 (k 5 11 0x16330cd340cc12cc609669316660b2459a06338d340cb3406d6a50d3b5a862791659d1d35) (br 96 (k 3 3 0x11947ca196785) (br 89 (k 5 8 0x2be99c057f52436545b58bd60cd397d6c346b64ce03bd2b6bf899d6e5faf) (br 75 (k 4 10 0x9d16184a0a809b2a2a1e8ca3f5b) (k 7 15 0xce9f22d676f5852928ca0234d0eb193a6493d525615d66a891a62b4ab3d89ca3ab26dac636d3a6493d5866a351b664a6a51143a39b66493a9a97c87a124273a5263a969b4b193a1389f59c773d91d46501ad919404407764053b85e587b2754134f7a13a6330b6736ca1c0f5ea5))))))))
(br 145
(br 168 (k 4 9 0x2928f32c81a0aaea5a86dac4e9934353539) (br 69 (k 6 12 0x48dd45ea5a819b4db2733325a8184f3449da49b651d5953d4d4e666751652f50352539bf965524f6525474e636254ad385975f0f640d2dbf92d7ea7240d49e7a8665a3c8ca0b45) (br 179 (k 6 13 0x2ec1ccd6499764e6669f11b0ad6340c373f893398ce50d76999bc26749504fd4fefe24d96b5a8777196adb0632d265accb5da675f) (k 7 15 0x1331bd7c4985c7710c4f96b46ccbafaec5a9226713d52539af9fc4883440d36349c2271b23fb0d450999053ebb8de2868aa82bb13c7f138a4dfc7b46ccbafa8a46c4313c7f40c5d89c26ccb4f8963d9b66725f7e37f1b32c338fe7b262c0a8270d0faa5f0b1405363458634501488bd5c9c229addac664966731665a99c4357270aec2c49baf8de7f07e4fa5f523652d12d8aa034919696c349ec0f7e75))))
(br 109
(br 96 (k 5 9 0x4c5454746912a911655996a7d0894f92ab92951f) (k 7 15 0x13144c550d21a82a7e2f52d32e2ab9115505315cc6497151246b64ba1a151b5a86b0c349d3f51f988a8c351fa6a7e5854d8ab648aa7e1939d1fa7d19662224653648eae70a3f52a2634daa85ab65812256540e1b0921a7ea1243d4a4b90959ab60b56cacb0d3f6629f9bb4c44f17b7f34e55d0e2ab1))
(br 97
(br 135 (k 6 11 0x29452a247b0d1326eab3534ba8a74f8c936567312eaa6c545289f988f6325668aedc9896647c6b1fca7baa2a2b0c959a9a5cd6514e8fa7c649a2b398a2a6d22b1d) (br 179 (k 7 14 0x4fd4d29a55d0d0346d7356c97853cfd5b208564050d368b356e3b6b27eade6c4fce65feb61cf36a58b3bd95656d1f819a629d1f56f46b9d7c6bd4a3d92e5992f34c439931b2aeb7830d98c9fa80a068284ba9d831ae1a2ea819976b8f95777) (k 7 15 0x1012ccd11668a9bc809a25cd1c6c9c26892c4891270a3a68972931224293ac913e50eee97a3a2cebeeb8b325d314578a1ec690551d13e8e92c27262ad8e6d64c47b2cd153790546c4b1bc4946515476b22cc8945592534c914428cc45a992b345467a94d4554d184a06a48d92d54986a8a25ab9344c98c8a4d6e3a1a264a462b51)))
(br 151
(br 82 (k 5 9 0x59aac699662ccde4351d46427515264654555d9c6589d25a819b481ccd1d499570f) (br 100 (k 5 9 0x13350d132ba6cd3450ef6b8abaa4cc481cfc24c71255222acfac110e89a1227ce6b3) (br 163 (k 6 15 0x1a691182e123a24c851a45b09c8fa48a2aad7a5365a65a2c1b51d49a66699662f4d94b50e55c3cb58b35ed4355efc84d44a8a133f) (k 7 14 0x569b34d2928e89dd089dc2909a6a5cd990f27aa2c4d43bd8d34fcc48ca12a8cfc3e972a6b043e885555412f50eb315b305314ff4a4750944e9a4fc974e967d70b613aca3a9099f89f9896660f148d9564391b574d92b69a50e6240d519f89318c874b94d6088e99449af4d359d64bbab66090d62c489c25c9b460ab75f474ea4c55bdf849cfcadacc49a5cc1b391da88c156e1f6b))))
(br 163 (br 73 (k 7 13 0x585593845edd448a6270d253347423b73bfb02a4a5a115476e6c0dfd2d29897455960e24e992709d464b4e5ba1816f06a19674932d2d8da2c4b61a8aa32435195d51db59965c6875113514cda8eb46bd88b5ed334759659b4f0f) (k 7 14 0x22d3f2cc34c5d3a963a8a1e45a7c4faf68791600d7f59e0cdfabe32eea4b4da8e872648b350ea206d14d3e27b4d7b87dac9f966458a1997511670f22d3e4b1365996b60d3e4cd7f50ea22cc732f89f459bc2d46734c8b598ee19c4b9a75112e698727510147ccb6996689a670f0d35e99696a2d3e1a7519f9ec1ccbb4f873bd86cae65ea5a7559a7e0ce9f2d6b34fea222659af4771fa854b5164ce1eab)) (br 175 (br 73 (k 7 15 0x46da714e626597c34ccb2fa24399ec5db04b3048c6cb65d9a6399d4b58f669997511832ccd38d9976702729c139eefe29949594ada2b7360d038d9315348965a2c8988b5cc22ee77b2cd3f2ff0359e361169fc6cb344d330dc45a7e4313ca659c53546d647996ab) (k 7 14 0x99cd5832b234cb3c197446ec65991e659159aaac65b06365031dccb55b244f8b3166ab2e82a13a6a64dac4797f32c8f4f88f32cba1365d1241509cc9b589fc251547e6a631355582e29889966ab8d88b2ad1ed38734fcd32eca72aed66f2ce9f966564271bc99a3f353253e7b07b2e859976d62cc81d445f59c8b649132cd034cc65a06c92cf3555a1c3b996818d34cc65aaecea5)) (k 6 12 0x19681905452268190d44cda1b76ec5973baa3a7511d27ceadf8cc59a0a81a32a2a3b5128681967672070f))))))))
(br 135
(br 163
(br 105 (br 138 (k 2 2 0x2e4b1) (br 174 (k 4 8 0x5c9c28ed6c96d3492a7b3f294b3) (br 183 (k 4 9 0xb38a34d1ec163854f9166d98bbdcc465a94b3) (br 66 (k 5 9 0x4f52d4748c94d234fd27603a5237db0b1368f64653d52967c92128ea9e61a27b7) (br 39 (k 3 4 0x49dac4fa3ca3) (k 6 15 0x1869a7ea8a969b42953dd0913db95c96a7ab0e2c80ac29edd45296297b6c98ad29f8b127ca33d94a5981ca2a9a7ea7a968651d1c23594e29cb36c9622b2623d94a3d)))))) (br 112 (k 6 12 0xa314f4b86d474ee53a4c1b5264b0963994f23d134995c28da749ad73b4bc478a324cee538ceab1168714649853a5ed209c4f0dabadee9a2bb259f82d485c2a6abda7cd2cfe62c3) (k 7 15 0x14f555315ec536124c63a364cb92a2a7f0f665a5e5183c929554c6d665a5e1d11eb5a5e519962b25e659616348547d093f8e4b5946979965554f4c4e2471a25ea02425134c64a4c62a96cd44956180992689b28a8c9364d1a89828d22627ec34c486a9468c7513b590d4b51dc490db091330e3692a2b191195156353d721729328d339885caf4d943612173614c63a2f52d12653a5ab913a65b46d932586fd)))
(br 83 (k 7 11 0x29627cd395c876dd879fb0c34cfd46449a66a5a1f6661c9d14a411b51d61852b0d834cca3c5a272f34e4763630d1b34ece34d5159e5e1ecab33d4cc7ad64fa5e465894d4e162d1dd389ae9d895ff8e5ac67186a30a3badfcc0adeaecbf0f3b) (br 75 (k 7 15 0x27d8354cdb1872f11f66d3e9f9514d5892ea8edfc98ab76b9d93b4fc9f63db61c48d18d8b5ed1938470b0d3b97e5c6dacfc7197b5b06c78e197aa7b71266da6a2968cb6d1b4fc70b172f23a9a9c33bcbe9c4353d7e91abda32708b7d6453f06dfa3f352943da5e384da93618b7a3ec32d693a98a54d67777) (br 67 (br 179 (k 4 7 0x47c3d1cc8f9875d23e99ab74b2d697c0d15) (br 211 (k 5 9 0x13b8a96783306d59fc22d83a9a5e9d9b69347c23c575ad3b4bd2777) (br 219 (k 5 10 0x16c2b1fc8b2b6999cc59b063fab75d455030c95ad03978f61265995669a3c3ddfd6ba998777) (k 7 14 0xb522c5893e5593a850ac528a5c08f453d3b4bf027316653f064eeb68fd744fed697c0c47c5411d34d1eb5a4ea624d862d77f9d89319252a14999cd811c34b40e5f772a6559b62acc318777bfa760ce8911fae90b31b58c38df5c133476a6c19a69327cab36d1e2675330d3b1334752655a7777bf973099b4d1949993779788ea67534be37c7)))) (k 5 9 0xc1ade3fb0c61cbccf986db1b69781ecd32ac93b5cec7ea3270cbeee77)))))
(br 143
(br 157 (k 5 11 0x1455456311d69ce4b5a3282b12a49b6466ea92a733f26260a7f4b) (br 179 (br 142 (k 3 4 0x25e6dc0d63) (k 7 15 0x4fa8e979b64da7f4548c81ddc918439935b2cc80a82a89a34d4fe8abbb0c51d864fb1ebbaa691d8c1973f58d032ed2f28c92a3451a6ea21ed5b5dd23af8bbb0d2f25edb6985aa8f01585fb091963d94bb5a5e8c8c8a5b4d346c1aa6b1d6cc14fe36e1)) (k 7 15 0x2322958f36da651976a71b7b765d2325b770bb2969c977d5a387f2ed035dd0e2253f1b47b3054e27c4668ec324d234b8649b6a75df5275098b4d634fd4e27ebb4e55da38cc1094e5a74b2ed3f135386b6a6a7e60c6e8e237314fc7b3054e0b1ab7478db84d34d5874b8e14d6ef252624fd6f1474bd2c97a46bb28e6db4e122ec6cb4e0a1a664c74c34b53f5163225e9721cb1e1e0751)))
(br 163
(br 159 (k 7 15 0xe157d634c5512ba9caa26952d70cec436769e93d4c55197935b0c649d982635c29e9634ee1b25276ac93b8ca9a9cc8c86a46fd28a4ee1b011199d92598c541370d48cd346676a297305262b392f2bad992b0248d335e98b272b0d7cdb4ce770908c9c35930ecea294d5754592a131b) (k 6 10 0x5dd132128cb4c494d184a1a80a337b22644e9ac2aee44d6647513608cb52ccc54612464cb4b61b4b2028488ed253d7e8e144e3228a84d9da71b))
(br 167
(k 6 8 0x42513464c3919b398733b4c6a48bc38d330c33d4ecf1b0ce4352e8d86da5c671266494a87c3d2c338a5c3acf332ee5445f4b96b9d87ea87235ad3b36ecf3f)
(br 175
(br 83 (k 6 13 0x34ca30be13c6d332ec69a9699a3667113699468da665d8649b65f09f0e5349d324a5bbdbcbda36999fc32ca32767f4ce1a28cd32ee4a7ea024260a28d4b2ee3228e2a21367186a2c96373f) (br 179 (k 7 15 0xb33fc0cbbccc82b4c47509439871b07f81a3677206d9b466196669b6e2cca348d1533ab634d1946c3f94ccb4984bd0f0345666156875d92f30c531ed1b14b46f2eada665d99cae0e651a4cd356cdb8ce7f2ecef3f) (k 6 11 0x519fa2d8870322c52a0a89aec67126699773f0c93394a112935acc95dd4d2cca5c38a2c95775453b24abba77a70fe8de5e7e87)))
(br 179 (k 7 12 0x6191b435c284dac9f4cc86a2a5656b8c9c29acec81a669db6cbb9865ddc29d89da065727d7724c7f2ed2e24c2b9fcbb3bc8c50e1a92a32133929a3512666d987433f6122e3253f5014151ba290350d3346cfd4663a4fd3331eb5e2c8ca3bb35dcc37090d3851d50c99c66772f) (br 183 (br 83 (k 7 13 0x2ef3b46c4ce7634c7f28d3f46d8632efd5ed51c58d3464a346cbb8993b2624ea9ad346cbbeb9330e2c793ad346cbbe383aa4a70b0c8b2371323270992a1cef4e34c44d76699466f0a58ca269327eab30eef2f) (k 7 13 0x9cced2546c474db9d92561b168dcbc295135d8fd81886a3293564a530d2e54481a93254ee7e9993b17689a0624ca54bcbcae27697a5ccf77067256bb22e5e24b3b46cc592524b094994a295866dcbd2f87)) (br 187 (k 7 15 0xa5aeca191a7ec0c8c931276a51ba1c4cc6f324a54399c19e9699a9c5453b495192335910954475495269de3ccbb5653dae96202869c34b5d945bd91d515094ecc38194a972068a91945523a88bb40d33928baa4d496ac43525b594a9a992a722a81cce773f) (br 83 (k 7 13 0xd3926519a6126c3a8cc334cae34d0e4fcec9d9773346c233874993f1474b46d8612645e1c7f30d0e51505424e147551c5884cfd4b27f339d91b898c3b4d3346fae21a8ca133f28cbb4cc19da6519774b2331be38a1dec6093b3392f4b21292cfc69a3245c6f4f2f) (k 7 15 0x151494c34ed031869db4d7b46ca89234be4a4645756d259dcfc516a65ad866d95336e4a20a8ca2b5b0a34ba4d974ce762129362c498ff3b11b4989329706c312b5db2ec18913fa6634cfd4652664898ea53b52a1c50e76c584999252d2c52a7e59a06c5dad3b43a26570599750e529926d99e5f8709dd2d7b24b3f46e5e4ecc310149526359762ec8b43cbf0e77))))))))))))
(br 135
(br 109
(br 75 (k 6 14 0x24fa718680ace9ba4f7f0bf9c4834dd254058684cbca31b24c555495521c489294d98ca02cb1668f0d9225668098258a54ad) (br 67 (k 5 11 0x2650122a5854f465b280ae48915234c7125aa95ca6e8ba3c952742a4d94fa024e926ad) (br 63 (k 6 13 0x5c9948e358fa4492b4708e4195c47d4f5c8fa4492b271dc44d3b30cce2b8a92ae4e3bb2c599a651956658ae8b8ee8f) (k 7 14 0x152b9254ad2ccd306b619560e27eb0d664a88ea5b190898ea5aa95c8c35699c23a6ca5aa95c95b870298be23d1d724a9fa464fd6595cad95b4c56747d4f5c8b94a8a927455a445ca2d962c55b2716b93952699fb372a2619a67e86194630c934b5661959656d1c8e0e269ae4953f4cb2b8c31664a9a6465615c95b470699fac3a3e5c226b9a395b87338cb28cc32b62e8f166609224249145d1e4a95a77))))
(br 105
(br 71 (k 6 10 0x51acd6b29c29566568b553ad69f1469ea4c9ed4c32d4e9b87e2b8c6206b31b22d90aa72750e2954117a7149cbc5294693937568456e6d94b44a9469347d4ec3) (br 67 (k 6 13 0x1d47f36417c89455865886ccbd6a4b48959832cbc2e4b4855192d8da9c5386d2241746d8695086cbca346e5a28d2f9d9b2b9) (br 83 (br 97 (br 138 (k 0 0 0x0) (br 81 (k 0 0 0x0) (k 5 15 0x2b4b9368be4494a13c664b4832f05c8fa5b1b11252cf4672ce27c4c4c65e0b8ce6b))) (k 5 9 0xcb1b22e50a658af2f25ea998c5996a19256cbd633b052ae65e4a9962e63651a4c6497317)) (k 5 9 0x1464a9625a8e622493145156194aad093ac49d3654ab3))))
(br 89
(br 97 (br 75 (k 6 10 0x1192a68e790f24b0f26f13260a025653d495013c84a934d449d261fc9319d1b9a91ba3a1c538cb2a51946e8e95) (k 7 15 0x65a8e4715f5bd4f58d834bc97d1c9e1e49547ce68f25e9d92f54ca0a2a9f2388988e8f1bace7f4dc8992644c1bce2ac9929a8567e9e53747860903454f29f3f99c3648964a3e126b51cc68a151e54a1c1c50a6084e91a41548a9404c13f85ca02411533d0b82765f191952b1524ecf49e2b249aa46d404c113249a149d4a899234a91b2429fd0ea7)) (k 5 8 0x28eab1569bcbc648a3529b2849729f226848412554aa709f264ab0f2935c8951be1297))
(br 101
(br 83 (k 7 13 0xa545586999ac49827cc497294896194d1aca599cbc61a663244eb0d1222ec31f4f628eacb0cad4b94a951861873113889d78ab30d3bc98c3219312f855b84c33d98f5ed6727c8b52845b849796b09264c9a693b5362b130e1498d38de979a12751fa3cfd3759d8630e2ea3) (br 75 (k 7 11 0xa30f251a4c81a7a5af062068ad1d4649aac4f4a3498a92f45c97a52a8c51a4d3e33248a2a80a8c9355cec5188ca4ee61be072f206c190622547170a5ae438aa4a53c889294935185495652b64892752ac3) (br 63 (k 5 11 0x4bc7725f3726ea38ee93ab622697cdc471dd2798a7e44ca38a8b9384f69f) (br 59 (k 3 4 0x45cab17a569569f) (br 55 (k 5 12 0xa302b62681947474f9560a3a3a7d866713e4595c449b228d8697cdd17) (k 7 14 0x2ac22d3f2718330c794bc9528d1f17035a2ca34f89f4991c225159393527e2e4f09d818b6519160bd458b951a251510a51a953e5702b0dc5b4f89f2ac55cbd3b938c3306a359d2f8b97c29586548c65592618651d1c9dccc570ad425123d9ac51c7c475131511642947011725e986b58ba753642f4ada38a54fd3117c7baf8ae8ea4d3e67))))))
(br 104
(k 5 10 0x6094e4f1f4b42952a4054697040c854b68e8f89c519bd2e870c14fc9d456068fa5a8f)
(br 86 (k 5 9 0x892748f24ca5122549bc8a94a24d1e7f0fe379268714d4d63e52a5a4997aa7) (br 83 (br 81 (k 5 11 0x4370e4e93b8fa7b3f17a96a76272329e8ca4f23e9697a6317349893276764d63e5ecad17) (br 67 (k 5 11 0x3268dcd57f23d2f11259e6b6b564368be44a2a6f14d455b28fb2493) (br 137 (k 5 10 0x2d2a6a2a35d4d6724ec9a3647a7c4308524d3e1ecd93199c4358298a2a4f) (br 53 (k 5 10 0x6565c92a03730744b582988f68ac6449a768fcac05647b06323da9a52a569529a98893478f73d) (br 138 (k 0 0 0x0) (k 6 15 0x4b1bc96d1c930c16c926c92d66494abfa364790d4f4a399252c65b23247b51e761b3194f65a071144fe5b23c731ec9925cab23eb2a5a6f0ae2792e379564cd650a1c28517baf93227aa52695)))))) (k 7 11 0x1468f0734fc9c47cdc64c5c2ba2e5f25a5e9b211c5f498a524cc94799c19c5ea3f274dd3e6f10305d1747c8a91c45f26d794c834f9fc5192a4c8e24fa1c518bd80a2a0de874bc54a54a34488ca5437a1c43cbdb2152871e48ea8d2697))))))))
(br 139
(br 79
(br 105 (k 5 10 0x2ecb52c45896b6b294c91b2a717661a54295763845f2457acb1c24d9356194aad) (br 97 (k 6 13 0x15149435aa34b12eada7e98a4b3d35eadd9d1311392acea892c9fa622f8874ba2b352ce59d464b6272320629d96236a76cb246cb2632d1f366ce44c3a4fd1529cbea5) (k 7 14 0x35ebba253f4c523246d08deb5992c129515206968628a9b2b90b944d2396b4498a4e8989109144a8c7526293b65155c86cae49d5496b2268911344cd523275155e845ae49d64851ae51314689a1c4bb84b39168aa9576cb039d4d4319696c4d7641a9c49d1365936ab)))
(br 71 (k 6 13 0x24e81a4657172bb26c7b28c6324e2e49fa4e875da9c32d2e4daac28e6a2591f32d92528a348ca54bd2ec32c6a591630d1d197314ba26db) (br 67 (k 7 14 0x40c830e68193529506cb2069b0ea0df5160c630df251d576a32ac28e5d8ff2d3650328f3f5c92f5e996d30d132e6a97b0c4d8de3fb6c9697a55996618a2a8d276d8c334cbe46d7f2ac89b2cdb37852956d94b4bd0be52b2cc3978bb2ac45592c314669b6d2d3f89faeccb36e3ea7) (br 63 (k 6 12 0x93ae4d126c6f12c631462952a5ca5ec3186ab0c944d3529565618c39691330d3f8fa9c2c52517c8fd9d2f5c98658d1330c5c9926f53b4c28a93a26d927f2d47d4edb) (br 59 (k 6 12 0x449566892a6d9966f1866997c51962a5cfc32cde559b661cbd1f0db58e4e8d9a632cde294c92ac64b0cdb978d330c61a8d2f52cb19f84fcc94d54697b0cd336e3ea7) (br 55 (k 6 14 0x2c4a35e8b128d15969b29fa5e8fae4405366891f36572bb085365724bc6b11f4da8d135da9cab0892edc246d1598a3a4754e89b2c5192edb) (k 7 12 0xa32c4db196558c6699866d8d126c589b7511b7259fa5c2595625ca3698938d389a9db6196559b661a5d4a32d932f14a979864d4a50c697b4d4e1863da5d964fc1f0c617a5c4b5d9b71f0c6939566998630c93b6e7e146db53830cdb6ca5a5ea9e5e1a69f8f6a72ecdb8f99c5192e81889c9ca346c559b697658db4d4c946c28e7e6da5e97618cb1625a99265a9da65f)))))))
(br 143
(br 75
(br 105 (k 5 8 0x28e52a0ac34ec28b2f5c9465899693135599869f) (br 93 (k 5 9 0x14a9ab0c8e9c284a4e1869329547d789532f3246527a088730d7a9f) (br 88 (k 0 0 0x0) (br 89 (k 5 13 0x97471746f4d49348c1fd5149c4ba399718d2710479414de49a469ab0c51c934d58651a9c9b) (br 83 (k 5 9 0x24c7b0cb46d27a394a1fb474d49351a5e24e0ac3) (k 6 15 0x25e8290eb91235c94a9512724e20d859724f4f34519495724e94a1fab95493b1f487424a549d5a28d7acb))))))
(br 71
(k 7 12 0x14639b0c3f4d99ba8ecb0754968e32e6e24b4721f3222661cdc8732d7a20692d1c874de82bb1512968ed30d32ecc3afaa21a6933ab06b58cb1a75117e8f27146338fe44d4727c52b0c618da52a4da615317d2528d13a3a1c378ba259929aad69f1929ab0d7621252a2659b4db6a7)
(br 67
(k 7 13 0x48ae4a3294c92f451f5e3246dcc94a1cca3a097abb0fe519470e64194689cbd76a7031b24a55d8cd881a7ed625aee8e2ec2f5766713764d7b5da7e7fa98a732c5da9f4b40e5e28e7649acc49cb3379019a87f262bb28d92498a0c6d2f32c448da59b2459dac89947354fb0c2cc21af6a73f8e6a59094c491405464fd4d29606db)
(br 63
(br 79 (br 109 (k 4 10 0x106a70e6bd93b56d7bc1b2689c9ca334d03) (br 101 (k 5 8 0x28c93cc4545134d4fc4ee6e33a4e53acc81c8c7b) (br 105 (k 4 8 0x2b4528e6b30a53258751d7b97a36a7) (k 6 15 0x14ad3a76a3ad615c9d3f12a89a0b1b4bc5c8ce9b8ee938c168aec5c95aa3089a0b1b61ac646c67939052c67e41a9c7b11b4a8c948e0a89a5e1dd3729cb5c9d76b3)))) (k 6 12 0x34c4bd922cd3f3791b5fccb44ca34be8e9a817d2ad4c6d4ac3098a55274fd131aca3619ec849a6518a3b0e4edb))
(br 59 (k 6 12 0xce2963668912bb28cad016d2a8289f1b25e7311264a6a498dea361a9c53828d2fb58969f25e6324d235dacc4fc7b4d947186a319d4e27d66d31311eda634c7393a06db) (br 55 (k 7 15 0x6595c4f09b44c89947775d873244a54c5a66d99c50577370b96d8675dd6b344b95d84aa7a89a0b1b14d8727017d254aa271b618988c69fb0cb351882946c369861c146b44ca35d86097744d666199651a964263646ece9bdbc51a2667978d328db6a7) (br 51 (k 7 15 0x1724fd9659a4c6492a1466cae4a72b4bd6588528c708ba52992d359a7c648c92f53f2f48c29a52a6259a9da63989f9f859b271942484b663310c3e9225318c7334d13938ad4de06db10512ca78e651e2644e4e9318c258c7772076b2ce62c371ce9682a9e89d4c44d66539a32f48d3ebb) (br 83 (br 93 (k 4 7 0x5f1ac7328c831466309e1ad3e418c72f) (k 6 15 0xa3926528a24699292a5513415871b13f13c4692236912c924d3561966a31964fa8e9d85beee9db3e27a4e5e518894fca551d35112a361b4c4267e20d2f69a4edb)) (k 7 10 0x2f6bb40c5ecfccb36cd306e279b61ed2f2cccb698cb4fd761063d8dd8713d3f51cdc344b3518e617ca31d6366994713d965705b6189318ccb59a766d8c320a6dacce62cd1b32da646ccb18d475dca5a7ab3dac68b0d7727)))))))))
(br 109
(br 159 (k 4 7 0x2e5312b49e96196c6498bf48cc1509) (k 7 15 0x6590d8330d1327696d1c6499659e3c618c659a1c5592611886c1966899152cc65c4c5ac7b32c3ec34ccfe1eccb459a75f0b599c7f25cb3b7861a149d2447f34ebe6f1865985aa4d832cc64c4b2ce96c344cce1586e1666727889966c59fc98e7d8f2d85c9625aa4d2d214cb459432b76b2cda69f131364b12e61a296324663a2545ecc6132f))
(br 93
(k 7 15 0x1bc23a5d44c6b37cbc0664ad9e5e31916a5196c94d41a7675465f6b0cb3186c92c9f9bcb3916a51b265b265e11db9aa32f10c6368d830d997b4d63b5a1c1928727cea60d6334d3350d2fa89174717305c673989551c43a18853662699aac9a9921bc97294c94d6ce2f44b51cc93a8d9516a2c3)
(br 105 (k 6 13 0x3648532c5a9624f8722c4ad5297264cbc3646ca6648ac4ad979926f05cc35094751997a4c456a2df9174727e4265e21a82a3a84cbd0f3b12f23d3f4891da28a5455b2c3) (br 88 (k 0 0 0x0) (br 89 (k 6 13 0x7f51d2f24c3656a429168727ca8a766483265efd1fc8cb65451fa1b8fe6ca773d2783fc146613c8f0de6494a7f276974a86714aa39fe262a48524d0ec3) (br 97 (br 75 (k 4 6 0x59d514ec3aa76a394a950753792705) (br 51 (k 5 10 0x304258d94b417379924991527c149789b1d416cabc98cd3e3196727c4c2a4c14f89e3f91e6b) (br 141 (k 5 7 0xa4a5a9527e870fe4f89f1318280d9c499965ea5a75) (k 7 15 0x973f0668984c4d8d67718c1bd2a43d8c5690e8c9fa808890ce128e91d20a2a24c6f828d6732763b8764153b9f849bd90c1b6623250d405054751360a2a4f0cb44a2a528f697837a246c93a8e9b515294439ece65b)))) (k 5 10 0xbe1f91e3fd7d4727f3b1925ea6618ca544d33558a54992f2f1311ed1589866a1a66529269f)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, false), (111, false), (109, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 0 := hmem (149, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x2020040800000000000000000000000000, 0x9ffa0002200000000000000000000000) ∧
    ClosedState 115 238 (0x80020040400000000000000000000000000, 0x1000209ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 135
(br 132 (k 6 10 0xab2c432d7263925589254ad2f4deee9715a36d2f6e59650d5347702476e6abacb4d157a1aa6b0a5242a6e93849aae56ac3253465f5b) (br 104 (k 4 4 0x1151ec3b942ab2528ca02c7) (k 7 14 0xb9255255553d0974564ab115a5cad232c55a4c6320c55da53224c63157692dd522e58527aa1528a8ae4a1a969e8f2a18ac649e97a928a132292972971061acf61329db3526a731e32c117350ed2ac8bfa5f3b94a6e4a6664bd536252958e2e24d634ccc1938b9a872f4ce3250c9eac35b2af4d3064a25e9725297d366b010a124d2e5392f5e95a495012956225d4d2aca55a9824bd1d25596e1)))
(br 99
(br 111 (k 6 10 0xad1d4bd212a712d6896294a022f612ab0a568a5253a0218c9560a129b2b68390193b2641ea6aba7649d071cd533189d294ab1fc8525e467b) (br 175 (k 7 14 0x3c99a4a8a158aac39a9c998c68714a6096218c73539fc2d4bd2b5166594e559369187c224b155982304b13f94e3f52c2666314c9b1cdb60c639b6d16232bd246298c6773d9194a50965a3c438951f4855594e568ab15a8b50891ac6ab18cdb22c873b9013f50941d966f) (br 183 (k 6 13 0x9b2549d294ad25c82a26318a52b5b68f0bd1dc852851e07ac425856a3db6659364b8ae2f0b14787b18c4b4b93c5092e3d97a8493a1ed625f2ac0eeab1cc7b1fc8f68a5280a122152d285622c5826f) (br 162 (k 0 0 0x0) (k 7 15 0x4a50142485136c12c4318cb39a9ca3a96c9947bdac618eae8b87b93892a47635eca5cdc659363189b36e46a58db32e275719696a2b172268a89e9eccb91c9f1e58c91a275728f7f4ac99cdd17df93348cb1b5665865cceff470c689a6691c9c44f1e3451931d5d17d7a0e52d6322634519424c7572472741f3e8f)))))
(br 111
(br 91 (k 5 8 0x10d1655d0c234a160a2a93136218fe5ed5368d2733153499273dc8ca7a66919234ce5e83) (br 77 (k 6 11 0x2a4498935394a2550158942c12acad14a93a0e1fc8720cd209c631f9439d8b64ad423bad424c85284a5609565892280a12cd) (br 85 (k 6 15 0x1091c254c64a1083439012454d56c97294a148e5e4252ab925a82a52224ad2e6129ca02b121248a0252b345892250b4458a765ea02b5) (k 7 14 0x48c58e8e919cc54eae632a6c9a4e55d3b49e2657c5b31a9c278c613ece304a556e5e21c631dd2e831060c67b4b8ee8f2b41423308c732a48318d4e405096695a6888ca05474d5295ea2c405623844bc65095e83b22c2f18d53181174954a51631aa6890c6a9912830b1245123e94297609a293))))
(br 75
(br 165 (k 6 14 0x21c5309353d726f013a0c531cd27c78831ceee54e8e1f883a78de6da3c2f516398a620ec12b4bd2e5261725ea4f4624d0622d4313cdbb9b072f) (br 177 (k 5 9 0x5aaf78f91a3c49cc6415835d4db919354551948d43a794f21d3b41d5d6f) (br 147 (k 6 10 0x2132f1fc458ee17c7f49a561277b4acc773109978fe22c4f4aee7b315b535073065e3fe8d831014b50d29309978fe948434a5671ccdb5169f23) (br 151 (k 5 8 0x1014641dd26659b72305b36e4663156b3e0c91a5a7ea1a83) (k 6 15 0x37d0c92a569da4c83105294b119625516158b6d5e3cdba1896e3f2650f06b989cb06b1414db9198f1166dd0d2341a3c466869ba5649ae6516474f)))))
(br 165
(br 57 (k 4 9 0x28edb47acf3322c569bca72672f) (k 5 15 0x11e438de05e8a68f9989e37ac66b16a529360fa0c9d5ba264984f1063d87b89a3d4e8b))
(br 171 (k 6 11 0x5399647abf530ec49b6c630de2f91e29c9b3f89e1264d9fd5f4bcb7270b74982faae261263aae4d1334b50db9789ebf91e3fa9c478de9b0bd6090152891304d18aade668b) (br 177 (k 6 12 0x1365596f4f41c3983f91eb5334bd4d88f13d4e558b39b6bdc8d6f270a71bcdb26cb79396c3f8de0b54789e37c9d560fea7ccd6e49d4e8b) (br 69 (k 6 14 0xcd2d49789ea71fc8f68cb726d8325e478fe56d1555c4c214a124d7213c8f5e96a07f1bc8f4acbd54b0442a9424e9f150c18cc1d6e10e6695a7f1bd3624e27cbc9791f5f1fd4f33) (br 63 (k 5 10 0x24649a6cb70cb39a9c24cdb5b8db4d94e36c63478cb4ed5318ebf3316e53dec5b9376f) (br 45 (k 3 6 0x1966dc9c9326cb7) (br 39 (k 4 6 0xab41c9b29c3987391923454a73062727) (br 147 (k 6 15 0x4bd4f23c5b9b665dec1224e97d563d85ea7854ae4de4792f1bd4e1bd367305f63d6f53c339bc8f559b63d8734cd4e5b8acc18cb9986f23ca726c1bd5647c8ce63706745d564d96e43) (k 4 5 0x5bca757c1bd3655d3c319b72f)))))))))))))
(br 91
(br 105
(br 131 (k 6 12 0xa125e43a4c959fc1fe82308a9409224152f5c943192c415a9d24c7f5c8931fd421dd492852d58c848d2de3aafac59263f857a64a51d452ac5724cea641515465022bd654b61ad1) (br 110 (k 6 11 0x92aa454a649da5ab111ea292b4bd27455029493729d29548bd24ca15cc244be524e92d22a932f572849535143cae49d50c845ac45876dbacf5793a5a8ba4301) (br 138 (k 6 12 0x7f26e5b4cc4aa0a4b56240ca44ad7759c9dc3d175cc8487c65090b184a3290a849caf687aa45c91e525099ba1a948b9435be548c887e7f4a53348672d1) (br 82 (k 7 14 0x20c952b432e52409624b529a0ae41592dced2d2f4cb5cc845e99642a64910812b64258a841630d25652a92724eca18ea6a96a924ed499489cca553434b9286421732182b4499a428783b4ac8bab996414999c895d5d2f28e97ce796594614f49d4a77a2575729f394bf5e2e5692d2a9344a1d097f5bd6743d2f32f260a795d5c90ac253a2d6732eef19) (br 166 (k 7 15 0x5264e2e69666c844790226a3b5cc246895a40ae72910958856c854214cad1957251e0211b1748529689ec5ca92a0a72849395085713eb11ada28089c22e96ae5595a4cd90a922e6122c6520cab92850125ad1424f63515990a92204b9848df9483fd9c9bd4c97a1f173d90c58942848ad5c92968890a4b091a256ae640ca4da51252688d135a0a2c4a145da354c771625097a4ea7cf65f) (k 5 8 0xbd12a43d473b95ab12843295ab912997a6e87a8ed1))))))
(br 145
(br 111 (k 6 11 0x4ad2927d932ae93d8c4313e24b5753ea694a4c51e569493e4a5265b1ac3bb4610dd5ac699d3d2f4faa6832129089d53d47a9b4627a3255d4354d4f58e56ab) (br 87 (k 7 15 0xe1866d5b6d2b54cbfb4e9ba0ea794f4bdb6d18ee4dd3f33058d4c56826db25e15caeae55e6e83e4caba9e83e1c4ac7720c56b6eae9ba0f7b1c364f6e9994f4dd3ebd8c9d5d7b56db72717b4ad53ab97f53e0e36d7b106c5a7e4f63) (k 6 13 0x28b2f2fe5fe8eb388395ab9dfc8f93a6e2b519aba563bb5e4cc36d539988324f56c3d35635ac5c91e86a8a9bd5d2b50e9e7f)))
(br 73
(br 131 (k 6 12 0x1270b993a7c951532191622e46dcd9317246a2d53a58c5a7d534ae6625e9f4ae4eaf21c2c4874ae661828b2c4cfa7c774ae4e7f) (br 110 (k 6 11 0x14f67d7f32699af6439172d97b45ccf0f52c9f29e949014861e45d3e8b0a9949425892980a425cc9b4f582df) (br 138 (k 7 14 0x1293f917272564fa2eaf2330f13b93a1edf12b4a48f67d7f27cfe29ea3a7d1653dc71bba7a4f2b67d7f27d5e1dd7b27dbe87ccc9d9969c9be37d0f99e8c3f85ca5255a2c9f578ab4a5bea3a2e4661f43) (br 96 (br 80 (k 0 0 0x0) (br 65 (k 4 8 0x87a9ebdd4c7f37d2714f43c27a993f33) (k 7 15 0x589fd0f19c2b902df12f5ed2b45c45d5d5e3fa1e4a50d6f96c6f91e22d2b45cb6330ce47895aae8babc949730f21adf2d8f48788b5ed2b55d0f5791c2c4fe339be0fd57952811a5052f4b12d9441f495408762b8952c4a98691e8d))) (k 6 11 0x4a4579398690247a52d11a25e95b0928455d2b2b717578fe2bc7f16d8f1dd2b22e1e4bd0f51d536f9091671dd62508ad5cd6e4e7b)))))
(br 65
(br 153
(br 131 (k 5 6 0x3568f19a27cd6af2c4869724591e5b21a5c91e7f) (br 79 (k 5 10 0x15d2046b0b15bd8252a2a0fe4e27b374bcbeaf1fcdf) (br 59 (k 4 10 0x10d2ac574b18690255a942725e5f3746d) (k 7 15 0x37c7f6087f529372f860a1e52abc4e6ed4d150d63f835abaa5264812f70a14a62abc3aa3c7f43ed2484a715e47a1ec1bb8d10c142a7266f2c5527266a055da68a52f48115440d34da11f4f0a7dddbf4df96af1fd0f8a94f43c7f6e84297a53a3c1f08f5294e54cbc52a2a30abc4e8b))))
(br 147
(br 209 (k 5 11 0xaf4345e94265a0480d759f1155797a6599477149285828ab444fa6c45a8b07) (br 217 (k 6 15 0x3596253d3b59dc352f5ea50af37dc3d7a96c110f6be9ab5a4a6fc541ff5edd1425ea9243e775b2966f97c579ed070af37e524a6de45c9f4789ca82650754914d4f3457237d562060f63) (br 225 (k 6 11 0x8b9b640563c2917688a91fcb13b936a507fc19631fe2ec784dabc2b0dc7f4f9b6c11bf151be32a9e1fcee4db743b9b707) (k 7 14 0x59d8f0fedb1ba368be3db5e8a8138be9f36e9a59d17ad96c29cce55ca11dcfe6f91756c7713e3ba955f7b0c1454a55355e1b8ce6fd2c2e45c9a26b1fca75354a13e104de4dabc852f5824a44297ab92a5098a84daf48521f3b1ddba8b2f6a58b70709f15e1b9166fa06c225ab2a76659fca6a728b2b6a6a2aaf2ce4fb7e524e4809941d52453272a48a74f345075c86f0d6af37d5763))))
(br 111
(br 151 (k 4 6 0x29e8b59cdd27cbd85eb04a5458a5184ef83) (br 167 (k 4 8 0x4f5394d5194750f54c9aa7a9ca5343) (k 5 15 0x1d5393168653ac63fd5d0d17745a96b1d4ca184f6af4b58ea6d18ec54eaf7b1dcb296aa5d9c9f)))
(br 135
(k 7 13 0x2969bb6d8f08cd2cb71727a92a5e9ba137b2deaba6e9d9574ee9e5aa2c5c88cd3db6bd93553e2e96aae45e77632b69ea9e9d9563466e45d6f4ecbda2f4fb1ecc9aa764665e4266fa30579ac579179f624335215797a8160957534fd528f610a8b6ed4c97a424aab6297214662e5bf6e12a8bd18c156cddc78ee2ba54a2ea743)
(br 67
(k 0 0 0x0)
(br 63
(k 4 7 0xa1ac74f105b1c5d7b307372a6bd8ef57)
(br 51 (k 2 2 0xd6af) (br 45 (k 6 12 0x53c53cbc2e99a45d8f5ec77589073088b0be9f3598a4bd7f4dd07d1abc4dca1a3d4f4bd175708bd3d3b5dd0757aaf63) (br 87 (br 177 (k 5 14 0x4fd0caaa4a8cb16adaa6a1b7ecf9214a53556e9f175dc588d70728757) (br 161 (k 5 9 0x22ec78ef4b20e5593fab04c485451b4b53a98a8b2978708b3a98a58aa757) (br 171 (k 4 6 0x90a2d8f5ec52d823d8b152a6f53) (br 189 (k 4 4 0x304a9a94a5aa70722eada6fa3) (k 7 15 0x9bc5c2e60e4dd6f4be2e45f46c78ef4b107a5edc130b7d2dbf8ba6ea7d4c4dd822462a52b6e45d37184c5a9a2c41d1763e9652d7753d5ba99535dd5b41d179f29e9b93745eac29b5341d3753e96e1b5787))))) (k 5 10 0x45d0710a268c253a8757276aba874f0c107f072f06b15c613150a349bc77))))))))))
(br 153
(br 41
(br 111 (k 3 6 0x26c6b21c9f1fc77) (br 63 (k 4 7 0x16c4a5216ea2a4860ecb25a10d0743cee8b) (k 6 15 0x8389ea42808ae4eaf45b4b477478594d28397a96c853d36d3e172a516f8ca4268c1e5e8b05b4d9562f5735947727a97cb53b4587765c3cb1)))
(br 79
(k 0 0 0x0)
(br 17
(k 7 14 0x10f37caf59d2b1a229d4a214bd60860d3c7f43dba2e47f2760e8b10f15f3745806e18ae5b2a69593725f9309d7707f0dc865eb041fd2f43d834d15ea7a1f1521edd1a24ec1d162b9ac3b94e4393618ac13751545b6c5390ecb)
(br 9 (k 7 12 0x2d9fca709d47481a68a54d51d9d8179a52d1dc294d662abe5225494a5e879dc852bd322bd7a8b2765eaa60870f59c30d3e529b94f37e1a2f53a9b0df5288629e2a6ea0eab15e2f67736e1e41d153f94ecb) (br 1 (br 101 (k 3 4 0xee6daa6af) (k 6 15 0x7759c4305c9ac571d49d2186f2bf26346ee1325e9ac75314a7608a7079478e24a98a53b069a2bc5c8a5689834f43e2a53d0f6e84c9025e90e0e8b05b478ce53847b04dd45516db)) (br 101 (k 5 9 0x464914850915e2fc043386ea2a7f21b6c3bdec20e7f4bcab21d9d53) (br 109 (k 6 13 0xd6bd4a45f2d89e8f29ca78bfd5d0fc98be7f15e1b8bd2d92c254a13f96f16cee4390c4bd2710c275dd4a2bc69264852f48f608851ddba2bd0f8aa2c1b8860432d4d658b0515578ce9b) (br 85 (k 5 9 0x9e431be2746b21a945f11622d2b57b3e879bf150de6f86f45b7507) (br 53 (k 6 13 0x672bd5359d2b1a22a487ae4d115e9ba5f9320268d344789c90ddd4a086690651bcb5219214a6eeaf214bd6085ea3c4f1fcaf13b2f48613d3d0f8a84aa4237dbc4f1fd0f6e8a93460e8b) (k 7 12 0x145dbb7c672bd530a5374c16fd9c6f86e5ecac275573494955cee23d7a5783791e8514a4a936690de2951e97a1e7706560865184c583a2a5296aaf16abd21a2c57a0e2bc53ddd9341d1611e34ecbaf74f67d5e3061e97a2c865b))))))))))
(br 147 (k 0 0 0x0) (br 41 (k 7 14 0x7b22aab136284f655d4c96a764b6860c2305528a9a61e0d682a7d4f1820c321a1c3d2f5e8ee8b25ea7aae4798a1d4c526e1e5b060d4e1e671fc439574b4bd1dd1626cb6172dd455562f4a151cf635b7ccb) (br 111 (k 5 9 0x1dc2748e2ea9e4544732a728b1729496c284ad3788b2b8be33936ab) (br 163 (k 0 0 0x0) (br 135 (k 6 10 0xb94662e7b0f677096a2e9be4cf75322e1d96c454c12e8954f74e276ca4050946535a796a8b14a8aaac8b8eecb) (br 63 (k 4 7 0x14f5fd071163bd5c2d5176f36ccb) (k 7 15 0xb78a11df1ea9a2e7b36c9b2ac2547712a47aac652d4ea55d8a8b31eaba5e83a2f9311530529c79b736d45bbafeb794d3069e4b49b83d8c45c27c791763cee5945d2d4c5275166d883abd374b14f5fd7741c1ee2e1ec4e1d85c9d5166dd2d5e0eeaf0fc5f23eae5b2a68ba9667))))))))))))
(br 109
(br 87
(br 73
(k 7 13 0x54c95152328a952ad17b1cd1e495024661a2972f2874f21b5728b0f2d87d254a28e643e525b289274343b15ca7a66a99ccde204734bb0426c6f25d82b1081435824c95acd03ec6582569128a856d352524f1521e97b04b62729927cad45491224cab9)
(br 137 (k 7 15 0x4751512745d2382a2a92a3ac12a44cac44ce6e2a4b1938b9494a997ca45a559b985ecbd3348eae1625c99a5ecbede4a523af8c150d2f3f460a9ab4d853d9b894dbd5b50d638bc042aaa8dfec633ab60fc9ee3c4c9626fab97f16357afa2f2108f3f4cbab92f54d214cd15b79234556f4cebe1968925d1548e4f0912997aa68aa4719) (br 57 (br 145 (k 3 4 0x53d2515599a6f2f) (br 169 (k 3 3 0x4cc99cdc929fb0f) (br 153 (k 5 8 0x8f65a4a569fb4d12f7e86732e525054f4dd1ec119715) (br 155 (k 0 0 0x0) (k 7 15 0xa0aba9c9fa84a8b2f25e8ac3c45d1997a1f7b61cc70cd232c12b65e3069e15b2f4f61f4b2df2b2debbabe3054d4557749ed65acfd87897a78adc5c5cd3d1e2b68ac9d4fbf84492e15eb68ac9d976321e514fd5ed0f97a5631eadc5d875dd7f22b6f57ccb1824492e4e6b68ac9ec793))))) (br 145 (k 7 13 0x16c671dc1bd96339824c85896cc758d1e3f8ccaba5e6593e3b95761d5356d3753d270adaba9f63199ac15b932e65b0b6a988eae4f53708d5b938a998e19d5ec67b27292a86c9a6c2b4569343715abfd54a5ab865d7d8f5fd375ed5b292aa94b5793852d5d43a790d4de5e43) (k 7 15 0x58d4d5dd4b28aa993a4558e1427b16c7f22d7357297371372e58263e4a7e98e65c5c94b264e99a2d9972f1962e446b2ccd17e9a31d0d65c4c9224d9172908154bf454a3c4780c2c48d26a527e84d8229c7f19c8f11e09b2c5a8ae6b52847a5252b046710cad32e2a12f379aca725e8b07e33a6c3048d454decb11ccc9f)))))
(br 99
(br 135 (k 5 10 0x485330c63d91eb592ec10a108d8f4b6a631a67253f4cb) (br 79 (k 6 10 0x12550d3726f132de50c473314254d33969339b9cca3a86a6c8c8aa4a65a5290d7ca4a5a2852d524cb898cb998afb3ecb4b6472712790a3229aa646553a5a8707) (br 175 (k 6 13 0x284771424a94a5f1274cd423b9fcb1a2a0b646529a5d0c2dc8ca617a8b9982d942b92f4b12642452958ab4c611aa0a84bd2c4ad39a3c0e6cb5c97a5a8b5929fa56a1c2d4fe56a6c93a6e9990aa7) (k 7 15 0xa638a0e4da8487214cb2c431a9c4e6464b523b18454c629d0d5315a4dc8eaea5884a3b3352c58e6650d3331a2757bf90955ca3aa6a1a9639e3eee16339405299b96352e2e247571cd1783a3c24f075092e51c6f1423ba2cfe41c7b107508ee7f2f4972f89e117435ec6095a9b9973316345cc645cd645c4c4b51d4ae8e7eb1e37a6e83a2e531334ae8e4e52b54e0e9b9cd1e274ad1fd376f))))
(br 135
(k 7 14 0x5e94a5696afd102c112d2049d14a5a982fd41a5e25eb0dcc5abf56339a5c2b4b1335339285494252962992b65e2a4a1294ad7e9829314a569622c67354c609621f9fa97a0d2e8f2e45494ac1ac6608c615b3356d5745c97a667307399ad6ada2eabe4c434984ea4cfe58da324d065a95b58d9349d372ee9ba5e8332652a4d2ecb)
(br 75
(br 165 (k 6 10 0x29e399bc5f06594a6e4e929434a29cf26514399032916b0d2744ed0ee72f126c98b154e0e1637397a86418c520d5350c9d5aa7c3a9624bf26a9853af448a4238ac5068f) (br 140 (k 0 0 0x0) (br 177 (k 4 7 0x32ede9f53c4ea1a246a9e3ccb47a2757) (k 7 15 0x8693a13b5b51c8631884c4db339cbd8f1fc588936096a44ce69f0c1978fe8360d2353c6592316dab0d77b0de8b21a4093b9321b730b58690db998c40a1a4ea4c91a0e5e50e9e304fe48ca9a8645a0c29cad2c4c71332d1f57))))
(br 147 (k 7 15 0x969cc4f19c294a16096a849fc2855a5896a17244927492141ed07b1cb4a108539a662b126b58dc399424293d8220e92932b9294a918250ac4b53fa7c33a9e274a93f884a6ab9214dd172a94fb2c97aae1268997c6f338fea7) (br 63 (k 4 6 0x50b04b532c65a86c9a7ca7) (br 171 (k 4 6 0x17a568c68f13347a9c93) (br 51 (k 3 6 0x11e5696a66a9ccb) (br 69 (k 6 15 0x14c5e94a56a3c62ade25e83dcd6354c2320c97a6f33969332d860932419fa89b1489508a9294ad42a7c0f86e5c94fb7a4ca7) (k 5 7 0x5f61c5486e27a3c8715a5896a265722b4b113d1e9f0b786ec147b269b))))))))))
(br 112
(br 96
(br 77
(k 7 14 0x3788bae673286832a69357d2c41d5f53d2357d8c48c6f24d2b22d5f571fc3f9074f88b27d5f3308952c8b478fe48c8b1cc6f57a5c1cd33578811cc8f4a526204afca676194735848f428a3a3d2996b7c4a6424a91d23d630f)
(br 73
(br 75 (k 5 10 0x2ae91a8edf2bd4f0f235a0a89ae493a1e6fca42e8f28115e73) (br 101 (k 4 8 0x26647af621b7c7349d0f) (k 7 15 0x1292db7c8f43c6fa1e831bc4cd931cdbe37cb63f91622c4a5be5b1ce961cc371067f22e4e9f48c2e92a5894f4ad0f48cd61beaba6691c344aa3235ae529379051acb7a4f1754c66255052c47a06f83a2c9f54c8e2048f12b292e46f2888ca0f5327d1741844ac51aaf)))
(br 101 (k 6 11 0x2a4a543c398fe2d8de99a1ea720ca98831ed53279438babc09ecea984316c7b278de97106a186b2547916c7f14e6613c9716d338987b49cc69f) (br 69 (k 7 12 0x81264852f4b92b43a8d6a518a7b1bc379331bcb6296921bcd252db25e90a9f09996c8308d4a4084495a8151ca55e90aa71025e90745d2b4bc40ab34320f533994a5f529296660ba35a04a52f4828d652a7d06af) (br 163 (k 0 0 0x0) (br 57 (k 5 11 0x113939be9f12a10a6cd646f2053e48a0c57a3c20e4e3f87b6fa66a713e27c6337caf54cf697) (br 87 (k 6 12 0x29495aa6b1a4f2327caba1e9b843e962757c4f258a18b69192c258ff1e11e52d2c3f0a5a5d0c5b58e2e54d3348d17bd883ac6a1c5c468f65893cde133256526f4dcb94343f6428292a812953e83) (br 79 (k 5 10 0x4b5be830df58d065b1ac6fc4c631fc41ae689c9d33) (k 6 15 0xa541a14bd032c3cdf17b13a5e4b4187e918df4be262984f2d86fade8358c97a9f2743cc61ecd637a5c2f559264a52043f2a67b1bd2e8f)))))))))
(br 101
(br 145
(k 6 14 0x58e8a4192f86a52af21c932ac6fa4ea3a5e47a5255e8c478fe424a1c8423579278f1636f95e13d295063fabe675304790d6316dbe3f98d67)
(br 131
(k 6 12 0x1630fe4f87f25ce657906b18972bda72712569a334714f51da64393f17093abda64393f2f2ce24e8cb7d4f55a5e25e52dec4f54d5e24d3f33)
(br 82
(k 6 10 0x464699be59d534b93eb929ca910f4bab425e43a14a9275be8795344d2eab04ac5c9f698a7b4d174dea6a18839984a8d677106a1c5c8654c66af)
(br 166
(br 61 (k 5 10 0x12f5690e37d5653d9c97a87a318c24e4e9ba8697a7d53) (br 54 (k 5 9 0xc894282a5aad13a4f942c50975593eb910989a7a97a42bd2a620d3eaf) (br 47 (k 4 6 0x4993ea3af4a993eb92a6af) (k 7 15 0x4fab4a710a4893a54ce6ab0eea993eaf1a6a1926d183792aad2acaf3b887278831bcd324d3ea9a5c2452649d0fb5ab2a38d324da317a579dc49a7c4f54d2e1910a3393a4bd0f4b95327d5e2708324d0a449a337887a5eee2b4af848d41d89e318ee4323a90a4e42a1224c13a4ec9d9c49edda315e9f13e4f15a7754d2e51))))
(br 173 (k 7 15 0xaf14e5d12c930bab586325893a5f0916502a38d349a2469952484955789c568ee4267a25e8ec257721512351562047b2ad5e4313d242894095350c9658d5350cd3d990fc790f49cd3ac87334d93b587f49a8e51105beb1e2595334eb249a8e5f15a55881579b4878ad2bcab3b8c99a6934f8d3279475bea697) (br 180 (br 61 (k 4 6 0x5ec3cd322e9baa6a18e6af) (br 54 (k 4 8 0x4b93a4fae4a13144c93eaf242bd) (br 47 (k 3 4 0x11743d4725e87a8e97) (k 7 15 0x6bd051524c942629bc314dfb968c57ddc90a145ec24abac62a4a7698938787320d5e972f6b1a1e998a929da654d1727d5e27093242894284fae491284c52bca7378bd2be12351725e8974cd5622e810cc3f15cab5790c285be3990a548a72a4bd1564fabd2e51)))) (k 3 5 0x7334c832cea7a4d0f)))))))
(br 98
(br 131 (k 6 12 0x2045724e99a72b9266ab29e4f9be54f424bd434f71e535452b6b22ac9b91c84515474f53b45d2fa5a662fb595864f0d143a59a163d239092393c745156115cab928ab2bd7319) (br 111 (br 145 (k 3 5 0x9720c8751c93) (br 173 (k 5 7 0x40a8e9f20c4f9629328650d5349abc5cd6154cf62095aa7) (br 166 (k 6 15 0x20c9b1595f54745a82baa1a9707924d2e4d89c418d425d264d90c5112e5397c96a7695a4e979ec90a1a89) (k 6 14 0x2bcb124c9b13babacea7a5ea392d43d292c74f4bd47b484fd0ca3d4d8344f962d7574bd47de94f4bf5e55d4f51d2f44f4243d2fc9896d5d4f2272f51f0a97)))) (k 6 11 0x11397a5c43d56509624fa244b9264dc8c5353d26c714b84b95f4d3dab691c944a52d4e521a6894a5d192894d3d91224e9f55c49abd0fada46ad)))
(br 94
(br 131 (k 6 12 0x52d3328b4133a32ada3eaaa568a4a24ad9e8b92064b2127a15f33a58a0d2d434cd2390a5f1924651d23a28814f6431d125a5a5e2b642fd) (br 126 (k 6 9 0x2bd6b24c3ca2697a429725e206428911d4a69697a43690cab6aaa44d2f50a034d25a614ba978f289a42a5) (k 7 14 0x5ad4d242a551d2314d24c81127773d8b92acbbb1e97a3c47a049351d2e91c94a6a5e34912c4af29ea1225f2194a5a1743920457a1e935dd4710c5112f2ea8e49a5d23929238cab424eaeb3a9e97ad649502a392b4bd2d4a494c2440c8495a5e7bb48569429324a2848184df56b24b47a6840a8f254bd294b42b5254990321ad82b4a1588c23593aab0ad908ee89a4c5696235a7a97abe462b54adf)))
(br 92
(br 145
(k 5 8 0xb14950a5a942df25ea79be972aeb190568d2ba2a5a99a4eaf)
(br 131
(k 7 13 0x15717c93a6623dbc5721c90a667f24e9990f4f242a7a4ea5a3c8ea4292a769788322e4e1fd269706f3990606697a05164bc5d3d847df5595ad621168ba33215d54b27695a4f0522eb149abc2bd06318b13992f54c8350c633d8972bd274cd269f133428734cd5e2bc8f499274cd62ab)
(br 82
(k 6 11 0x52d0f34c1272b2254e5593e13e8794c93d3d2efd27250a8625e5e9911624da63688f0c45b43c934b9334f887a5cfead0839692e55886a429742942df)
(br 166
(br 54 (k 5 10 0x9921c18cd31cd2ea390e41ac4439273d88f41a7c6c8852e89715cd93790225e8eab) (br 68 (k 5 9 0x37c7b1c49d1628523c4150a24d2a4ea64a3cbc82a5296ac2ad) (br 47 (k 3 5 0x24cacae649a5d47) (br 40 (k 3 6 0x1952efd4944eb7cad) (br 33 (k 4 7 0x2049315e59c6368d7b4bd6547) (k 7 15 0x8b2bcd315eab24e9f24e4fa4c2876f43d2f28edf23a94c94ca37d2f1749db086322cab24e9e62d75264af15e9356a5c49aa62793e24c939269f1272b3d82c4e9021bea7a5caf27ed627c4fa5d2624e8e1914e6995e4f92611e56ac46b29c9d24d2e271265595e698929944ed84559274f2b52e35))))))
(br 180 (k 6 8 0x17d564d124c96886a665e1aca72c49d6f90f23a9499494d8494a5f4f7ea5c87a961a52d11e4ba14af6f86fa9687bf6862b2a3cb49d20a42bf65e89) (br 68 (k 5 7 0xe689aac8724c5848552dfa5648151e5e5ac8151dbf5b) (br 173 (br 54 (k 4 7 0x116af27c51c8132ae618cd356a9e97) (br 47 (k 4 7 0x3da5e4c9be6525e6fdccd1) (br 40 (k 4 6 0xaf7e9ed2512e57ab4558f6df) (k 7 15 0x7318c40a9e8334c9315a689be1fa651347d434ad3450215ead344ba2874b37d131a283258d1499ec5686513e57ab64a5ccd153c68a9f7758457965fa1a27b6f89c205064986f994a993e479bf7320a86ab4d13d8d42c55e558878fe6f9957328ead53d2e43)))) (k 4 8 0x5148713258d6431dac319a66f51c53a0493))))))))
(k 6 12 0x27ca51194094b0729c535775a4f6918df5289f2ae0e0f61eeb65285aaac9d4a646df11f2f246ad1564855752d2734e3a2bcab34e1a2ae0b0758b4497))))))
(br 94
(br 128
(br 126 (k 6 11 0x16f22f4f10f27d4f94a6696a4a872669d95e4d58f304a5a7a2e5564f21093cb983c28af27d332acddada93b99434ce9f2f266174932965a9092f5de6b13) (br 96 (k 6 11 0x9b90f63ad65d0a99ad134151e53c9b9b9134158ea524e97c8c9993d4953348e4f470a59490f4799a93) (br 146 (k 6 10 0xa0e1496d853d12fb08b1335369e9092e4d9289611dd3d2fd3410249a3cf642da44a71e27d274982ea4e8fbe90f2bc9f4bd2756e6a27d274be8e9726723) (br 77 (k 0 0 0x0) (br 101 (k 6 15 0x22ec72be5cac2b58e72711ed363c9718e6992f6f22e4f24e99d3c24282b4ca548e4e4ba7c9395b3994d99cbca6aaeb58b9a664f9796b24d9b0f) (k 6 12 0x878b643d2643a5c9f2bc4b93e12e6327d1e8b21e4baac7108f1cc8ba588bab812f5b899268f64cdd48e4e24c8f879ec5ca6e21eab16ca727caf1cc8b24d1e85))))))
(br 132
(br 126
(k 6 14 0x57d84ad2c256e924858a9293556949494c52b75e485274af42971262e8ad40e4c584ad409438526c485724ca92629374d52b4bd2150da45098a4855ba48a12070a28481b4a24b6889616934d)
(br 111
(br 145 (k 6 12 0x18758c53e6aa0a56a1d5cabdfca2a537725295d7d27125558f68299b4705898c795592b5c9515c5215068b2f) (br 138 (k 4 8 0xa3c9d4346535495291a72b) (br 110 (k 5 7 0x141beb428123a93a576b23a264a994a4c95a4f47) (br 166 (k 5 9 0x24aa12c2b9a9eb928e36ab44f5454bd4949ad640a8e89) (br 173 (k 5 8 0x10f51d254a40bd2640a6aa39ec18f2743e7a9488190a8a89) (br 194 (k 2 2 0x12512769) (k 7 15 0x11d4ad2923a92a52b3a268798f59e5e4bd25a388150ca1a4c95dac97cd497a3b47b492b53d2f25e95a4b47e5921475254a49aa8294a4b69de9214a5254bd134af5e4954744ca7a8f2bd0a5ca192f54d2b50ed393)))))))
(br 101 (k 6 12 0x11e4fb0ec9adeb1a5ca7a5e7308f4d5153993f330be4793524d3ed30a72751e4d53ec71412e8f224d35909192259b0f) (br 86 (k 6 14 0x16d6157915f3d15e87d0c605215ce9b6115e24cafa6a1f570d9a69ba43d2e8aa4663cd94853e4855f2509eb96d7a5c6a56f7a52c9ad6cdac9b0a4496d0d4691b489a689321c9f29cab6ea472f) (br 76 (br 161 (k 4 6 0x9ac3d3751c9aa8e99cbd23) (br 166 (k 4 6 0x1474d5230b2a4972246b1509b325) (k 6 15 0x43caf26b5b5a4dd48c24c6368c8360d1327d2e24cf612f6b1267bc9849a5f0a24d6b51d35ad8a727d476e93349e472f))) (k 7 13 0x93185a4ada9ed3455b749748c6e92e8aa4612f3524c3191a499368148d1e11f1548c9213e24d1edd11f1548ca6484b14d4909628f2e86e92e8aa468f33c941f89e2f95e4fa462053524d230ba25a6a4092691c94c2876b79274d26e97d0d1e7b))))))
(br 108
(br 126 (k 4 8 0x5bd4f25292a5a8724a792532f2ca9ac4d05) (br 130 (k 4 10 0xdd464215415caaa6ea330725f432646e912c1) (br 138 (k 5 7 0x89a3c58a2650579a6a4aad0a5908f258a26c10b121d1e2b8af5c98f07) (br 140 (k 5 8 0x12f47a5ca548cad125908d689a5ec11414969652c859094b4b65f07) (k 7 13 0x1672c37d1bab496b510abd2d674be4e3061e91d04c792f63c97a9523568ad4c84ea4c56972a51728118f23838dd608569377d63c27d9dbe8b92669a9392c84247435355a4c887b7490ac2a4d356956d2392cd415f41a5ace97ad259d2fb09674bd23a8a265245c95647a4c5ca95234d6432d143315755852f5693260937162a598297c3e4b29)))))
(br 140
(br 96 (k 6 11 0x16b51d2329e8ba5e73097256dfa2a668aa1e24283a66af53d0fa9a04455334095737d33a38974ccaf52945918af37d2687a3c48e8a3ca66a7a5e8ba1f2922641457c4d4e1bf4741cd6c7) (br 76 (k 7 13 0x8510250a42df2c294a772f10248897cd4939094b48545416d2970976fb12bfad656a4ba112e25ed79328a99e144a65e56a943366a9ea4a26b4b0df9aa7aa4d0d2f90857a4d47296662e4c796c1c2f69593f456fa52639574be6723) (br 84 (k 5 9 0x2c2df32c8524a6595a9719a9ea8aa5a5b070cd839971522b2320e25d96a5) (br 72 (k 5 8 0x4550725c9318f2329464d414b8df32e2a4d56b174932060e31e46b9) (k 7 13 0x395c4294834114425ca50e6c223c49c1ca0c55239295aa114192892c495a5907590aa2188a26289198b252b542691965689d23d252b54224c6b8394a31e467122a918e290852d848a9c491c94ad509e44995a4b94e52865d8483a462e62b2510e829c4ad50a04454a548c6595b5138951247716864212e5d1c50212f295963d91e6f86b612b54289)))))
(br 144 (br 96 (k 6 12 0xdd352a2cf4ad1a15f51ea28ad94a4cb08e2bc87d33512348f256a4a2253281292224b1638dd50e53231423895aa5) (br 88 (k 7 13 0x92a7a8ae7c9b2d42b5075c9564e91e41cdfd0883ae489be848b7c44d22ad94a4c495072b572248df2148f2b456e84f22b51237cad94a0437d250da99a2aad1be639a7075c869c1cad4490731c4da3d3294cd449b369689731e0e31eae156dfa195a4cd272765f23) (br 76 (k 6 11 0x2254d41ccb1749348c398c650c43a04a5458af43d269729e1ec93296c283a0c1f66a45f1e25cba25d2652b4c898a711e93c797923cfd44e6a528b931e46a1) (br 92 (br 145 (k 4 11 0x558f66593edf58d274cc732bc4395e568e6c7) (k 7 14 0x2d26ee7c9da968b8a71d50722686106a714e97286fa14353df78a25ca122ea7d988f25ca7d0a04adad244a2a6e9278392532c6e92ead10f07be9332845321c3919729eb823efa92a0483a9f711bb29e2899ab4fd15f0732f6641c4fbf4cbd0a4ca69775a4dd978c7535694559653cad6f97968569535fa2b64a24c755b49d3146992e63b74b8d852583cd44ba9e34e5e4ccc74fa1e2247525dbea5)) (k 6 13 0x9d48ca509f23d265694a919e40f252a26490d6c27e95a628492b5ba2b4fdbca242748f0f243afb411448949a4749))))) (k 7 14 0xdf4f5755854328a99a472525eb494afd4541bb818a84aec6a99a649c3d339288aa46ad2252237c998eac428a8eaa4991f64a4bccd415426e8589e55a3f444e3a82a5edd2c2224653760b3d12691c96521fa992b48eaa4b0b0a91a4b29a89253f4498ba9194b29a4b046fa86658ad5852b92852b7ccb8e8cb829694b4794bd05295fab9))))))
(br 88
(br 96
(br 73 (k 7 12 0x5251390a5adf52d3315e29caf6f8fe15a9f18d5345d2b3990f1dca49ca2a82882d847990871224952b53d4949292aaf949b2811be3f95e4fa3c4f94e3f89f5ed170766f2ae5b23a529228d2655e25f4b29e40d5c3193e95c9d2f0d) (br 77 (k 6 12 0x12743c974dd0d23c9394b4b9296fa1f2d21e6f96c96a1a40d5c37c431fc97348b69ba1b3b0a1a0d3348e5212537a47294dce64a52141446c9502257578687347abc6e95a23c814a64a82894cb61ad9) (br 57 (k 6 10 0x6918e5b05b1a65a971be93a9c639be8511eaf13e4b95ed91336c8a941c8d225135786f4794e2274b58c4fc9d2e83) (k 7 15 0x44d2f18e94b7d0f09712edf43c7f0fc5b968b54345344db28f096d8d8e3f9be15a960c6c737cb62b43b082652050a50d139d9b29f080a3e462248f89abc1be5b31a9c4f91e27a54d1744ca50712937a4641d4b0d1221a4cd44a0e8107ba988141c9e8ba3d5e14a91c3493ca45796314cb6ab9b28105b214d931a3d2e25c37a3c6ca061e83))))
(br 131
(br 108 (k 6 14 0x11e4cabc23c838b91a4fa4c2e64e47926ab9fc318e62bd26970929bede97a9e3b94753cfe1ec995790e4bc7f2bd4f4bb4cb525a92a2e9591731b06a9a46a192b5fd331fd5f69b1c9b) (br 104 (k 7 14 0x13e5293a428ba47abc3f9be4cd2b13b95e3c9f45c8357a4c2df4354d23578a598aaf49823ca1908da5aabce63f9ec2549323c7b57824d5e5699a3cc8515415beab12d4fa76112479cd235786913e56a84772bd56c716f53d2f37d3322eaf1dd2626b4b51d2f3d94f51d333f88526506438731ed8ed3) (br 160 (k 6 12 0xab2bc418e64294b4cd26242998fe7320d6b5792164c90c9d574cd56b9055d2696943212bd72d311e3b95e2555669b1ca9) (k 7 15 0x1a657d5c4f95e7f1be39956579b450e5a4295e69b1d3325a2855e55848b7d27106399569727c918961359723ce699906af5c92726cab01b9ef2ec0aaaaf6296a0c6a196391a672d246a5896398d699abca16383d932af4b48715ec769823d72af2ae971fcdf12f4b4af5cb4d272112e57956508df52d2731caf13e9995e9315e99a0c938e69995eab5c849c84af5acc7698d35a93749))))
(br 111
(br 73 (k 6 9 0x2056f42450aac9d22a1fca914a9d4f89f266a7d4d5e112b389c3b18d56d11024e94994b4c87a6696a8e113213456f408975252d13b4953e1dabe52c5) (br 105 (k 6 11 0x8956d150eea99eca50da54c1ed72a9d5e4248a5c429423b9fc42942870894ed2d526524ea7c5c843ae4e694aa64f8c6a7) (br 77 (k 5 7 0x812ac9d4243d94a2562ad12d457921345024ecaf4b652c5) (br 57 (k 6 14 0x2847b0a15594e2309f23ca725e924d1563f04eaad438f0a7212809724eaad437316c484cd55a0268a1422aab1fc8f27da280a42948ab938b94a65f2d10a998926899a5a9273dabc77) (br 53 (k 4 5 0x2c66317294c8c4295e2bc854a646ab) (br 45 (k 4 10 0x652048f056eae93cb49f639574bd2e57a5323) (k 7 15 0x428431e4915c99a22453689bca70be5790a29a5c579a25aa3c998a121646870578f254a24912144894cde5385090a94c8d0e230ccab90957e56a38157a4a7a97cb60ad112e4f876ac98f091535deae93abe15855d5f57214a6462755f1dd671fc8723ca72c69f899ec20294d8c130fc4787e434ce5a10d339d85047b23d2d4057266aad0a27cee63)))))))
(br 86 (br 99 (k 6 11 0x2df570fd432869f5fca1c3c435b2b0a72286d954d23928ee43d0a18d23ab8a987e8798e767b0d921490a853b25284c953e53a1ed3) (k 7 15 0x242974cc7f2130f06323d2f24d2e39927a587308c3312e9387a6625c9d1fd3b24d334f89791e4fa5d3343d56b914f4b93e99a1ec50fe87b443dabe3b95b3747e55e9e879471bcabd3d2e0c69598a2f63b17a5e5e0f69794ad14f8932154ed3)) (br 146 (br 71 (k 4 8 0x1dc5318d5348c8a9ba2ae56b915e96ad49b) (k 7 15 0x12752e5e3f8938793e57a5c63c8cdd08324cd3314c74b86ca1a9731eee0b92acd34b98e651dd3dad8b931e2a31e468526c34c83454ddb092f334d3959367115e26a49a5d8951cd9a692d33539b48579b35951d3524eb66ea4631463c843b98b09364174734e523328a648c6395ae50a7b)) (k 7 15 0x734ccaf43c1ec935793ed108948d3320d5e4fad4559262bcd91fcb534c364e6319a6c73d866abcb534c3d9a6c7448a3ab76f63caf53c8f4b8127135ac8f5cc75351a72d4a45c92a9ec16d24dd5713eaf25cc791849e4c3696a6c9cc432464f1274b126539b25a99b3310699c3c21e7348d3324d725aabc24d5ed104bae529909bad3978c74cd23117a5a1e99cbe8699))))))
(br 85
(br 99
(br 111 (k 5 8 0xa790a852923292a1ea3a4f010d6508639d8892865ad11235092743d9709) (br 131 (k 5 10 0x9099a4aa0a2b29194b21af87e5793ea11234cd5e4cd3e4e54150c9f4eebed1) (br 86 (k 6 10 0x29ab2a826ea646c94ea54a4235b2366128c9a29f1024a4a5414de252829bc5f6f15b454e614ea523535a1a670f) (k 7 15 0xc6a55367237450a929d90a6cce6be1430fc7b448ae3093b395797f2467b50d3e87a643ca4266833438b1d5d7b4cc733783318c6f29c870f9371f8cd13252a0a8ba52225439b9bede55d372792324689d5d5f45d37579094643592ad94f825c861991539d0c8acce1ecb16a6288795ea52d4c58082bd4b21425420a139a5487415136c829a86338f74d56da2fd))))
(br 98
(br 135
(k 5 9 0x614bd326589ea651d7e95a9729a429fa56a2515)
(br 87 (k 5 8 0x2a444d0248501948a18e91acb181556426891b0708925e5244e3afd) (br 75 (k 5 10 0x9348d8344c91a27572af7b25e27b068988154d4344eaf6f53c9f2af63) (br 57 (br 177 (k 3 5 0x7e95a65c9d4f) (br 69 (k 4 6 0x1ba8adcc8344c6ea2a27e0f33) (br 183 (k 4 8 0xcb6ea2a83dcc8344c27a5e264ad4553f33) (br 189 (k 4 4 0x41d4f4bc7e8fd97a0e9f) (k 6 15 0x4bcfd6ea468aa0f7328fc36cc9313f134ac278be41d3e24683d9c631fa56a0e9f97ccc26649a476763d2b97891a2645507b9ab72715b9393d3f9313f87))))) (k 5 9 0x1bd356ea2a83ccc2fab63da2a8ba0d130fd89906224dd4544fc1e664cec64cc2f13d4f4beae8b)))))
(br 102
(k 6 11 0x25d0f272af09957c9429d194050a9694225723454972955edf09568952508855cc1c19482ae4a18c84ea8449ae6422549d2a4a18486ea4741152a541602cb133142df43d3237e0a29d4aad)
(br 104
(k 6 12 0x22ca943c4587e48b7c27c8f19c8b43d0196a7622c7343cee6cad4978f68a8734e48f1ee0e13544a651d4148f1ed077e8891d46b2052f6f84494adf20a4ac1c83bf56aaf)
(br 77 (k 0 0 0x0) (br 90 (k 6 11 0x2944e53292889255be10282a25fa83abc174a5908ea289026924a56b640a6cce5e4f3992e49cb1d4da30ec84a02d19dd7b45d5e113012a5196f9434ce1ecb) (br 87 (k 7 15 0x992248d244952529ca1241d239792380a262452aa9113255b2a11064cd93a988354c23bda2ea503f50335504751967eca415c76423f46ca52950972044c90a95448ae6c8ea4f0811d4d9909741bf2155cfd1c9526bac81ad323aa529aa667320c4291e83a4c55e5723978cb4940de89586b2c792691a6497a6f35475198988aa46cb4bc4492efd08f49a92a08ea8cc1e0ab9) (br 92 (br 111 (k 6 11 0x4b41a52f3b089524d28b2441aca7408633f4954c818cfd23c84a94663a29c8752a144a90e488e63c9521ad2ecb14ea1) (k 7 15 0x21450c4c8324c50c6348eae0a3a268649d5d13b789322c2b09949dee5e24d5348e9e4f865a9f57b1a5c1976344e9a6ea2a4bc9f83a467329e9793e0f24aa3c40ab40cd2642a65162544715c8712a3ca3c8622cdd4549f330ad2544bcbd211c839ab49715865a4b214bcaa4bd530f)) (br 111 (k 5 10 0x4a52123a9489e3cace9792aa909184942ad0c650952a5) (br 75 (k 4 8 0x326a994d7b10c931cc1cca5a19270f) (k 6 15 0x8997c8f029dbb2f0fd4f45507b9b6625edd4562613c27cbe667358d5728699895548a9399434cd152a49f0f)))))))))))
(br 92 (k 7 13 0x5ec24d2e65e4c23d4f4b90c23c9f4b96c65d8c50d13378be55c8347ac64f94e8b14f3791e9788354c50a4d134f94e44e4f4b07f204d26c90a1fc5f23c1111f4114423cb2710fed14989723d962148153b4c428d92151605f3dd8cc63599623256a1a8f27ccb898fd0fe4bc1ccb6989f63e46c7) (br 96 (k 7 13 0xcb26d6310c8b09b458562d8874b15a3d9962528094f0d23d0616c6b32c8327e264ae460b70d23d26af0af35926538fe1bc6c98d1e40a5c80a724c9215043f94f398692d4eccb94902df19622c9b32d7b1424d99763318d913e9b918479be4b27c37d16631ae26c7) (br 86 (k 2 3 0xa14a4d1) (k 6 15 0x20224f1320d2312ad926447a8596499a643537688d320f2363abc9b04b98e57b2e028c9b2699a2b5)))))))))))
  · exact (br 128
(br 76
(br 107 (k 7 15 0x2c4589726091a2e4c19da14b504fad6766091e619dc2e4bb9f9123789d0f53d1f50d52871a6a46cb06551923295764fca548d6a609623f573031822e4c17e8c13e91aa10b0cd67e36912919822251b3069a829279e94d48cbba09354fd2330505506f24fcc18c972bd) (br 99 (k 6 14 0x36d4328c8290e4a9632728a4fcc19ca9a17a6c8a550cfe6a27eb793ab59fb3d535570fe4793f39918d92f66e1239a9a739305058fc4ca2ada89a9e349fa8a9156c97ac3) (br 79 (k 6 10 0x4b946b9384515364357225dc2bb23e455022a29cd345f1729727a93c566a49d3b44e46c3089aecb12f4b59f986a6a2ad3) (br 83 (k 6 15 0x23e82b0cdb0bd0ee6c997456194b2b50f21ed32acb12f4cb9d8a2aec5f1ee274d1a655942869965e91325d773f1b65097221c954fd76a50a5a1f3b2948f619765e9625c8d32c64f150a541586c1) (k 6 12 0x32cab36cb10ad7091f40d7222d4a49c52942e120ab9658cb519561461bd6282ae491385a6274cb1c4830a3275a28923c518bb1fd4743a0ab9618c16da5c9b)))))
(br 140
(br 96
(k 6 10 0x28abeb34fd2f493a3e97a8a928cd9c98f414719ee8489a762849f294e22293d685055971e51482aca46ce525b195152d4511b391727e97b65dc9448f9729c9270cd939c67b89)
(br 145
(k 7 13 0xbb15589b1c5a64a415559e95f9aa833f2aa9aaa6335134ed6d9cd5c334b99fd4428d4151d39618bf36e7628cdb6b9c26695153d3b9ec0c9d9394fd3d4ee26fd13953d3b4fd43aaaea4ed4f50d75b2a822faaaada5ea829d27eafeec9f96c2f58e4be3e7a5d6a327)
(br 159
(k 7 15 0x3da4e8798c8fa767344d032c62d93a16c9d36aeaa312e518a3538a35f8e144ccd5e9135a98f5cb2c43ca340d7eab15a12edb8db47147975fa1e334cb2d4ad538ad2f4cb4fb4c49d938999ac714ab989b2accd2fe762d4ab2e59628cd126ccb334bf819254bd355eb5cc792564ccdb5a6a52aec638d75f9135e8ad388f2409b229cd72fd72db)
(br 173
(br 154 (k 4 6 0x17f6344c9f206ab8bf44d8e5dd154b) (br 143 (k 0 0 0x0) (br 151 (k 3 4 0x49d4b36c5b9b70f) (br 147 (k 5 15 0x5156b55d65585255555114a42ac2a8d3d4b18689a07474eda558ca2a1f43) (k 3 5 0xa2b34c32969eb853b)))))
(br 180 (br 82 (k 5 11 0x6145398f455b5754f6fa5b555ca8bcbf55528b3db2ce427745216cb2b) (br 61 (k 4 10 0x7e93a5699a4badb392733d4ec9d9c32b) (br 54 (k 3 7 0x139545454ed714bd25) (k 7 15 0x952d5fa56a7a668fd2b4cdb193b3921f2f28b250ab619a127692d14835c8a15159a296428df3970a5c3f49d3356d9c8899ea764ecd79290f9790c58c9d0aeba9066da5e72514cd35e4a43e5e510575d48336c7e93a9e99a899c94592a5e5f)))) (br 187 (br 68 (k 5 11 0x8fdf46f23e53cd4db28695a7697ae2b0945aaa6a81a3ea5) (k 6 15 0xb91b253ade8fa046f23e53a1f3536c4d52f28ac1c9db125f81184d6604793853a36cc76c881cd52f49cae3672e35ede49cc753a3ea5)) (br 158 (k 4 6 0x1575d56b2df394ec93a732f) (k 6 15 0x47e8a5546ca74509c2cd9ca5f7d27297e557119a97d05612e2b0a5f9d5d4586836d1b2282a3b1eb189ad6ce6daced94aba4ea2aa6a5a3e95a7697ae2fd))))))))
(br 108
(br 99 (k 5 8 0x685350c691d0469a46a1c9c9aa62a7a4ea527282a1aa293f9a9274d6631312a6d94689a0ac3) (br 95 (br 97 (k 6 12 0x12e4c53e91a74952e47f12e25c814e97a5c9225a5fa89a9c3fa3681aac9aa4634c7f384fdd08bdbaa8c263353848d49d2e4f946b5) (br 112 (k 6 11 0x2848b2ec4c4f6659767316b46c7b9fad251e62d32faa3aeaafd4c98a731313f46cb53d9165dc8c2464c743632b93e226574ecb61d4bd27eeaa3) (k 7 13 0x69535a15048f48c26287177632d640e4ce628f311773f455a625cc181a4727087b6889305239ea8a26b454fd39988ad28cd2247354150d5153148c4c18d5abe8baaea9a5e94d21aa6d7cfe1fea22d4a10aea6a8da61576306339a26819a68793945435fab9))) (br 79 (k 5 10 0x12752d1b0e1208a64d512b90a370a4e384fd49d72146a52e58653956cb18614c82a257265aecd3) (k 7 14 0x30c21d3149d765596a6d8ad28cab24ebb2d5964a98230cb51872f41415d8641a8c82aac70872a69facb05720d46d35c8b936cc12d542971315c931306264c4977093d25489d9c8b529693051511f4ba9a8aa04a5a3e7ea27474d41767a4aa26a561851ab42354ab510eab30d9611232a56b9274cb2b498ad44ba628ab0da6294448ca95ae4ab2b4cb2f5b6a7))))
(br 92
(br 109
(k 6 13 0x8194d434fe878a2a068aa6c95284ad69afd430c38793b33545819a6b726a28d6e40cfed710a3f9165097aa7)
(br 175
(br 101 (k 4 6 0x9121eab2b475057225169f15abb) (k 7 15 0x5057e6b96e699fc0f429385415f9a66b9b4fd15b5f96e24652afd76699af030da7e8bf34d1543cd7819a469976226bf43e062fcb734d5c46d035f96e619a6bd11b2364daae45a4e7f40d7e5b88b29c9b2dda6a109f29d765b9152dda71f))
(br 65
(k 6 15 0x4fc0c85284bd09f28c51a1dc2318a37eb2cb78feab142a720665add2b26c3f9155b90e878b7214a153b4c34d7a89b0c32c8730d2e2154ebb)
(br 54
(br 101 (k 6 10 0x1762ecc618cbd44cd466b1e25d0f27086a94894b8895690a51b849aad2aaaa24e69aa2a1afd1464396ad3) (br 105 (k 5 12 0x1ec8195d6f1773f13651c7c5f19c5e90a6f1fc215364a9225a9468743ca7) (br 93 (k 5 11 0x3d0a453d046513f9aaa2709fb1f052afd8328d674beda24ebf569fa2fd9b03) (br 107 (k 4 6 0x2ca850a3b69fa66c0cbd) (k 6 15 0x448fe970439169b244972950a23666a6c8b818ad5e839cfd038f8bd1c2752247f0fd8fa765ed3546bf17928d37818a35ea7c3f5134297aa71034297aab)))))
(br 197
(br 32 (k 6 11 0x2dcd716e5d9a71f0d32ed5a269fa66c0c398874d91e34d4e5596e6b9768514a4f9763ab2c9aa0a9295734e82bd) (k 7 12 0x34ccb16e589a76f17e4f96e559975b1a71f17e3791e6b93ebb16744d2f3353781a3e35d0a7f0bf44d532ecb734d0aa710343d7e40d2365853a5c671cc7f43d8619b0332d7619c6f2ec5f9fc8b0ba8743ca76995cb7a3ead96226cab27cb735cfe23cd727d761a6855389b30ccb2ec5d90e3fa1e53b4cae15))
(br 43 (br 230 (br 208 (k 6 15 0x2f69aa8d3639a06878fe7e90f70afc8197ad70cd81aec70a4e49d0d7eb2c2052eb7a7e2f8ce379163f8bf13c5f1fd0e8794ed3) (k 6 13 0x2f5030633f4e1518a3398fe87a06bf17ac3206879c27ea4ecb2ec3d86f4fd2e5d9163f90e8794ed3)) (br 208 (br 105 (k 4 10 0x7b27e972ec671bc8b1fc5f8fe8743ca7) (k 6 15 0xbd09aa6cfd38546398b1a26873fa1e3f606bf17a8798693a9cab142336065eb5c7e8cd81aec515c293927435facb)) (br 105 (k 5 12 0x1eca3ade9fa5c67122939bcbb22c7f17e8743ca7) (k 6 15 0x15685284bd40c17b6318ce13f45e9fb4d5185ea8ce621d1f55cfe878ab81afc8fa065eb0ca6903708c648d0d7ea4ecb12e6094a65a06bb)))) (k 6 9 0x1393f4519a75716e268ba272d32dd9a4e5457ec7c34cb756ada7e91566c0c48d15294d63a94d44b2c92a2a82a82bd)))))))
(br 68
(br 156
(br 107 (k 6 12 0xcd5754d3f428d7e4188d27d825a956588db24f5fb9a84a5a7e93ceca29899ea9a7ec0c3f56a6693acb) (br 99 (k 5 10 0x1311faa52a2cd0814d8fa2ad4a66906a116256860c4d27294cd509a4348fa5289b66a14939a6cb) (k 7 15 0x4bcb1254ab3041a45589a8a21abfa4a9b989632764e2eca35295128ad349d9a34d1b49d86bf156609866d8c327645a4e7b4bc6693652a8d1b5f9fc658b58f942588abb3232a2b0346c3d996d35fa1c6191349c87146cd24ec32957e8f069a769390e9b5f9766d8fa65869a4eb13044690ebf10e42aeccb668691a71f1a30332d86972622ed362ed4a3e8cb47d869f)))
(br 204 (k 6 11 0x48c48cdb49702de99b3d20b15115c0923352e25d67a828cea6a9ec9eaa49ea28da2b311139e93b21aaa9c2aec3d1b98a8a4ee4b69) (br 212 (k 7 13 0x1746f2064e95a473d4354d24e9dc942d46548850e0551348a336cfb3516abaaa24d5435464e8da2b3114555d034ed362773149489a774d24b6322a9da193b44ccaa0b316986bae36b204caaca5091e82b6d23a893d545457e827cbf8d9fb3d54505435c369) (br 220 (k 7 13 0x56d23939818da573d256b08654167b1513d70a4e9dc945d45ae05bd4888ae04d25d4db3ecd4aaa9a27acaacaaaa6b3fa8a4e8d9658acc4384c33352b44c65d1491cee7a50d512cb3d4151b0db65d166214ac7cc62a55c70a861a25f314ee4b69) (br 180 (k 7 15 0xd350a065e94543e5e4be761872f8d870cfd513f51b91a573d2be5ceea87a5ea1975556c6ae943ab8cd4149fb5b3da893d5555d8d963274cba2cc4988a9cc712a6a762bb314f6861866dcc54d6993b4acd6a7b31a8c548aa9a3850a1a7315454d44ce150c3432d7da299519771988db50e7725) (br 152 (br 138 (k 3 5 0x5e91b9119505) (k 6 15 0xb78ca6596b755549e850d953543465414b5baaaa92cfc4f50dc0a1f57286b7a1a87aa7512caafaaa4f56515a5ae44b2c145eb5b5535b35ba8d6a1b5fa8c9cb5955919031b)) (k 7 13 0x8128f3f2d6c5902afd6c38b064e1425aafb814ee4695cf466a560af3f46dc231ebeaef5f6858b938bf9dc945f46523525939ae4f565545719dc5454430eaa329425ae0489987bd4897513a468b150e04d22278b684c0dd489b6cfb35)))))))
(br 156
(br 96
(br 52 (k 3 4 0x9b16e3aa8450a76d7) (br 60 (k 4 7 0x10d534612bea1a4e510755b93693b4ba119ab1) (br 20 (k 3 4 0x11a508e589) (k 6 15 0x1d2fa5a8caacabeb349d90b0d2a34d206bb18772390cd5b903214a14d8a140e4fa109ecc43a91a36d42cd1ce244d94a66ac4818b58f82430ccd5babea893640e4e19))))
(br 104
(k 6 12 0x7f2b4b531cbb1d45a984b10ad4f6461d67e5b545a6a2a79145384f22914a5896a55996295865d98e5b9643d8da30cd74f4e191945a6a2a49)
(br 112
(k 7 15 0x50d2f4dc2d502508c22847d254f21e452146bf29cb2a520a32d1f248d71ae5b8be49508c223e3092452142cd57450cf4b23435d4f4d3314d407f3d9cd1354d2746cd328d7e2c4a76b8a55d9973f19627b034eccb6b8284fe6b8bd7f23)
(br 88
(k 6 12 0xdb34ca1850a3ebf2d4bb4dcc45da6291891a06bf2ed4b270b549c8b52d035f9a65d91f21ca563c4c47cb74d91e638d331d421fd2f53b344f56d57428d3693b345ba75425355d81a76d7)
(br 60 (k 6 14 0x2be6dafc52b1c699962958ead1ae93adcb50bf34a8a4a85f89a4aa759a1769b1ac77276d732c830d4869fa95528a5508a7b0d1349ca514b453355a142a55156a81) (br 52 (k 6 10 0x5fa74950521462c92abf46ad21ea943291a5bab40feab63996699ae2942f92e5295c6694b5f2464b9ae52b6d7e27693a6ca535d6ea1) (br 44 (br 48 (k 3 4 0x8d5296a81) (br 80 (br 90 (k 0 0 0x0) (k 5 15 0x19aa2853b354f5152735ebe1ac2a28a7b1d6ea35db6bf294831aea294a66996ab1369194ab7)) (k 4 7 0xa70b722d7653a943b8cd2950a26a744e94eb5))) (br 48 (k 4 6 0x1f46b86b2554a390734107281) (k 7 15 0x28a3ea54268faa519aad2d41b6528aabaafcb52dcfe05516cfebf2d4ae538eaa10cd135032152a2ecbf20ca70be8d5295a5a90414e411f495528a5668cd5685b5a82957e9b9565b96a7f1ac75509442144d0d47d4e8bb29d2a1b55a5a8428fa2a99b3f17e5b96a334d7288bf2acb52dcbf310bf1f4ad2dcfe668d72326266c554249)))))))))
(br 83
(k 0 0 0x0)
(br 60
(br 204 (k 5 9 0x2b7254ad3526aa526b233051511b9ea0a86aaa4ae8a8aa4b69) (br 212 (k 6 12 0x50469a82b0c555d256c29834521e8a850a968b3526a51515a0c9421b2f4dd2b48e828293b4ae2a302bba27374ac91cee7a40ccb4ed2ba286ba8b035cd3b32e4b69) (br 220 (k 6 13 0x1952774d385611ae636c69dd048da56284e1929834541492c349d9aeb189dd364ab0c544fe8a52e76899c33512f4ad239eac24ed13a691baaa0a4dd2ba2a1a4ed615062a35ccb514c34ee4b69) (br 228 (k 6 11 0x38492a9aba9fb41283454150d4549d90647891659a256cd47093d48d1528b258192b496e648d154959624741554a5cf5154967769) (br 180 (br 146 (k 4 6 0x50996cd197452065ba8665b5d3b) (br 138 (k 3 3 0x4ad3b27741) (k 6 15 0xcd12bb6acafd2466066e95a76d692f4dd3b48e82b8cf5612e24ee835d25eb3a9646d234ad3b9ed349ba775541440c2ee07414ee6e95d14b88cb35e82aaa9b0d))) (k 7 12 0x196d74ece124a4dd2335e9a4ed4b43f1a48d3f4dcd77ed047091a5c6aa143254dd2b4ee834506d1ee26619c213b6d2849fab5555293f91cd460a470528265a7692c3435d3ba6850b3491296824ee6b15))))))
(k 7 14 0xa8a76709fab59454fe5e8d8c71c33f1c31b918e195cf4508ea9d93d5756f4de1e5d93d43ea25956d5753d8d9055968b310b75454d5090a658eb0d26eae93746e7a9592b9d8c335c9132ca198c54284b158d9abb9361565baf4a132daea29439d8db4bdb95c66325)))))))))
(br 140
(br 108
(br 97 (br 95 (k 6 14 0x15140d4716940ae227473b0851208e2309c28915f44b16ba9b75b146479565a9ec96a72a3a6a5f5474d4ae5a57d4d5471589fc5aea2d4bd23db6971b62d4b95166b3127e81a4f23) (k 7 14 0x559069f1513f50d4b482414ae41a5ca5a0a8990544c51e4e709355952f89a6241d091a1c2893044491a8127ea0982c94c498cd4a5af8384bb3d21d13415063f5394bc60b249e91228a6260a9535ba83f83e17cfc415399f97c4f0ff5f10a4b946a5a3c93a972f2971f6da9c4bd4b5ecbda86a3a3f3f40d274b8978786d94a971cd0f28d4ecb)) (br 112 (br 101 (k 5 9 0xa12349f28c40d164ea46518a54bab427ca3568a396a1ab914abb) (k 7 15 0x41cad10e51ae4bd12ea5a4e878baa0ea12f4b92b4b529da634d2335883b4ce652d2d43d1652d396952d51afc86820c9f5ea248d25c378c64fb04b511a96a954e29451a5d5a23c9728c8d2d443ab57ebb)) (br 137 (k 7 15 0xdebb25ed336c30523a2ada988bb28cfa29ca12aca32a8732f8d23f55b5942f1c572bf0b95f9a629db67f27e3fa5e2246d1a67b1769acc57e8707321d7e0e2b4d8531305766da3c3e965515354b6621b45f1a67e9193114447a8453b1636a054a29582c7) (br 92 (k 7 15 0x14b49c7343c87a2c2b57e4aa9697a4e2b68a98aec22cc649ce658d435d906a70bf29ec62fc7f29ebe4190ea307e85ecfacf63114875fa0a97aac2552f4152e21d4687841cf63192aad28d7e49c8741d312954ed317e434ad24efd34d0e4b5454d4bf4bd0538945494fd4348acb0a12248f2b456a557e5194b2974549d4edb) (k 6 13 0x15b0bf81cfd315cc9896b5cd4b4f54f58e7ed314e6384e8ba46a5b31448bb3e91e2ecc92052a2552f20d82069b6d4ec727a3ead463b05424f431cc33118f6108725d96a12ed5aa5)))))
(br 143
(br 93
(k 7 13 0xa320e9b17252a5c5d54bb19464da9c5393268b1cb6b461dafe23d726590614a732c651a6d4e6f0a348ccb40d724c54a34d0370a7c29d8232d9268952b720e41897cc55ba993f56c52856bfa0e5bd8cc613d5063a66c1ca58191d334a551a1c98ada2dd2a4189fac73128a8ea62b1a7ec125c5ba954e2dca556838afeadb1ea3b053f4c523688a548c82a5d72c3)
(br 83
(br 99 (k 5 7 0x2c6c3474cd19b3123a6494b2fd4ac10db5299aa1) (k 7 15 0x2e69db0c6199664d5b5ac98dce7ea354c51aa77b5bc618c35196e41d8c51aae6714623ca361af665ade7327e192c32dd834b1361ed2f398b9518a9a57570b6a308f66ace5f9476331e52d2d8630ca365a5c4c9fa294fdbb93d2a7452c26dcb66219a54d7b58eae3f0ac5c942a332e7e67d731772dea6aba8f4558d4b1732d3f60ed3))
(br 78 (k 6 11 0x25c9f0a92d4993452ec328c819863f946b716e5193ed30cd50932255a2c714a4d9424484ab0c9b32d92bf) (br 58 (k 5 9 0x9f0b95fa8cc336cd317e5193e30ca128d6f20d6e6d9a67f) (br 53 (k 4 7 0x5f92e83b4cdb14264b1c51986699b62858e89) (br 48 (k 5 7 0xc336cc734c638c72856e31cc35f8c76d8b731cbf27da67f) (br 43 (k 6 13 0x4fd0313f5c95ac30c95f90ea327c61906c736c5f972d30b94b95a40c3057250a8d7e40d4b1cca3658c309b2b4a528d7265942bf27da66d8c93058e89) (br 38 (k 6 10 0x4bb2c9b1eca312e4fb0cd336c60b1c61864afc875193e28d6f20d6e4f5052fccd638b731ca36d84aa84c931e64ae5a67f) (br 33 (k 6 12 0x28cd31a663d44619424d97e5caca3918f5e4c921d2ad187626ca12fada41cf428d7e50a0e659a66d8a132d8e89) (k 7 14 0xa3262d31865193e5b98e6d9a75131e4399227ed1c88954ef46254d11d8be264a93245b9465a8ec5fb69073d03ea5cbd5c95a40c2be36a559218cc927c7b5c942a35f85c99a61a5c7328d9625c9f699b6106a1324c163a2425c776189b5f9b6284cb6389b2b4a125e9f28c68942b734cdb0e22dc9b2b4a33252abf0db38ac664ae4fe39))))))))))
(br 93
(br 158
(k 7 14 0x135989450729452903b89071bd23a8a82992ce928a95952db88811bd23a89355c66289272ad865a069697a891467e334b54b4bd98893a72cb40c9ca5f2d528cb504bd91b8424f5b4c52e9aa7e91b4481889d5d2d40cbd0b6249fa19c78a744d25bc889d5c89cb47ec0cbd38b046094a6396e839072dcd268996c9)
(br 163
(br 129 (k 4 5 0x4d45bb3491c149ca4637d9c9aab713) (br 150 (k 5 8 0x51931295a6bf182225c25cb34b19869fab74b59cb39312a5a65b95707) (k 7 14 0x4e4fd41d3511e9f8a521d7e44d4b3f489cfc3054e689bc44cae3790ebf4292744d5312c872dc7e2fd4b3f5074fc0dd4691a2669986772688f5fd3f2fcad30cb6345071a254a0e7734d5c5f87e2fc3f67c96b7a9e34ca39f8972952352ca594689a473f3f4de5b8b921d3ecb2627098249531335059f93fab8c14fea24fd2b41e9648d312a4c1939fabd)))
(br 178 (k 6 13 0x89aeb4f52d5355543113a2ac6aaa872748ca5a474125b310abcb531a7a96a1a82a9cbc91a629393148d864bca5d8c98a1c98e3d7d1bc51c8d7351) (br 183 (k 4 8 0xa9cb4cb55d030cd28d2f968ad2a57a65a0751) (br 188 (k 4 6 0x13548d311832d19a819965ea5b51) (br 193 (k 6 10 0x31a53d123acb45393ebd087969fac5b2ca7a5aa9a8303272a29fa20e98a046f2de5a3057a41d3148ccd35d9649d2d4e60751) (br 198 (k 5 8 0x4fd2f26aa0c0c8524e97a8691b2cbd2d65bcb493923659233057a49d2381a5b51) (k 7 15 0x4b4a5a6a7ea0696b925ea243457e4f89f8197a9d136b097d3f5414750a25ea5ae491b5c9196ecd659394752549e0627e91a6497946c15e96b25e812dd535f57196d4453c89cfd4b49cfd32eae21702c79355060644d2f52ca59d65a5e89b3347ea14691a6a9a46cb1279fa730315298af4a2a6266cb6a3a124e48d07a89275460658d4b2967522498ae351968cb2b444a46988a360d457b97))))))))
(br 83
(br 168
(k 7 12 0x50cc31579693b95a876914354c7334d4236d5260993310cb6994b61939a9cfc4fda6a1c1c5c67e83a6230c9b35c21e3a6ba8502684815c466a8512186974fd074c861e3c639c57960883cec8e99aa132d933d)
(br 173
(k 6 11 0x16316e6d98ea324e7eafe60d4bab9674e96ec350cc7abe49d866dc4d531136ce7e878a12a4e14e95752c8b28d0f4386d96ea121f3b32d933d)
(br 178
(k 6 13 0x1c3395052b152509c36934ab4a7296a1f31186c141c44cd79886db1cab2a6bf2dd4a4b93952d2770a0e30cab31cbd41d3221eb8a833125d525e50f1c470e3c61c9d833d)
(br 183
(k 6 15 0xdb44c32e4a9ca7696cfc5e4e19ca56aaa5b692c6a98e651627311465596ec11a707051625ad4157d705b12beb3dc542a0971285414c8cb2dcd77098232d933d)
(br 188 (k 7 14 0xbba76a0a1e9fd5d6d5c56b59d5527e87d4c879faa5d7c1965e943254ec5099a70ce450cb67e58c9fd5c9ec3d454b6621a64ba041c9ae898db40a8450a649cabe8e932e1b493921b314ac668c3a2b0298cb53b608d350e0f47) (br 193 (k 6 11 0x4eccb28440972b8889a254225dc22754b692c65854387a4e96cc4335676198d2254689b05071454b4fdab92f27da61bd8f23d5fa5850da49d9aec128aaacc61e2d6bbd5d715b56757e4f3d) (br 198 (k 5 12 0x52d5f9fad2e141ca93245a59696dc54125a64b04968abcd49d997254b67e4952b2c72d60a0f47) (br 203 (k 6 11 0x11330c5e93f5a5964c67696a0e89146b1aa6a1a26619a6839d457e7e3693b9894a83a7452d7baaa8eb8ada52ed6b393f4bea65cebf3d) (br 208 (br 158 (k 6 15 0x2e6a5b0d0f2acb72fca590fa9abe1a63da26b3946bf2acc72deaea10b75095249d828512730ca344eae516d244d73af8989c3735aeaa2d4c7a9b2c989829fad2b5a0ebd296b8ad2aaaa72d) (k 6 12 0xc317351aa669a26c78d344eaea114b64505aba14495394d67e5cd7b54e6283ad2cb0c161ac6a9a26519315a4eabd33e5a722518aacfcc1a59b72d)) (br 158 (k 7 14 0x16941cb8cc4515279f8a5abea9dc54a2952e8397349c8ea0a9aaeb575155398a84bba6283d04658c332cad2f50231cab21d42a0a649ca5a4b6962fcb52852d2f67e4c64ee10c3c795628d275b98f6397e30cb72fce2c11865b9a659d5f55d4241d319d8a541d96c9) (k 6 11 0x474fd505254b4555719f9394b54560887a1c96d8d8fb492d4e51d41553988d336d4383a2417189a0a992275f1b67e4e4a92852bb49134146d2731d98a0e9d)))))))))))
(br 112 (k 5 9 0x17a56b5ccd2555b13e5194acb12ec31455a596519366ba86b7) (k 7 15 0x51d863d96e8391e4fb2c9b35c247134d9063d88e99abf5184dc8c8911291afd07558bf31ca92b4bd1d47b698cd21d965b93148c5bb2c83247252a6a5c4daea11315053b5f887cc53f48d072dca934d422950765b2420551505965055a990954d8974ed03618bf27cb55593149c98c747344c87658a132d8e2850320daed1))))))
(br 152
(br 138
(br 108 (k 6 12 0x1f4c92ecc1244c32e4529525e9432a52734cbd569825cb6c488db5c8a55d4c92ad42b114736c50cd5722834354ca3488c961afc4887d2854a4d586244bb1f52730e833d) (br 100 (br 101 (k 4 8 0x5fa9527112911273191a5496e86b0cb9) (k 7 14 0x28c8330c9b21a31ce2448714957f3b27641a6ed114e8796e18255a2676479a24d2e431cb79d9726917e4f5a24155d5ca146196e419b6338b1aae6364c8326ea330d760a54da24712fcd1638a727cb72e5a71f2be438ae2da92972bf4d93e09192972bf21d465390617e1d5b5514d4391549b49ca955863ac68da4e58a6cb95b8b9c749b01d43562a52e453b35a6a1)) (br 92 (k 7 15 0x7f35cd332c892ec142b704e95a5ca769851cb51f5dac450a6a2844a0b734e5a86a148ea84bd5885eda4a14b75a1475727f1b17a65d0d39c8afc47c8b3f9468794e2857e5596e2f5ae1a71f5d8bb2dca165b3423d0f1a4bf968a72257a8f88950596db036c9a34cb51f4eca11a7693f86d8ff435cd5320cc3ab96b1a7472dcdb519415a52305) (k 7 15 0xe2569a2b105e90b690d19d9944d9a693cb463ed30558a242fd121136968a4419a5ea2562a11137925a328a89a65bcb4b48d396a0b3b25ac8c7c691a285588bf18e6989b274d75bac543390bd6b94e224a0a5a50cf5052c5a2a92342fd1a51da949e5a50851b5c82b0c4d9128fb6d521b72d234c32947d47496a76ab942cd4f672c1))))
(br 142
(br 141 (k 5 8 0x2f4a98a9142c95a6ae54d4f55cd3b98a76597b3d) (br 135 (k 5 10 0xb92a45cad26495231cd32a68e172d331cd135ede17e63d46b6b11629d0a9588548ee65b254f3d) (br 156 (k 7 13 0xa31aeb11af6f0a14ed2d2dd62c714a4ed2d0ded793e55ebe4b53ba7d1c4a972a7aa36f58b4c31cd158a74a8b5ecfabe97a9eb78a7dad5317e68d1e5a38596bb226146bf2dec65acb718c9b2eb6330d135d8a1254b92a4e1325a618258d7d6d544b734d8f1f1a65b497e1cbcaa2ccb6ab0adb5f22769ab85f8a12154ed3b99472265ad5d4f8f8d331d973d) (k 6 13 0x2c4c7012e5bd469e5fae45958952d31820a355d625f99b5156ca55c833572609a351624e144952bb14658853ae4e1698a3294a95d85ddece14498f1f))))
(br 134
(br 108 (br 166 (k 5 9 0xbf30542469276495b5be36910bf649b691b0c5f9b69796ab9) (k 7 15 0x2a6a7dac96d1d230b5cfd2b48d3b53d53bc92336eb628654ce50f4b4c2c9e8f954f4a19a6708a7ab73d3329ed1e4e54d4796a37710b5afccb2edc21a66f5ca262ecb944c720a396b4ab4ae5132e863a852dd09864f57544e8e43db644e4765)) (k 7 14 0x2a539142b932493a7e879466385bce50f4fd424fe7653d539692d1366b99b3908996de420f2d497122869ab92a6a213f5cb5254d46ca326b6b10bf1a65b952a114a83b2d3b64979708ab9571a50ab9a5b391aea9588d31a61c2a75fa848515389ab72d4ed133d2ca49e8e2e6a28da72304e134483aae5a946a906d7095268da42d552b4964549a3392a289ae65a2a4712a2adae49eb2596bb))
(br 146 (br 143 (k 7 12 0xeab9274c9604d90c99a9b24695269d74609923a85aae4c9d08bb2a53a6cd145b54d5757e19260d14b92a59a6da5f511c20cb30d2f574fc6db4cbb5c8b13854154889b84a95055d535b32d0d9b6b7a969575155fb8896dc742c4983708afa8b893059b39) (br 108 (k 6 14 0xa8ab6bcdac96d1d2306ddb4ca122ad50ad2ce93a5e95b514a8de5699696d64e545a5819fa8ea885ed464e8dcd46d8fa5e93a26b6d568db96d042e5b6b7a5f4d) (br 93 (k 5 13 0x15106b972b1b799a9f8b95fa272d56c9c9525ce0456d7254992cb2d2bd) (k 6 15 0x3849db2450ae49697235d5254d5f334cfb5a9daaeafa6f6d5867264849d9a56a84c4b42a6cb4bcad254af6a227347324d72acb731edeb10a2c4e8f5b09cad2a156cbd4ed629d)))) (br 143 (k 6 11 0x193452dc5d96e61d8c29cb75c95258992d31a625cd328ebb5c89734d5264d5cc71766998e64d445c986699b65498ea38d320e4faa5933f) (k 7 15 0x65a76c927a9698230512489423055234d7234d3f2853b32d921969db24b9ad9795a4a91429d996c9a8a9cd10b99385cd1cc99f8b5d45650bf27e5a9fa4f47325a6558d328d6e4fc5cc9dae19b393258eb10bf64b32bc952b4a7e336722e45ccfc5cce50a24e69a24e115aa9151b48b25496ed12e65a1124eb85274e4a9324b96597abb))))))
(br 156
(br 138
(br 108 (k 4 5 0x608d3a7ae53d2c2b68c192a7ac3) (br 96 (k 6 12 0x2ec5458996a06509854f63a345259da8c66a768e96c86a9a66a3a27b2d5cd0347e9f7b0b8c950d66a3a9d8c34f69f5723a9da4ac7) (br 104 (k 6 15 0x40ca58b95b49d32d7e9eb0cc718647ca14f9565b9965b48fae4cb5f8cb63c740fe4d96ea32a49d8187d2e52d6050a3bae6b28b72fd4263b5ca1a1a95a3f3b) (br 92 (br 171 (k 5 10 0x81afca199150d7e619b67f2c3352a481adc8f942a7) (br 81 (br 88 (k 4 6 0x27d6e9ab5c4faec4296d494d2d3) (k 6 15 0x325254d42f74d3341d0d4ad4358520a4b41084a084361141585258faca9d8c2ada869fd0a6b83ec752d2b43adb53b4960635cb734a04538a6a767f40d7e6b996a1)) (k 7 14 0x1351629b2dc534cd5446119aa1bc92d868a79af2d2b6c250426e4551585858e95136ccd6446110ab11aea1586da14d5897e82d3ccd477629d9fc4960642a0aa0b2223b03214cbb096d4956235d4219aa5a84bb2c49369))) (k 4 8 0x284cb53ca530d0d4ec50a764ed416199725)))))
(br 143
(k 7 13 0x284d14f45098e68a7b23276890e14ee7e9711250e142c5511b258db4d15caaa9ed34196e1365424492a5b47d58572a519a709722c4d93864619ab9614e1368b9384c73d8b94483353d9fb84668cd9fae52e32aa0b355d60c94a78aacfdc252955a689fb85133064b2d1a2224952e464cf4d131270e158216ea8b44c134d6d1622eef268ae69b1d)
(br 108
(k 7 15 0x4fe2618eb1529c2a12c2a8a24a6a54508bb5894f1952b2feda3233f10258da6c2b913d5457e4f98e44c691f52728228b0c5e52da5b5a89b8489dbd511862fdc33d9f8c34f6d25753d60c9424660c4cc3142e19e8fd5f44d4b47d53573050a6c9d7258551305864fc49e8eb791abcb06270d)
(br 158
(k 7 11 0xfa86b04d13248e85dbf525475c243525608509faa533592b125a509a2334bb6495a8914215b2d3f67e5285496ea159482aca854b5823054d2af3f1faa532d92a713f5c54d6894d3863a475924fd233860a48e4a9d)
(br 178
(k 3 5 0x1471a25456155576fd)
(br 93
(k 6 12 0x544a92c4e12b4d115a86a4a48d4da8cb4709a25b0a8ae4c15565a6923a869a2851515c952295c268b2c5b551585557e95150d618ea4b03)
(br 78
(k 2 2 0x494d1)
(br 88
(br 183 (k 4 7 0x1612b525a3b4c528d2a899ac7276d7) (br 188 (k 5 13 0x52912a6c75726891d9695a1a66ba46b982a1a3253b4b64b4721ac1) (br 193 (k 4 5 0x4353748cb0aaac123a96a0b69) (br 203 (k 4 7 0x2952310da3cb46396e9797e69ced03) (br 208 (k 3 5 0x96a072543555) (br 213 (k 5 8 0x125555054349191348e8e81afc40daeb721a7eb6c4968ed3) (br 83 (k 3 6 0xa6a84a5142b9384c1) (k 6 15 0x435233054d11d68a6ac886144d50a9489344c14fec296a0a5693b55d2d8685095d9da5b3f48e4b47))))))))
(k 5 10 0x1695c9c282a7e60d845cc34ad13b609925cb0b25)))))))))
(br 160
(br 108 (k 7 14 0x96a9a4ed275695d32979da8a6934ad49f22c2ae47d24e9d95aa14f46994d454c1143659a66dae64e2e67629c649825e9f49d8c1939a654a5454b2c1b6da3e97aa6ae58641c5d9bc52e7e60a0f474d52370c941352d17b6d09b4d5c86d97ab93e896db52a9ec14619766097e4ed2738542bc891983273852afd) (br 100 (k 7 15 0x1279e9726893a5da3ea541c9eb04918a747d3b40ca1609034ed3f83c94207071b63b3505dc754d268ca4ed2723a52922a13367a334d1c288e99adade5855c8c324450b34b992c545daaa9d93b284d19ebf44eca18aa8e659770d) (br 112 (k 7 13 0xd30d12e4ea3087740cbd589032f6f24b5353f6cabb312bcad2495735117e4c8975dcf483b3220f472df122ed3dbc93db485ed1cbb5ca9c4a9a25d93d284b1344bb549325689982a74a28669725fa973f92869c965a51e0b1f) (k 7 15 0x1331524a86932bb12a50a9c3fa3a1accb4c92d32d795151d49d895d87f2ee3e23a9923b353f53ad11324a831ef31d35d27624a568ac449576588d7294b6a8abb22a9d2c5a3690cd928b12ee1a508b12b4c122ac3274cb22a83aeda269aa4284853f88530d4e24b0321576475255563e2a26590a81aec10726a1b1551e5a9da067f27642ac48aa7640e3aaac7da2b9))))
(br 108
(br 138 (k 0 0 0x0) (br 112 (br 146 (k 7 15 0x25c9f2fa9aa9c9548c25c8929c9561946544aeaf89fdb4da83afc43e7e8393f51527a8961c0b2c5ac6f5f5474d52e25d519f93f604da51d7d60a46bb16f47d474d5519fb4c576faa2aa2d2b2234cb950a3779) (k 6 12 0x5d9866597e2fd2a2fcb550cf4b904d196c229523cea7b3517e2fcb550ada052d896b20e0b615ccb4ad15b93a562df3f5a55b186c1969234acad98291cb6a30d)) (k 7 13 0x14246a44a38a1325232519181a874521b3d4b448cd4929f45ccaf932919ea5a86c143248336d4e918db5f92717ab6e543254e4ad3451d4d93b2e4a14e65c965a9a9fa302b6a9d4f2fe1ac3179a7ada9d93f48d374ec698dba798693cb61aa294f5153b9a84d56a50a5b270db9696a50d164ab9)))
(br 100 (k 5 13 0x1072dabe8ba8e93ac2c5411f2ec563b3d5544f62b355144497658c145894d8ea7afd) (br 112 (br 180 (k 6 11 0x26a9db1295cf4b0a769ed454527aad85ba473da8c144ed059eade1129eaeca714f05a8cb44f6c22a2b112ba8982bb5cc7496a56a393da8a3b0d) (br 184 (k 6 12 0x4d4bf2dc2e4b15464a86a0a96d1c5f851d1389124995e54f3d2a2226b65e4da40d825e67e52aec6a67a96a6a56cc18e85f9733f92c7c9ea6a8e94a9d) (br 188 (k 6 11 0xb12ec2a5433d09950a7b511768fa7aa29454d6a287a372513d48ea28dc14496a29e8d340d1b83c749e9770d) (br 158 (br 76 (k 4 7 0x2ec9d408d7304dea3a4789) (k 7 15 0x911865f8e2c113f538fe588a55d883c951d228bb43a6e4eaa45d93a275527902dcb6a71fc44aec48d12b17445098f449244351d5752544925b086456d234491441d4e5d96241c92871fa9dc484ee24d351)) (k 7 13 0x1a66f4d5232dc4b572bf10348cc1a8ade5455213f48ea2cb23a6923a85123a895b5bcc18ea0b035c8a8a47254b712bb2a2a2a6b6512d545722e66a2069aa8ab6ae63a5153f928207355cd45051355f56d5cc7525d492d28a9dc9496c77131f044a0f89929fa82a1a9a90748d3fa88c14fc60a7f615495125b896057347))))) (k 7 15 0x992e45c99628d8e890c351a0a639fc5092d5cafc20ea93329928b69102b896d474d28aa1ab99684c97293cb5354290545497c760626b1d49d96bb12d5d91544ad33d1152a50d6ba4e0a144937792a63a45496c341ae5ba8e5b1d5cac43f58662426d765b987798e8bb26d522641632da5a9abca8ea2a569dc74b1a7f352cebe858cb723155cc7c2a5421e96a4caaa469fa9d)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, true), (97, false), (93, false), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 94 = 1 := hmem (94, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, false), (133, false), (106, true), (148, false), (139, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
      · have hcell : c 149 = 1 := hmem (149, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
