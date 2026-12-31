import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x200042000000000000000000000000000, 0xfffb0802000000000000000000000000) := by
  exact (br 110
(br 135
(br 136 (k 6 9 0x8e95e5851998a3c49d153360e3364a2fcb1564c92be629d0c54560e80d4c4cd191928cb166245cb59d933465013159a4cd5517e9999ac521e4e32cd33348723e1737) (br 140 (k 6 11 0x5150d0b9608c542ccf8e8c12bcb9648c932d3232d47612b433e3a8ba6b2529e5a913294cd19a8f5148aae66a11e5ccd68e1bcb54f52533e3b07) (k 7 15 0x1454ed0b4b5354551d4145a88eab2a6a6e9aa5e8ba3e4a6495a1334d57286a4c49c7cb0a6e86ac419aa95a6c29ba1a5cb158233d1547cc5305973119e6696f515614359633485cdc8bd85531630d6089d99a9bc5c4f97a9d97f339784dd459da8f2d2952f47d233360f01)))
(br 87
(br 143 (k 7 14 0x53d1d49c519966092547505a8b24a2a2693893ae66a24aa3946b932e3a86a2a435833908f304b928a5cb264a8ea0b31141294bd19a5e992999794351a4e2a5435155323b274359605293c764b0911729e5ea18bb3353a11a52ab4a332d43135a69624ccbe8a514cd28c97a73319b8a1abf2f544d386c04a2a4e33c53a6f43519435698226f4365864ae6d719) (br 103 (k 7 14 0x15b2751d1708cd4ce6224952855625e8aa2e91a4b09263114e84cd84654661acb0cb868cb1ece632d56338aba3a2e5f0cb15c7b2b68a86893b2d250fc6744464a2285558888ce42aad0d2b6866b0cb2b68e235514d65e2b4cba79dc58a024453a4646f34e1aa7) (br 147 (k 6 14 0xad1729b925226b596a6697f112e4ad4eccc10565a4a9d84a628ccf4c1099c4d820714e957338895a1926697a50c44adc68fea2aec998a8c44999225ac351d60932b1) (br 139 (br 128 (br 162 (k 4 7 0xa5334d32fc4492234b2c4da3299132b1) (k 6 15 0x9ca3d43060914195351e88cbc67214cb26448d314796729e5f6f2669ca7623ccb84d84634a94cd96589a65d93366a743052fb48a1a5ec134cbf48913505774c66737)) (k 6 12 0x4b5691fd452222b4b93066230499444cb29e322ed2d177112249d9bccc44666b10cb84a8298a322ed8258cf464a3a968a7182bb8ca13471825856f2e662262914e450e63339ba4b15)) (k 7 15 0x6f1695147f5da2a8096a872ce65a877716a9729c4449996ac12b6fe304ada184550598a8a89e3da721d1e29d154f5973713bb3aee2d52e16b134ed4532e6f5f20258a66538c12b48f32e6f4f15a28a735f88f2b6265cd4f11332cfe2fccb46d9cee32d45126912d52e262849a71321a96a3b4321a8eb2e8e0994e993154744ec44468fe69c354e4345d96b112bb154966f2f)))))
(br 95
(br 96
(k 7 13 0x13f1e51ab11175892e8c8694653ec524aa09374153b999374356a4060e2ae2e2c4894049345e9e9b1169990745d3645d0e26e8fa2c55c5d225a8fb1328256e4a56d6a99a9e2667d4565e2ad7d46e2e20f534363f1d026e229aa3a9f26636aaca962a820ab2d6229b4b4a8c351d47c8893186a456209faba1d335dc9c21a8ca057624e3e5062a448d29a89f24c8982845a7d052d4eab9)
(br 86
(k 6 14 0x39c9d132669697a8aa6a44cb0c65398288552ae40da99cd4bd5f4a8a7b4126289c552d5c92252ac421ccf29d52a48f24652346d1f23d315293189c042928ccc522232919390f11)
(br 101
(br 128 (k 5 10 0x4daa420491a2a9497a2313282504631bcab27d23246695491715253cbd7b09) (br 136 (k 5 7 0x9993e9d266a72f42450d67ad464a125eab244a3b15) (k 7 15 0x122cf26d1529c45c8dc140d2911455238c7425c8ba3d52bd08b54ad59e2a54e156a91c479414958a897a46a5244690ff054ec245294d45c8aa3f1d416129ca2425c8b0814b93ea9122ab21248a759e274ea25c87274fe448872444352252ccd4e13a9f13aa929ca58f90926d134762ac9)))
(br 71 (br 136 (k 5 9 0x20e84a029f2549d0c54881e6633725d1741d3625e3ab1) (k 7 15 0x20a611a42f5054bd3384a3b41052a0a43aa612711e44251321c9b5494a810b3aa32f84a4a82a3a4dcc425e4b9564fb3c979364fc54c513e9d848a931484a2ea52760e9107f548934f9094d5054e92f4962a1528724c9f4d475275055d92f4de66b913a23a912950d26c45d3689c9662b10a598a12272a2a7e9ec260e89a6a45d33504a508d5498a0d2a95e95152c265f01)) (br 66 (k 7 15 0x23e918da94953149d14a5ea36b91723cce4282a8decb0aa29ca5f570dc53a3e62a453384aa4169a0c1d138490946e72a4a5a0c5848fa8bc1e3a82b24a0a4645d235060f1909d8494a17a47e83098d91b89c041c489546129c9518c91d5c919a0c948d849c7f3e87f8490eab25c55a6e8aa6c4ce12468e6439363fa75924083e94e84b14bd488c52760311) (br 131 (br 46 (k 6 9 0x22a89b24a0c6448a3a89c450113964a9a4be82504818e8bb4064688c24a9880a94b52c63649e6e2c57271) (br 41 (k 6 9 0x11b123094e44e922c94448493689c048994ab10b223a4a868fab919247e328091b276121644e9f57271) (br 36 (k 6 13 0x325915844552341525394648caa41f682b0922b92c42ed925e89b4751358c45011928496288a0271) (k 7 13 0x4250111d2f6122a6825890964d34576a2a0a0258ce432502a0963251762453a5ea022447f44d631107d5752564854d4d1b4dc8fae63214b1b2e49d848b188909809c440992435152e51948962244bd2c62242602324529724ec25112c501388d422d8d5a46e2948744cb6404b136880d349ba1b1148957172911b484a2258ad4e23f)))) (k 4 6 0x26cb52f4c905acdc8127536b1)))))))
(br 103
(br 128
(k 7 14 0x2c4bb14522e91c6c55c4522398fa43cc441ca752cec4b52f56d1e11e3dac454ab54e4652d4460e233418fb343e88fa5e9112f7b25f454c89caad612ab458bc4c54a324bc732829ca7a98c6c27b1b97a469da737d14f6f0a329e5e8ca73615e99a2a4bd295762f58b09)
(br 132
(br 101
(br 94 (k 6 10 0x28c2152e539468114e519244390646d2e5195c548d2650329129754946730d2539424c839aa45e1fd1232a328f) (k 6 15 0x244992951914145d234764eb691f496168cad44c8975294653862e7a8ca266b5548f1f531494a155aa41964e8c87f284711ec92a328b25ca329d52c919250922262a92d4d2ac9594c91341e22c5))
(br 131
(k 6 12 0x1113e94aa12743e8d240a9a52aa4266828ea22b5222cd13a4952746556538a754b24152559a43094e5a9763a468a7245924e622c50a329d02248ae25e4394aa1585715044767a97a451e32a22bd)
(br 143
(k 5 6 0xbb47cbc51ca797a8c6497a8ec9497a82a3a0b1b)
(br 137 (k 5 9 0x5e98a2f5332f4ed051323d91e82c6c97c94275766287b5a97b11) (br 173 (k 2 3 0x47c9511) (br 167 (br 71 (br 93 (k 1 1 0x111) (br 85 (k 2 3 0x11d4c511) (br 134 (k 0 0 0x0) (k 5 15 0xa0c6d315465e9fa7299a3a91a328893392af4cd)))) (k 2 3 0xa344485)) (k 3 4 0x2f4c9434b5)))))))
(br 136 (k 7 13 0xc92ec5a98a214cb28cb555a363991f1d2c42362b51955cc5968e856a3331478ab0a1a476f60d8b54557274ee0e9115a5e87b27c8f589922a299aac589568f2751b488bb314b52f4fa2f4c92ed0f131422855a0ad4fa5ea0a64812455623c4ca4a8bc1c8d91ea71323c93f135885590e51c1ca744d9241d134648993a8db2576cd) (br 140 (k 7 14 0x3344c9445911a3ea0a528cd2950b21d32611973109952a768e99a989a44c8a93351e869c438a62790992b54a9da6289a04266a23890540a2469487b0905568ad3888f2ad6f46d611c4cb50d0b4ca4444e36928911b47f334bb839462948744d96c9) (k 6 13 0x2371d1c50d113478d325106488e652a8cad07356e8286a2a828cd21e4a49d1d8f849556a2a3f1d45505a8a261224388dc7525a78a63bb2c52a8e62c91052b4995290f39)))))
(br 131
(br 83
(br 136 (k 6 11 0x64b34d308cc9d222653656e760d6b9a65196689923ca124612c52125099abb0993259a8e92584c5501) (br 128 (k 4 6 0x17aa525e659a662c2452a32cd) (br 140 (k 6 12 0x424cd028ae6a2a08b0a4ab9408f21448d2f552204a36485d2156148c74628c92ecb52b53e378c59fcec174a5264ad48a8335) (k 7 15 0x47d254548ed44171144c950aa2a08d358c749dc548ea770d5c90d4d864a8551264b152ce46497a284a5b0e8111f46e4a97dcc9eda493a463a4769a27aa1a7f1d23b395550d1a71f46e8e4e52723e93cbe82282438f64dcf4a094a4dce49ecbe2e1bd174552549c4ca2a92a7c8acbe7709))))
(br 71
(br 132 (k 6 14 0x97a7292897a36ab34ca348e02bd47c9d0a0aa280d147f28d524a91d505115093a0ab8e9745521565274755caec44576cd22e28556475234bc914057a4693225eab2f49924622c5) (br 136 (k 5 9 0xb12b4589155594656b34d32f41e5494659a43aec285765e92562a2b1d) (br 128 (k 4 9 0x558fe69976a2cd52f11758b34a5) (br 140 (k 5 12 0x4963a8b91a9a97ac50a28fea925c9f28c698e851c74754d57266aed15) (k 6 15 0x5dc750d4549126cb110d11b9285098551454bd2c6828bc7572475361631d4368a544458de8bc75158994b39)))))
(br 75 (br 128 (k 5 15 0xc10498fe9961d4f22e6aa6a8e889378b8bb97c4c65a946598b09) (k 6 11 0x21264982464c19c8c128c5a9465ed6c4249b559435188b142959288884a05374349d4454260aec314d32f4bb848c908b8ccd62627e97aad1b8ec544d8c94894ab1)) (br 63 (k 6 11 0xfa8688e888d6bb2231517a6599b0108e11c6f5192665c7c50952519625296a3150950572172c5454b164855a1a9191c6b172a2a1a535d880a2aab28d969f) (br 59 (k 7 12 0xb7b3e28c9d2b49ebb17627c05151bc475275d9271f2125145b28d325a89bd6c5b1ac2d43ebb24d1fc38c516abb1592d5768096c51d8aa347eae44c7d226995050928f2f0e71f338c517751274b12333d47e4e9f) (br 55 (k 5 9 0x49abf151270147ca296a16a5326ccb0b65a9af064263e2c4b5574ad305269f) (br 51 (k 6 11 0xbb0bb2c9013e8d68697c3ea1a4f04ea1a8da0c5f5d92665c7c629769ea2a8f935444a52236b49516a08c92e4fa2c54549c2c622cd232a0ae4c947d322d217c8751a8abb32e129f) (br 47 (k 7 14 0x4d53f2de93a7f514f49f89eb7abf010a32467eb7c542e4814351b5d9268b9971f1768f9111458ea5e88c254113bc1a828ac948f9469911162976b59f91540547cf8b9404a52b462ad42d66ebb278a8b153d47e4e9f) (k 7 14 0x56aec26cd3136aa93a5693e2a8084f5dcfc4e90949d1d2466b5d92665c7c58a825054928d9288a3219ab12e4808a32ae22c532c35a8abb45911244cd32c1ed76c92e4fa504244a36291291a3ea0c6462a2b1118265c053218aab324a52e4a28d6bb84884a9a2650988b1488aed6a9f)))))))))
(br 139
(br 71 (k 6 11 0x62aacad13652ac40bd97c26165293a55b2c2da16c12ec568cd244a52e69e0fa529734fc58c5294b914a88af4cb2f90ea7) (k 7 13 0xcb26d3718262a2a49a165f1bc4e8e6404b12ecada29569ba374f22a4997649d3785cbc8d9965153158c56a4f432235b16f585452f8972ae4ecb9f91b4951120285a8ecb27258a0288ab69e21258a2b3d4dc52c049ec965e4948532c9b97e3ea709ca4aa74ca222223da9e367f1969b8cb19d363f8f646d1121646ab442c9e37ade8f916cb1ed4e87))
(br 143 (br 71 (k 6 10 0x105264a6a0a4cd3c82a3b13099609968711998a273710989886e1e9f47172568cd244a52c48cae69e0a632913094e4b140716202a32ecb924acd32d0ea7) (br 67 (k 5 8 0x16ac12b4cb125849728c9254b49cc65019a85d9931b32e0a272a332e3aa7) (br 83 (br 147 (k 4 7 0x24b094352d1926595b054d51d) (br 167 (k 6 15 0x5ea0a97932baad64beaea35345cce44e5315ca1266c94928bd2029997a0b1b17a62a728ca0285172ad296cb) (k 6 10 0x139a2c647d232912329cae49295a9ea3282cc4b9a32177b9a7b2f414bf0905f519971d1735190a6585ea8c5ea7280a64cb2f9054055b8b))) (k 6 14 0x12c5723b1353c5dc5aa665ea684257258a664a494f64295a2e5827711d1055c9974fabe1c8e8aea990989a9f471455c91998a27371314260a9aa3b27)))) (k 6 12 0x4950d84a3258a6421d3e978aaa124da66c515d46d9ab12f5331112584a3210250b14bd88a1498a32868c94650dc3832902914b9094353146511559190c52d6228ca7b3f9bb2c53c9f8c96285a22ad))))))))
(br 128
(br 92
(br 95
(br 154 (br 94 (k 6 14 0x41c2dd3a3550e9b9315e5371b81b945190690f364361fc53174cc2dd3b91a2a83a628b262509845b8a18389d58e5f0915aa7) (k 7 15 0x48d314b4ce89aaa842a74c1b686b4c4c19e9399693123d192dd5aa512f50b4a29ca11426094465466da58525306fa4c515aea7a2695d4f5192e94f5165a7516e4c4ca644ad5756d3c88fbe88aa3d7947d3149682274852946d5093996ac4aaa825e55547cda2c4a52686d074a5be942554a19e8a7a268f5e489c7d5ad5)) (br 151 (br 84 (k 4 6 0x2e2b2af49f22a4f52d52d045298329) (k 6 15 0x1166ca7455d1752b7c2c4758a9155e9aa9fa462f60e2f4be15a2fcc55f9489da12852754a4b50d60adca08ea276b232c8fadd7a6ad454b)) (br 148 (k 6 13 0x11f37c32cd53062e3390e44d319b94e9b0df46d4a4b582a913f47d5b52a46153756944f4bab2a1b894944eab66260adc9b91f8b917c29454ee7e4264646cdf98b4cb3aaa9da8a89a3f19) (br 139 (k 7 13 0x2aa8cd941455a9e8ad3688de5c9b8af3f5548f5e86d23683a6256af4d341045304adb285ece4ada0a94aaa9eb6a8a898a10e85a11260a6ca52e844a6c912bca15e8216dabea6caf24495294da294d32dd5ad51073543f95edf698df224a541c4494a8f4d84d9169d2b56eb1) (k 7 12 0x48d0913ba993b53d33348aebd11b215a65b8a52dd362e22dd0facc954f4cd0991ac44966ea5a7a87a7e99a9e849192daae95adf1433f43c2cc1e76d520e8fa6e55d0f4feb255d1ba790753d3f84891a373f1bf4f2aeb0cdd0f0b23554298c1e7741)))))
(br 105
(br 131 (k 7 15 0x5ba3ed52f48ca1e22ebb9a4d52c69e23cdf29e264552584a633517a574992c53d2744796ebd9ad64a7a8a84a63531625e9aa23298a3e96d1489a44bba9f7b22698c3d579ad1ca792287aae132afc7d19a2a628493f1fd1f13258a9cdf8bd0415d360fe479cd6311e4a97d6e5d887a9e47af5352650f23) (k 7 15 0x42d374e5434948aa9c4c6869b9438fa262654f170a2a2a98a3e6e539452369ccc63eb729ea0a2e5592645e4ab5aae1aa8f5691548d6f0f0ea6aa6a23c8720ca72c4ab36856d0994a2e9b2b71f44cb73d8434adb4b0b293549906a3eced0b5dc43d1fa3a175b448d50da3fb1a87cd48fc5e2a1174ed36458895396e55ac4870ad94a0662df))
(br 85
(br 111 (k 5 10 0x1523fa3c6a982b9a6c97d3c4d51743d2546daa66c1c4c8969d4a59aa5297b2ca7) (br 131 (k 7 15 0x495394dc694874de3298a4b3526a9ba6292a374b1199aa6292c3c9a93e58cb434a43cd58f4de3298a5a8dd1c92a5a9da1e4951b6a9974109b478ee26d0e5b89f16c52a1cff230bb24d1e3b94e5b826cbba0a1d193fc5c4ed6e4f94e23ca72de6e27ca92df1f2f) (k 7 13 0x1134dc2a47f478c119d3626d350bca94648765a2646c4dab49953c5c2bd3f2668f20e6e27f37539960ee41d052329c53cde5eb727c4dd1327c87548cb25ebbc4c9f21cfe25e8f6281fa6f2544ccb4d8cb26d6f0f)))
(br 80
(br 94 (k 6 9 0x26c6a83aa8c93479970709d20c43a8e0e41d0b4bd967f27647c9b5188f1fd3a3553148adc4648f839325b8f64b5399894aa7) (br 106 (br 134 (k 1 1 0x10f) (k 6 15 0xa53050727683a5ea093b9188552cfb3d1232bc7d9ea6a1d2823eac61f676898b44de7a9a8839f63291891cf5350ee7483e34505233ed748fa876d137505239e9343d98291a0ecd)) (br 154 (k 5 11 0x24d82529767d4b49694a6d2741b58262976690bb304fa9e8611fcbb29d2d36a64b1) (k 6 15 0x1f582c4cf5395150d035926c12ec7d9eb1aaea1a990456557d66976b1045668438a21ab12baa73ad40886a7283aea42a072a206fa32cd22dc4f50a9cb64bb5287f15ebb4cd0491))))
(br 87
(k 0 0 0x0)
(br 135
(br 50 (k 5 9 0x6a98a9f10e40932a08c5589aadf15b42d0648cc5454c14d9313160e659315163eb7) (br 45 (k 5 9 0x23c418fe54a1662a7c930834f94647b2c6591e41a0e4c63eb7) (br 40 (k 6 10 0x8c8fe8598a9f1063fa1c518568598a3fa3c930671e51e458fe838c542d3ecb10b41a0e479318f996b7) (br 35 (k 6 11 0x871416f9629b24c4ee6e55541ab90e83a7c65a0ed5a168fadc4e89a968459ec45949292ea8250493254a92b55928d020fe5ba7d0b2549332ca36a86fa2ecd3156279) (br 30 (k 4 7 0x439364ca3c6ab7ccb20e65a3eb7) (br 25 (k 4 6 0x20e9da8c931523f98a9f316bbac6b7) (br 20 (k 5 9 0x8b9364ca3c47a8e338ee3fa0ecb0ea6a87719d8751e524ca7c41eb2124c198a76b7) (k 7 15 0xcb2c4d5364bd16e455be83c645e96294cb428ccb2de52274279453dca6e24a6b2a094124493254a92b4a356502304d9528df45cc55889f28d1942c9daddaa7908a3089f23cb74c89bca50b4bdbe2de2e3050713647a3e83adc47b2c9327622a7ca33c8546fa2e26c8fa0eb724e82565414a5174ee32494df9688f41c529629b24ca314acb0ee47a9e8999683a7cf21f))))))))
(br 140 (br 50 (k 5 10 0x20c41ccb9f89e3fa3eb720ea71298f91f3160e9f132a089b254ad264a32ddaadf) (br 45 (k 5 6 0x26a94c7ca726a23f354198b59cc59dc1c4d54141a52df) (br 40 (k 5 9 0x53e6a94c7c8fa9c47a3e6594f170cd6a95348d3b50d6726b1f41c1c948c19aa822ddaadf) (k 7 13 0x1292464ee6eb726a9496ea70ad528834dd69106a5305235bc5c6aa6a4d55348d3b50d6726b1f41c1c408a36a8d51ab3550460ca506df11f5391f5b91f4f8c16f8cc5067e2f8ad46d4a8a89bcfc4f23c7f47d6e0d24cab26aaa6a0a0d3b838996f8f427c7f83a2e28d6e1ecb74554e35535505296f82dca7949d4810df24ca32deda2dc9524d9a56b54f247)))) (k 5 11 0x3fa7e9789c9363b95a83cc44da0e97c263eb71968f27e424afd3e3e9788f2660e9f))))))))
(br 137
(br 135
(br 151 (k 4 6 0x9f33caf2fc6698a1dd9655d375fb7c3397f33) (br 148 (k 5 8 0x56d35572fc6299a6999e55d8f21d7edf354a3a66cb) (br 163 (k 4 8 0x625799ad34b0b2cd50aec666a98c1d57) (br 166 (k 5 11 0x2fc47dbeaea9e99cdccb2629713b96a7a9ba630755d67) (k 6 15 0x2a60e5fac26795e4dd8265cd4b59374c60eb113783af432e6ad555c37e3298935999975905eac25fd3d6b354df9aa3e96aaf53)))))
(br 105
(br 148 (k 5 8 0x45c5895edf1bea39438b90ecf26e8b99ebf19a2fc974c4cf588ae33d3ea7) (br 136 (k 6 11 0x29c872fc14eab5165a9ca630755c515439aa76ab97398c5c14e43cfcaf17653afe2e4fcdc2c58a678c533d4e11aa92c4d55f95edf) (k 6 15 0x13158ab24c9aadf29e6fb3c28a4ed3d3f4de0e5797e8fa7213ab133dbe6acd44e4d93566b471314653955d5a28b354c458cde0e2fdbe23ebf41dab17)))
(br 140
(br 148 (k 3 6 0x16728a99c5d5351d37) (br 139 (k 6 13 0x9fac69ca66ab08d625779aa76b2a73611779a8bb614a55a6ca9ecdc2b667cd5955f51a408c54c94a4d53b4f452cdecaacd14294c15fa0e305bed5) (br 163 (k 4 10 0x107489b26aa8b354e5372bd33) (br 136 (k 6 11 0xa28ab5165a9fa769c85f9ab655d5355166f072bc669963354e578d55757edf0afcb686a4a7e595779aa72cf) (k 6 15 0x4dc5eab26a85591eb0a6e3173e912a69bdec9be34d51aa5f997459ac1caf1075e88f29eb7aad4557e6a28b359f935acb3c5145fcde6a409aadf)))))
(br 150 (br 148 (k 3 5 0x52cdc4ddbe97a5cab) (br 136 (k 6 15 0xcf488b63fa8a2fef74f20e67dac2fe8a2d8fedf4cc17e45da69eaea6626cc56f88b574df4cf126920e679694d5be790bf32cc13cde40afa7aba6fa5cabccaf29920e9baf739) (k 7 13 0x4fc549332f0b12a6d2d4b12bca7232d33650974de5f532a654af29caf458545839be2666e9f8cd51447ebebda874f0ab53cce5f4d10747891635335597927ea72f307a28a7244bf6346d514df9ba7335))) (br 155 (k 7 15 0x14f0872955abb27c97a7e4d94a5885f5da9caf09126c9f6295edf25e8fa2e4b89ccbd5e2b4a54d4a95d9b26a9622c49f25cbb29d8a524a9668aba66a747d7aa10cd5390e5a49119a6ad160e57aac9d8c195cbb47e2e2ed835be9e23d072bcab90c16d2e479065726a94c7dbe26c8895a6ccd44db154e3544c69aa2c4454ca666bf) (br 180 (k 5 8 0x8ba236d14a94a7aa93155109741e5e62d115e62e8da524a63f5f) (br 185 (k 5 11 0x31437c47ab92e83a9f5f23e41eab3526299c44559556aa63172ab29) (br 190 (k 5 8 0x2a32f4446ccd52923625e5ea799e8f9298b93d4d60f5f) (k 7 15 0x10d0c597a2a9da3699a1a8fa34838d58ba668da3ea10a597929514d58b9174b92945d4e37c97a9d0945eee46d174d48b94f2f83d5453e5e99a368f9514f62e9492f1aa88a535723e98ddc6ac5eaba512f47d298bb4ebb92f54d1b83850aa3175deab9b2ae2d6a7cbd1b47d33af945584d58b88dd562215745d56539114f4346fd565e445394f63699a3e584d58b95b33e5387)))))))))
(br 132
(br 95
(br 151
(br 145
(k 6 15 0x41c19f4d6ddc75b8ee4b89d2ae0e7312e8397d570839cd3ac78e37724a86aaf630913652ebbaaf4f12eaf)
(br 165
(k 5 11 0x1cd4f2be3e50a628d16da2aae99aa535314629970d)
(br 180
(k 5 13 0xd541f162d8a138ac66f90665d7c4951a9e8d986897294a72857ab7544c5)
(br 185 (k 6 13 0x32cdf41d6d0cf4cce6e38be5b6c6bbadd350cf65d7747d6f4cce641d7732c96314beb18df45e9e25d5f5f) (br 190 (k 5 8 0x578bf4d196bf8be57c54244b7a08e265b3c9ea9e0d63e50a1aa524a8f94b07) (br 195 (k 5 11 0x23e915ecd94cd5722a5ed574cd5221acf6ad6f29d3341d6ea8a6b41) (br 200 (k 5 9 0x16d53cb0a9eb6acaa2aa5514d494a1a53d2e8d9b35f) (br 205 (k 4 9 0x16b2cebf92e732364b17c57e378b2be83d8caf) (br 210 (br 153 (k 2 2 0x5fd4f) (k 5 15 0x11b504973985a2946e20896434aa2f9413495e7f04c68315bda449a9aa2aca75e8d2d9)) (k 6 13 0x29a2990617865224c5228e2b19be8d14a5ea6aa116741ccb37d63af8e24a51546c8dd3d1f41d52455315b5615250d27a86adb6741c398971f5b840aea83a3f15a8a6b41))))))))))
(br 139
(br 106 (k 5 9 0x2746e4694ea444a922a512948af45592e5d94a893642dd1e2de3eb1) (br 101 (k 5 8 0x275351525046948912bd17aa1021a08ae274d2bba94d9) (br 111 (k 4 6 0x23446a94a115f949568dac4c5) (br 91 (br 88 (k 2 2 0x27b1b) (br 148 (k 1 1 0xa5) (k 5 15 0x23c5946a7a4eaa495285594d4c5236bd11aa50ab5e9b262d94a293d59e3669))) (k 5 8 0x2156d57cd33145894a71236b0898d151b2ad61478e307)))))
(br 143 (k 5 9 0x2deae83dbc4e533a6abe5eb54a0c34399a66289b296ae3b90e21d4e4fd6f29) (k 7 14 0x1234d4cb24a8c8d52ad8b5be46316b7c8e9a2af234c68211eaab556f5166a2b75f52d4194cfc55caba6aa21fcab55e72a49aa294d55a42a4c58d9ab552ab1524a536932317a9ec65319d850c6c52ede5a4d5b3aaf232371514bb7aae55a768aa8b31a08a89229da96abc8d31455259ac1c9f8afc6c6ac94afa7f29466764a66adf))))
(br 101
(br 140 (k 4 9 0x20e8ba3ebd10745d1f5e9b35d2bc6fcf4cd) (br 145 (k 5 9 0x11767a5e8f8d583af413e7f21d6f8391767aac3549d2ae0e1431f41d363badc45c875592eaf) (br 85 (k 5 15 0x45d075496e3f98b2f43497c55314cc52d3350d318babf354948b94e5bca499a624cd319aa5355) (k 4 6 0x8faf4a919a52a6a4ca1aaf))))
(br 98 (k 6 11 0x13b0733d2923e8ba0ed323e47d4f4d85957b392c5312f2b78974e9573583c8c9da4a9997d1cd5308f83a8653af2b1aae6a26b0745d1f5e99b19) (br 77 (k 4 12 0x10704d6468ba3c9d2ac978394ebd14266adcd5) (br 74 (k 4 6 0xa514b4d50aec50a525bb34d5) (br 83 (k 6 15 0x19a176579bf4f59c9aa5f0747d0d5092f411435bd6751d3f4d50b45d1f5e95e26b0747d7666c645d929669b2d3) (k 6 14 0x1255bd7a55b3cbb2bcdf1bf431252471b5bc9d0874796eab5e9b208f91a4a8ba3655af4d9699620a355af49d1f45f156a55d99b07152504a55d99a33cb752cd3588b74957b1f)))))))
(br 102
(br 98
(br 148 (k 5 12 0x32c4dcc5634ec6fa4a54a1e67a2e5d94ed313e5399eab23e8b99f2313b5498319) (br 136 (k 6 12 0x14f4dd3345cdf20ea1b3ca724a37d33494b5a4a99d16d249712695e455a4669d6469a474927e2860e678cf54982baa4611aa13064b19) (k 6 15 0x4544e94e7911721691da4f2cc9152c92554923a4b2a0a796a4aa91a71252545436fa48d17b2ac42c55669a46456924954534d6519)))
(br 101 (k 7 15 0x2bcbd06f1dc8f21ca78b8a95ba0eab17aa3a8285af2a4a532d1414cd1f5b8a92de2e2dd1783c8c15694abe2e5b9be48e0f1906b28a6aa5255abe2e45c67a3aae3b9471dd572f4fe6f9574fa0e1ec5141ca509b47e668ba443d94a83aa56f0f) (br 83 (k 7 14 0x56549504790678f7415ea22a908f46ca154b7211aa9d48a1c4af2a4cb5292222e8ea11f8d91ea12257a52a531916e5784de768586f1b435623a88ab7d5745ccf41e2222eb9a6e8fac47594b4c8caa2699365b8d31fc8d11e42d65494a445e0e9b588b1294bd37d42ab) (br 77 (k 6 13 0x444d5296f211eb1b49e421679879a658c69cc66e37cb7a1852cc63f2946440aa4294613ca3222eaca9244b7c9f588b155952444a56088d444b13555e1318ba229dc1d7aa1) (br 74 (k 5 9 0x1316063f2941c3490311354a51aa518a55d95255852a3c6ac7d5ea1) (br 71 (k 6 14 0xb74648caa44c65288b4c1772522e0e578b16f99e27aa4a630755c5760e57cdc839076795e8b4ce4610e9bc8e82a38cf43c2a64b0797846a8669286492247929642a3f192225eaa62ea1) (k 7 15 0x1be7755cb70a157a1e28dbe21cbb418b12a56f370a9878d51264f95f2969a321828d1a4a5106b1354bd50c7c699528c83faac1ae324eaa2548fe51a1cd3156cf0a58c9523f9629f2ed422329f28d1307)))))))
(br 87
(br 157
(k 6 13 0x50b04b134c5baec5897a69a6ccf1934ccceb5afe4ba1e0fd678ba6e14c8ad449bd7c9b92ea922e7f9788cc952d4a496c451510e8bccdbebf12e29486ab57e2eda65e90d53d9ea7)
(br 152
(k 7 12 0x2dcd30d350a3c34e6e4e92d43cd3a2a531f0a14d5296097a58a6c8b8a992a724b50d0a6bd889114e52f1bcce34d514d529569375bd294358245d3526b294b52545511435bebf0ad5f9a66797aa72469697e378a929556445414d4a5a2a1a43cab2fe52cb)
(br 172
(k 6 12 0x43d0d4644d97eb111965962699765fb540da46a3d43609a6679112948cb5446a32c137d7e354d32f5365bd6127487a5ed56594f4f)
(br 177
(k 7 13 0x91982679a45e9aa7d25abca321966922519b48b4db47d2973e265794671a6d0cf919378ba329117e6599e7f085a84bd2c51e699235fad659d970f0a529eb3a8f0f2dc87cbd96589a645d2f14aa75d92f29494ab494a32d532d7e21e2a5795265a9aa5252b2d9f45)
(br 182
(k 7 13 0x22f6f1964d97eab14134e72a48c18cb549ca669692d43cd38fa876109734d7e4d94f0d2724e52f54892a72a9a694db28ea21e8caa4699a8cb2ecbf37d2f33e2229a56afcab42d0d43d2d4654a14252c64916a86aafc9b29d6345)
(br 187
(k 7 14 0x11f26ca714b4e533979bebf1235bd56b0897a4a9952539465aacb06d224a525cb4a932d14a6ac64465aaab659626991934d0f29a4450d2055a4654acb1a686a9d9e1aa7729d762b4670975494acb3557f45)
(br 192
(k 7 12 0x23c4caac9d3550d22e91a5f8d222a691947d237b162508ab434d548da45f996679fc50936659625e99e55a8cb09aa9ba1b0f094a6b0f464529432d65962698a129d76294a1222b13557e15a52942cb29d9f45)
(br 197 (br 162 (br 103 (k 4 7 0xd343c6b0a1a091721cb78ca1ecb1a6a7) (k 6 15 0xdf4442244b97e46ab49ca9aa58b90e539511fececb2c48ba3243ace5f962d522ed311e539115f9aabb0a565936b7)) (k 5 11 0xfa1f4da4d5234bd223fa1f1761c435225857f87a5c5d88f4bcdf43d7f3714aa7)) (br 202 (br 162 (k 6 13 0x11f26c37a5a8c9565c4873552e4a51947d4a44b2cb134c9ba9e97889354a58f8a553aec568cb354ad4b8b1448d552afc1a7295694a1414450d4d55aa123ea5658a3b4d4ecf) (k 5 15 0x2949150a3d4347c9b2f4d32c4bb12f4cd0f9bace4be2e4bafccf2de5693a465aab0b2c4b99ea7)) (br 162 (br 103 (k 5 9 0x46442d5a58b4d0f1ac4ba32469562324cd05114d5422ad4acb1425894a94a1aa7) (k 7 15 0x46ab4a50a6dc4534f5520df0f464ab4c88d2ad3a25c8b90e4bab54247d2d4a50f4350b4654acb1568c97ed526a889aab123294a6a8bb4c8b8a18f897284a5539113557ebb23e294ee0de7b2aca525d962c536b7)) (k 6 11 0x47c9bade86afc9b32c69976678d5658cf539f4304df4bd7e6a8d5659a65e99e9111e8f8ab5bd9637d7e4354ea5)))))))))))
(br 82
(br 157
(k 7 13 0x16e6fcdc55902232c12dce66a88154d4517a439beab1ccd5509122852b07086a85826c97a9b15650a3225a8cc1c8ca6f175d9622aca15ea9c5baa28c9362dd1b5489cb54568d6ab2748396e97cdc5bc6d318b9394bcad3069e1aa55a8b17999174b5190a18cc6c435223f93ab72b54e26e98c5d2d4a51b1352cc55bebf)
(br 167 (k 6 15 0x2a5512469ba1ea99538fcd5431194b50f2326fa1e9ea6299a5a8da5eab11e6faa59622e8fa9c56a85764348d9196a95b1721e8ccd57f45) (br 172 (k 5 9 0x273414d50b4351b4a51914332ba55d486d469a284bf60a7331) (br 177 (k 6 11 0x21e8ca0ecb33cb12ec465558b935bcad641d1b435be53afc839be5f94eb590f1571b94af237d0f4a66a4a45357e50d045e9433726f0f8b8cb1074e62ebf5e64731) (br 182 (k 6 14 0x14111ba0c8d172824eaa735142156366fab8a6acb56b3a5051943eea43e9a4650f2adaa589191579c95b1729254cbd7e2fd194b57745) (br 187 (k 6 10 0x152a1b7c7d29d6b2a31748ca6aa64ecd48394e4348caaca914eb7659aa5892d5d856c5d2d43d0d4657f45) (br 192 (k 5 9 0x13519e5357e589771717e5896e6a99edf17e43dac143372a32343e2e52c2b50d5fcddbe96ad731) (br 197 (k 7 15 0x43ca725a8c94e5490d46556cb0a137d6e55b54b111f5694ebb1394a4a965d354662ebcad65ed5f545be53afc25e8da0ebaa9ac4adc4a936458faa927b3550e8221f574fd5b2b79750e2e43d2db58a1ca44da8665d04a1c5dbf31) (k 7 13 0x11f52ca92b6a9a53351962ddaa465765fd1415ab71dc8f37d962ac956796214d8becca6a6f3337d7e1be8bafc3c9b2ad32c5f9973513d45d335f92aa954662730ab658a7679764655136a56cd57e252b714e65cd55198a1c47e5243d41918a1ca56f8b85591254b2cd92c45362e9aafe8a9b)))))))))
(br 93
(k 0 0 0x0)
(br 152
(br 67
(k 7 12 0x2a46ca84cf0a90d65399e8d5fa5240ab44d55156b2c3894d509124a4895692965af42ae6aa896ec116e565390fe89365295e92a5686f91ebf29cad5485eaad5306ca34bd2b66aa8cdd0d4a58237ca72ada69b)
(br 62
(k 6 11 0x40ab495274a134cd90d94a55a44942bd0f2248e2c517a94b044a58a6c9a643c7f156478ff0747ca75e86fa5d6e41cb737d829b)
(br 57
(br 77 (k 6 14 0xdf23c47aa44948b5760e8f97e6fb14445354a58a56adc88a6aa0b642de4a99a9ea385766f3b2ae0e8f9be8b91f94b049da528b956d322e94b2c364c15b8fe2dd2e2dd7ebd) (br 101 (k 4 8 0xa2a5286c3d6915a5e88d54a6b4152d2d) (br 98 (k 5 7 0x47c3b92f4f11b45ad683d74c8ad250aaadf26e6fa3f33) (br 80 (k 3 5 0x234691d4c112ebd) (br 74 (k 2 2 0x544c1) (k 7 15 0x1114349d364ca3889325d5a23471608ad1c4c16fafc2b4df1fd7e2c4ad5b98238c1c2fd5a5b93a4f9b2519827711a2ad5a4e8ad588b71fd7a608ab679464b9be8317a89025d7eb72a463589821452d5e8ea8f))))))
(br 52
(br 77 (k 6 12 0x1474dc60a5c87adea3a7ea1996b7266305114e66ea7a7ebf0d32fe529cc7ca78d5cdd45928d332e830728232cb7878fe69894af4b7304d34b929515375fc5c1b53d4b5625098a5696e4a52d60996df) (br 86 (br 111 (k 4 7 0x26e8790db1a77294d4a1) (k 6 15 0x28e8f9849d2c56e1bc716783633cbd32d8f69483d8c031c5371b9292f48b412825316d88b12506ca1bd1a8f88d9a9625e96394c5d33)) (k 5 11 0x2849d5e9c427a96e257e4e9b25e9746592a679424b946559522fd63110ab5f8bd50996c1)))
(br 47
(k 7 14 0x2b4c510d19449568ab5498a4cd1760a345f9a66796e60975291522a66a949d42a4a1953295692a21aaea3f292358a810b725d5614c89364c52b51e2a50294af4252a96295a6c9a6102a95f8c528cd95b84466e8d54c8f43529608b716e8f2045b94eab14f504a78396e8fd4c5f96ea3ca57a9b)
(br 42
(k 7 14 0x1434137c5095b172361828d3290286ddc30622ac9024bd2358a6a2fe829488d902a9365295e8bf32c97630d3588ea4697a0caa91e50286d3c2eb3215c5a2491ba98b14d48d328c52f502868a794cec2c51e23d1a3a86ca3d7a18a6997e96cdcbd26e8d3285766ec532cbd4088d204750b788a468faf44560f3ba989a9b2bf32c88a8ec5a290f5044bc8cd3948bf37e1a9b)
(br 37
(k 7 14 0x1074dd1f15a5f996298c34f1292a57e23c956c99e2b57a2f54265d041ed7a4dd692f4ea2a47f25d1a408cb94c5c549826588fa5244ac55a50b7d3323e26ebf13f2b8d63fc1c9ba7e9aa470f2531f9290720e69cdc9f2fd1fa784796ebf20ecba091f998ad32cd3304bf2de2e06d5f9a662ac45fa042852d589565b8f6659d5be9b)
(br 32
(br 77 (k 6 10 0x11e1fafc948c2488f2c52b46295a65aa4d912d5886554cab4351ac106f87a3e8394e1b307444cb5f96ebd) (k 6 15 0xd92a4bd20e9b897a3683d34ad1c4c137d7e37d8a13a8b37d9645d4f6318a5eb6238a2260d3c2b4715f85b952bf41c7f33ca325d06448ee152a8afd2a628b73154f3b))
(br 27 (br 77 (k 6 15 0x9312e4aaa4a10acaab1748d353c92d2b5521ee52c513b4d5292358ad336428c9162942569b2b7252cb0bf2ad0f5a52d11e96ab56223d1746b049298225cbf29d5214f379c8ab6ca52bd) (br 148 (k 4 10 0x6291a1a8d982bf50ccb29d3b) (br 94 (k 3 5 0x47a6e55aa45698ad9) (k 6 15 0xcb6c88d3cab413ed988b12b2ab29a8f2c5304a919e5b9825d0a16c9527508f5f9825256956535445892a58a2ac6523d0d0a204d243956ac45f95262ab281)))) (br 77 (br 94 (k 6 10 0x43c83a3e5388b8d653c1d7e3056f3717e5396f6f14111f254560e2fd154b54e5ba3f5315d4f565b4965aa8b750e8329) (k 7 13 0x711624b8da8f2842746d4b4935889750b7c14624ac67248c58c5c6fd6446cd4f244496ac5522c55315c9f1ee52c512e26a7918441c9288a458a315424d5114a55ab711a88a82d910788a8e8b8a9a0a6a94b2c468df06f6fa0ebf58b4c43486e9447a1b915a455cb447ab56211f3754cab4351ac1)) (k 7 13 0x2fc2fccf5e55d83a2c2dcad3057f1718a5f996a71623ab7c235522055a628c52fc56b4d62444b16084baa4d92257b4f17e53a2e6f8ad102c5146b1162999bec12f69f7711753c35cdc94d6d7e0975696e60afd06a18a0c6c5fcdca0d4e0e0794a48956952bf274a117ed92a694b3c509a6b4aaa96b154f3b)))))))))))
(br 95 (k 7 13 0x41c67354df3045e92a2dd0758858c1cdf5492d608971be6d0d6c111de4539194b6f39d15237cd51aa65224d647071244b75e925354b76c92a41cdf548549ad820d244af4a923d54429070ac536a84492ed52a5be0ae9741d6e2348bb5582a111945e0e2349f2c62a9185d2142b85eb74b88516294b7cda163372ad2960b1455cb729e6f0d) (k 7 14 0x21e6b1f50d20e8b92e6fa9a54c8743532a1083d3d3f538fe4f89741e1e4644ba0487a32734a49d6fb14d93546fa1ed310f45ca6a4a8b8be2c62a91cdca71329294e8bc1caba8e83a2f436293f37daab714f4fc6f838ab25cfe41e1e43c6f4dd435b9074b441e9f372dd4ebd))))))))))
(br 131
(br 92
(br 132
(br 145 (br 108 (k 4 8 0x6a9633b4bd254c48eacaae93a98d04bd) (k 7 15 0x2630d2771d292989394c6a24c5451c8c9354bd26931bc9172f499589570ff45309394bd313ac7c5a93e6996e34d63471394bd318fa6a8909b57ca92de3ea3a748fabe3f869d8c874797b5149d2d57e23e47d6d3ebb142698b14788f4f96ec5)) (br 160 (k 7 13 0x5b672c8a322c34b50e7b1f46c2f4c9b0945c4cc462632a48b1545152d67229ec6c5c8728c58aacbd9e8bf61cd32a3712f4ab93c74154bd17f8f53cdf57e7a2eb31475398aaa2adcec9e9495753d8fa1a434bf274ab3262a1573d5464f2f22a2378b0bea7d0e7aa4ada2f66335) (br 140 (k 7 14 0xbd324a8b54284c5adade49cc55cea24ed256c89faa3395254527343286a4a73278f82ad3ba8922816c5892f5919ec7417662d85519c91d52e769ea6347062ce53b2a33d8ea62103394757d5e932649ab170c92f6625c5224c54335) (br 105 (k 6 14 0x12717a478fe5b94e9a9932f25f53236a791397d1c5b66a9c9653253598c5c1029ea84c9b09622d6e2a892f16b394f7224bd354e53dc38b9cbd354953dbe85ea4b3d2e25e9572f2a2b896335b4a4f1d) (k 7 14 0x932c4c513b4bd1d4d4f226335477222e32547d1747535be92f47535b98d54d49ac76d2bf054c75355fa8418b1d2653535696b522a58a3e4d5255597e50d351264d996558ab4fb169624b35cd93526a9884116cbf97d2f222774b54d2f45c92cd70e495355449ada6fa51d174bee64bd4745c8a98a92cd6bec9)))))
(br 140
(br 138
(k 6 10 0x13b54c98a76a70bd1a4c998ab35d0c189ab24fe6254491305319db7d25226324a79dabb4716527d0d4e67741)
(br 108
(br 142 (k 7 15 0x9b18b8bc7d0f27e5e85b8fa9c671dcb19367f14e5a9261d542494b54dafc4945b4285ba587116e3e4da3c2d8e20b4432c74b26e76182b522d253aa7c5b94620541304fa505695c5892a2b89d4510fa218a2812954248860d75514f54531260a7b4148ca2c9cbea8b398f850cf49ea15391425fc7c9b4796b5761a2ba5396aa091352dd5c52baa0aa25d0b52ee75393066287) (k 6 8 0x27a56a2e9dd04369d48f96750c92a867647cad9193b2d61ad528248a624f539515259d89b2fe46bd))
(br 98 (br 100 (k 4 6 0x7b2768ea469f13b475464f94edf) (k 6 15 0x5953b54d230a78fa9e3b8a316d1e3f93e879be102a76989f97689a7ca745d6a1a63297ba555c74ac9a68baca5aa644794e262751745091e539a6bd2649f6f87b27d535bd654f45d1a498af66f35)) (br 143 (br 145 (k 5 9 0x5444dcf4479a65f93e8908b43ae28b95c6f9926128a9aa727529ebb) (br 139 (k 5 8 0x14b4fd5b2e7472e6a595f5cd0e57d1f4f1aacd14b43b766fd1531) (br 160 (k 4 8 0x5145c5b9c6971a8a7a29d3dc197b1d) (k 7 15 0x43d39bbad74f1434516ba7cc4a59835deba2969ea1d271ced617ac1a9e9e29cc9308c7dc4876e4b5af51629e9fa86a732c9526ca309b23d6ba79fdbe13d526d6876e5355dc9ea7f83149d08d5c698d44aca9edc56b1d28a64d7ca7a8a17b5d53c8b2bab5b2ab58ed4c6ee8a988a5a1c69e0c53af63b47)))) (k 7 14 0x1434c44c7425871a44c749bcec4fc8f8ec5c5ed0448a82475415095950662215355051747a1b3d1318e8b0c75531ed37a3a828bdbc245419ea6251d4145d1e86d9437d47a191e86d6c3363aa088e932a0b4c3f92251b268f512862167e215659d8859e853a156126f3ba386a9924ce3451a1561a093f2147f2a2b2a7abf10a8f8b847a164650d312be4c541aea373d0c12871630541a1d6e6abb)))))
(br 134
(k 7 12 0x8acee828ead228269c54c5acb2450525589275d959594c96291d247474eea21933b8acc4a5951a089da8ea8d2d6923ea3aa3418e91f51d1597ce448cb5a4a2a3064aa890f34d23185791a74f32ac1a7725272b529e3a25e9dc954f29d62d9)
(br 138
(br 108 (k 4 7 0x2732f4eca4d7c4da86af9a7414dca0a4b0f) (br 156 (k 6 10 0x22ebc93292d2c5fad2496f637d472d2c2b1a4a17f4356d259dd053730e3091d2f49d6f9329291d49682c924a5053d2f4adb48b6d3) (br 96 (k 3 5 0x475654d46521f41) (k 7 15 0x11f265252f6c69352c6d25e4d3a58a1a2e8fa7f1d565474ee5a2c4bd4b458b4e6e575595e49db7e1e0f64928c9daeadf5749d97a6faba7125acea6f1764a4b312f2b1a769285e9c4ad0712b54a40962649cc4d4d356ac3651929f32e6341))))
(br 150
(k 7 12 0x179185494e551594989827505d4e66228f31545498fa8223f414e5315944899a51d4592a7282a8aca51d65546726092351d1f98aecb0a921031f46c69d1d519c89cd454798ac42d6724c5618fab6a889ca9c9f64b144bd3b31592177235053b9ca6325)
(br 152
(br 142 (br 135 (k 6 10 0x1612a29eb1424d0e655833a941184df29f255ec7c585bea78c2a0a4ab129ea096a248bace982306752f64a1759d306ded9) (br 160 (k 6 12 0x2f42f5174ea7a30c7c27e3e9317a2f67aa723eb1276b193f5b4d345e3ebb1a6a1936b18b1a5a7f472765ea4a2e982d9) (br 145 (k 5 7 0x151364bb11e4f8c34f1764f98ab523e5898adf14b54e3e2ac8f2eea325) (k 7 15 0x1650e35128e9b3148f9b22dc5da1cab2f46f92ab1b496a21d922d31737cb5574a8c977214e8ba4a6fda44794ea110ec92d75e58d3f50cba8e29cd1d534974a25ea1b649791e6fd1d1f4f736625754e4a78e246f129caeb69c8b4cb897a438b5c7d514f57e4f54723e874ed6a2c4c5559475bd934b)))) (k 5 11 0xb1204c91a697897acea7af4c99193587a962f5ad636831f16d2f527a0aa2d9))
(br 108 (br 142 (br 90 (k 4 8 0x123142c8d24c104dc9cd343b2a9da2f41) (k 7 15 0x14956539494a5ae660d714ecb6a8654c5cbd5f85f9fd272897124f834ecbd2d88707d2856e54a4ea1afcca1437145d3b2f50649c9b50d6d3cd0453e729293d4e525b499128445e7b695e4b4b4b25a887521d71a488bce52f496e624a5d1cc47d3cc28a192ce682d30bf27d1f526820f25d9a71f312a8afd2f27e4a34e9f2314fa889fdc5832f53ba0995565832f64b0f)) (k 5 9 0x17e8796b3d5b48ba76b113a750ea438a19da2ed525e91a1ebd)) (k 7 14 0x32a8bc742ae3abb0a8d0576585172f5498f8a0aec2d33557e82a8951b699a5064f1f9298ac92469da820b1a7d05235163e2756d2b541a895954e7a23ec8965b89611449eaf25e98aa1b48a39028dda4b9d5d4558864d5ea2d30b1293715952f8fab646d539ea8ea8d2ca88c14f551928c56f96b2314528a5a984adada2f6c21496daea7492e844087eb18f9b528658994956156da396da8d063b39))))))))
(br 98
(br 132
(br 145 (br 88 (k 4 6 0x4e486d6c436a28fc948da1a669c45591e95) (k 6 15 0x566731d3248ea4abd4d4495274e53b8ea6ab29532ed93511398e97a64a6a326a26123a3aaca4c9927119238dc48ca3686a8e9da8a9124a46d0d6497b3125e93965989459ca7711)) (br 140 (k 6 12 0x2a2649b233d3b5096148c74b2a648e922bd181476769ea73474c44c97937d4264b02b885d98cd44c551a2ac2649315455717) (br 170 (k 5 9 0x1319da8ec90e28ba4ac0aa2b89894945d98cd456d5192a2a9c867a74a8aae4e5b66311) (br 105 (k 6 11 0x4e54349c8695658c99a2cbc9ea728993d8fa3698abf470b1246f21cdbe2ad1b64cd423d452ae5e89a4f111394c636b995717) (br 100 (br 175 (k 4 8 0x9cd4d6f5846524aab46d0d) (k 7 15 0x23aab2fd1b43424b615bd3a495564c63686d2c1f46d2f556585535bd3a8da1baf23a4464a9ce94a3a2e1f5564ea1b9b11d1b4bd558914ea3686e445bd564e9398da1b872729aaa22ad1b436d37d0995593a8da1b73)) (k 6 12 0x4fa7488de443531469111b31d5091dd288dc5c5ec451dc88ab4370e17aa11c4792a44dac6fa445170e6b1d2ee6565350e26fc7511b4afc0e24ec7565265354449aa2286de696b5))))))
(br 102
(k 7 14 0xbc912b128458942a91426088d34c9115992b52c8b0ab7a84d211d4d4d2a143ef214e1cb06b7af28aaacd30731fd4528ea223c73206b6a1060a3cab274d68d4c95134d0f454205435b54c448e912488d2508ab304691e4892451a22a48cecb0a8a6f853a3e6e28d458d93755cd5174c826542558c12451b510cf2654246d6e2319)
(br 72
(br 136 (k 7 14 0x12d48cd912a658c95ad324dd451949d32ca2a9a9bc354e232a733e9e33d19515655ac9c4f92a6588f33e9e2750d539452750d5a9236fc74534dfa292fa99794e88ca9d97119a8e0ca8de45391e5fdbcd99bc4cc1ae28ba9a2748cd159e45db33123b15) (k 6 14 0xa2c7561192102b793a8d97e13b6146f1238b248db648dac2a99126cb063b311b260931265930d09f1e66ea9a1a2b4c198a8a133352f4c91931789a4e08d2f54264d84649b3893063b19))
(br 77
(br 136
(br 138
(k 4 7 0x1170b19b93a27f25a9cec98d651d)
(br 108 (k 5 9 0x2d49912e4f91e91d3c43676a29459ba622671a4fd37c1aa325) (br 178 (k 4 8 0x15911f3909f5a9bec92248130499) (br 183 (k 2 2 0x49d31) (br 188 (br 152 (k 0 0 0x0) (br 142 (k 3 5 0x8f3249d2ad0d) (br 137 (k 1 1 0x137) (k 4 15 0x4dcab435623d93ea9e04691f5635b55953c8f)))) (k 7 13 0x45c8b9fc8b95c8ba4cab8da51a9ca29779b93a86aa6264a768d4f9391e2772529cb58e84ed155389d6c157274ed139288f4c94e6fa628be5c8688c9935b929325393b475316fa2f8d13f54676a78df2d63a5454f93a6383))))))
(k 7 12 0x286d291c752d4dc45cab54d9247d1747496de53b92cc44c592549331526250a46a89330d22a868ab45cdf8eb04508814c44948a5aa84df8e88ea84df9a90d43ca32d59217b3b11350cd52349d324d48147583190c95348f51487a763a5e93213b1d324bd26646d9))
(br 137 (br 52 (k 5 9 0xc9264c1364649358c9b216a45afccf32c9f2ae2273) (br 47 (k 6 10 0x16ac91319aaca409922d4ab23d458ec6437ea2adacb1136464932265820da3fa8b5156d658893746db27d) (br 42 (k 5 8 0x4c4c10c93063a4cc64264c9b284f1eea2adc44d90ab2a62244592236a71fc8f6ca6223d827d) (k 7 14 0x56d6f5968a98c44d945454a62a2c6416aa18c8b5648b5609b31d1024c992388c998919564d9265820ba4b5326086d64d4447a5aa2d6c1c53240d949b9192151ed9889f4364b1a2a369b86f1fcbf558bcc442ae22a8983191c464983313e8dc2ad921831d8c83dadb515945f99e4fd6e226c9315444e89d559931123a9ea2a8ca62a8b644cb04fa4109988a2a608998c9926c8bd0ab88a4a8cb24c1364fa4b)))) (k 6 10 0x2c28122464c9485144196491c45d6495146e4b3109dad92da8a2a2ad9311065da5562aeb256c958cb04398f254d1e45d3aa2a36d9))))))
(br 86
(br 136 (br 138 (k 4 10 0x1962f65b99e652049d48cc49921ecd) (k 7 15 0xcd14f335132c6a7a268fb78b4a32ada453b16313232cd19b5113365a293b51448cc4a6dbcb7c4d56232cd86b3cad9aab284eaa4c143a76989491e51930447a859abb1825396e5e85146543c345a8c2d51794356d43a74379324d9cc2a2a0b5444af29d4350e7d1c1a0af286a32919391e5bc5153723c2ea750db7a444eaa68691f6517a9b988699cc69a3c69a74d52a29caaa98cde26d9)) (k 7 13 0x16292cc5391495889dd2569a0a73152a4992624da2605b8e258b54bd9da6d1392858a5f274e53186b645c6763d899306ca1b25dcedaa4c49b0cf29cbb938d929cbb529373ba086ab644c89952b3c2151f52aeccd9184f51f454936453291505310a567976a114a66b066b19))
(br 101
(br 108 (br 96 (k 3 4 0x9b2371d44ca5) (k 7 15 0x474a544c4d91a9385f28f3f43d2f4b8de25d2f3b90949d134752f3f8872949b5391349d9eb51114be4e4453609b514d592a6286d4486db44956b4f68291c9c48a1a6ac663a13a9f2324d99eb523aa184854c448cc7626bf10d466229790d23421d176a8ea46a843e936b52a63a4348ea85198488dc744e91a48953119891d4e4595b5554c5194554ab7)) (br 136 (k 6 13 0x44c459924f9465396e4957a54a7484a26426b64256eb2aa22757b4524e899824bede4c49925519306caab43464982356124b50f66a3b15) (br 96 (k 6 10 0x4741d66289a3b154342ad3545e3293a1a92849cfa52aac54a4f1b2330d8e83b93e33aacbf21e26cf) (br 100 (k 6 10 0xbe93a8dc750d14246e62476320fa38cc51984889d464a86b3c97825a74d54363a1ab1da791d22484a748cdbd1b9891d93c7c97a6a89a3b15) (br 132 (k 7 15 0x13514244b3ab3a1a8cc748ea4e3fd04a0ad32f0a1559174644cd0450933354756a142a52057e4d4a52648cc755252c17f1b2046b59e7ab6a634148d195eb3c5ea824c53a6a9192fd7d5a45096b418e9414c539918bf97c7c8ba825faaa4c63315) (k 5 10 0x22499055c7542a0832a856556d1f9a932a70a5548a14893544d32cf26315))))))
(br 80
(br 95 (br 143 (k 6 12 0x1491c4a89a7256c962435922d5492563253c743063a8ccc44796e3885bd156f43646af8a78b87397c24325093051916ed3232a4ab70f4b63b27) (br 108 (k 7 13 0x29aae8da504fa9eced1314523ebaa096a5391744c812c67a34c8993789282adc9c49d0e4da2623d13a2d464b1d08f46e3b3104091f535163a4dd1b6491311721b2a89c748d6ac649eade4964697c344695b4748fa08715148f5049b5899309) (k 7 14 0x21b0926284a1a9b2944c63a8691348e128c8851c4c123ea22a247c7513245092971a214713048f2a6a5a476fc18ab5148f27491dbef2cf2c2514c123c64a759f5b0c1214fa56d4abb11e45d35539766a91d4d43889f4bd4e5da946faf6129c89cc6662117a5935af9692d68309588a5355833d))) (k 7 15 0x8ca1ad311d4091952ad45b922a92ac16f4523cab8e93d56ccf8989ea3f192ac9eb229cd06125044b8e24cc654abd17a47d4a23655a94bd8490954aec266320714949a9e92537c9944c657acd2364ea6e8684eb34a55d89955b24488d35b91d295765ab64699b26490966ac42f487334915e5516789f4dd5113ecd4257711))
(br 77
(br 95 (br 108 (br 142 (k 5 10 0x2833d1aaa291f1929a23d1f1f489ca8d55148689c945b9824951f3132a219230d) (k 7 15 0x10d16b314549f937a2a962f25ea2b11304b12c30d9d93b5466325058cee4a8ca6309086a7a98cee4a8ad34515318c93b4c64a8aa134147c92a32869255451943662b189bc9531436b23568a21ab55064e2f61323)) (k 7 15 0x8ba13311124ac94a0c34326629ca6a548d58c94160860cc62e18254cc5490fe87c9492d66224c5354961235535536261823ecc4898ec5491a8296a1a43539455131a7174c5254d6128c886ac4894e51960cf452d2354e3a8ba2a8c886c75316488724b8363c5be632357c98c5e1245d831f)) (k 6 10 0x1023653a1ed4747d6ac91155449964aac2ad0d64ac4245512651155a3e4dd0d2ad62cd2321fd924ba8a4953d4566e1c53a55af466962b7))
(br 74
(br 95 (k 7 13 0x67c4454623412832306cd54b1434c19b331888a98a9118ca44889024493a6a96a60911304c94353d14f19488a8acaada3ec9304fb1d182589b29ea325453d9291d1f62b1313a5496a2a4b58f897a224ea7ca72d5b2324d98aa7a4f50d23e479cc3995498a1a9158c243c88691b09588448ab539630948855c2552475094359237d176091529e32a5) (k 6 11 0x5295243aecd30c9265115db34cf1121bed34652726592ab23a33e2248ad44c94ab70c92d4b748a12b1))
(br 71
(k 7 14 0x1524f93a609636309f1d5226a982589cc4749f6c98287048a1d8b11a73549aa2ad7a14539c94890e70d2459f62d6309089848894356243582a515f5a51b45d554c612888c1364b19289f296331309969826552bb33e3224499275b25292e558585398ea224c931849116694b194b4ab5e962a7)
(br 68
(br 95 (br 82 (k 5 8 0x23235522408e21c4df98c249888d86ac48ca1ac9) (br 132 (k 4 6 0x55af44097a46aa44352234ac447daab5) (br 137 (k 4 4 0x46487c74ae9bf150c93ea6325) (br 72 (k 3 5 0x1191be389833116b27) (br 88 (k 0 0 0x0) (br 57 (k 1 1 0xab) (k 5 15 0x1252d4a726260840aa4c9274932ac9f29d0e48e4e354c12d4aa2d496304c92fc745593e69))))))) (k 6 11 0x1114d46787d6496b13192a59531d0d35a956263195ec248c9a69b99e5a9b264a94911228497ab10bb545924895258a12cd))
(br 95
(br 134
(k 6 11 0x16a42a1248b64d513a489bec91565a93e48b043294e45484934889b25948ac414f1f4545a94ebcac6128c90929cdf64982208faa5)
(br 146
(br 62 (k 6 15 0x2f228a93411c5114c5518ea26d9152469aa3653d5ac642d622aca3a4297a475530919e6c9098fb24c1) (k 5 10 0x2745395638b24c12a4389345491113ad5324bd6c9451ac39b3e93c7d3158c251922aa8a6313))
(br 140 (br 56 (k 5 8 0x23a8994a22ce7531099aa82366471b1b33713e4994ad5) (br 38 (k 4 8 0x5ea3a40aa51123e8ab248e9aad90d98ea26c1) (br 32 (k 4 6 0x4fb3ca747c54a3a6ab6515) (br 26 (k 3 5 0xab2d44baa49f23ea5) (br 20 (k 4 6 0x29c5a94ea50c167a3e8a8c1355b27d) (br 14 (k 4 7 0x52a6e730c96794e8aaaca08d991c6cd5) (k 6 15 0xab16aa514aa711530485444d5296da304d92ed15bf945356b6424a5a48d9898d94566e19cdf214a090b1b2ad4e7d060952d914a5b982cf47d153e8cf2ed15222d9aa8c127cd92a67a11))))))) (k 7 12 0x5ac7416b41555526cc24c14b40e640c54e247d156084ea371d6c8a55885d1256113b4d5238dac2718494515260993152ecb103eaf2714ea8a9bb662211b8eb64b10a5364c9204e30919f112c8c92c46c9631d09d38c248ac44cb31))))
(br 134 (k 5 11 0x529024e91d4ed6a48956c919a9916a48c446493a4c922d91925b99e3259ab1) (k 7 13 0x1412956a5ec251d4b45a9351c592425522771b275151c5b2969410f646ce2c98e915594bb3662258cc45b9924c87d5a8a92d52252888aec3ea22bd334a524499a285ac4c91294cd9b8c9584992445d9b29ecec9dd1ca2a77418d8b73345ab24528ca9955c6488a6a8f869b65192a2c919269c7e3a2a288c76623248c9a6d9899621924bd2cab554d32aa9ac661254464aa499156a8c45094659b25))))))))))))
(br 134
(br 95
(br 136
(br 103 (k 4 9 0x4ce4ea78ee53c4c304b7324a15949f4764e87) (br 111 (k 4 8 0x112a68be919833354498ab329) (br 151 (k 4 8 0xc148eded92ecaf2473312798ad329) (br 167 (k 5 10 0x4dcc4af2366a8a1b64b12ecc56092e4ce9a4ce6327) (k 7 15 0x4d9e46323c879998a5d84d90f3394cc411e65cc666af16554667132aa595294b88c9539bccd8216560d6754e6692cdcd34152d9885dad465b265754dbfcce472713325e269d899b047f2672325e4f5f0b5495414ce62a28c125e2626ec126eaa9364bd344ccb5494979bcc41365bd0f3799ababfc8e4f57)))))
(br 151
(br 132 (k 7 15 0x11ad5314df19e3551b0ce8f37ebe5055fa198a69d9c23cdfaf9a662d5c2be7f34c8d3151e4f6364a5aa6fa5c698d36fa96a198aa704bd7cfecb1aa929972710691b5e1fd2e2c59e1fd6f47ccf2595f14b4d2accf28267ae6a592eee29cc533cbe22a8dd054b9d92350e4eb7) (k 7 12 0xa533d1514a47a2657cc424eb70df48b16522be72a0b04a12522832952a92bb9418a8b760a4634d6d2dd2798ae425d1d6aa36658cf469299398ac91824dc7d0fa69898a1274ad0b798a268b61c56a9c4594e8fd3d33489312632926291ac572d9))
(br 157
(k 7 13 0x15a8da946aa372316264d34ab9332d6fe92b04aba3692e5c5fe4660e2c60a9b4326264a524a4bb5a8b746d4da08a6ab4aba9ab75382dca74d95f2992cdd4f28650539305252b69ecf1575053760919505aa5fd6f0f)
(br 130
(k 7 12 0x52b3d4124ea0aed1f23e5d94e679231923216a891ad365bca448d3d4e94e5d93193a9e87a3eb91264e94e4a63e5d91946c7f67b24a1a725b4612d4911f4a7938c123e9e26c9146c8fa28cb354c189849d4f13c8b9cb0572d9)
(br 142 (k 7 12 0x4cca731529192948b1284c93669a2dcc5325196094b183194494d304c9465495053d91c7cb3aaea188c98ac1a7b3c315196095721c97478c1315be26d196591934daa48d6b52c3993643ccd6f0f28a27aa1b0ac9b04cf8ca4727) (br 160 (k 5 9 0x24b1f4f51526e92a36b12eccf09b2dcd34666e67a1e48ccf4ce1329) (br 148 (br 132 (k 4 5 0x2472733c57e868fa46df) (br 143 (k 3 4 0x14d304cf0a5a699f27) (br 111 (k 5 8 0x91b4a2a91ae51918ac114ba9a4687aca8c8c54659331) (br 147 (k 6 15 0x3542e4cf5ba869c9aa8c996649575ad0f60a2c336aaabea9d5d6b60a72247575adaa1bd8d5b996a1ccc354a56097215e52b05434e4d558ad4534cf5b996a7) (k 5 11 0x12345421d4d546aea5a6610ea6adcabb04cb50c609925895f259bcc450d5f54460b14d39bc4ccf))))) (k 6 13 0x2be9a5356eac95a8da4ab116546d62b924e62b246499e535592b4cb324d546e4e35572d91bf1914d294c932cd58f9bf09))))))))
(br 101
(br 135 (k 6 12 0x115142988cf47cc5b0ab2c95055124e6285296e9d454c55cca49382ac972d65281534992358ac124e4148f4d862adcab2d63a2d4ad15acf89959355052d572d923ea5a6eafab2a3a8319) (br 111 (k 6 15 0x409223e9238e94a22a9b4666223626465564751362b24988a544cc564a844652991a622662a52ae43166f1111d6291d44d9ec11924bd5691a3309) (br 103 (k 7 14 0x52c9d1347541029abc9391a87b0ae65288d1fd0b3155f55ceec90e260a82992825846564a84294c114b2948e4e48e62305278ec6498860ab4aaa0b6126653b2ea1c664e8ec4415a4f94f2743a6241626d916ea898a93a3309) (k 7 12 0x13117266a7c6f2bc5052384972888b9325151fc8d29d0b579832f28e3653e8593a4b5193f92d97825a82cc5569f5bd2f538a51726b19758592849729d1fc2652e4a66ea757c9c5c95a24652a7515578de454d943837abcfe2bd1e212a0a3294c8c84d34a54556e2134d2324d95aa54554f1f))))
(br 98
(br 103 (k 4 9 0x47c96a1e6498284c4d4329c8c9a691a1ecd) (br 135 (k 6 15 0x4764a9796eb11362e89b23e97a2638946b5494cd5893b4cca44f9565b9313a89eca5514093258ae48ea264bcb75cb646fb2519) (br 111 (k 6 13 0x5b9473723ca7304a112f53b2460c744b94e5698313142cd1922a359304a59373147d13948c148e3ab904db254e8ea325ba4709) (br 143 (k 5 8 0xc92472947489d348ea2aa6adc9396e7f16e8f22aa7) (k 6 15 0x25d3129f4d2865388309a9494d1e4632645aa32a3ca488ceede9b133939075f334b919a8f9b88899a5ccde5eb7)))))
(br 83 (k 6 10 0x16e67a646699eb110e48936d91424bd6e4749154469992a5232a7d6d158f83fa324bd1f6993166ca48a94a94c2c649a634d4b1d6f892d6c97cc64eb9) (br 92 (br 111 (k 6 9 0x26c98cdc4fc4d1f94a2444d37949374be8ea0a47150a52dda65089b27d929d15e479a64f9151dc874d96f0b) (br 91 (k 5 11 0x8b4cc995893a6c8bf37162a1a3c8289ba7d0655a1e9b12f9194a8a9831f) (br 135 (k 5 8 0x1194f94669b54988d394a8223e472513749e4a60abd2f) (k 6 15 0x69a3d131238c936122279169bab8ad8d691d3d1326e8e9b8ce24a97b2505284d35787744c9b20c64a468294269abcfe2370b26c7f2bd0e28494c14832bd1f1f26291a2613ea795a92d6c82b063f27)))) (k 7 14 0xbb33c94a4e9791367a3e44e2a49e164c4cd2166919a815348d4491f5db0421749544794e682828cf2ec60a24d58c93aa119a6a9a647a3e13699c9d315b8a567ac4669765b869c4c8f67c4424e9b5ba3e67a26d9))))))
(br 101
(br 140
(br 83
(br 102 (k 5 9 0x1451fcf246aa48d91e82a65091be8ba4e224ca8d98aa11428493252a2aab) (br 82 (k 6 12 0x479027113750a1285156992b42fd5647a53890bf33d5647a6f7f1021c542849924cdd423a85a048f645414c68aa994142e6f3926e51d1f9aa5225e171b) (br 87 (k 6 14 0x46a052912e46aa5091029123c95192990468ea8164b32bea7ab7aa63253d9b91ea10814a46564a1220542b511224932ad) (k 7 14 0x8f444439569b91f174a416d6a3f9164284527c8d5054745d2327156948e247902449b21c48fa4f6137c93c45231d17a569924c8a9cfd3737d2751d2945d1d48c4c5090a4a9b22d5924c91d48c248fa4e24e3b24e1f23fa711399408bf2b8bf25d15be8bfb791fa991f44d27949270ae40cc66e264891be97455569b))))
(br 98
(br 102 (k 4 6 0x4fa8f0f45c3c9424695adf132b7) (k 7 15 0x5ba048f4a45b93e6fa6c889548b96e5f1a4889cc4b99ea3a4633e2e39c9c2dccfa28ae2dd1ea98b7949293495637ce71d14743c5f4b91e4f93693a6e4a51d6f88f33cab8bc4c37d2e5ba3e9384ca3a8f2ae2f0904788bc5a27175dc4795d3719dbe146df3b815c67a3b7cfe9386fcdd1f49d3e26515244d922d6eb9))
(br 103
(br 132
(k 5 8 0x3249aa0b3d1744e54a64d7447a364956146d424487332af4479571d)
(br 87 (k 6 11 0x2b4892a49916d245594c6c2810ad508914c94a37c4bc2d520ea65648a0aa4c9294ae324e74512e182ad1353d4b51d5a91737993290b51785a9b51d4b59251ca145dbeab) (br 82 (k 6 13 0x205292ad452269918230942298974cab4508e2569339d252264a15591f47e4c94a1623e878926289a9e44d4fa1dfc8fa4e6654145687752629394f49ea6285314d68b3924e98a271b) (br 137 (br 67 (k 3 6 0xb54a4ad2fc9f17e8f) (br 79 (k 0 0 0x0) (br 71 (k 1 1 0xab) (br 95 (k 1 1 0x97) (k 5 15 0x147446369495640a5c5f18c67156339bc559824c8975a97a569cc771ec7f))))) (k 7 14 0x23e7317cc58e6d9a9f1721c88ddc43aef4714551eb6a9a4694a361669e8f82ca051b2acb08b2ada3f2925255c5c2cab723488b72b6a7a451f39c9c3991e9485497a5091f613045ae74479579315694e2439dfcdf15647c45231d)))))
(br 108
(k 7 15 0x5acc484a6692c9c20c9b30a9e4596a2de12378fe2b4509164d95ab74390947c7c475095bb0e4b933282b54252593927af8afc9e9e2b48ea8ab761d278f892c9d4522294cc494c4e6ebf0ab2f89eaf90957d0b378a1244b92a45cab450e662baad7e152bf478a5262b926214b8badc750949d6f172524793693a3a475272c3315c85b93e47dad4a476270f)
(br 133
(br 63 (k 4 11 0xb94768e33b7d3f2bc7743c9723eb7) (br 53 (k 6 13 0x2e6378ee9b864cdc6f8babc83052c5c5711c7719d47579066fc3ca38ee87a6e9f11757a6e1aaa2a3a94abe1e23d0f52a1297) (br 48 (k 6 9 0x9723c9f0cd57cdc4b94a9badc30542528b2bc99b0f0da5aa46529831f0ee4392e4f91e19aaf9ba1e4de3e89) (br 43 (k 5 9 0x25c7721c4246f8babc9f0b51bd095055e4fc7c43e8e3ba2e4bb7cb7) (br 38 (k 5 11 0x21c8f06f0ad978babc9f4dc8badc47c3c3da46529831f06f57a6e23ca187a3e89) (k 7 14 0x52a5c7721c8f11e25c6f8babc9f0cd57cdc5792e52a6eb709729542238a52caf266c3c5868a4f612a7c7c338ee37d094b819b0e37c5c975793e9b8a1879174de3e890474ba6e4f96e8793719c872dc9f8f8bd2351d50837c5d371dc579368727c97448e425c9f37d422bc9f2dd37a18b74dc671bc9f37e3e15e2dc5c6f4dc7720c9f25d1243))))))
(br 138 (k 5 10 0x25d87129505be91cdcb71316fa2747262a0a4684c7c44e52aca8ea0c3c51e3e51e1e7f) (br 68 (k 7 15 0x2b8f66a99a50d4b8e91d336b250c9789c5c5fd436f96187d1c66943898bd4d55d33663370cd4755e87917184b55f93f270d58eabea98bf9aa46948b521e8e37d47338569465f26c5e4c9a586691abc949bc57936871728f35408b1d1a5724d4c92468a949aabf8b935105b0aea9ca37313366e474af43d4716a4cca64f1f) (k 4 7 0x43ca3cfc2f95e43a4ea3cc421c98d1e7323))))))))
(br 137
(br 132 (k 7 14 0x129314d9252cf2528ba9d1f23e6c8a15dd9e14db293e6aca511aab0e222a1494b9be9293552fb9911356d2bf0d99298a5c91722f2912a50d36aa5b45d536d2c9266949b24f5274a5318f854e632724f1f678679b3655dcb93562e53d1f4a5bf05) (br 136 (k 7 13 0x2632d414bbcdc988bd5748bd35123fca449cdf45d734de621655166337416669d0b2ad6aa2524a68b555cc2a5568da536964899a84ad4c5254a65a16b2746d634cd5f37d492cb4f82b3c4bd4f5391e14e5eb244b94eb56f89ba9d5f93839b259ec52be24ebfaa8bf9ba0ad9) (br 108 (k 5 9 0x2fcc94a49e8e23ea92305425cc14649aa43e528bc949898a25ccf8793d4e5292e60b1d) (br 148 (br 96 (k 4 8 0x4942f4cd82a4a50e3a8922e93b3cc5) (k 7 15 0x494c52b45154cc4414b598a4a64984988c2690a582a2a17a3aa9b31315927112a5698a929e425d278796aafa6e11dbab1256cc5518294d145611047118592890afb250f9284ecc44f66256aa60a8118a87a5a262c98aa4492a648e931828f6528df2670f51e2ab9)) (k 7 13 0x43e631d09ac7e630521e82c54c528e8ba3a37c9f45539262cf82b0433d1fa4a5a629722acb92751b98a1e09f98c7c4cc26e3e99a74ab98a9c50d2798b3c6797339828c14c51d15129d7362a3f2f19f17928913044d5beb5a67314962ac9)))))
(br 152
(br 146 (br 132 (k 4 6 0x5faab3f2472f29a324b594c7d27) (br 108 (k 5 7 0x17f2946cfb1d1928e89f3aa6c2d4a18e89d16b1d4a4eab9) (k 7 13 0x11d3353333c4dc542fca727d3643cbf2ad5e17b0f2ad9b2924e6288f2ad9ea12828b8ab10f2946c43a2e738e84e9024fc7c8ea824fca53345536544a2a4e9bc7d332869aca51523e99a855ec911b26aa1ca5330bd4d99b154491b4a4af21d276789b3358ac117ea787f17aa950d272aa5599351448bd5051d3241e66aa196e548c329129648c250d453a252df23e93a7cb76291d26f299985fca5413262ab9))) (br 132 (k 6 13 0x54d41283171895f9425a96b5d5a55360aa5aa52317a5aad2aa9422a54b4ce0a91adca0a0a64db44a646a5aaa2844ea52c982d44c516b4fd5b69d7e2d6a6afe0b27) (k 7 12 0x1730f364c916a6488759d172dd7e5acdf5fd2f25ec125aa0d36a621e5aae44498a43d3a5cb26c31d0a9315925a8b787989a0ca5271beb589b2c224cdc4a8fa9d4a59229a9d5084091e9ba528911e94b3d82054a4e614e8fb414cc5b95ebfc5c2957eb515e43a4e5bdad7305)))
(br 155
(k 6 10 0x15b94c9d49515152729e8a09b2365125052d60d65725043170f2de17113668a4e48797e62d534cd5f11938538998ac44b922455ca59b25)
(br 158 (br 146 (k 6 11 0x8eb3d1523b3914558d72b08816685f96a5ca063a19e5cc768209b42e1e5fa831d21e55b35832925258d4f5c90ea290f265365050f93b6437d294d69709) (k 7 15 0x11d1052d50f48d69173418e941585494fe4ea2b65394b4364b93054124f052826fc3e3a66a8b2923b1514d4769606b3651b295434d11b50906cf45682113294bc40a82b4c757e545652945a952529134d145585426c912cf4560b09)) (br 146 (br 132 (k 7 12 0x4bd2947c8fa4e4d43bd7d9e15e5fcbd274b92f49d1f50cf637d2fb9a2ac90cf2de7eab94354533193159795b6f8b54a63f4b0df53d4550e2222ac985a53550af859525b9365542df1694aa6510bf2890464986a226cca9be55a1cad9be5f9b262a5cb750867cfd2f0c54baee3bb7e2323) (br 102 (k 5 8 0x18a53a168a983112e416e81505113061e3055729) (br 92 (k 6 13 0x544a111f2feb68ea2e47d6745e469fce515304264c94ea2b410d550982a09020f691d0455d44c18eb644e8a88c289282c18e8aad4491d068b29) (br 87 (k 6 15 0x1615c5151ab511455445aa75792ad336793353896c9cdf29f2f50e168ac44a2aa6a8891b2616538cf53d278fa2b412469fa2a44ce48fa2ac110f2acbf549515059222495354b58e98329) (k 7 15 0x29eb6a8c453347d4145c60c2d2d13349d9285a520975faf653956a10a15fb24b5225b26095119e5398a48e171123e409534130427481a28cfa991e27ca32ddaa8db64308a2409126c8a36090f293e8872668fd2c6ca528fd04949b30f39c7414f0b4ce229ca825051f42db260885c45414e45f94e5ba4e87b64a09b32918a6cb063a9b))))) (k 7 14 0x11d0c11614e9ab492c2b93163ac90cfb0852afc89525615c98a60ce40fb412e64e54cd5514a0aa22d505a4ae4c58eb645ca8aa4889304d9182306c2b91925ab163b290a55fa0a6496a17a4cd053947505082a7551a094d9cd55422fca1416922fc57851555493657ea7c8ca5a0a5aa467b17ea51555f8f28296a895c89b48c29d92a12d58b09212505610b0af57e64a0b095c98a5699b15)))))))
(br 98
(br 137
(br 136
(br 103
(br 102 (k 3 4 0x4b56957d19) (br 57 (k 5 8 0xa29568d92f56e52970b55557e649a653d2596a3327) (br 52 (k 3 3 0x2132721317) (br 132 (k 3 4 0x16a7d274bd) (br 47 (k 4 5 0x14f8d9572717e4795717) (br 42 (k 3 6 0x37963450fb2946cab) (br 37 (k 4 6 0x25c5aa9e92a672715717) (k 6 15 0x12e4e95642b247122481264c1252515028d93a47a445392e4ea364785b5588c298da29c972fc8f488b4608bf23d223718223c631ed2241))))))))
(br 111 (k 6 11 0x4591f3719ca2a5220c8b9b8ce4deaebf09bac49d284e63e95b1fd36971622c49d2deadaa5365ab4c2c4b59b92e9f06527592389024c86d25d2284929275364659aa7) (k 7 12 0x96a6d4f29f372624bc644bd2e1829fd5ccebb89717c9b5393f5dc4dd34a695a8ca2484a5a99a333129ac1938bb1bc2ecab22cce47aaf3317699ad498936a79bafc4deee97ab6988f63057e1194dd1260afd1e5155b4a43fa6c5f2530926e94a452f17)))
(br 132 (k 6 13 0x1455265eada9e9aa8e325591319e99b2951d35b4a2ed3064b7d2eb392993a8e8bd7c93a5237e76a3a2f550a759dbea3a4e37e2f19) (br 140 (k 6 12 0x48b3c67a9d674dc5e848a62a72cb379ab7d0f49c9a99293a1f47137192b96fa722e64a60c5c679656249f6f9828da4b2919e878b953c9f29dbf1d) (k 7 11 0x19211b6fb264b312e492b046097233d3545e4b3923e87a2ed91822b5be538d33259e4cca75f86096239afc6c972d326258b2454c2fd15cbcbeae4bc3e4b2910a2d2c9193292737d2e5be2e51e6085cb7cc146e5a08f9294f2d58227cbf6fd5c479826ca629751e1f1d))))
(br 143
(br 132 (k 6 10 0x8f2e48bd946997e1724eadd1791af497afa4c89b4e89b34c8ba9c9f5ca36c911934d1e2328a9a6a727cb75c8b548d3b1d2462624fb25232d4be4fd231bf314d85fadd4739a4f29) (br 138 (k 3 5 0xc94bc6493b1d2e4cd) (br 140 (k 6 11 0x9e936df46d39139ad96146e7e9191b4e6622f4a72dc9fbbae445d235cd3c4a51733c94dad826242067e91a1451e6267d84c16f86f93e5b982b9516731d25298a3acd1318d93760a3b27) (k 7 14 0x26c5eae429c9f4bcb75cc7426d1b98a4e1be92973318eb245855333d172e63ac12165c8a32dcc1183318eb6493a6211e698c934d4e6093e5bae63b392a213a5e8b5554c9a6a6e6234d9a2fcb745c25adf23c9f3d96e4b4b560a6c37d92969a68797c2f97f9f21ea39a6738ea4f29))))
(br 152 (br 140 (k 7 14 0x14745c4b93e11e9dc5d475b8cd67a4f4311e56d4f6f93e37d6e9391137e1e9b1294451d28f6f5cd676f8a2a36dfa78ad4e62e46d4f2b64ea7099aca60c465aae92d6f8a7d948d5de2e2cb115d4c187a4e4a4bd4b57228b114a59b370df17a46c443491aad0df8ea6a8895a46b05224451b3064e2531123cdf4da12bf) (k 7 15 0x60992bf2226ca9d43129475822228acdd6ea789da9e9fa2a94c451d6f8c13251523b298b961514b8a9b37313292533587a6c21f5b4ce228bc9c454a13c9354751214eb1548a988829cf228ac51130652cd1339b936479a653c9b539294f847d3c9f25f3787a4e48d2d43d6eb9246a7866ca58d5452397a4f09)) (br 155 (k 7 14 0x28b114ed232526c92529d1743c8ab7e3221699a7f11223514e488a7691c664e4652723e9e44539465351238ccee8a9b04d53b4f9026497b19147296f89ac64814e4bd2c455a1e93ca56e23293aa694a173f53a2ab92b2548d343d3b94843e6a91a2e85a644cdc45d0914c9a437d828d0b79f952488da2a32d4d50b60a47111274faa685ca632cd) (br 158 (k 6 11 0x2e45cb6443cd38e973293349494f37e9669a4f0912e87a2e4ec8ea9e9db7ccf13e67c9e8649d3953c9f252df43d3628491276a9d454e2726fc75274257f19) (br 161 (br 140 (k 7 15 0x23a418f69ccfc84a5c29d179f92e4ee2a25d82df252afa8e3b94e11d174be3d96a9ccfc974ec9db062eb70b73054f37e3a84afc5f91145ca2a3b299f89745cbfad8bf60c9c5f848a3cab8e91b23d9acf) (k 5 8 0x5449ba5c7488a3b2708aafd6e97a4f090c16fa4e5bae488982aa88baaad394a5acd)) (br 95 (k 7 12 0x2b48891ac11824789994f115b8a76fa731d04bc456e6091e4a48f6fa6c8dc242c56e609194a5bea7a2e445194a4d930447982a79be8ba6ca7a5e738e91934c5b9829b9391b1564a6c2a2a36478b15bcfca891eb0a2a94a36df2a28aa532f49e1325) (k 7 14 0x11909fa671d3352792c3c8893f1fc8f92c5c8c846c667622246c659a84b7caba7ea3a4f4919a2995a45d369393b17c9fa1299a76bb93bb791b4cd3bb393346ee6df45c33e229ca37278ca9c25d476fa4e8b9190fa2f9224da5d2f2aea3c3c5ca13174789745c4967e6d4bc9fb0b27534466126691b48b3d4f4f))))))))
(br 137
(br 86
(br 95 (br 136 (k 6 13 0x9d2d2ada9a4b93a49ca417c33b2aee9793ecf0be67aec47ab649d379888f4b84c4d3655dd2f67b646c99ec113a67976a108f48942b1) (br 130 (k 4 7 0x8a3493f292848a94ab92528fa2a67976c1) (k 6 15 0x4d4d58aae491284a93046a9353564ad92869a9a65484090e4faa4bd43d3518cd335439ac64a93ca41be53a6e8d9aae23493eb2902529aa234812945094ad58b86fa37653055326e9f3565319))) (k 5 11 0xbd5794ed32ad0f4b4c121e6fc6427cbd354af878a7699571523e8ba1f05))
(br 83
(br 95 (br 111 (k 6 12 0x99a4a4c533285398289acc5494962ac922a456764b4c98eae44bcb18aa0a92ca49da6a94962252d397c25112228ea5319) (k 7 15 0xd9284b92c42e6e2508a9274bd2e6c258c6c93a2e25c2e6794325ccfb58a14c5092be5e2af298d88d97ccf158a14944ecc46a13b3133c7e56d4d4c4cf248cf29844cdd1b1379892aa488eaa9949d214ba2a4c92c4cf11)) (k 6 9 0x97a641ed318b8b58fa4f2525214b054c5294be4f1b2524d42c32f94b4e2a262d34b4b58e869da555286124d51d4a632df))
(br 95
(br 111
(k 7 14 0x8b9114eaae9bccc4ba9a32e5795d6f2a75b4cd12152579364794a893a89d424a52e4fe50d351fc9b46527290ee65d6556d294b8cec38d34b488d7e2e4c54950d2544509bba6eb108eb4d5543e6296957a495350d25948abca60a27b17534b5a87294be129bc7c9e982182a5254915c89ea94b94e89723d5727737589374cd5f15)
(br 106
(br 138
(k 3 5 0x23e87a1c87d5d37)
(br 82
(k 1 1 0x119)
(br 96 (k 5 7 0x1191263aca51f08d5092545d565ab64235564a93ebb24ab1) (br 166 (k 2 2 0x424a1) (br 54 (k 2 2 0x4a519) (br 68 (br 180 (k 3 7 0xd91f4a15b53d4748d) (br 187 (k 3 4 0x4250547519) (br 155 (k 0 0 0x0) (k 6 15 0x13d4ec45e8633c9d5753c8ec7d0f22e33892a5eb2a671147509aba4e87cfc3390e55c84cfe2faf1579393d8ba1e2aa8fc948ca850f9fe848ea223ba4e8ba33931228896385)))) (k 3 5 0x5097a5ab64bb)))))))
(br 96 (k 7 15 0x135236c953497a2f2923e21c8f55c972665aca61e8ba86287314e52996c75371332d63e9c99e2348b57576475b25751d4ce5305133a49334a6625086cd4d2992c44c39252d5339faee5de1e93894c748d8ba6f19137998bbccef23ea4b15) (br 71 (k 5 9 0x1254e467c444a65e8ea0a88d5c97aae45a1e970b984a62aa92d4664a2a4a1364b188c5c2266737) (br 136 (br 51 (k 3 4 0xbb0e2cf15255b64b1) (br 46 (k 4 9 0x8ba5e45e6f311775511c591f492a3285) (br 41 (k 2 2 0x13122ecf) (br 36 (k 4 7 0x6c9633f56d4d163310e22baee3b90ecf) (k 7 15 0x25cadad2a6a624cd6f54d452ae7e9bd0ccf15f53e864b99f6b24a50a632f038c9c571dc976795794c6c2369b9c5122f8772ac87678ac25d5f4fc58c5c99cde862529ba5eae49531978938ae3b92ecf4a63635155ada9a9892715c7745d9e3f))))) (k 5 9 0x8cd3c4bb22509630922c54929a8838a2481455722131f556c232519364b9508b92856325))))))
(k 7 12 0x97a4a2ea9eab24a9b03253797c555b4c8558ef2f1929fab698c5d279289fc7c9321f156a88aaac8fad4a160abc939053252d4de3e12644a32c114755d2794b561e9f22e9ba5a8c96a50866a3a89276a9a6a8e8ff1525252a128ea7434e2e11ebe96a6e87942b14d8a120d1e55c449624ecdd3edf))))
(br 146
(br 95 (br 143 (br 147 (k 4 8 0x3249fa6260ae47d1829b26229abc33e831d) (br 132 (k 5 8 0x2c589324d51ab292ce94aef4d0eeab94e5bcbca599e64945356471d) (br 142 (k 6 12 0x2c52923c6496223e6221db25bc8c5448d50e964c5298793191a24504b1545235c9122a2b94a48923e625094123c5bcc44390b295f4d56c9b45099258b3ca98d94e50226cb75c8b76aa52c1) (k 7 13 0x282a4b645c9823068267ce42f4d5525511415450e57ca4c9252979b264a25724d854652b9284da67d149784e9b28aaf6824bc5bd0562274bba8297a9ebd0752f51739912a7ac66a6489524c348aea093e871639f94844a2adf13a5896a509b28aadc94b05361122251eb126ab9284c92b494b055f31)))) (br 132 (k 3 5 0x91a6b3f37d27) (br 138 (k 3 6 0x5067ea199e2be6f3b) (k 7 15 0x49c17d8ecfd3749d3b4d6662e4da4ba9c325722e53d8b93b48d435e460cf5338e86d25cc193aeca293f1125dcde76224973245aa66c127ea1b7c60c3e3b2917a9e9414d529253455c826d6e5397252cc943cfc4b8eebba8653d3c4b91260c5e3a0ce5b8e65595ba7a369ba1c888d5205452ae3aa0a6c136c18ea82b993b64a9a362ac8ba3e3acf)))) (k 6 8 0x23c449294f67ea714eb727ea79438aa6e50d3753d4edf2ee5ba2e42d153666e11ed9a7c3c6c97660a6727))
(br 140
(br 86
(br 92 (k 7 15 0x27c98a9e9388ab35274c53953820cb58da9d0f1f1a68f16aaf09ca373116a6aa833b9babea79314a5238f85d94f055048d94a609aaadca52393afc5a8296cb431b377505393557e1065a9ed0b53c5c5e9236a8615454a22e8f8cc9f1b4a51ed4e29d5f51d1f3362a85adc54471205416ac3c1a4995dd0b27c38b55120cd0b27d4edf) (k 7 15 0x19e39c44ab2048928440a5282b0456db2d5117adafe236d99b88753911287412228d9a48d93911bb85399f1137eda3651529ec64454337d1ba793546d610b72350e29f1e2266f1137e8a25240a868d9a48d21e8b9159bcc676910a72ec695488d609426aabc5da2a499124894ea5))
(br 83
(br 92 (br 111 (k 7 13 0x115595292668f8a296b3f4cd3747e527b10ea7a7c9899251653412ca9fa824553f4fcec20d925e8164a4321393d2f4a247cf644a2b0b0368e242b6291545414e67e3d88fe758950d754e4a39718fd848fca6631d) (br 141 (k 5 10 0x27f41a2a2a2833f4e6124dd2998a9f1f08fb2ea7d053b9f8d9bba632713ebf) (br 81 (k 5 9 0xa791f431453d89fce51298c7c9da9f3716aaf45441942b78feb7) (br 91 (k 7 15 0x6d1eca545498a2a52ec44914a6467e8aa149923e4f97e476628a88ea76a9b65694de7f3924f93129a1a3e9da8e28531939438be243d94a49d3b3889245c49c48a142932414a8a631d4d6737f1399ba3e93dd45f93927e4e27327335318fa2b6b0ab18c9b56cbe2191d36850af4cd3da2b61) (k 0 0 0x0))))) (k 6 10 0x49c4dccf4a51b38c448ea122a4b54893652adc4da82468814a55e4a4ab8ea124257a5a9094f542df))
(br 95
(br 111
(k 6 11 0x1aa292a2abc40aa63a918bd5744d9675592f1d1a4d594a248e95e8b8af2863e9e8a115e50c7cae304572ae523b92e931412549b5c89526d6f15)
(br 136
(k 6 11 0x8f24e5e89527cb53e95d5b54f515314d85acfc6ac9cab8eb642beba4dcd55ea5b2916d5752d57a3abb2da1f64e9697a2ae3acf)
(br 141 (k 6 10 0x93acea1ca4d9454cf13f4c5b29d92767d3c505434f54593852c9cb94c6529ac7c17ab94c5b28fa2b37) (br 106 (k 7 13 0xb5448c922535528672de46608a54d5271f1512054a9192e2e51245c47a873747d2760844c757d23612bb18244a5a5e9932916e0fab72f44b8faa12ae3a25291c9c4392ea7a4f1d4d85ac745d1f4511564a9b4bd16a8948d725051d45d3547d2384b6515) (br 156 (k 5 11 0x5cb64cf45409ea0d4cab2e64e2d5159f8d933e2e282b98fa6ec1) (br 96 (br 181 (k 5 7 0x94c9caf20ab915b45d1f999771d0d947ccf4891747d27cca8343) (br 186 (k 4 7 0x8eadb7f23a8f2dd1524ecc89be3559a0a2b43) (br 191 (k 4 6 0x415294749997667927d7a2b43) (k 7 15 0x3652947c8933d2245d795754f279534a4b92af5e4a55f53d1f4dcd933e828ad0c8291a2671743e3a4de868f1312831d6c91d50d9eb711db0893d0cb75c91d22f43479432e5495b557930812af2621f1d2351e5b8af2945aaba9691a9123f9919f414568789)))) (k 5 9 0x9996a848a245d3749e624bb649ba3f1511e409565094acf)))))))
(br 111 (k 6 11 0x16f3128e47a9e69c8caea7a51e865753b4f66e23ac9354af23cd30cd94a6e3e891069d929505352253648d3b9ba3f150778f87f142871dd3626d1e6986b45c9b1dc8723d5e4f91f14c7726d6f0b) (br 135 (k 5 9 0x1355051d09f28c8f8fa6ed55fcb70d52648323ca32de3f6b) (br 91 (k 6 12 0x6692384ad71f4dc4191e4fd231339c977a1c753127e98a470949e3e1848b42536d91238fa171513123d1522e999325f106858dc418ee859ccd2932ddb1e858ef772bc878fa4e7f) (k 7 15 0x24cbb48d156a9823243ba363593747146570f26711ba2a63371829ca3b274f84c99d4349c93a7c48d5eb3a8d1b3f96b28c51a7233ad6d50d642d071b2bd0e2474f21d3720caf47c7c6a9829b8a63593617649aad1f17)))))))
(br 138 (k 6 13 0x4cd4122ca75cce4a4b64c913545d726c9414d5176088bd5d1e22f575689aaeab9304c96f8735dcaf9792f9c92f8dcc45785e90eb912f5cdf5616f85ea3a5860a58ae497cc4955ba362f2a4ae5ab09) (br 132 (br 106 (k 5 6 0x4a54d2dc2c51349584545125751d2f6465554ab9) (k 7 15 0x2345799d17247570a0acb052c443ca4bbcbd399893120c9568d49a687110247a55490feb929c26c735ad434bd723ea754a2c414a9b22d3a3f962bbd5d4d29b2f9187d11ea167adc509410db2941662a68812748ea5eb91555c8fb29529655351d4a494c1446d55122ee2350f57263170e6b791b7c9ea4e24f3112798a7eb9948cf53c5ba9ec39ce5f1b)) (br 148 (k 6 8 0x56973270af26dbeb099260cc4292c13252a4485ba933f56ca4b0572137572a2c49a6df2a2c14be631d) (k 7 14 0x2aebaa9ab0a6f311260a23fd049f48d652ae56a5ac198ae549052936df98b24504b993b64a49721be5aa7a13adf29cb5528df2d64644982b99c848dbeb92852f30592142c11aa60a728924644982b96c814b575cadd3905b9a69a9b48ba94515c89b4485b92d5ea2eb9548a94d592df1352dd17478b74096d1cec22a4b75cb06631d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, true), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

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
    ClosedState 115 238 (0x200040002000000000000000000000000, 0x1fffb0900000000000000000000000000) := by
  exact (br 110
(br 132
(br 139
(br 136 (k 5 9 0x2fccb22a81196d911517a4e8e2d9b69a64e4cd5658b370c52ecd9989473267313) (k 7 15 0x5848fd0427a8aa3cc59b97e29b712044f61669d063e5853d4e62698cbc8598a0bdb0c2c56ec2b7957273167a51493d84c54e63231626273193163e31662cb0c2c8ae23889329498a269eaf24ed34cb488a0cbd315c4af9615c4614cd35024491f44d314e572ad0b69a7153166e12f4cae4af0b9a0ab4a58fa2626cc931662df2722e4d911e2caaa811c462a45919e85fcdd5ba08c5326631b))
(br 111
(br 133 (k 5 9 0xcb51c51eaa2e6ce62cac528389028724d47569855188751c9766d731f) (k 7 14 0x11f32cb311934e8211a2ad44a89c4d34663e51d9e262bd62c8c4e926a389ba8c9d27cb92fd8ac90a39fea28c9a64fd1f25c545615c91f5751d8a2a6c5c7c9b498b36794947e2b1d236184691e4c925e91505318a84dd1264d448da6f1934e3e67c14247374bd2ba8936699371c4adcec9da249b98c44af42f56f9ba26996292b23cb34c493a38c534d9f11))
(br 103
(br 108 (k 6 11 0x47a949d2d4711ec2cd1f97a4685a645f94ea313252a1642ca52d63a82b2c2a32faca3b2509d46e5628f5189a6311) (br 68 (k 6 9 0xbd1964c92f32d2528d445c63a829c452a3a4bd1b82a44265652f4a55c65e91a049791b95a9249e4b11) (br 64 (k 5 8 0x12511e8fa6224a86c9d332f25f3b23232e568fc2c4565692a6311) (br 60 (k 4 10 0x58414b2f535323d9465692365a4495a1711) (br 56 (k 5 8 0x2b4c512b97a16a514a62c742755b050ba52c444be829da1632e3a4962299) (br 52 (k 5 9 0x34d0b1a689c44aca9aa392fa0a764ad1f8591b828ab46e2291) (br 48 (k 4 8 0xa68ba5eab4cb17b1125e4399a8fa1a8ca2699) (k 7 15 0x29c1dc416a54997a1623e82c0ae2512176113a8d91e316271125ea683f97e56a563bcbd4a11f2f51d7a23f2fa092f9d915495194ad1f858b0ade8f514ab46e3a0ba52ab4bd28c1dc923a9171b8292f46d2b08b9398b311564ec962291))))))))
(br 95 (br 136 (br 147 (k 5 9 0x27664a74ab2048f2244c48f99a3ad90895597ac5) (k 7 15 0x44c5e48f2cca7a889896647a36665448911ad9bd8d9389154eca74d9a61465ea24611a44ed0a4692ac917a9123c7162cdc29e6e6998b67266a89a65456d29cd308f1a4c95597ac54ce6f570d2388ab6492226f2b52513496a217a55b17133f)) (k 7 15 0x1b33747d2711f929968db24a523665c148d91e65a4f6524e82a7359236649b22be69c7c9ba7f3349e474d20a1158294f1b4899646d026c993410c58da4a56a4f3b0d934cc549d7a528911c4d3364b949e0a1fc8d49cc564cbc9c8a31c65e8d92f4799628265b64c593847947252572f32e3f1d1964952f25d1edb)) (br 87 (k 7 12 0xc534c919124354e6498a5dc9c3159689d7caf98a2ecb593cfc44e5e56a2347222a0a765da7a22a5da8f114f65e2ed2f82cdc6494ea388ca1c32d46b792a66a5f3751e4618541244c98e88932444b2e0b1f) (k 7 14 0x46ccb1374aeb24dd314a99b1113f3b13b88a368ca665da5698a7b0514723c6fbf82ceaf3756d3e4ae7f0b13fb3ab6db151b3966628db98911205514c64a86cbc42e5e929274de7a415124e6322a305474a886564cbd412470a568cb494adcd90b10b2ed3d9b90b2f32cadb79252b52634c9c985515971d2369291b2932f494a249941c2c2c42e5e3253165a37055384a94649a5e82a9d2f1f))))))
(br 136
(br 135
(br 169
(k 5 9 0x159455332676753c454c5367062a33b1ed4b538a8d652799a8f37133314d99b8a7a797f19)
(br 155
(br 108 (k 6 14 0x25e4bcb64ecd64bd9628ecb4bd57a5a9c53acc9b22c53a2e7f12f53a1c4a996a5a0a2265e39a7c29aae9793b4bcce9992726cb565afc464bf65876565273585725d1751d165652f859368f) (br 133 (br 71 (k 3 5 0x1254644ed656d2b327) (br 75 (k 3 4 0x5326cb313ecb) (br 67 (k 2 3 0x51a5ea7) (k 6 15 0x4a8b3a64f2409126489f60962a713b53d4ea30cb2053e9b03394e994e9624dacc24481224c92c54e6f22c2654e649627f)))) (k 7 15 0x1632334b2333b34c9aa5e969a618d3f23d8129559a8ac43f8c92670626549324b1539695251730e4eadb51b792d4652fa3b14a6a0a8b93222f192b2a3d4527538c946549204892658a5452758ccc23d6244969524c1324a4ac447a266a2c4aa293353f91a665494c4a4b258a29296b246495a89204c1b6855676911827d6056d07b63a89a715)))
(br 71 (k 6 10 0x1334544cd2da79965fdbc32d323c9b2448cd5653a244cd47489d0d8436e9e538bf65858b66c3311514cc56c2cd9b098319) (br 183 (k 6 10 0xbf0d53106299e6ccc57e14a649026ccc5969d1b220a9da9c8713258b3cdf4e8314d34ea9d7749c8737ce72b) (br 176 (br 57 (k 5 9 0x167555491926ccc54f066ab29d6864a98b2c629b28a8a737e1699cac4ca32b3) (br 50 (k 5 8 0x54533456569d15160d33b394b4fef259c948a90331) (k 7 14 0x4fc9fd9cbf157c598ab3cacb30c5959674f1694c9124adb23645a2643f55266c6a2aa88c52ce5749173bcace32f1659c646493351cc5454b140cc44fee6b3aaaa78992ccb1a4969464d93266233cd94550b4ce563b24a49c9bb393f51d96598cb2ce9eaa8992c6922c481989312cd6761d7755c57c9c8795924296a759c5f9593629e9e2c57e465313259657))) (k 4 6 0x564aa951a493264cacaca7ea8a7719))))))
(br 103
(br 108 (k 7 14 0x17f574bd8745ca709d488fa2aab21629d16693aae5628e9daef514d626276321628f27663610ab5f927658a5274ab898d32672798853a4e9d0d34ea16ab95dbc998916556d1566a9ca3a13b4e91e55c9c4e956d31970b92882a2651a74ab256337d2269391329da69584c54bb2d3d2751e3285c6c5455511595535054e919545051752a23cbf29ca3589271c497c2d330d) (br 88 (k 7 14 0x176c5afa8f4e4b0966ab2729d28f1b18b44ca72fcb355a364ecac5996146e274f1664ed24aca923c93a9c93522d3b33636b0cc442cd20d29111e59a6489558894088f1c4aca06fa2648f20489b085669e8f2ccbf4ec94a38ee1c4a335832a834f4794e5997f0d) (br 68 (k 6 9 0x45ca720a5e8ba1f55947533610ab2044ca7626a48c4a748195dbc64d3b17e26a4a571b2264794f0d) (br 64 (k 6 11 0x9398a6925679266479562af168d98b1911b274c5899132764a8688dc650d5395118453a265a97ac54542458a8a8d49d95913435254551e99) (br 60 (k 5 8 0x264bcab29ca744ea37190994ea36d0d242953a8acc429469166994e8cb2b) (br 56 (k 5 9 0x62e37190b34e8ca26b1b8ca4a3991e1f4a53361a99) (br 52 (k 6 11 0x17f5761c3711c7745c4e91934d322fce65053f4e52544d1f7d226276576f13b8ca2698c6c2d58b0d) (k 7 13 0x262ab494a52f4c511e89a628294a5f4729d16a2fa595953a8d91e176628294b49039135792b4b52955631636216a8df56d0b224d95052953b190fe6998a2fac5aacb0a6a9d26b1b8c98b46e9253caa8be9d2cd1313a8f928a71bea6a668a93b7d1be4edbc1f4a76293b6115a4e99462aaa59c6e5612a3b91e7f0723353b0b147192b251a2666b161a99))))))))
(br 111
(br 133 (k 5 10 0x21a97d3c23c77a7a5f2512f86a4acb0ce5e96219cfe459461565299c974d89d224c5658ef2b) (br 138 (k 6 14 0x1571dc972aa629674746c264bd31489324c12c69e698b122ecd15bbdaaec6c152fb194910c5995caa9ad5b292aa967479dcdc66a6a6998a34cc540855a369b315921629b60cc4524c962b12a89a725) (br 98 (br 100 (k 5 10 0x12e86c4c4c66ea9a763993aa30979ba1a4e9368bafd1b09b9ba36b1) (br 88 (k 5 11 0x3ba264b9665f9234c5354b4ca1353f18ce7370c68b97a4ca3c47ac24dd2b44a048ba8f1b) (k 7 15 0x9da2f190c68b8e45792a4b93a599648daf455c9789a5e4a865136a7a270d1cc4dd4c9d519592456a5ea6456451a6a7631a2e226b34c9a419432c4c5ecad32710c64993e594d25e81047d1966e8693aa327cbd4ca24256991a4895a97a81))) (br 88 (k 6 11 0x9b9378ba6d351234d52d9ba5ea7a9223cb39283b90e1feae6b0d6c4ace5751029a3e6ea789acdd662ce5747) (k 6 15 0x15328e464632349b1c48c9e4812254733855a77192324751c631c4ae16b198ba6a11c7118c7f235174d5329d)))))
(br 95
(br 108
(br 139 (k 5 9 0xab27c4588a9fc9122d568da3c4953e5a9622d6367124e5596acb) (br 147 (k 6 10 0x274912548d9c44fa5e26ce3331561e6665ab2c97a3c5e898aaa92aacbd2fb4d428ab47b148ca571d) (br 151 (k 6 11 0x4749dada86a3a23aab5c6cac513e3891ed3131476df35047cc58a9a9a695a4b15226ac95995a4a8ed4462a6a89a1b33) (br 167 (k 6 13 0x2b699c6455a1a47d445591f3512b5ed4b2b8cb4acde32d0e20aa35fc5ab2eee2a2b6e0f4e29d5b2565762c4b94ec525733146ddb2665ddf1e4cea63164629d6f56e7737) (k 7 14 0x2a647a1a970a62f4ce8d94665a9c24a45d2ca5a66bfa7f839887f4ce265664646d1529d5b9dcdc86898a8c9de4c33dfc5ab2e6f770cb53aee12550533c1cc51348c8dcee6f6f15134e6e4653f98931b69379d91b8ed9caaab289a4a9585e525c1a67315b51348c54706b7ab653cee6f57)))))
(br 88
(k 6 10 0xd28f13a49d1726e93a5e8b9ad1f331024e8accdd395250d4951f5124b150894d4912766669937495134e6a2ad)
(br 138
(k 5 10 0x2498b491163f93a46862937314750a65b244d9a679062a466e92a2481)
(br 168
(br 64 (k 1 1 0xc5) (br 83 (k 3 5 0x4649da9ac532489) (br 73 (k 0 0 0x0) (br 68 (k 4 8 0xc914d4f95e5e92f0fd27174671c592c5) (br 56 (k 2 2 0x2748f) (k 5 15 0x2949bace9788e93b245e84d9163faac73144611944f9f48d274916491ec5))))))
(br 173 (k 5 8 0xc94ec9c9bc5c8ccfc932364e8c9274e2448911c489519172f51e23d02c5) (br 83 (k 5 8 0x32e31cdd1727664a2f1915a52aae64c9d3513a4890ac5) (br 73 (k 3 5 0x4cc4be668d91f17) (br 68 (k 4 6 0x4d4a5146c929a9da2e5e9171c592c5) (k 6 15 0x1fd3526ca524e8ba349fa5e8ba6a51b248c9c42d88ba5eab1ccaf275539987346d222749f246de4bc652748d245462f51e2668db24e2c50ce5698a81)))))))))
(br 139 (br 137 (k 5 7 0x9351cb0d6c2ad379994badabc2d4af3258a499769f) (br 146 (k 4 7 0xc52b69b8c54bcb565b64334b125caf629a715) (br 140 (k 5 8 0x16734b3799a9c932cabeaea9a992c52eca5aced9) (k 7 15 0x4bcaf0d951da6bd9479a84c8f6a7628c54cd5e5cc534b844b1498cd51e4fc9f23c974dcdc25acbb149bac8c536662cb13e5cc975395e2bcb7a7d3f9bd6c34e2a5dd549398a3666a364cfa8e5a9b335122bd96a6cb166f4f)))) (br 147 (br 83 (br 108 (k 6 11 0x277254ad31474a7ade4dd0d4c51daca1ca6899c1a769527e2cd323d91b47ac4999666589fddd8f54d3b9b96ba789d95d338ca57052632f) (k 7 12 0x2b56b4bc8f13f23e6ebea370b07236b14246b611f372bb254ae16a39779f12b51c3eb153240912224992b48f16d622648f4bca4a5e92a570b12f4ca9ac519a58a5f47415238d0992c4c9629765e4c9664a7cdd2b85a8f571323c90244992588bfa8e7f27c65d3caf1c87f26e9f53caf15a44a3cda23cada7d4fab847b05764965f33)) (k 5 9 0xcb2cc8f224c9192c530462a9e4dd4f47829a25313156b95ac460992bb)) (k 5 9 0x10d0a729e89a3ea2b108d60aec1a522389124ed92c5169176c94e66e34e4a34e631522733)))))))
(br 140
(br 96
(k 7 14 0x51c40a3d3f4ec538a74deae21b1d48d379ca371f23eaf1764c567095409268f538b94de3e3646693d25513408d925a4649a3c55d7f5ca6f1f4f91f57c5c85a768b99242d338e91d4ed17a984c9925ea4b0b45e6e2c31d1138eac3474ec5861692cd4db27a92c5d724761b0f20a56455a37058a83aa0a4aa3c6b26c5ccad1f8590b1cd0d46d26df)
(br 108
(br 141 (k 4 8 0x9ba7eb3a4ebf1419b99e93a3e53c150b) (k 6 15 0x53c74cf4d4a0c148ba0a2265fc750b45d354173a2d4e2245712fb41c490f1414c62e2d4c58fa6e87d5eea0a3415448ecc67245d05b0b2c45d0f8ea46858a8c748bd048ea833542d1e314b56594725))
(br 92
(k 7 14 0x505354149911d48e3ea30c926685c74db13785a673587a464f4c51452f51d47a82389414295b0b8b9334557f2512b2ce4647d1751d929d9155e88fc5517276824cd3d51d1f4566a28c972cc959514ce268fb163a2b23ed3c51c7caccae16df1318f88fa2b054ed235f9bf1b)
(br 72
(br 76 (br 141 (k 3 4 0x246df49ccf) (k 7 15 0x10b33d2313b4d523415515ae8a5590586a6e515412ad71c4b7c938c58b90b4dc43c5d056f95b612169a89aa834554d612ae2e918b323c9d2ad376f8b09569bb7ca756d5c8ea169b85397ac533d0b8ba4f25)) (k 5 10 0x624851c462a1761156df1896f8851c6ae1be9b94f0b36d05b0a8c9ba3a85a2f251bf1b))
(br 68 (k 6 12 0x8ea64b091f649c46fa369293a188c237d2546d61724209258e8fa312748e924614ca048ea0ab08c94748695664ac30542cbd6f95a475059c91d42e4b51) (br 64 (k 6 13 0x2aca72ec4ea8d1b49467a3e28a5a5c5618b8b0a1a9bad49d1f4ab2f5be12a89b7ca55690f48cb4c5ccf9290b48e3699) (br 60 (k 2 2 0x2c271) (br 76 (br 56 (k 5 11 0x2a2b8a1a9bb7d6111d5a97a52947570ca3494aad13a67ce44ec9467a6e8fa4f1b) (k 7 14 0x11d36d234145e90d2ae3a9d91f4560a85b7cad1b73923a6da472522e6fb12baaae56a369291d145159c89d1054ea7a8a944212d7022eadf2b5574e525a889996b3f21a3718c568a34e9446341133454cf9cac247ccfaba1e14b395689d0954f682b516aaf13a9bac2ad2cdbe37d2733e3619a6dd06e26152d15659b7cad4e6a261)) (k 5 11 0x13998885294a23089ba157523f39a8ac238b2c4dc85275465788ba750b55b7c91a166fc6d25)))))))))
(br 108
(br 130
(k 6 12 0x8793e2269bd454922a93d051f2f17e538712c5418fa8c14a86d4453a64c928ac2504c238b2c44e2e504a745e3e4344cd179ba575987b04a0858ce5415fa3e5248fa7b4167a2f1b)
(br 134
(k 5 10 0x2c49923e23d1b2a2a332d7e32d2f87838a4e9967c7449d9e324a32c57f231595459f0b)
(br 138 (k 6 11 0x28ccb47c979970f2be6992f28c994e4cb9ab3c98a6e8f932314d3928bf8d88fcd58231597170cb5fa2e8799f2321e67a570b) (br 152 (k 6 11 0xc638a3d1b32e6a43d8a69c5c979968fa2e8796267c8c8fa2e4bcc117f5326d1e23d39328c50d35296acf45cc15588b97e4da3d3928cc15c8ab94f3f59ca5a472f45e371d) (br 142 (br 149 (k 4 5 0xa89632f47c55996b7a36cf) (br 137 (k 4 7 0x46ccb4e4a3a728db3d1f45c92972609970f) (k 7 15 0x5f64a65a9b594e465a9f41093a3ca392a3665afd470a8963254e57f2f125478e6b78b15045ac955650636cf25e8d941a78a0cf59646c7132d7e9cc5c53cb32fe4aa68bf979970f0c15464aa08b332c58c959e24a8f28ccb5f86055147c94b9304cb87d2411f5192a9a659536087d5bcbf5f5025468a0a3216a32529253a4ec15c854d1e1668a14e8f1eca35cc954d3068228ca096345306731f))) (br 145 (k 5 14 0x4dc28b4da8b02a0a6a4d49b315023899658afd1743c0e2b34ca6a5a97a58a2ecf) (br 133 (k 6 11 0x58d271329a96a5e81a51e3b8e34f47d2b58b3c11e99274b5324b12e6b24d4b52c4b9326930f021d67a7d051e358ab65a3f17) (k 6 15 0xd3aca6b135251f5043da1e4f97e0b0b06ada3f1652d3bbcd651f9a90f5cca7d059d938e214e44a651b6985f8f665e04538f66591e5fd858a4f67317))))))))
(br 100
(br 160 (k 6 11 0xb3b7d1f4c42eca7a888ed4498cd5278f860946a7196df85c944ee6ea4a9e2469b5450b526aa59a3e45cdb1833598c54919360ee4bb7d3729e170d) (br 152 (k 7 13 0x18b1748c8ba6a93c7c534ab2ee4751247330a747cbb1be51ac465b150223e62b7d724ccbb315562b68bb16371d2362e51b8e84dade9ba3edf46c62b2d353062f150c1879be314bb4565e93c340bf456a28f9fdbe9c9966091f4cccb3893318255973152ed363064f05) (k 7 14 0x85c948ea170d4550521a59d0b92a0b7121aa6e045797e49537415beb121e6fa568fa6ec1082b7ca35887d5b5833915b2ec5fce5138ea4a21e6fc950d4de168ba0b6110b86a5a99a6a8aa0a42d1592a6e24a8aa269bb7d624dd835902c68b254e52d9186fc9537858938b142cbb92d244e572a9a9b1f8e9375853982d4481)))
(br 96
(k 7 14 0x1054d52d43447cdf8591a4d91d93a6453882a9e4e4dd1f8b9beb91625da3e8b92529d2b47e6a4749ba4b174d8a725c8ea1aaf47d572d64f39176589356f895c754e22f2537e1627ab2ab73937e0a2ab178ad6447d274c92737d7214f2747c99b7e735124e8595e21b2747d4e26d0b6fd250f0b120aa7494bb1725d9c66a43d17468a7162498b94e54f1723a82b7d3629d2d4364f31)
(br 152
(br 72 (k 7 13 0xd2a3696c748ba5a6d81cdbe97d85258ea0b6929a29b051771225ea6c152d5692392d245464a8aa1a5191d455bf591353162a18a2ea3e28f6158b7c38936a323e99c951b8e862a67254364628cad6da0ab9) (br 64 (k 6 11 0x246c549d350c8b7d258ba5a6dda492947592a6a6a369294628eb31d43451838ac4c56fa3616293c7c8fb148ea469ad4533928acc5d414d4429468dc762a37e1ab9) (br 60 (k 6 11 0x2b51b4e5598b8a346db6b125e9c89b34dbe5c997054b42b2b15362e97a46162db9ac94272b0b156d24b354792f23e9998a8ab7d255c8cf2cedf45e371d) (br 56 (k 5 10 0xad49437c8f28e0b394b51d43447cc55466a5ea8222f2f49458a6662b7c6fc6e3a86a0ab9) (k 7 14 0x12528cdf2362464ea3e4a3147726d461a64dc151d495be23e95a47054b5155688eb7c82ab5251cd2486a0a9293334c9b315be3149b5197124f054b525568629368f2b44da8c3206d82a3a92b7cad28c733909d58862cbc28c951b37c6f97e53ac4a50c2858e8510eab10fa42c762a8692f82ae4828ad33c124195a5394795b25175535396fc150d5891a69)))))
(br 130 (k 4 6 0x146bf16299a2aa0a6f17) (br 134 (k 1 1 0xdf) (br 138 (k 4 10 0x13791a2e6d94e47d7eb1162511bf5126f41) (br 142 (k 6 15 0x13d59b7d17047cf53358afc14b3d585514cdbe5fc4c1be71b88d3d0b1226aafac532314422646226482938a237ca7308a72fcdf4cea31f0bf37e3f41) (k 5 9 0x62ac535505be9f9515063f2315924d2347d629aa8317))))))))))))
(br 134
(br 95
(br 136
(br 103
(k 5 11 0x11934cb50d695a3627e8da1c9fd9c8d8d6a726727429274bd9651aa43f927999b24795ab1)
(br 111 (k 6 10 0x574666e9d2dc4ce9a31b142a53a62d442448d629023f9260d3246b33726f774bd12648998ff37314c924e2729) (br 151 (k 6 14 0x48d3fa2ac2ac94f98aaa4c53b4fd23b7b64a5024ca7a5a7f315656ec484ae97314fda652d394fd535258a4c64f295045398a2cd6e48e4f33) (br 147 (k 7 12 0xcb36d6b26f3b488db5ac9bcef1a4dcbfa6f3b16ef6224b15aca4276a6ca52236d62a2d44548b152912224a55f69a598672dc8f5accb91ccc36e6e8c895918d523d1211f3326eb5a46c54756623c9329d2ed9) (br 167 (k 5 9 0xb8aa24eedec5105a898a8c99346c98a464ba8c8cb548f9bb64314c9354ce4dd675193759d1f33) (br 179 (k 6 10 0x5bc91d44a5262bda7729262a2ccc4c5b262a6632f59948ab414b59ab29cd8875ad4b32d4d516ee196b5ca4c55dd33918d331519694a4a8aaecce773f) (br 183 (k 6 12 0x4a493314c926ed909dcfdb24fd024fe9a6497c53926629922f90cb104c77e3790f833266da378f4ee6ebba24315294ce6f232a2a5) (br 187 (k 6 12 0x31522589b2999294ccb15693f5972667354629b29994ec38fe2523fe5d2e2b32b2b2b2aa34b4ee7eb714e339ab6b14e40952a88a6cfdb2cb) (k 7 14 0x112519962f94aa708d9977f5cf2e32d4e970a8d8676b2a66659874ed339593147587b9adc167831fd3b6294e4fc9f8acde6638327e6b1fc9fa9db2166c2d65532965599695b373f0b3acb34db48c5a697314ee5252d5128ad996ddfda4a8c8d3f032edb7f63d655a53f98d4e6737)))))))))
(br 88
(br 86 (k 5 11 0x1054bc505b636e5e5bac236e4b292249793394ce46da369ca0ab924709) (br 91 (k 7 14 0x97a4f3123f0925e87d045eeb25c94d8489bc9561536629393b4c50f29a9892f2747db72925e87a4e2e4d3504c99f94d24d2e43e621b35f43d415994b1d0a69676f4cc7f9b92b8f8a6a3f2b52c9b9fa4eb58db52d2b9793d13db7b2f378dc8c988d94ad315069a9ca3705) (k 6 11 0x12936cb9266cfaf709098c752932b6425e1e8f9673b90e9ba4e25c6321d3726ec51172797a3c9391d4a64b390b94c541918d9635418e8d982891b151f1b)))
(br 100
(br 106 (k 5 13 0x1815e5695c5616ca66247498a8b726c8d9489584a4497a3a91a048fa5224e2b41) (br 111 (k 5 12 0x2cec388e2b9299b89b4cd6e4ba745ba4c48d6e8cc7c4c6526da46c50915c531506525064715) (br 101 (k 6 9 0x98c8d052322f88ca9d2e9194b2927e6254d283259194b1f1b636a464954d1b522b8929416c212b2948d1d98b6443d3f466528fa4715) (br 141 (k 3 4 0x20ab716e6dc551f) (br 146 (k 5 8 0x9729c98a8337252b893b566c221e9fb4b2998a82245315063ab7) (k 6 15 0x2a48d0a74dc9794a46c51294257126f315052f4eca4a12a0a631d4169ac4852d4994a3a82cc498d3571ba93112e4bd3f49e622772f2fa932929a98c16c2b720a0be99a2a81145314156f39))))))
(br 108 (br 152 (k 5 11 0x9199e46ca453b2e5bae6b3a468c99e32c92a9ab78793f23e9f1d) (k 7 15 0x105535294945cb542529733c4692b4d415962e6723231d92828ae48d6ad44a6a72929aa20b4d0ba34c94288ca46b55238111b20b4d35523711464e98a54d84232cb28d2594a764a515225b624b299185191a4892b2f16b236a83552f811259fd448d9aa87aa25f5c4890da44d34a8a33238ea04478b9244859485995761245aa61)) (br 92 (k 6 10 0x6a9b6205712453144ca448e522d5412463a2460a9d13f8e8a0c952f948df46e329cc7c8fa3a6da9c36e5248d4a4bd2924751245ab15) (k 7 14 0x51a949d334c528d453117d5063a4e444c248ec9424acf20d06522a29ca5e56ca4c223a5660a5b8df49e465354a37d25188ad30ca66219e5bca6c2a92aa9da466d92f48daa8e825d2729d316595a51ca429d3f9494a44a631d0cb94a3aa0a632354a0424c65a9c895293a354932253d5a84e913235698a0a594c75415491d36e6282a442146fab5755844c63b3946d5237d6146d2319))))))
(br 92
(br 91 (br 105 (k 5 9 0x85cad5b1b682c7cb107f9ba3e569524991e7712b97a1ea7) (br 86 (k 0 0 0x0) (br 130 (k 4 5 0x60b6459a4cb112258a62c9) (k 6 15 0x13195c8c6aa3b695554126c949ab2d0b15982547d92892389aa9137c8f94ea33b84e94f412c5319589d244b14db246494a6aa7647cdf8e8df949b71923e659364ad1926d930f)))) (br 111 (k 7 12 0x48a8242d8298ad53726228c9521d2f2328e42ece9b94118a4ec74d5147294bc646292f3552e2dc3c4a51d8c840a63292e298c8d1d6289cca53612a9785b242b4a925e5252929455aaa0a5e21e1623e978eb4c1668994a5e8e894a1c5725e16ab) (k 7 11 0x11d50459a3665a5d0525e8d9131ad4665b24699925195a928c5414a934d1549d3197982a71022329595acbb58d52b6fe2d6d56086aa5c47d2e4393f1d49e4a24ed327a44a5649a5c89a6ea5a7e5e4bcad3054f0f)))
(br 101
(br 100
(br 111 (k 6 8 0x26c8cca51f12e2b9411fc6b3b8cf0b2171512a8989159d371228aa5d462269726d6a28d1325d5ec5) (br 135 (k 6 12 0xd924649e52c545457d2724eb7949b647d33262c58ea0b611294fec2609b2a09942269bb155f2de52a0cac51d1f4152e5b94e9b17fa5ab26a9b652537516eb19) (br 91 (k 7 15 0xa742d5f4a93e57c9c53a164a4d55050b9bd654b23a49e5285b071f0c52bc8b1fd154c8859f52e1f53e4e82d93e37a447f53909525414c4ba2649d29d0e12e98d848aa1653cac5bd4762a6685dcd2b2f12988a6305) (k 6 11 0x15619a4a9f5bc94a3b3f25b2f18a29c25e5288a46c528251ec6a2a4f0b18298c565eaf10b20a9b4ad1953a4e26e2da56a73f8a74391920a415368ca9d2e30462a1682d8451a0b2b4655f1f))))
(br 96
(k 7 15 0x2bcbbace2b8cedf1395dd134c56d46891a34ab4145720a7725d5225d6d15d7719e168c894a7ab51b447e528cc3e4ecf19f151462331d294991952f8786f8290f55a9c254a32649f2ad9e2accf27cb38792f4154ed9)
(br 108
(k 7 13 0x1051232e8976d90e37a325c441585114c44f5a9515844fa5f1182adc47e32979562de4fc9d1f4be0aa72168888fd450b49e468c89793b612a55124f1182b3c236524c8b09225bca519545aa262b56d84c46b97a27732a298cf51926cdb8e8b527cb74c6465860b0f)
(br 132
(k 4 6 0xc524eab0c591cdc6dc6499a3e629522659eb5)
(br 136
(br 72 (k 5 10 0x12eb548d196fb15272329396a9d12e9791a2d53ab70979396ea7) (br 64 (k 4 6 0x67c8d191bc8c9619396e54ad48d) (br 56 (k 4 7 0x9d29c5ab3d191bc67c148d) (br 52 (k 5 9 0x1524b96a85b7d2709715d32b73144ba32828b246505bb8decf) (k 6 15 0x55a0a5d3548d13a3598a2dd4e464b567a6413a9727c8d54ade12ea9b389721e5e9b94e93866a656e510cf29d568c889946a94b8cf829643f8df62a4e12f2753854ad46f2ad4148d194159e61)))))
(br 72 (k 5 10 0x4545ab14b729c47ca72dd2743ed642ec28dc6531) (br 152 (k 4 9 0x8796f1d4145a4b55051967a6e91a0b29) (br 64 (k 4 6 0x12d354518a719f1323aa333652a9) (k 7 15 0x4148792e82d448e86f33652474d548d055d56123a93ab2899466694b4de0b29a892923a82a53519caa43092341482b7e329c9a4a895b71082828a34163a6696ebb84deb266a3a995853916e8fa1e510cd8fa6e67a1e61272209a6334119a12782c646aa0aa0a52974e4b507d94d855271)))))))))
(br 98
(br 136
(br 103 (k 4 8 0x1652645492f7d11523226b5464d3) (br 111 (k 6 14 0x94902b523494c8d1904aa5e6dcdc5751d6a44d465b92e9913651a264baa497b4c91a5e948979de56254db4d93725e26c9) (br 91 (br 151 (k 3 4 0x2472b2cca7) (k 5 15 0x2463db2e56a568c9924b8bf3713e9b29cb3057ac66e66d1caca62246b19399b3f)) (k 5 8 0x9c9532d1b2ab3249bb4c4c9b666c6423d235899a898a5a5b2918d232ae5eaf))))
(br 100 (k 7 13 0x12f1f4e497c3c0913b94f2f14f255792f4b89bc7d3e14f2f4661ea346c47d274e6529da169192343c9e42cba5349b46d3947d0b4750f518929332b1234acef371224a932b311fa5a6e87a9e5eb70db94a46585319585d36c94922a38f92936d0b4d84da572947626df) (br 140 (k 4 5 0x16b231496fc744cca51b) (br 108 (k 4 6 0x26cb39196ab723a6d96f0f) (k 7 15 0x22666b7ca32469696aad094cbd591134912469478cf29d46146cf29d5a1a51d21e5664696ac292ca56e8dac44bccf2b52558a6425a69ca5622c4714cce45453125e8dac5292d646558b16986fca66f09)))))
(br 83
(k 7 13 0xb6a7c451b2172f47c1bd62cdb3c858994251967aac2a59e8cc3c4a552849628d08fa1e67ac65249d2f152cf88a3284b4c4c962db11b25f1182909558a91830b0972ae222bc9f4c89bccd832712b4666eb72364ad6f1f25e92c3d9223e87c1493cbc879568cc742ad374664f116c8cdc14ab43d9eb3)
(br 77
(k 6 10 0x46c23e46c15662448b6496ab70876c9aa9718284860c144e9271159b7c4750548d8248e4a6f95b0f)
(br 89 (br 103 (k 7 15 0x43c5a90a4e88f9ed6b46d2f5488d4ca12414ab2b72343d632710fcba3e22249ad50f2346f43ddc414a7a26ab48e4e5706cc9e0a525134955667085ad4295524693f051b284aac849b24cc66ee772a24aa4e57d6a2beb5a0a5a8c92d2c51946a1f47) (br 111 (k 6 12 0x44e52b0aa42a47194b02b8a2422552911374ad1394cc491a3255c2420aa3a5e89883294493249c443351d44e525b8b78fb0515) (br 135 (k 5 9 0x5356e92b6427d829294b22a99cad3747d6ec905bd8652608d9306a229e931fe82d51ab19) (br 87 (k 5 12 0x111304498225326a9832f416168aa3ec927429592cd) (k 7 15 0x6b52d0b46c246beac45666e0cb5b4ad3793a3f0520a589826f0c18290f196c8b13059a16148a3e7f454979053047d264958fa4c4392e4f926608411d45d21d32d923e4b8e24988f8fe9121cca4bd1f4dc54922651824b9172b4aac5921d43f81fc7316d52489947711f4892a4b9347158926c92751ab7))))) (br 137 (k 5 9 0x2d5272aca541424c879bf6b51e52a90d3679b6b10588ee9db4d9e55c246992d544ab34d9f11) (br 143 (k 5 9 0x2452750482a8aa7a4e48c6482a6e93b04b10b721e465aa3309) (k 6 15 0x2d4d32dc9f37c0ef2f15b3b8559dd25bbcfc97a1d9e16a55b3e8e9ba4e4653749e1e4c46ac24c16f96f2b21258a4a24e99305092c66e37cb534eb620ac144487ac69e8f))))))))))
(br 101
(br 140
(br 136
(br 108 (k 6 13 0x29423cc5a28c548a625294516e87e2c87dd6ba9d02bd14aacc4913153b8d1552c69398b8118b452453b7d19ea3a1e93db416f8b36d1e0e21d5b4291348925662aa8b762a345ba8e87a4f1d) (br 133 (k 5 9 0xc1ac9375dd47518c1668b76dc3cc3a1ea3b7caca1ecf) (br 103 (k 7 11 0x2747b1fc9698a98a5c44d6a2f52e295564cd494757e9112e4cc4152522792665798a4c4c554a0455b162f46994a3618a98c5d0f2274749d528917a5292a568a7c5c8751d275a9278787729d275591323c7921d2e991274c4952b65249e36c1) (br 98 (k 6 12 0x468de5145c632f46f8978b96e87a64468de559a41ec9744c9548a042d48b245be93a1e57a2436ca32552e5596aa911336f1abe8db44e5a49e3ac9) (br 83 (k 6 14 0x8e90f45d3794cc43d98247262529826b14a489828f21eb324ea9aaa2dd0fa3de487a8f6526e5164e49e8f5b19a60aaa59af3510911124aaa4c19888e4c460a1cb2244c1478af4fd4f296c7c3d6733) (br 63 (k 5 8 0x37d0f4fc6fa1cb712e4f96e2de6e2dd274de1e6fca466a2747) (br 78 (k 7 15 0x93a6e6b10e8ba6f8306b2dd4a10e6b2de7e0b7aeada912a505476622651e2dd673326e1ac549933123cb399d94515318b9314fe4e9b86fa9e9fa4e6b1933123cb399d6c9ba7e878975991ebcaab5110faea6aa2847a44a93266747) (k 5 7 0x1a4a2aa682af446aa634a0b5d11e59cb45f93ead))))))))
(br 96
(br 103 (k 6 11 0x11aa32549927ca716a82a2e22e4632d4c2b3615f62e85a049aa822b60a8586fa3d318eaac35913294bd4153d9893d938bd4b4a523495ac9595f4a58eca449d1e238b28fa631b) (br 108 (k 3 5 0x8f91f1743ca7) (br 83 (k 6 9 0x4f95f3111c8294a8f22e828b0a5e3a64c7c324978ba3a82c9c2648f2f4ab4a61623f292cd7d23cab8e88f4c62f0f) (k 7 14 0x66aee89a3a98b7682b7c0d5532351e54e63170af359664b91e1ad471ac3c4770a4f8af54a5a1354b9931d5dccd2a74f8b8939731d36e1f1f0d0a0adf2bd273170f94ccc2af23325056f95e36d4187c5453d3f21d472bd3723a236b3174783aae42a6ae8baef2946d378f866c3d6612961ccebba8f0f2bc8710ec38cea3b7cd70b))))
(br 152
(br 108 (k 6 11 0x46cd5410e24aa6662b3b2907158652a3a829a8a72c2bf255134e62e9d1614e62f6d17594cf4558e65c89d2e4e22fd0f45d0a2d7292e6ea2e6731d) (br 100 (k 7 15 0x10b2947d05454b911f94a468b8b2ab662aa282dd56111b61462854ee349a9b68aa0b6d1295053536d17ba8dbb08e29cd7454d455d62e6da2a82aba5d082a763e2ad8a274ab538856746fa2e6159da3d857594c74585398ba2b2d) (br 132 (k 5 8 0x4e5752466daf62f6519e919b74122e9ba2b351538ba3e938a9d5d399bac22f53d4557305) (br 72 (k 5 7 0x8123a8b9ccab46c8b98a6d8518e84ec74bd2e902b9) (br 92 (k 6 13 0x38af482ab48bc748e8abafd3721cdf8b9172de0a43d6a4bc7c5e851c8e529a8b645cb78e85fc7c5fc9cb745e0a1fc8737d6a2f5052731d11d82dd52e9d17a4d5294b96a55b1515) (br 141 (k 1 1 0x123) (k 7 15 0x11dab97b290aad5e52a9a6e2f494a0a3ca75371cce3b11054d4814a51dab8db4140a2794eca51d38e744e8e6ad26e1654d5592de2e47f064d6472918394a6a15b2982a834524737abdd417a46a14490752963a5e9c44697aad9492936d1d408abb166fa9f0548d1d4e9234168a49d47215576b1354b4acaf62e2b4752f4cd36e5212e9d28f2918a8128eab8ed8448d4736eca22f5351537828812ae3b39)))))))
(br 72
(br 139 (k 7 12 0x19e4ba644e97229451b3d335709762889d5cb25c86b12eb938e4c2acb972c991122b116ae852b48fae2c08994755f3149aa5264e4491d0494aa771abe24469566cad22f4c9475694484a8f2c53652e47cc522699424d967d841b2cf48c7b358d947aaa25d2333d8b25) (br 133 (k 6 11 0x10f4dc4b94e43c7cdf1092884aa5cb52ad5233a5b3d18f6a5412961e25c896f8a967d6425dbedb132cd) (br 145 (k 6 11 0x3268e4719c7725c4f4c53664e4fd87679876f8b75dc978fdac52482afa3ad68cf316b25152954e9666d5c1fdbe938d95f94749d9f1b13d454c56f95e5b99f25) (k 7 15 0x2744d09a46a372d11f9b9274dd1f94a364a5be46cdfa38d9a0b6c96952a097ea8ab251e2627a99939b2cf1665294e4e8b5c9d0f21e5fe4d0a67866c7d27146cf4c85ba4e5fcfca523e29d7f69157b8e14cfce855a64c92b667d05716471243c52adcbf15bb5c9cb8b3efe1670f1ec9764cb71b666d6c4bafc668f659c9c84b3ec219e23a9e9994f0f2dc67c9e4a3149d33dbf1d))))
(br 160
(br 108
(k 7 13 0x58452882d68625e5556b5029d05ca757e6ddf48ba176d11749d7252adab1a133d0829653a428c2275026496a36c612054a1651f23ec923ca52688f48d1f2cd731d0ca4081854a5a9651e36c51186aa294810c52a8d)
(br 100 (k 5 11 0x2951514a25ca55f9b6276968ac7c5388f97c951ec972953a8ade428d3b55296b3) (br 92 (k 6 9 0x13d36d052fc4c8bf8e9239a91d949554f49ec7e2e0bd8fa5c7b2ce0a9d12e47d372de4659c2c47aaa59a3f15) (br 132 (k 6 9 0x990b3549944d0de4b97e61166194954c9042a4d54b8de2b4a95a97e7106aab4654c8bd13459208a222f3d389e46793d8f8b2aa91e81) (br 64 (k 5 7 0x514a514a91c74513555916a3289d4f4658f89daa86793a690b55aa9) (br 60 (k 6 11 0x2548b9aa28ab4389942fd1533ca735853d3c5d6ae8da72b0d15278f93d5b45d2346fb34ad5996d4f49d0d2a2ab44d16421194b6a7a0c94a669c6aaa9) (br 56 (k 6 10 0x19a8d29420a3a52ad49706facccf2960a33ca55f8bf4153d0bf414a38f9671d4b8354ff1f554b31ac7542d6aa9) (br 32 (k 6 13 0xbd334a50cd2ccca2e90a33f161fc9d27c85bc8cf454d6a90955494a611345a97a52852a748eafa4e97aca94b29455522745293a9930964ba8652553292a7269) (k 7 13 0x47c82acd531d5645986a4cb34a50cd2963e4d08e94b1f554b354964ad13a1d4a5ba8ba476c2476721a8a52688d29475274b20b3469aa1a93b453355a474952946da0a52ab4cd4c9845497a5284e87ab6aa4bd2c89a5685d1364eab499134c269)))))))))
(br 64
(br 176
(k 6 14 0x11352d599f862a2443144971eeb6b4c5c314aca662e849b2cf18a6cb6c4bad29f8976d92aac8a35659f0b113c0972264b9acca447ca73145fd6d1214694c7c8f3152f1d)
(br 168
(k 7 12 0x1651735908d91b24baa969e94b4f62e47d3da9ab2d51aaacaa6db113abad7471b6baae29eab30b11f315ad4e89dbeaba5e95a96ca44c9aa6288fe5c87a3e5f97e7e11f3f3d86294462ae49f4b885264d54e54a2f262c5d1fad8df49e471d)
(br 200 (k 7 14 0x13e9715aab0ad35ad443c8be2d9e3fa164e94e4d5298f85ec5d3562aa43163ab2a52d92f21455d8f97762b248595d8f9b24e58ab915252a3a6c992364cfc589ad3c4cc75278f91d24b5944cac8d2cf6288598ab921694b651f71) (br 208 (br 192 (br 108 (k 5 9 0x18a9d11b7d17446db4e6b3ab5a529cada9298b1d) (k 6 15 0xcf29f3b3d5b44d0e22e9aa9cc7c472eb552b4ba95ac517a4e9563c95a992169ea3f0921694a46c90ad858ad8f98ab9)) (k 5 11 0x5ac449326c95a5cd542f471134d656de4472aa9a91d2667b1f10b5c9b28f2b25ca3ac5)) (br 224 (k 7 15 0x2a509364c92522fa3e47929aaa248fa16175556cae45cab455a529b8bd5cb149e88f9733525ad52f4c98b89ec5eb227317a39b64251f4f4baa966d91a9eb6646514db25b592c6aca133d859235f4cd9b254d148fb563a2f49d1525cc945494a5cab65381) (br 232 (k 7 13 0x14a6fd952548c8ba7ab2d64c927a92a46acb5491ab2a9b6c4f6474713d5662e648a94f4d967a47351924fd23295b6236b24a95948c91ae5099ec2c62a3e3151f6bd122272622486314a247cf617246b64a731447164a5c7d2e5c54a37d27316471d) (br 192 (k 7 15 0x5aa64d92e4566160d70f9e90f6c8df4e88d22e2b8ee439ad9e33c8e12a4eb6499324b38b1b22650b274a74248eb64c93588e4782f99e529ad3f7909fc3e165391754d474d50b4259e51cdb42db35513d6aae225ad58b93d5f57185852b649c9aaa92663a264b93665247454972bf4f66a2fd4b36d931f252564879b3bd9f9174750b1a90b474a2474f61b33f4491736d0b24a9ca3f1dadad24a53542d9ec5) (k 6 12 0x24b1737d0f1398b90ecf13d8b9594f61649e53551926c86ca247b48c4cb3c6ca94d77912333eaabc91c4d69e1944d5b53d8ea1293c7c42d72295b28f1593c959475b69e969899591a59ec5))))))))
(br 56
(br 176 (k 7 15 0x9729c7b2ce3a6d9274d60a14752e8a8ea12898bc7c47e2e47e3a82a748e9673315e6fa1eaa91e9f8a3414db1648f4b9670b10b5c9922aa26224972ce3b2913226aa98eada84b3c355294eada5151ad9) (br 192 (k 7 13 0x1923563a5253d3260a94d5cbbacaa3dfd2d1128497264b7c58e525b53d525638e92782dac9baa65cce452c9aa7a52c149cd3d271aa529331d4263e4a51d42d1317264c14cd5985aa644ea16b90f24491a5cb651e4f5274b6ab71) (br 200 (k 6 13 0x19a84a646a9274263e59a52a913d4752d294bd1ae3e4e8891acb385ae49496b4e63a46b64c926e9e8ca95ada325be47462e3a96ca494c16d645cc928b2926ea4b1699a53054f6ae4167351) (br 208 (k 7 12 0x2528fae436daa52a5c614149490543daa6f23447e3a96b24474692e762d927a9691a64a648299a5289d8e88faf259c74699488f6bd552cc2e94a5697a3ac7c5ac2d72294b93353210a4e96b1d154695b48d6c99371) (br 216 (k 7 15 0x2e4d926421669548a9dc9325b5b3053242cc46b64b92882894a972548d4c9931d1be44d83416d64751360d05abca4276da1ab1f5e4b38e94a6691d294cd4c8a5334f233499449054e5352651d84894a3a8ba0b1f1af2ce3a5ea0a9d42d724f56d425354a41763ebc9664793a5ac748d6c99371) (br 184 (k 7 14 0x11d0bd4755362d3a2966e41432dd5576a9238d89d4b4bd1671d1a652a914a8ea1266a645984392e89097449349697a5720a529863e2fc79358bf194ea12e5ac8c8fc15174e87936d0585ae4415094eada9e917275aa94893a1f6b26b572a7398e91d46b6446a5ac9) (k 6 14 0xc94a4918b9234998e9494f53782917949935723ab2a520de5bc74c95954742c9bc1529abdfc9ba528497264b7cb297a649b6a9a8e8e859a96bbcfd2747e5253d2782dac648b98ea0b39)))))))
(br 168
(br 32
(k 6 12 0xcd0c6bd3142f51d415298f92941566bc855c74694a58aa9095252c5334bd3551a52853b148f558bd354a54ba6447cc54b91f4557eb91aa9497252892c758ad9)
(br 24 (k 6 13 0x20aac9598ea52a915a4b98a991662c98ac922a4493a62ae49b95e67a1e45c5cc74c926eb0c1451e3a9699b298f894a0aa92f499324d916e64ae4ad5984c956b93651e2648d1238ea5ac92f58a51) (br 16 (k 6 14 0xc518b35af24a505599298f97156452268512c8d55698aa90733548f4682d334ad558a92952e990b348ca58e8c546a5ac9112949923298ad9) (br 8 (br 40 (br 92 (k 4 5 0x27cb723a94afc6c952ab1aa85a5297) (k 6 15 0x15c87105549326c99233452b311c414cd328cd416da9ec7c94d544c94a6ca3c4c94a4e5255491d649b25909d21475295924d117194974c95248cdb649b2c519a4c94aad)) (k 5 8 0x11252aa48a94a990b2aa852268ca62b244b97eb9)) (br 0 (k 6 11 0x29425d7a4a99a5298a511aa23cb35596e28cdb2f4a53552e990bd4b91d5fae408f555e51f3153a18a8f944a548cb38e91596b24429aa9ca4ad9) (br 40 (k 7 14 0x8f966bd254cd294c521e9b91d24e9bc15298f823b558b2ad614a6aa4a5594f4cd44c9cc15664a58aa91562c8732ad8a569135657b55ca33291d878371257b5a4a31fc5b828a5354891b6c54ba648ea522691d4a4b215653a244d5298ad9094b7d272170f2dd174b9290a52563f1d5fae4ac9054a55924a4dae91f314b3c6862a76fab68a5a7e91c7c4967e91b14b38e90b4765ac9) (k 6 11 0x691122695a628d52b652274ad134c5348c5356b2a911a2243a294b22aca55698a2b4ca4ba64aa96621e9d474b2269153298ac916e21d134b90b454c55597eb9)))))))
(k 6 12 0x2169d334db0cd85b5475067d65323361644a34858f659b245c9554557d4b6b2554992259b2924e6f8b52dd17ad8a92d4c52250967c7449e3e94a2a67c144a51ad9)))))))))
(br 146
(br 136
(br 103 (k 7 12 0xa315215aa7adb179ad2c5498244cb46f2ce9790e8bc8c45d8a45e6a53d778597956d414b64eb5156bb96a4bd5928d2352d2b4ba2e12b674cd755652b1ae4f0f0d9204894264e9a86b12a3495b311f552bf) (br 108 (k 6 10 0x13714d4a52e4f92f53c3c2d58a54a4f1714b2d4fa45c99978b5264a96d897438a92c8c962adc26ca94e8aa5a847a751d3285396a874a4fa2252abf) (br 98 (k 6 11 0x2d425e1e5596a9915669097948d2226974ca0489157090734a49d4b90f27d2745d565aaa425c46a9e1e44caf938af2ac7729c978b88ba7446ca4736f96ec9) (br 133 (k 6 11 0x29ebdcdc9729c648ab57c9c09d4a6ef37578a7cdd3e2249d4b9634ad2724f371369ad3d4f0f0cd9badeb38b348d1597a4e53adc4bece25e1edf) (k 7 12 0x37d373721c87a5eb717f272a25496e2a45b9529d219374be663129ab7d3fad93526b0f09d54b7cb72bca409f4eaa58921e8bcd652939ac54d9723d3f9b8b79184c57f374bcdf12e4ad6e9bc3e527f0b71832f8797e9385fa1f5117e8ba1f3517e87e2652a71924c9595b51a29c64afcdf4d887cdc87a5ca72aa5ed6d98afc9894e4c53b17548a91e4694245729c4692e993256f15)))))
(br 96
(br 108 (k 5 8 0x324db4744ca9a94a3a64c2c27ca736a3b3514e9b) (k 7 13 0x11b515b4585491647d2e449d3e439be579ae8221c87a2e6fd651d948abb7c8fc5e730b11f456722a527456622164f91f1726e23e2e42d2f0f1924d95232616df26a5651d85952af94a242530b87a5a21f0b49d561034121eacca4de8e90b4b51d64a9c4a45189eaba088ba34972a6962628d11d0b2a494a176745e46153414c65a2b4954c4a8a169aca61ecf))
(br 132
(br 152 (k 5 8 0x24667ca42fcd933d2f919b73509594a6a628bac9) (k 7 13 0x2169ab552910b4498abd4744e98ac903292928a5e461466e474bd29aaca528e9457e4d6aa0a31d0bf2e4a29d535935117e2d4ab44c91a6ebf48aaa1229d53593710d99197eaae044a57e649b612254972bf3263a2f4c985d84918cf2dd6a11eaaa24d92529e9b2b95f88f5555616a89d09222526aafd552ad3742ca5c76c248d4b0a70a4cfb48a2bf2f2ab556a221691a55712e59281))
(br 108
(br 152
(k 5 8 0x12304ea2491649733518a5c95d3eca45aa46c8a822ad2946d931d)
(br 72
(k 7 14 0xba4aa2645d299ba5c43e2e949aa790b94b8973cc8c678898b94eab04dc8c97455724492a0ba268fa44c746954afc8a853a2429705a9a883151351705a9c4917546f223aa6d46d224e87c7487c8d3542e925355d47652224b31eec212e598f67d19682c9)
(br 40 (k 6 11 0x5ca272918a449735905cc75298786ac3d37328de2e4a95f91d5b54d64929aad441f5028ea926a86342cb75c91d0f44d165521f53341) (br 168 (k 5 9 0x11d1a5291f4a9254d52645c92a4c8b92ac6fa08a31293eaa499254caaa89714e891ed9281) (br 176 (k 6 9 0x49d592e56d4f54d13a9ea9a22e85d36b29c969534552e55944e52810f2266824a56a505354a57e31) (br 24 (k 4 8 0x1f44d254408d22c85d35552649325b52a41) (br 200 (k 5 8 0x56462ca48e89a2ca9a4a854e55591936d474822dc2341) (br 160 (br 16 (k 4 8 0x264c927420a5429524590f68a9668e93ab9) (k 6 15 0x919f44ea9a42934592543da469eae42d49f13502428f26a89d1f5921749d1467d4c91f2527d548c92a692324a92c90b49c64db4b691f594a87b48c3ddb53d2757241)) (k 4 6 0x91c74aa8f25cd643c8a9254ca2c97329)))))))))
(br 100
(br 160 (k 6 10 0x4bc409229d1ac9aa2e7511dbdabf295448ea5e8b8ea94aa2a71225c8752ad29918be59c2c2752d488b24b6b25ca6315) (br 152 (k 7 15 0x22e5be0c4de2e91a3b5b22e97dbc535a762d454dcb991923978b92469d8b94d45e3b1f11f8ba5e47d0f1ccab46e3aa708d538408e68d44875075a8adca91148d112b9ac22a2892457e56561de94b2fcdbae973354e8b71fc9b5448d2a231a6a46a269a4d48d09b4d0b0ae64d1469a9d628baa96b9d442dd17879bf7b8eca45b9be8790f55cdf4fe528ea4f331718b862a765315) (br 72 (k 6 11 0x8fc8cc529cadc7493c2d1510a9f8f645563635134e959516ba5758d44c9a44c13722b0d6545a6851b14654686b1ecb322d5b2fe3b29) (k 7 15 0x48d1d4cd0b0b95651db0ca491a7e474a228b8d6b4aca8b4d2b2b09735d2ea47e9ac5ae6c992b9fab659c7428a8a5c8faae85790a892ce3a1115dac859a56ade0cadded738ea8a21059c75592891d5c8c6524a55d23e85a4f1d4b69351))))
(br 152 (k 6 13 0x4d5412dc1457e4b96adb1124e96ec498b2316755e4662b4aac8bf44e6acf17e5aa831d08bcd4b5252972dd278f929554ab4b6a20eb292f51d5453a23a974b4b52ad8a4a51d99a2ab9) (br 148 (br 160 (k 5 10 0x35904811f49107d4b8f6679671d2168eae45397e8eb3467ddc85af62c97345) (br 72 (k 5 10 0x91a353725cb52ac4d59e91a2a44afc2257e5ad6c5e95a1233aafcb54ea3ab917299) (br 76 (k 4 5 0x10f2dc4b9565aaa4aa91b51) (k 7 15 0x14d44c4dd4bb1b3466d6456ae46dc74565953351d448971e4b52721a93a8f98a89c0844cfa893351dd88328f3815f44747a0a91f46a248260429ccf32904c52b7825149ea9a57e8b8133435aaa234b53e98b592e313c88ab2fd3719b5515a62f06a229b5933513476c218a859f42d2f4ad0895f96aadc757281)))) (k 4 8 0x11262c7d3d4cd0b25aaad444ea2b41))))))))
(br 143
(br 132
(br 100 (k 5 10 0x244811c4368512453a8aa16358eab909b2a53aae89db6a4e2746d5ccc44c53a36a3ac5) (k 7 13 0x29452ca4d50c5578c55b9313159eb50ad5b99e172a498a98a246acac8ba6d2f230bd9199e16f236a8afa94d52f62e0a556d545eae53d13a489725699a5eaa293cc65227e91a2a52ae4b4a46898eafc548f2bcada2a6aab08b50652fea2a0aa55a6c89ba8a99a574914ad0ab53d585124a459a2b611668ad05721364bd45272525153aa91522b56d1d56e93ae66305))
(br 138 (k 5 10 0x14120a9aa7248ae2a0b248d91d43c1d56e9ac14c95ccc447495a0a62d91053991e8d972c1) (br 130 (br 108 (k 5 8 0xa4a52951844a8a341304254e2aa8c2b09828913d5b692b0861a0982b9) (k 7 15 0x504ad2555113dab88e9c4854a95a89989979bf310ad4f46b1d50b12f6138945a084dadc274a95b4a3288a94d47d49d4abf2d42dcfe9aa4e9798ae425d274bcdf98856cc6a224e4392e7109754a4e1c66b315ca245ca644a4895467a5697211a9393654a6e94a2454a52cf2e662c10e29a8449c5724a8476526a93a30d26a26092d1f45493693912208fa9d13b292e662c9)) (br 96 (k 4 5 0x8f1128111298ca45aaa691cf4b9) (br 108 (k 5 11 0x2450f44d25394a491a1ec5094a7297b4a7e52646252bf8796ab917e9e85aae692a6d045ca5331) (br 100 (k 6 15 0x12921627d12d50c29d06b9493b410b715c611ad0b27692b69029c957a090b1ac3dd6cb3b0ae429b295149d186c2157b0ca56da8902585519cb14a690e5062e5853a16e8745d722d3515065331) (k 6 9 0x5f91a5aa545a95f44cf4c5097294afa5a895f941918b8a5d3f2ce1e4e491525615050f5aae4a096a5044b8b72343c9aad57331)))))))
(br 152
(br 149 (br 147 (k 4 9 0x6c8bf25d9ea391e51d568dc4509) (br 130 (k 6 14 0x16e9aca42a4c923d2f4f6de5bd5c4a55260992a756c3256e53a5eabc553353c25e9aca54f54982cf) (k 6 15 0x674c117e6cb3d2d18a2fc8d25cb5325236653a3051e18b6761c67d1d565eccf37d474fcaaacb894d65237d3f8dc448d8b733cbf506531d0c948e5e4467f09))) (k 7 14 0xb09724a68e99a7f0f27e2525cc3d3fa3d2d2d094b24df364cf19ebfaa9273152951c5fb666e4dd47a58cf96c4494a6a2fe224ce6e53592a5c244a54721e5f993354b5b6678b0c3c67d2d2d8ec549b8cf6fa5e49c97ca48bccd1522ecf8492933e2215c8a94e4aa3c26d12ab6089d23b294559217f2745d334557305))
(br 155
(k 7 15 0xb785c24554c54f612acca52d0d9bbab6a6a2a4a49eb655b536822b4b960c146f53a416daa690523d792cca6a1242616a3a5214f0f2fdb3554a853adc94afd5a43c5ba4e84a546f94e87a8ccd62c444a59729d33364c58b8d96a84a95b29147a4ccc27ec92ccb50fe976f94e324b525e2e93b14d9888c12b459982b917260cf48b97ed9829514d4849aa911b264b062b13)
(br 158
(k 6 9 0xa987a0b2950482867aa30589b04a0a0a43cbf0e230983058990594b64305b2a0c545546b5f94b5a859d452b82a8309)
(br 164
(br 149 (br 130 (k 3 3 0x50497c44cf) (br 132 (k 4 5 0x4bd4149c93ad46c972bcaaabf) (br 138 (k 3 5 0x12d33cb72fc85a470f) (br 150 (k 0 0 0x0) (k 6 15 0x326aa5f92fa59615bc8f87a47115145554b43e233510b33e229ad048db046497eb936491ce48797e6fa5ea3a265063b29))))) (k 6 12 0xa3ca4324b9304d987862ca5156f99e23d7f1d2529cac243db243d155cc1482c2433c57b24df2feaaa5a0b11))
(br 167 (k 6 9 0x15a62ce52d475412c2266f25989d2ce26364b0afa6aa3656caeaa43d272472f33445d6937d92a5c4d8b11) (br 170 (k 7 15 0x54539534df10e5baa33f51c51d568797f274a95b1112f37d478899b29514609113059eab911938c15cc143164e67923445bf0929a2b4c59a8cf3642ae5a27f1737d9233d1737d6ac525a33c9d3156a5fab6221bf29212cf18287b648bae60a4162b13) (k 7 13 0xaf52ece59c451517f090a3db493a1e5bacd7988a2a94893a0b792ce132b1614165284a8e6c90f37e2a22adf49c6ca528aafd0f95ae445ccfa5abe2f3114e4c92e5155b65a12240aa3295b61e2a3091be5ba4e97a1e46edb119588ea4ec924ea2c3c88cb6c237cb749eb6c5))))))))))
(br 98
(br 140
(br 136
(br 108
(k 7 13 0x7d244b348c4ed712ad7ea39314fd3b48d2528ab1aaf358ba4e87e344291e8796e17eb728d2e2a4912546b44d662de463d8ba245231ed1b7d0aaa148f49d7e515358ba1ebd04e956a291f3f5f96ea3a1f1d)
(br 100
(k 6 11 0x1f49148ca2aaab08e68d8aaaa2b2afc3dc4d3b8d0fa8985f9b67d4b8ba25d1a3d8bf44d677d0892ccb2cc459653452b89da52bf52cdb39a3655cb44fd3148d3a4c9571d)
(br 76
(k 6 11 0x12d4756a69b7d2707b9fa4e599a6a71670f156288b63294e87866a9d1369b3c4d94e95966b7047c5cdf1125391ecf89847a9db697)
(br 68 (br 70 (k 0 0 0x0) (k 6 15 0x17a6b11326d7a8e95a5d1255e83e88a811cd1b1555a96a3a2f45d42afc8e95adb28c274738ea5456849afc5f92f1336d7a4a88f26a56a74954b4d291)) (br 64 (k 6 13 0x13a8e97a14c6746cdf2fa4619d2e67afc4dc4291e4d94e9726f2315acf5fa444b99e3d8bf2bd2737c7b33c9754c4c2dcad27e6e8994e48c971ed52db2fa4ea3a95) (br 52 (k 6 11 0x4b6528d845afc6534d3adf07f1cd3a3b94649936ad07d4acb3be95a96a147b0bf28d136b4954e89a03f1456667afcd3668a3495130bf43e8a96a6acd5692307689acd1a91) (br 72 (br 94 (k 4 6 0x498debf0f6a336c4b97f13) (br 70 (k 5 8 0x48c89acc971ec4b8f7830ca398494edc4631233293b17) (k 6 15 0x4accf1455556533efa2cccfce89a568cad159a8eafc651ec67a7e918f6d326e92aca9681a26a3a97))) (k 5 8 0x612548508555a36568844752d2b50a511145588524c62088a23293abd))))))))
(br 146 (br 168 (k 6 11 0x1372362e6dd64c9091ab34562d6124e5fd4ca24fd5b48d031d2468799e16e6dc74cd5de7e5154b8b9599b93f2093f4dd0329) (br 176 (k 6 13 0x474d919f0b0f69f99f170b737d27ad8f6b4a7e67a0494a3a476d29f99e598c5152522dcdf49eb65651d2f9173dad227666ca67e67a2a4123a37e160f75b4fccf8b91d94a2a51) (k 7 13 0x4a4c94d45ba4f1d1bf0b19e9fc5c43cdf85894cfcac91a94d6ccf8b9296d86fa2f291b3452ae3a102348ea46ca48ba2a85af4479031d28e0445d92c0ec48e9354c8bd5ce84568792d5321e4b55c992192b322e85a5c8b9eccf225154883cae41aa2a91108ad264b93244b8c95999e44a2a911883c96a990f2b93244b8f6679128aa44822044788f40a64b9122c9424a371))) (br 141 (k 5 8 0x8fa63352265853164ca42269948ac298b3c8f9be678a7b3d230b1be678df49cbf33d2323) (br 156 (k 6 12 0x2b66dc7467945585376f8df29caf33cf64285863a9aa64d94785fc75355b86956a0464a3b5122e596461be5396eb93663a2a655c759331) (br 86 (k 5 9 0x17e9122681949135e89ba445f1848144d324d612df) (br 81 (k 6 10 0x129475923c9733111d649325491e3257223a9a96ab925ac92a44198b7c3d9610d45ca144da65be91) (k 7 14 0x19a9911794a164c63a9eb643cae445efa4e91a8e8aeca52324659c757ec9132469928e88d325231720a299a28b9326c31d1325cca45c906a217449215895845a97a9913a2e97a9689a36d239ba268eaa40b47d969238e97ab94082ce52a28978997248c8b55e6e9917248d512fd579ba14a4a6e5c92b614886499b294756b246cc892a2a538906dae63b6125240a1264dd662df)))))))
(br 143
(br 132 (k 7 13 0x4951528a42e4b6d17f5d2b451cdb698ad5ac4692f254e64611a9ea44d919aa927ab15f898cf4ad5aca434e52515392e52991894a36b15fd948ba6e36d3745d7e2622fc9b92a729751cbec5e46bd1725749932a3694858a632913194a171b469312448a9853ac916e112712a446a446fa8ab15f8b924ab0ca49d57d924953956d1569897b13515aca3a56df12eb396f251625c93aa8ce6471d) (br 138 (k 5 9 0xd316d555729ba36a4b2445e6a2a63a4951b64cc48ea46d9) (br 148 (br 146 (br 100 (k 6 10 0x7d28b5d0f44d2745449a4ea8b4d16644c4c11b51c8a8ab09715a6bb31195a8a92306b5da54953662ae8b4cc5494e6c2586fb1d) (k 7 15 0x3d43d3748c919e43ab4c51a5c40ad4aba8a45cad2debe644732261e2fc9762d77151a28828d29ab4abb31336461dd0f33caf25d1729da69b8c092298a348e8b53d28a34a7a89a626d169a691a4d5aac45a866c8cb558a644dcd348d222f662a88919eac2d921e919a64c56ab9)) (k 6 10 0x28cbf12e59ac499102d92e42cd31648b736d7e534b333e5a69cbc297495890fbf8be1369745e261c54944d924c52d4fcb35cb7c56ccfb08d3325613670b39)) (k 7 14 0xa3969a71d2d437c91cbd4d8e8614d53a9b8b12be4ca2ea6c76724e53796a36c9064b32a4d34bd9199e3265e1a656cdbb9a5a9bb25994e62e25a4ea36c95489c9536125a69d4c17761a68a5a4696d36a68bb263a1b49d2c52d2f4146e25e8ea5ba2f1d5ccc42474d4d6a29c917236c99884b91259a472f2a2b497240c944e91e5ccc4a2ce63ad9))))
(br 149
(br 146 (br 136 (br 148 (k 6 15 0x334ac99a91a76bf14d48d339bafe4bb2e5b9232dedeb3b7ccf2968994b2d6b2aaa76a8a932f2c2adaa2a4a9a66a773f29a5e99b0f) (k 7 14 0xb52345e9322d59e91a9a4b74ecc8d3c5899bea3c5f92e6999233e9649ccd8789791a7455c6725ca76795e29c978793f93aac2a35953ccd42e9a9aa469785f96e6fd6d0b3667622458c24a93657a4552324699afd2725ca743d5643d3337)) (k 7 15 0x54487a6e679455dd373349b99f59918bf34e3a1a71db09234dea2b111d9488eca6c213aaea3b2949ea2c9091b7ca711d64ade52b91299ba6a4de7a48e7ea489497b234d5553245f9566999293c76a2474b93243c93746992b111aa899291d089bac70233d0b19eada4f1db0c2464a6aa8937546473912324f1da8ac2d9)) (k 6 13 0x33c9b8d32be4e2ee9f94e4bcdc9acbd275f84ea8e9fa4ed32fca3a9f4b4b59e55c27ebf324b525f0697cddbf1127267c546f9114a59f1d))
(br 152
(br 146
(br 108 (k 6 14 0x5ab22978abd2d134cee6a79a644529536aa91afc17b2336ca69555a57b115f8b753cdc25c9f25f374294e444db478bf4dd6f0f0bd88a5f271114a4bd9ba1e2fe4717) (br 92 (k 5 12 0x26d3f23d131138ba528ea46df4bc59a264b95647a7c649a6a709b89a6ea7c3d2709b6492eb7) (br 132 (k 6 12 0x48d13088afcab2d696aacfc29da62fe9691cbc5c53b4bd352bb295f94e445be5b89d5752964cdc6da5f27) (br 100 (k 7 15 0x474a2a6f171463daac276a6cdd134fd2788a362baa6ab3371028dcb5738b855d7f1715765d7edf91a3b5b0bf2bc7b29d56919b68ea7733055dc5598ba5e88c545988146c7d37cb75f9912c24da68bf1b95fcd4b090f5874aa2ababcd353a4bc5bc3cdf45e3b29) (br 136 (k 7 15 0xa695b292f4215292ac95274a23e8baa90e64e91e5594d949a42755253652710bf454ab25c5fa4696d6c96a3ab5548cd94a0417e69ab45fa6ebd474a2149291e8bd2b51db48819696a169694a214afcd325d2d2d52246a248e99a2a65a949374b56a604914a51ab1) (k 7 15 0xaad34cd09729cf21e4891c4311ead2bd1d51d2d434c974d63ac696e9bada6694d45c66ca51d2469490f4a63b6928848ea62796f290e48ba1e894e51a48d1d49d1721e9b89fc3e2e43e472924733454f22468ba3b5b4cca691a34d698eca56a17b2d6b29cc5ccf48e5ab1))))))
(br 138 (k 3 4 0xdb2366fc74cf) (br 132 (k 5 13 0x37ca3da4097679578d34d6d88a726fd55372234b2dac9) (br 136 (br 108 (k 3 5 0x1374753f49d17) (br 100 (k 4 6 0x252df49ca730acbabcada7699a52bf) (k 7 15 0x16a69155a699a5eca428a94afeaab4a9626645966bf9ba5a4b96a55aa4948b52ac678ab22d0abf16aad26d52811a6a5a6ed2ad29692e28d565a8b525cbd48a244694d4756a3351db4a9626e8d914932b65ab1))) (k 4 5 0x2e4879a72f057aba2edf1be67a5b1b)))))
(br 155
(br 146
(br 156 (k 4 7 0x64c8c91d648bc2c8aa46acaa238a1329) (br 132 (br 133 (k 4 7 0x2c34b514ad4f491add27) (k 6 15 0x274296aaa77151135b25eb325c8f2ef3f5f8b34fe4e112bf34cb12a4c96f89fafcb525d6f111be5b894abe5ed6c389633b276ab46d7e16e58afd3723)) (br 148 (k 7 15 0x88ef464aa2b092342d626c92356d6917dd2a16a8ac34d88d6458aa2b9161a6afa1637db1e54aea7a5cd974f6b38b26ab8ad2aeaa29e92f42d17ace04b997eb095d17ebd2b6c777222cd1235a4b4adecbd2e2285a2b3b) (br 92 (k 0 0 0x0) (br 100 (k 5 10 0x599f6fab689d9345da691a1f52d5585ba6d4f22491a2a9fafd3b112c359) (br 88 (k 4 8 0x44da459264a90bf96d64b5153449328d) (k 6 15 0x5445e4d243cb725d32265122f4cd12d2897b6d12266d4c2c9a49d2b6a8a1759548aaad214afa1e9690f4ba3e8adaa2514eafd0f45c2757eb708f5fa1e5b8da3ead5b311)))))))
(k 7 13 0x45d692cc4b92f46d294cdbe53859a9e4e0b12270a37ee656a9f4d32e62f0aaacfe2e4b4434a5974cc57252b794b36d1799d3493b166da968dcfc15f06538fe971773f8ae5de66b35fc444c939365b715))
(br 158
(k 6 14 0x91c9443e3a8d88eab291a2e1ea6b515864ad91beafa1e24445d7e2cd13879a6918525aac489a6459ab691ae448d22b0b664b29094afebe17e55cfe961bf5f13b4d6beb4d454b89aab09)
(br 137
(br 136 (br 150 (k 6 13 0x1662b4b35795b53d9f2715b2acb333cdb5dd5393afd3f27e67cbc9faee2bb7ca9867a9aa9225895668a648c2d6ccf5e652264a93255717) (k 7 15 0x4bb3cdf2bc8b94dc28a745d5a4d8df45d8b4a6e646f0e2b49b204b1366fad30d36794e57aac6785992ea91528128a2f522891272b56d449530924ed9aaafc2bc535124b966bf2528db7eaac90a76ed8f97aae2ab5753d7e34dbe5a8df64da49face6f82d53ac5cd4ab54d454ed3928a9caf3294ce2e45eae33e8f4b)) (k 6 12 0x11510f0934bb7e3a8bb245c70a25f85b9ab6a492f21f5729caa9a71722e9917e6fa2ec92e64a24a56c3cbf33c55d2f4bb7e2b2923a94a4e8b9254a61e8ab641a72f67825dbe47afcb56d9394be2f09))
(br 167
(br 156 (k 3 5 0x8ba2a59b24d9) (k 6 15 0x2ac6485491564a7425d1554ab244a048ba4e538ce56aad7e102bf17eab3b8992b4a337d3649ca72745f95aab59858a2422ebf4891a6912e9947c44b912f49d7e23e2e14f335261ed9))
(br 95
(br 173
(k 6 14 0x1354e53b91d5d5352d3359d1b0d92a2c98e8a9adf5552d2d88cfc88b3c27e47a8aa9d552d88a368ec9c2a5792248f089a2ca622589924a5615451148db317)
(br 185
(k 6 12 0x4fd5945d27a88b749e668ac4422e8f23ab72b5622dca36494548d3f45e23291154cd9293ce488a2a91a1e4762e93b645856fa5aaa2971597abe4fe669193f2ad9e6fa4f09)
(br 203
(br 179 (k 5 8 0x22297cfc6d22f230a59b73f43d2f94a5c58a72848a6cf) (br 147 (k 0 0 0x0) (br 139 (k 3 5 0x129544d943d5f) (br 135 (k 3 5 0x64ca52328a66c44d9) (br 111 (k 2 3 0x13357d1b) (k 5 15 0x151a59a6aacfc6d27e891559fadc97c54aaa977727f2316f6f12ebbb3c9da37573475f))))))
(br 209 (k 6 10 0x55c444fd23a2b3255d4488dbc52e7e8d92387a5e4fe2f290ab4ee225892784b3c43d1794b3245ec2b7a3715) (br 215 (k 6 14 0x4a4db46c9799e879298ba4fbb0b4cbc6d33d23b3833d9e7e8795743eee33d4e8b909939ac444c9b396737ceebb93b46d6e4ba4eb3) (br 221 (k 5 9 0x12312ea6a2a91cbccf0b79491d889b30f13552e528aa726cc5c9699f27) (k 7 15 0x33d152126cc6d7b276bd96c4b24edb13b52d3f448da678df4beae08933ece6723891cbc6d454a5a76abcfccf3b9151b4cf43d4e146ab4ed4b8ba4e6b1928e8ab23cb7888a94448f408b7588976f8a5ca53f48d154e62e25e4e9b1294e56248d22549b264897d9c9727eb755e2259d77678589532948d116f97b2ae1e33e4eb3)))))))
(k 7 15 0x85a22df19291a5b17129a690f2ded29f8145a64b95696c45394259e324cf34eb6a70cf52cdf43ec22a5394255a4b426cad5baeeb390b1fd2e53c3caf1569696a53a1ecf25a87c9c84b7ee648d2733eb6b3))))))))))
(br 137
(br 92
(br 111 (k 7 12 0x4753508fb4e3a23ed38bac42a299c7562c91318e9929d17e2fcd38b9aa6484b96b0f2a2c2abebf4b44eabec9262d38eca43557e8f91f699930923a9a9924c4972cc57e3a8b9024ddb664a26531913b4be6e43aae2746d4d52f64891305aa12f8755e3b15) (k 7 12 0x325250d58289d64897b4c51b254e19282a9d2f1f07f4c84ba665e3252f518d35698225e9736d1e6a860a3ed54fc5c69a0a6d898b64db3264a4c85455f38cbd465690516a6cb6d820e248983293244751f196ac3c3faf69aa4e698d929d1711747b6cc94564a4152f4ed293251d8d889455051198e8ba3693ac951894a2a82a32db5681f5b2949098fa244092315295aabf))
(br 86
(k 7 15 0x9493347ece9bb7c8713982855c14b58486fa4b2942632cf082c64e284b541bd9b16aa3d2cab67c44598a7a9d1749d9e23e33d66910d5a6a7694a2f612528bcc46794e99c44369122756622e3e711aa8ba22792224466224d1e8fa061221e93ca4949298dc15172528aa3e4eb6c4a512599494cd9f115493145c598b249c7745d1e8f9174eb3cdb0fe45b4d62bf)
(br 83
(k 7 15 0x2449292ad946446e62b10d94ce7e4ae4e9b9171f898a4ed933e3623655c9d57b5925253319782adb299cc5552e894cc4cf2989999e9fa4e66cc52519f1933c4497a1e9b99e4d5194dc6c92264a74b62747d2f47524c364dd1f8d88fb249fa628fb6536a31196c92f4951b64860c3d1f46e3a30e5592e4653182a5a9bc9e222224691e4a63692c652f19b8da5e47c14ab43d9eb3)
(br 77
(br 95 (br 88 (k 4 7 0xfc9398905425298f966df24a8f) (br 136 (k 5 10 0x294b324e5ed6f4ce6e36d338b99f4dd6f2bca4949fc48a4c4c4b3ab92e465319ba4ed9) (k 6 15 0xdb494d512992a728ca6240aa237e663562a3088b8bea325ca54e91b274df49b240a544ca53d6fa3e8aa3651aa44763651891205aad9))) (k 5 9 0xb13b91dab88e59c8ccdc6f3392edf49c6fa4b0f))
(br 74 (k 7 12 0x3250f444af15697a1e4bd254464e1bc8f438ab2bb3c15f82cdcae4452edf1aa37d5246c75354df47c9d4559241440b55b224ea8a7e5992e9d24ccf16d576329395246b662246cb32631104eaa51b34e624763e59b7c6d9173f91a93a3d62bf) (br 71 (k 7 12 0x60a1243db288a24938fa3f91b3121e96c94338fec386f25dbe9b9299395e4d54787c642953a45d9e0cd2d6622d4cd9ea2493c946da2f198489f9463699e9d17a971271fd3a499aab322aab0768d916b56c8a8a4f314f493c9562bf) (br 68 (br 95 (br 106 (k 5 8 0x849b2712324993e5299281244a499299a3228c9124cab2cdb311) (k 7 15 0x1929d2ac464b14c64e3249d4ba6f1b232928d9988c9366aa1dc975982f48d32652679b33119ea7a2ec5af2472cce210acf15692b64ba34cb133c42992d933c4445d524e88dca4914659a5a9056c88d4659223ad94a4cf88a8c0a982ca4d398aaa8a8b19291da4a7226f0545e120db94aa63229226ebd5754d1f6624de332922e9bcce2246592df)) (k 6 12 0x1054be4e1118d93319a390e33b3c465aa92a5e5599f0f25c88982af232879192d4d53b8aeab9119b8574dcb59949d4452edf)) (br 62 (k 6 10 0x2646f9522459e156cf4cc44c9126c11052d50f2659ed909d6f897266a9156cf8888b8ee4ba8c51966670ae4ea1451a2a27566d56c89d1d51f36592bf) (br 140 (k 7 13 0x5ab64a92444b94a3559e710d567a2a470d924d2933e228d9156fcc46f97e87a3623a84b7c54b55112453a8a88d89d6aafdb221c8d2a288a64df424558778d9be910e2295aad96789d1aa6fa2237d22cf1aa87982d920899355252ceab92e60b7d371056792f271aa60c3ccab3) (k 6 10 0x82a5a8796adf3041630524509325be8d89fa2e93b64b14cc93b3e22bf22a67a4e3262e2c4c94263e43c8e9b64fe23572226dddcaaa5b1749e623551121e6fd9c9717e6f9aa88d5c88c9d6725))))))))))
(br 140
(br 89
(br 92 (k 6 11 0x26d0546c8f6ac7c0f31f21d276c91b4e48ea6e3eb560a1750564adc47582b095719c4a8a25592e8f1562991e9f256b76a9930f11f8ea4647cba12e9da592adf) (br 100 (k 5 11 0xd54451b1aa2ba36a7a1e93088ca4fa8d96e6aada3563ad903fd5daa9c9058dc7d15) (br 108 (br 91 (k 5 10 0x23ab8882b0a829886988892ebd114c488a63613ea748ea2291) (k 7 15 0x2745eca4abab927b589d2448905d4e922852aca933c4482a6a9496d2f6231b09382a6a928459564de0cb52545a92b6b88a3c2748eca571584e2a096d476221234d4e220a229d1e4d204f99c974e9c50a274511114e90a712c8c2545612da8e8fb11185124444158459504615a97d2236d4f52ad5)) (k 6 11 0x712553acd0574e8e6559278d91ecf13191a76aca6a8e923090468ea82a3b296fa7a23adf8fa2a2751b4a44eab59ea9))))
(br 86
(br 92 (k 6 12 0x10b48d6e9cc7d272eaa4afd0f45c8b91523f1b5f96e879294d64a60b6c87851c7c934557e5bb540d58aafca34f64698a2e454c185869a04af8876daf49910238b55122653adf) (k 7 13 0x14b4ecce465294ea4b3453b6c8b8ab23e922cf5b52c8f11e94cacab99b3c6aa6a48951585311be99a460b090495022891b292369cc15128a8db4154e48d054a491c6d9e0cf40ca46fa37054e8d319a9d1fca722e46e9299b3e22a9))
(br 83
(br 92 (k 6 10 0x45c8f36d1f20a5fa8c2fcbe8a8c93d8db2fd4ab711f49d373260a0ed3f14db612e4dc7e171b11e448f623d2e8ac948ea0ac1) (k 7 15 0x1054ed294c46499a1f4298ce8d97c8925db255c8b8fc6707e3397ca59992b1ad9f110d61ad0a8dc940814e91a8eb662212f114559211d6cc457a6687d1ae4a8da8c1b25badad6a5a568d9b61291cc812c8463ecfd37254cd324be8a94ab7))
(br 95
(br 103
(k 7 15 0x25d174242c35b1264bcac530ce23a2f8b0676c88e8ba8d3a0faaa94b14e62359c68a28a9da4e719491755c449487d11cb3c5c9751c94ab92e9395b53c3715284a5d1f51c6c929568d8ab09f388fabd2d44aa94669565a92a792045a9561bd3552a26222469ac6d2584a3c388c2294bd4084b8de4391647a749313a468715057a23d1f08c8d1ad129f0898b93f234ce4ba8c952adb2d5)
(br 108
(br 138
(k 4 8 0x2dd095b49b8d6aacec6ad3c6da471f43d31)
(br 152
(k 6 10 0x22e8e91d9cac2b728a274bd94955ad87143eda4a50f2acbe2db650bdb6cd66e23d2b1127a93a3f1b)
(br 145
(br 143 (k 3 4 0x4aeaeb7139a8a82d5) (br 170 (k 3 4 0x1514f5331aa5ba2327) (k 6 15 0x12b15b6b53f65d339b91ba794f56e2e93de48bebc4ce6ebbabe46e9e8be2ccba662ad1b938ab8b927425339bd9c5ba4e471419291728b37889411464f957176aa4e6b)))
(br 75
(br 143 (k 3 4 0x1172564db5539) (br 71 (k 4 6 0x4ac5b90288a6c8ba5687a2cdb) (br 44 (k 3 6 0x2ba7288adc94a14a3) (k 5 15 0x298d53390a2ab5b6ad8b5ad3b4ac8b36c9b5b9467d05b9467dc183eadcfe230b78ba4e47))))
(br 68 (br 180 (k 4 9 0x1571dc8752c951471726b3743d1f) (br 187 (k 3 4 0x9ab54adc4525) (br 194 (k 3 5 0x1174745eabab6a3b11) (k 6 15 0x11f9fd463a9da0a9aae24d6c226cc9254b92d4e230b544fc918ea6b2508f93a6e5ad454ed2728b1d9fc44829b688a771b)))) (k 5 13 0x274952d9b6aba3651e2d2b23a8892b792368896a9ca9f6726a88d54339466b))))))
(br 138
(k 6 12 0x494505295cb5427c935cb6c2c93d2f49d23f415cc8c5cc1464ab294a0a4d52940ae2b0a628918946d9292a44bb96eab88f4c66e123235063f09236b0a7292946a9)
(br 143
(br 106 (k 5 7 0x414a8c8c2752e288a34487146d4ac90fe253515dd1224d4a2af5150646b9) (br 141 (k 3 4 0x6496144c14db) (k 6 15 0x64891b24a25299a36e7225d2607f64a5ec2b71052f53a5a91a4792a6495e2964a505ada569d28a7e1fd2e3252632491ac2a2c750526e36d7264ca512df)))
(br 148 (br 73 (k 6 13 0x14a9f871256620fa988d73f45f1616f3f28d5f27f2546cd537c5b9ab27ad835cfe56c910f5b9468d90f4fdaab9) (br 63 (k 6 10 0x37c52a62c9204479466aa36892444892e528f2348e23251240c4422eafc8c976f99a17a4752d2d5022891adf33512a9) (br 58 (k 5 8 0x42b242a51248864a25235cb7cbc8c91f5124b91f2524f1b112d5) (br 53 (k 6 13 0x5ac6714c0e2a92e4c944ab610234aa4c92e44e99a519889b972ab1dc8b2be46df23c225bea30db444c9448b3c5c99cde4725172d5) (br 48 (k 5 9 0x2c238b24a90df1c5525299a22593110572d55b9faae93c6cad8e296972d5) (k 7 13 0xc91be4eaa4aaa62b90df275523557224489648bc275924c572391724486a45d27d7af223aaa4793437d5237c853251208e3e9c561505315c8b746d2249cdf43f5662da314c6aaae91a363564e9b9bf5bcb90c37ca323c64c44d54493b49e46528df44663330a54e92d1f4cd0de3b956df28d2546cb75487d224cba6f9d59c474c5556484eb7d253557257)))))) (k 7 14 0x9aa3a82b7c6fa248124509334d51be5b864a7461888b504d0ec9b2553ac94244e9aab90ab6f96ea99184e92b11424c936c49902d55284fcb917255c8dbe6aa74be091c75054eb7c9a9b7250a92d53a0fa98a75926dc44276a240ac2276225cb551333))))))
(br 149 (k 6 12 0x9734c2f1a63b23c9b15713aa3147872deea2dd554c6b247c9d0612752e60c2ece28ec1abf292471fa5b7c6fcdc4ce0a9dc9c2de1626a8f1acbd5053b4a5ab0f) (br 143 (br 111 (k 6 12 0x12316ac125c45ca92549ba8c51988954f52e2b6baa66a7b6e467f09b2d43b9164da5e3a4b47d6492d1931d948975ea251514b1470b46cbe1447d45d1e2a5369d) (br 135 (k 3 5 0x4551e35b54b7) (br 91 (br 71 (k 3 5 0x1fc22d4a4eb4c97) (k 6 15 0x11b5acabad70b22cdb0d325db24edcc3e9268b8c936eda5b71abe891d5d6b584c14e63a968c934d1b4ed6c858fe4e9926992e2319246d2e2f077699924b8ec324a5a36972f91c6493a4b8d5275b29b)) (k 6 14 0xa58f64d90b2fb546cb04649b6124755445197daa3553616ad52651e2d42d1358d10f6d5745d4b465414976088f26e369f)))) (k 7 13 0x3552e4fc5c4a51232497858c12e93adf13a1029a9832512e91aec988ab25d6792b64db47851d6747c2c91c55be939153044fe1699a2ad513a8ab7e1f4f12d2f51b988d52cea5ab32536c6d9a6b749c2b2a2b54d985a2e6dc3c9493adf47847c3d2713a8ab7cd657c9927c6999285add2737cef37)))))))
(br 132
(br 146 (k 7 11 0x5c452c699ac9b91ca494b241c652d517a274bd4f652db08725c4dadd37918d54a5b74d14baf99e2d8cf458d659d5749eb62a4b749ed648db71d0b9966972e6b71173729c6f96c6ba5891a2ab729db72f) (br 86 (k 6 13 0x12f252d522c39ad6189a72e8d3de96a5aca544952225625cc144590e9b866a2d6f230b65898b225162e4a7358df234a957eb717) (br 92 (br 141 (k 3 3 0x27b0527f29) (k 7 15 0x99a47576d9365cd2fa592f95905ba8dbb59054551db0adc23ac934d6f392d6a58c95b89d9c952a323a368b1b69314fe7a5e8ae2f62a2f4c23583892ab75b49b2a53a48d2947512df282b088924eda14a5d0b43dae97ad5)) (br 68 (k 5 10 0x13d416a236d1a549a72f1494f555a891a4d9314f54969b7c829b694c6c48e92d5) (br 158 (k 5 10 0x4be0b915b46d9529c90a36e365188bac4792a5be669b295) (br 164 (k 4 7 0x274a75492336d626a9b295) (k 6 15 0x1c494a2a539046f8835118481091b54b54e94e913643349d13aaed15615b497a9cb6d344da97375b91726f2f5196d334415695894a5499a956f89bc5c599ca3628d3946ccb31)))))))
(br 108
(br 130 (k 4 6 0x4a972d528c2e4b1a4a831b15245497c8d72b7) (br 138 (k 4 7 0x135525411414e52f5c9131d23b31) (br 148 (k 6 13 0xb914d5b94731122b0aa24a8fa5c85ea9b415468a5372a1b74546cd528f0266d6bbb9515342dd5f2a4d3a59164da5cb333e3a5751d17abba9b5116ed313a5ecd66325) (br 152 (k 5 9 0x1171b73532426ca392a720fb535b925478a32823aa2eb75cc751b) (k 7 15 0x4e4a7525411aa9ca2427b235b897225236aa5eb926a1731d36d23588d51f45ad5b8ea2e97a6a651535bd458ea6b6916e51b2555a8ac226ab1545619c89b4d4a990247946b787d135aa25d235cc744a9734549e8325)))))
(br 100
(br 130 (k 5 9 0xa6a5e226366a8893ed246a962b0ae491ad64da565844ee256b6f89d37d4627489a6a5f31) (br 138 (k 4 6 0x555252466da3b4917292aab4123b31) (k 7 15 0x9d1bf29123a8a82d51235b98345d296f9236aa5e2dd5bb0ae4535be9c9614e52f535175b8b737e533113a26d6b22d265252910ab696e93cc4a28d814f5b2b96c3b2469aa3a9493a6a8a75c8fa9b22d1b4b894973572752f25223696b5a8d1b26a38a529cb544a536df44815c75948fe9badd1b3556725)))
(br 92 (br 148 (k 6 11 0xdb2e6adabea894b5aec7235dcae8b1568db48d7b3113f4e4a525d6e51931294894fdbe6ac75270a25292e8da5e519ab05) (br 130 (k 3 6 0x538fedbabadca3) (br 138 (k 4 6 0xa88df58a831d58c9a8b728e3b31) (br 106 (k 3 5 0x1411d49314461) (br 142 (br 111 (k 6 15 0x9aac50e408ea5ea2e528a51d48628cc42c5164da563fa5c98cfc654bdab96f2313652a7ea4a4689) (k 4 9 0x9ccc5b69192e57d4ab74bca3)) (k 4 9 0x4c426c8758abe9a97b234bc505b6ada9717)))))) (k 7 15 0xdb34e469789bb6e2e67c945ac9b6f99f0529a978d32a64a4a8a9c96922c254b7d131d46c56a7a16ed346c2374956b7d61588a2b3cdb2464d59e6dac577929616687d234cd2c456c89244e2a4a6edf58495cbca5ad626aa967a2e224bd2b4a96dc966293892b7c49497294b35b9256fac63b2923aa68a2ac42264b1d94a2b39)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, false), (107, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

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
    ClosedState 115 238 (0x300040002000000000000000000000000, 0xfffb0100000000000000000000000000) ∧
    ClosedState 115 238 (0x200042800000000000000000000000000, 0xfffb0002000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 107
(br 95
(br 92 (k 4 6 0x3d12736db444a2b5d434bd) (br 64 (k 6 12 0x9e91a86a8c6d1e430a5c454898b818c8ca2438ea9d2448ba229522e868754ed5f91a22b50714e922479264da22bd) (k 7 15 0x129124951944b8e63f92223c47a6c9128d6a4649b15584adaa280a8d4e92a0d6338eea32d49d2454a8922a6788d23cb7528b328c9325448a951259092848b529446a7512610a31849125d4a4e8a55996e11a28a329d2457a6916a5b94aa693a3697a1229d2f5127109d91a2e948a0a4e9ec8d1727b2948a2279)))
(br 90 (br 137 (k 5 7 0x26f2746443eeeadcd456e6b3b13e4e93952c5d11) (br 81 (k 5 9 0x123449325c983351123c9829b1beb691a4ec64b7) (br 67 (k 5 15 0x26aa3a6e99c2d414250f43467c6d1f15d274154f66a37ca517444b7) (k 7 13 0x8126c9d2444f9664e9364353222f3513b1913a59c2c489129ba58992534bc89371bd0f14743e528fa2f4bc189926c4dd2eea275612324e8f659d2ece1370b5053548c91a534bac9ac1647d276fa2754bae90b48eda5756dba89d266ce27c5c9349d2667a79)))) (br 135 (k 6 14 0x264a3182459224a889465324e9665e96e8d1124885b92aa33c96c12a8d5199421c955993a529b647d4697079255135296e21665a25666f) (br 140 (k 6 12 0x7f0dcdb132b6a8c5193a5e8a36091336ca34ca34468ba4ea7a1c57a11252a356d4f4bd609725b17a5c9944b9b6609bc469024c8b9234810a33eb042d136da225152053a2949d26c591be7a79) (br 75 (k 7 15 0x127146651464c90e4ddb68d0b985a4eb69e4859354f49b91a3f7d13d4d64686a2285a5293a3f7313d91a4a94da43ca6a4a90e27db75f13753d3d91a4a8d93d93a3f552368f93d53d1f91d2c4897a5997341) (k 5 8 0x2645d8e63fa544da8c28a2e9d8ea4c97adb1465e9674b))))))
(br 95
(br 92
(br 82 (k 4 9 0x1466f87a16a3c595b493aa2519365bc34ad) (br 138 (k 5 9 0x1e451122bd5744d54147b3a1a66b24ef25063ead12345d1e2cb3b3d25f0d) (k 7 15 0xb5927291366dc5d2f1271367f10c572de6b21b971566dccd1f9b88fcdd3bc7847e6e8ba4e5ba6cad2aec634c9b2dc2b66ea7a1e4997ef32317a2cf3d5b447ace8fab44faf5124a456947232894f37cbe15ab6c8cdb5b11f4d93e488919b41d136da26a5d0749da523dae88f59e7a48e1a97)))
(br 108
(br 90 (k 5 8 0x45c86911adb0a975a44091a4452e49946cf24e9aa22b3302274bd436122ceb323) (k 7 15 0x232b326cab28c1c53515711598712549f4b8abb8acc9a7812aecca8295c255991a7423e4aa5c6d28d3a812ba051abb32c19a7550a44445152482849e459a47194ea1a89146224c085aacc8c4fa5d3a2aa345186d23c6991e5115651a25134ea2a9111245c2fa2f4d26e8b91649c8d3a47c5323c654b89749d1f4d893a2f234555626c8d1d49d24546224711d566bd))
(br 72
(br 68
(k 6 12 0x1a7691656747d0d0ba1a69d2b2bd4f87f5585d5294686d542945d334952f4973f8aa69944519569a9944ea1a24d5ab5)
(br 138
(k 4 7 0x15a359e49a8d4651243f93659)
(br 75
(k 2 3 0x8d2d4bd)
(br 103
(k 4 5 0x1fc8b90e8d15ad30abaa8abb3a3f27)
(br 82
(k 5 10 0x938de498ee8d13a3ba7651adc1ae768b85aa748d949c449ab41fe52274f2410e21e4fe95)
(br 40 (k 5 7 0x25e8f96321b27948952b4f212a9d8486b15cb71fed323) (br 145 (br 26 (k 4 7 0x8fa5e3aa2eb721b270af27da638a4e6d) (br 19 (k 5 10 0x93ca4ab45cbd16b4352f93a2e2b8ee10d94c9c5745c77309266d) (br 12 (k 3 4 0x8ba6c36a1b2723eb7) (br 5 (k 4 8 0xae3f82f3711c7721a1dcdb2724eb7) (br 54 (k 4 12 0x948d6b3a1b2745c3715c7708d948d2611d493) (k 5 15 0xb79495697ab2c0aee66ac73753c9bc7d0f25284c5c2ad172f6aacea1b27)))))) (k 3 3 0x1354bcb4a5317))))))))
(br 60
(br 68 (k 7 15 0x519346d29a55d2b454d3acb52ca94922236ce459acf59b68b35368a12e59d5d4d5b5154ae129d16618c872a8550c9394a48248c394a612ad2ba9e95a9502cace5999d1715d3a4d55fa68579e9552cd1f234ba56a942549d2b44d91aa594887c8e769783fa962ecd) (k 5 9 0x359362ca7465254919093362a67ab45693ab50d66686a5692a13a9b1dcb2a5))
(br 56
(k 6 13 0x11733d1b4ad2736c8ba7667c8e829288f9ac246792e274ad1554b1908d4e866a74935e8848322fa74bd4f88fc64512355a0291448daba747f5288d574296ae69a746d2b4bd5a8ca89)
(br 52
(br 68 (br 50 (k 0 0 0x0) (br 140 (k 5 9 0x4a56655a753d08f43d3a1dd46ad1574ad3a56a945595abd0c2b4a469da2ecd) (k 6 15 0x49cd306d43cb34e9268692a4d94a5595a45c9751a342aca34e99a2748d144cd19aa5ab87226f0613a6693655a357a69d5425d1a4d9a769))) (k 5 10 0x6d13a49a5c9aa2297ad291a9a0adb6b07395e49ec65698ba94cf))
(br 48 (k 7 13 0x55164490a523d0da087a28b7232865be89d51535aac244a96a56c64698398ce9d34ccd25d1a06d4e9164bc9c19d3a3992e8d1fcd3aa8cd11556a2cd311524a1e469a69d25e322ac7f154ca11a95d156d154412956a89) (br 44 (k 6 11 0x9b09d8499a5113a4dc54a533c28d2a558b315669d54514e820a32aa8a29d2ac935e82ba2e9b21aa32469d5a83ba8c379029d1cd4a89) (br 68 (br 82 (k 5 8 0x13b26d9a7f26a4dda58ca8c8c8522ae7f08eaa4d86746a748693ab5) (k 7 13 0x438ce9f24c9b11951a541fd2ab32ad3512559555454848d68b25d3e55af442419154cd8c8a3288a346ab423c368ba6b17a51c7cb3468cd5148ba52acadb0919a84a0437804468fe5e946aa4d52956545335098ca744e91a2d2ccd64321464ed6702b693548d1744451204aa444ccc94566daaea1b3913b192093b4d4cf24f2f47c23e6a91c5e12b5)) (k 6 13 0xa51542f53b33d279195547c8f14a6b33e2e2be7f24c9d1ac4e94a2a8c7512dd2797846aba8f5e5559ac24368a26790d8a9245e9154e94a9e8cf2953d4a95b19))))))))))
(br 101
(br 135
(br 91
(k 4 8 0x3295a95cbc4e8de5a88f3ccf4db47c8a966cd)
(br 87 (k 3 4 0x4a51922e9392e99) (br 103 (k 4 6 0xd73d2c74b12f2f2b2a325f13) (br 75 (k 5 13 0x48d634ad83246a3ac2a0a2e9a8b9979754b47c4e91a4091248972529e442d4d3fa8cdb) (br 63 (k 4 5 0x575dc4799c33d9c91aef27) (br 55 (k 2 2 0x19c57) (br 51 (br 85 (k 0 0 0x0) (k 4 15 0x3191a868fa47a94b92b47328cb31ec8b16c65)) (k 4 4 0x5595c47a9f1730a91aef27))))))))
(br 85 (k 5 9 0x66c8d4d454970be9294745d279192f4f4a3a08a7ac659a3696264ad8cb3c91a82a5a32af) (br 140 (k 5 7 0x11f4bc5cb712eaf11a4c8975e95a8fb3c9ea2666a3f27) (br 90 (k 6 15 0x4bc4bd754f55944e6a295732b4979399349616b48438bb2f4f513af8ad25ca39188ba8f3557e96cf2be3792e91a96264c23888744d22af1239790eb7) (k 5 7 0x2bd1f33cb725e8b9466da5c6f12f5ba4e8b84ba94ad2cd9e79)))))
(br 92
(k 7 12 0x12f48c971561b49914697a3cb6aba5e8bf1f03ca6e8f9ea6d2f170d659a3e24c952cc9f07d4358291ad489a56ab34d1e0aa498feb353d2b47d2f0f27ab695a1673515b1942d6a4655142e1e1fc6342c9b1331915c894b89b59d2b232b355885a2e8925d1569b7c42c8b9ba3e5993647d351953d6356d2b6324ad1f1961e24c9721da6b7)
(br 77
(k 4 8 0x52b7c911ecb704b8ce89265be9396eb3)
(br 89 (br 108 (k 5 10 0x2163795626b0b464711567f4b93f0f21e2649ea956a55b3c4ba3243982b7) (br 96 (k 6 10 0x339164a95651d1f24d2e2ad3f0f07d5a92a21c77134934692eaf0971dd1a4a6321268d9ab7c2352a4992eb7) (k 7 14 0x2bc9d077978751de261dc8243ad45a93e8793a5b13aab25c21ccd12a971569f878358ae43ad4cd678b519a8892e4ac65be8921e438994b8cd6784ea355e690afa656a2bd2f47e96a0843ad4899ba4616a9919e1e33c7f37d0f2d89f378952d4994b9c40ea55a3c9921e1e12b0f4b8b51fc4a52b47d0b8ca1ecd6795f1c51115a8892b1913d5f632996f9e4b7))) (br 137 (k 5 10 0xa3aae8f9698ba4ed308f2bc7b455a73719eab135c48a594ad30f22a33f1633d1547852ca6cf19) (br 143 (k 5 10 0xb719e94a469aa2a4cc649199a55d3745e96515b6d326a91c3c2269651a5e2de46b5) (br 149 (k 5 15 0x29a38d1d5721c9ab7c91cbd3749c69abc29aa0ad297d154f58ececbaeeaba6e93c3cb7) (br 71 (k 6 15 0xaf2dca548d093354549c698cca64691e54946569358a0e24691e5495a74645f1645ef286d3ca69612674b1be9f671124896a33da75b) (k 3 4 0x16aaf37cb7)))))))))))
(br 139
(br 101
(br 95
(br 92 (k 5 7 0x13127a56a041788a4e89b43af49892f2909d4f4bd9c95aa5) (br 108 (k 5 7 0x5353d08f4c66a263352634d468dd25d232473188a7446a2251952b5) (br 84 (k 6 12 0xcf19e8a8b55b49d33448af46a22447550bdaaaf2592a6a291a27caf29f1649f3a24f0fb3915296f26b04ea968a26b4544e531f13d2b48d9485b43d335153a55923a9a3731) (br 68 (k 5 11 0x4695729d154e95e48a949494a88ad447d362d48b3891abd29a5ea52cd09d8face98a36ad) (k 7 13 0x408ea329272dca3291245e8815a99a5295b1915a9aa5252c24122bd2bc2a922a513ab5335025909b948ad9c8bd848a5334ad8c9842457a5796e3759a1bb114e491528cf569a4294bd14aad9489d2ab1137d6114a818c8a533c9748d319c88da945a95b354a6127106d48840a75ba445390a4354f4dd2454a26d6a29cab28c9f2348722d5a79)))))
(br 110
(br 141 (k 3 7 0x9ea5e66c9cc542d5f) (br 162 (k 6 10 0x2324be6a6da654d0d66d99b411322ad8a6695a5d15a690972ac9f29cad9a8ad33682a6a04a583e1e6be4f51926d2e4c61e33556a5) (br 169 (k 4 8 0x2669ca469b57c98b149ca832723f19) (br 176 (k 6 12 0x4cd4f89cd515425195049acf442eb2b6a2684cbcaa97a84a2221e828cc9c264c5ac8a246acaa097b39) (k 7 15 0x1094cad4a52bca70ea5546365d02e191926c91dbd4a25d6a232992255e56939294af2d4adda941465154f74e2b4812344ca72a550511cc93d4d46bab339066af88e87a476fc5a74a793589a329e9334d5234c52f2174f59d5fc586fccc8ca9ccf42f86266a5cbcdf0d643ce76a4f531d38a5cbd1111339cc9354bd3d1b34d37edeab)))))
(br 90
(br 137 (k 5 10 0x19e60df44959c8b19ec2aef4b5a55f12e54d9f19) (br 151 (k 5 8 0x4c4a9a5c98aff73304859525bda55f262a2c3c62a1f4b) (k 7 15 0x388f647b3c7735cdf2bcad11a296da35d3a43d6e569e49192e988df25e962dd2742ece87102528238fa98a5c7735cb726a85b3cdf2e95e23c772c2af35cdf359354a4992f50f3d04ba042d27a568e44b9825d9a8a24ccaf3151a1f42d1349d2b451236521b48d27532275570ee44b7c85c6d4a1375d274ad888cf25c9d21d7aa3)))
(br 85
(k 7 15 0x2b2a2c94a2a72bcd3cc5cf56729e9e94f51d534ce6212ea926c99c2f161bea942ecf4114f4c552a894f4c53685da4a7a835f19a5c862a6b594f5095149ad3d67a5d544f6f6a59595156728b3357d31c583394f33bf866ded4ba7c3c3351a4f44b9e4a3335523358a21c974dc8c2f6b210f8b2474fa5a7a66c649e8c7abea2d35399a9334f45ece63298a5f13)
(br 135
(br 75
(k 5 9 0x1234bd274c485a8eb929aa0abe91a8ea5a4f2913d57d4fc593d4bd3553e9745)
(br 50 (k 5 9 0x22a44a9a9d51467913292e43159e919728113a94a8a8d) (br 45 (k 5 7 0x77291021dd145716e731314554e458574f96e9d) (br 40 (k 4 7 0x8946a329d24e98a7b29584b9) (br 35 (k 4 7 0x9199e8119e608eb2915a60c449913656a328d) (br 30 (k 5 10 0x1328ca75455852914e3d936459be22d9e5b8b7479e4b9) (br 25 (k 4 7 0xcf37c40a7c8b23cb713a22c6d408e64651e8d) (br 20 (k 5 11 0x466aacb91e9494a9d0ce1b9ae6961cb710222aa728cdf27d3a4796e5c95a79) (k 7 15 0x4c54f13a949737329e98f344f5619491e5ce446be624c545a7898ac29d4a6e68d14fa2ac25cda44d9290e8a544973584a2d3c6da6d1b5528a2b8a3136b0a343cd553a5c8042b3575dd3348d4b57f161e54d515612e69eb3d046099f1914e29c3f5b93e2dd1e0b0895399e3d9be4d87b5b93e478a55c898a7519585450d25bca51a150f6458a74f91247898e2d7f253731b6a5d3d1a1f)))))))))
(br 151 (k 0 0 0x0) (k 7 15 0x2253e5b91e57a7447d4caca6293ca44799f1b14a274cd1023993a8d19e529825c8f696304cf1984391e1e96e57a75292e64613e47a3f23304cf2392549d392db334f4a228ea0a4e9eca553514571cc6b91f21cb791ab69d2d92333cc122450652496a64ea8a8d32c6447d1ab68a321cdb5e9134e927495399e89f23c2791e572bc4d546cf47e4697)))))))
(br 95
(br 111
(br 82 (k 6 14 0xdd112274ab2055244522089735508c28cab25c932c8476709d5489d2b56ea8a6a49cc48da964d926d709b44962489728f1b62e5366ea971f) (br 136 (k 5 9 0x11a4d5ba8a912b11ba46ad4948d238962c52528cb34274cd9892ea9) (br 148 (k 5 12 0xb12b4cd08d4f562579464e88d5496a5ca5c498ad5bab29acc4d08d3ac8ad465b689) (k 7 15 0x37539122ad314a91026e96a11e815697254d044688db426ed3541283b3035cba2647d650225c6bd7c712344ecfe2b8d68fb4cc52be6998b8f2a4ba204732748f1175346d264f48dd343ce844c69b9562446d6446d9498953416d898a3e9718b155bac447aaa3f9268f8b12b4a917e9a4dcab516625f4b98a9194e5bb35))))
(br 91
(k 7 13 0x129444b146c3bb6c5ca6c4ddb636e4629ef69da3644561ad869ac48126284a3ecd314d9a69442d89656e366d9365f0a9468ea9a8d734cc5588a988c5426eb12748891ad90ba4eb16b62aa4798a4301c2fc18c5498c516c9b8fa5c2e44aaa44e91a2eaae8da45b68895a46c8f26d9aa5)
(br 86
(k 7 12 0x2b69999e4d19e791b7292764bdb655894b4d5b49ca98dcc484af2589721a4b1234f2234813186dd5c5328d2f9498b5f5374a4ab2e54a6b23246863235b64659a67a3ccca728ca1212f9aa04f233d5258b14979a163c6791a6edf5232969648ca5d58c5a2f3633609897572af2f6d8a6a3ca355eb71f)
(br 81
(br 141 (k 4 7 0x9b15b14cae4d88d20aa494a22549b2c5) (br 151 (k 3 4 0xb9d2d7b18b3b) (br 136 (k 4 8 0xc51e45e99a46aa44d66e91a2a4b99ed913a89) (br 166 (k 4 5 0x3c9b2c515662aa44e97a6c98b39) (br 171 (k 3 5 0x129234316969d93739) (br 176 (k 3 3 0x4548911acf) (k 6 15 0x3695f41235292fa94a1ea8cd4a0a6a949b21b59e5798b3926a4d673b169c9a92923f359ce749aa73930c54e6a65591a9a97294e244d6737f26a9497a35d4b75)))))))
(br 141 (k 6 9 0x27ca79ae9b94da31624396a528ed5b1ae9b1b656ebe294dd335361ba9bac4d96295529e9cc8d5f5064e8f) (br 136 (k 7 12 0x18b3b22d5b36ca2aa6574bd236522c29d1b7291fd5c4a5b6a5cbc4a98a469b22356a364b14e88121c489c4735e94a66a3c9d87635d366d9454a6ae1ac4b36f26978b11e4d94794c56cdb64ca62765e26266a74a5206ae1ac3b18a9b16262a2c3c90eab36d1e5d) (k 7 15 0x3566b24ec699b6c4bdec4d4a5ba8cf12c92ab52c26293af68210eb2b891a224b95892333d31949294c4cf9ac948a99e36e5f610ada2c9b36e4b571b66799a1e58a6c97b266ab23f4b97d34bda962bca555959505294d64b39)))))))
(br 83
(br 105 (k 7 13 0xbfd147f36467d5c334cebfaaf1106c93a6d2251533d332504b9bab39ae7f0fd7f27d3267c6c9493b26a9899e9a929136ee221f94554c9d2e46dca4bb44eae11ad6d34a6d9535445972eefe2ed674a636ad13e8fa1e47e2ab7) (br 110 (k 6 15 0x36d274ecab26c8597623d562da9687ae64d50b9ba3f2f0d747c8fd5d4d26d327b06bcd49b465274c93735d1f111374c58a85a4e4d89b3dc6cb3936b99395ccd698a3ead1372ad1f9aa3285936c1) (k 7 14 0xcf304a5146929828f8af23ca78ee15e8f8eec2b99368cb1423d1f5d8b6a588f6db666e25e5791e4db6d1947ccfa0a5c33e9633cc1859374ecf635cc54d89d16e7315c8d2d8c5365154c4cf304ca1ec9b4bc3c2b513978ad4d64a889375a50f46726bf91926d8226e8c9fccf43cf662da31ad695554b4648cdfc8c8bb25d8a66cdd1347a36ab)))
(br 107
(br 110 (k 6 11 0xb52f4a50f6338e64dd0f47c445bd323d862cdd4b478be67c6c2229ca3d1f5888f5a93e39a36c113626c87a3c93588b14e8814453e2da9b57d0b4d54adf) (br 105 (k 6 13 0x21eb1314b54d9265493f1113d9883ca6244a6ca93149fa684d926b18ab7c46e468aa62b753c1fd1f43c9f535112dd1b9191b37d1299) (br 90 (k 7 14 0x91a6267a8caf99e7b19e51a3c4793546546c10f660a62b0adc43cf6272a5a1f2347ad26793743e622c4bd60923305315bc944f696b9a6e2d8b160912988b6dd59326f3952b7c27a2fdfccf27d4f9188e42cc5a58bd42cc59bc6c8988dbe9192347dae97b11) (br 135 (br 50 (k 4 6 0x4cc94df305111826c97a5496e8d) (br 45 (k 3 6 0x146810ec571cc9d) (br 40 (k 2 3 0x12537d11) (k 6 15 0x13644ac4a5444609be92a344da9f414646fa4a60a220b13a23c732751a152225894b4687ca588931562262df494c1444f2291be5b8cc4c5be60a4a889112dd253051a3d16e60a2252d1a47)))) (k 5 9 0x8f136b73044d8ef2513f1129e4dc6c2c28d4f5825b8c12347b33e4a2948d889bf19)))))
(br 137
(k 7 15 0x69b3d5b4c498d5c69d346996a33e32df4bc628cf265115a931262df27c94b3da627288a9acf4bc8755ab4565899aa6214a58a6a5ea667217a58ce6c24ccafa6a62cbe9aab8ab12f4ba3c7b1314d51e97abccf8889f11e4eabd5a2333727b6154cab6093527a9aac4c11369f11e45abc9aab4afa95bedd0c14b84094adf3156a5589ab7c9953da6b9)
(br 143
(k 7 12 0x7726c92a7323162b54646fb4c37cc18c8db07329ae67719e3f976252df2ec7b579ac6f8f69b69847b3ca2a1298ca4994d56aad0c18ca4628256a04994d4a55a8df2dda6b92165d9b63d8cf5688f2b6ae1b65d95b454de722b4b52c4a54d50b6f982dd)
(br 77
(br 167 (k 5 10 0x88a62b12d4a52b4c52e42b5ba629729f0c16e98a97) (br 185 (k 5 14 0x37c97374564472e4593150919aac9466dcc5be18a3eb7c5faf8978790e5b93f37) (br 191 (br 173 (k 4 5 0x6da5c5a89db152f23246dd) (k 6 15 0xdd9b627a66dbca33f8865ecd65ed9b36f2e4ed1b54e8e19c8fc1a66df2b29e99a9f16ab7146cf9b6c197697)) (k 7 14 0x4fb1ec50896fc6415b4b57c5b6fad42b3354f53b4c45b6fa36dd18a6e8dd3fabe970989e61e9189898252b7c7721c9f5596a6985492e5aa32df2dc36c3c9f6290f27c5694a4a9315899a9eb7c52ccd4f5be43c6dba132df21c9727cad2dcc113d6fabe5b93f3946d7337))))
(br 71 (br 173 (k 5 7 0x316333713762ad43ba324669e9724e988df3051146e6edd26e9196ab9) (br 179 (k 5 8 0x2968795e5ad3c48e9ec524e42d19314764f4ad4671642cd6dd18a6f96eb9) (br 92 (k 4 7 0x4a4b12ac5e98a6f8461da5cb5) (k 7 15 0x4549b96a87a474f29e2f26e6b0d667d8425e6e5aa46cb923bf9dcb08ec5346453e1e8c8df14b67a1e66d3d565aab485887c9d354650ba790b314c4ad2aaa6246d3962d3f4642d35455555e531216a5d3c98a6fa3298accd51942cd648c42e6e5319a87e8f2e4d4c51828dc2d192369194d4452f4f4532b66a4d50f8593946d8a8cd3f1613542e9eb6aaa989359eac256a338b0f66d94c859aefedd)))) (k 6 12 0xb721caf2ac9f13e455be2ba46994812165d8f6ab4b96ec50d32d4ab988af2dd8a952243055e3f95a438c14f89727c9aabcad295bedd16a919566986d4f52e4396eb9)))))))))
(br 136
(br 147
(br 95
(br 91 (k 5 11 0x9b2c4cb19a628c548db2510c54695a43952589ae6cacc126178ff3b4a58a97196a5) (br 101 (k 5 11 0xd96e92e870a24492e52ca42748d6e9b24495a5494aab12599889296ea54af4cf) (br 86 (k 5 12 0x3749d977b28b3376fab6a8a9aa1a22cd358953491025295d6eccc48952408a9678a2c5) (br 51 (k 5 9 0x2aa92af55d4b440b749d3342cd0e4f8de2ad9e524af4ce4625ea646c8b2ae5e8f) (k 7 14 0x275454a429c9727d3b572eaa498b1b1451949d4a6d68da772f0bd2ac87488f226c9f2acb31ba9d2951225a92b3c87589b28f09b3285b4ed2f4ad1b399234e8872247919e43ac4d9478fc6e9534a545b589dab85edd4c55263646c8b4ee5e2245e90e55b744f8dec1a5eb313e55b3d1e490376764c652679c49b628669c4a9a4aea1ac4b5794c2a4e63293b14d234e90236458dd54910f333151e5d)))))
(br 151 (k 7 15 0x5995a5796f670b3b391c586ce5316632d5e4f9ac34785585968f0cb579dc19eb321c8f2bece3be5c8796743cabaa8dda08a0a736796a9c166ab678cb4b8bfacecb5b8ee1970f25d412a6dd11aa09bb0b28296aad4e5ddcc156cb1ad9e12e55ae6dd4b54f4f0af96947544af54dbb13) (br 137 (k 5 11 0xa7c649734c2acd3b58dda3abcb7aa6375195468ec1b5c56e8a516aaa8a629aa56a496ba7a8ecf) (br 102 (k 6 12 0x1374ac3c96652a521b529294b34886d55d0f60952a7166304a953a7c4cd0f608e258902af24632e1e69adc5cd4f5390f12254aad66cf) (br 88 (k 6 13 0x1ba95a3c23d0f1fc974edbaa711e8784ba4a8f43d324b50f5e92d43e529db5c43daeb716ead92ed30ad47887cad7353d4e4b52343dae12b55a44a943d66cf11229edd4ad1e42d4eaf) (br 74 (k 7 14 0xc5364c12755d434aaaba2ad1e60b74438d7949569d855a9cd728ab314c8f64d5767d9c4359ea995694a7614a9923cc12deb39f14567956a9a521ba991b28f2dcc1ace4425d0f678cf6c8af43d0d4b5ba375ae4de0c205311a5ba4e8996285d6749d5494b75) (k 7 15 0x8d3655d5b49d177ae93ab52944e5554ca7667b7495a6e879365b8bd3054e5984edba98aee67a9c5395e67ab4b316a5695e5396ecbb39772cc56952539a6cf27c9743cb7cf8b5304659bb67c8823dba6999ea72b4b326f06102b50a74caf4c12a6ea87)))))))
(br 135
(br 85
(br 163 (k 4 6 0x6b2cc4d98a21d5b3753cb08a7564975869ecb) (br 155 (k 4 8 0xa7132c52fc4cd4ba2a629daf629c7f4bec6b3) (k 7 15 0x32f2f2deb5a76dbcacbf10b4f8df4f15a5f8bf5991e5446f42d19314cf34d4e2fc3f37caf1bc3da9ccf1393352d5348c3f4bc6f1bd9ca7897a66a9a76a79633542cc534d4f8708f1ed4e5715a599368712b52d4f19659c8d53b390e97)))
(br 71
(br 162 (k 4 6 0x12921cb32533126eaca6294d3499) (br 152 (k 6 13 0x9726ca72cccb51d6735c9a93691d3c5252995996b3a9e9d1b23ca9294e645396f8b0ae35a663d8d3458c5a593737) (br 182 (k 4 6 0x4544397aa6dbca7d4d61) (k 7 15 0x123372cc26d232b16ea3b2c9b94e59997bd0db9ba56b39f4a514db3afe5366f592665be561b7639be543166e5396648ece2dd9652d37ace2c9ba4697a5aa6a6a4dccba3e0462a32cd2b25252d50646d70879a98a8c8a5464dd859b64b6d6a38c5919194d6a74f))))
(br 148
(br 107 (k 5 9 0x6dd354929b3358d5355c5769296a66a9c8caea5b3b) (br 157 (k 3 6 0x2d3554b5455752b) (br 162 (k 4 8 0x5bd6b23269d9d632cf5754c12ecb85cbd47) (br 172 (k 4 6 0x19653adca3aab191970b28ed3) (br 187 (k 4 6 0xb332ca593659862d354b959475359731) (k 6 15 0x4d94e2ba44636aa56a4ab29355d465a57a5a694b59ebb31262a514a5354798b34a4931a6a5aa9ea495e7ca68fad6b3a56a66b4aba36d2fb199b952ba99a9648eaaa9e2cae94b4de9aa3aa781))))))
(br 78 (br 89 (k 5 8 0x4ec584f2a2d349dab258a64bd137516765e9349b94ea5) (k 7 15 0xa687f27c9322c1713e4592647ab8af1fc8b9b90e14c674b93125723454a55bafc4b89712edf28cb75f98a56a6c1a78b5e5553162aa689b1ed3751662a70b7cad0b4bd4ebb9315053548d2f59e8e51d6e4b8a75dcb7c58632b2bb96e9925d4db0a8acb)) (br 155 (br 50 (k 6 9 0x5b95a9b17c557762b33b4af0e566a65ba9c55676669575a56755662a2ab2bf0992dc21d686e494a2cc515c094d3caaad7) (br 43 (k 5 8 0x298ce314cd518f65ba9c6ea9a9697ad70a6abb26315466f96ebf) (br 36 (k 5 7 0x534bd0d25b8e663102792926cab35514e5f93797) (br 29 (k 5 8 0x16eb30ce4392e5bafcd70f685a9c2fcd726cc62b4f229cbfcb959366aa81) (k 7 14 0x1be5bacc22cce6f9464b90e5bafc339465b8f6a71162de16d713618b6f65d830ce439ac43ccd7e4ad0b26cb71ed4e4545ecc5196ba042955229cd74c9b226ccbb066d95e9988735afc8aa62a735d02608442dd665f87b2dd4e6b85bafca735d021f0d35388b2bc7f28cb729c875f90b6b87965d551b47b2949dd354509b54cc5022d))))) (k 7 15 0x29699a76bf53ca7a6c67a9acb35c32c9b53d2229e91d48fa4bc97cae7666ab2316da6b8972946bb3d4d2d331a2a042dd7e4ed6d5654e2dd966b94b296536669dafd4f29685a76b329a4c99ecb266b1b5e8a731aeb9945564d7b38db4ed45a79334bd454ec5b1ed4b53840a8f4f5cd3753))))))
(br 151
(br 91 (k 6 11 0x2e66592f2d12b43a7610d8329e6e2cca925494b14a5436aa96afc5566252982b51b2b88b32b53323) (br 111 (k 6 9 0x256a7b744d5bb131ba5a92e4dc6755acc29f2d375414b897374ee24a9aa62b543b2c9b90e4b89721cabb6aa24ec515c52962a6abf) (br 103 (k 6 10 0xc508fb090b1fe3686b75230b358e8e1b854acc5b338cb23d134b90b3154eab28e42eceab92b4d4a943845b2c8f44d2eb5156525522ae6a12e712cd8abf) (k 7 15 0xdd2574b139315356ecdc4cc8c62ad49a8876592a204a962aac598b348c9d9565edb4c51565ed46ce9a971236bd4ed29ab88d0e27f4d4a9438ac99a6c9b75106e48d15b78863f87fcbb14a4cd66ebf16a629b6658659fc935fa5c25d965993725e260d649d5c870a309c439ac1b10edf3725d7e9f12e4d47f315ba294cd2c4ad2624ba2aa954498cd48a92e6eb157ea7))))
(br 155
(br 111 (br 107 (k 5 11 0x69a32266f69b22cb78ff1b13294a6b5b23645ab79b2f645a36add1cad917530dd53706b3ab33b) (k 7 14 0x4d91e971524e91e4f92b57b4d19162898da98ad43346f8c8b14b89dd2d132556a5653126b3b55acc5654f2f6adb177736d5318a51a698306b4d9b77754cc6564cd19b3194956089a6afa9699a571acabade7f26a8aaa35b9dafcabab2a79a71bcabb18632c6aca648dd36ee53d594c68e56513a98c54b5514d55946676dd)) (br 107 (k 7 14 0x2765bac45ba54bca671316234d1224a5bac48736ca34d963b094528e328f0c12deb251a266da7c99a4a315355856a3c90b4d5516e8b723c5f27da76f2f6a890d535834ed4642d51466b25bc6b4ed621628f27db74f2ae315198d8972c4a5478a92ccce4d55146448952c551852a343d5f50d4b56ebf) (br 95 (br 91 (k 6 14 0x364b52c458acc628d92a4b134d35a691b56a1a96cc4a514a98952cd12e5994b452b28690dc1915296de33eb7b14db0beb63f94f3b) (br 71 (k 6 9 0x26b3126b4f44ca8a6a8c91525d8a668af69e0c2b4b14493153d136ea2a4bb6c8c98aa796234e6323) (br 81 (k 5 9 0x56d44cd0d68a94e6caa44c5556ccd4b3c64468aaa2ab22f52948d1525d2234952c5) (k 7 14 0x599c46d8bd33472226e2918b348cdb299335bc2718aa71fd5a2b53315c7f0b96f61c1f2bc7f15dfca6b5252853a749aaf49ab76626698336d23a793b556264668a314b356d5c4c4592b5a64d8c197a7162a331b09d4d6622a9225292354d8716fa5acf3bc0993bb99a2aac5a78a75bd8753d338994d18c874ee8a26b31434b33155a67)))) (k 5 7 0x28aaa69a3c6d99a51a7c48c58ad58a539a76f18aaf))))
(br 163 (k 7 14 0x16144c23d2a2ce2658dfcbf8dd34e269f2369196760d619dd3ca0a5a69dbc558ab48cb525a98a72b0b758a5052d4e545a8a6a19b1b19a96ca46299b458c8ad23c95a36a769b3c6594e59abc5fe468c9a6b7086b76561574f4d8466b296a629dcac95a775b28b735987914f95a66a31825aa1ca09ba8cb3596375414b451c645bb4daedf) (br 111 (k 7 13 0x15111e359965f97b338ef870ee4794b6592a1dd8a25c77262875fd9c4cd96359364ed135fddc99a76d72565149aa756d5745999ecd3063217f3b42eaa4cd0ba0840a349d26689a577d5a8b527695afcd7698b321c975848f54dbb57) (br 78 (k 0 0 0x0) (k 7 15 0x9aa2a9891994ceca9a5333133bfaceb99494e53b94c8c46676a4a8aa09414ee465154d94c6c95a2665885acecb43aee23c8d90e89b2d2e46c6b516ae11ea2c6447a1add1b2ab5386ea8a98a8296a331b42c8cccd732eaac9934ed2d4c63626571536a7236b8ab578869572b4ec9db66d3ad71b2af23306515414c63646e4643676d72bd7f4f))))))))
(br 133
(br 94
(k 7 15 0xdd2466e96a69c7c11ea3cbcdb658c12de6db2e9e668b9cbe4e9dc3c5195a53966af1a6374d3b090f464b534e5225e9eb2c46a96a72ce36cf2326996a2d4919622fb4c5891e9719cdb1c64a0dd47ac5670a5a5cd34793e678d32794f23ccf4388f34ccf3d36e363025d91e52cdc8fd84b39626dc6c2d4d6529b7296084263694ac246dba35cf443d2e6eb6d96d7)
(br 88
(br 87 (k 3 4 0xb723c69a9c9d) (br 91 (k 5 11 0x3cb34d72361eb321ec11ae314cd23e87b5d1b23053629669712e304a56bad4d3) (br 111 (k 6 9 0x569726291f2b21e4969e9b0ee4788f43d9e569356e9731f23e96894a5a975368225a97224a53061e0ee3892a97225a647dbad7) (k 7 14 0x236dd18a6099a305bb1f15746c975a4dd8fb4c2b51e1ad2b6e88fcb48db748db4d4e2ad66cf033d348f23e59b3d5a495461674ed464ca9cc525d372cc8f9788f2accf60c3c48c4f23ccfc9a7648ccf2cc33a5c4356a4699e52d2e8f9294f5bd1f33c48ccf2956a49dba63ccf4ba3e3633c8f1222da5d2d12e4b51eb526a8fb744f6523752d47c3d82d7))))
(br 148
(br 70
(br 102 (k 3 6 0x16652adccb37cc1) (br 151 (k 5 12 0xcf37ca08ab4b549a2a4eacb2c5355757d61505495653b87caca2aee84c7d37) (br 81 (k 2 3 0xa2c7d37) (br 165 (k 4 9 0x52d1563264c111ed711e8f95f371830f10edf) (br 74 (k 3 5 0x304629125298359) (br 172 (k 4 15 0x55c3913c65664df2446b6b996c1274a7314a5) (k 2 3 0xcb48cb7)))))))
(br 82
(br 90 (k 4 6 0x1ad9659cbc969e43b9365ba6ea3) (k 6 15 0x6f9465698253499304ad3c8ad304991e8c113256982792891f4dcd72dc3c08f4d67b0f1dd2d465964d92a53a6e255ae9724e57a1e6fa6eab))
(br 52
(br 75 (k 5 10 0x146cb26c952cc37e7252c6d28d3d4349592932b91662a8eac1) (br 105 (k 3 4 0x1af23224cf) (br 85 (k 1 1 0xdf) (k 6 15 0x37c599414b64632cd7679122b4cd4b582304cf2243e334c12e4d7148b348cc133c89198cf2247a33489304b9238c115ab9224a226d3735cb6304cf224cb0f))))
(br 64 (br 75 (k 4 5 0x1091b64ab1462ad43689a96a1ab9) (br 145 (k 3 5 0x1592acacc3d3726f27) (br 166 (k 3 7 0x539aed34dc894b4ab) (k 5 15 0x1674d68aad49e3e47d274794e4f52765a12ac9ae66b3c34d2d67a335b)))) (br 40 (k 5 10 0xd33349d2d45596ac11c4559a6b92242b52d1f50dca8c136d23228acad436a5c56b4ecaa695699) (br 34 (k 5 10 0x4e96a44972cb19c7112e5596a5cb0462972df11f4de9616a799e9351a72324d0e979b699) (k 7 14 0x434679823686d4b8ad5a9a76509d4b46d4b8ad4b56a33da73525a868da6095a212ad315a74d2ac8f9be1966b972c148c66ace1e1e49525a36cfa86aa49d0fac14b85bb2c378963c96ed73156a18a9ca37232249769923559d4304b9878ca5346d274ad4c92333d6a48ccf698b48686d1f4ad436ca16eb534c5a1bf3d2b52d9a8cb254a72cc96aba1aa1a2f96636b14b90cb96b0460b34ea39)))))))
(br 154
(br 109 (k 5 8 0x23e6bdbc8fd84316b33712e8c91f464d76ed14a6932a51a6b9) (br 165 (k 4 10 0x56ccfa2b7cc11af2529a57cdd2f4b523) (br 158 (k 5 6 0x91ae4ab1578b29a97cdcaaa6e6992b6e9592e50361) (k 7 15 0x14f4f4dd3b2dd471ba52b7ccf2c2265721754bc64dd4b4a6ade5ba8f0fa2a6f1f127494c16795e16a5cb2cc187865c3d6e6b9be2de6e43d3751d64a2859c3d414b6c2928b95f561aa887d5cb71ad7fc591e2e70f5052d5fc65d5525538a6c3d411bedd9594148e9e58496d163e1bb0f544af1ba6cd150953e6f2f))))
(br 82
(br 166
(k 6 9 0x6b99e4bc8c95a472d10d6792d4fa6e4b52b6f8df4cd1f4b5aedd2ce5792e53a8e6fa6eab25aa2a7b0f)
(br 172
(k 6 10 0x256bfb2c43532e2cbc435331b37c5196eab9be2d6368ce2433682b6aa2a2a3375156958cf91ce49ea72c1)
(br 190
(k 6 10 0x2e4d921a5c90f37d56691829cee49c8c62e4a24359e43cdf55e845597286e248da6e2ba1a5c8df558e4464e22ad379c9392e55a810ab33eea1466fb3d3b3892f28d4b36e721e4ab2e55b41)
(br 196
(k 5 12 0x6fcf5414b5ba8c9561673d28d6b1b0954b956b9156919ba5ac356f)
(br 202 (k 5 8 0x12d4251926e6daeb39056cbd32ab884cbcdb9c8519be56b74cd5b6eb41) (br 208 (k 6 10 0x24f3d5e509464849beb5d25552d697cb49ea5b3906dc6d5725aaacbd321b2dd3356dba899465092e55a4b67341) (br 214 (k 6 10 0x4e4ba9379cee44f6725e55abaa049e8da2acfaceb1a569ba86a6446cdf19ec2cbd3237d2f568ad2dc5b9af1b37eea5b50d4b67341) (br 220 (k 5 9 0x23e67a4f1b3048fb7d571278d9569bce45d59647d278d9576f96d4b67341) (br 226 (k 5 8 0xad173753053921a9695a9ca042b5029d956391ba5aa649d8cfba8b95686dc6d6b55d324b67341) (br 160 (k 6 11 0x4bc7533d3b29648ccf3765e6f91943c79b586fb748dcf6ae991379e8cb28cdf365ba66adb7523284972ad2966da1a49e5b39) (br 64 (k 4 7 0x232a8b1a66dd4ad156a2a6f39) (k 6 15 0x11b3352f1193750f3498c9c8d2750698d91eb7a1acf21e6faad3b21a5c857434b9234d2559392de76392329c936a5a12168b525e5a368ab3eb3ac695a212c8cf52d465ba3761a99))))))))))))
(br 160
(br 64 (k 6 13 0x12a23ca337cb7594995c94ea6a5c6992e43cd7b8b723a96525a754ca9a55c8c264d9146a9658ad25c993651e4a8b52a5ae21e55ab55953b3c65a4e47d2b15acb678ad2d5be232ad539aedd) (br 58 (k 5 13 0xb31b532b50d965a749b04bad532d725435d32dd29c18d32a9334b9) (k 7 13 0x8cab5252d4cd19e59aa4d91592dc933656615a86d94b1a122d1b28d918d7126acb7dba43455a1b2321a1c89759678d75153b42491b74d9a6a6433c952cd3219e995686f8935aa64ad1c5ba668996c972511ba6c86ba3e87957235345c95a6cacc6f8824fa1237d6a6cb75325d1232cccf4c87d33c952b49b2cd52265b213ead2edba6697269)))
(br 76
(br 178
(k 5 13 0x10f4aef3454ed63624a2ce54f2470d4f5090dd8c8dd584b99e93d9ca1b59)
(br 184 (k 5 8 0x4ec9ee046cd1492c242d4b992a1a9e9ba3763359) (br 196 (k 5 7 0xb0cf49eaeb8d574dd1ba9cc3496a366e956b7a1b4d) (br 202 (k 4 9 0x1194e49cc352523655a72a2a12869ba5165b4d) (br 208 (k 6 13 0xdd0c11e67a3e9ba2d479aea1a5d27aaea1a6eeb4aea1ac69b26e9828d0ad35ca9315a655a1e34cab43f4a4e579c8aaa4f5ba5165b4d) (br 214 (k 5 9 0x5e4d94e46ca734542453aeec2919ad90d67982a69bb59) (br 220 (k 5 8 0x4f44f5ba752329ca1a92a345ba5a918c5365a64b5ba879574d) (br 166 (k 5 8 0xb7a1b2318ad32aca2c3c565099eb7428eb5de68b2d) (k 6 15 0x13d43460b745150952519aeaaa368fa2bb195d555c68b526eb0b067a6e8dd869745750d5a8f22753d8c8b0cf50d6e9d446e32aaa7248e1a314c14364a8d)))))))))
(k 5 9 0x40aa5495641a6916295a5c48154c945693a6e9b266c2446e4648d2b69ce435d529ca932d))))))))
(br 109
(br 151
(br 135 (k 6 10 0x17f672ce8f15f470935fa5c4f95e479ba11247a27474bb2c5cccb14cfe21a8e9991eb708b5fa8e2274765d1e11f6f11cd737) (k 7 13 0xcb2dc8f25452a9cc51964c4a8952a5b38b92956327c67ab894a1a8d91f6f2ef1f9b85493aad5394155447d094888f4e952a517c9ba668f997155bafc23c952b56e5783ba6e8f32ca086cdbd1f4ce9a47d333aadd7f230cb5f9414b56e47a26a39265d8cb2fd4e9726e0adb6a34c54d54e26e4ec4d094552315f46c355e2ae9b92e8f18b1b2b57edd))
(br 145 (br 135 (k 6 10 0x26cbf19c17f57bfae6c58aba67318fadc569ae94972c12dea3a629496f4a46cc369acb29e96a7a53c57cbb56358d721cb79994f4c63f25) (k 7 14 0x26c4b9bcb923c2a75753d8b11e2f93ea7cdc65c34a7aae9b9771b4694755c1b10c65a367f2ed2e55c55d468697acb4e48cc6dbad72bc4d93323456eb26ca674d9b8970d6999335bcde4a4de722df378d86b4cd774ed5a46e9e65afcb697e2956d2b48d26ad31299899a849a74d5b8ad2bc47a1a8d464bf6588d4658254d0d4dd091966b931365095bafcd39290962d294dc9bcc6731f)) (br 148 (br 105 (k 5 9 0x1132dcaf29c89a36bf28a2fa12ad96e3d8a9c6c8d96eb12ba692f6631f29a4c8f69891f9296f0f) (k 7 15 0x47c6598a11e62cdc6295c87182b735cf22242b4893ccc44c97ac1238c5288c532cd72dcb62243cb043ccc4cb0f21e4953946dae17359e8f0f6594e972769996e52eae11e9cc4d5b4666e29a43b7c52ab44badccb879ae14b4535d091b49a8a55bcc63ebf)) (br 160 (k 5 8 0x1ba8aa631f2630f4dd2511b4666e2fe9e4649b6fa1f3b) (br 163 (k 5 10 0x16ed72bcdf43c9b95e6f8a2aa69bb745bb4e3e47ca6cde1e848c121e6ba32cb4e62735) (k 7 15 0x53d6f57d570979badcaf11b9bafc99a124564a4de368cb7c609be4dd6f0f30e5b8df28cb7305614b5194966e495ae37cd74c525a786fc56ae4b44957f371128aa62d314a6f9828ac64659829cb763e11eb595a5cb04b717e5366e4b96edf0de5c96e4bb2c6b9962e65ca6f315b5450872e6d6239af4f8fd5c60b265b69a98c961f35))))))
(br 145
(br 151
(br 95 (k 7 15 0x7721c974dd3512ec549c2a48b316ce439532e6ae9b88b93ab43151f2511ea9a6e7111eb3b1649c97bfa6f1b11a4eb2e389529aaee4ad1b9b8ee4ba8cbb87f33d2e234551c4468e2bd57c5c92e47956bbcd50e4d45fd4f35af4a593b2ca6a6a588879589710ca56594d294b124e36b7) (br 135 (k 5 8 0x5b92ea5ace15ab7c5b2c434b965af6b5aa77314d24d6f2b) (k 7 15 0xa8a6a54a1c659665da5c774dc1528719d3a408de868bb9b96a4d4a925454b15564babc6acb3dbd0d65967270bb6e8976284b94a47d4c59d2ea3a4eab2bebfb171b43596157675984baad0d958974363ecf1352951f658774ad3723c95256b32b51a0ee9eb2d2b4dc2659643a3c952b56ab7)))
(br 141
(br 103 (k 6 9 0xcb10eab92e6293d65862ada9dd5d7f4f2829d8b6aa49dc64c5a78a931519a3b5c65dae2735b5f99613ed7304c52b456afcacb2e9f27) (br 107 (k 7 14 0x1474dd2718f3f8b1233292f4519664fa393bab9472f4bb9bdfc4a6fe5f17a6591e6f18a28c5d8b54d9fc26cfe2b9763f4c8a352ce21fd96608a52c54d10ebd478bb32c7f37d3c53eb24394651e7a55e969f1574dd6e5194f65caebf) (k 6 13 0x57d272be772cd672cecb1263f8bd2954156929295416595b32ca55056e11e0d95abd11eb1504a514a431625194a571a66296e3155a51d6c469623354a23ca35ee5e6ebf)))
(br 146
(br 135 (k 6 12 0x53d590a7b2d313172e67a5c6ac9347d2f772ce4ba1c4d572a9a52a088f162b91a6bd96665ca6635715765a3ebbada32e62b70a0ca50d54d3632e9e29753297299e835936a32dd7ed7) (br 103 (k 5 7 0x232ad314cb12f1f10da7b5c949296ba9e566df57) (br 143 (k 6 10 0x5ea8c5a9a64b91e57ac45ad161b2b728d3611657a1ccba5cb765afc659a6a78a3365bb66c94b2d7f6712da6b1294a834b282506525897acd) (k 7 15 0x5656728cb10c546b34d934c668bd2358a20456eb25899a84a62c513abd93ed34792b22c43116afd6c7f4cd6e4eca696ec53355abf0ada3ca34cd7eaf2822fc3b23daf59d5bbeb4e4644796ebf57e522977f63d5f6bc4dad6bf59ea62be28d3b57cb75fd6c5fabf332bebb9bb5c2ad1eaa89727cad97625cbb4da968f26a4cb2aa6a8c86972c1097a9972cb6b95f4f))))
(br 156 (k 7 15 0x162a6cdd8a69996b717f1ad5b157674c59632d1e32d3b5b8a32de6ebf11ec59724f6522e64e62e6e4a4a5d5c9ec9d374f8b927d274df1e4649b1769d936a5a648c9bc9f27a4da328f26e5c93ec132ebe1369da8d7ed70730ab9a729ada3e4ea3956cf0dd2f6ea5f859eaf2917a9aae537b18576ae369465aca456ae4a6cde1217ab9b68a6cde631f) (br 166 (br 91 (k 7 15 0x8d4f44d9663ba569da3ec52b4cb1295be62576c6848c55444cd22abab7595ed094ed2b9bafc12e95c7d3b5f8ad2651ed326e5699669d1c565674689b5fb5cac92b5accb35d599491f8685fb5ecb68d1fb7aa70f) (k 7 11 0x21a948f24a61ed71ae57a1edd28e156a9d3d1f67897578a7d1d5721a978793d54c8f62cafa7b2910e9ec35ae10f1f129ab92f0f5fb2c2ad294368eab90d27e3e23e8d3755e2cea7a3f4755c67a1e1e2528690f1f43d7e15695a7643afe6ead)) (br 96 (k 6 12 0x43d1f26aa3a4e6796e2ca5ceba5eb5cae97acb334ad948a4a3ed75cd67a9847abe4fb5d1f9b97357) (br 101 (br 186 (k 6 10 0x17e5a94154d4fcf99759cd799c9c9398a6b96f0f1af1f132132af90f352f53a4d4a52645fa8e879aebd5c9655749aaf49aacaad336525054749d7359ea757) (br 191 (k 5 9 0x4d4dd9e959a7c9d1f14f4cb12252d743d1fa5ace292afc9d7e4a59b57) (k 7 15 0x1595264e9ea3f352628aa7abd05497aceb5b295f8f243a966686ec9e7a712ae53d4743eb25654621e8fd5e961bb2735e7a9914f4d46ecf4cd93a1e8f90f33eaead1355645a9bb3d3364e6b92949cd72de1e35d358f8accd4a5b2266ca6af89))) (k 6 14 0x191accd4b10ba55535248b14d4e22cd329d135555154e93545559bee742fc9b254b33153b8d1622953a4d1325292bac946b39f454d29c48959675959d3259ce28d2eb6d1622fda6ad1622b652cd))))))))
(br 154
(k 7 15 0x62a570f44c96c7c6eaaa96a9687d4d6f15f2fd2d8fa269396684d14a7a1258d538f96651d1f49d09a29cc5faaa6e94796a968f14ea38a751e268489787a4a1671353e4eab28e27347898972cc8717ed757d131aeafaaf6b61d534ec4f5966fd1e1e2c4bf0bfad977138f82fd3d87a5acb3064f29)
(br 157
(k 6 9 0x9ec6423269c4e374749d0f1662ce26df0dd316261ba55a9e9e44d6614f0f21a55b76562be62a043fa4ca50731fd2e2da8d7f2f)
(br 160
(br 151 (br 147 (k 3 4 0x32d0953d73) (br 168 (k 2 3 0x10f4251f) (br 175 (k 5 9 0x5f99621ead32d52812ae4b92cab92ea52ceabdac5997f59) (k 6 15 0xab2fc5f91b4352543f2e17ea92d4ad2c4a51c856364a92b4bd2c48e1b4af2a8ad0ada394a8d31897375094352543ce36d12e5f92543eda7f0cb25433acca710252afd537b)))) (k 5 11 0x43d1f16b8fa564ae1ea3d7c879fd7b14e5fb4c57446b368b190bf4f54765866c7e3727))
(br 163 (k 7 12 0x2f58abdaa25657393b748da3f2d096c7e3695d2c564bd659665ae270f12f9398a16ac55ee9628b1f49d3d2ad0d96865e5eac95d9e946cb13d58596608cb97c4c62abe93c7e1e236991c4ad13d8db0557584a2b7e322571f44d0f23e53ce49594f1b37da729) (br 166 (k 7 14 0x47d7b2bebd94562c3c28b5f3163e87cb4ab1778f9bed30991d4bd2c6be62aa243cdd17e65d7c57d7e96956a921e6e84ba3d7ec5545022aec521f6d5444e25a87d9d57132972589725645a970f11ebf498bf15687d9d5707123d969708f46a9d4a17f5f5446eb16b32f) (br 148 (k 7 13 0x28a9eaa7132cc8cd5c55d19afcac6285f94b45526be57d395165a54da61bf458cc7c4ad5743692aaa5a314d39891937cab9bf6b34d5fa2a7a494dfa9c3c21f3d6595a4f636bb865d265aa9a622bf1ba285acb4d39cc9c52d2d3b877ab94b4b50f5648d438cb23c954b95725ef65385fa4c815658a2fca4a8b2d196b5c3e4f2f) (k 7 13 0x49c3750f62897af90f939742e97e392d254a129ca04548a95ed5125a5fa3e87d9d5711e4a97e9711aa70a789a1a87a1327b2a942951a4caa2196dd43cbf9398b591ba0e2810e2b1d945fa4ca5566a6b793924959328bf2d4296c6974792d425394c53d56636bd)))))))))))))
  · exact (br 132
(br 130
(br 152 (k 5 10 0x94ae4b52ec9497a6685fa7572b716ea99bb4d16f39040cf5295a99a2757a5b92945572cb14311) (br 140 (br 106 (k 3 4 0x48d0b5a515) (br 101 (k 3 6 0x28499374cd2e515) (br 156 (k 2 2 0x2f4b5) (k 5 15 0x2649f285726796a6697a5fa4e919479ac6c33636b724e47a3b61)))) (k 6 15 0x197274545792a5c97f1d1725a99a13e85a4eb933485a4ebb2f4bf8d84ccf4bd334b95b85a9733d4a523658b722a91ae5496ac7d3513d4e52927a94c9d358d8b52e5964d5494a622525ab13)))
(br 140
(br 142 (k 6 13 0xbf2a5411a4792d4355524299a3c96a469c45b8de6597e4b9072fccb6e9aa4686ea0ea95e96a811aa2e4e230981408409ab3949ec289083a3ea640939195615068ab790748d72a1) (k 7 11 0x4e507b2ab228b3941d2591af49391f1c5154cc4cc064649b544f53183a866a85d99e80c1d1528b39165a3a028ac6e47410cf456722de66918855c55192925ac897455ab0b20e6590750d39152c8c96a641d434e68a494bd17483a64b52fd72262a0cf565286b1c550b0c52d4b92f4b650d2ea5d1e36405ab35))
(br 110
(br 136 (k 4 8 0x13f5264aa0a63612165dd4d1b) (k 7 14 0x41e46bb29cbf125919235a99a62a64b926693a6241c8ac6cb991a8ebd03dcc53d49c998d854936bd65a0e17b074e42f6dabda8e8ac6d2791d049723e0a7afe8faf67b1b51d4993a66a1823d42bd264b95664b0b0c24f682348a9388f2146a932c9f2fcb5254cd408cb4942a5273167b1b52492d0c5d9965a9265158a39c1d1f508bf10b408f64fdc44950285a1d1724a83a36752f5731d))
(br 95
(br 136 (k 5 8 0x94d550753ca2a526ac946aa52839228dc8ca6aba5ecc541) (br 106 (k 6 12 0x52416e5e9633991858c8e822268bac66a94c0493a528ec344a55d1751d3893a4a9032512a5b90e4f96ab9) (br 131 (k 6 9 0x5ca8b1f4c4536729394d9890d2e68246cb95ec8cb79654f5158d91ba285eac573352ae5aa8a86945a58a5aa3394d6e6b496756e471d) (k 7 13 0x33d3aa697a8f434b91c448d3f50d1eb4c744f501becd4247574cd1350d4b5a5622a53e8eca431527436469aa2e52d8f0809aeaf2359c316474f296a1c5d1f1b0c65e84e95250d0d48ac4bd9490d16280ca4bda685f454cf2ae9fa728da4f23a088da86a6cc52557d279a9554f54329aafa871f8b9234363ab7))))
(br 145
(br 131
(br 75
(k 5 10 0x11b80acaa3af4316be3793eb1354cb2d447abebb)
(br 90
(k 4 10 0x4e9965893f5b2dc9b31498a831f28347)
(br 65
(k 5 9 0x2febb29e2eebf0128298a731f1535150d49d62658b15b97acf)
(br 60
(k 4 7 0x18a5e9733911a5ea233150527)
(br 55 (k 3 6 0x2dccf32c8727c8f) (br 50 (k 5 11 0x679364fac4284c5a2a3686aecd5334cb0f6439964daf4b9) (br 45 (k 4 6 0xbd16e6697233ccb5e976a1) (br 40 (k 5 8 0x58a8c87122b72f4a927c5899a659525c97a46d76a1) (br 35 (k 3 5 0x9b27c5b9364f976a1) (br 30 (k 4 7 0x2a65ca856917a5c9534517a5cd5c6d) (br 25 (k 5 11 0xb733ccb27c2a49127d625e9725ba3d8155454946bb) (k 7 15 0x2c4a923aa0ae4bd23611aec19e8f3347b5897a4391f0dc7b23d6e1fca35d9364fa34319762751b2e4bb508bb606fab4a82aa85409d67a3c9b2dd625d9aa5489b5e87c2a5465b9364f8b12f4bb5151b2e54229))))))))))))
(br 146 (k 7 12 0x15757d0b058e3cb7478de4fabe2a2b131501455339f88d2d45ea863e9b30acba66bb867ac4d52d4a1614b9ab8c2c7ebeb39dc5c9aaa9aa22c4bb33cc556d51a296d315015467e2d42a902a1999112f535546634f) (k 7 11 0xaba377365d852ae9fd24ababe8bd6c6a8d5a6941316374f13565a2229aa2c451751e525c9575dd6745d4f8dcc44093a949293b972274b94a596314aad15290b7b9ae6720b746c05492e4b56ac7c41936505aa1625a936b7a694d65927456370d)))
(br 160 (k 6 13 0x5cab73d33c4eada2c67a5c97b314355914d56cf62730b4759e23a93a6b3d24e4cd85558391f46d338088d972a28bd186c3179888db3d3342d5188a84585424466245d1b80a1a8aa3486a0297) (k 7 15 0x1593546acd498ae32942c42e9a3ec44b0a7ea792956d852533f2174d8f82c63b3d2368ecd52583a1a2c2a697a86ca6634b29a5094f205619291f83a1a4a535286aa88e1c5097286894a16c2ab6a6c7c8bc1d0da5df429b3d8fa1a47d77988d54a50b4450daadcc9eada869294750b2c294c949faef3526a92c1d0d0bd4950d94cc6976915594a2e85a235f)))))))
(br 136
(br 88
(br 135
(k 7 14 0xb4b14a107916495ac8cf5483c9bed24dc8f4c93716b455665325159a990226479225599bb749bd24b085b94693ccd599ba8a694795a42dd35a697ab594cc494847afc46ade2ea48479264b9944ce6ed1b169b1dc895cc57d3cde518c1574b9912bd33cb74cc04404cf4564a16e8f4c96b07)
(br 155
(br 95 (br 75 (k 3 7 0x5dd5d4f51569244b5) (br 68 (k 3 6 0x5793f3346c8dc5cb5) (k 5 15 0x10149531a6879ce87abeada2ea5a4a61a2355ac124b151225a9765793edd))) (k 7 14 0x9f4fc8f28c571acbb1365d94623cf657879264af369128d09f2bcda2bc9f3d912a11434f8f612256a6c5b4788f2254f579461368f1329f28caf6694f27c711ec338b648a3ca728d8a2bca71e57a11a858e28f2bca35db748d851b14c12ed3216ca30b6a2a16bd314bb9295b10c4fc2c51aee822bd4e9709fa7eb6494afc352d2f6525bc9f1ae662dca715951536a7a7caf85976b5))
(br 110 (br 141 (k 4 8 0xcf4e5151574fe8662c050b43513) (br 134 (k 5 12 0xa8ced5f18a534714db2ebdaa2afccd0b44c9ca6296c9d07) (br 64 (k 4 7 0x24ac4ab234d4c8926244a8361) (k 6 15 0x4cc5067e8bcc4496be2d2794e489a697a44d322bcc7933afa3c5a4fd071d91341d312492760cae4cd0b32a775309b42d1e23d274ca9244a7761)))) (br 145 (k 7 14 0x25aa0d3d3f2651756ca0a7e8b8a6abeaba935b29f0b4ce8a53cc4aa33fa98bf2d51794c9499a362f6a645e53310b567b1e469335cd7e2b2d6b1496d4499a8b0ba78c56257b5b50bbf957bb8cf5fcbf2174fb394faf898a9e96a8ab511b332664f0d18a26517a894567a0307) (k 7 15 0x67c94ad92e99cc50729e266795164a1c51a5093140525436822532541d0d20292a1b41c88abc954145c44ccc91c394f5053f25d1541efa20e86d06e65051541c8dabf1726289a0e6fb4afc8696542d33a0ad426559a2892cfd4f45d3354d1e2034f49d138d8b492aac8b254c94ad44daa19e60a63272770786901436532d)))))
(br 84
(br 131 (k 5 9 0x10f0818090f8a8e76115b679262ec93a896f6294180d144c52380aa35322ad5) (br 137 (k 5 9 0x2fd2d464c124a514d599cfcb0a8a949ab1717f570b2cccb59fa9a4cd29406626092f37) (br 128 (k 7 12 0x48c9730515236948951e4ea25d322fccb2ecbb2d1023a91b1d65b6d1291d5395249a2fcbb4d29e99a4ab58422b953c485fac25f236b0a1ecf4544793297a083ea5c2d244a185af43ca3246c8dd354520542cd0b7b9ac28c97e0d7370de9a90a8f46d82182bf8a84caf4c12fd2e6356d1554517459585128d) (br 140 (k 6 13 0x11d5e851c8d855a4894fd775129c08c8eaf49fd05764dd8a27cb2cc4432254f3311e21e8a8db3c5392da98ad29d2db29aa494d55eca44498226ebfa36a0c8c91a36cf3069e2dc9733e1f0b) (br 146 (k 6 12 0x11eb089f9bb14a71374b50f2d58a4994f330863152e2f875314d560c2c28361408ca47b3c8b85dab56126cbf9b89b2b5ab150d55a97ebe97aa699b29) (k 7 15 0x22a2d57653ab42b5763a94f6d1615da16aaa84538ad1747d3350227cea42d7a5849b4cb1448d1e594a725ab50d3176288f22448cb54ed3e5eb1496a9c939988f16d68565256824fd14b2c6d9e23c99aaea0cdd1b8a95326e91a1ead2f4cd94cc48da5217e50ccc85ad4a8a174f5066f49236a9a5a9485da16b5165235a798a2b331431722a85d066f43))))))
(br 96
(br 148 (k 6 11 0x10b2328596e13e85ad4bb2df46431339ba1e8b8accdd434e702466629d94950c41c6537939bc2f5122d483102bf25d8a4148349a6c8ca9280a4a66925c0a2693a6335) (br 134 (k 6 13 0x49c0a29f99a4a495464c96e26f335ab149395e4c96e51aec838b593b3c99a3a92a369ba4e9ca5b0b15e5d89b5196f01) (br 106 (k 5 8 0x11944d4922e9986b2564aaec04579365a96f0b1355195ebb202a0a4b15) (br 141 (k 5 10 0x464cf44cbb232a198a4c93e5ba2f010b59ba330b22f15) (br 155 (k 7 15 0x15c6b2cb6f08f4ca735b05e219315bcae35c045aa2e26ab2c5e02890d612d524d29ca324ca3c98cfd1362889b15133315e1d4893c8b52dcaf2b4890ec8115f024cd354952d5651f0b0a1998ad2042d3684392a4ba3cb72d9464658553cbf1d8a7a3cbf2494f254a32baec4cd125069315) (k 6 11 0x45d1317f3f55c98a273322691a024785fc054d21e664054355d278595753d765353b147014cd0b2ecae0d70108753603332ae93c2ccb5310f988b2aa2c52333342ea681))))))
(br 128
(br 102 (k 5 7 0xb72f43555e46c8f5d97aa1246878d26ea528116e79) (k 7 15 0x8124e9e448ee83aeccb16e3754e2bcbb2dd323889bac294abc99a529ba62a744894abd222b22a8fa989b4611cc22ebb8d9fc479323da5c4de3244a4542bd27c1ba5ec652d5396e266b729d3e518a72dc9f308b728cbb348e204fb74cf488fe519194ba9c46adcbb4c8aca6353204ac8aa48a6337262b6a5b1b51542c51075b89a5f848a84af5ea1a28caf4a976d5))
(br 80
(br 133 (k 6 10 0x99a9e7328a8123c99d84d508f628ea14cad5d9334d51b44cdc2d541565454cd259ba9f4319e918a2c8e6e5061f19) (k 7 14 0x1335ba98ca26517478a6d6e8a13f5b0bc8f2b6579b9134dc4ca2f51b796154c6ea9a92cdc4fa9a9bd1666c51375044dcbe21c648c9b4dd2266653d19226a2a709cd44a8a249bb158d11953ea6b0de444927a8dbca0aa6a2a6f334094f224a9a8b392a6b0de56f08953d396251aa9a3aa0ccd1ebb46c3da822253927d2347923123a8a055b4cc3ca325066665a29132fe36cf))
(br 68
(k 6 11 0xd26aa1a47ab43d98a9b11e32a1aaf28c9f29c5a94e15a468d2b55d846ad47d27cad628a2ab23ec64c53751341d7a99)
(br 64 (k 7 12 0xb5989a485a2a792aa3166289a1b2903d8c6cf42c93569ba5e846a9cb72d4ad16a1ed0b5697b4514e5ac345ed558b1920a464711b45dab56a4347d0915aab58a233292b4c55050b5e905668910914f92eb528cbd334ad6ea651d) (br 60 (k 5 8 0xb519e53ab4cd2f433cbb568cf1d47f2ed6a6e97a99) (br 56 (br 76 (br 102 (k 1 1 0xdd) (k 6 15 0x43c932dc9f28ca76299e6e81db146533d6a5e91e9115a5e9ba7d0c54a4cf24ce6314a724ccf18b293291f81)) (k 5 11 0xc519a4909f2b4a345d8a8aa1646d9e6918aa48bd98a1b29216499ba5e99b19)) (br 52 (k 6 12 0x8b234b728c4a59e4988d62ab427d0732cdd234ad628dd67ad4cd1ba11e5bb3d5a4b48d2529b24667a0eb728cad629262b48f5da64d5) (br 76 (k 7 15 0x24ccf11abb1074689ba4448c8d571fcbb28c9f4b8ad28e1ec5046ab6a24950b9492541cc248c4de8a488fe9743d8abd17a4dc8f87a0a46d1acd09289786a9d8add13742d0d46d8a03d9ba61174e6c5b2845b166621a2eb14619486543425c7b629bb0b05f20ce7654cc628db293a886b151b4a4fe3152946d0d67976b5) (k 6 9 0x6286e91ac5334926ad240ea5eb166e988b52fccd246c586ca411b335958a45c6e91f335454e13ec525cb529e524a443d151b678919bb3743e1719))))))))))))
(br 128
(br 148
(br 95 (k 6 11 0x133184275631722c1369d22ccf5b8e32516f3911722d6e62a331b26692a2e27b174b56252b0422d6e47d369aa32d5) (br 75 (br 160 (k 4 8 0x46ca3354af32cbb51531) (br 83 (k 1 1 0x137) (br 146 (k 4 7 0x55c9aa8a989319fc3c62cdd19) (k 6 15 0x13755d0f1b8911a49d9f4a544d45d8b7e4dd0fd1887d847746489caa6455c6d28d33871846f21e8b)))) (br 135 (br 60 (k 4 8 0x162b7304b92a4c51aa6095d0e6b30b1ab19) (k 7 15 0x57533494b4969378a435525aae44aadf49e8e2c2ac25493685d046aa4b192c2a6cb4a69aa60a4a19eb732cd5378f4498abb04d532cde4714a4e962498de510a52756e679265196c5c97a5493a26445589262dc9916e5495ec132c5bb54de65)) (k 5 9 0x2651f30a3ba7b25263172174119aaea5a28aaca773f2873747d0633d1f2bcdf19))))
(br 133
(br 150 (k 5 11 0x8dac25ca1aa2c7ca2a8f6f57d670cba297247ac691c3c4e52546eef37) (br 145 (k 6 14 0x5c9ab4fabcd51b535474642d34f8da9b3d1728c8a99730f9e9575ee6f252ba4653d92ce4b1ada17a4f976669731b32e9f4115fab95f9baee284794669e53541879bb33) (k 7 12 0x5145e93f1b4d45fd439b89e897a7cde4a4de3e5653d4944e59e9b94a4bd0636a11335dd4a2b37b2b23cccc9160897305590d59c8bd99a3ea5b491f67c6452c60d3c608c54bcde4a12e67c9682a494b494cf9a9255066612ed532e324d51952d49505378fc3c60a1a8f8a7aee4bcde36dd)))
(br 139
(br 135
(k 6 11 0x585454dc4d53f2c5724fd4fb0a8a56e6f2528ab79722e6c2cb26eb0972c11195f8b1519962e4794656ed5)
(br 110 (k 6 10 0x9d1ce6a8fa470709d0911ed3b615155e5857acb1434e66e23cbb2a6c2c118d5147fb6865a9ef62ecc132e864e5454558b1b) (br 95 (k 7 12 0x4dd451c44e9234796138c1c4885a55248b1a85b68152853fced37bd98b1b0489424daf4a6a96822a495314a126ca5468a92549bb28b946d234dd62b71352966e8d972c1052a8aa122ab1306722dd69234f2284bb2c54529569448439fcb75c8a528632d5) (br 140 (br 60 (k 2 3 0x16d3355d) (br 80 (k 4 5 0x282b924a9ccdca0d145b97ad5) (k 7 15 0xa51b4bd146449824d9325eb540f8d541a464e5259ba34a0881469aa332bab697a23d451cc813551a3d1726a91c5194e146d54dd45469445394aa28c12f5aa5b135469024dcb95ea82264b96a994b0a6ea29aa6f))) (br 145 (br 70 (k 5 7 0x2a449672d5182a79aa92cdc28ccbb698abd96f1b) (k 7 15 0x46cd50fb69146678fe48d04265aa495075c9259ba36a1041ae4d546cfe2e4d5518d51f6d2998f42c4c5519966796e4d91c4de6a0eea15b98a510b78da6e6a96c62d7f41d729ba362ddaa651aa9ba366f0a15b952af98a79)) (k 6 11 0xa69626ace46acd5254f42e4d5b488ddcd9b332b7d7cfe17d0733d46354b94895f4de8a2953199d049ca36a18bd2e6834b))))))
(br 145
(br 146 (br 76 (k 6 12 0x8d4352d2366aa1a4b50dcaa76a7995de9a4a09aa0f341de9f4ab946bda6687d6446eae4e9463fa1f810bd50a32878cab9) (k 7 15 0x43a7667aa4b91424292e578a0ce449665791c53a46d824dc52d37a0a3c9d0fe24c6cd4955caadac0df5522fcaf5caf45489b8baa9a097b4d1525e9394e836a85192fcbd5ccd4508b4a84d2284959c8af28cbb33632388bb3c8519368d0eaa12558228d72d504698a7930581acb124dd529c97226c67a0c5ca72a127254a3447946289e4a62d2c0d648fa6f392a69ba36a91e4deb1)) (br 153 (k 6 10 0x305534dd0d13d50a1e565952f57e286aed50a9cd5154c50d376aecb28e6aaa6565319bce4356fa4c53956ea62dabdd25895a489868bdaa33153e6e4ed334d) (br 62 (k 6 12 0x13d464232acd766aa3a7a96c1d1b0accd50d526bb571765e8a9cf45ccd60e65a5a464a94352d316361ab35abd3cab9962e4bb55e0e2eccb2e57b2de3741) (br 76 (k 7 14 0x604a52e4cfa1e37aaf630bb37ddc4f519aed6483a369c95d436afbf122246ee5e491c092d4354a5cec49b95743e764e6b3a326e2b35d28e725763296a1b9521a96a322455743ebb870a15b94632ccf4ed5257959354bd589575d9195cd048c85ca97355052d8392da68b9436ae316374f) (k 6 10 0xa9a6eb71730711a5ec6c5eb54abce49b9aa434d5aba0e658a9466366257529e9bc6d3919e5bc1ccb29ad5a095732d1941d1b272a48f28cd06ba6f)))))
(br 160
(k 7 15 0xb6af65ba871b2f6a1b75374c45be372d4cc515399fa6e99c644fe36b79196a9724666f1517e6ea5b0d1ab0f1ba5f8b93553750e322baa2a84dd1726aa8b19838dd998a7a97072ae65cfc9733d33878b932e624fd5b27f0733d319290750d399685edbd6129537354b12e62b35)
(br 163 (k 6 12 0x32e9e92e6ea969bc6d1544cb5937a794e99c644fccf50c97376325365a29f194b60e9884eb74974de263753725e2b35) (br 166 (k 6 13 0x4948aa86a8cdd4b0a7264c550e3699b750f143a78999ba8b2d12d2fd61514d5293378f845a5a5fc7e0e9896b4c55d4cca78992d4dca78a8995664b35) (br 169 (br 154 (k 6 15 0x6e8914cd459fa969da865148783a6f190b91c60e6a8c133e4a99c3c2e49d5257987aaa355458c8c16ea6f1f4c48fa6ea1a7287cb4839aac3a72b594f13) (k 5 8 0x11343c55e3689a1ebd2326ea6e87d644fe369ba1e96a636523686a269ba1ed5)) (br 172 (k 6 13 0x52c86a26a7d7c92a9eafa7e99c6498ab7373750f10750d61514b6b54a1cde3298aae9c899c3d194de4a464dd29e2b35) (br 175 (k 6 11 0x24ab122a89a6e87b5565099b55452e5378c8cb3556b4ce264cd075ad4f28a9b9543f0bf839ba67d763e4ce2a2e5614de4b35) (br 178 (k 5 8 0x21b4f5745b946a72642dd4e4cac48ca1ed511347a6e465aa2fd7335) (k 7 15 0x1254cca72642e4d2450998d93a9ca348d91bbf14f2fd3f55e365c93b891ba50e6e87ac44f492a2aa2cfca2c1e3231299c66964666e87b548386099e9fa670f0a1a72a12fd732d132a2b75378fa6251460a1e8397eb913d4c8de4593f99b546acde322733f43c9fc1ca74de2643d1f55d5d2af3329e2a0c14c5730f4dc41d729bc664b35))))))))))))
(br 140
(br 92
(br 95 (k 6 11 0xd5116a7a2e5a92999a252520e6a9253554323da521e662f49194a4c4a4511d55220c5aa1d4a508af28526bb05295e7f2ee824e54399a4b15) (br 90 (br 83 (k 4 7 0x81414f71b4e52520aad) (br 87 (k 3 4 0x1131f091609130b) (k 6 15 0x2658222d0f408a998c7c46c91a1e3e7f132c51aa14a349c53120546458d55488b5696115a86d053226542bb2442e932a1a726a8995089bac735205294758a494ad85a7c2b48fa1d1262a16cb))) (br 110 (k 7 13 0x2824cb04ad1f44ca828ac1ca0a2b2524aa191d505332647f8f9058a898c75372658aa30852049156943518b2b1a9ea2a9dd047b42e364555192a9c23a811ed35415464995a20e8da053554851c1d1b52aec5189960a4aaf) (br 80 (k 6 10 0xc2459c491a1e8716c47d469314aa0a0a50d3948d258eaec20a7524d8291c2c9ca622dd4aa711d3a9024b5322dd7ac5) (br 60 (k 6 13 0x22c892154abb0fe62adc8f24c9109331696bb838a828b0ca489f63e42a8c5d9465bab48589342d1f99abaa78931fe8224c89244fa92a7c5e94a294872456e4291e4e5464154124e8fca50b8da4aa7) (k 7 13 0x4a53d1023092289132c12733148ca0aba53c542651e489260fa45932bb24c8f52915314a55b8a928a1ba2c294e24ca167f2d2c11b53e23f1714c994548f90abb3144c9fd460f652adca791e4f8f685c6d2553a0c5b94a519270f))))))
(br 96
(br 73
(k 7 15 0x4cca310b5e917a08af27ca38e8612660ad383dc754141732244a3c594126505476fa8104197f6141d036f13657a1ea090f3da2a4cc6d28d0f41ede8f0e2269064ce9289a4b29252829324167283c34b4894a82bf21d0b16c6f234a199897264bd224a92861e6957921d46d5)
(br 98
(k 6 14 0xa9a6e4fe368ad6447a37892363926e8d9445d26e5649162616b2a6481434548ad5753d435022885aa04ba1ec4542d332914621f8f2528696d0bc189b284a3278a128cf71d)
(br 103 (br 134 (k 4 6 0x46d049914b1d414266c329) (br 148 (k 5 9 0x49c8e90689996a4d844759689906a4a174323e93c6d25) (br 141 (k 5 9 0x264bd146bda77412ca2fd434fede2825b52e8e5cc5b1bcbf4c63f352da2f92765afe89c150b) (br 71 (k 5 9 0x4cd0b1bd4b0512666aa0a0a145595063a85d844fca5d1ec2ba90ba1a0f6f) (k 6 15 0x14124e9cc141c66aaca8227e3a82a16415024cc82a045a2449920a811d885d852541c82a04922247d284ae0a3355650b20541414cb531036f))))) (br 93 (k 7 15 0x26e6aaa497294a105fa3d5e549425694a11a3790ea925ca5284b76917e46d425694a285326d08ea526a91aa94788d438ee5b9432f5354a55a529320ea4ca3c7750ccc9d85f23cfa4a64a0fc8f8b93b57ca10fd4f47d32a3) (br 68 (k 6 11 0x45c8be858915a8126e93a644f946244ad17a9b5aaba474d58b9332923a9a8bf17ad51aa32dd54394ccc23c8b5095256961123434e55e43d2e4fc2c459354a66715) (k 7 15 0x22c9dccd2515e4f94f59d4747d0f9ea2a948972848f32c3899623d42af1426ea7cea20c6aa844f95e6b1c852a847d15e4d92e879ac8641529129a1a4a6a9298d9d49a27caf1164391e65923375154f9d4ae2ceb54cca7c3c579964b9154f9d4c30b))))))
(br 84
(br 148 (k 6 13 0x8eb2c25c5ea5a7165e7450f3ab71965ba469912e4c53f45686ad04cd0d5a22b435bdd4205964c8812f50b56865b3d3f4556f612625164eb39419f8b55068f1b13f45d9e91a2b250e2a8a82d5) (br 106 (k 5 9 0xe22dc8ca52244493d5460e546462254abb24c9192e52c2c998bb2b68315) (br 142 (k 6 13 0x1412f4b0a46585962ee0e518a55ba0441d7aa0e2c53df45196e63c7142ea6c5afa6528e83a1e28ecb494b743d07b0887d4f1654efa8f1964e4515e8b753892a04513292554683451458396f6f) (br 154 (k 6 14 0xe3b1282992b483e7483dfd7550d39494a08ca4551a4c8eb612829ca862ecc583d148a93f4c5155068692cdc685955656abc971145592f54e14a911c53223e85985652c6acc553da0a4b1b) (br 82 (k 4 8 0x20f535145dcdc5e9229893da0a2a8fa171b) (br 160 (br 76 (k 4 8 0x2b4dd33551495551ba2f92e91d948da6f3d) (k 7 15 0x2151515a42ac265a73652fb9505423685a7292b3e464ce76495655462e8d11b568e22b672429514f5158392345d962d12341c430d4914c55a32cb56e8ad3e856aea42a7365131376ca61545254551a451252685f96ea8d14c28aa7a6694485a2a4f56e5f99a49974a9846b3cbb47d0b8d88daee6e692368390a4564a545159cac2bd)) (k 6 10 0x246915446ea04b88d254533a9885ac857b292541d1b5648dd964623469057a1a73658b88dddc9c93d1d55192d3d95122a8d14a1ac21c6369cd9616bd)))))))
(br 72 (k 7 15 0x751fcc514b2914b0b253a72539d25285e4c42d173991e40a538922e85dfd232c232a8442d414151e3289ba045e95e56a3c5a99533432f29e8ea44a165398a2b4b52f49497ab0b15331b17a3a856b3c754c9124989962a2b07) (br 68 (k 7 15 0x29c86a0e2f5ab511944a4d5a2ab23e8aa4347d2b4dd52a046694a7103159656a7283a3c9ca0e730bba3a1650cbf8fc6ca1a37379a8a3a1691b2c85c6d07ac86694a5ab2c478e6ad16a5195b3915a5d97eb0c6e0a11f0711ec593950e8acb8e84997a5fc7c56c2daaa1) (br 64 (br 138 (k 0 0 0x0) (k 7 15 0x7908f43c7f4b8e2379063caf45eb542f5063b8e2b5374459ba5a94a3eab4ac97ac5082a3abb4cd0b29c9315aaeab25e8ad26b3ef232c6596e9caf44157649ab449b56a220acf42c92a26bb16aa724d3724a89926d59e8a52f449b54ea25c5b90b1d2658aa1)) (br 80 (br 106 (k 5 13 0x48c4b891ad49b28ccb334af2f4bf8f90b999fc93) (br 141 (k 6 10 0xbd28248e8eb7aec568c23a9359e935416f2b7b3c54d434de6a4dd4ba39794f6831f2ee3aa464b99f0b10b4c97ac5) (k 6 15 0x1592f2c68eb350ea28c75054c492d042f5752bd965696e9192359d5f4fd459c8ad2169792a0e13299b155142ec232cad2dd07b7a3c2f49948d8a49923859cc85898d1d3347cc542e86504c59ca4b37))) (k 7 11 0x26a6ad142d5646ea0ecd15a6e98a42d7a2b5ab5121e99b02434d5a8a5216acf2eca716a653748229487892998bb5aab4529046516add30d044a4d523d4a1e4fa1d59a14166987222f46aca46aa5341c09294346597ad5a89810c2a8b36c271))))))))
(br 148
(br 84
(k 7 14 0x2dcd52fc9716ea4a7a6ac3d2d44c614a0cf4ad918c1282474cb612c25312e89a623cab46087aa0cf4629829b8794d474314b9409633d1464a9164b9326aab49b5a89d48c458fa4392acf17c534810f51d9898a4756757d1328b17678388c2b14ba3c8e8fac112e11e69679766297aad5fc944c5573554d26e2b662acc95138785ecc43ea9b2524a89c6cc12b57e9685697f2545d335664715)
(br 92 (br 95 (k 5 10 0x23c9293f20b3747e867111fa1d7c92a0b3520a86c9c294b56aa367f13e0fa7322d3a3f962b7) (k 7 15 0x27b251164190e1e51e15c7f1e5464995f0f29c435824c6d65af0e3e9352dc7dae91f434a1cc6822dcad4e51b538c14c47a13b41182991f4a7239311f498a1b41236a761ca25055d1f456a9cb62629ba1b411f45bd7455d6ea29223f91e9ca3651a9cf3051278fa26988815854148c62b05319294b4c53f304a5a1ec542d278e89c912c542cad49e1ab5)) (br 76 (k 6 13 0x1592456a66b54cf2dd3918aa8a1612252ad64e29219114874de7618d5189b0426cad918ca8aa668c5a2a26acac61e17a8698ac144d5918a2d155452b56b2521b05) (br 72 (k 6 10 0x1130c15f92f310b72b50f998c2538d55a9272dc2d5335baa2b142c2c2b15a91634b15830d16aaea8305) (br 68 (k 5 9 0x2665a86aa6260ad56253c3498a1a85a1e2d2c146d7f1d10d254ad5aabb05) (br 88 (br 90 (k 7 14 0x6509f2ed065194e1ec351b47f28cc14d8d528cc10652e29a5e9e49d1c4972689b25cb32513d41a3a3c902539364bb1423a474d22cc956e1315bc74e247582952ea38959a6ac21a51d20497254a5608cf30672139aca628eade4a6255f5183fa6cbf20ca325dab0d) (k 7 15 0x4da7ac2c9492c5c2b4e25b8a54d8daa2849a833345c6d5a5823f88f5d8d53055ebf4b419569146799283cad325998831fc9d16e8f24ccf2bcde17e37c953d4de2f0f21a988fe8da8a0afa1665ab8f32317e3cd2d6928685abf410c1328c22c8f223c7b1bc3c218d65da17379286aa269dc3d2717a5dcdd2d37a5ca7)) (k 6 11 0x14a3c8bd2dcdf0f0c52553e5d95e11e695694abf0a5ab8a5879469715a47d4b11daba1e51d052a378a3aec1493ab28e90f47d379291d49cb715b0b4d59e3a84595a4ba045d13e4b9d58ab5)))))))
(br 96
(br 152
(br 130 (k 5 9 0x8f54d0d0bb47ec25ca6f171768a99f4110d67a6f4f19eb5) (k 7 15 0x9aa2f1f162ac88d9ab148db3cb0972a6d44534b991ccc6e97e879122a4a5a5b594e45aa26c22828f48ce621da51412d6d29cab38f11447d345a5baa0a06a647c632dc9996a1f8c68bb14bb5c94b59491cf6371d236505729b89ad06f2ae89128d0f8b92d43cb94dd3b9994192c542256554d3951d6212558de49194b494e69a1630f2d42d57e33c8c5d962dd8e8a3a7a8a976b726d692e6830d))
(br 164 (k 6 11 0x4ccaca765c9ab411532169ea2b1b2e4d5a0c9492a6f2d2762dd5f29eb6c2e8289c3492916518d55a90b29a9d97667cf46797653c9b85a7a6145485a4a9e92a6eac6831d) (br 168 (br 156 (k 5 7 0x26f2545c8b93245a8c82905bd9b447682a791d92933571418ea1b33) (k 6 15 0x815a5791cd5992a6a96a0b530b192a6aaca0b373543564a9924a4ed330d1768591d434996e942b9)) (br 172 (k 6 13 0xcf2c68307282a5a16a6d0d1312d8591d9e85dcf48db3c45dad4d49957e7abc9630ba0c9483a8643e4a89c5505) (br 176 (k 6 9 0x85c95790fa19f3d2c63a4762aa90fa48a0a9920a8ea2ab920a21a7118a93e3c8742e3a25aa0c7485c3515b69152165ac157339) (br 180 (k 6 14 0x44d1f0b99ed041aa9aaee7a99a3e498a0cf59e3548da1646cd59ed0562628eb2510b4753da0c345d99e86a7305) (k 7 15 0x10d4b5152172506124cbb19ab192a0a991ba9e8a343c5d963370b12eeae51c6cd59293d4963aa91375d56b4953e579154948fc150d49882a1b5728d335dae46ea46a0885a6651aec9333c2d61699ac4c517a48e3b3d9294128c412e51d9692d3545aa5b0b21699d045a97ea0c761a2172545ca308ba26a0cdd0d5f9bb338a89aa4689d5c8599e6d28c67ad60b39)))))))
(br 84 (k 7 14 0x17ebd3542e271285516e97ea082760f4191c743163b2d23e629452dca2a6e8d946679bb1f5889aac6a213758c8e6611f2541cb7274247394954623ebf2ee0e2d59629d6eb920e5bdbc2c5239e923b2c6e3b3117e6e91b2dd074945f9bab998c5499) (br 152 (br 80 (k 6 11 0xa29725dac454d62a08b95266aa6c7ccf0b99aa9b512473311217a8f536a61e493409614e907283252873920e5b89d65d857250d4d1175cc1ede2fc58cf6371d19705) (br 72 (k 5 9 0x811178da0eb1091a374d2b561505630d0b08e256c552744e8705) (k 7 14 0x54c9d273612ca9ec6c9ba8a23a79525398f99e58545a89452a71d4ee672511da4a6eb0ab29cc54a48d2b5aa6a389192479a693329eca2dd6da08a4add6d314695463a494b551ca74ec92d06b29cc3417a56963358f98a1baaacd517a8a6643c5398a52e86b52fc9da4a9ca36dd8e8a0a3a9aafcdd8a8b7315278688a87156d0c1d63e2b51f4f48353a2e45e72b71178ab2e0ab910f8ea1a1474332e0a89))) (br 130 (k 3 5 0x85a2b3744ca09bb0d) (br 134 (k 3 3 0x504a0b74bf) (k 7 15 0xb0d0441e829eafd2316a4f9468db751305087ad2ad2274bb42ccb3d2b6469b8d55a91d13a5dc8c5f27aa8c1d7e0c558942b0a6735544a8d64a8d051d17ebd6ec94a89aaacaa6a0a768588b1bb172d4a744e3b2d24aa0883a6f174cc5e9ab2522d7e5388b94eb12f5bb15)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, true), (104, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, false), (112, false), (126, false), (127, false), (129, true), (97, false), (109, true), (107, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
