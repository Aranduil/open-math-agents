import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1` into 3 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
    ClosedState 115 238 (0x10008a0040000000000000000000000000000, 0x460001ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x1a0040000000000000000000000000000, 0x540041ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 109
(br 81
(br 155 (k 5 10 0x4ac9ea2a414a8d653526a8d4b8d93159b4385e4fe0c8aa7a61d71c189761ec6afa7ea7) (br 151 (k 5 8 0x256bde4c62a168fa6a42d1fc9d2c52d4f629c29a85fc6753b163f732964ba7eb98fed3) (br 149 (k 6 10 0x6ad731455261658aa25067a62d8cb2a7a8faa261cc135d63afd2caca0a5be823153db18c5536e73f) (br 143 (k 5 7 0xd3149c1b26506e757149ab94f7b1655367a5365a4f549a0a634b) (br 139 (k 5 15 0xbf972c512d5c8e23e8ee4191e4494256a62d92aa98c553d13d55545a5ac6a7) (k 6 11 0x9ea6aaae1d772aaa4a8aa0dbd7f0c7e4ef669871d4e2838b49e4d6fa58b0db4b921749b185095ad929ab0b16e73f05ca93635ce7f572ca53559b797ba8a7a1736360e174f))))))
(br 105 (k 7 13 0x87284c52646299c6299a439bc770969c52f3f932b32b447d3f4dd0b455660354e8ce3cae49b2b47349a3c589362c49d2b58a3151559a5c4c92d5ca1250850ab52e45d1f23e9fd2d36c71394d6b6b195b5ce3e2b79355ea6968ad19c2c6bea0aa71fa58d9166c5296adc7e5e1734b5ec6b5ad6365e2ebf) (br 99 (k 7 14 0x256aba3f4b2569aeac5b09785aae628c54f67ea7a2e4f50763296b5aaa9593db1e4c6b94c35e16629cc27cbf2ace627cab29dcc2e54b4d8d62d97e47d4f4583f93f1f4fce62fc9f198732194e2a2a0a6b1f4ad0753) (br 69 (k 5 12 0x17e60c9d174bc9753d6f17e6bd5d0b17e4f8e76309f0b95f94e4fc7d2f4de9753) (br 147 (k 6 15 0xc9b14a12b4c114e4368c2fafd2e930a74b97e5b2d6bdb1298a0a5ed2e2dacc4f505292aba5d67630ad1c57e9593759906b19cc5390e4b956314538ee4b956bd3045c9824368c5396d263997e67) (k 7 14 0x2c6adcdd0b0a72168aa7a629fd66167630a72cec773319936ad63419930d7c998297498d72ccb612e9320c633397310b59ae7494b45aa4ce73f216ad85697ad7033ecd8a85a9cbf498bf26cc6142bd35cb527d074b))))))
(br 105
(br 100
(br 91 (k 5 9 0x2641b8c65da84106512e55950a3c4353d245429521658b445897ab3) (br 81 (k 5 7 0x565172ea2e932a6c54c8ab246ce447d0b5c92acd) (br 99 (k 3 3 0xa113a9b132b3) (k 7 15 0x1fc5658545e9a344b99c8a52849b1a87b1f89b2e4c52487b298ba26c3b2e532af106268765c8bda84b91f8b94da3c4d906318ae18cce4384dcfc26e7e138a23f21d7b0ed1ebb23e2b8de3b90e2bc9126c9547932b3))))
(br 112
(br 108 (k 6 15 0x51926ad105276723889a2e8da569855669a86ae44ba4e5caf42829edb53168d91524b98fab64993d8b93999a4ebf) (k 7 13 0x993345e9273d09fabc772f5625255b53d2704fd1b6e596a74b4fd273319b1f58559858a257e2bcb52cc892c45aa75a21a4992d24ca12b11324192a9d27a89569794c56d5244ea93051774997f4d5cc7c06566ab55ea49624996a5e8af21c8b23c93689ae09749ab34d12657c35730b))
(br 94
(br 92 (k 7 14 0xb724d2f42cb0a9e9b8b0a3ca59a9612b65a6292d596da45662a4894969534dec26294b49eda36505a48d998ddd3f12d6c9624c5378a849de5492932d8598a3f2164cc3d2857d4b53542e964cd7742f4a3150bc9b026686942e2b91) (k 7 12 0xc55648952438a9a036a7924b1a4ab2106298d44918aad448a49c54d2b4d2a113d15b9ee44ad4dd49315429904ed24bf4489b5654d989a92aa469c4892669be449ba67791633d15945cc55a0663a9c44d17d3762b644f512989655e53147d3d2c5424f55a4dd8b09))
(br 91
(k 7 15 0x1a28d1391a4fe1a6165d8f24ea95052044993a91292216752935123ea4c55a24ea64072931d63ea89514e9911d49d24e2a2049a94296a649693aa585ae48fc242b4689725f8fe3e15a699692d3b89d45c86ab53d4b54252c8ba5c97e7c97a938749d33498b5ae47725486b455eb1)
(br 76
(k 7 14 0x1611738524d174b496923412666ca2b951425a99b891262e52fc2a2e9689ecb6837d17371212b69729bcd44b5726cc14284cdd68cd3a8b9255554f5152e91aca848a1266cf71217371be8af25e999b32d54515ac883136b925b379a84eae496ab60ab1)
(br 88
(br 86 (k 6 13 0x2da9be4c0d13f54d4f4dcfe4fd4f6b88b5fd7c2cb394c553505358f98a4b5b25b4959e8779bc5c2e4898fa5b05) (br 81 (k 5 9 0xaf9ed8342c9312d24d0e4b4ea3353d8ba0a591428d18f77) (br 46 (k 4 6 0x1724ac5d5f14428a5a3aa2e71) (br 41 (k 5 10 0x438a2b8a0a8babf3920a8b8d43aabe4910d3353d2888d2753d5f90b5065a4b48d274cd4f62e71) (br 36 (k 5 10 0xbf4151721abaa964f67266d7c9c9d45d48db693a24e1a21c755067a2362e66a5a71) (br 56 (br 130 (k 4 8 0x1b2349736d27499aa30d4b4cd) (k 6 15 0x155314b9525615d50d22e8d274cd1265f8c52562ed0cf485cb4a9a5e24c3b2febe4f62f892be3352db8df43c8d25ca2e45f12baa7341)) (k 4 7 0xb52923c9b25cd8456505868b94e99a45e7b39)))))))
(k 7 15 0x21a9ece42fa6e891665d995a0d245b58d1749d534ad8f871175614994d435424ce5ab92929117247d122d5262e53a1734d50449c16662d4b92b616d11715063e2e45d2b5770907929a4ec14a15052d5c95e26caf28d055a896ae48ba849b15ea0ab45317576d9)))))))
(br 107
(br 81 (k 7 14 0xb709b869125c94256ac43853599a74284934d6a2af9365b94a55aec12eb9588a14c94b58d3355dc2c52daa4cf458aa24d9055047925cc12c4ad2d53d2fdc227ae162b64b99564fac64d4c599933a594b3662f15) (br 99 (k 6 11 0x85936628975d906bd0835ea6448d3e1fd7641ac4319364ce164cd3526e4641aac18c974d4534cc6b5d91655936a5) (br 93 (k 7 14 0x584999064590f0b1829b4d441aa24b66a4d9334ae16b1087858b92266a11738d453526d0b58a4c18c1b15c8785a6a1fd352570b2929b58a64c52ae9f96f4cd578589962aac18cab26c83508c19687f48d3349adcbd99d134651f5555b53d2b6169a827a84c15b98abd) (br 69 (k 6 13 0x295263b9315553d5e9421546b4c6921730b5bd4f9695126ca0afdb33314917ed99989eadd6f19c7f49b1f5316e5fd8c970bd2d4bf2ae664bac757) (br 153 (k 5 9 0x22a4fa4c6b55c9b0e127d7e4c9494d8cd2d556419ccbd) (k 6 15 0x13d547262d83f96d3e304e695a4cab26c1514b8863393693c9af64f4e75326a55936830e162abe41d8c0b6a6dcc83327535ed632b6c98b6b18abbdc8d2f5712f187a98ef0b4ad26b18e6419374b))))))
(br 99
(br 94
(br 65 (k 6 11 0xad524892848f917a2a569f94691856a62d9324b9b6a6c2b53150a125ccd45c9422855b270712b576b7) (br 169 (k 6 13 0x6621ccc2e489364c5c881625c7e6094c6f16c30485998862d9352dc9ec2d234598c85a6a5b98a224bf314a66b) (br 145 (k 4 5 0x3056d56c5097f49136b9) (k 7 15 0x22c9f94a09846338334581f9829b29864a6cbf1bc7729c8fb1e9390a9f2dcc642c3894e9b358ad315562b4c52e29b18a535dccc18aab99dccb2935314665b89acccb2b133f3185c993652de1616362d339fa3e632df4e525562e54929c362e4ad314ba1b2715b54918a58ae69e2e4ad2fd3ea3))))
(br 85
(k 7 14 0x5f254832cca324611333319462c458acc952fc84a6cd34916218a66ac6ca2ccbf64a14415355066614b0b2c40505c60936920bf2368d9360c2f97ea4cceb618a46a64852dca32cd2a0ce2f96ebb274b14189919cc153a84a492aad885d249568ce616f33314a6c18c5256465189b41abc6295a2a28d27f0b19ac54d56225d832d)
(br 100
(br 91 (k 5 9 0x1a2850fc8596d731dc5c9a31f27a3e93aa1172509a2af) (k 7 14 0x7b2cc4f6a6519669183e93a95327312e50db6a6c28e9a2e8fa4e899a6cb32399a454cd2a8989a22ea829fd353d334c7510216a34d9899d1f495b2931b088ba5531aa9a28683aa2e4ca545da2aadc34d1b6a341cc835cd4e4cd36255665c87f1a49556d0a1a49f2c44d9eca614e4d9727b2e8bb2d4a72bc731ec9b2cd3260c9c5f6ca4eada668d1aa84ca844cabc48d36d9868811ae7b0b))
(br 88 (br 139 (k 4 7 0x19a9ed44b6ab6a8a3451adc91cd4c5) (br 130 (br 150 (k 2 2 0x54535) (k 6 15 0xc12dc6c932a9a4647ebe5ba4ea8dbcaf96e93aa3b116e93e6c8693a6695a5111aa89725b99a568ed3511a56a1abf)) (k 7 15 0x4356d3352d2da4e89d4d71a4c4d9869396688b2ecb729c85aa64f55995acc7f5f09d6745db2a1a66afa9ea5a2470d174cd4b6b23353d4b66a20c533046b11a5baeca327b7d2629ecd7062c32d4f4cdb89d41ec8b24eb320ca8ccca3a09414f6be6e57191846a4ea8b2b4157efaa986cae6a4c346c95a62d5485a66a8cb6b22479f2d66a99))) (br 91 (k 6 12 0xd11e5350952cd424ea948f93a8ac148118a91083688c23f98a4ea6441a2a858af2853a62ae45063e5d98b0912d3a8fe2358ac1) (br 76 (k 7 14 0x2ec1a5765c9825698c5302fa84a75d96a57982569cc15b333194b59d6b64ce691a6c5095a5ca2c569a25c96a8311f2bd7241a8c54c79284b54d94d48c451ed9b24699d064e3466a12aa125cb51bc7b4d616a5) (k 7 14 0x1451723e5794268a133513364d835cd239389d2d569526a22b49d244d19ac148a9b26088f9fc9d29d5b142bb161509233d2a691946d9af866ccc9994d9360d732e67348c3dace4e4e4a096a50a5ab9244d14266a17268d34aa96b5f1b2510a21dc9134902750b9a6966afd053585a94344c52d4ad28e9a9a8ad28c912d4c1828919665185a2cca25152bbed7d350ad5092268a134d13b0545d4a8d)))))))
(br 91
(br 93 (br 98 (k 5 12 0x13d1050d4c97a3c97caf11f4cc244c91ad117a8f85f5095ec9132c1) (k 7 15 0xfb4947caf4344350b4f646298accdc959991741946a1142a70871625f24f8f49b02414c92c6920fa5f50893a4d338f899414c920cb12847d1430d2b55ed114e1f542bd21a68b052d1925e84aabd1f6895acd)) (k 5 9 0x334c5127935cd6319a62c9c29c9d668b168cccc913364a3e26635b262a539263058a315c2a3))
(br 89
(k 7 14 0xe12f42c58a669a264db43258a4e9628adfc6299a64a54384c13263e344975893a25d27490a32748d285622c54a2f42b87e2150e15ebe7f10e5f93e6321a4aa6e5ca6c47d2a5951550a1a8d04cabca71f89f29c7f18ee70b649264141a50eaf8ad82ac42853e99132c9688b930499324ad2f58abb)
(br 87
(br 93 (br 73 (k 3 4 0x2945893ed117ac5) (br 65 (k 4 6 0x10b2c4bd17243b245890ed11424a9a2ab) (br 145 (k 5 13 0xd12cebda568bab69b97243b2462af4a51a262aac3148e19239c9cc54cd369f) (br 153 (br 57 (k 3 4 0x4f8cc4f92c6297eab) (k 6 15 0x6c6492c62aac468b92b4d13f98a139361fc9bd185bc78d14589e2349b2153e330333fa6a38a164d8bd6284c22c963045e94a672b46623)) (k 4 8 0xa5192528cc9f42c6493e4b06625e8cab))))) (br 85 (k 4 5 0x934f4a34545054d9591733) (k 6 15 0x8d49c9b212c534454c7b39ae60cc539227b346664ccc591933302aa91ed96549109ac0b144ccc5a6a1ad1499234cd363149351b8422ca36c99abd07353895ccd234d87b51b24a5)))
(br 85
(k 7 13 0x628a6cad491a4a48d29f4b4e73318a68a2e9355c6893366a2c8aa8c4d55f3f8b1246a1938a18584792a5f94ea14697a0934093296ae509284bd62899aaebf42ca727a20c8f938b1af8a727c8f85a8450b14bd6484b90e5f83fa1646cfd1747a4c608935ccad304fe5f90b47a85a2bb)
(br 83
(k 7 14 0x7326c3982db64c9334f7330c5a9936cb8c69392754d3e52a4c0cc635449b19432a4c4b6ca4e66a2c399269711aa48631ed9218d7a2be4ba2ee149a8c2352f6c98a1fd0b3148d0a1a0a5e28c9b46b6442c8d50d24419468bc7c4be662190651af5923045097ac91cc64a0c93ae63993626e66d9528c50671fdb22856330592631b24249b649cd3ebb)
(br 81 (br 93 (k 6 15 0x2350b26ca5264bd14286972c918c529325e9269717a2f55a8727c4348ba35924f92638afd3512a5691e5f90ecd1323051a17cb927c876492621c972857ac5) (k 6 12 0x234c53344ad7b99899b651f4551a27a99a545f62b249313352d1a62a6a9f29455cbd628b1ccd5752d172724b8c44f54999aaeb3a56a5a2e4cd6797e75b2e1)) (br 93 (br 100 (br 65 (k 4 10 0x85ac69587627a7e8b9fc19d426898c87) (k 7 15 0x27cc12fc4ca1c608ce3589f4d92758c065f89ea14992f50e4f50b4786b304bf23c263053d1fc4ca1c9f31c8c21c9916a4cb64bd9191e4314a4f97e530a13f98227ca113e53338d6292c7a3e9f4d882a6d7e2a26698c334388d1fc9b9729b1730b48c1347ccc5f98a4cd934d83f91e9b6c90b17c6b19c9b2fc46a4e4fa164da3d4273)) (br 98 (k 5 11 0x26c9d2849a84db647d4d50946850ccc56535286e6c9ac67325b234c8992857a9f) (br 104 (k 6 11 0x246498e74d23e4294335266919452850daca6a9921aa68568f93752442db51a47cfe9ac144345d334ad3f8729a90d49d353888f15c7f26641a3e873351a24c8727e16b1) (k 7 13 0x1411425cc1438936565095090d1752d5c82348696a1c5145d5ab110b0e25f15999a6d3e2855a9914d5e52d4c53d5087d4b5721432742c9b11c3f95c3f99d5a2848d26d2e2e4c1174854fa944b88325d5a26d1e4f53ebd15f4d48d42d426090e5f8ad2461fc8d4192ea15897acd)))) (k 7 12 0x2462479316c9a9c34b5bc5cc5b48d3e95c9d264da5c9387b1623194a48c974fc9d264d9cc3d862a7ccd23c10f2b5899718cb9c9d3e52a4c82ade7094a18349255929b39ccc435622b456ac53d7097a47c1ce3e218d6256e149ac74b0ad70aa33304690e49ab49b2e5c2656c99a8b))))))))))))
  · exact (br 96
(br 148
(br 111 (k 7 11 0xb1d2456a8b3b4b49793358e966d852cb57558c2c99ac650c93266b7264a59792d524af295b70d1494ce5ea5849d94b358d332155558899cbd4b96c6c599762bcbb528f64ecb33a84b9ae9f4683ca944f4982165a9d95e9f4c8772cc974dcc76d834cb56313) (br 109 (k 6 10 0x133574a1d2d5f4e44b58e4fe6eb38c76bc2c35e664b93963c4c96aaa868aaa8ac542e5e1ae4bc2d5f3169b0f0a957926b997b170c52fc8ba598f1f) (br 107 (k 7 12 0x4cd4b574a1c6c57e1a87cfd450b14367e879434e6669328ea599724c49ac58a4d899cbd675b84cd9cb3b1ea4c4d2f48d3fa193748d432c5672672f85cb46296eb5a72af8a957e2685a46a1cec44d2fa18c72ec979633343e16af96ebd) (br 110 (k 6 10 0x1a4992ac42e2651af4b78a1af51f8d8af47d814355d9396547e72216a196f8165453f52ca9f65a5f54d15e49a343c9a68ac3) (br 98 (k 6 12 0x9f2ac9915a96ac4254852a53e10a4d95256a7cd211f51a7d1a0754fa454516e6949959514ad2a556266915651b4bd62bf034a7c7d469325352d4356ebb) (k 7 14 0xb72ac5496e47d0d93afc47e5e2352a43d0d89b0c16253d7cf2d2aaa28c9544cab2d4bf2c55e5355d2c28dabaa6df69218c528f6619564ca6c7f09ba18b3d2d334fcb1b0a730b2965fc9cb7968a5a7295a92a2c2caec9c58ade3e47c85c4ca32c4b72b57ac7))))))
(br 94
(br 138
(br 91 (k 0 0 0x0) (br 147 (k 3 4 0xb12ccbb17650952cd) (k 7 15 0x30cd7226af8996d9465891b2cd4d4fd234eeb24b53bd28d92645d564a32c72e29b2d47d314ef129b0539677b35cdb28cb14d9c44c712bc932acd4496a4626698c4ca31c4b16399a2669b2b5b6365af431565d91a28dba50afaa9)))
(br 150
(br 178
(k 4 6 0x2c46b96e5daa44c71231ed2891b6d9)
(br 166
(k 6 13 0x18e599766da92bcc4d0f11328cd2ca9225299b0b234539565795a112a4c4d6752d8e6dd0c66932b49b2245316ed44b7)
(br 196
(k 6 14 0x11b36d3153d434fd334ad0f47c99961b8c2c5491a5b8ad85a4e8da3f2f21e95a368fd1c6d95e5996e95a4f3b)
(br 202
(k 5 9 0xcd0db3eb029899a65263d10b4287495e6265a6377d)
(br 208
(k 5 8 0x149644a49126cdc56915389a765ba4e8fd845496e93a471b)
(br 214 (k 3 5 0x2fb692648db6579) (br 220 (k 4 5 0x9b2b446d362d0fa5299b612365257989a477d) (br 226 (k 5 11 0x992aebfad69791224ac235cdbbed24b8a9298a36b0b6569) (br 232 (k 3 4 0x87dc4b8a62d924779) (br 88 (k 4 8 0xca6ed244896498a24992a579) (br 76 (k 4 6 0x6dafb49093db4a5b8b64b0a1779) (br 40 (k 3 5 0xb49a4590e4b891ad9) (k 6 15 0x1232926cc4cb4b231b0d728cab2bcc32dcbb548529525da6cad348cd374c7448db336d2bc85d6443a8e36d4c4a56cdc4226e26caf239)))))))))))))
(k 5 7 0x5651f24f712e2a49b245eb3551623598e5190f47db765112bca926c8234d)))
(br 106
(br 134
(k 7 13 0x4fd574ed134bd232269da4697ccc3353b99897a655f4ee4e216a191a9dccd2357d4b89d244ed4391a4e52666aeac249ea31516922549c4989ca915b893f8ba76a6963310abd358f3653b50e664ee5e1b35f265474bd3b9395f2dd434c62a49d378b8d92de5739)
(br 152
(br 166 (br 54 (k 3 3 0xd28d2bf55) (br 30 (k 3 4 0x272879b28d) (k 6 15 0x44c756392a9794643db6599be5ba845b8a44d96f91099abe6930a328a4899c8696ca921a4090a48952712aca345b90f46a2f55))) (k 5 13 0xca4da567d2be4e712ca8af9a6b21a589249b28d0ac97f134ad2345c3db4b225aaaa5651b5d))
(br 162 (k 5 9 0x44c8ba34d08a234afaacb3434ab35d11f5ba16afd3430ab3abf1fa695f526cb6d) (br 156 (br 166 (br 102 (k 4 8 0x5ba8c6d1fc8bd5ca4a3f3355569) (br 54 (k 4 7 0x48d2b47d1757c6cc2d51) (k 7 15 0x8fa768ba6d5123f0b1469792aacadc6f8ae93269564a8a164129546214fe28c4dd2557bd91b47e661a4a52ec9530db28d0ca3a8791450a5652a529571fc8da3f332da5d92a61b651a2d29c5656eaf91f85aa24cca33651a3d))) (k 7 12 0x2768b9f585082528fb152369da2f5523e91a362fcd72844ed46898f27d8a91faa98915f46d94afd549b6d2aa328fa2468fa7765b69b45087d46ad245dbdaa955c2afaba955b688d2862acd32a5c91349d1bacada28d6744c89a37593e91f5959b5d)) (k 6 12 0xb95e5592640f27d14466a86dace93b3371a2e93b2669ddb452942cd46abb4917e5e5495849ba76a196fcd268a1ce8365423651b334ed1fb6933142656759b4d)))))
(br 172
(k 7 13 0x1578ba2636637395248dd142dcdb99a2ea8a4661c541278bd95859cafaba9134ad2746d65b68dd5f56d33579aaa9232add5f446db49caaacd2b46eafb5d8aac497a4695a4e85a36235556345d26693b75511874d8a8aba86c4a9b3346d3b0c76ec9e9246e8a99)
(br 88
(br 190 (k 5 11 0x17ec2d2452da50d12d154a5a4af36157496d95554542ac934b63739) (k 7 15 0xa9625492259a1325d6b475348334eb491539513389b694b2d23e969431d4b74b5855d555b4b12a492d5551227655cb5755b4dd54cc418a790a4492269252561555324c552d4b3315272a5885127398da4e0cd8bce64622e9dce63e2b61e0d266adb39aa93919a98c6d0fa48585bb495543348aca94663ce62a13f97ac3495561a28691ced8922455a7691a3f691569dce65b65))
(br 76
(br 138 (k 5 10 0x2dc4ab145992a6297426f12afaa22a96e3d5b4554a12de6691c34599124a9428d) (br 134 (k 4 6 0x1451b29dcaca2939516671345d23) (br 162 (k 5 9 0x25e268fa1e8daee1942912add61de447d2b46eda5babe4ae1739) (br 164 (k 4 5 0x46d130457d085489676f4d25554b2d) (k 6 15 0x5ec2ecab30e26b3851a369fa5a5ede9a59518e6d81245a444ab0a36c9b32aaa5b88562ae4d916e62616a51368fa3626edaaf91f4b52b48d1b45d1a5b92d47e1739)))))
(br 184
(k 6 11 0x5a5552d331455996245861a66d2496b6496aa4aaa7e8b85bcb61ab9172e4ad2a49b2515530d2a9cb50d346863645d17295c4949624e2456da28569625492e56f4d)
(br 58
(k 6 10 0x1cde55122549066a8bb91cb4234ce4364792e4a2272b4cb4cd534724b4d22c34d5262aa50692f234a369b31)
(br 52
(br 82 (br 190 (k 5 10 0x2569da5e93a468591b45e9b3914f515569da9aa4cb49c9a315) (br 196 (k 4 7 0x25e35d465f8bb4d2924e515a6c35b5) (k 7 15 0x1310bf9cd34cd0d9a6a932d055cb6d225b57bc92fa493917f49a6c349c9526cf44a6ad286aaa2274d4c62a236630fc512ad4d968ad4b48596eafd3672b916d9ca63b5139a68fa5347db696d3462a568b4a734d8682de9b394c44e69b91235554b4792a4d9a290ddaeb4a6a72a4a1ada8a6ce573a1))) (k 5 10 0x62afca32ccaf2ecdf19a689b2c30775f9766faac978a3c492f2fccd59e92b7))
(br 46
(k 6 14 0x1396a561544b91391c9b244a9253561515314b5551528d1e4b52be9391a5152ee4d49721b2b4af254972a4a97737d122bca726c80ab968e43d42ae549292d92a49c8b65c9526cdf54b89)
(br 40
(br 82 (br 190 (k 4 7 0x63ac22cce569364368fab9) (k 6 15 0xb6a5a0c2229e4194369b396645f94656a5aa68a453672cc964434f2968534915f50e9ad925a9cae44b54d9c939d4b326cf444b4868b2e8d3672b49b20fe951f57389)) (k 5 7 0x4999a59d6e55ce4514cd68672791395468a2bcd72acc3488aad9))
(br 196
(k 6 12 0x19a6d9573919a891ae618bb36cc32a922d91b64e54943531af8df336761f55643430a5abe8b2e8a1b395a496b640e47f1852a16ebf42ae69aa5)
(br 190
(k 5 15 0x1172dcab9c8ab6c8e422ad0a9a537a253702d4ce5611a19ca1b995e56925ab92a472a5)
(br 208
(k 6 11 0x42d453156d33549224493640b4cd9cac20b7a2ce6f239010b2acd6f67221b3b9687f234968568b4457450d9c9b25c8e69aa5)
(br 82
(br 202 (br 84 (k 0 0 0x0) (br 92 (k 0 0 0x0) (br 108 (k 0 0 0x0) (br 44 (k 0 0 0x0) (br 180 (k 1 1 0x4d) (k 5 15 0xdab0abaaaaa2a1b394552d6c48aa5b8117ea6cc5612728aa5a98ac242ea599)))))) (br 84 (k 2 2 0x4b545) (k 6 15 0x13b29a55cb51f24cad284142c75699a968611e52d0f3457450da69a25ace4b699b9925a9ca63690c26896a5925a2ec50b6c9528d675d69ad912a3692d455315d50ab9)))
(k 4 8 0xab1b68b96e1f93355ce48915e6b9761f956d9))))))))))))))))
(br 111
(br 141
(br 150
(k 6 13 0xe11fca91317093654aec9eace97adc9e92aa5915a3acaa0a5252e9ad30a0a9ad35b966dd132a08dd2e4b34556225cb370b1452d132c652a993d52e8252e9ac71c238666a298ecd)
(br 164
(br 98 (k 4 9 0x9f18ce12654d29a6eca54542515) (k 7 15 0xa5455a24dadc2c56edd284a70a15b94ed51ba24eb168952d30b168942ab1c238562cd02ecbc9392eb11e5136894d12299a8ae16693349da6b331ad8ad299a8a2cd2650aec539764396e4f9564f54b21d134c8dd9494344d62c7))
(br 80 (br 192 (k 5 9 0x3698f394243567abad6495d34669766398b4514d9c923151ab31) (br 199 (k 5 9 0x2b33d425314544ad439c8ab60eb2a68cd31e7a8a8c72ecdd35e6365) (br 206 (k 5 7 0x6ea9aa2cc45358f3919a6394a6acf49cae26aa4e98a7b15) (br 213 (k 4 6 0x49eb33d4c4a6c54aca9a5355f98a2a3367365) (br 220 (k 5 8 0x1aa4ccf5151a65d9722c58e2b54d2e48d6a94d4f50f514c76698b65) (k 7 15 0x4bc8956509a6cc484b324ceb33d26698c545b8d55a9ba559725d8bb2dcb96b8b327ab12e59a136b350c8344d8e62d949892b4fe7a8a869a7c8b31cb30cd315c263956afa9b3f68d9927a8ad9c98dec59caecbc7)))))) (k 7 14 0x27ea1d055f4bc17d4f5b8ce4394e8accc6ecc42a656978dd98aaa4c69a44c83314dd34e522c4a99ea2a1625696ed337487b3494a1254a8aa6b152635c58b1ccd3142dd9a6998a932d8b4d054d18a6eca53d4546698a93348a916e539ba598d32dd0f668b12dce15154d62a4cef65))))
(br 138
(br 152 (k 6 12 0x1335894a9aadc49cb75894a5266ac713344d8ebb0a495f5f2733b21d62276b19ab4c19541286be5072a168b9288c62e56524cea524a1b8a76d5) (br 150 (k 6 12 0x795854909cac4d79d939a3d957d234cca769932a529392e5496693b6da7b4111a36c5c95ac54c94b4d15652b223c93964562314dd31cd7296262e479315b735) (br 147 (k 6 13 0x3344f612348f24485d1bb65a48ad5cac42acb76695a5d98a8d087a66d3ac9594f68299282526ca5c976505a2a50a123692625499e85c9327f5c682d51495886ed2561576b2524a12bd3b55e7b35) (br 155 (k 5 9 0x15f214773154329aa398aa1d24af1569d95e426aeb2862ace68b758d153baaaf3d5369335) (k 7 15 0xa1595492e55754c31692cc973470b9abaca50d3d508a357cfc2e542b2a9257c4caca6a29c4ca1aa79135729aaaa6b9d14f226af8f498c4912376b2b4d5d0a5a4a6d65414f5421b6c5344cd176a5176d504e91b354389eada692453255ac6921dc8719ca713eb757ccc6ba8eaf96d53eae314b93457f50ca7d5e6ab5cec55caf9fa8e3467615b9ab0aa9d5d3b5266739)))))
(br 137
(br 150 (br 112 (k 7 11 0x9944ae60c43fb0ae45d8eeb12d4989364b9315d96711a4ca9b5725d665ab4c15a4dd34da3d92e59b14629525c91652b6c538a7449a6479614f4cf9614f7124bcbcb4d4d4d59869204934e4a95698acd) (br 82 (k 5 12 0x14d42d165196642d294dada1fe6ac704c96294c2d3563aecaf152b8a9acd) (br 109 (k 4 9 0xcaac5294c54d2bcb929a98b1c4ed62cd) (k 6 15 0x1665c9ae5a98b3b18a872e2750c552566bbdf49f9ba59cd45a58e629ba59ca494d349aa52a6a342c58a66a4c6e87b374b39aafa948c535e9a99)))) (br 148 (k 5 9 0x31c63d24931a73b14e6b94a6d98f4512e9b9a66d9ae35e7663ce435cc7a4a7733) (k 7 14 0xe12a54314d52616bd93d5554d7096554ce4584dd9cd450f14da48d7524a79d8aed5ca6a14b8a84a6d24af2ae6bcee7b3312f9cd1455c7724caf5269a18954579abd3549708a6ae2a53544ce9a3baaaa4a1ee197c345ca8aa8a92526728787b37459d253b2be67350afd5d629b93e4b89c912d55a885284af5c89d942b924dae2a5352c449b54d32bd76535592c5355458f31)))
(br 135
(br 150 (k 7 12 0x294b11ed4d4c45192a58a7ac72ce166b159d8eb9162db23c4c5623590e4aace9e8b36db4c24ac22a441a26cabe91a2a4ad2e45cace82a6854ab5c2cd14e253696154d4b8992a4b15989528ccd2c5bac5) (br 148 (k 6 9 0xb3314d118ad316c6296e2dda62c4c52cda28518a6d9ae932e4c1ac6999a25c9b62cd8a27a6dd85a73b) (br 149 (k 6 11 0x334e13144f6d2c29baa6a622d458b1cc53bd949aa6231cdb2e4cd3154373296ac9623859a6d8e1629a3492be5359a5a9726e9b63758a2cda33b) (k 7 15 0x14714d43692a8cbc3854d86d142ab931a3435265f41157599aaa08d13554a6e9595354136c99354b52aea4956d197cf4344db334d59e943a086896e1a6b16e99a529ab3d5154193cec86943a0a7a5254193cdc4f566314c76e8b9344b3534629a2dd97cd497935a2a1a2ccdd56c6898b2fa492735d3551e77331aa6e9726385cdaeb72cc9d95ab936e5f31))))
(br 132
(br 148 (k 6 12 0xc5374db34c599766d9a6af062aa4b1296ca9314a5c95f810b1598576d2c6a7eb116248a8ab3689726d8b34fcdd62cecc7) (br 133 (k 4 8 0x50450e7e6ecad394d49f9ba93cbd4d) (br 166 (k 0 0 0x0) (k 7 15 0x1c2a160452932af2aa86a7a9aa62344dd3145550d3696552672cdbd8b1912cd2e4bb3445c8b366d6cc5375313f8c52dcb9344d548850aaaa0983c9b42a3acc59ddc1a7354f56657d6cdd4c6ae1321f89a2dd2441a858f27))))
(br 134 (br 150 (k 6 12 0xdb31d7d438c736d562ef06b8a948d18a6da64264b52e58e629a66dca415250acc44952ad668cd5b8db5c9764c8c4916a54c4992e4d32ddae25e66a973f25e66acd8ae1) (k 7 13 0x5653f514c51556696e5d98b494c462a64525396696a5c97663a94448d23c9325ca722dcbba4b54688b7629b64cd4b4fe924f4b498f3f1725298e6dd2ecb2954c19aa5234e12ae7e18f4552c5bccd2714aa2a9693d947091b8150870b34db2ec70b155f2b)) (br 147 (k 6 12 0x2e4c718e891a25d9336399ac9ab6a50734cd8e5896e4198a6684e96a4fadccd314b116e8b23da6dd0bb2bec6418b5515a73f) (br 150 (k 6 13 0x4cc348f2549325b962c51aeb91aebb14da1a7e52e66c713f5358a5cb6c99b4cb2a6aa688d2c4e1669ba2e5b63858a315772b) (k 6 15 0x63ad2498ee34e933f0d19f9b6af4ec9d98f390a7a929dce69ac9863b2f39b4abaa89ba0c6a731d67147a320db314257a779350e7f2b13da4b1e5794994a773326aa8a722ec5dd15392773394cbd57)))))))))
(br 106
(br 93
(br 94
(k 6 13 0x1592255d6a489a469397cb7266b49b24c927accf5512634d2d21967b4924e25f1349d179fcd4449b24ca624c69a49d4d9ac242884ca1d671b31328ccd468b7546d315)
(br 108
(br 86 (k 6 10 0x8d246b510e3491a4984da168710e53a349319e4c25ca75292f44d33439268b29ab4a461448d5292349d2f7d11a6397e44ca3438bf4ad2767) (br 95 (k 4 5 0x1b45d24e69a54539468d12e91a62b5) (br 92 (k 5 7 0x9aa2b6d1748987a8ad7498a2b0d02a288f21e8515561b4d) (k 6 15 0x4b8da9901c5418a9b523535324ba6c85132891323289f25d368d1324291a8f112958c729c264faa691a36df443a2c5f4da943292e48d272eb1f46d3d44d3695))))
(br 143
(br 138 (k 5 10 0xabcd54b52457eda6688dbe8c7a6ce4a4ccd274c44c99fad8cd3fae341) (k 7 13 0xb28aad962eaf897adb5591ab62932356ebb3902ff224ae5ebae5463c4c9796eab98e439cd342cd4d97a6e596564bd1716edc95f5b722384d1bed36734530a4baeead9092668aae897e559159d4b2969790d61a693391d046394e5b95f22697c8d5b53672a88afab6a6ce5795268a93cd48b9c2a686996270ce57914d9ca66b942726273134bcbe5b55d1734da896f31))
(br 73
(br 178 (k 6 10 0x4551b2ae3391e6b96f5f22a89dc42e5958da1686a2a42e26871514264698a368aa574d13916e438da1a85a26e1) (br 164 (k 5 9 0x448d23ca9495274d111b4aca34391b4adc2b111e4b9ae99) (br 192 (k 4 6 0x1451b46ba648d96f5f2468a92f57d3189a3757) (br 199 (k 5 9 0x369329735cb726697a4e859334e51535d234be264f63757) (br 206 (k 4 7 0x25e51a1c4ca5cd72dc9ea8a9aa2b57) (br 213 (k 4 8 0x59c4ba4e6d12e9957cd72dc49e2a8da2757) (k 7 15 0xbf2ce33a5e51a1c3c8da4ca5c89b5cb70afccd3152d278aa5e4555f91a8a859310999ca2a98c8d2f899454f4c38dd5c516fec99465b9314553d8d8b75a65e24693c5498a4e97a8a9ec6c97a6313abf1c5f92f28d0e2652e48d156b96e48c91c5497c4ca9a7eb3c6eafb9)))))))
(br 171 (k 6 14 0x29698c4d2746c4c96668c544c53752cafa6a5b91b3349e2a979159189ca6b2385891ce53d4c54b25eafccd158993952d3f1a7278b9155049fd7e3685) (br 164 (br 45 (k 5 9 0x21299a7f23213271a31514697c4c1330991a622f699c264e8688d8aa2685) (br 38 (k 4 6 0x46a24711e4d12dac6a7a66a1ab1) (br 31 (k 4 7 0x2c486a64a687aae8ba9e99a69) (br 24 (k 3 4 0x1a2632c44e94ae1) (br 17 (k 5 7 0x534e1132411620d1698da275f4ac176362664685a2a28e2669) (k 7 15 0xa8a6426b551e48db9ad3c7132449620d2e75f2132b23c175318d8994d53d9192785a2a8988da277d4545451bb9194791463f98fa50875894b69d59a45892746d5f4ad320bb1b13261c8c93a5e95c2c639c243c4d1534e3c688f221d627086d5349d4f5322c43ca7a4695120abe994281c589411e5552356754532234a5344790da2e99ab113ae113a9ea64d215)))))) (k 5 12 0x1a4792cc21d464594e1fc694d94ab90291e54a89344699c2afac44f6aa1e917346823ca548d)))))))
(br 99
(br 94
(k 7 14 0x2caa689b274a32c4a735cb7aa8aea25095a95929a8950cc43650b48e7e4ae1e8493148cb74fe4f3526695a362b68993893aa2acabacca24695a4d99891742d2e4ce473d0d72b4a2aca92097acaf2691644da24995088baba5bcc53d1365bcced315)
(br 143
(br 152 (k 5 9 0x2d428d734e8fb6d0a1555414e87a294b336d344ea823287a5896b5d1395096ead) (br 138 (k 5 11 0xcd50b22226fa545352dd473952523149335433349c1f6fa56abaa699b41) (k 7 15 0x2be45f0b3909959d0451d5f9ca66a0d6c15d5696e696545ba9459eaabec24616165bb36720b7c2a2eaece551a294b29733a085b99a85ce6574d2f249d39ad8b6b0252ce5510a13992eaea72afafac8d169b35051c2c68adc7f2be9b9c89add49ae0e6723)))
(br 108
(k 7 13 0x9d24499a1e95a3689a4e9924e9511687ace44c954c8898ff3546c9b42d27439271f48726d3ead0fe939360c24ba4e792166d936a156a945193a5384d2750d5087b21d5abf097264915392a12e9b2554ac3)
(br 80
(br 164 (k 6 10 0x1394ad354c53d1274551b9eafa3d16e37962439129d13a4ad4e5b9f493a4689b3450e4e89a4648e670d) (br 185 (k 6 10 0x10d14d86a6a36eb289302a896b60513ac9a4919e49194d51d0b50523999b7690f3792b226d5a3ea1a99) (br 192 (k 6 10 0x13d0cd9ca7b1b0ad2750d9c995535792c8ad275133113a564799ecd44f672acc9c4f47a91a6a8a8ad29e9a99) (br 199 (k 5 11 0x45d0b46d2349d3507d2b4cd42e7227b39cc9273c931b4af2656b365) (br 206 (k 4 9 0x8aaa2a6a8b695e5592f27922a99) (br 213 (k 5 10 0x27b31b2da4516d2a0965991e46d9274d523abd657916299) (k 7 15 0x27abeada568fa66ce41f4cd9c92405aa2cf56d5f4cd9c9642b4cd07e7d9c9a456a7aa699a792568a9415464698da43ca9a2728aab6dabe99b79306ca90d654eb590b491269a873189a1617f392262e8d90d287414c64642e6a27ab31ac9b32eb5b4e4f57)))))))
(br 164 (br 52 (k 5 8 0x2fc2887ab48f268acc554795992a5f9a2b10f24d9a2b7) (br 45 (k 4 6 0x10a8903faf90eb8ac44ea1a99) (br 38 (k 2 3 0x651e4d1) (k 6 15 0x24e9ea1a9aa4685d7c4c904166823c9d52b14193a1686a2a89a6a2fd3518e4622662959dc689715895559d7d545321511229d3221d7126562230e23c9a221d62310f268932434cd615623f)))) (k 7 14 0x19b6956428b0b4564e9fa264c53f8d94d4c5419192752d4348d0b9a8c3899296b63f92ab312abf2dd0a49d1546d234d4b48f2aca149a22b274c53548c3cad2ac932852d88ac9d1346ca6a63232628acd44cab2b4a14d357))))))
(br 109
(br 143 (k 6 13 0x2169ab0ebd91553ade336664fa8c2cc9bab9867f136598c39311ecb3ab89e5711c30cbdabb3e279dc5f99d1e22eb92ccc33f8b328cad264b130d3ed3) (br 149 (k 4 5 0x2670b45c5e9865c97f0f) (br 151 (k 4 6 0x1570bd468fe365092e66a4f509516170f) (br 139 (k 6 9 0x14d2869ec555b0c387cc46b94e43cd35c99b3f1b2b4a7a61a7666d1429e6a6997e6199b3913f34d0f5c90f5e98737) (k 7 15 0x50c69af6a1ce5453269ccd4a59a62f53d9fa2629d571a53b52434d72d90d3b4a6a2891abd998b917b339bc5417b4956c5ed0e669fc250b0aea83155c8d35457f0d055d651dcd9b0a7b354de2ab5c3c4e47f1ce66a2a7e1a65c4a3696946517e8d5062a4fe124cc61c561a13ed3235352aeb5c561f31)))))
(br 107
(br 141 (k 6 10 0x19a5f94e61d24b299a538e158972851c220c9b5b94e589395a99a5ca845b949224b998a122de2abd) (k 7 14 0x26ab92d4bd0b98785ed244fdcc2f517579989aae67e2933550d6b9d89daaf334fe7217a5b987359bc54a5a8a2e45c97b1354e664ba7e86a1222b5917e5896a61a245fa2ab94261f3115b2966628e7e29c9890b9eaf484ad45192685ae4b7126c387cbc1fe2a45424e2aa30c357e2a7fab85a893518ff57848e60e15192eb9344b52f67e27ea32f47399c8c87ae619b0f9dadea584e542b5334b99f97b17))
(br 105
(br 143
(br 138 (k 5 11 0x4eec6b7a36a5b3ea3292a0a628d866a267f28e737b24e9ae341b4ad5c9864c97ad916ec3a4f33) (k 7 15 0x1612fc9b26745276a5a3699a4f411475955dc294151f7ad7985d08cd5d56d5555dad86c8a326c9f448ad3dafcc30d98baceb912eb7167ab844933855768a99ace9b3912eae8aed6cb3a274d9caa29985f93f5b59e4f3513946c51d3e59a2f7515345e9a5eeedad13a5ee448de7d7e4cd3b51824d1555a585ec6d395893952d3346e2731))
(br 141 (br 153 (k 4 6 0x33539292b75dca497b4719b57) (br 156 (k 5 9 0x9b2b42e53658a96a1169b2e3c3fad2850b12dd463fad2a2d244557e569862b572d9) (br 158 (k 4 5 0xa4d651750456569449b331) (k 5 15 0x10aaed5d1757e9a93a82a18bf28cb15669e2fd59a98b7a4a973109f25e633f)))) (br 139 (k 6 11 0x2829e9b31552d454fc6c9722e4bf8a8bd2e67ea2cc42e49f30db217ed5a845090b57186d9988bf9dce43f86b51c7f8a87f25d13c994598aee9fcd44e4b950e628aa7f27) (br 137 (k 6 11 0xa3accc32fc5c95a5897a1365192a871728f5998622cb35157b5f8bd525774fcc44795b5f8bf27c37a397f273871669fd5d0e3647f27e6e2e49926cad27d7b2d4cf33) (k 7 15 0x14750ca5a72a1ced3f05fd254f50e8e33aee29e9eced495bccc60d46a59629ea673721a85a1e3685091e4aaba872dcaba665ac24a2a82b0c3ca4c356627d450daa2acd0d4b90b9f89aa830f2869dcccd98ac9c5697a4fca5cdd2726e9fa4f7517a9dd0c4ea7b398a9335d5432beb5acb278697550ca3ab64fa66b5a872787a9b31)))))
(br 159
(k 0 0 0x0)
(br 91
(k 7 13 0x534bd4299ab30a4c8e36599232cca7159155246963c8acecbd99a2c0ce364599c2922ba4cb3abadeb1848a922b96a932ce36972ae4e5338f859c7d3db1a565153d2125c92f3129270ce6362cd2b4e61a5c62a46ca78ba8c8497228cb3158a354cb3209151ed632b93b2f6670f14625e6693a971fc5f92253972a349e3e28c9749c75498a687fafa4692c3)
(br 89
(br 95 (k 7 15 0xab96a27284d5e3eb1a1a49e46958c3ae3578aa5c93a46a2a2a89a2c4b8bd9391a1268b1a23c936972d5c31b0875dd273993b03e870dd2745ccc2b2c4c9d12688acc9d630f10d708e14d5672d4974486e4e8eea3) (k 4 8 0x978f26692a971cc2552e66c6c2f4b9538ff0f))
(br 83 (k 7 14 0x45c89a2e8aa8d2f22e8aa5c4bc8b27e2684a3e1eca32362b3311a12731708a31eca54566b0f1174d89326ebf1b0a5c9a62c1a66b1a2b27216898a8abe39a174b8fa125c5878a88fa8d2f19c73b78fe5b55f17b438d8b926449b261999aa50fe4bcc5159384f52f44d4a5c92a4cb656526a8aaf61ec3) (br 95 (br 147 (k 6 11 0x13329298a6aa088ac355d2f4cd2de944551fa48cd2d612284ad6c93348f767110f23e9f26c9761a6625d2624d169d115458d1a5631a4c8b3983da5e9f22d2b99a1c4b88accc5aa67234598763) (br 77 (k 6 11 0x1174ac47d0d4ad17a998691a5c8fa8e45a564b9394562ea312ba3923ab8bd8bc6c5191646c574ae8e22d0f33) (br 112 (k 6 14 0x11b4250d43d93398c68b21f1348c55d4745aef3328e22d0e1ccee48d0d43d2e9308496a87a378f5ed6722eae29531a38a6d5d475dc5b3b884a37234b85b06c2d90d9751e2ea3) (k 7 15 0x10f4cca5b16ab91687a92999395643692e3da2ad92948a8a33d94aa1346da28c7322c9cc6d0f28e43ccf2e62ca5a2a45a1f516854910f33c488ba8c7324c8b12e5ea2f1b2570f25763116714cef68d024d425696a8b46d7c4b91aa39394bd09212ada2b2345c8bab92b4bd13a584f94645e0c6b22b4725e95a2a18eea938788a94684a1e97a57475dd2311697aa68fd5e6735)))) (br 104 (k 2 2 0x25cb9) (k 6 15 0xee27a8c52a4e7f14a3ca5c9f093a732f58d4b44ca346db225eae46d278f97ab914645d1b4ba4e4e93e5747d434935ca5428cfe4fa1e4997aad))))))))))))
(br 141
(br 97
(br 94
(k 7 12 0x3148f1476125e668b95186a62d34849278a9245498a26c98b4d1e5d05c902a34bccda68932d88a670ce69976668d9519527108f48ab28488d4497254ab42c5931664925f0f96a12136539661d1670f9ea2a99)
(br 108
(k 6 10 0x28c3d8eabea1e51d046ea468a8ea87975213672574b4f52fa6a26272a2a134d48d15aca6426d464793d4bc8f28e8229646d0c5b5464aaf69b57e9aa5)
(br 143
(k 7 12 0x15f25a4e51b4d08da6abf8929b7d5c418a81a68a5af851a94ea534a957d1b410a39ca5e62a2a968a34be829924e5057d5c6be4e5154c52d60c96dc4ea4cac4898d12eca7ab6c717f5f5b91a57c9f4d94b296a4d9cb12fe4e5485dadc5aa64ad14d4b9baa3628a3e8c5b946c727cafb2e93d9da729)
(br 150
(k 7 12 0x27a97b2a992c659aac2fc5cd84ad588ca972b14c8cd2c54b71147318ea31556468ab5c683651325289924ea5314ad2c68914ab16e97958ed2287674f4bf918a3b14c759ca45b902287295c91231532245ba2872917497a655a07948902a2b151a66866adc66d0d4b4d)
(br 171 (k 6 13 0x505595349e93d5142b8feb1b2ea1d064e2b7415254d4be461d48d5055953662770a52c567334ee4d054adcee51d4648d325b27a938a7ab7415254d4be4611aa6b4e6293) (br 59 (k 6 10 0x1463f9c4589521f8eb792cd4d0972454a29a996289131c97589522c59b4912e59559156afd054d2348aa66938f04699a62d35594a69381) (br 192 (k 5 9 0x69ac54d294cd314a92e4344912669a694dd94ab349) (br 199 (k 5 6 0x1411318babeb1294a6893a0ab22ac93589415654d4553349) (br 206 (k 5 10 0xdd162549c54d294b333494b142469a344a994ab25c5594a53d24d634912e5196e153292c6925b) (br 45 (k 4 7 0x136b728c1fd6e3d946252b71eca327d2749) (br 38 (k 4 6 0x711754d29a5e4549c4b3536ca93) (k 7 15 0xa938a9ad32cccd166a2a9ac50fe5198e5bd4787ad25d4469c45d22a994e435d672def651a1e63ad34dd5854ca4a5136b125659a65261ec63a8a9928c4c946931194d5c449d05591526eca42ea7249ac4621af415646eca4529ba6299b4d16e53ace93a4c7f49))))))))))))
(br 105
(br 94 (br 150 (k 5 9 0xd95a69a2d259ece5251eca69071584992b6a6524b93369a94dc44f90a4c96ed7) (k 7 15 0x1664b94b12f895dc3291a4b9669fa681b4b932d35915a4b32d6ea3746ed0d49b28b92cc97376ab2926693c54beab2b8a2e554b54fc972ccdd94aa65654d99cf449d1e638ce5689f2c4a32b4b387851d34712b542166bf50d3d28d6f31)) (br 112 (k 7 14 0x94927a09ad11451ace8a5171aad1469d11f5954994a669cdf49cb34b289ca8b6598a128fa676d0972ce724e54ba0a86364b91b37b54d4998a7e5951f526534d1314a527b2b0221e5bcc54d51509ab8cda4d74c0931ab89ca8e89a86ca56c8925d4d4fd69a495b19b3f25d4d4c5262fc98ad5b33d097b48bbd4d674cd274a49ea3f47598b32dc990f6a0ae4d93369a10e9ea97531b25cd36632d) (br 88 (br 148 (k 6 14 0x14b4f42167a36b1a46afa5697d349bb6513137527552aad7a62265bb491672debabe95d5f46d2b6eab2c7c599bb2d) (k 7 12 0x4e49ea648f942aba935f0add68994b53d2e889cb53d3adc4a09429cc5c9695d5b555525574b683952724c8a0e54451746ea7a99b89314e6be8be249e884dc5392b49965682afdf4969534399d6245cd845d2dcadb8b062fcc729eb72b6be15a5faeaa7cc5475053d16942943398bd94a497145e7a5954998856d967359)) (k 6 10 0x2b4c52ec51b3e9eab2b72be8b91766a962fcad2ecc52ceb7a694daca341525aa7e5a2eca92d4ad2cea7946b78f8c52a4b7a48a92d4bb2624b9bab749ca4639765496a254a34f49e947415656e99))))
(br 107
(br 94 (br 76 (k 4 6 0x16e459372d4244d8a727c975496f3d) (k 7 15 0x3742ec97c78b6b190f612528aa63751c24da874d0bb70832dd45c93f61548d44d98a548c5ac898a46a6cb50970a1410a9ba198965d7b215520a33d5752d14d96aba84a15c26297454884a15c2bd98a33686671316c931a49528a943949c425aa92e52950d4a2ee464c5438a9bab7)) (br 66 (k 7 13 0x2dc5d9525ba346c91a9f1765c8dd17d6e9916e4695214645adca926ef6a18ab27a990d15b936a1d3712a50d92a51a4f840972b71765f972a950d4b6510e314a95593215d9cad3658b9654b72a131b2c5c99c4ac4364d146868a353e22e43adcc55893d4cd64468fa2eaa5d045bce531a6939ae8b6a94a12e4b10c645aec9194a98adca4b165ae1) (br 108 (k 6 10 0x629526896a5da3431556549765aa645a976a51521429928ca90a14ca95762ed6a4b47b5c86d48d8ae1) (br 80 (k 6 12 0x8d08d5d96a5c98a388f62ec9b1ed6ee10e11ecb79c88d249713852d38ac45ba9411ea2b849b2dd766394d565096297299) (br 150 (k 6 10 0x14a872c458aac1c562156b1c4ac2584b9a0dc44cd235b949a196162ca54d29a5d98a388c52d4b93d8a50e3315356ee116263972628b72c4b531cee1dcb72c47e99) (br 45 (k 5 7 0x9eac4e114a15251add1a1d462a1d29588bf315c349) (k 7 15 0x53559234e12629eac4990ab58943948a9235c253463cf5321ba5891ab716e58952c5146bf162cd31cee2c4a527a994a4e107f5b8b12a58a5f99a639dc2a38451aac70adc5b9766396299118a54a4248bac4ac29cac4536821e8a246b8462264a95ed433145db84519564d976b729c7e294a0a629ea72b1287293849b49)))))))
(br 99
(br 94 (k 7 14 0x2be5be1c51dc55b05d9e8b7315465b4c58999a1069b49cc52dc9928f12690b734e6ca1adaafa4e628e226c7131546284b95b8c9a4621e0cbb47c6615a8949c671c4b9284c52dc8b650ab26c6ba19462472d4252962a4e5ba7c4c8cda1913336f6af834ab66e94235cf4cd5b90962d4c4b5152ad8ab1) (br 88 (k 7 13 0x42d74ad1163d85f294e21aca32ad0c2244966491428a12055a2d5320f642932b350c43a0ce21c4852647210a56932b350cab2712d47d5a47d72509ab2ae50d6c9cc7d33598a151adc5b57d2b44095b5da0aaa5262a5065a4b652c5) (br 82 (br 148 (k 5 10 0x5d44f712a093eb2d24a197650d6767d832fd4b9396f2d0c651a271f) (k 7 14 0x364b916e51944509b25c9a49396ec5abe8109945e7a519494259a57cad28d7ea5d048b94145d6eafa4fa119a968cda0e5455abe146a5a655fa0e24569422b4a36c843933a745d95a0df41a4895a4b9568e25196e1b33d28cbf52ccda0dc444d4b2fca317e89deca5d7d3628c51a26a5a6ca491c4d94e551c4899fe8628d6715743e933d3356f4d)) (k 7 9 0x11f5245c9a2b70b95ba1c16b2d4fa3e48c8328ccf8d19eab2b7a0a0450a5a6c94618a5acb4913454994aac2e753a6aee47e524f4a3566821e4870f24398c62a531328d3e27d774b4451ed2927a51d055699))))
(br 110 (k 0 0 0x0) (br 108 (k 7 14 0xe64f9128d1274fa642b50e5393ea6a9457d274d98abd04b531448da52a1d5a4b5726282fa1c6f65d774d93e21d975dd1749d1ee112306d1ed15b698aafd349195f3169b6515f3169b594688ba4f3127aa29135b093b39463b8a3aba8f4d27aba90a55e9b237092d0a293cc4939531548c23516ad28d7abf) (br 104 (k 6 13 0x2c49923c9f14759d27a4b1ec091e61d6749e3e27ab12354d296aebf11e8f90a4c93e24c9f14a850b6398ae7b5facc5256691835a2cee11a972d48b498cd8f9232155747d155dadc5b966524eeab) (br 112 (br 95 (k 6 15 0xae97b2909794d34b492e3ca932d48c99a8a2250912d59692a2ab29ea129cacf0a4b4a2a6739a6927296a0a6739ad8a4a732d2673d91b34b9) (k 5 13 0x8490a96ab45152ea1084ab49965d5743a4e8b8ce3352e4f96ec5)) (k 7 13 0xa2c9cb711a27d324b54913297285155b899424a12a57ac505190aa149c792451a548a90f6ada462f92e815b9272dc8faa57112244d354a29284972b757d272a57a1e44f9528110a3da4e1a56e27cea2dd234095654ca4246919494254a128aaf425d55a092394a5a8aac58abf)))))))))
(br 151
(br 107
(br 91
(k 6 13 0x28d5330d4a63d5322cf614330c9f8f0ee32e8d7b54dbb0f4e422d5387a7221aa2aa53994a1643dba2fccc94a6284aec84a5a5da6723)
(br 81
(k 7 14 0xe14c53d5145c93562a629ecfc32eab6cc939faaebdaec58a8aaca729accca68bf2d5c2385622e4c32fe6a1dcbfa08c3988cd9ec3c1bac58790f2edc2a1ca4314bf2e4c387c24ab865224774f67e99c8c265292469bac58a51491d04a4a9ea5ca5521b2bb112a7ae42da46a6afdc30d)
(br 66
(k 6 11 0xbb176991ce7e116bb99c4c4ba970b42429c932fd5658972669a23448b2ad330f0995d88f2feae23e6723)
(br 61
(k 4 7 0x10f52d3f086b7a1ea5a647317e8b)
(br 56
(k 5 8 0x4342d4bd23e7f13424539162fcc33451f0f2a29c8e62ec9f9fa6723)
(br 51 (k 5 9 0x167434abade998bb9fc4d091725f98614e43dcc5cd846196a55cf4d14cc3c426ae9fa6723) (br 46 (k 6 10 0x99a7f292ae21c47aec7316e7e2ee67132cb091c2468c6668935486296a5ca5c7322d330f27eaba6723) (br 41 (k 5 12 0x2aeb785ed768f27e7e99c4d29097ab97699c2d091330f12f23) (br 36 (k 5 9 0x2dea5a7e7316c4d5335162685a1a94aecb4a628b) (br 31 (k 6 13 0x5157639a662691a1294cfc4990d515762da7f5752c4fd5342d77332c2a6885a5c2e52e9330d330f) (br 26 (k 6 14 0xbba5a669fca41b25a8d95d8e6999f8a2aeede4feae9995745c4d0904b98ccda6aea126bd2c4b52ac4b912c32e4d113c8b4cc3c9f90916d3faba6723) (br 156 (k 4 9 0xab8e6b7a7e99c4d094a50d) (k 7 15 0x2671342d091270f4a4a5a7e9994b458e66690b5dd3448dc23195375021cfd454b49fe4c61b276f0c387a8b7b4b82c4b521af6c9a5eae106498d696a5e961625a95624d870f48c5e96b3f3985596a739989aa66a2c4d094a46cc35764a468c3d1699)))))))))))))
(br 109
(br 76 (k 6 13 0x44ab42530b2352eb328c51a9c28e9bc3d3f55d2e998fe4fd331fd4ec518ad912e4ad1fa58fe4251f51aae4dc5991e62a5e1ec318a61a72b9) (br 81 (k 6 10 0x13f2124258a5c89ba8f4b61ca451db761c3174737a58bd314c35ceae1dc5ea9e671f18a6c9870d15a4cd732bcad5e96626e97629724dd870f) (br 66 (k 5 9 0xad15a2bc975994ebd2e4d928e51d572bd4a2bd664b8a94ad2947ca6a8296c355abf12ec5) (br 61 (k 4 10 0x12e12ee123f352a55abf2cc56b3447b0cc5) (br 56 (k 5 11 0x2c4ad0a987a56949338fa12bf15ad921e9495ac30c32ce1e8faf4c5) (k 7 15 0x2f4d930cb92fc29d7a599b26197225d7f610975f9666197266d346697e61ce455d3f4ce26958c586862a8e9b9cc6690c4f22c859666299a97879574ce3ead15729737579471dd37878fe2f5164907fa382f5095cd0f44d5e61d5ceeb38af9b94c314cd4b861a96974fd1e23d3f39a6630cfe2fccd459744a4b9aa70f47d7a1baaf1fc976189709770a6a5493aad5f98a67))))))
(br 95
(br 91 (k 5 13 0x59c9c5b22d3328c1ecab30c9356c972cd9a12eb3688519869762a630f0c530d2e339471f) (br 81 (k 5 11 0x10f4ad094352370aa248cb329d52cd04bc3d1fa6a4659b1489a1ad9) (k 7 15 0x127544a9234cd0bb49d4b43d9ae128eaba4e4bb648795e1ce4ec30b11e4a9599765584593ee124cab156bd6c8ab24c70a959a246c561ab4669866888d334c33155a5d1232b5c25e94a23d5668893a3d866299c54976384932f5b26199a24d0f334c317aa69c24bb651e711165795351d4b4ba4e12ec514acd13349c9f7095649b655a7b0f28495212e5d93ee12ac932f5b2668e11124bb651e85)))
(br 91
(k 6 12 0x968b568c8d6956c2fd3434646e12f46292a5694ecd2953116f52539949395261a91a5a595455644bc2c4cae3232930993896c8eae10ca31ba66cb45b13294a4caf878d193e95abca32ee3ec3)
(br 97
(br 81 (k 6 11 0x29c4b94ebb1438686eca6163152b2e48f1dca74de3f4b05dcb5314e6268487759e3f570af6e92a6297218d4f0f) (br 86 (k 5 9 0x4b53961ca719b270cd578ff5715e66d2c5797b0f14ebb) (br 61 (k 5 13 0x89d5c86d2c162dd539064492a5c9a2bb96647c3c5991e91a1f27) (br 56 (k 6 13 0x19b0f14f4b1296894e6cc9cbb21e2749f2d4b12f5ba6c90f4a87343d6625d0f1fd8a5d8d9224b32954e99) (br 51 (k 5 12 0x9921eab8fe2f4b50bc5b2764e23d5edd33455d4b2bd0d5151343d32d11b2b910f1e5134b8fec5) (br 46 (k 5 9 0x42c8f4344b91f5710d4bd2c29c7f64dba3169abb8b92cccd3451f0f11ebb) (k 7 13 0x18c668b3938e65a55ba597761296879774d2965da4f390a2a1297ab83449e3ca5d51a58c527aa8acf0b149ac94a94c364e1fcaf08f225ba6297268a5c2bc932f5ba5998aa78789729d7699047d6d3111f234364e24e8fab8afa597753468a3e1e5d924166af2385c9664f1e4b14b92752c59abcee44d0b52c2bd2f0f0fea592e578e7272ed1e53)))))))
(br 104 (k 6 11 0x8324c8fa64ab89993a6e490994bace9ba4e531b28f9744c9c2670d92c532265c27112b4a51347d3285099c7caf70956ad) (br 98 (k 6 11 0x2852e991336124652c834bd3d2b13f55d2e1bace9394cb092e3699c5852b4c9265e9c428c6d328a9b0a9e95a144b8da599294257aad) (br 102 (k 6 12 0x2cc8921c49c46a8487709265e9568f2545e90e5594aa72e4528409a489565097084252ee12ac8758a4ead) (br 92 (k 4 6 0x28c8f1468124c9f15a42a4ea5) (br 83 (k 5 15 0x14b3328c11a4395a3312ca52ae7ea9917134ad0912d4adc24fc3527) (k 6 13 0x9f25d2712ea31094346b43a4e49c4621d3749cfe2852e22684a1a8fa1d271787f49ca6ad26e4b90e93a3c95)))))))))))
(br 91
(br 161
(br 107 (k 5 12 0x5653d98a6a55cbd99c550942c2b6afaeb312653587a72083498febdcc53769c5d2922a9ca5b23) (br 105 (k 6 12 0x26a526669897b151327097aa0c9c99a4f290fe359394f5155154d9a88ada45cd757b55d514e54598a5245435b764f17) (k 7 13 0x29296c9c4992f7b5bd631a26eb3e49ccdc9ade45c6b336f645d0bb1abc4ad31578cd4ad274993d96c3c629ba57a8c49d755293294929c192922a99ac84aabc94cb43592a41a867a25ab93744ca8494b15464b41dda2568f248a959a2bc4c92e42a92d112e8ab14ad0d652a85622164f8ae4ea8c6b3357ac7)))
(br 156
(br 107 (k 4 7 0x115425292771742c9e976abc8c86a5333) (br 105 (k 7 14 0x133535313124d6ba5682aac4a3335ba19adda6929534b196949e7767147753d87f31ca31463f9552e98c7c3363e99a5a266b325e4f0b26693a62a6c34a691f0a56116266ab37b5ac8fced536e8e126f592354d98c5c9da5a4c91a4b5624edab5348db293b9aab315) (br 95 (k 5 12 0x812e4e151a8a2d8ce45945938e149d5999b3456666d1) (br 97 (k 6 15 0xbb2bc58ace9eab2c728c16a4991e41ac55e3393a4b83fa55592758e2654628cc73c84a962af1e4c768b74282a5688ad4091731d0b28d622c481aca9acd) (k 7 14 0x589c2ad09996a9556cab919352662ad14c4a1115b3a7a668b2cf4cd0cd4b6824f9629aaca21d38509a258a7a66c8c8fd8c632cc762468ba66b92cccd374a12528b942b15188fd6d5727b6309b5853daba8d3354e162475726b8159457ca6b2c7)))))
(br 176
(k 7 14 0xc9b0abbab65d5ed6524ea7a670d4249ac3c69caee450d53e665056596a1e58d9d56e4f1526ab2985456e229ebdaa7413855f595353f9416168aadc7c8aaaa93aa2a2a7ab4a768fc5c384dd1ae5da9484a2e8aaf494e454643d094351517294e45675f915ac9174a67a564b947d154259b4d)
(br 181
(k 7 15 0x9ea82a2a1b2754d4f4ed0f4b42f47b2957756e4e87a9f0b0995c4e11c327a0a76a4a622776760d0b2fe5b2328a9da471714196a629b86399a5fd053784859d05315464f1f2469da629492b45ccd87a8a334bdd9cd32fd0f96a7a4f53b47cb3cb62b4d)
(br 186
(br 171 (k 7 15 0x4d4aaddd8556c2bab2d05274cc6bcd613234c45753599a62505274cd3184c7c98c3453553998a4ccd4fa094135e7a989412f55943565938accd49aabb4949ca4af2b3aaaa7d064615ec32f4d79bc549aab29ea6284a1b4517356e4ea7aa70f26293a6a9e93587a8b17) (k 6 10 0x8fca55942d0d252505454c63e86ccca2a6e9aa7a98a1a4ce53092664b8b2b1cbf336568bc3c9ba3e624ad5766715))
(br 191
(br 166 (k 6 13 0x11748d1512e6989ba932d42c85a6f2947d2312e5dcad47830e196a8a8ab125ca9284b3494a169193b516128ad6434cc756945689174a57e4b65767) (k 7 15 0xa7e2485212ad264a9a2e43d17c88852b776bf127a0a76a8a5aa4a8a2b776cd19d54549624ad264a5b89314b5c2b2a8a35d73292ad9aeb12aaada92bf9ae0c1ae9dc5509515a25155a34d7f6729248e629ba8b59))
(br 196 (br 171 (k 7 15 0xbf9aa4e99a77234c45366693c349989ecd565505714ecbd93c2c998b2c36472d2829e89ae45a743666a984cd056553583565494b535918c535e77151592fe4f0f282a7a6a322d3344c55f99a4b5334252717eadcd7064b54f4254949c93cd6cf1f2621776756d6d555274f53b4c62a4c61f17) (k 6 12 0x8fa67414f50d4c5294ad170bf95a5266c3c99a82c0aca4ce768ba6a4d63f15069a671f43d15518b3b2299c7d154a97e5259b2d)) (br 201 (br 166 (k 6 11 0x1dc9da6cb29874f4ac99a4684a2b5926a8aa6e23f294de8a4de5a95d9cb4b7234ef28492b5dcc3acacebf2468ba1e45e8a2ca2a45572ac9334550f84b344ac9987a2a84a533d) (k 7 14 0x1675cb3259ed284d04bd26284b8484cd42ce2a8bd649aab225aa897b7159484cd5592e93556459b84bd24e74b3a7ace8b227b41548a9cc983335674f61238567506f2711674f595a0acabe93150545ac85cd65b9665092a66a565092a51a424b9528d3314d1294bb7097aad1354352d455622ab4151535b3a7a4cd23456b299)) (br 206 (k 6 11 0x1315256371262a2a7b65162a49095257e4272242549b3a7b35117699766bb8487a2f592d29493b58d734ac95a468aaff06253094b515b3933426b2455094a67a4f549565092e59b4d) (br 166 (k 7 15 0x18b5d214639a6972ec4faca61c544ce3e8aa1a87a7695a4626b1522ba95a529c890f22b33d6afc9890f94a469993343d3b8493b8ad64ab976b78bb515374d5298488fa776f2ee5a48d2d45d3b4de2b672463865a1e4d18aa92455672f572ac9494ed3742c9bc7d0f84b345661e8a932a4a1243e533d) (k 7 14 0x2c42f63e87a2a84afca09c25eb348aaf296ad2a4d9ca4cf498aa29e8656e68723f5f4ecb4c5e825e9414c549708d13069ed25992e5099a859c5517aca149688acd4e12c70628286c9d451666ecb515b39174d4e19e86ec9d3348d15aca646396545484d053559d6228a70d9d2a23e9da1a87a2ed33157e295094554566931516b256d154cd315a5174b67aad)))))))))))
(br 86
(br 161
(br 109 (k 7 12 0x1354ec4cd365a55d2d99c4c4b54589a669d97a9fca44bcac4fe6aa0a7255e76575694e54d5066e4ee6264c5ea2ccd99c54bd94531d2b4a6c651696ab9319c863924a13367f170a6cb5398985eb1c8b2bc97948a723caf25e570b) (br 97 (br 102 (k 4 7 0x2bd2d282bc8f284d355925ab1) (k 7 15 0x22ed331c9892d49e462f62a24cbd449ba1fd272bf7e490b494b2d4e55789a5655cbd8ba162f55784884dbd57919174364f67246ab8898f74d435232965a5957355d2d42e8a93df42649396aae44ca357869226532ad7b0f)) (br 87 (k 5 6 0x19ae111789946b8af494a2e28c7b528a348d0b5e84f1ed32c7) (br 85 (k 5 8 0x26466ac458a536513d99906628a14ccb485a2651962bd24e1767a3589b4a9658994642d7ad9) (k 7 14 0x2c4992848d314adae2bd33444ca35c57a2c4a3628dd5aa7c43ca344d715e9a25a99a8f1334c52d4a5627f04ce5b4d22691a4e84dc46c9431719b5f52896a965225c255b250a7d3210f5ce2e94a14314838babe4ca8422e52bca564ccb56244ca320d532c42c66a98a529ee744d87142d46691314a62691a1293dc454d164199f4bd6d7ac70a5429b25c57aa7)))))
(br 171
(br 166 (br 112 (k 5 11 0x2732d4f53116996a8a506729ac7c96a669ec2d094350f2ce89946669533157f23) (k 7 15 0x915f98a8d10f699368598a4e422673314b5154250f468819ab0c4b58e6297231c44c92af13557d9d0f61a64123b6abe9b59c8fc2c8bcd58e42d9a31d7259ccd43d8652ca34f51330ccd5d97ea52669fa129e8a18a852dc5315a65abd)) (k 7 13 0x34ca336cc72fe2e34cbf9d8c7334bf3750eb118e2e5b69926a3197d59d32c322a49d0b234bf36eca5b52d5f4dd9aa945759a5f94b4f48fafc9b28c439465f94ab92bdb225a99c4d1f4251769899c7db6e1))
(br 176
(br 156 (k 6 12 0x115224619b68d16940ca44b4af639866e99a688896ca944b49fd9e6acaafaa08d9aca769922a56d69454cd8f8a53365a9dac4698494b4a9669b22957e335b6e1) (k 7 14 0xa325c89a3e8ba2abd2cc5eae4cd12d1471f6c9a266aec1599aabe8d6c8b921286b65c2364796299abf11a4f9322530945448cb57a17ab2ca51f0b95a49989a1ea2cb5c2d3057a126ca3f0b216a9cd44b972849b29b5292d4a53e216d955896b6489c7c245b65290eaf4c91f45d154257ac714b9ba564ae16668cd8aa8a296af8790f45612c3))
(br 181
(br 166 (br 93 (k 4 8 0x1394b50d48d09454b1a2a96a96b3c7caf9a717) (br 105 (k 6 15 0x2972d9ba8e59d4f9fca453e5a5a55d335459baa69fa829dc3c5ec250d33b1525286a13312524c97b17) (k 6 15 0x51aa6bd2cccd31423e57942a52048fa52db0f659a64bd8585ca94992f6da2f58a246a52acbdafb1c47e9625a5ec2c9b6392d87b0c8798ebf))) (k 5 8 0x49d0b1a6b113255abe9dd044ed324ed635910bb2b0249d2342e5a8fa772917e599a26d9a6e1))
(br 186
(br 156 (k 7 12 0x38436d32529c2af06da2aa130cd15291756d3149d0b709354ad2949d2358d9431cb93454a2ed322cd235888f619452d6161334567c69da5331fcde295471f07b6397647d0b1772370869284d10a2b936d4ad9) (k 7 15 0x8faca5cb0cab0b48a2d91b2790f284a858e31cab5c99a116be8a2d9284cd5d9865fa941a5856e6e6c08c52ed424ce3e0f633b0ac72bcd134c52aec8f6ca644fe6a84a62246521a662a862abd0655a56550652989455bd4b58d338fa46e1))
(br 191
(br 166 (k 7 14 0x10f22abd4e44d5b2af9c2565291e58abf0bf6dae470a16cd19ab3344349424c8f252d596c97e68884b84c566aec62a1e4e99a57976c317e226bd30c3719c99a7e6e47e8e4550d4ba2ed3156949866d91f364af1b6a14c91345d1f4c489cb5094557a6b479644471543356795ab686a270b22e8fa9e5196989a6d4ac7) (k 6 13 0x91b8451a9470afcb514a4fae47094a58b3455b44dd0b37093258b4c45d7e66b6c5595b26d0b49d4a5f5295653249cd342d62c723e499292655ec3))
(br 196
(br 156 (k 7 14 0x1767f2ca5790b8fb1c2958e709a6469765fb6470ad533052b64bf33576698d94cccd6d8992164da944da16ab6392d595862fccd374d336c52956c730f7667099b84992c5a617ea5204ab264b13358e2c6a9b1ccd4cdb631d692d4cd619ec5f99a6e9a66d8b561a3c5a8d321d66559b22aca55f90b18cd326d8e5d88f9b67724c95abd86a3) (br 81 (k 5 9 0x14a70ae57956470a2491a162bd2d87a7e99ca45e94a70b648fa6309) (br 71 (k 5 12 0x4baf4b31c2bf0bd2e4bfa38cec392ed3344bb17687b0ccd) (br 61 (k 5 10 0x266bf1c2d309b528db5654b4f44f25532c719ac318a6e99a599a225d176998e43d8793) (k 7 14 0xc53348b2cc932acc32fc5593e315064d9163fb1c4f936458ff870c526c7f6397e8718e87a5c8aa7f1712e618c35394b43d3fb38af2f4d95951f63a2e314cd14a4c93e5eb1cd319a5c93e46b6c89a46bf25a91a2a84b0f4e21eafa7eebb6ec72de89a7ea725c89a5a6cb037745c639a62e4cd6d9235f8cd61e9f9e25b6921f4b24715424639b73f4cf7667)))))
(br 201
(br 166 (br 71 (k 5 7 0x2f4b317abb334578fe5d99ac311aaf986669c2bf0473366e4dccec392ed3) (br 81 (k 5 10 0xbd314cd2acb312e8bafc52b1c63aeca72168f94fb1a4647e6ec3) (br 61 (k 6 13 0x134796c98abf2e4dd334b3344335c245c976db4c4c826db23499a429e4972fd4a55b1c36d5e3f98e8799ac3) (br 31 (k 5 10 0x364bd314cd1565eb1c45afcd32a659e16db18ec30ee22c9b14a7f638bf438d34ba6e53) (br 21 (k 6 12 0xaf45c2ad0e279b68999ac713ed30813853ea094abf2ec3fb0c669133358e4f95e3355344db644d235f89f6998667) (br 11 (k 6 11 0x13e2bd362acee3fb1c931a65d9263fc5c578fe8709f69a5c6190f371135590619ae1294bd5d8c52e4cd6d862a7cbd698d35f92d54d3748d8667) (k 7 14 0xa5b0c599564f88b4d91f2bd062acc33b8fec713e4d9163fe1c47cbb6998a30ca53fc5c6289b1fd8e2957e8718e4f9565995e5f8bd265a6971561a6776190f371b26694a5e8bb20cab10b43af58e2f4c52e4cd6d89f2f5a63848d3145eb4d7e26eaf2f491cb58667))))))) (k 7 12 0x8d26d0b49c6391e51ac4b69528592d69abe93d049da7ea5abea993f42430edaa9ac6a0c569e47d1549c93a97796455dadcd4469b6618d94ed3224f654ed63591b65d986b28899b7452babed0485d2e3e96a77292168f92d668cd5f9666893f4c493acda645d1f42db6e1))
(br 81
(br 206 (k 6 13 0xd342c6995285ca4a51868fa573521684a46e10d33157a52956708db468d331cf6314e1b28d32bcbd2e4dd36cc73153e2e45eb1cb31c25eb4cbb858a514a511748d10bb399a812f5874d) (br 211 (k 6 11 0x1415f5591b685ca485a946ea5691cd46db846c97e57966669ba2f4ab26cc56390b24c9f33489b85a642c9f235b623e5e95f0b139948ba4697ad317b6d315874d) (k 7 13 0x61a345598646ca431e524395613ed39dac43766a85a945f95e599a66db844a68e9aa7e58e824d541a794138535a2ec434d865598a2acc35b434cdb949c47f26c559bb35408b3374ab1125598a4895ebf2123c922c32ed1a12329565090d248afad91864fa16b92857a0d96397a66966335865dc2c9b139b3ae2b6cd54a2fd79564cd36442e5ad336dc34d)))
(br 71 (br 206 (k 6 10 0x1231b22c6ca5f77e491a68b28458b344557a226bd698d3598e134d7e688d33457634c7f2ed0f6199b4d) (k 7 13 0xbec7cd94b457a2c5da8458ab2cd14b60e3e968bf458bf1a6d92272d878bf2ed4266d348fa5a2ed164acd94b61e2ed4266f144cd7a25da6599a2384d35f97634d0f618d36683857654b34dd36c93b4c69a4e66b0e73bb28e384b16fc99248d92bd162ed42668c308d5e96661b6c69afc69b369bb119a6e9b649ccd699273358634cb334469afcbb17d698fe5da1ec33369ba7)) (br 211 (br 41 (k 6 11 0x4fb1c85b6c87afcc32ce699135f8b34cdb661ce4699b65f9861324f97ac734c2953e8591adb0d38fa1a87a2691afcada46c3a685fa7c2fcd39cd945dc2c5794d48e5a5eb0f3a67) (br 31 (k 6 9 0x8d5050b30c6299a2f58e5f9a619b0b6d896df56743ccd61d346990b6d8cd618b3b1c93afcd330e727b) (br 21 (k 6 9 0x6da350b5049f30c2d57e48d33639867b069c3d7e294996391f618cd22666b1c66b0689b6c91afc6d97a1e53e66b4c5789a5eb0ccf4d) (br 11 (k 6 9 0xb3afa66b1c63a1ebf30c89906698c72e4cd6d90b5048d5d93b4ad8344d235f9673350f6199c639a66d97e61866962d316abf19ac730cf739) (k 7 12 0x34c23f0b5b53526d4a4cb1ca58d387afca5a1ec30cd2c5a6558b55f86c95e8b1a7673358e49ccd61ce46698e699b65f92d61870b4452b342bd4a21d324f86b5eb1c5eb4c3d8d3314cd8593e46b6c1a74b60e3e9da5689a46bf25a4b6fa4b6ce2be1e66b0e9a67))))) (k 7 12 0x17ee117e8d264b32944cd7e5c98a66b6cab1b626d4a47d32c721e66b0c23493264b16995647d673358e4cdb649ccd61ce4699336d9673358e49ccd6187093e52afcab09b5291f4cb1c52eceb7a1e66b0e9b9d))))))))))))
(br 156
(br 71
(k 7 15 0x117589725a99ad72ccaf1c25593ebf1765797ed9374136a56c9ba2059ac319a589666b91747caf55d86db1864f9c2d31a25796613ebb6c9ba2a32752cbb25c7517d8616ac3385a634c8b284ab2e5b699)
(br 66
(br 81 (k 7 15 0xcd172549ba4fb4c0892790245b4d725594eb10b12247727da6b316153d72d7015c974dae4dd2bcd7528a54c894b4d351295994253c2d624f956c70e12c4ab6b98e4faec35ccd529564b52b4a523425c2bf) (k 6 15 0x4f95257b44a5284b929cab2cc5ca1a4365a8bb5cdd36c4b5725389d535295054a42d564f93558b1c6b9b6699a2d9))
(br 61
(br 76 (br 107 (k 3 3 0x45c63c8d29) (k 6 15 0x2bc970951e4872bd4a564af5a962c72849695eb90fe1e58ed109526d866896ad938427d665a9721dc970faaf618b370b4c4d9c25295212ea727ca92bdb2699425990d27572db)) (k 6 10 0x27c34ac458ad466ae4d92ac5c8b166b5c45d097093e55afc35d6252a6a334a5a68af94956c30893654a6e8d335d72668d72ad62c7))
(br 56
(k 7 15 0x2ed8127e91cb496c7d3b18e6e9b26b89b44d4b619b73516661967589b6bad042bd86538a12957659d345395e5a966699b6e12161af174ed62162d32cc58b1cbb30cbfa08a72bca9364db374b32d4bf30e6a1363766a85a94539765fb6452b34a1a68c32cca736cd714a58b1cbb2fe5245c9acb5294ad2342469c2dc2a3)
(br 51
(k 7 14 0x2846193e6dd042a5864f9b7351864693a5a9bb291865a95e26ad72549b5d99a638cd5fa16a52128599a579b66997ee10a12a4b5294e12528bb5d765c9ba4a54115e51a7c8593ea0aad8e374b52a497384b9698a9a16c734ca96d9271ba8aa82a6cb4899b6d911229497539a2af25693d258699)
(br 46
(k 7 15 0x4b4d94eca296a47c695258e2d5b24b53b364577f16a384b56c8c749e3ea4a776b1b26d89717c4b9dd865053536cb1564d9639236bd5c699865a973430632a4e16b8b16686bae4dd5586da62b927da634ca72ad6a1b2992948d2c44b93eb926c8bb5c8fa2eb7a9d8609f8fb4d6614ed916294a6a70936d72cccd5d847d724a94f0b34c529ba9b6385acd5292aca511aa0b857ea3)
(br 41 (br 81 (k 7 14 0x3f8c670b5ccd2acaf162a69c2262b1264e15c93ed3098ac499385a655ad424c776b92a5c87f4d95ec304bac49927ce169acc6192945d336b93ebb142598a1254b3858c327c599ae32ac5a612ea54db1c5594a4b5292cd23425c2bf) (br 109 (k 3 6 0x15e58b1cd330cb3) (k 6 15 0x2bd4b25c1369521d4a4e9595a962c70b19695eb918ed1384578d65a90ed90952c58e70986255b2bb1665a86b25d6204f1ad5e41962dd0d957d351525c9b2e58670b4c89a16848c74ce468ba52d7))) (br 81 (br 97 (k 6 9 0x45d2342c91932559bb4122a98d648fa462adbb3508d255b21029b2fd4a4d486a0449a65722059b4d14385a463763e4995f29) (br 99 (k 5 10 0x16517e9f09597d724a96653c2c2e4d719562d302e5163e96cdd1e4a0afd4a295329b) (br 109 (k 4 8 0x43ae4d921ad70b120682aca9a529c2cd) (k 7 15 0xa514a4c95670ae44d9325cac4969423bad42c5ae4a94e5cb3409a3e91aa527d762ed56538bb5ab64dd2ccaf2525293645d2d4a52b48d09708e166afc0d24eaccacb346ea62b55893329b2d4a494a670b425c2d3)))) (k 7 15 0xd336cc329c69b5c85962c70bb619ae6d94142d272c5295658e42517455a635d2734c9396294ab2c7018d927aa5a269396294ab2c317259b6cd71668ab4c2f6b1356394d4f4b156458a97356190b50535528c32e4b36d8db709134250d6b8dd294d931cdb0fe57b0c89a129aa46d715d5c8aa46aba96939592c44a8f34125b29639236b89aab294b1cb96d9174f52d4a52756d09455a743)))))))))
(br 109 (br 133 (k 5 8 0x28a99ade384bd9fcac638ee5389e54a6e4dd2f29) (br 132 (k 4 7 0x15e9dca45054d2f6669da6315) (k 6 15 0x605799aacab5ab213f2d9d8a751e6e2c4a6d05592f666566631551499cad2918a0d7538ff35555515153d4c453cde7e5042e913354f53b4c62b17))) (br 105 (k 6 13 0x4a486a26b8a764fd099493f8bac44b91761a3445d629322a6e91543d0945d2961a645a90d2653543d1744d1562a7c45d7266b8484a664fd314f62e94929426e2bd) (br 107 (k 6 14 0x141b399a9e86698662d353b4f6272d4c455acaacb06a6a771514b142a6c3e6aa2a829ea7698c5c96a928ba772925287c242e4b53367e4fc772249bbd8aec198f23) (k 7 15 0x17a4eadea72e443e9ab4855e2e89cd5378aa46c5137a5844cb5314ae1e4dec6abb7491b342bcd95c9ba1234cb64b93358630c4a52b48c638589922c9120cb94f986531364186b48c9d5091548d8a690dd96a6294a1242647715e86192e3ca6c9506f42a2a4bae54a42c48d152991534ae2c509762a0c89095b14b6b1a164eae4b8906a758848e16a1254831329497a58b1556c7))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, false), (131, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
    ClosedState 115 238 (0x10000a0048000000000000000000000000000, 0x440001ffa0000000000000000000000000000) ∧
    ClosedState 115 238 (0xa0040000000000000000000000000000, 0x540151ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 94
(br 98
(k 7 14 0x33591593c97956532949544a6aa9a9494de7a91051cfd132ed3220e369544c89241244f21049144a842147d4b93e488531944fa252b418d6142972bda66d86b104971952b41c21d624fa5f7351ae448902588915648124a0e2ec6da14914487110559225793c883a8cdb5cb8421692b6ac2508286b6b2db66a264890f329594a19e991194a1a2c241129f20ea72857657922699b66d57362546c9)
(br 92
(k 7 14 0x959665352d448eb2915a83859c9cd34496f1f4eb1526a239c26992712e57b4ce1ac84a3855196adeb12929d9552b5675ccaa96756ae791247795b4a6cad0729b4996896a930722a6b2aa96a2aa4a2422515b09d4fa2acdb1ae639b66b29a8aaf2752c6df0b)
(br 86
(k 7 12 0x2dc8d42c9ea2a9321646a249ea6e4a4912a9a967579ac8556a5895a559b693d5bcd298ac4bc929938d2988a724d69b696d1a616c10b4cf5552357944ab217589a17555e652e117658832a7f3d85a5309)
(br 80
(br 152 (k 4 5 0x34c551a69ad34c11153ca9271) (br 158 (k 6 13 0x72492654d1265884f963712777d4c8b1324991a884a4e9ad313234a133529a5cc3f2ca6b69c9c4d53284a9229cb1c4893525095be9a551764994eb711b5a589127354c8923ca9271) (br 182 (k 4 9 0xbb1d4a72c2cab124cae2a6a6b0b292b1) (br 188 (k 5 9 0x1d444a12a48d4b2aa28aa8ab7ab29a934a2a6a65) (br 200 (k 5 9 0x2a2bb1d4a72241c6cab8afa96a9a9ac2ca4a6b15) (br 206 (k 5 11 0x69aec4d54475224a7071b2afab8949a6c2cb145535) (k 7 15 0x30575455051c5350c11c6ca30aa23a94e176d329d122e289544c12932d292712653585882d262a7d038d952d2c2b4982b89330b4d5153e9623514d4b53585a665899422a968d44ccd6c2c4aea25a8ac2cb760899524e3b514d4d61658a2ba9)))))))
(br 152 (k 5 6 0x29d1534c709a689292349c2489c434d12224c132a12d7) (br 107 (k 4 9 0x53b84994546092d14ea6cf5795548170a2471) (br 68 (br 64 (k 0 0 0x0) (k 6 15 0xbb454852c5094f422ba94af12da96b5367a455514f59db992e8da0aa710b2354f9120a8aa5a9ede4609621630b1c48d53d8444c832cc7e4ba36828d755)) (k 2 2 0x29d15))))))))
(br 150
(br 96 (k 7 14 0xa4973512a37912a5c9d4b49c2a8973651c28925e20a97d4489b8666a729220abcab351525124a89b334e156ac4228ea5651aa6949a0949588b1236f2564b9b2b1444d723ea1a6d9621729f2c58ac494a2cec4a5f0d5250f46dc224d235bca44ee6659aa6d28992e549b69292e4cd5b4b162aa3010a6a53494ae6643549a994941d2641d3f2b52b9185653e992b4b115aa5292e127691ca6270b) (br 112 (k 7 14 0x1292b4991494ae1694ae45691b5cac4b52dc6c58929e9ea64ad6152e28cbb2bcb74ae462b416d3256c4d1b599574bd359f94f2ce5ba1f554ad49a6b145d96a5895a94a7a292b3ae616d30ad4fcb35358a31572db15a11b9ea271227a89b48b15448d3490dac8c553692cd) (br 128 (br 102 (k 4 8 0x14aa6a0a46a92a8a24b9) (br 98 (k 4 6 0x991354cacd693024c91aa2d3494ad25ca92b1) (br 109 (k 4 6 0x5244a4b18594d9aaa2c7) (k 6 15 0x29b0b29b3554454d4a98adca696282a521895295b4d5c4b14a616b69575366aa8b1caf2345256d5a4694c56215ab126572d3)))) (br 92 (k 7 13 0x34e0e898b0c1d0f4c6a2b109b58a9a5594a891362655169aec9da9a5454dca955536e2526829a93f41d234d541588a0ad3651d579224b152c2c2669fa7691b1e169a976578b1264af2dda66dca427e6a29a9f949b6166868621e8fa9f4c97150453ec242933352c29dd9562c5) (k 7 13 0x568baa8ac45894a5697685a1a9e9a42c58e6ba7a0eaacad2b11f58a791a666ab22c4bb1e60aa698b4918eac8d25658b2909eb350b35cb52ec98b1cac99ac5589291630b528b1294b32d556892b24f52a14916d65810ea55282cd6286956885d8466d250d35a468eaa0a6aa6b14a4d445c53ba0cf54299)))))
(br 87
(br 98 (k 7 13 0x5d3366ab924d092242d581868fa56a7b295242ca52849128d09ea259a26e892e60e214892445bab4b2a3612224911d44895b41292a099422549a8929b38ea8d86b8483a262e83a8929122424a861a0daa12d44f93685b68c48fc8994f732c22e90a814696d244fa215891747d9eb242d4c9236da594c14545a234c15549a2e8a728c932cb6d454499733566a521c44921561095848aa5d3367ab1) (br 100 (k 7 12 0x2dc9b23542bb1134da241343b16e8344d430b113868fa9eca423542b10b78a86b226162247d214995d962d10d32dc9b8a8fa26d761770726691ae7272de1658ae4304f6a09621cc830819fc4caca8e1626651c35312e5c21365d90695ccc735ce4e10640a25554351aa7) (br 104 (k 7 11 0x4f4cd16a5690e2feb3add272921a5696f0520a9e8fa8695a2165dc8c935ba644cc7324d3248c934ce521549b82aac2de020aa752b61642d262d50b44a94948ab24cb92d61626475214892e576e126680a168a9294d5419e965454a0cf505be91e525134dcba0d7234cc7344c4bb4c2991e932ad9ab1) (br 93 (k 5 11 0x295011672dd5a4db844990eb12e449a26294991cd2344d425c907385665395ac1) (br 105 (k 6 10 0x70c2d15404b72d48093e8a8b2a6a9eb35625ba843aa528091270832b344d17562b91265ca6c2b4cd2e602b3) (k 7 15 0x14e0a232ab616e140423512a12ac448ae26d263a94a26d0b1d4a74a5c226d56c111a2e893a6a85a7aa12170166ac49a9c2136891d4e160acc5391258ad466adc44a025389aac458a02b766ae4217015095a404b124cad28582284e120249b05662c56a49cb330572db))))))
(br 80
(br 100
(br 62 (k 5 8 0xd32343ac2c82d44b2a0b3310b5dcf45d9a6890e61b4a51ec9941a26a7) (k 7 15 0x10b154538aa33c9cb734cc50b726d7644869aeea20a26d62949565918ad34a68b434ecaa298a1775129268c569a3d115b6df431487b2965b68bb3169a29b495f62a8d024983655d8494c498b05398a8ab264b9aca75858a6abe4916e539469962c34588b2d851543616469a6cd16e5398a42cb734c7614e5b98a3d18a6d15653934cd338c52dc85aa26996e62e14a21775f26cc52dedf3d))
(br 88
(br 158 (br 154 (k 4 10 0x1320e99a5689a3894e89a4d01) (k 6 15 0x7145a53916db0ae74942585af97558676315272de476513284eb415ab693966a121445a41d0f5f2033b48cabb2b5b892d29c9391a64da2509b2df454d3348ede26f09524ad264a25d4992b52741)) (br 102 (k 6 10 0x56d6549504a89562170a268b922449628c556d942b6b242452a1cabb2db480aa24064f0518a479a9ac8c5345262884ca4d51566f335) (br 70 (k 5 10 0x15942451404a52025d9a26285244a13650aa52c545d8a249a0305) (k 7 15 0x2729dd9469cd541025712c29c90a75264ab41462a6631cc5809011a689316ca4e489265415649c8f244a82a58aa0aad1392b551b28b44c66a314a5b28ad0ea9c9565653956d946288126c7118b014dd5b35b696554515be8f43a95621c512ac62d654156a0a4d))))
(br 130
(k 6 11 0xb7524db334639ae6089caad9a3ac546696a8929c8d89ca7c99294b76089731cb36d9ae66c0426d4a5596e23446a7c9b2dda22949b2dd82518ab2ddaebb)
(br 82
(br 160 (k 6 9 0x676c4515bc5b95a668991d5822ca8ad35730b0e641966a70754558259a4c4ab128d902568d335c82bb) (br 154 (k 5 11 0xf24c9727f1730b22a3a965b094d5caf3332173d29c265096696a9310963973010f2bb) (br 184 (k 5 10 0x44a72b4ada5cd94711825da6c60adc595769da2ad3) (br 190 (k 5 10 0xb92722ca1244944538ab5da02b48b231cd12ccb52ed1284e242e52a31c49aad9a6d9a45da2a99) (br 196 (k 6 9 0x2ca44ccc2d4939e94929d09b29130b0ab639666b96e5a89960c0405b4d2ac994a856912c6d34f2bb) (br 202 (k 4 10 0x18d4569a368fa4699bb920266a0499) (k 7 14 0x1090d73467a46939225695699a8690b15abb2244b95b1519b01a69a44354d348e4268fa468bb4048956a1a66a046996925c81212ad85915404d23d9095253f51527bba5e990a742e7a173732b4818a8ad10256c2c5526c8d2de020e443692692043695a409e44f4d24f48d1c90266ce57917640c24868fab9b2ee49c8b2bc97231cd336ccd4084696f0129a98c553d27a3a956bb3493d6351540533ad)))))))
(br 76 (br 154 (k 5 7 0x2ccb916a5c98a166ad1b7029f17668adcabb023c91edb) (br 160 (k 5 11 0x10d4f46d2b49e97699906519664994eab115688ad3c85f1b4c15dadcdb) (k 7 15 0x8aad1d4a4b1b0d3356d11ad68eb150f2305761a559515a2101568db81173731a29e98b494f99a22ad1304b928ccd5589f15a5397260ae6a4c2c8d4bdb74d14d4559f468fa66901525154ce1b9528abaada18a68a930d234b6a2680ab4cda6e245350d80880d36669ea2b7d21a202ad15a62cf50d3369b71))) (k 6 12 0xab1b642a726d6357d1f53d0c53695a3ea1a4999a558ad6da04890c5a68ea4383489244882c133485976d1558bb212d15b8c7315b636ccd3166a8d))))))
(br 73
(br 164
(k 7 13 0x2ac70a9c599c23053ed136c25d4ad708d689c24f8c1424b352aec2e8fa4f50a3852a38582254bb29d1ab713e52946d32023856640582cd1a242d0134cc1236da1828d416fa2e8b2a52a08f2d11a2d336e7a09759956d11ac7723c47b5ca724e699a26ba259ab113b4f5c230479346823853d9494d385323353d588e14a49ea66f22aae14a68ac5)
(br 185
(br 132 (k 5 8 0x1665da0ed11625194a5bb4c58932cd36c5047b2350b709b611b6d202ad4f562c5) (br 76 (br 188 (k 4 10 0x105588d35b2550129ca0c348db348994f3d) (br 180 (k 5 11 0x5b49b2fb45612259126aa0a777f1055b9c2136ad589c513182a7) (k 7 15 0x13526ae121a9ed04628b72cc44a0a8ae15516896a3147d6085d33562194b5414b180e249ea82282d296ac6a1f3d40713d910da0a6a9ea3697ac216ae12c486c149ed0713c926a708d130482ac43ea1b01c4ee4314fa4155a66a1a4368359))) (k 7 13 0xd1404c12dabeac4415a24098258856a448126256b044551323d5a66a7ab1406d226a66da53dbc9a46098a52862db48f588c11f4e129ad1314b1436b22830d4f6f27920a688ab2eca77094a4fd4b49d3b4bd314f56289)))
(br 178
(br 132 (k 4 7 0x9e91a66ac4bc9a20e268cf4cd58912c5) (k 7 14 0x183291847110143531609a414b0d4c54d609a662a7a791826999a6296a5594a89095b6889569a64f5ae6d96d0b58a4f44698aa8a24449a59ab10692251a1e60a1a545656522529c8f28d4156e565391e52958931124692254ad103cae33d555312629ef2599449314f43161ace91ac4aea9e9e6f2262689828911249ac898a1b69348ad5f50d27a68d357546e524f42b62683b449ecc672e1))
(br 192
(k 6 11 0xa6c0453602b7a536118a6694e6bacf5b44ca6ac33d4c45596e5d90b588b16293b294b1505359e8cd314890b3689766d98a995e5598a905264a536e0357)
(br 141
(k 0 0 0x0)
(br 199 (k 7 14 0xa6adc80a9ad713f6b94ec3d6cadd9c27f015455b82a9b6144ca6ac33d18331080b4cab2dd9a5a97660810ab285adc9f916ab11ebb6885da7a85add07294ab34d363049eacea9ac5ae34cb56d8aca12b726a8aa7ab136d8b57) (br 206 (k 6 13 0x13553497a9b0109968db4add84b0c4c68ac34f4c494ac33d0455a280add314269a6d89ca12b736e6a829514f446aec5d96b0b708ad5f45d234cd4f56357) (br 213 (k 7 11 0x53461cd768ac35b59c315614056e6bacf4f29b1306be26b6a88ada6ac33d4c45b4c5585019a96d5850182889454c516e6dc069a534a5414e11855f509adacf41869353847b4bcb1989093847b42d3b2c5355067b57) (br 220 (k 6 14 0xd114dadc04bade49aa8a66a9b6114e89ac2a6cf53127a98a024350144c58a03551c33d58466a7b792b689da532344e12c53d9c8a0a6b3d2354d3c858d8531ac858b161357) (br 227 (k 7 14 0xa6d6c5f59ca717f68aeb791a262db4336fe97a9aa7c04bcc4c56a9b3118a3169b3d12e2c5660421dab285b456e51859d6e83b449b2cd76304b16b84a95a31adca528c84aac80acd9a27ab12d452b34b76989b34db64f42c53284912aca145b53d27b7952d32b4912848c4589358b57) (br 171 (br 66 (k 5 9 0x1e4c1314592245061abea7a6688344ed29920286ac298d646898b09) (k 7 15 0x4356d1825ad34809154c91284ab4a6a833d2024aa2640866cd16212ab12042c852c19c90b1ecd10c5bcb044aac458a7b391629e8f769565322c512294c52c4f22dcb33161231169426b6a7a26454adb6af229b4f16313808b32d61a405152c6621629aa8280b449aa82cd36e7a6914a6d8b55453d2edc262a022b36d334a0cf562316124d)) (k 6 12 0x30e6bd6ca759cbade4455a262db44d54da794fb3c04a2aeaa6c4c93ace5b9ae698d759d276898b6118a699014269ab0cf4699af31))))))))))))
(br 66
(br 164
(k 7 15 0x68a82a5325050b1689292c5822e5925358a6d064d34da82e74324992969b8d21694a2a264db27cc962a025d10b4a69b7d252998a58594e29cc5406da8a8c9829f4949855bd015898a315933d162535653859d42484a2b6d628e212284b16028d0a523582848b7708a51e572594afa358b0d11a52a7a8299216f51384c55655f588a541602cd)
(br 157
(k 6 10 0xb919a234c9a6a6ac529e9baea8a87db6b44234c9b28c5a6a0b610a5688a0a536f11385589933d16331066d65094a51a4a6d236cb12dcd73360b01)
(br 185
(k 7 13 0x53a02c12c4c51056889270d6458b32aca245d8b12258b09055d04db408795054a29cc5708cd58ae41f57298a7a6893d62b248aa164354d4f4a2424992948d2c4e13270a29f4152d534bd314f6de325053e9414bd3344eb2312a52648d2c5594160357)
(br 192
(k 6 12 0x10b4f4a699270e1498a7b6f564aca0b0121294992505374d5314a7364a4c92370a4bd414c53db784699255a0c4baa6631cd2344cce2358520b0dac94d565354a48d4160365)
(br 199
(k 7 12 0x12942499324998cd2349ad853120aa0c36cb592c2586ca989a354d13ace6c224c14a6ca849924cd1360d4dace14ada2618329424c9b289faa2a5a8365acdbc44a7a8a98a0a23cb845d21268a9462b2505b29f4a6962828b19a88318c6398aa344ecb01)
(br 206 (k 6 13 0x829939b4f5852629edbc829f55926a82963010e1ac8b144868ab57d43468b847d6553d948c584855ca4e12c5723459365) (br 213 (k 7 15 0x264a52c4e113284ad264944263234ccb31de6ca0a7b6f2269bac286a635922a62a7a7d12f4c69a58a6a2c60b0127e9b8a7e4e5656501a592bbd90b4af8652f665352f4d53dc191518e6698a64a8db3319933989f16e4f9565399c5891b85192829f46494498d6666564c1224caca468c24b95986898a56db50d4f531918e12c48d3262765) (br 220 (k 6 11 0xf359125891a25898aca9c329163091c2204b11490d534f2564cd2b682b929a9e91a66b24a69c25a4c92b4a24bd33585314f6de18acd23470a0b0dcd8c53e9614c6b236cad334b14f60357) (br 227 (k 7 14 0x2c4c51a270d64588b1aca24689825898a305c2caca44a5594d4e12c6aabe852204694356d2534d3c9234a56956467a0ae431546318e63156691c2426d722c4a568a62c929a708996a569424c928851c8cb368c5699b3326251cd8adc8d4b4ccb3cbd314f6de42d3d454c53e84d6db4f4dd1343531ac8c491aa526535565052c60357) (br 171 (k 7 13 0x2474113284d3491946e1132d4ad2849925121256afa2e8c58699a85884c34aaa137d324a39b05199ac2a895559c85d3e8298a7b6f17644a7a8a8c9629f426b6da7a269bac242d15868b198d6484b129aab28291a4f5322cdb620b6d4f56301) (br 59 (k 5 9 0x14a891c28691359162608fa62b2a70ca459c24c9) (br 45 (k 6 13 0x204b1324e11c258982649449b1765b98a4691e4a92e4f94e672aa8299abe8ba505058691b590bb52a0a649f414479529029a96246a0b01) (k 7 13 0x2c4529628915a8691234d64295a25898a305c2caca423563092524a4391a541529c258ae45c98ac9162628d1386b22951227ab131460b859594870b16121c258d557d0a4568ba86a9a79505722e48d1f4d1315923f0975b8f66d87952859a5d622cca2384db37923558694251a28d924142926a68a0a3154d709627914e3c9444f9bcab1593c872248d284a344db244607)))))))))))))
(br 59
(br 164
(k 7 13 0x14618e849c23ca95667f1ac335668916e4058e1cc8b2cd82a714a31d093854f0b1c2acaca26682948a7468a364b14baa2a0ed592b301136da5d56d416fa2e88923cd7344c5668c509b6f335b14067ab1)
(br 141
(k 0 0 0x0)
(br 178
(k 6 15 0xad25562d336cc7334c519a6b96a6398a8909b2549f5896e52b4427cdb2dd6699a46c127a98b845994e62c246898ac9082a136d234cd2ef3d5888122479424c152862ac4c16d9513150b7099357)
(br 185
(k 6 8 0x1792833d27b3126a82d844f54e59f0669eb76b2dea7a7eb3d3499a172f15944d3625c8f698c56d915325461c45296287a4e9fc056757)
(br 192 (k 6 13 0xe1629b66698ed1acc565678313722c8726eb725d6735eb685b4c6b9b66698e64c4d2322a14616cd8c5b78c51dab2414db2960357) (br 199 (k 6 10 0x36e7b26d27202a31ccb3ac2adb4cb39af1348c2c5364591e4b858a5da6314c95184dccca334d6f57) (br 206 (k 6 10 0x67d2b19badcdd2f4fd4b16262a2a85d3c56d6e4b8c542d8e6bdbc6cd6669b0689d9c455323466a829354f559588c54cd3d42dc23149b1f59357) (br 213 (k 6 13 0x4553553453db4a6d84a6b145f56d82a6a59e9b014c4a7aa2a5ac249d674c69b3d11318d363da4641916479a631cc53254614a8318ca32172334d6e1638967c29202ad4c56757) (br 220 (k 6 11 0x536b7014dd2b2eb7928aa6d845d6b6b3a8aa8a96b0a9b3d29b3110d4f54d3258a2547156d13859354149aa960220acd4f56357) (br 227 (k 7 12 0x10131497cc53d18a4d54d809755367a988c4165b53447162af2534a52c4db80a625d54d9e934b694d9ea62344cd36cd730602690d35b85aab4c5325465991316e6392e8336cd3262a316298acc6242c829b70119a9eac4d2294acac4e13249b57) (br 234 (k 6 11 0x1612be6dc04c54c458a8264cf4304d73360262a625067a1522aa28fab699aa69419e9349ea6253602691922de1626aa5264db8097d5b480b353d588e14d5415644d3258b57) (k 7 14 0x29ab6a6ed1584a6b145f56d82ae2a2a529aa9b014c47096264cf46294a6d9c24d53d588c5649345b98280899424c1529c25f44a91b6d14689b353d5899227ab138484a94c926d5cb694d9ea62344db334d7306023250b1b69aa0b01202988c94d5019eac6ae69))))))))))))
(br 52 (br 171 (k 5 8 0xbca63152da98ccd3d27b0b19a6094f5b9b70114d85a7a304b34494d14b3d5d8a536d058096349) (br 178 (k 6 10 0x85912ad5343855a58db53d0fa9eaa2a6cc434d665b97260c043248d2262a9e8c12daa6ae6162948d1734d4f57629479305594a50580852b356349) (br 185 (k 6 8 0x2f25be63154f49396f332f29ec2c529629aa0b010c1859154494d14b3d5d94d334a5416024f56349) (br 192 (k 5 9 0x9ea62359131527b0b4a45b9b66b99a5cc044f5a27099222b4d435726693d4156349) (br 199 (k 5 10 0x40535203054c53d0c180d3464982588c9334c1294b72c5a2304cd2c5ae455855357349) (br 206 (k 6 11 0x2ecb714d94ab270b04953348ab248aae49eada82ac44a5358a9494f616304b9336022b4cd4f5633b) (k 7 14 0x304b929a44a7b15182535730b20ab697245529a68952967abb16e2dcbb5298266c0466afa2e9b14067ab11155e533266ad4c53d3f93d4c4ea535315153d4493d948ab28cb736cd71b6d32e4cd808a0a0aad4d57d1748aa6acd2ea28a033d58cec66ada809019a901a69015366232485dd54d9e8bb5b53d4cd150b72ed4a66983013122ac2cbe8ba6c5019eac693ab))))))) (k 7 11 0x2cab9254d14051514e688d3809154d58a8d22a628ce304c580905324fa454674047d268d11a26294f0146db468864e1559628b93462a988a518a6b9a6b780d344d5724a8b1144655058a2cca5688b2a0ab1112a580b34628b7708a52d5a2314529f592334296eb85585622dc5ab44a736cd7336033d)))))))))
  · exact (br 138
(br 108
(br 156
(br 97
(br 58 (k 5 9 0xb150428d629895f50c7d22582dd1466aa9a3754d60ae4bf182d1) (k 7 14 0x131354a6881518d14c9aa585312c4448ab4da1668b048b98f1b17ed519886a7b5f18317535290ee4ca68ce4793250d0b608bf6a90b2c4bf5191319c8f1629936c899b6c10b9608a258a7a98a8c5cb54bfc993d1a299354c1162a323e5353d6dd8e4f4dd344bf8b8c16b91352e6f93ea8a6b045121ab134531d497c26562288afa86b6b74b960894d55612b29aaf2dda0899305a37d))
(br 107
(k 7 12 0x262549828d4f425572898b94c4815194e548a15d894a54a344d829ea9431cbb27697568a0a6aad428974794145d5f4ee0e26ac734cdd1ba86ae54657d4326d0b60ac42c45897e8d26d5a31c973d88b26c9747854ae4c72fd46ab)
(br 109
(k 7 15 0x162a0a62ad2c2a4a1a98912c11415698254b545053156b4c4c61a94b24838414c4a54d58e2b5aaa729a568b12b5aaa0a529aafc1ab614c5416a5852fc52b04a0c1e5a1832dbe89aac4a53555aa6a1ab9)
(br 105 (k 7 14 0x2a4a32b42346eaca469c45d8390a1c5371a4b926d5a3622aa821d5ba42a1a56ae546b10d11a5622c58e99089ab49b639522b57614647a0f2d1133f91e4bab4a09f572a503f906a48d32d1f4ad53572216a6ab49b638a6a7aa12b4b115aa09635b1311f54258dc57ed527a2e8d54a61ac9) (br 95 (k 6 11 0xc92b22c4c9b6895168d55e4b2b26623ea349691a64a52b8a9a7110d4f5924995641cc1588a14c4c92c4a6b0458dc5aa182d5505290e28d51a6c5895aa911a1636d674af56af244972a49a335) (br 87 (k 5 12 0x42d352347126c58982ab20c7b41c8588d4da8c52932ad15285a6a4790b8395abb) (br 85 (k 5 11 0x15f1430b29268cd4a94f44f4a3528569124aaaa869ba19ac8d22c662c7) (br 83 (k 5 7 0x14638d0c51a344aa2651a6d351324694a4fa6abb) (br 81 (k 6 10 0x1311a450a6244b549f2b456a7a44a9426d4ab915a5c91a9eac49894a588969354d434b15c89f4a8c11c4b156942bb) (br 79 (k 5 8 0x2b4a52e45d10b56a1d3d26a85ac41929b42d2a58a7abb) (k 7 15 0x505310c2a2c8356ac45081c6be2348f25d36506165866aad20e478be4d94aa158aec5885d4353d4c576d1136b38ba899622c576c10a525d5a44d8247926b9142285315055a588b92c53d1161b49958a82ad5db545089b5d9bac9)))))))))))
(br 148
(br 141 (k 7 14 0x49d5a8723c4c8ad3454a58992c712a588d15da7c8b89b1bb353158ea31363b95a2b4655da9c569a2314d163aac18ead588b93157a2b54a64b4c468fa29ac92f58a1f4b12f5722c55a2f4ad989a2bf08d172ab262a52f6862b48f27cbd698dd3466a2ac812f58ad705b9697a133a56e8d1696fa2e4dd346c652cbf254d1a6992c3) (br 96 (k 7 14 0x10d0db2fd2a3897262d24d10714dd4d6949fe253657c4f468a0ab5493745598752ae4d185879174b159cc736c58afe4e62d842f536468b98598a5269b75352a49a21626db0cc9afa5eece3aa8ca7a8f13b0dac6e97a072c329caf344bf0724593f99b5f7e52d2725a5e8d44de96c9a4e4f262692266b97ed1d28d72fc6ea92c715a374ea1f57a3518e93a7e4f21a989a45fb44a655549344bf35e4743) (br 161 (br 76 (k 3 5 0x374a7254a0ab4d1) (k 7 15 0x34a446dd041a5220055ca1b6140881c0a62a0963a50c321ad35c92a628c76e94d234a5315ae0d44093d7e531ba29a5e94ab9316c2c08dd988e42fede6b8b19fc8c5e8bd25d6212eb16898a53956579b61555891a7142d4d638a6b1e462a57ead186699ae5f8d32fd5a8f)) (k 3 4 0x245812c25fd04d1))))
(br 152
(br 106
(br 80 (k 6 12 0x10e3793ead294b127a49e1a2b61386260db50d469133e91328d5abf1462357ea707117d1356d7e528ad58a6e5492d5c992d3) (br 95 (k 5 11 0xad43458ab2b8da4b48f45114328e4469a872d2b660a354111211a58ae36d4f4e2c9) (k 7 14 0x244852a4c1046a9d92609522c48d5d885235a6711824897a7d25a608ca4689f2953d649592f4413248728cc131c5eb6d4e89162529825e8c143d4e17c9b619a68f1364b9464f94e4348bcb57628d864b55ba0ae411a3f93693a1d790ca28b229691a71638639c496cdda634ca75c8289175ca0e699130ee4c58a2d76ad)))
(br 131 (br 160 (k 4 7 0x2ba968bb9ea94db26eb127ac9) (br 172 (k 4 8 0x21c5c95abd09a1a9425e90a2e96d2f582c9) (br 100 (k 4 7 0x3041c5275f975215361770d5097b65) (k 6 15 0xdb1b91b495195ad868ba969174ec87175ad3455a9e92d2b7420a1568ba2859186a5a7115a96a1c45caac42fcbb305628d1a69395f1af430bed349ecabd)))) (br 96 (k 6 12 0x23455a76ad375591b626c6ed0d27acaf449d7bad179ac8ad3755958e5458a946e97a8695d5b457b74bdaca36c906daad3b45e86938ddafd042b562648a532464af5362f4e2326da46e4f71) (k 7 13 0x2f47d14a5e8dd64a6e851922c6b29a92452a6a5eec45f97a5d1939d143610b15c97e1a57a649c45e851af4c91a851ac4c967492324bd26b9d2e84fac435174c93d89eac458a6abd11b591bb413250a27a6eac48d0eab8af46eb24e31b07f49c9b34cca8c2715889b27ca329cab284d72e54a22c9a9c57a1795e97e2f17a68a83370bf5897a1aebd349c686ad))))
(br 164
(br 106 (k 7 13 0x60962549b66998647896b04b15fc3436c9f2f4a7608a248846a5ac15f94a891463fa4e2c5415f8c10fb412c57625ab1505a650586b9026536c1518a789a7a5290e588919272721a96db55f25aadd0d3513b4b6265b70247a357e548acada5525aad9047d25ab9294c7324b12a5a6a1) (br 131 (k 7 14 0x294bd2e4b1162a092729b0b2a55f5097268aec519622948b2f576a72669da7a93a3e5b50b5dabc2c576638b15c857952a12c5416497ad313d4b47126d62a69332850d4f5925eafca0a7e9ea769b9538fb6c589434fd7a9ea762f53d8dabed7) (br 141 (br 97 (k 5 6 0x2c464a825897c6e992a6868cd75250c68cd77e75) (k 7 15 0xbd2e4b1142589a21925e9547d2e4e249d1e1632760aec438a12c58ea311a6497a58a9c5390e5c94a5949f504b163aac535414694d6753d649715e93d2f562bf1325288d375626497ad30c1468c15293d375623057ad7)) (br 96 (br 161 (k 5 13 0xab95e53eecbf35ca6db4d12caa08dba697b274ec2c58e689865fc8ca6cdd2d) (k 7 15 0x1ba38a1ab1324a52f462abe6eabb411466b98635cc3326b2434c52e5b62daac9228d1d57e5ed3464acb9d0db64567173594d923b982a9228d5f9a24b54147c45c8d3f11733abe24a0ab224f5936c4dafd37a698b7f2669da6e8fada62dd46154f535895b4c596a6e8fa776b099d654d4c94a5e96361)) (k 4 8 0x58ccd414fc9acdd3b2832d27f23)))))
(br 176 (br 172 (k 7 14 0x5b686a3d35411172c73f838c189aaaa9a9ea095553e9b2d0a0c1cd593cf496a86a0a7e186992f4b19ec6c55696a196da6a8236cd335d4d9f941156a6ac6ad9a66bcff4653541cc8db2f4b10d350b56e23755ba986ed556dc2ccc534bd2b499a194d1433d5052d8d96d5053d17e53952699625ca85ab35) (k 6 14 0x4f4d13743558e629626197e6da446e8b45f8d59ea96589546b904376668fa6b950bb35cd331d5a2ecc15088768a941b69a29a68ab4c141d1b5288a9a8ab295353a9351fcc156daa37562b9)) (br 180 (k 6 10 0x14329b334ec6aa9b2d1815c67a5c9bb35029572adbc9a246dba535072b4693547d26e6aa942b4d550d667b41) (br 184 (k 6 12 0x4f5474ec69aaf334c97742cbd4b69abac1c5b5359eaea2c6ab1b1ba62942c107d50a1ad52aa4f591375555e4d18394f26a93cf5558d93d554c56069a285ab41) (br 188 (k 7 13 0x11b17aad3549393d8da6b81132569aaa115b36d1a569721bac92f6aa264d52f65ac111a52946ba93d28e9a2849e942689bb1b4c94d2e499294db8384a8eab9285550bac518a50a34314a55ccb430d464a9aedd608c527cdd296518d1b3843b1e7a6da953518e6d9769956847cc196afaa6ae5ab41) (br 160 (k 7 12 0x50a349932410f91568bf59ca5a6b443248daac87639a63049946d86dd0a556abe609328f991314d114f52ae69a17f274cd5983899a3f752fd598dd54d514d53d3b4b52314aa6ab6862ea56c5c9ab0aab1a26998699536362945928591838ad285ab3d) (k 7 12 0x24f3d55412a56c9e7b1b2e53511b175222f55a6ae44c0e849a8d34c992146c7324bf6aa849a93337591284b945c2f55a5c9422e9332d8393d644a12e636142c8cb5850bf50cf5aab10adaa9425c89962863987556e93b49f0ac1))))))))))
(br 104
(br 148
(k 7 14 0xb12ca59442ac6865fadc9912a5fa26c118e5f82c6aa6eab4c1b2965154ef390af58864d9626df1be8997e0b9a6adc52ce489b7cc1b2a4d1b15eb38952fd822c4bfa1a37731418d9be6482ea545c982bf44e9a46d672648737d13368fa162df282649bea6d753a2c48737dbb492d2639ae8997e35cbf9c81f4a563ce532608569bab11f4be9265e53252992a4c4dbf3b)
(br 152
(br 106 (k 6 11 0x10d0b156a1aae994436d23d1865b8ad5897e5105fa147747d3a17e5d4ed65aea1ac90bf2dcdf2a61a2a53a16f395e4a956a841734bae97f4113b2887ab88a950b422b69de251f64a833d) (br 100 (k 6 8 0x505711ba86e241fa86caacb39171b6b1a86abb0710ab88afdc5395063e50c6c5b5625067a18e26df) (br 160 (k 5 9 0x4094b4b1ba2d2696047956a1ab109daea1abf0b0d6cddb491b2b5533d) (k 7 15 0x44cb086ea7ab79c975585be838102a5508f339569614e40ecdd3c8dd1c8b234972ad27234972b4b7cbf0b956a92b0a724295313b28b743507272ad2d26e9beba8ad4362765c4ac437562428b15b86e93a274855cac53d6f8b1839171649326c42ae55a27aad1865b97e791224ee2442ae4894089e9be5b86956da54b35))))
(br 168
(k 7 12 0x5953b2e232507b289941e8231d57a6982324a1505ab2715f3918e618b1264c94e54d5b8c909dabad263ac5be26582176bf4f5ab23058ce42aa64c95bac22de9a127394ee0e19a5fd05825353d6ac7c6ea7a27463b76722de9a16ecd2fcb183855b353d126b16f9ab35)
(br 156
(br 153 (k 7 14 0x649aa9aacb0b35c57982558d35996e4f5be354c12dd7e5953b27b496ba946998e5f9496b8d529abea6ab2c2eda4356dd4904594d51aaadb6a1a9e9ba5514a409322eb6d2b50d4f5aa376827d1925893234c859da9234d3b525260a4812b55e8fae426aab408a4d95714d424a3e9d953415290b23e9dd049bd3532524a116ea1953652d2b2e242deca8ddf48fa774115a40cd562cd) (br 141 (k 6 11 0x2c5892954d354a687f282a69b4c7294cdc0a842d34d4d692851356254d356929326a382b74d58e4f4fe36935cfaf71f) (br 143 (k 6 11 0x61d5c9b2af5f0bbabcd45d9246d1355789ad8d135d9fc16ecd5da977b26a4d8b33056ec72e25bd3b4f5130b166a277b3f8b7102ad16fb11b8bdadc8f41cb669c3b2258ed3) (k 7 15 0x1aa59cb63744b572926fa7e4921659d3d5b8abb2e6bb7d3fa19b4525769f9bf7b0a6a93134f4cd85899354bf305365bb1c37692b28bb34c91a86df143a4decb618652932cd19a569ba40936b152cbf141668baa69ba250cd524a15d9be49ab93b45c9da92cd15a2e9492b481669bab144cfe2874b1494c9aa6fc4c9da9250b34bf19a56ac58f3527e595a63b969578bb22c5bd8d3f1dcdf2be4737))))
(br 176
(k 7 15 0x102cd13d529626aaa49eb1e57a6e8fda44d5274deae1c55bb995b8fa6424d7b27e665352745d35b2a6e2c55e8fae449d1f4cd9ab3a7a132b6b026fcf4dd0d75b986cd0996067a5d9a8cd26541a6aca19a4ca848d9bf690df9eb6a3ed054a19a5caba52d053d4dd1f0754dd9a2e8df6ecd4b68ba6ed95620b93edb46d09a36d34a6d75ab49)
(br 180
(k 7 14 0x14b6357d2fca597ebae149aa3e2b5895d70ab5985d4891e15be47e9acd0df66b7455d81ada3e29f579b88d99381335bb3d17e99a7a9bc34a68df163072dad55366a09966a9a6ecd6863554d576821ba83a866aa9b355ae765359d55d6b9e8abb7d4d41ca6b545b54d44e8eaecce6e5055d17f4d3556b2269eb7d439182fcb1b6a9a6ecd5410c5a95819a935b6cf499a829ec8e364d56516f4d26a9dc1e3f49)
(br 184
(br 164 (br 106 (k 4 8 0x910a11e4fa36db58d302b6ad73d27b4d) (br 96 (k 3 5 0x1334d1f43ed04dd) (br 131 (k 4 6 0xb397f4d1f452a6acd18edd) (k 6 15 0x334dd066a969ed0532529752ea4dadc9e9367118e99589931b5ac648a55b96f18d66add334d0cd44e6a24c515be9a195595356e526c2adecd4f49d5b5622bcb72c54a5b4dd27592df)))) (k 6 14 0x49ae68f93b2859acaa04d519a58ace534d55ad1b9eb6ae0b5286b0a25493a6a8db353dbca64569aabc9ba9eaa4a693d59dbe6aa36c9))
(br 188 (k 7 14 0x2aa1349d1b4c364d349e93aa699a5d29b951d46690e5f99250a9437d93650dd2853252cd4274a964b4a4d7221e8ca50b54529922b71a4e9ba3757d5350d1e6ce2932746d35a58174c95b982529ab4d4357e204991436b532a6e04c0a6adf132a6a6a54ab448b54c88a9356923566ea59e824dbe5d834a17a723f7b53d0d5b841c9d374d586990f22dd322bc6961a042b4152850d4c8993491b54a959b41) (br 192 (k 7 14 0x2aa6eb6a35752c2a1ab92ea254dd56e7ad4a1b8913d437126a932a69276151bbab24a1a0e8da3e26449eeaab1376fa0f3b57cc1a08dde2860a9742324b12972a6544eb0a32b42a0b235d4f56d6a8649ab3d2ea9ea76bf2371326ecda6865284b3e45411322eb766b49) (br 196 (k 7 15 0x4cd5caba1aaaccd1746d3d15541d3dabc9cae95d9ecd4b9a4e9ea2e91a6aaf27a86a2e4f6473b2faa6aaac2a7b1f362334954f68218d2a59a5d2e48fe546e93a9eada4dcd56237507b2866a269e99e9a41ca9123cc92341091274bf3369a58acb55529414fd3d4ed3347c3764e99c1c4e9ba9ec6d92534a0a95656087d0fa48a758d06926d343254b3d5b5ab49) (br 164 (br 154 (k 6 9 0x9e9ba19aa127a58b77621a4d5156b1c88dd4f58d1a75deaecae46837514d35499508d8a65bb6d1ab65) (k 7 13 0x8ddb5916355d06fa37750fad514ac1ae9ba133575ad1b3567a2866fdd4c16695d634dd1145288a6eb06ab411b9335a11a6aa1a46d334895097521d673353da082e9416690f752369bd9c3c922b6cf5134c889a7b1b41c9eadd92323130cab6afd3d6ad342854a2845fb2541839411754aa4689b25be174cd609755ad075883ea758d1423edb4b6d35ab65)) (k 6 9 0x2bc99ced1f15aba9ba86a7aa91326a8cd6099153575554f23555224c91abc91a673b47f32b927a86aaa4ecaf2851f65732534d526752c9))))))))))))
(br 100
(br 148
(br 141 (k 5 13 0x912c512388db492744eae48d11b3113ac5374226622c9726e98abd) (k 7 14 0xaf2f5510e2c696349e76a68a8d35751c4b757855a8d7a29b490dac691b3116edd4285ba14af2f51e5449150533431ba5797a30e2792b4915f0da6b04282b9305316e8dd1dd4f53692286a6a24ba93260e149b579bf5954108953dba4edfc46d0d759d848902c523cdd10e6da249898b4f5eb7c60457a9559868af565556e86eced724285cb3abcb76cb39))
(br 152
(br 160
(br 110 (k 5 9 0x46cc117353eea6a57353eb29eb7cb3146a1a36c314360a7adb) (k 6 15 0x11f08d36d4b5d4ca1e860cec6947c5fa152a10a9529c9b5d2846d2e4ba9aa9d0e2b48a521454eae52a57123465f94f3b2beea0f5aa355433d057c1cb71c4dfc48bf36d4b6083bd2458a85ab0d))
(br 184 (br 110 (k 4 9 0x1be31b046f9c49ece51b5b4d4a9e9eadca9) (k 7 15 0x2b2b9a8e8baca2ccbf2dcd39d85b9a73b254d21c45b9be5f85248b544d96e16f3b69853391be5d97e5292ac1508c12dcdf57c3426cd3519be2856e1473937eda2fc896aa748fb029d942285aa6f93b2beea169a5a9e8bc7e728dcf45f93a37ca95b4d39d88d9744ed3d2eb549d8f8c157d742ccbf38942bd)) (br 196 (k 7 13 0xbf2e44d32a2e994bcb5a9517e539174fce222f1f2153b2952b3d14a4ae34529aa214df2ca953553b6d16260b1ad68bb29ce24493a8d1122935f5dd6b5954745cee2be5ce86c72dc31cb6bf16ed39d8c141cdf2dd5f0d13d5385994ec146cdf44972bd0b1274a74d91bd4853d0cdf46ee62f67add) (br 172 (k 7 14 0x2f44aa7aae91a5e8df6ea1450ae655e762853d839be8d9246c52a3285491aa8d75ad1b50d2f6ea6e9741174ed0a3ba54a7ae942b68895e83aae75753cdf6eb0455d3b595425c8c2d5d3b8685cd946553dba6456d6167b3911a2caa11234916e5f95269cee1a434b9aea7ad5) (br 178 (br 169 (k 5 8 0x4ec872daaea1abf2f441e768f95e4397adb1bf13) (br 163 (k 5 10 0x10d376923750d9da3e5eb6c60a0e9cafc4fd3a57d3b8694f6e8dd5edd513) (k 7 15 0x892853a5276f9d2358d2276d375a3434a1aa269d7469cfc609aa1a62ed0d0746f0660cf246d5737d0e46cb14a91b5f95737c6fb04a4a3ed56d8d546e2613b5d1b48d2f4a7b74bcc357b29ebdda6ea32e5fa75491748d376735f))) (k 6 11 0x2e4539763fa34605420b150d7d53a4949615791636d9dc341dcba27618c7c851dd121e9724ed4986d741345fdb5429d))))))
(br 156
(br 141 (k 5 10 0x1812e5ba9ea841a5955898229ab2b4cb72a55f50d43491726ea7b1f) (k 7 14 0xd32bc2fe1a6ea7a17f0d374b95790a282a6c35792e33d3742fe1aa1d1d4214258b625cdb4dd55676376ca684a9a17712da9ee246ed9460d369333059a92cd1a4a514da4db52a224b15467a5b54d28eafa9b3d5094d274668da4ea93072ab97162892fc4ea6d722cca92dca0a2ec36ec7c2934d274cd4a8cd53542534bf16e4ea6d7227489136c337dba25458b74a15667b23))
(br 168
(k 6 10 0x173509559daaeb28df41c4ef12bbacb4355e932713d5b97e5d8a1d25821dd7353d3d2ba9ed05be2e5aaa6c8ca0a8e9e9aa4ed4783a9b1f)
(br 172
(br 141 (k 5 9 0x15527e17aa6a84c59995da094d33462d74bd9394d354a0e267b49) (br 145 (k 5 8 0x64571535431beb1162d512a2554d334bd509bac1127a194f4f5be609ab41) (k 7 14 0x1732fd8357534df1322db5760b12374b91baa1838a12255d6a893912c1575893569b3310aa69aa588a13746e913c1608a12c7034318267d42878aec1e4f3f15d374cda4aaa1b6dd314669bb4956d5599d046ab12a6ad60c8a9f5742942a4f1499e24d5a0cf42c7070a13570260a83435369214120f71bad24a0e24c10a157489a4a7ad55355799ced17)))
(br 180
(k 6 13 0x13d4ec99a6e9dd951f46cca94a66dc581143a6899ded5f47d1bb8a44376cab8ac446d1f48e7a4f58a26e3f95652d8ad4d355d335855c84f5be6dccd1f46dba362c49ab331aa6fc8e1b41)
(br 184 (br 164 (k 7 15 0x8396e51dbeb28b693aa16a866d55915ccd5a6ccca698a5361a6ed04839aa93cfca6ad73d1731bf33838c528f27a6ad73b2eaab96da685ec1d3d30d4d93cdc181c4ad6ce9433d5b4dd83a9a609ab1f1865b97e2de9a374c56fc8ca3a8299a3e49cd39e93d5e9bb1b) (k 6 11 0xe2d4b0abcced653031f1aaa6aeaa10555ed895ba1654b74d48aac0b2ac50df534d59994d37e470d)) (br 188 (k 7 12 0x1335d46197ea1d34d514e5f8c89918faa7954491f5952a46d1f595bac10cd609524eb22356ca26773a6a8449d1b2869b810bdd0c669439eb7c9e97f0717e4a942c1142d5998bf27f07286df0956e942c1938dd59cbf1ab3d9189ea4e91a86362934d304a120e6aae483b763f41) (br 192 (k 7 12 0x33450e355d2e42fcbb91c348dae646d1f4897730cc254d773892760d342fd3d9192709cdd9d93f49d474ed8250d274f4bd8d93d8fe240bfc4af6b718e5f95e6fd0d0b9198d5345369391314b92846db74839be6acf64e22eafab757534c13563e4f4a113da4aca50c9c9ec7e3741) (br 196 (br 160 (k 6 15 0x14999b0aaa98a6e9dc5c9ba850b98698a6eabc316673d15552d3d20f4999ced170cd9d90a9e8b741dba5cc9c629ba93a7b1b14a669ba46d95629731f) (k 6 11 0x9fa7a871be6aa873b2ac9ea3e9995651ca6a7e9ec8d1b47c54ccd2391122669956a43d234bd334d499a694493b19a9dc9c69868a3c9d2347dbac1)) (br 160 (k 7 14 0x8fb6aca8872ad1723785d4b741a4cd19addd48df46d4d265755c99962d549da3e534d5d4cf45cca6d5d3b998a14ee470d1ba4393237d0755a9a2746db74cd5364e9e907286bfa9b275ae764f483a7b3353e6e29f75334a1afd674f6462c4bf3359f52d3d8d9954ec9ed363f492ca8f991277755767a6282cb529eced1f594c5aa8b2ccd3b48e1bc9) (k 7 12 0x10d2a45b4cd509335761ac10b5db543a12bac2e446a8d5174850e24298442e64792a5625ad1b142d5d088fc1d755ac43e4e99d0d1b15f868cd44b55836533217e9e99b91308619ab914885dafd132f4cd19a3285a9514e93c34d48d266a26c8a25834d))))))))))))
(br 148
(br 84
(k 7 14 0x2f4392b46197e5ee948523c9948c24cbdb08528fab9254bd2b5316d961628d725c3b97aa35aca72acaf2cdbac10bd50dae0e41f69adc4b55da497a4c4b3d25a61632d524bd628b72cdbb1b13a2947d2357db08af869bb39)
(br 96
(br 94 (k 6 11 0x7d605592b23d234792aadb12e3c91aad2a25ba8646cc436d8e46e6631ca72acaf46cb336cb751a1edd) (br 157 (k 6 9 0x2cab3a9291b1c6e96e63c9c6db3f632b2c4a86baace2b48d24c99296264b5b6df0a1c34dd5558e3f95f42e6739) (br 150 (br 98 (k 6 8 0x1a54d29aaaeb4224bf4f9564508d8b75a0d24d1b62da6a04526b2488d22fd59255375b9568d08234ab2b1) (k 7 14 0x2730b5444fd4ba4a674314353692388fab08bf29c5891b6127f39868a5136950756194b132fd72234b12acc356b1c584b0aca5f9d43adac27d35395c85fd0d61868b156b6c54626136b92ccad6d962df13240825165574ea796b43aa65722a2a496f4337f2a27c5d208b9c09133484c8d381588596f685a4f615ad39546b2dd)) (br 87 (br 111 (k 2 2 0x36cb1) (br 93 (k 0 0 0x0) (k 5 15 0x13986abaa6b6c86ae48d2b4a72ccbf2dcc309544d8e2c434d0db631d339cb742c58e5996ec5))) (k 7 15 0x15517699a1693d8436e7e3fa6693d0d1b0fe6394d878df36c2ddae4fd3342db68da8c491724aa9e4d95a7f29b0f499614c4b91262c5b6dd2d8a1a72db1bab128cd21ba933bd944498a34a79145411ae6fd561a1e4515573a4371a3e8df315230d341556ba50cdf1132ad8a4492b4d6351a2b38511a5897236d0b612971b162b3b7dbb49)))))
(br 76
(k 7 14 0x9695a5ede4aca6a8db74639565e986698db2acbd6f96e55672a6d442ad46569be8da44564412ae5a0832d5d50a4b4dda48bb578c35ed8430d5ba592a4e5b6526eb4116e20c772249529d8e31cda186bd6fd5a31cdd9185552d5e93ab92fa9a8775e8ba46b14b0ab43495e5c8b91a57add6f8bb0755f5355cb2b2d604aa8ad63cee7225a5e93b493745c65aa4d5636b1)
(br 72
(k 6 11 0x15f4d16e57d84712148f2b43165a49c6cdf21622a364f986bd06a248ba4291e4b4bd4edbf48d5a17ac730c9695a5eb5e3615e5e86a36b15312e49d18a5c97a49ab5beb1)
(br 68
(br 88 (k 7 15 0x3145d0795c93653c348d374969265e8d21a77e91ab48f155524e2989494c50a375315689fd6d4955531c485e90a56ae455564a54c45ea6257e1c35b085e98e530aa5ca626d48c35262569a686df0bd555a91248b5692a6295d234bd9883a9172d6346d2f48da48d72f4c36ec6c2abb165495968d8cb5554ed955686924c8523caf86857b0dbb39) (br 168 (k 4 9 0x10da19d4932f5612154d10339) (k 6 15 0x1c5be479335a55abd14475038cb55d2b4bd0f5a5196f2869ba2fcc30fcab24caf2f6c228c30a1ead4e7228115a6f8bd24e3731)))
(br 64 (br 92 (k 7 15 0x5846526cbf283554345e95e2f69a0499fda66397e6ba8ce2162c725ca72fc5fadd0a1a66b97ea32bd1f432169b85ba7769064e218479181c8d04a0d550da6ab4362a0d555a368faa682b5a72d4ecd78686998f2db0ce425c41a66c72ecc59695d2b5399d95e0b1b0961c29045191e4b94a530d258ab57adf1ba1625593e6198b61605419689fb98c54983aac4c32dd7b1b) (k 6 12 0x15eb718a63ace5b9169db7e91ab44c55a328bd6e9591a59562b7c1a4bd4b55aaa8ca4a98a1a5316ec6c52ac24ea1b39)) (br 88 (br 156 (k 6 10 0x4ecbea6aceb0a296ab2d25ad6a82172accb6c29dab49daa2a0a545c8b73491e5692d4292657c349d8935c95e6d92d2bd86dd) (br 141 (k 6 10 0x2b5552e4951364a9726e9be62a4caa97228dba22c7598af4a78ad194dd3146968781566c22b4bdaceaeae559aacb4675555c8d33289d4a88d62961175bb49) (k 7 15 0x1ba490921ad8431d6e5d1ae6e9b611aa36298e5e97e7118e519ecba8b9b085787eb92fcbd389b46bc8c1a4da5f8389063bb1cc329a148f1862758e499672dc8b9688b5e96f58d279d8c34b45fcecbddf89dad29697a62b1cd73753f91ab4586b2348554c52bec20db32a170a4dcb41b4751e6c2c2af49d5c85cd541dc8f969262e57b615689d63442926ad2f6622ccaf2e43a8e246af424ce246b15badf))) (k 7 13 0x15e6f9844e90a6d9c4308c39ca9a2bdbf512366fcc412a49957672a29cd2cb39be6136e82544a8d2d1336ce22b51b989a45744d388fa5690ab9a92499612aa8510b492726fcec8da4e82215494ecdf98a94b48f2518df126ad3091b1843137e620e2a32c2df536a2bd))))))))
(br 96
(br 152
(br 106 (br 94 (k 3 5 0x891f4a14b4b1) (br 134 (k 5 10 0x46a8250d7c9c913711492a5713287a2fd1a50a833b1b717) (k 6 15 0x2b2a3a82b09d428f7b49d13714ed17328a9112b0e24b95273adacb42e6827d09dd6565449593e93b45e5a8d09dae65a508a11c51b6d))) (br 94 (k 6 13 0x284dfa1aa2938dd29d365bd64509baa936a6e9554b4a13742dacd2430c5096c452a7792ccdf2deb39524e5b853ab453b76b389152bc8b09bedd56ca7aca9365) (br 82 (k 6 12 0xad55445f06aaa5a5faea2a49b1fc56ac4756d9422e549234a163856b6cb16fd944b69236d7236d5341) (k 7 15 0x1ba56d64bf36c96aca4e4a94a92d5951216e5d57565ce889c6ada0e2409225d2865b8e33b1579cc5c48aac564ba55272950d23ca72756e8dd50495215658681a537592cab89173956ac42a48925672a48dd2ba952b6b20fc38c5cabc48dd0c66da7655d246eb761caa7591a46d9e6828d))))
(br 94
(k 0 0 0x0)
(br 164
(br 160 (br 106 (k 4 8 0x132cd1752d1b636ccb4d574ae9f50d) (br 88 (k 5 11 0x3352d0592e93254aca468a72cceadd1c4aea5a952769ba470d) (k 6 15 0x534ab2ec792a44b58a5097212662af65c93edb255ba86a9a53d9a9919a0656e942cd5752d4351a3369a691523c8c7534cd1e4bb4c9d42565a36e9a5085f9323ba559a2ad714cd3f4ed3748e1aa5))) (k 5 7 0xba66adadd0a1b68b996a1ad51713354a6ad941a5714d95f42e9e2357f4d))
(br 168
(k 6 11 0x1ad65565534d529a691d46692748dba336aa86a64869baa92f291a5b5916d1aaa0c34a0acadd58555969413554d8f858a82dd5564739)
(br 172
(br 106 (k 2 2 0x1612c341) (br 166 (k 1 1 0x8d) (br 160 (k 6 15 0x96b75b526662b1a3eaba6ee1496d85551ba66a5a990a96e98a5697496aba6eaaa4b532509a4265a9645ba4b6c2509d4adb224cd276e979aaac28d0adb52596eaaa2b6c2b1) (k 4 6 0x374951ba9685ccb51bb0aaa99))))
(br 176 (k 6 12 0x2e46ea1ab126447eda96a1ad521a11a3ab347d295524b496b74a1435324b55525aadc34dd9c88fb34dd5752d19b4d29ad519a6e9d496a9496a9a66a657341) (br 106 (k 5 11 0x1411436d6832d59496a6609ab750e8266d359d57457d724c9524ce730d21aaee144d84ccb61b6d) (br 88 (k 5 9 0x954346eaa40e24493371505ba2b49522499aa82db2d4cce244dc61b39) (br 160 (k 7 14 0x2b45b956c51465f96e35caf2ed26558668ca7f42c4f956c56d986b90db2ddba86aa4335723e96596866ae4ada69336052d86ce46e8ad314f254a3437ece3ca964dcd48b248b74950fe3598a869f486ae5b61dd9a9913266866ae42e59a996e9d436d5a1332d287735e55b53d174dd23868568fa7915a49164691b6b9266aaa5) (k 6 15 0x40d3459081bcb4216846db55f42e9aad5f47d224a114242c14782d4aab6596afa3eae4323574ee670d2da5093386a6456dc4dd))))))))))
(br 152
(br 84
(br 88 (k 6 15 0x1ae4a91e53adc27e27a2f072dd1b6b966bb2fcbd30cdb13a869a65b8d729d2d5eb5423d6e6d97add) (k 6 10 0x1ba6da044f986bd2ca5e8bf30e826da94da9ad32b3a28d1386907436da2830dae838a4d1f145914b541568511a4a14b57ad5))
(br 80
(br 92 (k 7 12 0x38e753a869bab10dd58d645893e269ba4ecd486a6aa52ea586cacaab21be268fa6ed94e2bd13a869ba52ce432a82b2b3a2fcdf868d335c9a436da34d4b2fd13674fa14e8b20c9b2ccdf2dcd30d2a32457ad5) (k 7 14 0xad17ad51ba2ca71354523548a9a92d3768235430ab6b269159699665d97a34d7e791bece9aa56a245b58d234bd434ddba90d21a96e7489428a88eb0d5b49d2f5ab49034eb2ad28d8e15ad35656e6f9ba09d5bd95ae34d7634cc75f8b4946d32ec5bb1cbfb88df35c2b49d69a86a8b1c4eaddab39))
(br 72
(k 6 10 0x2f41bb61124712166a7510341051868da4346d968931455a4b57ad515a2e97a6e8dd36cd530e4e354df4d82e52d56b1cd5236c33f84ea1ab912a691e56e3751ab1)
(br 68
(k 7 15 0x273132fcdb0a597e811a65a288cad50518a26dc347d2b5aa4ee245551321c7936ecabd02695b2d195ab5909d28b4a328f335159b08e2d6a72ce8b4b52acd755a32645a76ad6d59d194acc372a2366fcb59d20e9cc348692b3d11a64c8b4ef2aadc48698e2df2b57a30c9b14656ac22f6369cb4d27b8883cf46d2f48d0f246ab66a1178680a5ea7a56cb45e9445f90ad2a7a2b32d1a4858692d36995aab1)
(br 64
(br 92 (br 156 (k 5 8 0x1b59d1349d96ead1f48694754dad96b424b47db2b549695a8686dcb5ab59) (br 106 (k 6 14 0x1f55d4344da763faa23d11336ea627d4f9d89d97b895a68ed68db2fd13b28318ea569feb32d1659694424d1f568c1a2769585c95e49dee5ad5665a655b968535ae8fa650854ee1a3ea3e56a5b41) (k 7 13 0xbf968a2712268521a6e836aaa3ca14931a46156ac413e28da5911e55a3e9bb352d237cad17e6dda579b28c31a4b2ac712bd17e21d5f4ee9627687ab5616dd042c4932acc33746eaf5354285eb7d7916e18a1d5b59))) (k 6 11 0x639868797a9d96ead37437d5a4a9bb591865e8bf30cbd56a1a7925a328f237c45ac9550d59d08722d3b2df2a30ab495b29ab39))
(br 60
(br 88 (br 110 (k 5 9 0xee27a2eb72928fb4c9c90eb336c1d54656b0c51a36bd) (br 97 (k 2 3 0x9b966ad) (k 6 15 0xa3214e2ac97256adc2746d2b572d32acb316e69aec69af42b5074e5a64dafc69972172d35eb7c5f97adb))) (k 5 11 0x7a5689d956214d71224ca24e4ad34a9437d4b41564568e22b4a234ab2bd))
(br 56 (br 156 (k 5 13 0x2886a22aaa2565a6e82d1752d14424d5a96da591374451a6e2b12e26e9d4b6a5a249ba8d) (br 92 (k 7 15 0x5752d0d6d2aa9baa4ac406aaada55d52562510b4d75626906ea5ab1b4af2750b196969604a2a51892bab16b65a16d434ad2f5632d69458e472ad092d28856aeab6e25a132b54cca92354bd596d22bb69328bd6ecd46b94aad8db3fa6a22eb1348ea435ab41) (k 6 11 0x356d36d1748d5746aa870d2e2a0cb45750d4b492392f49697aa88bd37cdb31c5ba828f17ad7165715ad4d6ba31cbba0ab45eb76d269))) (br 92 (br 24 (k 4 7 0x89a765ba95355643e94a2fc969950ad5) (k 7 15 0x2ea512142fca21466aa51755848552d05590ada092d2b47528b5424c691d4a24eaf44e92a3750d2f6ea5d73a5949d1b4bd4350a25aae97a85296c218443a944283224b92c488524cc36506d1950b951265050b35564bd568450c2229bb659c99d2941a49ca14a596db55d14142c34bd2b5aab1)) (k 6 11 0xba90a9506924b2a30ab4dd05b97a9a971566ba376826956da42c8b737c5d674854a8b76ed2456a1a15a28a5a611a6ddb285b9be69b748a10a4b6ca594b2adca869cb465374450ca3ae56e22b5ab39)))))))))
(br 106
(k 7 15 0x96d0496d44269ae5fa84a0ed4a09b57d2822fd42cd126348c2ad14f2fcad335626047d508812854f2fea36d302a09352259a2a24d0ea5fb36dada8fa56e445b59a3e95b8511f3e91f6695a564ace0c4dcb730cdb3fb0f1735e5b61099668cd58aa265589968cd2fe9b490a4ac45fa85512874196a670d)
(br 88 (br 154 (k 6 12 0x17d334568a12bec2ceb744ca5a6e99b49302375974b4b0b349d2b4bfcf8bb2fd362850233466cb4a52149d2b7236d) (br 172 (k 5 9 0x21a17f0d53eda44d0bb09b12650baacb4669ba56ccd1b) (br 190 (k 4 6 0x6252347d2d23e3a9569db2b41) (br 196 (k 4 10 0x1ad29595362a899a4e88aceadaa48ad115bb65) (k 7 15 0x1155515aa8a5a13a5859b55143a55a49db06b0cb45b9b64d9a661b749d95713d889d3348a5852da0d9417ebfa269dd55851ba50db76222b025550da0eb41d4656e99a2c2d2d94a556a1ba114256a5ab4a8395))))) (br 82 (k 6 12 0xaacb4aaa5b6d1b74d323354345facaa108524d91568da4e89dbe8fa53cbf126ad968a7cb53786d044d4ab45d6b54c9996850a3e7d4b499be83edf68361) (br 76 (k 6 10 0x4b68250eb469575a09d595045a0e2436ccd254aba0df42ece23356d4094237683351753350da097d5b50da89434d) (k 6 15 0x4f9b655944a130c50aa3595043695a1572db08b7644ad6696527cc3b682bef2dab22ad1b455cb47d0ca56aaa557226db3496e1496c346da3e96d8682810c2eb46d1f52d1154d43466981b6cd50269)))))))))))
(br 148
(br 111
(br 150 (k 6 14 0xb3314569021362ea721189a57a7cab36ea253e82b92661f4692e4a597ace1a5bd654b9286a5898c56db042b5725b842ac256da47f67ca5ccd0f628a7a6ea1c4d672674b609b62e4b72cda6e1) (br 164 (k 6 11 0x4fd0f6256b0899b63ca258226cdd315921a4af5cea46098a4c8c1315c20ef9f5754764d84b1afe52d2f99a7f4f1933d) (br 163 (k 0 0 0x0) (k 7 15 0x4b912c5294d30ab99a4eb918aa91764b93e5b88752b4497ace6db0495a86518a79f97799853a457b2d5339397b4f56928c36e6e43a5e53aef33123bd92f99c9eca2e4972dcdb34cc112e5bacec52270b2ec5197721e6693d97564f48728cc10c1346cabbccc999232714739ceabcc6a7e63a1e19260ad460ace4bf2651aa33f0da5a9473957e049394e10f70b14d10a5979b6c1b28c12bc913870293))))
(br 156
(br 108 (k 7 12 0xdd4fc4d8c36892a6e94d2a85794ec32ecc93e8d299053972b12babed4453d867e1c581584c92c5ba5f8264db95a6f513269aa30d336cbf3d89d9573f4bad2a6ab46156235cdb2a9a929a71348d4b2ac33e8851f4816543e9145117572c1) (br 150 (k 6 13 0x5055112653976c120431c8d24cab3748160a246a4faca94a0a238a82c72ecdb35d4f2b572990b891a2df4aa5c298250c5198e5ab4cc135e7e564b935cd36eac49f969699baa9) (br 157 (k 6 12 0x1dd826eab7334fca094b29c8960941649a2226b33046096f5b1473f58b1c6396615669204934bd412c58264b6c2a4795295a5c98e9993f162dd2a4c951b4c24cb129d82d7966bf) (k 7 14 0x28cad16e4c95ac70b92c5952958269840a8c9930592db146bf192bb1ba49c5894ec70c346962dd608b734cbf2c4815c840a8c50d0b358a72a94a40b04b764953810932c4bf29cdd2ed822c459c812a8fa52b04b7649522b4c12fda3b90c92c5a65d97e2c45bb2454962d31276196e69a9addc0eac3754ad48c95c8c1204a52a4b134969ac817e89649023494ac12fa6e992b918eb12a7039d))))
(br 151
(br 159 (k 7 12 0x28eb3aee9392f7314f932b7332f6859494b4d9538c52b48f29c53a8cee2ee5f1a27543d2e5252da38d11a29917b2d5ba6c9a2c12b64ec304eb0d934ccc51528dc489da8d33cb8a34cdc2d712e2d6adc9cd725d1e2e699a96b5b5c9750d46d3) (br 135 (k 7 13 0x314aaccd835cc9318aa316b5ed672b64e264ad62b0c68986b3192688af4b586b72925b8b73058a4ed2d365c2d71335f9921c29759c60b5cbf628fe4cc83132b330e4edb24e27e6e6b92725b3735d1e214ad95b998862b8dd3aced2d2bc0f5627f172935b96f59d46d3) (br 147 (k 7 11 0x18c8b2ad8318a9318333292b305ab04b96e9926889f12e99172c16cb0c578c530c5ba485ab45269693359db2bb1722ccdd254b92fd8220d332ccc356b6c4ccb52face4ccb55f89f22cb3478b53655ad3) (k 7 13 0xc32fcb718a5f9866b9b2bb29e9ba76a0a862c4d9aaab253d434dd49bdb3e2ceded30c128dc22a68628d8a5b8ada9c6cd1cb75d9476d83849e4295b54976b769861182a90a96096a5f9ccbb6bcccc38d95d8b7698c52fdb62766ca2c4f1dcdb6ba8e675612645690a4cddc4cdc285a86c110b6194e99a86579525b9ae69b765b4b))))
(br 161
(br 159 (k 6 13 0x235b257a5ac70952b4b9b385cb162e9b94e13dba6485694e5591ab13258ea30a9519621a2adb1caf29e96c10c725ede49a663f8588f21d2b6332b6495691ed3) (br 147 (k 7 12 0x5ab4c58b1cbf2ca9695e549a2c30bd9fc97588d6162d1638dd275a64c523534c95fadc8f15e9698625ac35b9b6990a7619c231d623c8354a8935b9bb2bc499b24f15a629ba696d8b92554d324a72a57ec1) (br 165 (k 6 12 0x31cbf34c5dcdd6395e31d6e6dc2c6d96e69cdc53d6e2df954c45252d5b95b7757d4f638b75f9b62b4d32de6f33) (k 7 15 0x588851cd23635691b69760852b04b9c08c35696e25cb7bdb1cb4aee6e91e5bb4c63aee4c8bf5b85f9a65b9b5bf18e530d15be950a182c734c99694c210a4c98230b1cb7c98c10adb7afce654ccc5b96f1825ce057b2dd8e69863e4c612a66751))))
(br 91 (k 6 10 0x24c632ccc3276a4dd44cd2d6e94ed19a15d692a359cbf1265785da4cbf176af998b3a7b65604939385fc9cbab225fcce934d) (br 96 (br 181 (k 5 9 0x45d3b14b8992d519870f2ed270b1d26966eab73f0c2d9e7e4fe934d) (br 186 (k 6 11 0xa5ccd174aca5abaadcec9dd54bfae6add1d49262a394ed195ba4c9c35e92adcfc9ba8e28f7319365999379fa4e4fd272fe934d) (br 191 (k 6 10 0x4ed3718e4a95d2a57e5895d35f3e6dcccb394999842db2b9cce9b4b0ad6d94b29d495face1b249b6d6752e9b2729699a2e31e7652d554ee4f2d) (k 7 13 0xc31734ce9adb59c96c4c952fcdd93324c39d8cc3a58c348ece43d33899ec2c44f35e963c92a30e2629689d857e2964bc3d336da3c177334b6262bd334b5ba25ba1a486b96749262dd9f8a5aba5dccc5d8c72be973fa6a8c2ecc3a58c318adb262b16e983ad93b8983cd2c9fa4f67266db44e9b932debdb02b4a66ae88f4cea24cd174ee5a93a7e15143ecea32fca4a4e99b6c57b02a4c4e9b89)))) (k 5 9 0x6d93fb9b8422d6749d0f70d949926693b4499a4e5f9764f8bf2edc26d932d9)))))))
(br 108
(br 112
(br 105 (k 6 14 0x25daabf26c255aa9f274a925a8ba8c93c1c5cab451abc5697e83ac45c89b6aa9a24d4d56aec47a2e83936c9) (br 107 (k 6 14 0x525454c42cf3b42e5a988b2cb62e95d849faeeb4862a24775854f2fe922472d43eb2304bf48e8a2ecb12fe7a1833f48d0f98cbc4be5698a474d2564ba4707) (br 109 (k 6 10 0x2b4b92bcb13245355abf04bdb5139685ccb6a249e9a26693d9444c9eb6aa795536621732d44d27a4b042fe4e4594707) (br 78 (k 0 0 0x0) (br 87 (k 5 8 0x29298b04c0aaa7b25e8f25aa31724aab456846afd2f2c582bb) (br 85 (k 5 9 0x8509199c73608c197c9c45a3ca322691a9a4fd274ce5ebb) (br 93 (k 7 15 0x2632716d565459fa9aad94591b02b88b0cb54d5154b4ced212e4394e9923e924fd4b49e632f2c255e922c4c92349f98aea586d6525319792b15b27a6b044fd2327b619689ea8eb5cb66227f2d4bd23a4a9a4b6a24b52f5352b45e960bfa4a7b2f5352b48e662e4a9264ad29e4ed5) (k 6 11 0x4558c8796d5c55d2f50e5b4b151a6a7a6b66250e5a9785ccc549918c14ed2f89ccca1a7695a66a4a9a5687b4ce5f0f14e4ac9f9982b4e74d25c5b21d2727))))))))
(br 106
(br 95 (k 7 14 0x43d331434cd4b4b6624c54d9ca928d14d4ed1a9692d8ba475126691d7c31d3b9c93b21e5a2773126339262c14b62691a6c2daa1acf4da8b02167a6d46e29eac22ec5895a50a5499a8643a9c43ae66227c4bae4a726691926a12c69218f4d25ca1ac6c19cc9c2934d27b07173319393b968958b92f45e26d3) (br 97 (k 6 10 0x4ccb46dcad2349c288c240927489136095228d32a712d519524f95910f6491a96cc54e9524e96aaa4b6b24b49b4ae724b692b9) (br 105 (k 6 12 0x1311069327c89a6c509134d93145d4d518fe0db2d45d2eb9172ad136838a322e975cac4499525a933535134d95abb136c912e839134cd2756936c7) (k 7 14 0x26c26d2aa325a4aa63130a19cd334a89b51a26a72c427f4357d2798893cc4a12c672ad21627c972d52b939315489fa0e60cb5330ac9d4875c65b3149ca69332326260a47134d89b2a49fa6612b4d45c9995d45275395abb087a7d8209f60a858e1832d5183fa4e99a5689a6c9f5a850cc699c9d39266b513319e4ec92c54e24f3126250ce4b15689f19c7f0ff2743d72db))))
(br 100
(k 7 13 0xdb1b6a7374bf2568b94391a9299a8c6ea564ad332b297a7695cc54d45cdd51ce4246bb36e5e18f3f534950f6a137672990bb54d4d9ca662645d9a66d97f490d3acd3499a8669ce4a18e6b9a6669cc64e4dc5397f318b9312fe47070632acdb2ecc393a2630e4642d3b13350d7e58c9c93a172f45cb6af285a66a6cae722ee61aa697d34afa4fad14d93a4689e54af8db31a7655d9662c1)
(br 166
(br 64 (k 5 7 0x2650714b36cbf608db83d446da4e8393297a2f39) (k 7 15 0x6095e5698e69c9ca345c98ab3230c74bcc52ecbf5693124546292bf2ed3160aac14589564c5958ad31228b064e56451595898bb6c519a2524911453160b0c24e6dd156d60a0e48c979b661c9d0fac951304d11b7274cd2f2a7179c89cc9d23a4a646395e1465f2557e698a3344c1618ad34461545394c9a4564690af619b6509765aa665e2732b4cd314bd23518bf35cdb2660e75))
(br 178 (k 5 10 0x2469396196a7aa4c1c49e6296cbc17f4398aaa50e5a97ae250ec2ad079234dd98a92c1) (br 70 (k 6 10 0x6e92b4b4dd4cce49cab49f9ba91a62adadf2f0ad136bb35cdb34c9cafcd158851aecad2bcd736d3f07) (br 64 (k 5 10 0x96c1d73390aace52d8394613ebb1765390655a86c512d3453d97a72c336d3359) (br 58 (k 6 11 0x639a2b1162b52ecdb02e673593752358a8c4790a16250a8a68d65394ccbc58d235d9466b9b62e33112d376b2d0ce4acadabad244c65aa4e556249c1c246b1839595a65e20e51a6697a266eac6737d) (br 52 (k 5 8 0xc0ce48384cac65aa8a8a16a5f972b19cd646090ad697164479374bb31) (br 172 (k 7 15 0x328dab1176639b612d83932651e4612b43695b95588b432ab49ba999c8999790a32ab1838e427d766d98e61aa2489a21baa8a932744d230db2d58df42846d569462c4db35cc534468a268b8db93ce462cbc6dd0d32450c550d3249d134bd235249ccb6fa4e44893968a672a511a24898e345396197d272651275d662a49e52d375625d) (k 6 10 0x24e30575265225cd253d0dd48d8445dad839baad90737573391274bd5a8389b49d825185fab4c128c8a30493c1f5a25e87b4c56c9cbb31)))))))))))
(br 112
(br 150
(br 151 (k 7 14 0x14f4f49927ea787529eb12e6bba26665398a31ebfb79731de16625419ed242fd3d48e93711a15da169e98a2ecb9c2f2a42cc55953da0da4858ea2ccd32fcc6a26b8aed124cd99589496294555cc4a83691ae62cfe7a4fd891e599316cb6127e2eca9a4ea79e8b4cf523b79694fc6bc8e164fe8f59) (br 161 (k 5 11 0x264792058ab916262b6c282a7315496fb34d52dc4cd3d314b65a48ab1afcd3) (br 111 (k 7 14 0x1472273342ca3a7a354ad304cd858991c4c12b58b572825c8b348d3f4f6b298ec4a093f48eb298e9c91923ac95129d3d98e7442d3dac93d98e4c42d9ab3a2651c34d765b99b3d15a579b66099b0b145acae2a0a92c5abe24a8b06b7a9259d4ba38c534e7a54450cf57634cad36cc5334c185dac9390b0b766a97334f6a6b893da087931541666ca42eb361) (br 106 (k 7 13 0x149245694cd655445d9af0b2922fcd799a7aa39372273329347117898e29ba933d5d84797256aec56972d785d5c17e33d5cb334e664494e4cd7635e165dcd7a3dfc5b96669a8e25693d44ac8824ca933d5d8b92b42d90abb35e176b) (k 7 13 0x34cd74f4bb314282bba8aca2cabb4494b36e8e28b4962835e4662adea0a8f49588b3a96519b749506162c489292c52a69dd4565b088f25cab2d255d84af2ccb71765396262a8ebfbf848d0faba974942ca4d1ed6c1)))))
(br 147 (br 152 (k 5 8 0xc136ca48a1a8aec55d655269a91ccc5da926f9b7472b2bc9933d) (k 7 13 0xa6c2d471475968ac52c45d96e5e582172852af7752e9b510a122499c4af214257a445787f9de34b2d149bd5d4daccf4c7aca28e999775b29c509937f34226879264c962e468a516aa2a6a229a83a0cb2a76a71523c9322ed92acd6e7b610b7214c597a9a2c5826a8bb30499b349f8875db15be1670b2ec83ae5a64f5076d899a8eb12865ba9ca6aae55daabb3157f49)) (br 135 (k 6 10 0x4c52b2929d8b19786fa87655ce57331bea0899325452e4add265e89a2ec51335fa6e2c4c529e5e6fa2f47) (br 153 (k 7 13 0x594536ae536ca50cc1a3cc5552af3d2cb510ae9424596c415e69a17f5728d43a3d246a95b3b0e615e93292c55f8c12dc2fccdabb5576293753353d6fc8c2cc69cfd5b1765898ac1a4820d269a0bb6b97f4991cbca0ac29885fd357f2dcb0b545b9670750d26534d550d0720f510e2326cb6120e6aee46f9b7ab508b737d3716285aca5bc1d5e4f54d5e561ce84995f4d41ca0a9aa8d0f1f2b) (br 145 (k 5 10 0x13d5258a304d785b7c97aec5246f9ab5115f795bd769e8b14f5af3f27abf) (k 7 15 0x216df2dcbf5797649a762c6a19662cd5ec7ae6df2b29eac69db5e7e35ca3a7b45a5cad490bb4ae7ea5cc46fb0229cb32ee7e4f50b2165dcfd5e42a76a5cbc34d4235c691de924f4689aa569834798a769ba2f13))))))
(br 104
(br 156 (k 6 11 0x534a6c9d1345c504d5a8a7a49d2f44e178129a2c48d5654d2b660b564e16313988bb35cbf2a4d31a699aab2797898cf5418bd5c98a2631cd744e16ada8ea285b551639a713506673b) (k 7 13 0x691455bd6421c6fc4e9a9ea6565354b12b69da8e2c4cd4ee7e516969ba7a2fd4d354df3353d142498bf57b1f2b9990b51d4b4f45558f55e66a2c8e5e56c9d545474ce1e48e2f411be568d5504c999ab21aa56ccc6a95a89cf4ac9ab515894127ed52c456982a121458abd7731))
(br 100
(br 164 (br 145 (k 6 13 0x13d25f0b3142dcc12c49b534d55d9895358e14aa1335bf330bf2179535541534c599ab7572aea198345216998b19ea773f) (br 137 (k 5 10 0xb0ae73f2174508797943a3a9b3310b34e5f3d4eca694d97ce53715fa3ab731) (br 152 (k 1 1 0x133) (br 147 (k 6 15 0x1615ccbf23c9937cb198641d633d28e4bc8f51d63330af2a60e2bd82478a723daa9796e6f9a62bd870b274b099a5f98258939304cd11ebf2c542bb14d6f932c5) (k 2 2 0x51d3d))))) (br 156 (k 7 11 0x1134bcc749ca6a4e97a27332be93a5e89c2d5b12f5349d12750aee7a282ab5c52f44e178129a564dd56d475364e4f4bb9890b17f271de5e4f4bb8bd5c2c49d0b169c4e6695860cb350e5699a9689b1e173b) (k 7 13 0x2770b2c4bb52d474f49eab6a3c3c51cb2abe56514691dee69dccd571072ab2f3554d6ad6555d3b99a7f2345c8994d624a14ee66ad93f2bc609aa9dccca1588af27e93d9457a27334ed4e24ea72c4639bf572973ba38b71173889251581a6855d948960a857731)))
(br 152 (br 96 (k 6 14 0xb2a94695c4811576d97e91d0430b54a0957b516556daaa72e38d0594a7afa9a9dccd176aa24b2a824eee236cc730d564e62eb128224f792269a58a2e55aeca489dccd172c4bb6a8bb29e9b51) (br 88 (k 7 13 0x189595125753f4b6b225e83b5cbf30d522df595c6733d01856649c9d432a5aa136afa4e54b56724e65e4fe0f4724e24549184a95d5aab092b16ec734d27838aba18a3a92adabb1354d2b9cccc93975574b509a5dadc8f9ca862f2c734cdb8385add5ad6959d2a6b094754e2e6d6772d6149692d48d3f9dabf596a8b7584aca930725a0c2b95248950b56cb51) (k 5 8 0x13a49cccbb5055910796a76a48d71a6931fe66448a8cb4a896c8ba82a6a1576d5))) (br 96 (br 160 (br 139 (k 4 6 0x91a6ec50cd2c6a2bb2e6abd1d5b) (k 7 15 0x15b18a58ccd470b9b29421729caad5e1aab918a85942794e69a2ed0b2c4af4c90b9dcac5c8d258a929c8db2e26116e6db14374c54cc19b699ab11715d91f514c8615444c94a6adc4c65950b2c458a672a2ecc51a485a94a4a34376daca99a48ac556314639670b2c3339dcb42cb2f99933ad92f3361659cbf2358a1329dccd514fd6323)) (k 7 15 0x66c9d2f2da5d96da8cb4a8c5c24eafa569dc2d12bc90b5897616aab977273432d4aea217727ad93b57d532772f4ae66d5117bc97145d62a51274bd2b9997649d2f4ae162ec93a570b449576051345ea34d)) (k 7 15 0x6acb54925e14723e0e6e9ab2d18e6acad27a8ac45052f58a9a9d1529382c54183cb6a2bb2766a8aca77074fd69287412942c4814ee7eb4b565a5052b9794d354a5938d52954d89c2c2b64f5b14a342b1545aaa0a5733)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 145 = 0 := hmem (145, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, false), (132, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.main

end

section

-- Credit: @ordinarybob
/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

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
    ClosedState 115 238 (0x10000a0040000000000000000000000000000, 0x460081ffa8000000000000000000000000000) ∧
    ClosedState 115 238 (0x10a0040000000000000000000000000000, 0x540051ffa0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 151
(br 105
(br 81
(k 7 13 0x151bdd3d6b4ed7323f574fc5296d55537bb95516f1fa691f98a7f4b252166972de3e85e4cbbad298a7e36459c7ca7c2d2e42d1f27e044354a4b91f4cd6653d1f4a69a9fa6339165628875dcd72de662cd3725cb78f89721caf2de16cd)
(br 91 (k 7 13 0x52d273346899250aec9994d859398f90b47eee336d27b0829659156d4d0b9bdb26b9dde3e15a932bcbd948b92c49527ca185a5c4593e4e4971a2cd3f91f4b4ad284af5882095a58a84e15d93aa50b185a5a999494b6524e85ca5d392863e47d514a49d2d97ab31768794b4e4bb31aa89fc9d2c63f31) (br 86 (k 7 15 0x849427097a628bd314c358d6c4dd2787a1ad92b6b0aaaa78bd4b53b6b88b4ed2e43e6f291395053b536da5b4c5c288f1bc9f1fc6725cd7aa89f35ece29b5bb08bb9af5b2b65ce157f277735856786866a769759c22d2e4fb5e9f0b0e25c9064ed8567ca5a9f8707e2c91b574b8af13e97338a0decabd6eee19ece1c2a0a6a7d144a2e14a5cb66f1f2aa33847d6d55939af33) (br 61 (k 6 12 0x4d465ad8aed91fc9d24c59c2c4bc7c66aee93ccc1266547d725098acb8b3316c2284c54491f43da299) (br 56 (k 5 11 0x384d917eb911f5293e2bdc2d114aa10a692daaa2572598fa4a98a50945535a299) (br 51 (k 6 10 0x5ea846dabc5c97ea525c6caa225e3f3105e8ed3720d424a897334c3295a223e8923ea5252975c8b92d58a99) (br 46 (k 6 12 0x25d5e4e926b925424cc34dd5e6ca3ed1049d54951f48fed44492e36e759120a84e15726291f4dda299) (br 41 (k 6 12 0x25eb62bb06d91fc9d1af331864faec4b9af0b0c34ba6f1f12735c938c56b8ee9220a975c850a5d1f4190f9b92a99) (k 7 14 0x194d11222957227d92335a250d842eeae2eeee2eccd6b98524c45966bf938c3294db4bd342cc9735e1699a5225d378fce42098a4a84bae4c5254ca25c8724e4bb22c290553692b935c9517a49b14ada6ea4a85124ccd94a46bc2d3712e23972b3a6e4ac7d0f68a641034d4488735e7e30caf52887598cd2ec5797a5c88b5fa6259c9c59aaec3a1c2857a3999a5db5c59cdd1e49)))))))))
(br 109
(br 147 (k 5 9 0x1552aac11dc60972aadb461d242ce66314b961d844ccb386afcb6ac299841accc35156186ab531) (br 155 (k 2 3 0xa32cd0f) (br 107 (k 6 11 0x94a5d3260a664ccb15052951b1422ca380a1f3525299b842b6e6d18866199330e1e41830d2f9320eae458a755e670b) (br 83 (br 203 (k 4 5 0xaf2b44c67ea322c5694733) (k 7 15 0xad4998642c85a5c371895ee9a70dbd31518a310c4b30d5e4585550d4ad46579174dc3d2c262a3a5f1c4595a2de892de7b13bbfacd4733155c38af9592b0674ac8980dcd4656885cacade3cfc28ee664d739f8c35cda3578a39991777)) (br 75 (k 7 12 0x56a8c83276508c651dcd532d48593a2c4a8a6abd80a52b32028595acd32e5cc895255b2f82cf2f935ccbf8bea354e1e5cd5356e962ccd1ae6a354eaec52524292b53ca59dd8a47b0c62a52a89c2385295691ebf) (k 7 13 0x56e4dc368ce147a8c2ccad99aa6af0e1568ad8f98a6726645afc2fe66458c34cd4b578b9926b3878a32ac4cd0b43d66af126bf30c83ab9331013f97f5743c59abc83db842d475752c8b1c262ccf4e4cca322c5791651d5c599470f20f2e77))))))
(br 107
(br 91
(k 6 11 0x54509406625298220c9354c630ad4990e47ded2b91aec1a24095aa5305173318324ccd0c627aec5da776f80a522952342666a306193c85335824a50b52a630f)
(br 133
(br 153 (k 4 6 0x60a9e39a7ca72f627b6ebb) (br 145 (k 4 8 0x14f5255bc7af6b3d5c9f) (br 69 (k 3 4 0xbb5bd0f1762baea93) (br 93 (k 4 8 0x2b6dec318fb7dccc1d9c49987932ce41d5d4b) (br 171 (k 4 9 0x9716c70c5b52d7364cc14bb0c83) (br 65 (k 3 5 0x4fd2dab23c73) (br 57 (k 3 5 0x10f2d455b3456b0cc1) (k 5 15 0xee4fa1e162619dcc127d2b498b635a5c5312e4fdbc7b2ac63))))))))
(br 112 (k 6 12 0x21227ec1c35096c8bb4fd0994aa2a30bb39a1e2ed4b55d1629d4c8348c28c832ac7310a6c8b6bb86a7333) (k 7 15 0x10525a87ac445a669f13287a0abd2a228c2b52c8b43d3f80856a5d3fad851c05761769cc066629b4f56c8094287d8480a1f55345311ccd487a6656cad4ce6a4717a4f86b24cad2ec5da8c80cfc2ed3980ccc53aa266c3e6a6305be0284aae994b84a61a995d84b986559129987880a6625d3e991b3291294ccb55467e3d91291ac5462c50f2ed82c5))))
(br 97
(br 98 (br 91 (k 5 11 0xbf49a5c93d6d2d2971f12eaf1dcad9ec3b95f2321eb3) (br 86 (k 3 4 0x264d12c4a7) (br 81 (k 6 11 0x296b7b0e5deae8790dc98b9c2a5c2fd4f4baae648ee53d343baae65d2e2e72b1dd4f3f2ae5da6f23) (br 83 (k 3 6 0x256970bc7b2cc77) (k 5 15 0x2ec75ab95164d7b54d2b1d6969f9378799a9749c5e99c2d5b29697a8fa7c17ccd4b8fe77))))) (br 108 (k 6 12 0x1271dca890f93a6a970ab4c8975299c710ee7b2142951abe8fa86b043b9014c6a210d4ca244c9de4e4c66aa712b2261621e9759d3729e6a345616dd4993ae493aae33a1e4b946bf) (k 7 14 0x2169396e42d272dd67012170d25455ab449cad2de02bf17d82a1e16e57c150d5d8ab92697097abdbd4b2ed0f24e29b05a8a6aaf8089f2dc5b932931dc4c956af8589392e9b8bb43d6f651dc5ba6e85aa2af2164e89fc2e9b499484df6e4bd5c5ba6ebb52e3ed117630453946ab265718588524ea897e6896eaf94a3ec9)))
(br 91 (k 7 14 0x8791693a930118284973331334996287b44988be53962c9162e112ea58b33366628d9354cb32ae1e938cec51056897a6294e509056494f4ac428630a5054995ed11a25e85f62a845898a5e9c266ab646424af28417d26298c6a9906d124651b84569096292acd4b857b148f1594ca5282b4495a9d82142c92b486a128fb45019894abb) (br 89 (k 7 14 0xd1384c924eaba1e2d95e2b92ec10af6299aad2ae4ba8c2250d2b4b94bace9ba4e5381d52eb3a4e9b90eb1142bd26e42a4e53a959a2b4a327c9924cbd6289949d6715d3721c8f2162355ab123e56b85a211e42933271054c91e51a9d3713242a4e47a1d92bb) (br 87 (k 7 14 0x4cd232e48f29cbd384708fe85b442e5c248e4e8591ac91c25e90b23592853145fc8f29d573466691926c110b4cdb248d33708e13157aad08b99a4649aa62f645ccca5a675348c9360845a4699b84a5568709dc6729d46bf) (br 85 (k 7 14 0x609224eccc99a2c930ee438d9314c9939cd0f28c20cfe5f87f214ad2465692699afc4fa7e8f0675f91eb3b1e17938246b9cfc4f22d1e6721abfab95721641aae93ab48f439934fd7311f5724c47c9d2e0c123c66e3a4f3310c4c98d8320d4e21c8f35611aaea364c7320e6ebb) (br 83 (k 6 14 0x24c8b18ca592ecbd4c38551608861ba4e2d8c1314c933ccc64a8c5bcadcb8e12fccd31462b25933990b6cc3847f69cc542d82568cd5313e7098a5f95a63998c9418d94b47099abd18a85b2546bb) (br 81 (k 6 14 0x13f16f6df26b9b4ea792ba5a7e5ed3faba5c384933393f670c5326ae314832b6ce870c5bdb26a5cdc5d8c52f4932948b326ae4d4a538470a1f673b85eb14cd2945db852ebf) (br 93 (k 7 14 0x1236494a67247274dc6897252a1c18b2314c739390e9ba7c435625298a709b248c8324da29717a708a124c389c29f22d3f938e142d0e52e6e1c2832f52e8f26e4392e58893a949723db247d0d12e47b65c223c975e8d95f8e1688972f58aad0fe4989323eae0c5345974fccc4fe0d2324c49a3c45afe4e2fd4f24c4314f2fe46630c649d4d2e27c4593e6310d9352cbd9ce6ec1) (k 5 8 0x2aeb3a1f530434b8e645c8c15b271dc87458871dce73318a4599a2c4a56086cc9d573451e93))))))))))))
(br 156
(br 91
(br 107 (k 7 12 0x3b93e831ac4de029ea52999374f43bcceaea30b0a633b1c3499993342d37aba2c49ac6419154a54629f3b524a199d2c809a242cb2a165884e27aa733ab94d2b49d508e1a4aeca6a168aa9e98850a96668ba6ed3) (br 105 (br 89 (k 6 12 0x20258d015893a94cec1de770b0a159549c2ccca4cdc1fccd31ca3274972b531c287f2c49d2b53119a6f1f) (br 82 (k 6 12 0x344b907e46ab63e7f1851f4213f947334f48fca43493d5095e51ac49d942589730b03b42d4270aec9d) (k 7 15 0xb8c7d3b42c4d602858ad2763e8293b49d3747d2e24d0b47c8fa5c3247c9d15e9713d6c344972e4bfad90c19b0123c954f50d524a12feb6511a25f8cd276b65f0978f84bc7c4e638d19a8992d4d1384c9218e132450a5ca225cbf4d13b5363e808c99ecc41022f92eb16e4569a2b390ca7acf4b4d6762bd3b8b94f85941595499b8d12fcb92b63f15))) (br 95 (k 6 10 0xcd5252691953a5a2c344c14588bacccc8093a5c975525a270a5c2668156505809729e91f4f52908b204ee5c942a7649c2a3) (br 97 (k 6 15 0xc752ca322a85a7a42eca85056e179358c3b63931076b1a16c72da960843b42d764b8b951c7c47d0b18eca2e4c9a6a0b490aba3ea4b45763f8d12e52e51a4c1f47b24c9f20c970a4c968946af) (br 99 (k 7 14 0x172509565dcccaba92a7a7695ac699acca4c8c3b8b1275662cd2a2750d5c936210971ed064a4b12ee4647d4f58d3d4a4b14052349d663b13345d238aa52594af809775912e4e8c13589f808b9285625da8ca5a6657b1e56e76a49614f5490b391a975bab8d7c8cb3938526aeb358e3f0b) (k 6 14 0x246384a12bd4947c764a4e1e093d43442aca16d128c608b084a609b48d508fa182a1868af47da253b2458a020b14c8b124a4c70abd4947da23254ecd))))))
(br 96
(br 112
(k 6 13 0x42cb156a276d00e9a4a523e81568ba468b166d5447eaa7d524366ca9d91335edaa6cc42c57e2b5491747d5399a5796695)
(br 133
(k 7 15 0x12716c6752ca32bc9f25ca714d4a51a23586234beab529226ada934d2930d529022830d4c96d12a53c359258b1c0c386b24b163acc32497ab8ce2e50d5264e224b92b58edb15e2c4cd3243383eaf9393e3249f2b89fcb9274b94ebb14916b4d21b4152ab2535414c93b94962d7)
(br 147
(br 109 (k 4 7 0x1b261d35291422855a66c7c959b294c1517) (br 99 (k 4 7 0x99a9b0d4a51721b010bfa6adb1f) (br 97 (k 4 7 0xa4df44d91b671d486b4486b2480a3ecd) (k 6 15 0x57aad2324c86ac4b18e62caaddfd5f67d6323d5799a46bb2028f962cd14ad10bf998c6c9b0691b24b3))))
(br 77
(br 182 (k 5 12 0x535712c61aaca82d95e565102b8932ac96217f0d64c5464a8258a764cc7c294d255932ac96301) (br 196 (k 4 7 0xa4a634d6747d5f49994f526bf0d) (k 7 15 0x5954957caab2268a62a4931526f74d14559e9b9d14a559927d12e6b9a2599766198ead129535b24cd3f44eae9da930d094dee9ace8c327e1bc11921557d5691adeb3a2dec724cd759d172ce8bdee9a5261bb314d6753b5262a29a3eafb15b2882a94992c60294a3fa50c95d966688b124c9927dae638535b21d24d6547d8797)))
(br 56 (k 5 7 0x18f4d204b15044a5864991a234a5505296d8ad235635f) (br 49 (k 5 10 0xbb325372cac750463864aeca72acb3166c7166db2aea48ea66b0cff5f) (br 42 (k 4 9 0xaba7ec336c2ae33abca345c975f9868d) (br 175 (br 35 (k 4 8 0xaf2ccdb30cc716253992598af31d866b9b67f) (k 7 14 0x5347d2b50d1315269a3e99abe9334ae1b892e24cab264a8258a1a2c6036d14d5b5762cc431cc8b63e945f8bf649a25993745db66187f56c6c8fe44a473347d292c58e8d1663b9571dd175f8b1638c3324d12cc45b1c61a92d7166db3f8745b5491d4b1638a4a3ec32cd330f6298b3b5b1c61b5cdb3f8ac1b6da668d730e1a0ee8bafcdb30c4cd5786b1d1a39)) (k 5 14 0x61944751b5b2349034d48c99564b10d92ecb186b2541)))))))))
(br 86
(br 97
(k 6 11 0x14666c053d454d10d119b52b38a32499a930d35885fac5264c972690b124afab399a68a14589725a4b6ac4b9248b12cefa14ad3b38c76899b1f0925a4b54099a4c9a2af)
(br 109
(k 7 14 0x1c258a2a4494a69ae49735c5c9b226446b645cac5164c4a524858da53fbe82951a288ca94a82d91a69391ab19d846a24448e280962a525d42c70c75096223f5b4554d9a8c719c7745c976994d4c64e116be9ed312949770afc2c49714258c9d3769acc1330b47c9d9e90b34d624157242d1f23f3d70a02cd)
(br 99
(br 85 (k 6 13 0x8d051a6ae2aca829a93d586524c562d908d26db299033125b236676d140435d7f858b1224b3469570fc673f936a1) (br 79 (k 5 9 0x1b2349655095e8f94c8fa1652d33699366715e8fa767b1b258972a3) (br 76 (k 4 7 0x364af47cd31e482a82a12b26b8d266972b1) (k 7 15 0x509a2510891dd426c97269038d95535097371143412169a8458fca329ebe0fd5728e7623ed34d5278bac46c91f4ed7f216a358ca4346823c8a31449acec9dca517589ec9d8b15095f050af5097247c8528562811b242d41509292ae8fc2d27086899fd6287112bca62b09131c5422547f6895920b312264d589506dabea1a51a95628d))))
(br 107 (br 108 (k 5 9 0x25c988a128d4a555417090b55aec1e852c890b4568232ae470932b51c2bf) (br 80 (k 5 10 0x26aa0aecd12fc4d62a8ba7a85ac5052644daac9f) (k 6 15 0xa9a664c6469fa260c2228ba82ae481344b133489b2a4c2e4cd55d26691a270a145593e42c9b172d32fd624c9c2215a33b))) (br 95 (k 6 9 0x11615d2eb1105809629f11a2355634c9749d234c562d9097498975892327731535b2e11015297229dc2cd) (br 89 (k 5 9 0x2695ee11322edc25089d91650a5c50a7d6211f5711d2752b4c415622c5a6126bb70956cd) (k 7 15 0x2164ba843f91e4ba4e85ac44ba469883496294a344b91b4124e8594457a854ad90338de4794f5f24699cd46349d0b6c8d950aac42a3e11aa548d3111f45a5db2e11322547f5889728556d107723ccd3d8cd4b8a11674dcfe378a13852ebb3444994142e3e505b247ae54a2ec931b245d4228c4f8f88f9eca34991f13a5c4991f24d2e6f039b352e775887b4a493a2e9ba62b52253ed3)))))))
(br 71
(k 7 15 0xb129c9f3844490b8aa46c911a389c2cd26e3b94e338e65f64e2e52e5793d66b0c4ba0a61acc2e4b3248b325cea2e51666942d30cd29c93579a68096212ea734d8634d7259b6c2d4b122db250b5c539b6618c36b853aecc322e3392ebf4684b992c32bcb3192bf186db35d363644989347d86b9324a1698db334b13646da866a1865dd5c8729e164f52942dc2a3)
(br 66
(br 81 (k 6 11 0xdb30cd70bf36d4286a028d17250917565929b0ab27d8e539b26d98664c2c36cd7366aa2c4d736e03350bf5ca62e1) (br 107 (k 4 8 0x30c5c98658a830b2033526ce1) (br 109 (k 4 9 0x16289334c916466986b916264972a1404b3) (k 6 15 0x19a44926b125466ae4e1176c91769b0a15da7c5c92eab1b270a9c469c24d89b649052058eaf0b163992b309724cbb27cb32bda24a8b32ac7727d363654e324672aca725d72c3))))
(br 61
(br 81 (br 112 (k 2 2 0x1f4b9) (br 133 (k 4 7 0x955c95653b1cb3166d3) (k 7 15 0x45cc32ccd726e8b8b6972acb24a56385a92ed947d866b853a7ac92957e9b19249a025a94a0bf5392ed91b29b6199a598c930db6324ab294cd264b163a3465d6b10e7e89850e5e6e405299d937d5a964ddab52cd65352957d414ee3e4ed1f498c719c771015997f574de66d323eb094335))) (k 6 13 0xc7294b509d234b926da6af0c641aa6a713653aac4158eb319a638c7539615c966db07f8f9b2498be338ee24ed95247724d4e578d12e52e66b0c699161dd8ed7))
(br 56
(br 81 (k 6 14 0x2cc5da6c5f93e31db6619496b90566ae435ccd5ca1a9e92a991b66996a66c041a455515125c92e5253d91a2a6d96298b645f97666b84235a65d89d6b8b52e4b36d97ea1) (k 7 15 0x234689431f24cd94ec639c26c8af6694e5989d335a6335b6284d956d236b8c72ccd3136db35c2e3449b2bca72cca6b4c59b6cd715dfc639c26c99a5395e599171f501698b92cdb62cf1f524cd618cd2cc6c93ec736c4a5a24d972c329dac3455315e5996a5cb0cdba68a12e45796252b466a8288ad55792850da08cd364d736dc3571a67094a668bb505055094e5c96a2958e295ae6d8af2e58667))
(br 51
(k 7 15 0x48db29f2d4b9294e1142285616ca3ec9142689c25cb34a993e46a6a3648129e16c71426694a4b98e5a972d32025cb6c285766d9c2689566696a5cb5c26d0d1f425d4a4f956d16c8d2499722e505a48448fad157b0c35db24a844a1a3ca6c952fd4a29d326682350b30d1232a6c5d95669a54a09862251abf648a0b4c1b49d4354a649329b07d6c926c327d727082358ec90c946a6abf34cd724d42a3)
(br 46
(k 7 14 0x5a9664bc7cd90d1a691a2e53a668d95248d86dfc689ae5c8b94e852ab270b44b94069a162c7324d936cd786869b44d7668858d270d367b570a4d569a454fad693a1c3671b3931c2491714a54aa29c2759e853b653b8690d2e59b6b0c3504b1364b91925895463af898a1a589b35f4690125493364d719a2c4aad2ae5a603a2aae49b1925da9e16534cd9a9c2a3)
(br 41
(br 81 (k 7 14 0x30c6b9b64ca82589862c4c3afa6c6d887afa345095e3654f55c80a533b2d69d90f2e27eabe5d4b35850c5c80a533bc194f57c772035713f3735e662cca0a84bf8fb4c172d92851f2cd8e166c73793e2e4b32852e3b8b336d0f0b0b94eafaa691a669123e8b136d1f585433510b5c92ae1) (br 181 (k 5 11 0x4b93ec995e39aa6bb2cc9e99ad30af688c727d365cb0c669865c966db) (br 191 (k 5 8 0xbb1a6af2ac69a1a64acc318b92ce1669936c70da8a93659b6c4992eb4a46d7) (br 211 (k 5 8 0x1a621da26bb64931671f166559af3b10b638c7598a52cda6344b9619b62834d48daf57) (k 7 15 0x3348d10b5d9c2649625a9a626d866d9aed90db6ca4c688db30d671f166559af3b05725d7634d5e5596625cb31dcaf618975b53d534a0c345c962cd1a25ca758e30cb92cdb624cb12ed6f4ccd94f5af57)))))
(br 81 (br 112 (k 3 3 0x2544e8fab9) (br 154 (k 5 10 0x1365fa757d23430d734d2fabcac2893347d0cd58a3e6dac2a1) (br 133 (k 5 10 0x619b6972bc9f1dc699b25da1c4b85cacc9b43e1c648db2c5425849b5c966c71b65a99261976a7) (br 105 (k 5 10 0x202b31f459a541dc9b22562d709d58acaa0ae45cafc5953d2350d56562a6a822bcb92cd92a1) (k 7 15 0x172db2c2d70b56bb0cb68fa80891a2a44b1cbb5092a324db598a533445d92a14057e8d0d952a0a5659217ec9264db46a8232499224afc34b94058635d62235411925ca02c3e08c759cd745c7d40766324649326da35411729fb0cb1d288bb24bf35cb130f2e29245d12c926464a84b1407122fc25c776cb0cdb35ef69b))))) (br 171 (k 7 14 0x294b52e463a6c2849b63aacaf1724db4c5cb6c36d2e2aacc6c95ec30b16c8ee61b5c284935d84eb1c975595e5983b95ed12549b2e5862e49b2cda6284b32e5b61369328458b65ae1712e3b95e558d3325661dc976d8952e49b61889186d1254b926d8e1265914d85a8261e44db6b80c30cd3469532028da68d934cd73e8c931c63992b336cd78688925469ae4d766861d350b54cb13867a3f) (k 7 15 0xd72347d23ecd0c749ca735e1646c34246d91a54947d762ed5626d8354d13578c73841f8aa82b253b598cd2e4b36d96d5353d274cd6981f99aa59764bc7c59abc6892a59d4ed9618619b68d154599b6631875f18e6d9869b06f27d8e3b94e4bb2666c2ce115e42e926c95b9db4c061b2a4a3ebb2ac4db06a9a26af11f2bd8e709929dacc5c966db23e3ba926c936c31b2404b39db4c2f6b)))))))))))))
(br 96
(br 166
(br 97
(br 100 (k 4 7 0x93d256d58545167311670d) (k 7 15 0xad087d045262a94cfd2b4c4ff5f0d63f926539764ad5f80886b12a4cfd418a9152ee3e40515b6a6c5161a80905206624a4bd0e901434562ec989fc8e2a92d2f4c64a4e2344b34a51b512dea4b06ad8b929ea22b4b95263e8a94994c9c43468aaf4953e7e2f493d2656a5a8a5255b5b4a71c4b92b4a4c368224695c0495d265b0b086d052b51531689ae22ad1404a76696ab7))
(br 109
(br 147 (k 7 13 0x314a11264595e5f98f7f15fd9af69deec98aaaa4ab75713e458ab3f83fa7cab25cbf4985f1c59117e50b1285d6ce7930bf99e8cab8bfa929f498c78311250a0a56849c7e624bacc31966b593b506af63) (br 139 (k 4 9 0x80972aaa273f4b53b2de4bcc541) (k 7 14 0x15e37a6cc52cc42a2a7f2fc31602adaa24ed2b4fdb229e89a933f4ad4185856cfd418a95b44d8794a5c479365f8af22ca32ac971fc3fae4c52feae670cd99a1ea5a8a9da62326caa09334acabc7d13bb93b44d2b4b9dc1fc3fdb53615a38b64894551a202892fcb9a885ea850d224b92b61611386a645d1d44d2b4a29228d1323aca58ac72a24a5364a58a4cd29708a4ccd454a52d4ae16d7)))
(br 107
(k 7 12 0xf65191e9908f85936a8ca44dc145d98e518932eca720333455294d849c3d332b74b25315334abaee16a508ad24b952ab2405328292d94adc1b2a7b29134c6a2ada5243e161467322685d2e66252a51b2992dd76e110f4555f5456d4d84d6456d524ad859c22856ebd)
(br 99
(br 94 (k 4 6 0x4c5554da2498a0232adaa111285a4ead) (k 7 15 0x2acea58503292c2558ab93881a8abf0506c98a44a6cce112c52b54613648ca35091256b65154a489adaa485ac555a345ad363d94618a4f1e44494e82c34629752d18aa355a64149266028a9b36d4d8b692a86a6d2b1b2d11b253972ad28e16142d91fd1a4cd8348e4ea52528aa023a83ba5a99204579228d62adc53927a491224e8929cd998aaa2e91512a2eb65292de1ac9))
(br 91
(k 5 7 0xd1384c929c2959a94c044a51a40b148691a2bd8a6690d649c2bb)
(br 89
(k 5 9 0x9489749b84ab32417a977093e64ace4c5052b64e27d4ebb)
(br 87
(br 93 (br 181 (k 3 5 0x27f535cd8322f23) (k 5 15 0x9f895ccd6748d3f93aee6725ca70ac2ff3358e4e5345c93a2e53a3c56c717094a5e99357)) (k 5 10 0x99c9c25d263648922ca324d1a55b84a514944aaa98a1ac9))
(br 85 (k 6 13 0x3653b5248f999272755c53a4e8b43ca327eada562e4c525cbfab89f2fece13f331cc9315a68c8e4e315278b8d3ccd1353aecb5) (br 83 (k 6 13 0x1cd7f99b85051d466a4e4db24a507b25d2743dc252a4c52c97335c2a32d6a98ce21611b26dd99da79991e21845ea6673995389946bb) (br 81 (k 5 7 0x18a971c2649fc9f13f6745c4f94a325362ecd970887a6689b858abf) (br 79 (br 93 (k 5 15 0x49a179360d5348d13b3b4e9999c5c98a4dc5c56d4b99ac691c9c27f6749e476b09348e4e8f) (k 3 4 0x2270f49c22e4f33)) (k 6 11 0x13f33a4e8b92324d2ed90ad2b8a52b52e93b84bd3242652770917255928f06725c931265d902ad2e49898ab5295c222e9b29592bf))))))))))))
(br 181
(br 171 (br 95 (k 4 7 0x2ed4b52545504a0a97270d6b7ab73b) (br 99 (k 6 11 0x8fe4d9b28db72929da8315262a2a829ddbc4b93bc9a146ca0285a3f6325a98a774b28aa5a76b1a8327) (k 7 15 0x12752c5b43c972a6c1ae617a588d69791986142974d8c938468c8c4315ac347aec1fcce30cc92ba2e3852e3b98aa31624dc70a3d2745d76ab22e23e4624e85b458651abc264572c4c95dacc68868b352d61a76b710b5195126ce142d5e23ecd2149fc54fe9394944d3756d2edb))) (br 97 (k 5 9 0x11526ea2c05311316ca5aa4c3480a6286accaca52d1112b4a52ad2528295ab9) (br 95 (k 4 7 0x19351276b6a6d5f252c52dca5ac727) (k 7 15 0x162649ecab58c4fe4e53ac6bb2c7a3157931725094e6499a244b16295652c734555ea310b49cbbb18a3c18bbb998c4dd7642cc5539493d89faec7b57d4c85c4c6898a262b163acc22ac7324cd51ae62ec7ba98b159adc89913dbaa6cbb0e4feee44e2e26cc557e6e2ce4edb))))
(br 186
(k 7 12 0x32482992414a55f5a29898a8d1624a54aa288d49e0aad0a8a16d94a549808c95082c536d91e50b49d5abd1a96f59594ae2b2a0aa2a630d15323f3b82db4aaa928095549d154143857289eb4aadf55a26c6535cb2afa59c04555b23cad2ad202a15e89daa705384414ad8ad66da15342d2e42a4e5f5715db85651324fd336c972b4c142edb28ab261b57)
(br 191
(br 171
(br 99 (k 5 11 0x2831f56d4b42c42da351ab73b58cb3263131055569628285b79415262b331419996727) (br 107 (k 5 11 0x162c5126e126cb70db49a8c8aa2c53d45504e131646a5a26bb10da9ccc99a1f0b) (k 7 15 0xa49629b17256b84d111f70b144d962669562e489ab5c2649a28f0932caa895cb2aed5b4cdc2116d94ccc55894a26d2745d92bf06726ea64592349d1f4dc5344ca9ccd76af15a93a6e22693ab291b84b14b85895c975facc589922b286acab6a0ad15dadc28c4d9c285abc57accae42c52d1e9b2acc5338b32964e8b88999c5745d7e1c24dced4b5154949d410a32cd5344cae35cdd2edb)))
(br 107 (k 4 7 0x1294149da6e456669b176b710d94b1496a770b) (br 109 (k 5 10 0x4d98a85b1c54e664ba56a2e1d7713b99b0659ac7272c6a5a4e6293e52d271ad2f3726f17) (br 95 (k 4 8 0x234752dc1558a6cac468a94cd21ac927705) (br 91 (k 3 3 0xcd31462962c7) (br 89 (k 3 3 0xd131458992c7) (k 7 15 0x434892e4d1314a313693a2e8f1366898a970755290246ab2829322857a42d0d649622c58ac713e4cd630f6509cca3639926698a49a9c58a1644d332672763aac4d99268a1662899dbc62a16a9a62add2d1505399c9d8eaf)))))))
(br 196
(br 171 (br 160 (k 4 7 0x5f52d185516b6a7c347125abea2b49) (br 164 (k 5 10 0x28ab6b8496a1680a2b59043d7eb9b85239690d406628ad4d5f) (k 7 15 0x4050f56d1347d172cb51564b6a1b4f105b0ab28aced272c293d2c2b6da4a8e16294f2273b8690548d6580cb486915ac91f454f2434bd4b5122f5933115f385276caa216564c354f85a3e326625658b45))) (br 91 (k 4 6 0x17a9920a5e9e54918b29162c9) (br 81 (k 5 9 0x436be30ef69b0c7b6a348299294d44639426499a599766dc2cb2a52c5) (br 71 (k 5 9 0x4a4af9fd6d12e525ae8ba6c4bb0e44d018ba34515af0b0bb14d7161ac6999665157f27) (br 61 (k 6 10 0x56466b2f6529496a629da8aa8c149da26adaa2a4ca442e1a50b2447d3b8290d4152d94993cf0ad2fca193a164a58ba7) (k 7 14 0x25264c2c8d17f273145d8db2fe6621b062eea649a264fd294b5316192735c93a1662d6cb69c464e443667e96a7699c0494a7713298d70fec72fcdb3146b8c32eeb61865dd6c7638b22265298095f4ee26530b8db2fcd754cbb44c98b0c35c71b68bf2ccc3808b32fcbbad9294ee26531593f53d314a53b1766bccc53966689429921631c7745d2729b6c58b147f93))))))
(br 201
(br 171 (br 100 (k 4 9 0x5542dd7b310d92258e589665b97e2dd770d) (br 172 (k 5 7 0x16d27eb3a8b0122a5ea5b3110b3165aa2c4c99a0337) (br 92 (k 5 11 0x15527655a2ea51d4bea5a990b4c350b47ecabeada4dd6d4c65aaab84cea1abeada5b8b79699b05) (br 108 (k 6 10 0x5f52d06986afab1264286da8696d5465b0512e5698a4cd3b5f956514c5555316b87156d136db8431e022ad1225ca32ac7731cd756af541) (k 7 15 0x1653450d5554104ee1aaaac6f225b79828a15e9797084def30d6b682105bcc35ad4b4bddcb525a555594bcd0732792fa8291a5e95510db4cc5c2595052f732d4a246696d5852d5560a5e895709550eb914de82556d299))))) (k 7 12 0x27656b6569093af5b22f532529737125aaaa2a2dd6d5ed642c5b244ab25c8b896240b64b952d944fd1f4dd3b4d8accfd1f4ed37af840962d95a6a226ec322adb2fe4e564b95bc14999519697d43477364bd4b67e31cdb9d92d315159bca414ea1226ca82aaa364bb42d534a45bcee1ac9))
(br 206
(br 171 (k 7 13 0xd95a4aaadaa2af4588b134b322c512b497365262aaa92c9096d253715196cc565516a643555514a2a4f0b9192d8b93342e76e12a299961858e142cc9b29134dd01a2d6447d3345536325a55ed6e515334dd3b938d947dc305) (k 7 11 0x999b65fc9c64c2cc52b2b290b49d51948a1648b1a772726e0a7b192b2a5254d71566daa88d785971595172fe4e22e5fc9c94c2f4e8f1926f5516a59525ab2a2a56ae65242eb282a8c4355b45652b290d4c562276992be0a5e992b7))
(br 211
(k 7 14 0x13b3469dae69993746d7c8fa2a99adc9fa9260d6345533ac90d2f6528b93f9dc9c95a5aad92959692a7864d968a28ac79dc2c526ca34b2d4550d94b142b62ab799a5d96547c2cd765f98f5f27691abea0e5c4debf7b46891ab3454cc599b7374ed492fa5f693419384997b1547c68aecac97b012c56e1655f8bb6b9b6d94cca0c7dc2564b1163712b258d945261a56a5b416293b5a52d25b4923ea4d061757)
(br 216
(br 171 (br 164 (k 1 1 0x159) (k 7 15 0x70db50d2f482cb43352d434958297a70a82990bd2a23497ae14c6f2896a4586768aa4e435159fa6e22b3f53d37aa9555454f13d374eda5968b2b8662a0b6496842d76d490b2d709321750d3652d828cd5f52d18b0da0ae4509a998b24b0a6e4b66359)) (k 7 15 0x24f734acc344d5358c9bccc82866d7cfe1666dcdd8725d174693f1ae8baed334da1658c934ccb32fe4e8f292a2949516ee3377a53d374ed53d7ab68aa62b718ab6af62da86cfc86f2c868f49da5c86ebd774c6de10d9fa92d7aee98dbd7b27673d289fb64d7315765653b66886cfd1f4cd314de2aa3))
(br 221
(br 171 (br 94 (k 6 11 0x1132b3375b4d70aab651589ab49badaa112d5556db4ab24c89392e3b9ae6198e9b22aad6cc0444831e5a895155fbe901ac94349) (br 190 (k 6 13 0x26ea0aed9724d832776f59456acab116986a27330a596a4e9da82b2a8b0b14a6d96eb891a4c962a4ab3012b315) (k 7 14 0x2e54544c2ecaca360a665592e6ca649c22eee23e8e14155b6d2b2a8ac2b8a0ad6ada708b9326ca5a4c9526aa47d01a2b34b48a8cc485db55516d6e6a749708d92e4895a4b6b86ca524a4ac299262a4b86b226d1f2dd513860a34b49a0cb442c6c9124ca6eccac4a5b889bdc5920bb3caab79665692d2e1234b12d2c9b28456aab92aba31c48ae4537526825e4b92ee9fb64c95a60b0d))) (br 91 (k 4 8 0x32559525455dd6945531) (br 61 (k 6 13 0x45d271715291a4348d4c93e58992c72ac2c4c963acc469365deda2ce4e4a58abf1364a58a85b5c469ab4db2e4deda58e4ec3) (br 51 (k 5 10 0x4f9869b13745d766d97e8d1fd0b17352d869997f2713631cbf4692b6193e8598aa3) (k 7 13 0x10d21ecba669b26e8b92e8d11b6d2535142c58d865fc9c2e586599b66ba64594b130d364f91a26e8db68c94a6a259529628c725e16a30bb3f8c32ed3646a162629bac6c34ccbf938c35dc2ed36a8ac49ba34c51156392f0b518fc8b92e25cd74d917238aa3185ee6ebb2cc7736cbf45d1a859632fe4e13e7f11f61a6c8d252c542d4653)))))
(br 171
(br 94
(k 6 12 0x595b2aca9264a6c4d8b0df559a4a245b93b55515113055641f5b244d95370118636cbb8096eb323e85a2a80a92a121625ca31dc939c2af2acc735db23c915acad2ad)
(br 102 (k 6 13 0x11b41414e1324a52c42933347dc252992bf16255acc5050568992314c95fadc40542569722cd8adb149589328294ad7141525596895ac3) (br 150 (br 165 (k 5 9 0x5b4e16a49da2ea9a82d952559216a0a2f772b331) (br 93 (br 98 (k 2 3 0x8d59541) (k 5 15 0x44adac29418695aaa85a56662b2a6e8bb84b730c70a0ad7)) (k 7 11 0x11f43ccbb5aaaa26a323e89a1fab22c8ba3e36cd74592347ef648d7320285a3f7b1239da92a090c80a3e5b0b7639b66ba2f4a47d0b18a70a3e85a92a0d8ca0a937bdba5c70a82d4941a4961ac9496a5055674a85))) (br 134 (br 130 (k 4 7 0x2ec99224a0ae49dac29fb64c928369) (k 6 15 0xbb5a4655b2be912a4ac4990d74badea594693956579665b93b315335f8a9df57142d655db845f8e12665da9572454b14c937b4a9341022536c75191e5595e5996e2cd7649d152ed7ec9)) (k 6 10 0xc9384709924060a596aa5268a324e13edb4588d264ab2365598289570949584a134501be8ac9936dd6a34555455a6b64ed0f5ca26594b938569564acad305b6941556faad)))))
(k 7 13 0xa59764ba6c9bb0e8b92e8d6959711b6d0b994d450b21694a2e5fc9c2c4bb1767faf89bd7d1a115aca769b1c44c9928db690532529a88a5a2ac7324cd2ccbb12edb8588ad656514b2ecab234b196a2a86ca58aa3115acaca528995a5592e60a4352d948d73357a28592b7))))))))))))
(br 91
(br 176
(br 171 (br 100 (k 4 6 0x13d5898ab32ec26d7731) (br 132 (k 3 4 0x2636556505) (br 164 (k 0 0 0x0) (br 92 (k 5 15 0x1155699a96cd45d1d499295955f44d616a9af45897a9a977ccd9498d6458a2b05) (br 76 (k 5 15 0x34e6ab36141776d245453346d9ad6ca526b153225096b695e48aad2bd22aa7a5aa5a6e9dc1559) (k 4 6 0xb14150134459a628ad643466b69)))))) (br 100 (k 3 4 0x66a9c2bd86c50bebb) (k 7 15 0x16d5245258a30cd34c9ae31cd75e859b1d4a525694259b0113380a2a22a52c2d6554c7b6997e61901455ae2659a2f4d730d8ab915a8a9265a97242c935e94e34d765f8bb455ae172bd2648d62a845654946972424b99493d23e9da5c94c5449acd3219ac2adf0b2525cc5501529014560ad1)))
(br 181
(br 166 (k 7 14 0x14991905b1ae6a9b44e114968a0284b3495a4e2554991a2ac903b9ecb7a6cbb91ae618c95a46bba988ad947b27d415dc809155ed4d062164bae4a13154642c9d2570131566c714f43d4b4ad315650a4c53d4ac77a48a4a62c9292d12e5018f84192ed1314c957a5ac324e87927538cd34602bf21e615592fe4e8ba76d3) (br 95 (k 3 4 0x2c4adb15011471f) (br 105 (k 3 4 0x13d42cbb16701) (br 97 (k 5 8 0x2caa9ab33719aa4afb411a256cc52d15ba0acb3d) (br 99 (k 5 15 0x2e255a9ed3a0aafd05315153d28a9ec2c85d2c53e62a5a7b172828fc9cb3a629eab73b) (k 4 6 0x98a2ad12f470b149bab626e62c9))))))
(br 186
(br 166 (br 107 (k 5 9 0x43c53d3b87dbd574ccd31428ba5641531689c2bb1a25ca5315) (br 105 (k 6 10 0x16a2b697c995b696af1f4cc1729a9335b4ed2685c9c525814d51f4ecce5553ddcaa31505f2bda2809c264942bb) (k 7 15 0x23e85a5693a664a62a98b44a52f4e122a82b242b4bd3160248c97454b311aa55088549cbb11a974545691aa54c5a22676f19d5926687a5295acb014c572455292ed92c710f70a024a4c529d924cda2bf15a5a98a5c8b1c7cc9b06b1c9c4d64ea7c2cb1cada2214772bd92c3))) (br 138 (k 5 9 0x2922b50d5cb1cc32fc5d8b917d7e4c4b961b2456afa53d359ea1ad1146345165da66d7) (k 7 15 0xbdaa6a794999ddca7a6627b41c2acc8b8b99aa935b2b69eae6566664ce77310a0dbdb7216972aab3c9d8114258aed8e6197e42cbb649c21c2bb4cdaf231739eafa868c730ca9a8285a769bb4d2e45d0b26b232b6b9cc450a9498edd7769)))
(br 191
(br 166 (br 107 (k 5 8 0x45a2a66ccc99a174b14a8aa630f1358ab4c59d5391a2ebb) (br 105 (k 5 10 0x5d92a47dcc4b9774f2cc2757270a12ad2a286a1642d768aa2eaca02d11595262abf) (br 95 (k 5 8 0x40515202a894f0938470942c522a53a5262b24d1) (k 7 15 0x26456a1a4cd412ea6a3aa6227e0a48c6d25c8746b44a518a52b84bd0995654968a1280b348293398a2ac91163d9013151542c8aa168b2eea614238972a51365597c5c9927b456662e4a131546315312ed061d49d31566c7)))) (br 95 (k 5 8 0x404c50d78a95b62a0219e66852028a909629c48a98aad) (k 7 15 0x918998aa62b98f2a4ab285b44bd14938646b48995a549ada2ac52b698b24d4b2ec28366895a4056728a9dd6d492e901554d12025cab2adb28a55a8a4ccd271663190651cee1a2673ba7b1c149b3aa72352d0b5d898d4e6658d7354e1e5cd46d71a2194d1389731674f0bcd1c4868a5ca54c8126555ce3eb12ecb99ae9d12e3d9670142d5ad3)))
(br 196
(br 166 (br 100 (k 5 8 0x4a8be86a74a721ec50a2538d1434c52faec869a315) (k 7 15 0x18b2918b4956463986478ad699ae52a6410a48c04c52a280a5c33aa3152cd3252499468b52449965545948a4c2d15133010922c9854ad114a5a869a95762cd315e97e6b951689491e4971ed8aa117e939a612ebb4c63eaca0a87b842867a86a62384d1b694e4f53b4c60309)) (br 100 (k 5 8 0x3462a336464353d98966952469d9499897c5d98a83) (k 7 14 0xa127acea62c8b450d17b6d2ca5ec04b3901a7d645055348d5f60d6248d4b47d415660a5e91f4150f708b1384b34914a8298a434c5565495895b4092a4888d688bd1a369565c27923e43531c893d4c5054a8b348d31b693580c248fa4e87868cd53bad8d1436d2176d13849ab14cd30c4d45f5d946d7918bb4049d528c7344bd384d35989aadaa4a7a86b462a99)))
(br 201
(br 166 (br 100 (k 5 10 0x62972868bb1ed42812eeb9b963f1545d94f3110a4fa770510a4c4d12e63ec3) (k 7 15 0x6b98aa10a534a0ad138462a1a22f6d64461a0a4be65a270a029918ac2a1a98aaa42d334046918699415a270d64a5a2a275155449dc050b699867088ad55854059a28533216790ff556391542d01688aab1caab0d8ab90d7aaa1a30cd734e027089763c4f5871f68ca447d334a5264e976275514cc754a50b2ece24190b5c94e4cd1f4ee0309)) (br 86 (k 6 12 0xb14549d404a0a0a9a97a7912a5909d31cc35994a91a2a56d911873717a83b4a644069e98a6f5918a8fa16564bd80c248fa5a4293a454974997ab9) (br 76 (k 6 14 0x629a2971fd0f28c5085d11d0d53d334ed6642d0191864af2d1555598a8559427f2754ac72029ba9e8aad236ab63448f2852e52aec5292759b4c91ab6d7) (br 56 (k 5 8 0x21ab94242f5054d4f253cbf26cd15c90584e7482931505a95c9153492326a70acca54c613b1) (k 7 12 0x1a45f986b4b52b92629eb246bc24b3a6e98d643f92e25d865da3c5e8c35c90d4dd01ac8d7848cd4f593d92b2554d15c8c564a122aa479a2b91ae61c249eb250a424d3172d126b552ec1a2e45ca15591a509172c910868ae5591e50918ac91723cab230e124f592851a9273354b2ed151723c93d64a12aca14939d)))))
(br 206
(br 166 (br 97 (k 5 10 0xcd28a98a6aacad252652d12030925a98ae43167aa2a628691568972c9) (br 107 (k 5 8 0x2eca58c542976669b49499a7b14f45d772325315) (br 95 (k 4 6 0x101334e122ad1324a4992c5) (k 7 15 0x27d0b4ca6a46a0a84a62d12f447d2e98a46e1132aca9280a12cd24e54e468ab245d8b9408aa56a0a23ed1285092e52e41481424b9324f62ed019888295a672536f45d018a89d31566c71495e992455051224a942974c5a296969565095692740531126974557225d2745566d3)))) (k 7 11 0x13b23e87a4f772e6bbe14296b96a66aa4d6c9ba4ea494f9690b4268a35e76302b9425599ac8c669924d4c9638cd605276993561acc52d27998e13463e9e8d335e0241535565495d91f4f5933120a4ca6ad4992bca9315))
(br 211
(br 166 (br 90 (k 4 7 0xd1264b6da55921a98adb09324a7) (br 64 (k 6 11 0x4344c992aca8434acae114eb6c2412e9329cc5456aa456da30cbf86ae53118a619a64b97666a2b01) (br 51 (k 6 12 0x99b44e1334c90f65d886518c641a46c7282858f691b5c5090612e98b452a6b9154055a40572d32fc2e5264f531ab9274ae92324c557a5ac3) (k 7 13 0x12b434b9d2468a12508c364cf531252414a568a1250896a9535414bd5c92734d925657321264c1493a7a95a5ac34c7a63319a62825d8a80a6452b2aa2ca494d65096889942559508af4b4405869925a8093a53a9480987055c8d32edc22ec8f96691a1e95b0d054c59385)))) (k 7 15 0x262b92630952484992a4ab242549389332cd8358cc31dcc299486b448fafc64a933de2955405492776d2f45fc352d4f7b2850b11a48d42da248c8d5dd0b6288b28c3498c8333eb992eb36393d618b36990b48dae22aad9674f28ab6a5aa4e1496dccaca6ad14f762992828297a2b6b6876419a501b48b22949aacc80c8d152ee61da5322ee91c2d1f40461c557242d1f4061228a9ac0533456b2ad))
(br 216
(br 166 (k 7 15 0x14927623505a4b5222a8fa9595516525250521b29ac96d52612d10bb949490c5a4a6db9425514cc0442602aca049ea1a34cbd2fcd7344c5a4869d48bd2fcd7346124c6b2a113a538d194932acb848f99a4ba2a9390b4546691599a63012028ba744097ac56394e49ccd384d127d7e33499c55ae23f414ad314b586b90cd2ee6687a2e93933958ab95f555242a9c25cb14a1436824368a9d850936bb29e62c9) (br 56 (k 5 12 0x171414a0a5a98ae4aaaf2b6a5a98a2a690809a323294b35df32416f28aa644dcd791a7a98c2549) (br 86 (k 5 9 0x5296691a2a996a44568296a62b924698c248aa6359) (k 7 14 0x505a91af0922a98d654913bb699abeb24619ae709928f10b40577529662ecc55bc9ac2c9ac064626a66adf9932579526b65e5598aa649698ad4a123cab2a49922946d2ccbca935b25a628d15d9866bc8d154c8d4a0b528493b5053164a924c6b224e66b06bcade4d61680c8ccc992bca935b18e61accacc553249292ac9492cc9721680c8d5b455325d))))
(br 166
(br 97 (k 6 11 0x4544cb14a533447d99405324c527a491f2bd655265242d014a6b2d113253a9280c245955752493c7e8247e5647e6a988c596ae43150a29cee3149b2cd174c4d12e4bf8f95ec9) (br 107 (k 6 10 0x10f2168bdbc13d173334c99946275a62f89d52a634b1012054acd16791a568baec2aab94a50256a0b15) (br 105 (k 6 12 0x33666a88999ea4c22e5cd2d2725d27290ad5c932649a3150ad6897255549aca5b0b22e5fa7455d8745d7b4ba2a66c044696a5ed2d508794255abb) (br 95 (k 5 10 0x52480ae50938440942c504d916952e45f4e899ac68b43ca35398ac9116d1) (br 99 (k 7 13 0x79565492164faa69913294973416924eeb298b4486a02315014c8974c505a489f42eb2a112a38906a493333603092164cd294ad654c52d2666b808833f8676150145d3a25c3da058ab90b92853a22a4da8576c9) (k 6 15 0x991733695a829052f9494a5091a5735652e42d298a94998b44a51236294ee12f4565496890284a02cd2128b86d4091f4355945e6282a2ac9))))))
(br 86 (k 7 14 0x9d404284bd389224192a809a2790f2708764a964a0ab6c294a34d66406465b62a56d9117b3717a83b4a645b50d4069e98a6f590ad984b1276162957725a5ecc63e4c47b2960235cbd8aae447d33bbad242d015290191a6309) (br 56 (k 5 11 0x86ae48aa7b49424345725094a2ec6294297ad84db1ce1344cd2fac319ad7918c730d665262a99) (k 7 14 0x2935b2ac2e4a1324c64353d3c90d6894ac7136bb105a48f2ac8d15ca12d727a9892a5cb0c709a2668d18aad2ad8da1c2c511a8097a7d23ca14b94a4355329eb9a92aac8c2acbb91d6c5ca9417a83628fa28d7250a5c2c4aa9391f4bae6b36386d0faaaa924ab349d5f52d4f586344a1294b36990b0d153d7651c8dae99)))))))))))))
(br 97
(k 7 15 0x11f29c91a3f5b5b44166a4d8792ae1627a968f698d2d812ed156990f125591e43ca5b295a5b62658a66c0485a4647d2d2f4992489d4a501be896a3e3db1cd7b3898af52d87ae49f9762ecc7216ae336ca49cbb8f9294d5052655ed1)
(br 109
(br 108 (k 6 15 0x10b3121e449286b28d101124a1ac8b42346d286b251712450299cd1a439445d143414a42b31525d8e5594e4d8c76995e5e96a9910d5f96a6990b5eb848588970ae4404a7639a61e4d32ad72a5) (k 7 11 0xaca0a25ca346a52b4a247917a5998a94a642245d82a6a43e522fcd35293226a5754c8ac2d7ab92fad291a82ab2b48c535cd32f6523153227498c7d295cb8462a021064f49a31626236038930a5aea512b490118d4053246c2eb2a1))
(br 99
(br 79
(k 7 12 0x5fd6b28c69a1628452b6462a16bd5cc94c7ca62948933822d322e94ad9214f634d0b274c551e4c214bd2bd1634c6c9727b1726728e7619c7b28e1e25ca52246750eb46c97a4a50b40453b5853bf923224ce132a0a52d93450948cf64254745)
(br 94
(k 6 15 0x44d23136229a69398a46853a025fcd49b112d3316a6112d349cc5b284c9b294c04b985e4c405a68590162a4fad22a9e93d91a5293a7e54c8d9a90f404a198d7c8591a62a4f2b2da84a6345)
(br 76 (k 5 9 0xe6a12162066a93a2c7b2cc50a6c6ca5ad308d42d416ca5a22542ab) (br 70 (br 132 (k 4 7 0x9529c4ab625f8e24c50d53a956d) (k 5 15 0x11c529646bad85226268a951525c7b4a8a528d4e41b647114a892448111234ab2a1)) (br 130 (k 2 2 0x212a5) (br 82 (br 92 (k 4 8 0x4a5b23490a849e442d052d) (br 132 (k 4 9 0x10b5dd412ec4d1c4aaa829529c42d4301) (k 5 15 0x9529d013caaa28a5a29c8a29e82d9205692442d301449b2a120250ad2d1))) (k 3 4 0x1a248a1329)))))))
(br 105
(br 112 (k 6 11 0x43d134ec5d87aa593d66d5c3999a772ce31a7e4589d598af24cee2ed7e4fc9c9f89e44d7639b5c26e3e93a269f8b99d99a97) (br 79 (k 6 15 0x10156c2771f4fda722d2e3143b564bf9387f8b9ae5312735d1729dfc6898a599ec468ee3c9424492626d8a6887b1b56a15c89295335f99c8492ea30731549b3b9ae8f) (br 76 (k 5 8 0x224d9424d12e4b308213a8a4785c99d6b4b89b6baf49d) (br 73 (k 4 6 0x4bae4af142bb334518b947a8abd) (br 70 (k 4 8 0xd9424912cc448f2409222261250af4d1) (br 64 (k 4 5 0x285090bb5c8bf84922a5) (k 6 15 0x1722251534ddc448e23c92250ad247d334557284d4c80ad25c94365112388f248942849730b172488bb28c9735c8f2bcbd6c9a2614bf84a94425015eca4449b27b22b05)))))))
(br 107 (k 6 14 0x62936810ee558d22ec8b26cde314f6112bb2e497498c51dcb54ed02e14142ad269da5a6c9429910b43c5d9fca325c795c9426897e66a949fa66479469f13e2e61638829425c262936bd) (br 104 (k 4 6 0x23c97234990d9438fe4b942ab) (br 108 (br 93 (k 6 15 0x12e458e68d2e419d575aca3af8c625d3647d179a897859234ce4ea5085a254a38a645388f2bc925b591585554f6fa26d160e2a2a1ca7b3af449c97aaada958b94c63e2361a5b612e107f2bd4aa1) (k 5 9 0x4584e4490e28d5657a345dd8954e6aaf98a93af44d61e254b9868af49cabcce3ee1)) (k 5 12 0x27a8aa64894254280a94bf133449092aa895dab2e1156b31295a44b9135fa25c2384bd4c942c5))))))))))))
  · exact (br 143
(br 109
(br 106 (k 6 11 0xa72cc2373a09a8d33aa6ad6622d70a328b12ba58cc6aa8916d2f6627d14e34d7e5995258af2526da24f5d5b459d3662950c319a97cccfe1fd0b5194741d272fda6b9) (k 7 11 0x584a6a82a12e4a0b749983b8ceaf22eae2bd871ce96a38167572b8ce8f69cbc2f57119eaea38ee52d4e142dd1731515253accb2cc6722178524c69cbe9aa327a5cc1cedf535ed8e1725154e3b89b4793ea3a585ea9b315044795364d662c4c55fcbc2fc77a5cf5a660c732f6b334e4f07))
(br 105
(br 106
(k 7 12 0x5fb84b12449b11a1c248d269a66a544de929cde49ca936d58444952ba9625356d5f9365ecc42d555b08b19c8d92c6828a8b726f3b2f662ad15d5b692aa9412d69a53672574ad2ba5fd34bd988972dca320e51a62589fe2ab9)
(br 151
(br 158 (k 6 10 0x55d6753c1bb6763f06c9c6c5eaca41dc2a6d4ca9acea3dcca4b0eb3a6f3b149b7a76b9aae55ea733) (k 7 14 0x13baed04bd2a22a2a0b749bd849bcc6bb290952e4c5ae97a66b24e11a2a89bac8a72a48dd2b59d34549a2df45ea5270dd43268b6d12e19d2925d1e25d4653d611bad12fd6e60c5291a63384bd83d9498a9241c9f16d524fe3a976b72daa4a5ede54c4b9615b93f6f339315856d1a349498a4a849514244b7494b444c4e1c691256e52adc29a35256d292d92ed7f4d))
(br 131
(k 7 14 0x515314f49ca7a4f54b3d8aace5315253346d343755d9ca629e85554a649c339525454f531a6d9451962a7ace9e9732fcb14f666292ae9c54d32696add04526ca709925894952d5d9ea8298d1ca6aa22da4ab84c912a64d34bd9e8b2cf68a29a70cf68214b3d324bd2c66353)
(br 141
(k 7 14 0x9ea64e12da6eab6aea924f6cf4d24eada66c7af6b3ddc9994ba0dc41bb855754959e9b6529255ef6c78b12fd8e4e6cf5f0dd9caaaa2a8259d5d9ed1c49ecea7a7a13eb749d67a58ad9bb670bf2c6b69e9bb7da3ca42db4d193830fee12eea3eccbd5167a17b3d52e6353)
(br 156
(br 86 (k 4 6 0x68ca5712db4115b94ac45992ee1) (k 7 15 0x534b32f663c553137464962a30b3688fa535425f9ba1f4bf5194c588b93756e5d14d42d414a56e649c26722a989ba8594d4c4dd519c44ecfe58a16324b1519ec5266607d3f8d25fadc771629751a14a5a7a6697e30c7727cc925d468f1665c861294a1505ba99))
(br 176 (k 3 5 0x6697e9e9474d) (br 166 (br 81 (k 3 3 0x2fc4f97aad) (br 76 (k 4 8 0x283556156d1e4cd15aa9cf549) (br 71 (k 4 9 0x9312aad1e4bf334216952b4dd4dd6dc2a933d) (br 66 (k 3 4 0xbf0fe48ad2b7) (br 61 (k 4 7 0x3592644ab54b0935ba933d172a49b2bf) (k 6 15 0x17b572fc9306125d153f8ea5d926216955b537375499e8d1374b9a599a5fadc3355b7f27a5f99a4cc8ae0c35d2c9bada6ea933d334bf5b99c4f98630d7e4987519a7f2ec932fd6e71)))))) (k 4 7 0x153524b2a7b411d54512e932830b))))))))
(br 99
(br 106
(br 104 (k 4 8 0x14a4e95ac8b069512a4eafcb1) (br 152 (k 4 7 0x4ecb72c457d27c9aa29dafc5197a5a96375) (k 5 15 0x912c4526bad6b1a268da545414699aa6af2950914a9f46ca9258db5612728a975614d958682ad)))
(br 131 (br 88 (k 4 8 0x13d0a3afb062dca39dd94288eac95c4bd) (k 6 15 0x8d051d955366ebe0fe5dadc9bc4af657e4e28efab8927a0a9452b0651afa66ae2990b354e7a23546235275f99ac909f235465f99abd)) (br 141 (k 6 13 0x14d4a4ad282949429916e1f51a62a8c57e7295a4f67141c28fa535292f712e0b4ab68a0e147d9398b3d18acd1415752928a62b10bd5b49f31546bf) (br 156 (br 86 (k 4 5 0x265295c4b8946b117e51a1741) (br 81 (k 4 7 0x27ac93745299a892e42350b64a824ca84b1) (br 95 (k 0 0 0x0) (k 6 15 0x3353d2c49da6631a464d976618b330cbb1d8dd108cd0843be093d85adc58a7a084619763b42d6e03b5be9c5b8844cab6a6c2c892890b3e9c43364639a666711258858a667a7b)))) (k 6 13 0x2de4c93e9513630e4e85cf4a3334672fc55451b7682a48b1989412f67aa29152ec9dd9c6ea925d12a6b1674a8ce792ce8a93b8328ccd1a204b8554d0b0ec676e867b6a933da6931536c2b7)))))
(br 97 (br 141 (k 6 14 0x1ddba688b0cbd634aca0d4f2e535414a78254d4bd98a32d74ab71b2669bb6d2cea9aaf5f12ab394d595414a4bd9e962282a3a52af96c975f99b270c8b4e4fa655fa0aca274ad5753d376522c57ac5) (k 7 11 0x334bf0995792e518972ed4b334a32fe9ab7097aba8a5a9572d55a324c2b75473917e16b273999a334fe52cb5335764c5574acbb58d46d502b2ec5d9fd6e3552e27d5325c772a65dd1c42daa54cdc28cbbdbb8eb7a582b12ea390c4f6ac2dc991dd2e8596ca9d2c2db567f123dba8eb3a8eaf2f)) (br 91 (k 6 13 0x5c8b3649a28b14b49d57499164d91b59a4697266670a76499a62a8c15ad54f4b14a5a24c9c25e831d4d3328c4341c68c5523648ad3459a454236825097a68c1d8abb) (br 89 (k 6 12 0x9d2f47096251b542c60e8d9aa356b6d13241929583a5e518b12f55ac525e8d8954c4a315a54a172f085a1d5a5eac5aa5f856b54a170887534bd3859a4bd1b162ad24f076889928cad41d8abb) (br 87 (k 5 8 0x11649c1c315c252ab4a30bd5684bcbcc94c8a6ccd2320c93839234cd4532672bb) (br 83 (k 6 11 0x25d830e71b22c3395a978cd325168dccc399aa99a3763192499aaa325e95acecda1618d9b42ec641883d04c79174d2f645cbcafe6c41e5e4b998d54bd1ba9825daa6342d46bb) (br 81 (k 5 11 0x6aa6c25daa58ab4bd2848591acd142c91925eb142539168d6d2e5924997a529aabf) (k 7 12 0x55d269193697062a4e4e25d4941d36b1a46731074bc4f90e27d6fc7a567b26ce7330e12f60e3855a669928b1426681f10c4f337264b9160ee2792e9326ee618a7bb195799c6c5e9a259d7751d2725e36247675dc9751d37978d13267256d4d45491d9d7724641a66b1cdcb1d1c4994d99c9ca99064987f58e46976a88f28f63132b897a61549a6ccc2c5aa5e8a1649a26698b2311631a0c2d5aa62a4e0ebb))))))))))
(br 148
(br 108
(br 141 (k 7 15 0x1329513d2f172b1302a5a2aa327aa68d18a9279896791afc6294d2b52a2fcc52f4adadb225c9bad30b930cb12f499a19854af4a2672e374bd2e71226451a2aab2f58a9a94d48dc2d72629e8a25289f94b3d534bebb26a2b4718a94d2b47193976564952c5322aa58a629ac5546c7) (br 151 (br 76 (k 5 8 0xad25493a7e95cf430cab629ae5d9630d27a6d97745) (br 86 (k 4 11 0x17a5c96a62b4ca329cab2bc98afcbb) (k 7 15 0x6eb2ac6aeabea7a3761b611a29e9ba344954f4dd29d34988da529ba490d398a7e4b94a295466e9749892e3694a6e9335199c4b946a68d335cb9988da28cd7325ba7124e999a62634b34d33519eca692a86a7a6898a28ca72adba85))) (br 76 (k 5 9 0x123611c495081145911c5ba8688a9c52a12ac718eb12d4c512a58b5d5b43) (br 86 (br 176 (k 3 4 0x122bd384a5) (k 6 15 0x4d58e68ac48d24c5ca94bd384a72164eaacaf1c25e9ba9eb5c4eafc4f84f58ed160541244bb529315e8bb2f5c34d)) (k 6 13 0x35c58ac26e8dd5e91aa68d7418d31527ea593cb195e564bf998d7a59cc53a1436e7e698dd3aa7697)))))
(br 157
(br 111 (br 110 (k 5 12 0x22aae92b38a8ab3a82a310268d65312bab2a8b4b14687a62a2cbc68b02a0a633d) (k 7 15 0x5849d4c58d2b4bd04e89944e1470a833d53d6162a622c5592eaa1ac33d4bda2314bd31d5b5b0568ba54a7c990b39eac58a988c55b89eac2c54c57a648a1ac52f68cdc2b697146a2acd154fd8a988bd63992a710ac68da4e8af5698e2d9315857ab9)) (br 151 (k 5 10 0xd12ce4c4dd568a39eaca172b124cdd5b932a2b4cc3ace9397edb) (br 109 (k 4 6 0x1632bc588b1649a64297f39) (br 95 (k 4 7 0xd328c2c58e7099268ce4a1a62b7) (k 6 15 0x2f58f630bd63c9ca717aab2bc57a8c699ba18e26926b12d4a92e4e1374d15690a1418695a5cac2c737469b2533392aa48e56a79ba375a627b6f58ca31726eb4e86b094eb7)))))
(br 94
(br 110 (br 152 (k 3 4 0x1526da9c36d5293) (br 168 (k 4 7 0xdb0a3a194b565be29f65575459791281) (br 184 (k 4 8 0x13f56d02c4d957d0c7b0d7545) (br 162 (k 0 0 0x0) (br 200 (k 0 0 0x0) (k 6 15 0x9e9b4c74cc4cd3f53c89b0828e869ba9c751675ca4c89a6961ae8c92267a1b74346e2a4dd674f55d286a3ab2aec57828125e6dab22267a8aec418681a6a37a1)))))) (k 7 13 0x51b84991928124464cc410ab0cbd1e4c561214b3235be4ca24a6aea8a9b90f4656456929b0f2de6229c69986831c2b0cdc3ce457d1967aad22ab2992194c9308c9488b2aba9a82b690f4652ca9ae44c9989755854d29aad216b7bcae43c91a322adbc93d326c20badf12e44cbc850caad2dc4189b1b70aa22d35d594650891488932cf48d31256de562c5))
(br 87
(br 185 (k 5 8 0x6927ea193270ab4146c734e865dadc34e4e53853b0ce1568d34c887518d32ed6f2f) (br 178 (k 6 10 0x1a7271dc8729c5390e63a8c1a6a0972dd51ce4645a2628c92a5ba5cadc34d232cef656d5f52d2b4fd23b492f4c4db4f68a374db34d46df) (br 162 (k 0 0 0x0) (br 206 (k 7 13 0x2ec2cec7384d32fe72a317e5dab4b716f4d16750d3d698a35f9b72f2d2519675c92bbf97759eb628dba53b7c458815696e5654b5f5755449fd3464b0646d765e5853d29add9c8a91b58d1ba384ad629b669a8dbf81) (br 213 (k 6 8 0xad26695adc6397f4317e6d9772f27a48cb35cafe5eca36eab6df0e150d5a1a7435b8ad3165e17eb528d7b9c859b14d336d8d171629b669a8dbf81) (br 220 (k 6 7 0x52cad2dc6e95a3754739131aeaea4c69a50d5b5367b2f172bfab628dba538dd5a46d634978d255a8f02df) (br 227 (k 6 9 0x27a2fd4656ce4b71464d53d699b74313d6997e2fcd36dcbc36ef6cf923b4b1a29cdb34d46df0d336e864f6722b70d4f54d97836a9b691b77b0ad629b669a8dbf81) (k 7 13 0x2ec970b3b1d3734cbf9ca9aa31c24c93ead10b69976b71372cd6723da628d7e34cbf6dcbc518b328d72bf97759eb65a4a36e8bb53b7c6e9727088b2a245a8e861a7435b97d535352b73d27add9c8a195a5196f0d2b69bcf49ed365e4d56918a6d2e255e34584ad629b669a8dbf81))))))))
(br 99
(k 0 0 0x0)
(br 178
(br 59
(k 5 8 0x1ae619a6b714e6ea8d1b162528db59b7c5196e3763649cb7699b614a58b25be85)
(br 52
(k 5 11 0x388ba6eadd751a244d353946cad9badf28caaa7a989ba12b2f3754d37da285)
(br 45 (k 6 13 0xa1b1224aeab09c29ca9ab726634e862fce1c4892ba8b9b0a9a9ca8c69c6c6894a29d62df27a374c336e5e2dcdba1a7212e43cbc9514d46374d3386362c4a52e4dd24ed3146c936dbe85) (br 38 (k 6 12 0x1a6b717e5b892baac2a6a72a317e5998a70c6c62b7c5194e4f462afd6e09734d4b5bcbd4321eb48ff1b09b5bace53a8d866d846b4451b25be85) (br 31 (k 6 11 0x272a6972b71ecdb11e33cbc409c258a8c58b7c538dd8d8b93469aa19339c9694cd0f5b84b94e1baef691b57b43dbe2c458add671ba8729d4685) (br 24 (k 6 13 0x34c538b113d472f5353928624b12baac29ca9ab71c31b1a252962df099c9c8729c2fd4eb399243a8e5ea6a724c54f50d395356e324c52c4e18d8b92c458b44db1ba5cb25be85) (br 17 (k 6 10 0x9997e6996f4327a6e946adce42c56f2f1a71b152529622ceb66e94edf2eeb390e49d331a6a329b0f5b8b0b24c5374e18d86d2c691af6b49fc64c3c53a8dbe85) (br 10 (k 6 9 0x125755854d4e45c939589c2b714e4394b1c34d29b615b8bf324d31a6b7a189eade72851922349d62972325ba6bc6c91946374b929f1e136b715c9713687d5868e4459d6cdd29d26df) (br 73 (k 6 11 0x2e49394e2e56f2f0d7172d35bd0c4f4a72e4dd5bce49ea6229e865baea1bab9b08b92748d294e1a68dd9ca8c2c58a708b7314ab2cdbb1b166588c52ceb66e94edf) (k 7 15 0x3fda57b1b44b94ea31a66d9bea6c3d33166699b65f8d32fd595b8db2fc5fadf4e34f2e2eeee43ece5a4a343d2e43d33938bf53e3c28d766d97e1a269b745dd8459cf56e0b73fda458a8d0f4b8a1dec6f96f0f4ce4fab0a39793350d615356e314e13763773))))))))))
(k 6 13 0x15b2e4a737425cd76993d5d55d514d12b58a4f61693cbcae8dd29e9a536c2b70a3264b72b7222b5722b4b76e8db2fcb753d0c5cab6539c26e9675eda71b)))))))
(br 138
(br 145
(br 95 (k 5 9 0x4a9af5729aa485ed0e6a536831b4e45894a5eab46896262adc4cd3bce8b92b4d9ad8936b97ad5) (br 97 (k 5 8 0x912825689348a8c2b5563a9325eac46e965aaa1aa4d64578d14997acd) (br 111 (k 7 15 0x2944d5023892250939b88b1abac9d3d855ccadba96d4dd0d55489d6985277732b489cf8ad22722a31a234549314ba3691a5697a554bd5256dbaac44e5babcadaaa93f868bd2c4d5a4d64525559d899294c9508c52ccb74986891256a2d3f28cb35797acd) (k 7 15 0x354d115a6ab34c514f26d4653e36b71aa5baf450d4d5682b6829ca9a95564cd15a9cac56e285675646cac4cd2f6363653b16556686a4a6aa6a728de0ca6a73332721de870b5186cac4bd335aac70bd5694949d411a3358d8ad345aa1a3492be72bb))))
(br 141
(br 156 (k 5 8 0xdd16d9aa8258531b2a844c4ddb2a4cb6ae26a935cea9a9e9bb49) (br 152 (br 169 (k 2 3 0xad52d3d) (k 6 15 0x13f0afabab1a195d57d46574bda5a7e56e7b35624c92ae9f93552d49afdc450dac2bab1c89494cd55c1aea17eba963434fe6b6517552eba5771a30cc95c54b6e9851d67b41)) (br 154 (k 6 12 0xa12ae6c95956d42b296583db4b99b2b2de46454238953c0ae21c4652244db1562a09a3490ad589590c23db3244e0542488a12c447d08ab68855e9c9b60c7516250af722293a76e6833d) (k 7 14 0x19d5cd57aaccc2857eb09a2594b73554d5646adb4c599d254b2ca322b09ab5959692a6abea9d0c3349d5754da49ba55d65366aa5c6c2584a6d24dd99d043358618ecd6f9735d8cd2cc66b1e673f0a1245a164561ac8bd55d49a69495754da08b0d654d506673d))))
(br 147
(br 111 (k 7 14 0x143166c3f0cbb09536cb1578bd24cf2174894359a283432cd6345859cec59a84458e65da4cff8d166399162e65bd5a7e5cf261cf0e354bdc68b9e4c689ab8de18b35cc41e4f3e91306a1ae65cd8150d4d595262cd42525354c57b7b15b49b463194151e86b9841aacdbb18d1282d559d5c3b97a087508ee5edcce6298c6c19062c4a535566c7) (br 131 (k 7 15 0x499369f59cab5ec66a2cb990627e41aced9b1af629a9aded8f0d1a6a829aa7c8b99aec99886499335dacc5dadc2cb556454d17f41a18a650cc650591399414d53b9983dccc631ccbbb98d54f450ac4bf59b1c5097a499414d66663d676c8b14f4bf63b4c5454d5053ba1943c988b1fd26398a725c8327c73b19a65ed66db) (k 7 13 0x31cbf30cbd1a65bd596389eab333296b187f5fcc7bdacac32feae137abacac32ecd3b58bd1a34db0adc1b2c7a095e5ea9a699861559d97aa6b1cbf34d6f4311a334bd5cada1c54d11ac8d461a5055a194c95066269591325a2d5)))
(br 152
(br 155 (k 5 7 0x51d3b2f4afa96a994b9db549da86aba0e322b16fcd42af5d376eb41) (br 159 (k 5 10 0xad55cdf30d434e4b0a722f5aa6fb6c365766d95e61ac29ca874b26b3d) (br 153 (k 6 12 0x27ac735c64aa69da83072b45e95b612caaf95a2c256aad5fa0d0cc893b64acb391ad5d73a8695ab693b328a25b51a64a82d5) (br 157 (k 6 10 0x2cc589835197e9eb1c6ab6c5ba726d8c76adbcab95a57a725bd2cbf947a18dd9cb4c56b1a5e9ba6da7adf) (br 165 (k 4 6 0x14f353256b5046caaf47) (k 6 15 0x165574df4f595626de9cd7d355ec34c6db7ef6b7d1c2f735324afd9464d1cafd0686b5d5c9ed4c506874f))))))
(br 155 (k 6 10 0x534a6d24bd20e6aa86d955c6cb5c579b2508ab9b2a1b697136579628a153c773148941e922c456a9acd68833b7d070d133d367b35) (br 156 (k 6 12 0x1a379172604d150db44c99a46adaa6d2456e82b894d29eaddc4a0e153554eaece955376ca3755b1a3559d8b6cd4d55369333) (br 157 (k 5 10 0x2aa9ea92b73544f58b07099a970750d4da494f50d49688a7344a8d6c3469b499ecd56b) (br 153 (br 106 (k 5 11 0x6c95a5eacb61123492c5594d429b49869b256d0458ac253692d1) (br 131 (k 6 14 0x5945090a4cae248962b6d6468ada245713469335149586b2b2d54566ee56742c4992beac33d2e23353d566c268d3455d0e50cc54d4b7558d34c8ddb8a9b412cac78b0cf4b13358e31d665256f53) (k 7 12 0xb1325651c4812854d185436be55932a6d0455b3a698fe6bd84364a1a695e5e9732f59db09592bcbd35c5ed36aead28653575b297a3454da496529b49b0852ab23189a5b54f564d25097aa4b1c3189e518bd45b5eaeb7))) (k 6 11 0x3554d0a6d253d6f9aa151a498ab6deca9d5d4b83d1c5b59d4f579207024f4b9524a11c457e7aa4ac72252c58a970768a83430a1b69436288395ab13354b6884cd0d4d2b6b6c1e7b3f)))))))))
(br 141
(br 108
(br 99 (k 5 9 0x4fc9ecc49acad23262318e23f93d2f66ab698abb0bf9aa9a98a82282509629941c712b67b27) (br 107 (k 6 12 0x2c28d384bd2c559554a0a961c34997d3458a8259553504dd958dd17ac597cf453ab641d76a5d146196234d7b3126248c85187024c45f5d95b176bf5669735) (br 105 (k 6 11 0xad9baabd24a98bfb390ebbaaf3d514ad8ee1775ba3aaebbcd4bda0e3baee52eaf310bf3b93d262a0e14a6aeea3cd53e27d35c789eabf4d52d4355535b3c9c83aee41d7627edf33) (br 97 (k 6 10 0x2fc50656a6a6a64c9fa970f98a9cb3862a9cdd3448fbb9dc62a8a52cbf9aa57470ce5f93148d0ab7a9757097cc5414f7264d53db3862974bf2c6fa4c4b14d4eb27) (br 110 (k 0 0 0x0) (br 85 (k 4 7 0x1cc8b246672b48f28c93aeea394ebb) (k 7 15 0x14714a4492a5c98a28a1c268ba3e97c254c52e50e671bc41f1e49b569f12783a3c3164e83827a4cbb26ee6d193141f06515354c4988ce4dc9e864aec641c772deb49774711757999495053551646bf10aa58c559d7751d075da8cb1b06998bd11a8b49946262d526a93a94bd27d76a7)))))))
(br 153
(br 171 (k 5 10 0x18e5b9665f9a634d123858a34d26cd0a4a2c675f8fe6146354daf6f) (br 94 (k 6 11 0xb1384b0a8438692293072cc89ac870d958fa9cf4244e1a4d3458a7b311225c95a628a9a9391204913867b351524f5315257745) (br 164 (k 6 13 0xb7b14d5334b91a26b9c262afc628c56badc62acc529525c89ec1d694c56262b4c988d72fca72dc464fcb3b98b7c78629128d4f462b0acd1f8d3384c526935384c5508c551d072dd26bb0c55d8eec7) (br 73 (k 5 9 0x15327cbf29cab09f69adcb318a83b2ebba8e5baec5b96641d7f8f) (br 199 (k 4 6 0x5fd957726250a1cc718e77) (k 7 15 0x9ed05911a66ecc462d84e116151d764496251541215895858a4e95f534e11197b2b2afcad3f1412c576c7b98bf2dcb334cc7d58a527ab13873aa11655f9655b9666996c315627089ecd5315346ea8e5058b651529ceac62e75426905893ed72dca72ccc734d4277))))))
(br 163
(br 171 (k 5 7 0x4d49aa92a9cf53f0c5619ae69cbc9ea925b5554f4dbd266a56e4eb1) (br 94 (k 6 11 0x5956d4acdd50d3f49c4bd27538d338527a49bb3d534625819e98a5c850923691625397707536933526b45) (br 164 (k 6 11 0x3867aa78b6cd6d234ccd4e53d83a7eb1186559666e9426f98e6ba9c4d6b670899385663867e6eb144d5411679acf53f2a72bb48509ff1a5353f41d462858ebb) (k 7 13 0x554dd4e53d535613843858a3354d5c9ba9314e709626296c5058a6e9a46e9dc60ce19ea9a4f4b93756d1754e67ab68a9aeec2e157d4db286b98e69cf49aa8ac52e4d1374b2ab2a6a8b79dc895a7f3d2e49ea8ac5344dd587564f5274fd2b27a68cd73aa1))))
(br 158
(br 94
(k 6 11 0xa2aec9ab142b56241cb158d0fad93a4d0a3605764e8489c258a5c4ca2470962b362a0c3865e938e19aa9b4905498b2f27d42408c930e6226d62a7064a458add)
(br 171 (k 6 11 0xe158d6c4290c5718e61885264a1589d4327064ca9a6b0776195d639a67f0ab9aab2a69c28924c58a822c4712456129f414c9922fdc2c5) (br 164 (k 5 9 0x34d6d4cd6493d04a512759eb654e0f3526b4d0e24ca724fd8a4e8a351576e1) (br 178 (br 66 (k 4 7 0xbb2d25192a6eaac98b22b0e0d4d) (k 7 15 0xc19c37510e714e5615342c58a6e8b13859a61a4c327065156970a9a231c262962311622e902648c63a83aac4c9c18bb70a9a3f29a70934c19c2a696c5d53917556c18494e5c2a69a4558a55870670a9a77)) (br 66 (k 4 9 0x5342ad623a93252992a0a9aa1) (br 59 (k 3 6 0xd314158a9a4e94ea1) (br 80 (k 7 15 0x14ebeab75954d4129455cd49fa6b4d15b255c25670629e9b73306634a32b773709562ee9bc72b2a094a9aa9a4d5415654db9ee42faade06b2a692ba094b56e6bab26a29e9b9d1624e98aad8b6ab6e169d83534e25654d4a9bb8f) (k 2 2 0x2fcd3))))))))
(br 98 (br 183 (k 4 6 0x1272f4a086ed265e91d9555) (k 6 15 0x70cbca4d05530851c5b15d562b09c21c2afa4e85175615d523a0d955514148ecb45286565b11c4e1504d1ada561335ba4858d96ab352ca5b4add266a594c9aa96156e8b8301c5c3650bb819aa9379)) (k 5 7 0xb5514b4a8a63d2463ad2a296aa128a5aaf4555414c6d285))))))
(br 145
(br 108
(br 106 (k 6 11 0x9525e58ae42c4bd4da7c2143bb461ad1697ab9769984faee4ebf15f2f4975c92757ca35fb0c98a1a589414355ac7) (k 7 14 0x2f50d4b90b572ce5798f3f051a94bd2c58e5794d5f8a52f5764d4992f4b1162bf35eaead133262ad5d95e4fd336b90b618bb14a5897a57d24c3375332f16f9989325e4e294bd2c4989a25c93662a7c9716256afd762c6bb55d335181c5497097a64afd5e294c92f499a8cbf2c58e286a0ac4bd385af07))
(br 133
(br 162 (k 5 7 0xd531cbb15a24d492f5bb752935926e354c3a495a18a64b7d3f4cdbb2f) (k 7 14 0x2c43a932d52f44bd76e15c46ad94a78b3d54b3ab349ab9792b6ea1a2aaa93575d46f9ae63d753fa193f50c56b4468d265e2f4ad345ab351a23aaf2aa852aced1386934d2aa9b9aea795b2eaacd55496f86ed5d5a2935d5965e1bed7155abb1caadbe862cadd55549a6d04638b6af35d5353719ac1d56ae5554d5e489347022b76d5e555b29655e537535421872f2c5915d69339))
(br 153
(br 99 (k 5 8 0x334a315b91262a4931526726aac441d3153539a497abb15b9aa1aa2a92c5) (k 7 12 0xd5384cd28caf0952e5926895a6aa746a9c28913a97a1a2f5aa6495eb114621b0728d4939b145550d162d13148697ac98395a2830d0b76698b49978a6d24b74dc83a6f8f29aafd94bd6a851a0e5bd94ada6e98aa7499caec9795f6a8b9a68ee4fc97a73b567ca6cc69229b495085ba5e6ab6e631dd3fb992f41d7a26c9fa8eaed7))
(br 98 (k 7 15 0x55ea29dc35755b46f98e5d9435cd2bacab65fa5f4528209356eae57a7741a8d5412797a876dad8df56d43aacd46fad64d55d97a860f25d9a2df2feb7492ae97ab62b6a1d556d9aa1a162df2d697a8751a4e0c9da6eb5a86ab935a8a1aa4de49daeab6a8a55eab6f1465ea0e2dc855b4c4aeb790df50d63559aa1a4bc5c55f588a15eb7e925c53b5d68365) (br 93 (br 178 (k 6 11 0x135505752db2f2aa98ce418e9d3350d5891b490a7acf49c1926afb554d142a6af45554f53493d8d455060eb59756f97b29ac6c9cb55a65f5b) (br 183 (k 3 5 0xa8dcc852bcbd) (br 188 (k 3 4 0x14915aa12bcbd) (br 94 (k 2 2 0x284ad) (k 6 15 0x8695198b1ea110d50a14536f6c3a72baac6ae95fb498ea28e11c24ca8a50e557113a66cd6a23350d4d57d385715654dc1951c6d2420e5bbd8c33fa8a9f9beaf))))) (k 6 12 0x1650bd57d83b29c2b8d24b299270b12b8d54645a22e4b4b1a66b46922ba46b44b9aacd46753ac6ada5e8bd6ab133113b5c93b644e250d0435cd1839aa356630d))))))
(br 147
(br 91
(br 133 (k 5 13 0xa12c4bd354aaac29ea922e4862e4a22fd347b1aaa68f77718e9718e69acc6994961a5e34dbedd) (k 7 12 0x30cbd26a12a439eac441d31589ac5e9311333d4ed636f08330d627f1311223fc1d629317e61a9c2f56abd8a4a0cbd5ccc363aec1c28b335264e85e99298a2d4e338a110659ac58e2cc5095f074c4a498f1dc8b83a6293375a62829ac1c434d12b60f7715b4d149a6cc577330c715d2b67aa8b7d662ecbf838c92f5bac5))
(br 111
(br 133 (br 159 (k 3 5 0x63af648d8c83) (br 110 (k 3 6 0x29aa49cd8320cd3) (k 6 15 0x28217a589a2639933d4e49ecd6b6aaa94ade4c5254b771655667a9ca2439b26698b0a92bd2ed274d))) (br 93 (k 4 7 0x1831425ecc5499fc508b6598c64197ac7) (k 7 13 0x17ab318c7321e488bd63857a9d92688d1324fe3451269cf453a4caaa6a988cd344bd324c79e8be94a64cf535c18e1325714d49ed66f241c7b225314fcab98f3db29394c56d19a55d0f6897a6498f3dad95550c346929ed6c9ea57a127a5ecc53fa3ac4b89c24caaa15ab125ebd3245897b6533e3faaee19e870acb3d3261a2faaab26b316669c1d3f9a9654fcdd1bb3d51e82c5)))
(br 131
(br 109 (k 6 13 0xcd31c4a93d4c5664f5425c89ea84b9adac45992631e7aa705b5ed4ba1b6620f46c9850a5c7f4989f25c324bd5398c31afec639858936bf1dcc725da6d9175b285ea7e973645ed767a3261a34e6ac5) (br 105 (k 6 10 0x7726a434cd2f6caadac41dcb331d633d0ee5042718f1e0875fcf52f506ce63b642fcaf9996723db2bb13d5897ac5) (br 99 (k 6 13 0x50da364c7358cb3224bd1422f53b33262a0a6a2be71356caad97a2b44aa645f9c67ab12e63545db28b65eaec14e7314c635cd333d8bf29d6f4cd9360d362c4bd41b649a97ac5) (br 89 (k 4 11 0x13d31429298a82aadcd3758e662e733bd96abb) (br 87 (k 4 6 0x999272b5ec8b062a7c8b99855b373360ef6bb) (br 85 (k 4 8 0x8b165524bd999064996abb) (br 83 (k 6 15 0x4ed873992f2b07318d433d9269f5ec99a7a8b1b25e82243ba6ab2a0a56d921498af66625733b98862c625b64855cce633506bb) (k 7 14 0x28695a4c43095a4d636c98c9b2664498ab793318c9992ebba7d264d9cc4d99c7096266a7a8b17abd8d9334c916cbd2d50627aa6b6549398d131526282d95ecb558ee6264b127cd1324a124cc563c434ada4d3ec7931bda56d9256c7af7732f666bb))))))))
(br 106 (br 93 (k 6 10 0x1331fcc718330d73bd85f962a5cc57399a142b34dbf94d478a4932c34ce5eb5b64266d12b4bf978b34c51e9309b4c5354495abd) (br 133 (k 5 9 0x344955249b12ec314961a9c689494ed8eb326a56b4c2f47d2ce9229d72db) (k 7 15 0x2924997ac32cc61926bf17ac70a1d6d7e36d4e2f687afd664c5472b5a650c1fd4959a87574ecbd63ac44d8bd12f3989e45a4c52ac57e525731b73b2f54e13abf29d6611e4fa4da62f58f3316a588619311cd7e4da7498af4a514eb54485eaba97cc5413e853cc45398f49294b14a93132498992bf14eb52c61a26d630fe47b0c6da9c9709b3392ebf1674d94a4792ed35c9354c49b29c98b1d5ad9))) (br 86 (k 7 12 0x141b3b1eaea7f3d13dadcd5314346c9664e93314c731324697a832cd8e1c25eb648927b0b698d92f57655d874d0c72bcbd534e19e8b14cd47316829886cd0531224a0a62b1315a631587430a1c0898ac46395b61c2eae266a3a86c72fe7739) (br 151 (br 71 (br 105 (k 4 6 0x27ca4a6a5367b0b0bf324bd4fb64bb) (k 6 15 0xe13242bd2655b645954743559545414d549265b2545625cd9350d6b9e8dd584b5cf616c316661a66bb)) (k 6 10 0x173611dccec2d2459a66282dd254c5619332cd762bc9769cf49ca9a535870d0c334e7a5c93d5cca55369335)) (k 5 11 0x14ec726cb52e4dd2cc5393ac9292c31626eb4cbb)))))))
(br 133
(br 149 (k 7 13 0xa2b1cab2bc9fb0cb793f5bd76478a3acf3f5bdb62d23dc3d6f375af2f2869aab4528c36e966b7172524b91736964d4a2bb3d545555156556512264a527aa151549302a8a92bd6e8a4907a32d72f6cc97a7b9350e7edf0d9568b15656555495344b9a48bbb466ad527a5c96f2dcc331d6616abda9c9de1ca4a76c74de7f39) (k 6 11 0x165282b89c25eada4cd242ccb730e934d276b9a6ea4d142254d346933513e5791e5cd4360d865b8a5224973754d6f98f16e8b59dae2fa9aacabd69d4d4cdb73d))
(br 135
(br 151 (br 108 (k 6 13 0x15150c97292a08d19a935a8a7ac335c1568d4d57e5cb6ce11425796ad313d434c54d58657852cf5414d5a66da643857e4cd565794d63c714dda6ad0469a6a1afe629a93153ac256a1ad5) (br 98 (k 6 9 0x2c571264e12caa3d142f4e1a28e1aed44a8b024fd626485bac4bdb2cf44ed3359ab628d332bcb330cad9fd044f55164d2e4f53364d664f67f35) (br 153 (k 4 6 0xb124cb9a7e6eb5c6bb0ea3b6c5b962d3) (br 88 (k 5 9 0x1314342ae6a5b953698506bb314fe873d1439ed6c4492a5097268a824c5499a93b2f67b51) (br 158 (k 6 15 0x1ae5fa9d5b2874710c6497a4d16e570d19a96e611926b1ae6d9d4d31a2699fc52a6a69a242ddae5f9a693) (k 3 5 0x173584772b4ada92bf)))))) (k 6 10 0x1bad72bcbf26656b1c8f27e991693767a9998ab717a999356cb54a1ac2449314f5622cc893758adf))
(br 156 (k 3 4 0x13b354c0cf533) (br 106 (k 3 4 0xbb4cd3b276d9) (br 111 (k 4 8 0x141153c08a1b2ae642cf44cd4429cc5508d347) (k 6 15 0x14b4fd3351cb28bba38af98ac718e99afcd72ed379e86397741a88a51a26bb868a2ec5db24db2954198c1c4ee8270ac2ad18e5d95399a76b7161a0941a3a624c5b24fe7b2f))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, true), (111, false), (141, false), (131, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, false), (124, false), (125, true), (127, true), (146, false), (142, false), (144, false), (130, false), (128, false), (132, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 145 = 1 := hmem (145, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
