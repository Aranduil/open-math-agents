import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob

/-! Partition of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1` into 4 balanced leaf cube subsets (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-- Leaf subset 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Leaf subset 4 for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 0)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 1)], by decide, hmem⟩ hp hq hsym hr hb
  · exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 1)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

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
    ClosedState 115 238 (0x60000000000000000000000000000, 0x125fff80000000000000000000000000000) := by
  exact (br 109
(br 142
(br 108
(br 135 (k 6 10 0xa54ba2e2969acb12e4393e47c944f57f496323fa6a93b5445d275f93f2f172588c14391e4b99707) (br 165 (k 6 11 0x13b534bd5a89f1bd3f8c94d2f56f4bc7727c8764c1c2f49f4391e2de9fc65252d56f1f047a5e7eb3a9e43a3ebf) (br 140 (br 143 (k 4 7 0xb98a337906b71368f3069490e9f286bf) (br 95 (k 4 8 0x60a63434cc3e97248cfd6f59c659826aa4b27) (k 7 15 0x25c3f1bc4fd6ecfb1e7f24a65a9c870bd529565194e8f5bc17c2f0a54b9263f09b5b9bc670a55b9fc246f298942a1a9c4da3e7e30ed7ced9f5dd4351c874f841b0f3b51c9fbf94750edf0720ead859e8692add0724aa79fadf27))) (k 6 12 0x43c1ca74bd352fc46c5c60893a87072fd3547c5d97e60cf54217ec11754d9885a9822dd2e5f9f64a1425893abf29c9f13e5ac1d7341))))
(br 132
(br 110 (k 6 13 0x11749d1f1765c8b5314cf9da3e2937d5064f0716a5c99e648c5325973917e62a0e8f09f1bc771fc8723e0e5395e67a8c2fe8662a4f1b2a24099325) (k 7 13 0x47c8fc950d23e678b71439fa9eb7c1c5bc7c9ea4acf5a82848f9fa8643c1d475585bc7c15f2547ed25acfd7f4b11f5c86796b46d0752a84cd23683ac4b99e8bda874d17561354b9a49072fccf35e1b4119e284c52e56e56c5fb1e57c9ccf47ca9ad69ccfd96142a0ad45db34c516a6ba0462a44255566296ac91ae438d78f88720cab4fae60e2a2b9325aa2dccf35c5cc1e4b19))
(br 100
(br 83 (k 7 15 0xfe4b87f25c3ead4913887149c6326c6a25c4b9c47e2ec3f9ec920e28361c6f52ca62d47b2e87f5a49b244cf074cc2ad2250d5149d293e90e45c9f4db2c45cbb5ae9ea38a1c5e7e9788717c912d59ea3) (br 95 (k 5 8 0x5589d5293e4bb2d1b1254364e8ca2ad504d509764a92e5894ac1) (br 103 (k 6 12 0xbd1625589d5e8cb1ed1b3056a91116464dd8ba662256aa50b52152e25d424e93e4945d08ec1215566297a7d14a5893e5597acd12e9292522d464e93e87) (k 7 15 0x28689cfc8da8689d3ca694610aab28c87929ab0f12587c9c1ed6a5d8da2447d2785751d1763d7f2f8ab1f4de28ca52ed7f3f849d413e94a4a8c6628a0d4d474daad4d878531bc25d73a79fc519771f1364b9470f43c1d2f19620c971bd4b37426ca3a087f28e4a5aaaca58b5558fc5a9445ad345d8a6878388aced299785ca1e3e9f))))
(br 140
(br 96
(br 177 (k 5 10 0x25c50d7e9fadf172bd47094afc52a52af5aaf72719692c3c26c932ee7e47a1f07) (br 67 (k 6 14 0x11703dc3d272a6a5c7e6645a2e23c7b2dd29a0d848bb2c4cd418793b8b9976b22f392baa0a2f0724f25) (br 56 (k 7 14 0x51c66d456522e92e8451ecaa192db0a92aee245ea2ec1a04a89250e7424e4ea9e9449d95dc6983336a251e7b41125b4b07291271f6ba9d93b49d3d4fd532535d5a9614e68233d294ee6650d3d4fc40a535150499a4ea3d762e45d2792f444a56a4a6ba50c87d4494d762e4f5294e68226ca392e9420f6b6c5a35a95159547585438b97b2d50fa0894b06b55a6ba50d6b99a4b8f) (br 45 (k 6 15 0x13f27e9ca875d277172534122e87c9424ad71bc8f2dd3345e7e4cd3f679335f88f2fc7335e3e4961fbb14a6b97222d175060e6a93bb085f35d3ba190f45e4bd113b83996a18b5b0a4b8f) (k 6 9 0x1aaa1a73171465ad235d2b294ad494d04669726b92e4d96f2508f5293649d5e2d52e24ca5a1e6ba6c5a9ba92a5c8a12e57ad57b15f0f4cc338f)))))
(br 72 (k 5 9 0x25d9d215615091747ed6cb0a19c59d21542b0adc248b5ce8bd334e24297307) (br 68 (k 6 10 0xa7839966aa4a71146811ba5fd442ae0ea197e65cc41260e32ec2a188bb2e7232d1e429462d5aaa1) (br 64 (k 6 11 0x6aa945596a53c1d411765597f510ab83d84839965bcc4dd021ce47b584975b84595e5aa947b25d9625c5aaf2a56a88ba833d27b7914687d460e2d58aa1) (br 60 (k 5 10 0x374b72ca7116f3150428c8f0d485354ea2dc529c48523ca335461bc8692f58aa1) (k 7 12 0x2acdd1ba5fd444a8fb414c45d5965d56e1a4752ba468c52d712ce9260e19a62a34b49d435b0850d9643e0ea5428651d44291e45a0ea51632556e51ad43492ac508758e7abd9c8af3348b2d45ac1c83cfca39ec5796a976aa84428b6329ba35465a956a117b5aeacb5842f686b0adc1d56a5e90a478bd51ce40fa752556a1353d024cd5ec1c5aa0e3d8b54bb554271))))))
(br 96 (br 148 (k 5 9 0x5b93662a4eb524e972a231a864cd8a93afc1aeb5629514d93d5251f93c3c506932d) (br 156 (k 5 8 0xe2b1a9ab515edd133a5ad2bf2d223f17bd8629c4b2d8d4d5acb458933a8a2b41) (br 164 (k 5 9 0x534a6dacc1d3d5d0f7250b543cc229b31494953756249d359ea2b41) (br 68 (k 5 11 0x33d33087b4b4ac88f21a5424cd17c49730f1ae57972b4ad4c494bb4972bf) (br 92 (k 4 4 0x2bc5ab5c9aa4ebf17eb7) (k 6 15 0x5098a1ca7a58d2cdd4b49ed045097e96a835111b50ccb254dd9eadab0a4a286128728a963414b4b1934a8a865b9652526a46936dd1bac598d641cd6528525314dd16e33cab628eab2da66279)))))) (br 148 (k 5 8 0x2d49397255d049725ea898aa0afc5893693c3ca4a2613f5f96b4347d732d) (k 7 14 0x879e4374c53cda4878bf43cdd9290fa6d2421e65314dd928ba389a4969565f9bb3915e8ba4e5f94b4c4bf5a8c5237312fdba32e1e46d4326cb716a6ece682b917e43cbf98a242269a2dd7291051a365bce49cd854d969565f9ba20e79565495368241e1e09f9695687a8243cf7074bc5fc6c8bb2cb99065597ea5adc25f172d65a5fa826ece572a1)))))))
(br 134
(br 151 (k 6 10 0x52d0f5890f44ad3314e45b85fc9cb7608c14cca44688d44ebe29d0f41cbf4e5319398ac90bf29e26d9) (br 160 (k 5 12 0x2d4c98fa66a392e55c2487cc42ed3e378fe4259e4c525a795e5fa66948c126529465af3b) (br 148 (k 6 11 0x2324659f471b2848c12fcd9aa99230f433563235460d0e5b27089a62b55ad336087b27d9649d19545aa4c53392c3c3f8a6b46c3ad4a6d764e2fd4b326131f) (k 6 15 0x1314b41aa5ac26aa6c9926e8d58ca5b2715f93d5c4b51967d1d4b24a58aa29c982494916ca2a3764e272c9564d58c8c94665a52d4d98c1c98a32d7))))
(br 132
(br 148
(k 6 13 0x14a3497d1b54d29b695894d6aafc15b535526c962bf9e865afe624f5734102556e4c9974b16198d542556e49d97419e84096295282aacc4aac969ab506594731aea4a36a86a6b24cd)
(br 139 (br 110 (k 6 12 0x1a47b0975485aaa51f40943411d46794e6698a5ca6421c9729d9642b248d093a954d18ac9988479329dd067b1b2728fab307) (br 140 (k 5 11 0x595894d5419e99b435844fd4398a763263f0727b39135468b52a48db699ad5) (k 7 15 0xb93153d11a9a8a52357e6ad5413aa1aa8d6a6a5285d99aa5be926a125cab13565afc6c927b0a6a4c9f67a284ab2fd72152b516e83996a11046b9b26799a659344091a509648da0e6511a5099a6c88d284d9b09f452ae6634110747cbca86aa41d722fd8a29b0746d554e42b8d2b4b2e62c9))) (br 143 (k 0 0 0x0) (br 160 (k 6 11 0xa69bb271494f4cf93c1c83a9f434c53305fc6e7a99a8641ccb24e9fc6e633520e335399f8c6a733f3666b1913119335839af15) (br 163 (k 5 10 0x6054298cd5598cc1c4e5318cb5c6794e2c66a5b9af1b26b27) (br 166 (k 5 9 0x92a268aa63072fca8cfcaac9c326be50a7a494a14569698aab35) (k 7 15 0x4644c59258c94272c9354b18d85c592811c581354b1928a5a32c92c663072bc8caaeb7089b567ebf192235253353d8c9256ec9c8dabe99a2a17ea724a5f9966aa87971314f57e8ca2ab72be8ad5c92a268a9318cb5e7e52c98ad5552e264aab1b13164c4d152b69da92a19a1235424fe6319838839aeaac969e16250a7a98afc9285460ea12e5255c6aa98b264f35)))))))
(br 140
(br 139
(br 106 (k 6 9 0x11f0749d3b1525a94a284c151847b0536d717260a8a9387f4de76b716d4f52d52afc529362fe7697) (br 160 (k 6 13 0x4789aafccf57d1fa1943bab04ae9724c53b49e86b713643a4ea19435c99acb19a33daf2516350d3d989256ba8a9dc1cb6afaae9bb39) (br 178 (k 6 9 0x9d88f47e86c127635c8fa6cb9a1adc5c8b9a1aea50ed6cb1374ed825c9b3071515288f97eb9409b2295824ca6b39) (br 70 (k 6 11 0x44c61e26939594d583612dc939ae8fa6e9da62a291f9ad0ca2945448c926460cd71a4d4c9629b2a8c1c4498ac6aa325) (k 7 15 0x21f472c260a6287cd57124b29050922c89833d314d920e92d657ab8866a84b936466a666a50d25948a1364c9245914c5715642f542b8a6450b2298cd52934e242f58265a0e41c6ece525348b5304812946baf4f777)))))
(br 148
(k 7 14 0x12da3c3d1f0cd2f6a62d4ae23e822d4b92ecf644cbd4b4cd658d74ed460adaf6a6c11ec2f5834127d6f6112d9b99a4fdae67937a39332dc852644f56aa0a66c1939275ae3f432c619a9f5067eb3abe33c692dd4119e9fc9e8e286b3a7f274c63f1b182a8a82a290f4dd2747caf668c1183795ad419e8a1cccb596b544b860b5ccd5167e16ea1ab2d7334ad9128acee6f25)
(br 160 (br 157 (k 6 8 0x1434956f3722aa8a8a4e67ed7272cf1aa495395b8dda1c9c439ae25c674f89f378bd4f4fe2349cdb4bd3767e244d74c59f07) (br 108 (k 0 0 0x0) (k 7 15 0x1430b2b04b54697a1f54a3488d294bd2a4e25f55d2f4395e53d5086a9f469174bd5c8394f532d71258799e2c36d8fb343349eaf582508bd3486eb04a146965455933103eb55393096141ccd37454e349a106cb45))) (br 163 (k 7 14 0x354ac9922dc9f2bdaab51843556a7d273871aa64dac6795e4fa9d3316a99a1e6c91335c6b99e53ced333882f53235caf53de42dd1f4ca72366c258ee36b1b2b889950f035d4cd425b5494dc2658d2d59e87a67132e44fdae87d8caea66cd19e99ced822d4a716b072dc648fac150e6335) (br 154 (br 152 (k 5 10 0x161baa36a1d742f489364c13256b7913f839ae87a3f6b26e87a3e8b0b5cfe0e5f9ae41e6ea7) (br 96 (k 6 12 0x27689cdccd132aea4a17a9ead49ec949b88a994ce7ed7125265336b96ecf1394fe4a2e513ae86db58d744cb95ac1c5a9534f64a41e7e41d259b88799c3c62451265af1f) (k 7 12 0xd51ba9916e4c9aab9286bca3e62b24d90a9224b0a65ae21ed7b195b4cd378995f2673f286b0a4b379d9b2710d52f435d372dd7a99bc88da723360f795397720ed8ab6b0cfd5f2a70f47ed644cb188d5dd75aca277109f2353238e06ba1af3f43e66a1))) (k 7 12 0xa71aa92932999794cd25578b753c9caca4ecf182678aaa8a92a2a99aa2d5237599fb5c9ea8a93a720bdaf99e4fd943065a5eb243fa7e4fb556a2cacf4fc6494a9f539592e2ac9aa81604649c46ab064b0713e5791b28b4313f075a8b5c38b741d4e5c5593264b37))))))
(br 148
(br 146 (k 7 15 0x13d11e4f94e5ba3e1625eababf0ad4fc3cb55ccc443e62af10f5c95f450de254bd30499262b92a56a11547aa4b116ac15f8629830f27ea0c6d2ed727eaf8d78acec2a4c54d55f5f92e55843d5cd725e1f1303cb14a91374f95eb911e579aec187b348f94d2f6265c8cf29d9ac9) (k 6 13 0x2ae6289b9935597a9267a7f3b0a95fa1ed717e4b9935922e6782a56e2a75b41574d93057e17ba0abb575852f878a94b9933121e5794e3165e679af13))
(br 163
(k 0 0 0x0)
(br 150
(k 7 12 0x4ecc113dacd04ac9aaa989397b49d439db068297c94a09135655324e5c99a35a3ea1a5f4192b25492caac992a991750e8228aadaab712f464cec2c5898bd65530b18b992a4d34a7864ac2b4ab73f53d278bd064b31)
(br 152
(br 146 (br 151 (k 5 8 0x2e5132bc46aaa6eb122e5a162592a6d442e59315) (br 157 (k 5 10 0xd927e6093e6797ec93749fa9e83d0416b9a8d7a0cfd7733e0e28307a7d2c6b97ea795f37) (br 160 (k 6 12 0xa4ab2b4b4ac6ac44e962c9304d917b7956c8a869bcab2b485f95ad73356220e87a3e9b3359263465c549d2c4c95c8c9535b317) (br 166 (k 4 9 0x10f52d3754912b1524898b18bb24d9) (br 169 (k 4 6 0x5ecfccf1ba374c99b95d49ccfaac7c83a4f13) (k 7 15 0xd21365cb748fcdd0f58dc4bd14b5a95dd2ad26e87b5e91f49cb1a9293a9f0f21ea1a374b15e5c983b4cdd6213e588bd1a87e248a64fcf70714e4e93e3b9125c936a309f4d89f5ca26cb649770bfbbb246355b546eedca9264a3464eb44488d54a9264ac5820b758ae49b44db33510728eee3d8c14690f58841e969ba4e5dd89a7e0c879bb5156e6b59)))))) (k 7 12 0x6ea1e46d955954c60a6f3b1491bab9a185fae56f410c5376b2a486e9d4692957244cd44d4ad5fa1e6e9170bd376ae5185eb2d6526e8fa96b5dee1f4110f3762f3360aa48b90f9a8bd26ca517eb9a0b642fd4e172aea9e5e41e764dd0f0a5679a460a352f8b8874d4a526cb9a0860c5e66c9))
(br 108 (k 5 9 0x4d45c9373b44c22a60afd0f2d5721554dcc583ced3657d5543e2725) (k 7 13 0x1592b24692ed725e99cec9da26282bf6bce46ea769cd24565ae53d275b5595799a334dd2b57221e5ab5ccd16eb98b94f1ae5c99b1b19ea7c1d159da5e5645cae2bd355530dd2d57257d042e57a3a8b92ac974c952374b958cd673251074be4a16d83946a19555454347e4e5c99a97c968250427ca76697221e87162b933683259a83160e21e4e27d7289c9672c9))))))))))
(br 106
(br 142
(br 104
(br 135 (k 6 9 0x8b9c4a89fc4c97264c9ca1a5ea3a4f5927a8faa247e4f29050accaf32d9e15e439542b2546355a2f19) (br 100 (k 6 12 0x1250ff070b144e2e49c7d2f0f2588b583a2e23221c9b49ebeb9d9d9f16b4b8f9152ce5eb723226c83a5a7f27f195584a9633f12b4d4556edf) (br 140 (k 7 14 0x2ec294755c9322dcb3508af2e4b72ed2a2e4f34510e2e8f212eb72bcbb4a85bc9cdf4feb27f05b996ab4a8ba359063c86f67d4520c79a59b4508d63c883284ab9eab2a5ccc60d99504811ae7a2753d564f2b528e4fccf25267adc9321dae2dccf8f894e957921c9d8b8b9204af2649d2d4cf2cdbea328e8ba0e4d9bf13) (br 150 (k 6 15 0x4ac1d2b44c52572b8949bcac2a0949449795855b296c1d265228c7f9cab2970cf16eaba4ab29c9e4830f212b49348b24495144c9baca72a12262c489a4ab2a0a52b5) (k 6 11 0xf250adc9b10d9c932a4893adc5bb3d1741d5625428dbe9399e83aacf241d06524991453c932ab4bd04604ad9e67a4a4b726d4652479588588f251adc5b92e6316e6ba6e96b5)))))
(br 140
(br 96 (br 91 (k 6 12 0x3649fa8cbbaa6324ab2fe4ea3a7f3323e83dac5192a1cd399e8ab5fc5c4ac944b8da99b7c284f25f8a132546b5) (k 7 13 0xb524ebf26ca31164db5c6b8b36f95e4ccdf438df294b510e4dabca32ecdf471266f9ec5f85aa4dbe37d273dcec2e4cd21dbe37ca157a4e226929561e5faac09bd299243a76975193b2edae2adbe21cab5fc5c9283ea8c9719aa10633eaaca52d8a52bf1e2d499a94e228d074950e2adbecf)) (br 80 (k 7 15 0x41cbf43d2b23e87844af4a52acc92cef241d0f49f2a112bd294c92e70e992dc5796e43cd952855a94f647d2743d665d5434e59ead90f5d4d90fa379b3399f90f5144199635b660f410b93ca7a32cb95f8cb2e5461270758626b50ab25566b4ab69f9123d94767ccc5f99e21c9b6599a649562ce97295075c90733d7a2e4ab2548719ea32fd6f17) (br 108 (k 6 11 0x4f5295248fa4e2b71722d339ea4a52d535a5a156e6a8127a5185b93a972cd7e10826d7281224c92746209b40ae49d2948213eb926c9d324e3510b1a4ea8c1d8556e7a2dd1fa588fadd462cd7f41) (br 100 (k 6 12 0x2ce87335131674399a27cdf2fca3510c2848bb2fcb7a89c44a4a8a524c96a71c08711649aa4871134b52746221ccd30d045193a5b96aad8bf44e7e2d60e81) (br 92 (br 160 (k 6 12 0x81094b1a97bb91f59d399fab66360e4d2e61488728c952652e358614a4751ac424d4a51ac8228ee459a0ebd21349) (k 7 12 0xb724ca597e971ac448ea22f69948bbb42c9acca3c1d5b3085bacca3c1d5b208615f53528d8422f699e91256d59c68b4ab689636c22258de09172b761d08a3a258d4f72281102da8d622f674f55952c37c9340a8d2e45e1e4ed17698439264fa5c89266a5104439446b5f9432cdb510e4a946971ac359055751)) (k 6 12 0x2fc7114a812d4b5afa4b895a394a10e28994419f428a541452a31a09262cc5d966951568912a655c41569557d44c227c9326cbb2944392ab31a63292eaf226b53884faec930f2b52f50299))))))
(br 132
(k 7 11 0x5054b27f1f41c5b9569dcac45ec283e14b09a65588fd7d7e5a907b4de44a99aac97e2e5565ad241af4b5a8b13657e2fcdf41d276491f33d3b49d0769c341e56129265435695f96a8916e0cba56457d16e679aea7da57e2dc1c48958b4248ac34b5a883e45a12bf51584afa0f730b19fa9e83da59247d2724e66c1da725)
(br 108
(br 135 (k 5 12 0x6592d44a8a245aa850d2e499a6b79032cf6a286dc469a6b6914222e7f34d734124f29) (br 160 (k 6 12 0x16a5fb2d5b20e41f0ab917e45d075c8b932db45f9074ac93a2e5fcf5855c9074ad0641eb647d17b6a842e63e5fd2417f9128cfa2c8bf5c91fa5ab325) (k 7 13 0xbf16e2c57e6528a27ebfac88b266927921a60a92436a2acdf457d7e868bfaca92a122e459a6ab16e4f87d524b95fad416abf5b90eb387d4ba9ea393d59d5b1a74f2d52944e2e1772f83da42529c982a8d7d7d167699294216e5fa0f5f5a61ac916a5250d21e5ea7a8e2d6b74bd478f8d316eb55660f4b)))
(br 100 (br 164 (k 6 13 0x2d53b4b5250cd6ed1352d3ea3c7c8fcfc2d60f2f49c29697d0d67435560fea296b434353e51b7ca1a6a93afc4aa1a12a2a8ca912e4452764a1734347c8fc950d6f96ab7) (k 7 13 0x86ac4c11623347d269431f53abc85fac4615e61b4128489b426344a99a41d4379a0a4ab92d259982ad85893426985792748396660907b5a84b3cb6836124a4ad0d2f325a0d649288fdb438af25cc968241d9d50ac3512868fa2637cbf43d2786850ebedf16f1f4bca19a6b4a83170fe69c3e4b29)) (br 78 (k 0 0 0x0) (br 148 (br 96 (k 5 10 0x5a48924aa497244ad45043d5a4b55baa293afd0f2272d) (br 76 (k 3 4 0x10f1729291ed3) (br 68 (k 3 7 0x48ad23fa4ebf43d2d) (k 7 15 0x710e2791565943c8784b9164d9c56b0d0daa2a6687951b4a5a9516a5a4d343d2d2d4e250d1f525254f5b14e569a086f95ed32fcab43d62494a5526a2b90cf1b4ca2dc9b4a95112e9ed059112e792d4511415b9b47b4b495a276921f5b22e87c557291)))) (k 7 15 0xb54b457d7e69a5a8117b2d5a635e9696a8499d44a8a2a17f7952d6d8fab692d042dd6a2d4a35fad29688aae44d1f42f6b726d729cdb4335727131aa8a545b95b9a95b5b495ac8954c8a15ccf446d279ea2a2692b4921e55c94a8c3682c112a4c855d261a2830d2545157e69ae672b1))))))))
(br 151
(k 7 13 0x9bce444e72948acaba89ae5b361252ad1139c95a2c29cae5136ccf49d97264a2687b449d972668968fab923e89d25923250f2e4a496aaf44da22e469a862c5435468aacb353b1a71394847d7e8396eb944db32551c9396e20e9da4e5bd259232464b36824ed591523f96269a8f131523e93243e672794843cc993a2729505a223c8724a4caacd341cb543c5fa3f1327db30d)
(br 139
(br 132
(br 140 (k 6 10 0x5557d2269d504a0a7f6d4dc9faeab6ce4275a238aa22736d2758da0d1444d7540b42c8a83352a2cd) (br 104 (k 4 9 0x47d4335e6f454a455c556526ebaacf55) (br 92 (k 6 12 0x1414d51526eb3a0e89df44e5079bad2b0a8247d8344eaa585555055b5d1ae8f9435545be451f5f8d747d07c1915b391f41eba2fd8359d1f41c9a2b644a2a8fafd6741cfb6d0d35566a8aa82cd) (k 7 13 0x5445a9a7612c43896750ec34126e9ca4e545154a53949ec289a0f910e244afab586f5acb7b0e14bead2b0de4649024888116ab0a9aa086291568c926941604b2244ca244c93e8a8ab49aa0434ca549d7e912d51355))))
(br 138 (k 6 14 0x26e5fa6b4f9c8d164ae5613642cf4f4f5722773d52d0423eb95fd8d290bf9c90f68a52d712594adacd) (br 148 (k 5 10 0x44c504c121e4e4fd5b33e8b3d24f2d182bd12d4f582b8a82cd1353259a43dae4d62725) (br 150 (k 6 12 0x1922e58267ce4cd1672fe765546b27aa147d72b18509833d28cbf6ba4e2e4a55c49f94a83b24584aa2f5023591aa119ed114ac189852a855133cc16242e542516a260c1d2566c6466b2341) (br 140 (br 102 (k 6 11 0xd6d0a8eb49279e9471726497f89a28aaa110733cd6b99375c68f5114a67d044ed1f49eaaa0aa29ea4ac1) (br 137 (k 7 13 0x9e93f58e6a2e6e24e45c97f3dd09254d722811b24a9524c8555b502324bf364a9388bd18573610bf4e8b9be91a4dd39113355e8cf2953519f719ea8467b441463a9b37d654fa168ba268da4d4a54697ac1) (k 7 14 0x16e60a8c9f2f53d59c51535556eab397e4e85fccd37143459e8a34f4bfb6a94b397e5ed8cb388fe0d9159eda5e9512a268b1a8facb459e99159cbdb1ae456cc19e97256c97438c15dd5bb3a1e678a52e57f271694fccf3067a2773f5dccf30546286a53049d2857ed7))) (k 5 11 0xc12c57e9b9a6689933924e9da26d93344ed2735f06182b935d3b5f99a3667b41))))))
(br 157
(br 148 (br 147 (k 4 5 0xd34b4a088768c651b26e67a1b09) (br 155 (k 5 10 0x524d1151305be4f56aa092d68c64346d2a5a2b2544c16f554d525568d149561ae9412c59b09) (k 7 14 0x13e4959f19162bf11b44d094570e13d5b9f4b3d3955439156b95b2b667c651328315ab864c951519b435245ec66ee52425d57609a2b0a8319426cedf068e259f25cd98c866c664a1aebfc954959e363254b506124b4506126695ebf0b71fd7e8cb5e1b3f056ccf9697a5fc5f5799adf4fe3286886a7b194b5af47))) (br 132 (k 5 10 0x1194947d50c1126cafcc99284d912d6a757d8ca04495025f4cd8c9842e52b49d66a1ac551) (br 108 (k 2 2 0x45499) (k 7 15 0xc94ce9256a7b154b48999a4497e2244d5953d5c9922bcbd93e9c89d13a615ac99c0969bc94956c3ccdd13d8b7cbc9125e867ab6df5e67a4ead533508bb2d46f96a92a66b917244aa4c9179734456f89d5a932a14085fcccb5494509524c8a13256a4fed692a744959aa2ab37919e83d96c219e9f97eb507233d5b9eaca8ab7c44c94ababe35a8f331be2dd474e66692f04b2d858319))))
(br 160
(br 148 (k 6 13 0x1dc8751d3713e545434659e4652d5ba8ed71726685cb35bd2f6334527b2709a2eb5d3354daa82fd4b5b93fa9c7cd737cab33d478685d6ab5d3357309) (k 7 15 0xac97266b045cb2493ab24db644de7a304a11424ca345d1424ca744e97ebd5f4acac73d6b89f2db4717eab2daacb3d9a11a5ea856532427542649f4c68ba6697ab907d30f34735423c8ab2f4cd5c934d9a2c644f55d27b4f5c8acc64c96685bc645fb04cf6bc552d0cd8d86bdb57d3363219a6cc6527aa8b9a492b45451d555b09))
(br 163
(k 7 15 0x2db1b55457cb534d558dd252b545270c1585be1469eb7c995e4b56b86fb36c63366635cb4a72990a52a49967956b513e578cb679af3389899c4cb5af2c0b35913034ba28b6d2c898c9669c6131913366a8b2d182aca4e19b135eae2a89a25ac38b7c55eb2d19e927969139a82d67a36a5ad16068a1a25aa6727232d710f55936939931386961091534cfb0ae2287775a4cfa8d545a95d64b4464c361329)
(br 166
(k 7 13 0x324d92a24dcc9388b244838ad465162a8da4c922513456f2226aa2c693091ae9395754c6fa1c9721f87212accdcd74f8a2c3d275582c4ad929a28689bb46ab0921b275156e5151311360c35151ae5b96a86ac48fa1aaac24d14b59f29)
(br 169
(k 7 14 0x151494d94e52d2ae156c16847127a4f6f2a15844dcd61f92fb14c855c1c22d9e5bb5d452e56a21f59514812b361999994e5b16464b191275892535d15a8c246b90fa28d3ac95789889b4559604c12672d28a60af460b22c0ae2a8b363221e99ab2d72ba999a32724f13869138a84d66e2c5a65aab49b99e6ba4e8fa275d1a70d3361329)
(br 103
(br 148 (k 6 12 0xa92c44d53d87a5a5f9252a4d18cb5c60aa2489621a3195552d2aa35c3daf591a2346334514b5153d87a3f131a24cc89b463327048962bf2d4d392aaa869a309) (k 6 15 0x14214251a7ab52a499494a5ccdae304a112560942d7ac85de96afa3707057abf0721cd7a594b95a7b0f4fe261be99a8499a2c64b115609d58c952b5f9a62c471a48d31a751aa84ca063309))
(br 91 (br 181 (k 5 10 0x13f1099fac7292bc92d149fd5c9f88ccfe522fd4babb5c9e96264c1c426531f) (br 148 (br 193 (k 5 10 0x86afd679fa3e27eaba9658ab66f0911f92a3345037ebf2b56d7e8da6e5cd1b8cb5d27) (br 199 (k 5 8 0x8aae4af0bf9fc2424e9695a36d747c26a58ab4a5d76133727b27) (br 211 (k 5 10 0xdf46d7e96a6e8fb5d6326727135568d1586ba34e1b09) (br 217 (k 5 8 0x2565da36d72368fa6657e7e2fd675666f092334521327) (k 7 13 0x4dd1f35d45213272c6a2a3e939ae7b1ae8fa4e9326ea2a4eab24a8a87b2ad1a26aaac24d749d5a5e8df564d786ddc568d78697a515270cb8691b09af89bc254549d57d714b1254357f3f8495ea2849896bf5552d4651b6ba3e12b5fa96ac963099b8d16555d4cd0993f2c93a3e17ead2f4c621ca32c4f6515271a258c24a2a4e2fe1233af8df4dd2730557bf))))) (k 5 8 0x273272bcd70bbccdaea2c652d1796fa0e6babb1515d5c95a389255252b456a22b56309))) (k 7 14 0x515138c962a8a130710755e3284b7c3354544e32a8c3c4cd4544e1e515096fca49ca5a28a9f6c8bb28a7136425dbe5aa666ca84899ae810acadac15cd9a89a8ab88df4ccd950aae3252d7544c4dd7e26dae812c483a9699a93510bf92a9295a2a58a32ab8485792e93c3d37109465139b90e93afc8ca2a6688784a8adf10e4252e5790944e6e4ce1e2ce3e22c9b6ba7e535f)))))))))))
(br 103
(br 151
(br 138
(br 104 (k 5 7 0x1ba94abd0f19294cc44c5929ca531d1ba6498b13) (br 100 (k 6 15 0x434c54742daa196e549c46fb14a13752229cdd53d172a2a1a0e60c94df6692537e261be715550d52cc4509baa186ecc498c959a4c54b41226ab94b39) (k 6 13 0x8787a32a4a62d64a12fd552625799b4121e992af392aaa5a8244d1d87a5a6982957ea95050f4b52234d3329)))
(br 142 (br 104 (k 7 12 0x28d454cc1f56e2dca344cb129459a1ebec9098a72b741ca751e96b511ba4ab250d1f94a732d24e46838a8c7f6c533a8a7298b74545494c71619252aaf363d848aaca528ca72bd9624a8d57cc550e970f) (br 100 (k 7 13 0x12b44c64522d09975355fb0982a8c943e90e66943609630d10e228a63090d3754e13253a944d1e513a78b7315be112912956a244874a53f44e4b490d32c4dd8698aa48a58f8d389ce44ed47196546768d96ca4a8ea7904aea9e8deb4a7caed237d2545ca76e86ee1c6eaa3255754f24aaea9f6916e9a96ca793f92a8c52ad696096cb24c7b18aab16aaed2e1f31) (k 6 11 0x14b0c55594247d475a9495661e0b648b4cab2fcdd1570f58cc4990b729d475a8c557d7e49e1e46cdf69a5a34d3329))) (br 148 (k 7 12 0x155504d352d0f14e8ba3ecd21e8710f3b9a65396eaf4ec439a634d4e34e2f130bf2c4c92a54334d4a2dcc550cd3326620a752b2c7b4ecab1a6af9390f4b4bb8ff5f14e358f727314d38992d20d4143c8934c69ac49924e69b259b0d) (br 150 (k 4 6 0x292c90a519b4164c3492b4539) (br 134 (k 7 12 0x66d04a0892c3cdd2b34158cc489a761fcd352850aa4711fcd36683e90e4ad9b0f374b298b69989331f5311124e962a551d1f9c846d25548fe69b3469cec69a87312de82c91921930f5a6620b752d153b4c682d1) (k 7 14 0x33426ab144844d6335a4887a26b1ac959504bd0af9ab66ac96eb154cc452e3e29c55c5c5ad9748c1d511231f21e622d73156466d15554fe9220eb7cc487525339d89890f972a299d553f938a8d551f314658cd55a773189b2453592546b2a0864aad3b9390f2c62616eb121e5ba655ed1))))))
(br 139
(br 132
(br 140 (k 6 11 0xa34f4bf314c92a69f95b4fd594d6d62fca0a6b3d28eae476c2cb1922751d2833d44d6a2aca962c1c14f574e6765b4a755839a4f3d2fd96b716edf) (br 160 (br 143 (k 2 2 0x16ecb) (br 131 (k 4 9 0x1a73d1977559c6b325592c4dd) (br 110 (k 3 3 0x65afc659bf3d) (k 6 15 0x2aeaec6cdf17ecb53414e9dd5d478d9bea696f54c7365cf45bb22659be9cd9c8da736d17e5689928494ab67b6113d8d9bea6ac35b29a668a6a9d9156c4c8ca50b2e7b5516d8d93d65a734f)))) (k 7 14 0x27b4d0b749cc59ea27294d55916e6294a9a91347d1abf1a217e5ba84c5346aac916e6fa36aaa9e83a3e41cdf898ab5ac8b46f2246d3bc390747efa4f50747c8dcc6d2d311a49d4a44cbf64ab224e62cf4cd2fd1f8ead2dd)))
(br 138
(k 6 12 0x1353145b91a62d646954452aa499071284a1a36bf1e4cd988dd3163a1c49552b246bce443cd398932648cd35e4b2923a529aed1)
(br 140 (br 107 (k 5 9 0xb52f45392651b04b70b7305063797f3b0b0b04b741d259d96c9297e6b2da53a4a8b) (br 102 (k 5 10 0xa14c60ebd4942848f5eb7c51aacc512551942bf0f6c5ad629cbf9d91629d1349556c1) (br 82 (k 7 13 0x13b2eeaca2662c3057ec192b772635917eaca7b27abb2c276594d51faba3ab7050dd59632d3b388a3479324d51f5b8cb56cab49d314ed83431134f495658ba388952fd1e1646f4d51f519134f5824d56f390a13067a13365ab7771cc9a9133b5192a28b3b51c9da8b5356e2707) (br 137 (k 7 15 0x16b0717a5598a5fa8c8f1563db0454993252761d8d6df27651d274fd96474c9839334fdbe4ee4a911824991e5f8c1558cb37d07495224b16a6487b5ad824d4c99c8993264a4fdbe13260d84df17a8e9930725325489549d95b51d5383a4a3253549d3351e726f9476597c9ca4a37c9dc9522691825f8bf1d93941cdf2d8d112ec13d85ececd64cd271464bd1d9673) (k 7 13 0x1411835914767196a1982bf0c15ea533d2ce5f83c8d3595d567196bfbb8b7a66a3aac8b27a5fb2c9997f8b56cbe61c975d434491518d3672a299cf44954360afe764f49dab665992a31ac9511665afce71d13960a4a2ac9eab2cb30435a641ecab6093212c9965d845fc952327))))) (br 148 (k 6 12 0x2f47358e44cfa8d591434d592698ab54d5b87a82cd28287b5d130d147c954953d54527a093d37d25878c569a5b1d) (br 104 (k 5 9 0x91969bb132b254a72aa93287b5c609621e5414e65a5056a28ca52c513649ba4961f1d) (k 7 14 0x5fa1ed733419a6e98ab1ac8b112d2d56958a451228231527aca6a5b935899aeb154cc42847d1c67a9283cd052d10f3c8dd49469b4ac496a26631d0c18ece416251a4435a3e3eb364a062ac6b26e8c55f8ab4ed6989a4462a267d1a151a0ecd065c95075851bb491b968cd1f68232e1e6ec76620952d2bf44e3a7d29672c9))))))
(br 154
(br 148 (br 132 (k 3 5 0x9fa4f3127f251633d) (br 147 (k 0 0 0x0) (br 138 (k 3 5 0x10f37d3f264c9) (br 140 (k 6 10 0x89a8a71046aa5ae5294789a046fcc46b97e9e8afa7ed7aca621568d15e54b159a2b2989f54a2a70f51e26c119a51e26c9) (k 6 15 0x2628d2146b99ab1043dae4399abf5492e2c4af5a9568117e3e9c42a4d366a7689a246996a9905ac3dae9d858aa70f47e262fc732ad9ac108fa775729d9ac9))))) (br 132 (k 5 11 0x83d242bf072dd42a888da8562659bf3d17e83aea6fc645f9a664a3325) (br 140 (k 7 15 0x5a8bd21ec2669c43ca7a66d049ea4a2822888724aca4c9d499cf4613e81cab7a16353d594e263c9937d8ac10e219a5b63c871c58298a2421cb73089da09619885f9f56529582c9149a196e6588b2869da9c5794a9ead465d060e52d5f4cc89a974747e72a1) (k 7 12 0x27aa15a56d1c5494946298243cbf388c518ac13c8acb05495090751d0f44cc4494a15269696a8339147988ce8cab6a846fa37311bedd226cbc950e21e496965fcc4448c2c11132fe635110e5f8f3413e8a8a92dd14b4ee0e8dcc54a134dd49492d059ac9))))
(br 157
(br 142 (br 147 (k 6 11 0x20e609672133d2fd6a2391bbda734116752672324dd83a375f24a25c87287674f5475b8509833d3360f191195ba372d) (br 131 (k 7 12 0x648c95b8c94258a5a6a34b2a22cea5a27494255164d7caf93d5ba86a8d043147f9c91398a832d2a246a1262b7466a7a515751925bd2d2dc4852caaa5296a4b24b7cf8ade24689839f1f99f20dc361c5459252d2cd63049eaf66f544ab2ce89a7b5f52e8e52d694b46fd466319) (br 167 (k 5 12 0xa0a735f1826f9568db2ea3ace6bb149c9476fd44929be98b4c45672a8a6343) (k 7 15 0x62dfd8b50c8994a2bddc4705b4ac7b2ad2e23d9c466cea5a7ab72ce872ea89931b49094c5a6425392c531345ba1a35b9bf314f6964ae5a4cc26767518a3339673d98256d6f3925211a5659c6b5e4c5bf9679cb7c66a7b438cd1c969438cb5c8c91944efe17e9729d9735cba85da5ade4a46457ca5b15466f96fc315b8cabe5bec48cabf9f2336934c5fa267f9c93954509a696d1a3134c6373f)))) (k 7 15 0xa0c35152665393111ac14189f92c6418a5691259dfc62912599df0e438b721eee3344955b69992a0c2515ab8abc6425e3313426cedf0cd35caf92ab6958afc953124ab0acf4b5061249549324b3aa34134e1a6f49f17e3059b2551460c363296cfc969432379b21b61182529a38919aa5a2686ddc8d9be691be9f8c8d337d1b4e61347155aba862b660d5d438c9498da1327))
(br 160
(br 142
(br 100 (k 7 15 0x792b291122694244a8f25f9f453b3446e8e37d394954b8fa0e87a1c8f895a373f43d0747eee4b20e8f97c83a1e9f9cc25cafaee65add678f93350e1e46c7307d63d095b92e7e50d1f83e2c41e86a994341e8e41d478d9319fa576310757d15469532ac631fe864e525a88df265a74f13a39a525293950d07b385998287ac8c15884baa6cb46cc15f8f23059b27) (br 132 (k 5 8 0x2d49e93a41d3952a84658a35a97edd3342d60e6fac22969a9114d86a92b1) (br 104 (br 88 (k 4 6 0x2b34328f2723457adc2de72a5) (br 60 (k 5 10 0x1d4a311949ca14caccab12e55a2a3aadcb5132609a48d) (br 67 (k 4 8 0x28c496323fa4eaf29c5091a4ba5ab7272b3) (br 81 (k 5 7 0x374972d43053252c647f1564b96a52adc3989d6ba9e8d) (k 6 15 0x9cc65294555150c2323fb2c6749438b04df26493579565ec4bb2c4bce56e5aa546ba8ea98af29cab2d52a5b88251c952dc9f3d))))) (k 7 12 0x92d65491e44f4b15baa22855f24a8dadd4327a92c9e9227a59525314949ea4aa48f295ac84b956b70fa8d4cb0486a4b3907d2556e51d1fa1aa29390d4c52558ca45b9075287d2556a5e887157833351a14a60a8d3d14a60a1c60a54cd4c8a5272bd37ccd27ac13c8a1b04b732cdf263072fb254898d2b74327ccb26293c1cbe8579af4ba3ce54319))))
(k 7 15 0x4fd2b49552a18ff0d4551b16e43e4a8a8bf2bb4b59e32d72868d8bd574cd434d321b199f93fb39251971934e1e197198fa8f312366f996232d71a73107d64b364b4517dbaaba5e95f9eace2877b6459b2715d234653347d98aaa13493ab47d9e8b12fccd4f61b09))
(br 163
(br 142 (br 132 (k 6 10 0x1a77b22d5b52ca5add2b058abd4f21d7595a7edf2be699ba3767a1a73da5c6c8c96e69aa2588afa32a12c2912c67a52c9ea2e3f07) (br 140 (k 7 13 0x508da912bc872a28faba1974b2ae6621cc914e57957332d65693b0460adc3455e39aee4accb1934bb0b7c3055b9e833b2c60d6e262d4d137c55b3733a5ce45de5655ab6544c6a4f5dac836ded5b6696f9ed0c2d4df60b122b71359d4b9c8cd5668652e62196b4a7298de67b07) (k 7 13 0xb49ba9fcad271ba62942b3cb45096339273511be8396e1f4cb434dd29689b15922354321d12488b72c5433116230aa250e624492218ad352d0f4cca4286be4c4c54f6960cb62cc5299684698b311bf2987b049caa2544a4a0ea1a529cd7d92167a4d354b29359287314a4aca52c116a51ce65a0af5e5334e4c92cea271235276e92737d4341e1ed1))) (k 6 10 0x66b2424f6155d82294af659bf0f4b423582b08a1d65ae34551a28cd4f5459896111b60b353d938aeaab1b304306ba65d8627190b727b1b4e56a44d0d4c59229c5698a9cc4da709))
(br 166
(br 148 (k 7 14 0x59d8715f50d924c6aaa58b759d6a59da71f1094c4cd8fa67570335935f16392a7b4b162a8b4e3a57925a294b57e133f2862c5095f943aab5c5fa3a4757d649a7272b24c6a24c51d62899c364e4ccdf28a98b8a57cd3b5afa34eb3252266bc5552295590de4091334efaacc951d58886d7d31544d33152764c3c1a34347e3b2d) (k 6 11 0x12d0cd29513256bbcfe92c95445bca72dd672a7071a74f6494f4e54958cc43249ed2539af8c92274915fa4d65314e65a2be9fac2c956539a5b44162bf27ec9af94569933b493f4ce9709))
(br 148
(br 147 (k 6 12 0x29d5760957658c92fd2d34e72a1c34a9ab2a4a5a98a7e4f49e90ecbab8ab56c9eb2e8627acb1ecab5b95f8dc6446d7e649a709) (br 135 (k 7 15 0xa914e45afec9abe298f6434c92c4a5a7e98c96d6c10a5aa6d399c531ee4a28a2c5ae66c96d69913f8c931a89526285498258b5c8f96b47f0e87232a792a8c588b5902d9afaa926266b0469ac64aad2ee4f6c6ac99a4f54b27aa8d646bd153192d5c96a7a9994b98931a289724c9f61ca78994a2ce53d2d1f4ce3adf08fc4eee15f7763cced391db38a94654e096b1cc6aecb) (br 143 (k 7 13 0x13d2551313144ccb92a3a4f5394fe1258afc8999a4951332e12609134c49e91a56c25435a85ba86b58ed2c52c5f294878e9253150d8491d9895f50d9a52d5f89b246fa72a1a3692b4c37ccb8ecb42a34337e3a37cd15468a32e6319) (br 159 (br 132 (k 6 11 0x9129e7a98ad465aee546d61af2556d675841966929561c89633d1970dafafc52ea2ad952091a5c958a95a1a29666c96bec9) (k 7 15 0x4553da597754e333111934e6258abc5f891b194b46ce65791b12f8b2bf0eb38acaceaf9a665587a5d0c5f96257c9539286af9a71bbb8c5add9f61c8d897770df5baef632bc57a9f1e2bd63a9c742a4d32367308d632bd4e57ece2377758eaecd2562a71d4569624a53cacb5aa74b2ef1b8ca5ad7)) (k 6 13 0x11550d1b10924e2aa9d2ca5aa629660c94d1a192b4c6671903296cd3a5a3695a8619b4354d134ceee44d434cece0af8c99269d2d534ad3343895a868dc75095b9092871954c98a874b4ceaedf)))))
(br 132 (k 7 12 0x9cc1d4f1961a6afd2e731f15f54c6b1ed7b32e3f3d065ddca735c546963d996b79285ac64631466bb14b71fe7216f254f6373f2925a55f59e9e6b8bbc94afc6e7e37e3f2b2361a258c950746e7a162b55ee72236b732c58ce67f2729e49cd747d3f9294f54e7333) (br 140 (br 100 (k 6 10 0x50c5dd53a18bbabf5192a733f0c1929966fa870f10f1f11f9ca8696a4b0704bdd52ac1907b38c15f99b27) (br 80 (k 5 9 0x1c686c114b2ae86b721e29686cb2263495e6ba4e52e3f3919a9ca3e56e86a5a5a9e91f50e6307) (br 104 (k 6 11 0x4cd0f2ef1f2ea5193f43d27306b22bd8b49cd79e959a5d0c166af9fa266b90e287598793d93c9459d439391f50e6296c1c49d3f52d1f5293fbe9712656f39) (k 7 11 0x334c50b36297a5296f5118f2957a5b96a710b5c786fa4f4228cbf29cabbe8df27e5b21eb252d2b1ecab5b94316b394cd4ac11264ad334feb21338f6846f90f596094a892660e45156686566c28389ea0f599293327a87a3e9399b4358493c9437e7a92c1d3291)))) (br 104 (k 7 14 0x5a925a1d244955e5996241ef2a4b74a494b0f25693a660b75192a89a448792b245f553a49932d17d2c5ba87af296943648b70be39a26c9a4d846e933b9907a593d4fd338796196d64aca9260d536491f6e8a4a7e8d0f2bc993433161e3065b3116e314b754d5f6494327e7f49dba56d4b5658354e5b39) (br 100 (k 7 12 0x83a3f2d4ad3f50ca2a863367f2524a95e6c23e9121d139291fa1925294876fa0f77127cbafea1a5b530a1544c14a8c15f8f224b2752d1f4cd0e184c121ce6314d3898b1284c14354b3912e5390e5ba0e236b1a5769374b49465a8c534c87a7ace5bd1b4560f4b2928fa7e69c3eee524a7a575120ec534f062dc55c1d6f59d394cd4f16f3f50ea731) (k 6 9 0x16eb515f5aa66bf16f6918b2d18f29f595a95631ec52de5a5661e20e879a759286469a6a51a696add62294b729e83a3e87b054331)))))))))))))
(br 139
(br 94
(br 140
(br 95 (k 7 15 0x56ccb2762a4a16f8864796b2ad6e1c59d6256b2daaa8536110459285961726cd96733119a2749f29d721c48510a38b2525488491c48f262cb196b756d422ddb26d0922e8e24291e9c88192a24479722e4932d5be65b7405f44d3e5390ebfa86cb4ece2478548815cafe29e86cb4282ad5264942cb4ee72172cb244a135d6ea5) (br 102 (k 6 9 0xc153d0cd727c2ad4e378854f90ecb0a15067e285121c48598982df2a2a0887a9cd737d83251929888934244a644e9c5315091d2358307) (br 137 (k 6 15 0x1bc2733f374d78be9bcc59651864cc60e276915464a9f13e7f132659b28f30483a4a659821573f6493ea713f2ecd324e0e92982d70f621d96459ae4993f32d462769fa7da6df) (br 81 (k 6 9 0xa113e47a443da1c5594241d922adb25dc671cc36a1d96b905f0d5929b136bbab29db044191e65992a5) (br 158 (br 53 (k 4 6 0x1966ca7c8f1728ea76df1bed7) (br 46 (k 5 9 0x5c9ae9da4e9113954902625226ccc44c9ba6fa0e92d04a0d4493a76c1) (k 7 15 0xc5c74a52e4659cc6fced2710ad70dd30596374c1474d76f87167499214c14760e35e4a54498983655f672871729da4e529ae23e4fc1cdf1be65dac8f9bf394950e17172529ae1be65b0465c9539438944750ea2a7629e4e277074c4dd5c9ae3316b4390a4c73a9295347582410b920662a0aa24886f9c539508df35d274ed824f))) (k 7 15 0x15f67c7f20eabdbd1f43c374832e5566bab65bb7c509325064a14499428a56085b9976112299122851be87b05254392514ac12c23753237d0f55d8292a1c4a5153b49c5b996b935c6635ca52e4839beab96349d57516c24dd3b92a1c82214c12844898250a1c9f5920e9c9be24499304246624c462408df60a1eb25d23e16f83996c7a1c8f08722d72df35eb26b))))))
(br 138
(br 108 (k 5 9 0x2dc56a0e518d35bae45ccec5c98b1d16e449a687992a50ad5fa1ed7) (br 148 (k 5 13 0x1430d35c844a459260cc49b034cf39d50438ae491324c198a946498249572cd182d710f989831d) (br 100 (k 7 15 0x13666973554d41c5756249ac2aaa624995ca4a6ed054d0c49bacea3a9a9c4852832598da4172629ba851744893666c94c198d6433a96e25954d4da98b1d98d441bb416048ea77512aacaab3315c88fa1ca727d364c54b39) (k 7 13 0xa15e5611c5252b4dd0dd13550ac256683692b29e97f7b1ba6d55c9bccca35cce4226b29c9ba314cd35c13ecb5ba6abf14a569264e936d31bedd5c8792253909ecd559b0b3a1bb599cae5422943750a5564a9cd64669a76515a42cd4539ae5bb055331))))
(br 148 (k 7 11 0x9f99da8a8237ccb505a6544d387cc45c96260cf487b146ba2635d13549322aaa0cc55b5c8c52a49936469ae4f635cb144ccd264adae4da26c5f9a713474991be53ae51216e31597310cd44d3e5f94e4ca2592334d744d8325) (br 150 (k 7 12 0x11330466a732530260aa292925a0b2466a766255314687ac462aa2bcb24c1ac8c93069a2fccd684acac6820e425374c51be83a3628e72b918a46a2483a36a6a4465a9aa123628e72a6ac4a891a5bb063b31) (br 152 (br 142 (k 7 11 0x16e609bf510c1268cd44e343347244de4d90b76485fa445093a4d9fd722fcb741db2d3172509924951b6c98223cc137f0edd182648c1535b232e3cd85255cd046f94632d92508df26ccb5c9256c8a721cd737d830f) (br 100 (k 6 15 0x374a8ddc692346ea6eaad4d2f151aa951b4951879bb893168398bc5272a8ad24beb3b92aa6ea1eaceb4878dd43f13a10bf5d513c4e549baaab4aa3352ab4d1455d4ea6c93b41) (k 6 10 0x62d646f98a894e41bb59505226ba26d91226ba2643d37534acd0562a91695666e544c56b545aa9596e86ea0f834bcaad6682b921e5a9bac1))) (k 7 11 0x2c5415446e858da458a834569c740cd32d4238cf6826e89d96e6f9ae66d055192b04afad22e682284c1505ba6288147cc1544978cd37d82839bb4192b2443d72449ba628a88d3a0c7444a8293aa291107acaa2b91a68797ed72bea8c4e4ad9))))))
(br 88
(br 132 (k 7 15 0x50b44c507ba6ab2d713e9b89bb7c9f98a0e1ee3ed31ae698a9cde6262ad46997615b312e5af4126e6294357d378dafc838cd2755d5154d9886763aa2abab96145cabf6dbc907328a6cc46f96f6d5092a2751d6891d62b2489) (br 148 (k 6 9 0x28689b7d1b0898e89b44e9a4688929d9b2523a4ab043d98a46d5b4dcbf6b9365c8d1182c9236c5943b5976d32d6bf4b63ab7) (br 150 (k 7 13 0x6fa9a8dcc4c156cb4972979365dc7c2b331345396b9394d9225cc943167216b398f84f98b0718adf46cb7306624c51fa08a78adcfd45b89a19db2a2fcdf43eb2a6cc498af266a5e8fd0451ad25ace64ac9) (br 100 (k 7 13 0x87c7493a3e1acdd3054323a66c7e4b413646e84ce868fa4b5f37460e3f411426996f698ece450d139c941b08c16e893d064a506a24758a6ccd448937a6ada29e8fa1e9b44c914693a304b9c1d9a29cbb2fc4f956df6e8b724a28d514d91a4ed479a885136df6989b244b95bda4a6a4a60d046fb74495be60c3e3b31) (k 6 14 0x365392e4d103bbd8b6c592550ed65d89cc96764950724a5ccc70e46d8b23b6bb9b4c6b94a11d988a260b5ca524682b51a25ad1b698d95ad7c0d792d055f8d892d0676bf07b304bf6b9394d97337)))))
(br 85
(br 100
(br 132 (k 7 12 0x20e4b90a4c96e6fa544296e6fa628711d296eaa323aa6887244792a4a36589f28d1d42929232a09a51d6f96ebf0dd4c5196f94e37ca74c9314760ecd12926aa6a7ca72fd9632d4d4293209d4fcd60f13) (br 138 (k 6 10 0x632a415d0e4aa6c6892aa50acc965aae9bab92a65f9519c90f97842932b92949ba1885534993069e2d296cc54183c744bdba5ca4a2e66225652cd) (br 146 (br 148 (k 4 6 0x8ea449b25eb944c6f93242982cd) (br 183 (k 6 13 0x8e98b313644766243d453eaaa871acbb86998b319d9514ee3a93cbc18b1d97a4f912545cb22a31377526226682cd14e14e96cc53f13) (k 7 14 0x1b359254a35d44892d63e6260c4c60a62cd0bf5c9362af6b2ed9b8994166d4444ee2b4a7233513988a32fccd4b68233583bf2b2ba94657e266692d336a3b5145acaea5053166a2636466dc4506aa8720ebba8eaca0a62645133652260896a1f31136c5556a3a1262335136e913838cd6085dcc5714fc66b04bdc1ea397182b4ac26ca824bc4b94683983135d4a0b36a38d))) (br 148 (k 4 7 0x87a833144c335be608bf135134b5965056f19) (k 7 13 0x14118b510a33061e6e92f4e6d2a0cc428f0f3756998a836119651a5e60d3c6ead20cda8af244da662a0c1c26e626c9a66eabf1313b6f9825b9272952a10edf13c7f43c21dbe4c9aece244b9295460c125b6e3fa446eae44cd9660a957e2c2b5b2d57214992be4fc1cc1898dd264a52aa8ea6b0726a8eb059b1928266879224c528cbf33662898b0a0e9cc749c9be9f54e332d)))))
(br 132 (br 95 (k 3 5 0x1a51d2345cb64c5) (br 81 (k 2 3 0x9bb44c5) (k 6 15 0x1355352947469d043711fc76cc9fa9b2717262a6d3b37c699be23d9662a54364de3f91e6fa1c5096a5d9be4dc871e5a26c98b59))) (k 7 14 0x4c5355346ca648d1365c84797f6517e3fd054a254a34c85fae49b9ac649393d37e622e49b92ca459541235294d6624d8689b2a5282b918a9b9dc546c98a92898a0e92b4451b04c512a43b2cdf09129d826294abf8c883abed12e4c14fcbf32c5c92a5fb7e821beb913ca15d48725498cbda61465fcc65b1d)))
(br 82
(br 91
(br 140 (br 95 (k 4 8 0x5095248b2c509225b35cc124f5b) (br 81 (k 3 4 0x2d64db5c8f8fed1) (br 74 (k 3 6 0x13b56c9b2ec93b2cc1) (k 6 15 0xd734e0e6089fabe4fe7dbba199b5954127eae9c85ae7eb4ab6ddd0c69c1d5730539208489827927cf423e7b671a647c8f6598234ccbaba7287)))) (br 142 (k 5 13 0x951e4172d94a67a2a2a0ae495b69a283a3e2e4d198b4c50662b518234d3b47e12bf2632d) (k 7 15 0x5055550cc52d5644fb5c8d1596c9a294b4c6598294afc5047b27ca113c8717295565a64f4b91419ea9aa1565b221c8d285a214268cf56a26ed1518534ad08597410a1659a417d9639ac69f5ad3b0d2df2357f09)))
(br 140 (k 6 15 0x976742fc49d7f5721c9544ce22fe861a331554a112b43bab2c55d7e4392e336868514689ace4cca0a8d7e5390b3909f5d9725a94f070a943d0e53a6443a1e4b51d5f88eafd6f43d4ec1) (br 138 (k 6 11 0x1429cced1f424890669c4c12a49a2fca9b6aaa2fcc150cc4428a2208c250a824752d5b4e24cae45494ed1) (br 148 (k 4 7 0x38cc4b93445454334e624a9a31d) (k 6 15 0x137a6a82712849514e32d1b5fb7450a629aa82b934420f39266820df5f97260c3c4bcdfa8942bc9b24492f46d395cda45cd066210abb244bf6e8b568c74a0951226632d)))))
(br 79
(br 100 (br 140 (k 6 14 0xdf1363990e48a1241d729504c5595cb2c8bbba763990ebaa8caba7292a0e549a65190749576538995ac4c2125f44c4aae4cb8be87658912b698ae4735196ebf146838a928dbecd) (br 132 (k 6 11 0x1b466a3e3e8d619b1550d544d51b2dd7e8399a89ae42759632d6e5a555518df34d698999b31146ac9074c6262dd7ec50c56590a4c9bedd) (br 138 (k 6 13 0x1968d90abf29c65ade62910829493b51b3e3c90ec892a26525ac8b75fae4256b29b0b92a53251a624c652cd) (br 148 (k 5 10 0x15b44cb4a1ea0cc444c9b2e4cd0fa668d46f90e62146bb29cb9448b944d2f25) (br 108 (k 4 8 0x16ebf1ad411e48728c2de3a91) (br 160 (k 4 9 0xa1a3e509bb1d26ccd13a1caf33126266a5f2d) (k 7 15 0x40ae51f54441d3f536be41d4d96ad229cbf6ec745a96e6689b335595366e314892e545aa89b879515e6d218adf6e85c97e5b8b929ccd2fcd32def22096b690cb5f9365396b0f3763a24b1318abf3365b31))))))) (k 6 12 0x8eb6424d7e51c24b9252509224c8d94663a5c92c366375b1a62849528dae7b099234da838b94745fc24becb212bb1729b))
(br 91
(br 142 (br 150 (k 5 8 0xad8dfacc646fa7e51cc4bd946b597665c7c65a368fafd2f) (br 140 (k 7 13 0xd12f28fa6d0919620ecb5ad3b56cbb3d09b5ad3b56e7a7913937e7a8707b30497b596f9dab6a3266a990e21ed6304c9ad8b55d88765d644c7364bb5641f161ec9741ed69dab7672629f8c5ad95b25ad64c4b5a5d96bf) (k 7 14 0x34491265091a2d923e16ad19ea628497247d3d6c91f4fd96a12824fd5b57e36b58a12d509659099dafc2e686b0ab63064a8f85fcc5072625197f2547e8210a2c96a3292f3e9373125eb92551f25eacc96d2c923e929254c6b243899274a12d44c90ed99e94347cb9cc65e27495284b54257ed3))) (br 132 (k 7 12 0x2ab4d0cba094d4c9411a48aa34a091a956488fa5652255654a4f36708d54d928c91f37cd9a09293272229a83a335f232df47eeaa313583b0ab4a2aa6d6440aca2be478b96b9b28137e8259423d966f9b26bd05324dc98b4e533d13512d8327b1b196a6dec9fcee82196693256b9494d4a6ca15f314839bc6d1abf) (br 138 (k 6 13 0x4e53f062a346d5b45fcb49d11aaca6d9226e529acc44d6b264a524cae4a09a696a524a57e3651ad7) (k 7 14 0x990fa4e8d21465fcfcc156e83191ae9394149d826ca346cd3492a72183194e64e5046d41d2f5cb249d85fa76b927e5fb5e333511a698aca5e912e4aca6d9219683cf45c93634cd4b397e8d04ea6cb95197ec98ccc4283592fd2f6484da4e5cb26332d12f2e5199885c993314d9414dcbf465ae4f4872fe4f29))))
(br 111 (k 7 12 0xbea31fc4ed46871969710687a6c44d36630ae21c9351aa44b8ae15d4649ad4c111d504c63350932d5b27645a4c8a9bd461a54123446c252d2626297315508cb244cd0c64391b0954afc4753626c975488aa1c9350889a6d6ad3) (br 95 (k 7 15 0xa92e42354e4a9225c92e22a44a1d42258b92b81cd2e574644b424915488b2eca737b2c5490b1b14392a2a22ccb8c845997194554221c695d91345445b3552c103653c8d9cd13b58cd246a633513237b774c1343d2646ccb2ed3b198cd424c52e47e2248d0d66d3045f11d1b4c59d91650eb68da4c961b498a7e5f24a62c549aa328eb04dea3) (br 83 (k 7 12 0x2648ea1c332128e8fc931468989e13e6e57146c791d26aa1a4f4f6091328d6abf9bc8999a28c66b0466aecde4251328ccd2e47e28d1b5ac5da373734cae20cd349cfc28d8f43887334c67f18243946b591665c3c89a8627731504930c198aab8317665d464a96a6694894b351d2e62b2f) (k 7 14 0x37a8c47d1b26d46b924cd32a49795f4bccd8faec21cc1278de21c638f84f57c2e526af97c0ea9b5a98a18250a6d766f0be37a1c60d134d9771f5189b1d457d4635a265f1723e93689c7c2128cc4c955a87d45542609bc1bc9947d764e94217d72876589d284a969a5c254a926c5b5d92617635a8c1bc875190a9b4b84ca5cb5699fc2e49b1bd970f))))))))))
(br 100
(br 151
(br 142
(br 91
(br 150 (k 2 3 0x5590f49) (br 175 (k 6 13 0x4944fc7d86891345612e6868fca42cc23c58bf46e76938df46d0e2d4d12f8d2314a13995d5cd2462942a8a92d923f39) (br 180 (k 7 14 0x4a48692a50aac992f46292a50d8d3b21a2550dc39326fa6692a1c989662c92a10f298698a5f16a692ce5258a5084fca61a730a12ac874ee629c997546527d05193e58b7c5ea9d254ee62a49324c52547e52b9) (br 190 (k 4 7 0x43d2c2d73fa59828aca492a8b3b) (br 165 (k 7 15 0x1772ac992f42cd222cd466ca66872c2bfa9283a4b3b13b262a4e7d223458736843a446dc6899315b25a97c32c613450e6910d53ad69296a999cc364b59885acc6c2304b3928ab2f6868f939839f4598da24a6f96f1a20a66b91b2e190f2b1295356745) (k 3 5 0x9caacbd4a54d))))))
(br 111 (k 7 12 0x14b0ed3b16c7b22ccb2fc11d463f91aaf93147e6a17258a9687cc50d69a1c4985f957512350e33d9c439a63392610e4753d4b46d3e34d5747048a1e3fcc567236a2156a6ae687cc455c35a614936b16aba1843d0e4e93e49957314e66aa7) (br 95 (k 6 12 0x12715614e5c9424e9fd8743a4ecb46c5294eafa869aa4e21ea74d48d49d264952755b045dcee43c6f235351fd4ea3) (br 83 (k 6 15 0x52ccb10eab34c92ad63f90655a1e96a966e8b31f5514693ba1855cc5399a94b2ac9369c1c5cdba87a5b27) (k 6 13 0x32c8710f1f1a687a968dd1c364fa4cad64c64a32cbb11aa36882d51b492d2428c54d55192ad6a796ac9cc5394f8cb62d634ec730fa4ca4a2ecafa62a8a8d0f68a1cff07)))))
(k 7 13 0xa898a698c587cc48fb353b262a698253c4c69a863162634d9a9d860996a7938b58f695e5ccbb4db329743122aca623e9965dc9c34e96a1a4f3b5bc351b2a2389524ce866285c90ea3294d32bea1aadbe50cc518a5cb7d3e234a9172d3538a517a96ae4cd878bd4b45a61a62aa2316ba5e8bd5ccc56f15))
(br 154
(br 148 (k 6 15 0xa6c251913e9d9564396e06a27ced532acb79b94d46515ab9199fa8edf0ab27cb79b8b9334a59fafcafaa6a3c3c27d4766a8a89c7d27) (br 91 (k 5 10 0xa4a96a1a770716347146ac9633f1254267ebf17f27098a1cbfc89331f) (br 157 (br 147 (k 0 0 0x0) (k 6 15 0xa5d1d5f2964652d50d5d52d5bcfb1e2969fbf91352ebe4b54b42531a78cd3fc1c98a8e544a9ad65ae968ccc60f3f2be29c979fb2ebf)) (k 7 15 0x4fa3e25cdf5fd7c2fd3e87a1c136659435dd7c37ebf7714b32d13afdad3f0710e5fa1ea749c92982a18672d4bb28c5194f89ad697286bb9dc669fe0e14660c3d0e53c609973f5dd4e1f4a741d0921c3ed7dbe27eaf9dc875f8b129ccd2fd2b93aaca199614f8996266aac899625199a9f2263193218b1326d569709f508d63e96698a1e0e46452d0e498b9375573150c7d315be1beb1335138fa4f47))))
(br 157
(br 142
(br 147 (k 5 9 0xb11fc871629704f21c9fd9dbb67d2a58adc4b56ebf) (br 95 (k 5 9 0x872acb71676fa3637d4e5593e4649ca36a6d9c92d2c92dd56f3f1bf4f) (br 91 (k 6 12 0xb4d9c8ad7c98abf4b02189e9521ca32c4a1dd4de28d4b4f97b254a367c9f3fc1c28e0e28cdfb39673c86fd9d622c73e0b1498760684e3ea5b07106973f) (br 159 (k 6 14 0x1bc9b2cc6313662aac1194babe7b13c5f12c5297a6f5183ee0d6734d56df1fc1f53153eeea38a311920abf4b2c498c4ccd83a7c37c4ab047b28d363f85199b078c91352c9928cc14e54da89a6a7) (k 7 13 0xa89368719c6317c57d0e18a97559bc51856ebf67254cd0cdafe7d83439fc57c934b89e3f8ee314bd379194c4bd43898a4aa1a6c5460ea3c64669fd5651da6df1131ed2ea39192a26e8a55196266dd42c52f830ce4c5be314b5559474b29298c4e0e9f26229731a38faa192b53d43b38ab50c364ce2197627b3e9f2da3ea3246a86df1fe0ea7)))))
(br 147 (k 3 6 0x27ec1425434e51b) (br 95 (k 5 9 0xb716e2dd575759c62abe258c63793e2e56f3f0cd92925162a0adcdf84a2737) (br 134 (k 0 0 0x0) (br 159 (k 2 2 0x28319) (k 7 15 0x52e2a8ca7c8aa4a5ee86234bd1154f915d390ecd2f6d2d76ae5d54322aaed5f0e2f44c54ecd5771e27cb722b37bf9154944959b3150d5d232a88a9b34b1a1cdeeedf0336af1944d1b287096fd9c12ea324c8722a5290e4ba7c84aaca5ab2b76fd7c4c4ada8a96c65bf47))))))
(br 160
(br 142 (br 91 (k 7 13 0x5dd530c1a1a1b5f13f98a1aa4a3695a874715fa3ab6a9a86c793e3f89528cb19fc1c29aafe2d8f17d6327292ddd539fafcaca7e49543589254e4cb46d535fa8f27126a3aa6b58975cc6624f9b1f56f20929534ba41cf257c5da56875885d937675196b5f8a6d4cb0b13475aca397c306c283a9aafe2e971f) (k 7 12 0xa749c93afcaf9434b5318394b3363e32d3353d4346d0f5fa7c998dfafa7e098d4d362fa9f3f8397e10e3fc1c65a9cbf9394f4fc3b90ebf41ed6ab1964ad0d12b69a333110922d564fd0dbe2d569364699568ca87312cea5cb60e20e871a6df19a9f8fa4f47)) (k 6 11 0x5cb7cbf46c9fa8647d375b9374653f29aaac7ea6a3cc46fa36e299aba8b93364b4505b9970d2e5318f94e47d375f85fc34b96fc24988bf3363327))
(br 163
(br 142 (br 147 (k 4 6 0xa72151b32d1f159afa7e8faeab7) (br 135 (k 6 12 0x14332c09b53aae628fc1c14b98e946d55a5a99b7c266a7a7f1350c9528d96233296f8a5cc52d83a7c4c52d4a5494354f47dbe344b59a2a7cc60e87) (br 131 (k 7 15 0x1512965b839a2719314b71be9b51889c64b7368df29cd32ded22dc9f1f4515a94f575b3392be8cd0c172b59c85199b8359d59a48d137cb5336332d09b304bd10e4daac69d35be136ab5356a4fda25a69f31) (k 6 12 0xa332d4317357ece4e56ba5adc25d4b5394622c9b32d4b46d3e5ac4dd2d1b4ad6e2d7315251950d3329e6d4252b5584dcc51953c5b9a6eda9f2b1725e98252d6f1f46d0edf)))) (k 6 10 0x335274c493cb51321e6fa37451be464c550e628fa2643d434e64e5bc3429ab74e5438fa7e5393118b0d5154d6fa4f09))
(br 91 (br 142 (br 147 (k 6 10 0x25641eb241f3e41d1f4389318279b386f47d624257f5f11f2cf5f4a90750d3fac8c125d5b32d9b54d7f1910e5897f2d) (br 131 (k 5 13 0x14bafc7d53079a5946b3ab257d62c7a3eb5cfc57d539cd0c9fcc414643962d12d6bec7ab32d) (br 143 (k 6 10 0x29b695f55f0cba9ad632c4b26db7afd9c45596bf02fa4d2eb7898a7e60b4f250df9898361536a632d6357ed74b) (k 7 15 0x58c4e52555ddc6324abd534b5a36a6e3c849513064a99d7c99a4b5316ba1897a585f946ab63c55d7c7b0ab26c4bbb95f54716b189b58f4e5df1e4c6a74b2c612d6355a976b9f93f5bd4959d0d4c56b8d82c49928ce65eec643d7e56df)))) (k 7 13 0x27f194542364aa6a86234b18694d14d5ae973f8f886cfd3950c9cc5492d35be235152ee469635d2bb530b168aab4d9bc248c859a7ea6c25198fd14236121ec9f2c484ace8aaab536f85fd4c4da356b1b45fa967d14643936bd1a74d8f88aa32bd14b5c55992b26ba94b6faaf5d5366f3117e25a99c3549af8b160cbf8fa365dd53234872fe3327)) (br 85 (br 181 (k 6 10 0x1831dbb9dd5729c21cbf29e4a14f1d53596464a960c3c2fca321cc8b36321f4873361a8497757cbbd3d6712ca5aa699a1e3adf11398a4aa9931a1898a9284d3e7f07) (k 7 14 0x32ca330457e124c61a8cb7c66a26a2a630f15f2c5095fc9c8794e50d3343c8759c52cb128c874bacf5f6f81fe73434fd251314651353e7ea1a1f538390710e7f3348390e65a9cbf9385fd7d2724a98c1f362628ca9f0720f5f59c4967e96a630f2fc27307a9a9e5fc4c8394e5fc9d2bc195f087afb7ca5a9e99a7e98c3d2741eef1d)) (k 7 14 0x41c8e936df14394a7e50d0f83a4ea72b6bdad643d3fa58d6bf13346ebe4c4a55dd4d50c66a275f8f95f9f94e52ccd44c536123362a8cb7ca79b898a129fb2ca346c6591351cdd7e37ca32e54532d31878df08baf95387a5c87afc29acb1eca3265874bc7c671398fa365fa1e871be87a9c98a9253e72a18a18faacce45acb45467f25afc1e3a9f))))))))
(br 108 (k 7 14 0xb31076e9258c9a69f04fc648d839a68720e5acbd2713b27e3293a5ea713e46d076991a5ab5c41d43539a641d43a39074f8a1a9d8b27c5b2cc4fd2e5f0f14e4fa768d946bf17e60946ab0bf234fa0914e55192afc8d2d4e225e51ad4ab1226ba3ebf5066225eafa2abf34d722fc99629252ac8720e9fa3f4b092d2d6783a8c282b34e67e6ba628fafe32b7) (br 140 (br 96 (k 6 10 0xd719a6b86b6f93932c6e91653b7d0e37ca33dd1c24c8707921d352d4b6a76fcec43a1e578a759c4f4f4af11a20f4723a1ccd6faac4389c96a796b946b7) (br 80 (k 5 8 0x4399a6998b070993c9465f98ab70a743cbf4f96e55b2c9e8d68997e519276598b39) (k 7 14 0xf2bca52994e437d3e5ba76a3849f033d2765bdc53271172ad9ba0cd4ea52995a55b1325fa4edd38d84287474ecb7389474ecab28d44658cb2dce213edf18cc4519966f862a4cdd2946f1ed3b2dd328120e51cab205be65887205328920e5b99627cab564392045faddbe17eb79282cd0f474ec16b3d4953b8390e9f2dd3291))) (br 96 (k 6 11 0x13d0b35914299494166b24cb746e8a1494dd0e6b24d4b29c4d7234b73c897c3cab4b5133114228e5a14183a4a8fcd54349c43a6dbb3921e44a5b29) (br 148 (k 5 10 0x6b94f2522492b142a36949d7e24ebfa09256992f32e1e47e5ab90c50f5a6a08f24696a99) (k 7 15 0x494389ba629e462d645351b96a2416f6952da634f22196b734d7e31453cbd47878cb156c493e5ba770746d619685593edf1be53cbc87c951b6eae426dba698bf4b453a4a8da4e2c60e42b742949bb49693fa8ad35cce45185f9ae8b29d331ae4e8b769ce5515ca8407b4bd62a8d1d5924ca56e942990e2b0871564f2a69691565ba77750c2b49472dce38923e83d8487c94838bf929478fce57341))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, false), (133, false), (136, false), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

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
    ClosedState 115 238 (0x10400060000000000000000000000000000, 0x9fff80000000000000000000000000000) := by
  exact (br 137
(br 107
(br 140 (k 5 10 0x15d33c37cc33466237ed267d1448ccfa2a5f510bf5154ab499f1b1aa669b339) (br 105 (k 6 11 0x13116323163170a3589767b1225fa1c568ad589123ea648d8bf2584b5a2b1244bf23cf645a7c2bd09689474ed2f45d76ab292989b2bd) (br 154 (k 6 11 0xa6a65551625e94d50d2445d3246d4e2aa46ac5492ae1261ab4d9112a68b131cbb30e36678ab30ccf8494d96b4458cdf84a0731) (br 168 (k 6 10 0x2c57d2aaa116d575034692b4943494a069ca5a97ab4639be8199e6321250af29c9374e51f4252940e926ca1a71) (br 156 (k 0 0 0x0) (br 70 (k 7 15 0x5a4d90c72ee629193795c249ba5697c6c98a3695c0c2af799d9b297a6f2d09bd1576578bf22caf2ecbd6f945ab9374b5178189345d232649f36e135f0b797681cc5374a6121bf3b5365a4b637b3212aeaae5363696e9452499365594a68a2ed2b4a6128192d8de5c48d5b4a68a96884a534598a93891099894d9da5681a364de5b7b) (k 4 6 0x36c4c68abd15f03424cf)))))))
(br 143
(br 132 (k 7 14 0xcd5897661a6c2eebe61a345166299e24c2abaa692a5095aa495d536aac4aa42355752d692d29b1fe621b664cc4cf5a68a52d6951c56993459194d55d4b53c67d24dd99abb6d2aa2edba375619da964ee92a396154d49a28c2a76dd5266630aad334dd94d442c4df31e2e4c4b1263454f9326a992678d137652276a8c5d5731e66d3) (br 141 (k 6 9 0x52d471126895a57cd3678c34bcb6cced34918e15b3b4b94731cd367d14afa8a49a8e234a99d9a74d1423e95a31cdf33da251dbb35) (br 165 (k 5 7 0xd15a4699be61cc4b4a9b3b4dc33ed631d879dabf33) (br 168 (k 6 11 0x67ab4aaa8453e46b4d25615350d2d2cc88936ccf3661a17aa926542bc9922f29966466a6a5db24d96e886a955d18e9bb3e9333) (k 7 14 0x59cc726cd32c6b7b2e638c769d3431dba68a92b3cd4a6ac73716d634b6da69ab3cec67d7c9ad749aa9b4f2daa493b4a6aa869473d856ced294b86997e63c5cdb26edf30c59ebf33988af31d7b26d5f28ed39186f91e51a6dab62c99b2cdb67886b72a922468b24b6a1b69a6d144c537bdb166da9a574d3624979a74953e6757)))))
(br 111
(br 155
(br 145 (k 4 7 0x232a4a62636ab45292a2d44aa9525463339) (br 103 (k 6 13 0xc3272968c32c4af57e669b2abbb6ac515394d945555094b6da2c4d54bebe9aa324b4d76b15e5e986cb0b150935aaaf31b0a9bdb2e5ae32a8a6b4b) (k 7 15 0x2c577354515574cd2d4ee6254498d7e9a425396e9334c53bbba7cbbdac4e66296d4c2a49b4d6624a953565a28c9194d5bb1716d545356ea922c491252a94d6624c632c32a2aba7296a8a515194e53b4a6632f)))
(br 139 (k 7 14 0x68a9b2d0cfa29ba8ccbc162a934c9b46565a2a77311534ee6297c0c534d34ee62a8c244c50d69952a8951514a2cecabc8e333928aad8dd4c676a891f35262acab6ae8c318c7f2fca957c5897ed3a69598c94d59e6a4649ad35599c8b4ab70d59c67c64b2ae2a68b1afcc68a56ccf19f0d2c6a333) (br 151 (br 99 (k 3 5 0x13524667a5b5119f19) (br 83 (k 5 8 0x2fd533dd6c5092a869a2a517a5895ecf058aa4d34d68aada7331) (k 7 15 0x15f5b481b4d195441dc9f34d46b48a4abea89dc639986e91698afc6781a37770a2a7d7a6792627d6221cb16188b578c32bccf670bf34cc32bc6bb58a159d319d8bfad88727d7617f5b2ec2e34d5f138bb56c6e17e318d6579876b6ac98ced5b2393940d2d5b5454ed5f2aa81acf51464ef57))) (br 167 (k 5 7 0x4a5454e53517e6194b66d9eafccc8693b4d5a32d25b23) (br 179 (k 6 12 0xd3438961fcec9da4c7b1a69f63d832daa8d4c4b6964c5796858d12dcf97a81d6e76145989babd2c4af9998b21d4b40ea65ac5797a58d2d9f5f) (br 171 (k 7 15 0x52ea73102ed524dd4d6b98ab74530c98aa2a2cec4fa7669aa33914da99319d9872d276a4a8a2aaa2cee731914b9885f6935515269a3331a2aa22b7459d857c64a496598aa48c9bad39c869cc50d5465b2307b5767627d8f4ed8733) (k 6 13 0x13125a91a633b2a2aaa3294a9226677236aaa077f2fe7652e62a984fa074b46d9e91ddc4f99e65997579235fa5c989533d95346d26266848fe48ddca5aa7974f9354b53346d9ea7)))))))
(br 139
(br 153
(br 103
(k 6 11 0x6895b868c793b6558d7198d15371314356d54a6a69d34aca3228cc74d92b69a6b470adb68fab3b0abc850aa61b51)
(br 99 (k 4 6 0x5095a68a948ca6add28aa3a9a27ccb6993731) (br 95 (k 6 14 0x5e6a2c5a6aa28bf5b142a50a11c47fb6b4acb95bbd9571febe4e5458c8b169cc4528d32c662c2ab49594798c3469a329ca6add) (br 71 (k 5 7 0x1352ae3fd7c9aabfaf0a5a2aaea6e3d2f1194d6de9789b32ebe9f) (br 67 (k 4 9 0xbb69986658d3bf8cbafa7c6f2b72f) (br 63 (k 4 7 0xcd374d336cd525e4bd3ec3142989babd) (br 151 (k 2 3 0x15156cdd) (br 79 (k 7 15 0x9bd34b1acf45544b3ae757137b6937bd8bb8c94d9a8a3aaf3162d7329b794356769dbcb694e55e62b3ab7cf196ab947bf28e9bace14268a1aa91313748e53a1aa2aced31931929b35b7ebc698e77f17651afe4d97b65aaf5f) (k 3 4 0x55c5d959536de6f)))))))))
(br 129 (k 7 11 0x2a53598cbc5e9fd4f142a692f6eab6324d328ecb26b2f98a7c659b24f9aa8f0b1595799889daa69acc6b6a68d332d4a4d5376eafc545459b9359d9199ca5a196bf1bc7f23cd198a5c32e5eada324d68ecf) (br 132 (k 6 12 0x2fc2a59223c9f5dd8c3f9536f1313466a4d935a8b1c57d7b31e629c8c795d5c2ae9f31c7f57c58afccf98ac24d52b689bad3) (br 150 (k 6 11 0xc9364d533cad334bd0c9344c34bd5c4d9314353e2a49b539355faec4daa29ab1c4ee1aa684f8fec197eacced459893b4bda2d3) (k 7 15 0x4649c93963dec9ba469791e4d6724d5394b8a2c658f6f2469d8a3d15559aabe5554d958cf4e65ed314723cc763e6267ab6a78c733e5e9b93528f1934e736326a918a9a8b192f355436735d04797ea9325d96e4afe66629783657e978c7b7a8eb2c648caa45bd6551d3e5f96597b4e735715baaa3214a9199f192aa5299ea10fa52ab54d9ca1b51)))))
(br 103
(br 151 (k 6 13 0x8196b61da640d465798ea72068d98f4f15159c7f4d4d3a49a359e3253dba51d5f34e1a63ccc515526394556d4f5266a8cb448d98ec3) (br 155 (k 6 14 0x12b09ab2cab36e8ac692251ac6af147a296b51d2c2c42b4d9961ec3f14c1f552cb3f97f186cb5783ddec54cac9f51ccc26d194d542d78d657d35aa8bf26ab1bcc6c51a6aa8a32c7) (br 175 (k 6 9 0x4d499a47872377759ca72ce98a5666c9b58868936b13489b32d314d5234f93126cd3465aa232a8ccd230cb99cc6cb47) (k 7 15 0x4cd234b4bba6c4baaa4a533bb899c35555454ea90338ff33bb8d163cd452e6618f3352d368da5691884cc5551f4a2a3691a569c8fa99ab4dd698a5acaa2ccc59666a495f5d346320cb52d3e8198f332aa86ca523a88bf1362fc963d92655a7c40cab515315deded89525fac66b4726695a464ad234cda6297334e523a88c78c8b11ed779a93526c7f4ccc75ac96c0e9f67))))
(br 99 (k 7 15 0x4ed6b0b2aaa62c313346dba98b6c26ccba88cba2ad72314a29cd1424d3244c94f898cd55134d620994fb75315e93526c98c6551499393450991d1c54d3b48eda4ce324eea24649b2475113ed3a3d5c9aaa29194548d514d68f4f13364c958c899569a286942464d14345095a4aa1b3926b1bbb9292cf511a7396e8d32a269d152d918d34e6632f) (br 151 (br 83 (k 4 8 0x2ab5b2ae3fa9422cbb3654ac9942af27331) (br 79 (k 5 10 0x4cc99a07771bc8b4dd4f30d3113340dba91a62af) (k 6 15 0x35498a468b2068dd3c86943331378da1a98b0c58834cde55d1c559dc6ca1d3764d4a50869ce4d14cdba55cd316bab9a7454b6464e4c398abc45986d386eccd4fa3845cceee25b234c55e8f))) (k 5 11 0xdd524ad152b6aa29ad544cd79324cd2acb1a697752a46a121236c99b0d524cebe4e5458ca6b31))))))))
(br 135
(br 152
(br 105
(br 104
(k 5 8 0x1632324658cbd172f62c6b64595e65a7c58d9643966578af58aacc9)
(br 110 (k 5 12 0x184bd0adda56148d65a3aaaa693329e9294ac509) (br 62 (k 4 7 0x15e529565eaa4268c24ea442cd12bc93ac9) (br 86 (k 5 9 0x9493a9128eab97e639ae8b89b53ac451d3345ca76791a5997aa9) (br 50 (k 5 13 0x145668da96ac48d2749f152bd354c92444895e6ba1289) (br 44 (k 5 9 0x134a4a8b9d6346d2352d2749691a6b8c2bca1289) (br 38 (k 5 11 0x52453c256252b34d532cc72f45eb2445c4529cb3649aa58a1289) (br 32 (k 4 11 0x2c43506d4d55ea45792350944a2b6d21355) (k 6 15 0xa929241ac4c929a4188d19284b369210944aa4c9658cb2ad4f8506f94a1eaf54d1b48d42512bcaca8adb45e9aa58a13550a90e448a24c95e8baa68da588b12459a35)))))))))
(br 154
(br 129
(k 5 11 0x1f4ad6693652aa48b9b64d9666ba2415b69524a94a59a6797e6bac46e942669b651d7736d36c9)
(br 149 (k 6 12 0xc199eab16244b42cbb1a8acbcdb1566dabc2c59e6d91755c24225a25e92f2ad622259219653d5466da48adb54953552c3162b686dc2542335a2d7) (br 161 (k 6 9 0x1935ed4b55c376d2b0c54abac6a6e341bb17b1abea5de432d6bb1963bdaaf470c4dad2f51e9255f1635ebf6f) (br 181 (br 95 (k 0 0 0x0) (br 165 (k 5 11 0x63b0c2a58669186a094cb7d155f51c58a82cf0b9a9ea929d6731d86a3dc4a096261aaca4b2f2f) (br 151 (k 0 0 0x0) (k 5 15 0x6f571144a95b692a2aaeaaa2f3757ca4ada6e99747346a389e6d98e8bd3d1f)))) (br 185 (k 5 9 0xc335d8b18657cf77b32cdb19ed3926c198324e8e6d8df97d2cbf) (k 7 14 0x4be6ea7b2c57d2f3194133d2f499474bd565dccbcbd86a7d2cdb1864dd4955a5e51d4f57d2f659b629d5733b4715eab36c55eeec34be979b336c7b5651e965594bafa5e8b94b45d1f6de4ca3a2e53cddaba3e9794f2eeb3dbc68e346dca5475e4c7a5e2c51cc765ada6e8bb986ab98f8b555796bd3765cafd3e97832aaa4abea68a097adf69ca0b2d57a3a9e8f8a7dc4afe746daae977b))))))
(br 161
(br 84 (k 7 13 0x455a54b456d94752754d0a1344ea309125353a57e2a9b08a99acf25ca74d964a695a2b53b092e2acadaa6d2c618b1c5d57212a7c5852b3cb5b0e665ac329426323ca53455f8d30a5394d3286a4b5a2b1) (br 100 (k 7 15 0x8497c65d3c9baae4fa2ec312252912589865e9c46188952ad662d4f30cc60f2126187495996c59092f8dd32e9eb1891295152c5865e8ac538d248966558716197a5f99e3919a84b16424beb1a9e25d156191c5f9565e954b1a9e52533619fc4cd493455625d6625d156197a9b) (k 7 13 0x1ba6ad9522591c4568a56e9ae6a97e2fd42690ad274a56197a32cbd509e41e542811aa30cbd355228904f99e792cb5922b49568af355425654952912d11ba4b585514f22d299b34bd0ddb4d94b2d154da48ada93691e49144ac42c5851623ed956d669aa689ba65844ab4d5294cd3449bac58709)))
(br 84
(br 182 (k 7 13 0x7d2352d0caa6a5a5e8c324c9f235a7292bd568ad6f41868aded252d38e84468a5937695ea5a17b455348d4252dd0a242342d6250956866ab48f37cca33ca568852e24e252c4de25694b4ad425123441d28489234eb8d1453eab2648ada488fd171365195a588d1f6668b999325179ba5b15) (br 175 (k 6 10 0x3eb0aa2aaabd2345e966ad0adb2a2a614add29475673aa5a8acd0b1ad8b2a6d972d14a6f9b6659934d) (br 203 (k 5 8 0xc8a0d5b29ea752cced2455471537225554d4cd4b9b85ee74b2b34b7d369229bbb29f5764eb77b) (br 210 (k 4 7 0x1d30a3894296a9a3535ab49a2c091ead) (br 217 (k 6 11 0x15b53cdb4ccb8a074533b4919632d3756cad94b4d53e6630c871ec9327cab48d064cd2347d4f6d8cd536937b) (k 7 13 0xb29655055996d3d550d6b6f4f645558b955b8d146359daaa8b4b1776673b4929a2ee8b9bf4f5354b41896a9b5764cdfad94f61c7745cd0b165ae6657d1d9614bd4ae2d8b0284d5499b0acc9934d9b8ad234552f4ceb34ccd36937b2ca5c68aacaaaa0945a594559555a4941302ab98db7d542b612ccd3559526f7c1))))))
(br 77
(br 182 (k 6 14 0x3caac810c2a4b42b2a2a1ca12ad2125994657956a12923ca9466a448914a5087d53512c9061a4512a0902bd) (br 196 (k 4 7 0xbb98f4b22f4f1456695a3257a6ea5b5f) (br 203 (k 6 11 0x36d1748d5b26691a976b246a3d5c6b99e4b98e7b0d733d625998e61b7c679b68bae6b5aae8fa6691a975f) (br 210 (k 5 7 0x13336ccb62d2352cab93755cf6324c7112c32adbe28489325977b) (br 217 (k 6 11 0xb5c5d5747c58ccd231571de8e4b66e56e9e8f94753d1fb596b2159337e6637c975dcd736e064ce477b) (br 224 (k 5 8 0x149649a2ac9e43491264a4464b33812aa8fa52c6b0a99a8b09) (k 7 14 0x28b4735d7756d172836b55d1f19a1b9be8a90b332caabc8ca2a9b4b0579c6ae55c921c47e344ba1ba91344b12b2a4a1357292c8ab63f5685e9c4536926eb22ad56cce40d3347d2317a61d5cb1a468fdacf633cb1344d7324c7162c307d1558566b1aa6aadbe2bc892f4c965dec5e95a17b7567565556f62f484ad24497a64dee2e48c7dc29335ad5b48c66eeaaaa9b4b338589425292279224afb265bcf)))))))
(br 70 (br 189 (k 4 6 0x10957c84a848916652912afb44b1) (k 7 15 0x31cb3354bd19a6eac4891aad132c31ad159515acaf2a48923461222a48acabc9a5092f54244db4294d1226da58e942bc9f669b66b9aa1ed8e689655e449424a1226db9717a669ba969695e449424a1226db89)) (k 4 6 0xcf2bcdb32c3752265af4c9)))))))
(br 143
(br 110 (k 6 10 0xcb36c4cc3ed8e6a4d54bc4935546daa1b0cd31639a937a19a6234d35752119335b6b349ba8e94a56c4abea19a709) (br 104 (k 5 11 0xc92126b8a961ab4849348494a5d1a66d28b8d0c32ccfb5d1aa6b9868d1495164650d86cd) (br 86 (k 7 14 0xa2b7acd28ab5935a7a137d29eb2d34266923cb12b4912334c3548cf356136d26a53d33286c32db09a4e7430d334254fa4a42a896da0a53852125e889426db7918e19f374ad234a61229509a7833e863fcad294dd3534dae5068b55186b6a824d529a7a8a30cd533e1361) (k 7 15 0xc9264af2c48494351c90d0537515294ad548494526f09aa8d74270a14a21522bcaf46db68cd35d095b4668ea5e93bb5555420d75ea846a4256d0cd426daaaa84825356d274bd3244d59aa6a849a30cd7424849092776aaaa84b25150914566a12a1328a2af4992750913aa92c4c90691fd7758d9a849b56ba8aa13886d234b12849d1626199ea916d61b252b49))))
(br 149
(br 107 (k 7 14 0x2cca72f4a68b2d25415352db69493474a455295352d4bf2e5271245d5f48ef68d084db55a33d23455a23478e15b211c5414b76a57cb2db55942693430ab454cf688a7536aa224d1535294569266467c25433515a2c8ca388fa2c5a2d3) (br 132 (k 6 14 0x50d3734c918619568db6abe69957a1d242b6aa2b6926b52b412aa9bac269ca42deabe4541605932cd695b467de55a33da219acf294b35a453cce9335) (br 102 (k 6 8 0x1e5590992a6daad1594c9624cc9929ea750d24af8e253549a194f5b66a69b7429c8a92e91abd56252a4cd48ad0ca96194334d62d1) (k 7 14 0x48c3651a9a952db1965f97aab1ba324fa295122c48956a92344dd2f4ad132449b248a36da08d2b6aa506dad115daad25522fe53b44a6b7453e2c4c95e99ac76d2af49a1b0c36cab5ed1a0b4db5a26c9228d03d5ed1a471a26e955861a2364d1a1b0cfe2aa55692525a2c329552afd64d3))))
(br 164 (br 161 (br 151 (k 3 7 0x59ace9ba474535d5b) (k 6 15 0x5b414b6761c5fa42a8d1d578496565cb6d455b6b8a3d755752eb235d8755d51a2c8c35e471517951e471b1535454790a2aa2cdcb1adea39ae51cc384a8b350c38aa8b33)) (k 6 13 0xbc9af4f58d0929e52cb2d4e42a3a3697db48da5297aa4142e0966cd8aa9e6ba1251e36a2a5f3525297a6751)) (br 167 (k 7 14 0x1414a52d2f2375b26491b848c336c8e3448ab74aa15f793250931db4689ba710c33262e5acdf25a99db6a67f1294255aaa97752da24a51545dbb352aa68aa45e55aaa9336ed4452ca599755344aba2edd91a36b08dd1bb159a8bc952ad2a69193ea3abed196a6743) (br 170 (k 6 11 0x11755e12a295d455af230b3536126bcd46b99348e8aa3cbc588996b9774495e35db2548a8d8e522a2a1c85350cf9aa871b4a61252cc199eb1d0ca94a6b25668b37) (br 110 (k 6 10 0x52d57595292f35126ab2a9a94b3458e42a6aa3430a8c866ea3a6694d645666e296a299a526dc2490a5e9497b5b) (br 104 (k 7 13 0x109242a2aee5059e8adb451559506daa914b5994552d9e54d5752cd78acd48b85e6db354859a4b51746d3748d211865899f356b921ac8acb3cb2adb69196b7c8e8a4d61343084b2cc9b69522136d7072e16355962cd16667962d7426875b) (k 7 12 0x335969956466b249bc24618d26b8f244ab22255184959122891865ea6466aa4448c2a69374cea309a188925e9956466ab244cdd2911b4a66f09b0884db4a91af51161669ae84d0eb6ad03cdb44dd9a6d97a992bc8a96691b0c8926ea6a669aa53092c55b79)))))))))
(br 129
(br 107
(br 139 (k 6 13 0x15a52cdc212a7db49956cd52d4e4425599b8a6cde729ad542b26cadc99294cd2c66e9699ed10b13ca722c61256539508bf2ed1229e6d36d5a1a6b133cb72eda3312d217ea5354cd346ee9899f19) (br 155 (br 109 (k 2 2 0x53c99) (br 91 (k 7 15 0x37c3f93e5edbebf9ec4b52ba6a2a98ab6632364d97e57a57b311b56dbe46d5b4aedebf9763f95e5fe6c51f36d9e9c13f1bbbe3c28cbbbb9194a5bec7afe5797f8313955e5694a5a8cd7c52499366f629c993653f3b) (k 5 10 0x9929cd13545eb7cb106fafade872fcaf0993657a57835536cd588b1276bd57d664a97e9f))) (k 7 13 0x98b6ccf262b797f3b2529da72869574e53b9884a539a1abda14365b472765fc67d0e8eb3ab64e53ba4a1b1b06f0df6f1a64babccfa3cac5b676a3a1aa68b6d0e5a5b5814ec67c254d4b468916849335756e575f068a734396a9298a362fcd52f45b4a7a1a6acf95d3c4d5395992e4b55b17a5b97f5753e624aa1adf)))
(br 139
(br 140 (k 6 11 0x276669ca6e274dd9dac6a55649da44142892757a6e844af48d274dd528df4dcc45e9b6324db988bf23c9f3454a2fdba284c94d59ecd) (br 152 (br 77 (k 5 7 0x3d9965ba7c4d54e4792f4f0d134d622c5566596edf) (br 102 (k 5 9 0x1793444d543509a3095643e8b23289d509a21c56256aa4388b1549a6c9) (k 7 15 0x9d3748d12fa19a65488d50cd367cb7258d32dcbbb18d3374d19d8dd2a543a7a9416d44aa4d15297c3f9a64696e548cf36ccb3246dade12732725b5ad2352d27552688d31c4a96485daa4ad3249d376127d192448bf6991a5b8c93455234464adccb34e1287152569621c464aa57a33cdb3256e468b2db4a7375a691))) (k 6 14 0x4ed545295a689ba53d2f2fe8648cec1531f5926ad545d97ead14550e9a8ab4464b766e29a6ea8b379c82fd92dd344cf99a6b09212549334bc324992fe87356e9a2cd)))
(br 111 (br 134 (k 5 10 0x3352d55d290c933e8e5bcc54f091122af16657a9f5f548bf2ccaf6991a5bcbc2dcbfa2a5f1b) (br 140 (k 6 9 0x16e57ced5706ed1d57998b39ab344ed7e5b936167b6a8ab2cce8f310c94f898b34af60d562bd6f3719b1b) (k 7 14 0x5f2da5496ebb8d36726b5b0bd34746ad9bb5753c1f4bd375a61858d0faa91fd65456da2c58d2bd159a96f2f1362ac4ddcc55e5e8e5b947a7ccc669aa6497a2c4af2ccd526232a926eb34cb4f8cd514af26b3197898a5a94b2e9b2a5511426ecd5830a9164a7989319a91aa8a5347152988af9acbd56192a1524bf14d45612d110968a94af2f4a693a9697a5fcc56f37))) (br 103 (k 7 14 0x97a56a8a5b0d46499aaa2a4d32dcb3d0e5f4519aa4a576319b590a1cbe8aaf0af2acb3aca5595f192de66156b9cce862ce2454f6b16d32d52a4d04d19784d6d6a09a32f1573350eaf31097a5a9cd0c7f093352aaa95250d57886aa5355442bd4eab8cf436693351d2f14e5954d4e5ba65d0c97a8ea195f3598d3c2dd4fa38d357c57add350cd54898ac5419ad3e5709) (k 7 13 0x264912a4d1122d31a269aac9314a6e9665d9a69f1a25d9a6b12f4d513e0fed132d4a35545578ad1498ab4456e144ea94364cb27e3699d34b3848af0ad57b44bd09f1f49d84936c936e621a2659b2a5196649a33197adc13e58b24d59db064ecafa994f0be59ced5619709294d95b8af6d8d32bc50a2a6eb34529669bd14a19574e6d6caa82a7cc65ebf)))))
(br 139
(br 140
(br 153
(br 102 (br 104 (k 3 5 0xa12a4a531c3089ac3) (br 84 (k 4 7 0x11f235a4a88ea4eab2cf0ea4ecc4a5) (k 6 15 0x9d2a2a51465384a14edd1947d4e8a529ea213a388fabf3aa443a9e41be8a2ce86b5e16485d0b26ada946d1565dc8ccfa88a50e4baa7212cc4cfbc8cf4ea849194a31dba99))) (k 7 12 0x11f10da8ad251d519ca6a1126cdb44ed75515d68a516c6aca9454992374448724eaf522112a2c345d1b48d2f4dd2754b310a556d0da8a729a86faee8926f23176a533e8a2f4992eca52465299ea9346b2272dd16e63a946fa26c63424eacaa928ac934662c3))
(br 168 (k 5 8 0x13b48ccf11f65d5b50e46a08df19eb0afec758e6f45) (br 171 (br 172 (k 0 0 0x0) (br 162 (br 157 (k 3 4 0x15b2aaa1c8d39) (k 6 15 0x2cac1acf3117760d4151ca32ed6598d6c4d6b76b54d4316d64662a0a8667c7c2eeb6c895ba1c8d39)) (k 3 5 0xa518652ceccd2cb31))) (k 7 13 0x2eaaacc45f575b7aaaa1a8f3b1865f9ae334d7b792350d350cdb4a473b69861cdc61c8cadcedbe4dcb2d4d3b63d14165a3db5532dab3ac2b2cdc595539150e624c565b4ab619aa53224ada4c8cc466a62dd9cd8cb18a3ce68b5d))))
(br 134
(br 153 (k 7 15 0xa90a943bb64c55b50e8acab3e2dc55e62d350f16286add1551bb838aa47922499162c95e6dab1a949c93919656aa45b98edf2ee629b1395454a4dcec6f99e6395b1fc9b2dd512a25b98f7f0bfa9ac71f19f670b65fd0e8a545399d865aa4b750e62c30b148c53b3ca56e5a954858aa4f22c551bc9454c9795a5855d5455752d649454ed3154672cd) (br 141 (k 6 15 0x2aea3a7291a86c6ab62fc9f2736f4be76b1ab2a7a94a7a8aac8d9b6891dbd8356d524ed394d93ba1b0ca0a5e2a4d396a72cd0d9b68e23fb4a9c8adbdb124ed394d92b48da6d7) (br 156 (k 5 9 0x2a4669aed326c53676b9adc35cd96996f792bf4750d51) (k 7 15 0xc4af654dbc565239d92347d2f137434ee8ad32829da8ac7057e6353a2aaaa692da0a5e8f82be5bcc6b68fd155553646df16d6446fd6e628fa76276a3a9ec8cc4cf56e5b6325e51d2f30d3b53e5b5d2bec5ac6aca82a792356e7620cc9224990c966ab69d913895668a6cd5c2b26cd165aa08adcb6762473b5063f51))))
(br 152
(br 153
(br 84 (k 7 14 0x3091250af4848bd388bd1a8cd4b54d234b25088329da39d312ac99a1ea9a4697a2f54223452ab2bd44db42c59a2e93a274615e84e57a9b0c63cb0c91448bd29d4268994428a9c548922ba1596da5b565ceb5a468c33259a31264a721ce85155e8bae75ad5153a7d186488bd2dccf8ab4233c7229b732f448936668cf84e3458eb3153094d16f8d69d594e8cb976c324512ad) (br 105 (k 5 11 0x5b54a5390e4d99a335bab11626f97637d565bb445e93a3ea1266b24428dd6f99a91) (br 91 (k 6 13 0x2aca530c374a5509aa2155a4e8d54899d58c2437d625bd15214df48da468d646e97a5298739186c9) (br 161 (k 6 12 0x5d8ce518bb39a7c6597c1ed76568bd3254e559fc8f30ca2abf8f07f0dd9f0c648ecce6c58be61afc3262a2c4c9668a52c4c937672cf) (k 7 13 0x5accb45461976df31c6fa7d1f1593259a324915a599565be8adb4a9a82a6ab25a559424c9b6e9464461a245d4e5be1763790655b7d1f4f94f972b6334bb456db89112688bb6a8a7649b64f89f23cc719a6598edf4d8ad0df55cad5d94e9b318ad2fcb138d7c48909508c72fc595890930d894487f47c48a7cbfbd8c729d368d)))))
(br 132
(br 105 (k 6 15 0xb1224c9256a18bf31cb7324e215a4393644ac437d62d1162cd244c926db4a9a569da0ca1a76a715264b2cdd) (br 111 (br 91 (k 3 7 0x14d274dd62cab2ed3b) (k 6 15 0x669b49d58996639865db4a165ab67f2ec48b155cc7afa6c4e4a1669063e9451fd3aa913a51d9a58e9a1625f9875baba7735)) (br 99 (k 5 12 0x3d35d5712e5dd15624f9866da34419766d9965054795a76b716e29eae9b0a7cdec735) (k 7 14 0x5491f27d9a335ae6aac4cf3244eadc2dcd7b48bfa289f9c91f35c8f27c4fa3e6ee7cb69bb8fb1aec2a4b7a28b75acff6f13550d5fd594357c91b1b263249dadcda2c4ab354db33cc9286afafcb7518bf67d4f2b64bb3d1f57cb616d9313e6796ea3338a1abe5b19bab1876316ea33f8bf1835ad639a91aa1abe36a5d1757))))
(br 156 (k 6 15 0xa51ba9d05d54dc8b4ce24b49d5b94e9ba8653d6555d55535bab11913894e9b96ea1a044d9a6a1a242ee6e419ba538bb1769db7c6e957574d8ab294d75b86ed5e86a11062cadf50e6e26d9634d4ea9) (br 162 (br 100 (k 4 6 0x6d45ea9a891138d2da9699ab1112328fa9d) (k 7 15 0x4da84b10c46fa4457d356f9a633455136a309b3890665b7ca1b4cbbc498d28fb22aadf2c6a1b4f92a9146659766998e79163b931a4e9639915a176b11d5653c8fa162df2ed12162791f434c8d105622cab4a51d4896888d334ad2745893abd1555369)) (k 7 14 0x5d4a19695ddec506d387244acb1c56e76afa6aa0aa6df18e549a76f0b72a6de2d69ba76a7aa67915f68d64c9638a92dc9b6f86594f4750428eacdb4cbb797e6fceda72d26e2d3474ed892f254d06da5b57bad8a12a45b8c95ea8caf8e25ba6adf34e2b631562a7225c54e0e253d1ca3abf53596da147b4db6b65e461579a1b24a10f2349135914e5191664ab25daa62b57)))))
(br 143
(br 110 (k 6 11 0xa6b354126b3b19b1529e66c849b869ccd474ec99ac743a6acaae8aba8461ada6d99e91366825564309) (br 104 (k 5 10 0x614a2a1290a345d1452ecc3a69b57d26626f4d55612a2ab49b9094cd45be91a7d322ceb0acd) (br 170 (k 6 11 0x15258d5b3b53cd72bab6a9a55d6f2a55a3e82ed5b374ad13090ad91b422ba56ced2fb499f4548451d434ad4133d4d84909625ae424d7294cfa2a42a1) (k 7 15 0x42413345485151e46b98689b4b125494d4854f515472a2a6b3290cdd414ae1213b58e8b696251527695c26c228ac6a2a90ac369624a6ac3092a73a4259922b612c28ad0444a8eb0d370a225572c5332c290c26f2ad))))
(br 149
(k 7 15 0x424a6ab230ccd284912a65a4d54dab8ac932d753ccd8d8cd9994f50561566129cab4639ae56abaab8d79c94f9d96d1395892254ab47d1394555a898486598e46c248aa7263b5d435525e34cc76ba9e1572d668c76185da86c3336ae53d5928669b5c20d86a52b2cd8da66147b693bb4969aacd5655855984b446799a30d15ac915a7a76132488cf50d043256e4c9124ce8669ce612dd)
(br 167
(br 161 (k 5 12 0x1219da729ad5cb4b12acac2aeaae55e46a0a8a2ab799097951e731b) (k 6 15 0xd1554344dd55676c9a46b1b1c5897a14d5f4bdbdac7552b4d13756ed2899224555630917945612b76a559366da2f755345522aabcab709336bf1b))
(br 170
(br 155 (br 107 (k 5 7 0x1815445ec546a96f56c24afd645455a45551224b15ea9b39) (br 157 (k 5 10 0x58d7517932581bd88dac779b695258e871515284d4545) (br 97 (k 5 8 0xdb26aa1adaa2ab31b2dec793e97aec5496ea8a6adf) (k 6 15 0x13919e6598e1fca7162df33cbf31eee5dd6f258be17f5b54d0e46c37cf62d946459565f21d5350f3e27cc733ccfb7d361bb77454a0adf5bb1c245b55350e1359)))) (k 6 13 0xd7424dd2fe6e8dd5357f3b1bac797e5dd6d17eaececd7535458d8cb375a60c33452e69c245fceeaf2328a84c848495d6ba429ccd52f))
(br 110
(br 132 (br 156 (k 4 6 0x1935f2ca4797eafabb43) (br 160 (k 3 5 0x5b66690a7743) (br 174 (k 0 0 0x0) (br 138 (k 0 0 0x0) (br 176 (k 2 3 0x90cdd57) (k 5 15 0x2cf4d0b8ab2b6af24299b4d99a3691aaf434ec4cd79a6da565)))))) (k 6 13 0x50d3363ca6ab21773355d2319f6325d3946d3ba1b0ca19434eeb29ca94b1a2a90ab29ca6a0f264ccd414552119eafce490a735917e97cee86575571932146eb6cd))
(br 104 (br 161 (k 6 15 0x11b0c335d322ef169f0cd48541565454f9455bcccc5a67af09962d454fb5e6f2678f26a99a468f15758e6a9ba46a0ab22ed9a6bd7c99a8b2f1aecf) (k 6 11 0x284a50a1a6ab29ac242b61252d144d6f2cd30c5654584986669f43fa5e2a55916309335beaf94599d9c968894255933d36264a6a8b095656e29b095849922ad99a963456bed7)) (k 7 13 0x212aca848494a9d9877915f849124cab2d703cd1515b4ab22951525d32514c34489ab34c3548c5afc5faec91a3d6b84d0c5154a47ad65aca55bd6325e6f67142bc96b25ece6b899afc7f27c54b3d5f4be875b026e96a5e58b268aa15654a4bc4c97744ab337365ae26ebb31d8614a4e91b2ecc756cdc9bc861361))))))))))
(br 141
(br 107
(br 140 (k 6 11 0x27ca50895ea84d518d2cd7950b3486824a72895e99a991669192e6698e5d9866a99ed116d529a2d9) (br 134 (k 5 9 0x1231622c4b36c969364e36d2da7f1623f9b3891329c9b2b71b26fa3ed3) (br 104 (k 7 13 0x12f26ccf2126c9c44f99e7f149535594b50a6c91551976b70c333e124c94da49b3350fe4793e4de7655e4655d775756f62d9e097588995996f5ba7c8f33e8e264a75b69f4328e67a5e69cac5355d2b47d6199e30c9f51ccfa1b1233ef64dd6e4ed2f2dda71f) (br 164 (br 74 (k 5 8 0x2dd5a912945d97e20cbb5b93631d1ab115a9911aa1) (k 7 14 0x1a69108d1b563094e52918684a9e6922ab792e5eafa669a69488d2dcd3589e43094aa299aa68d29497a9925e2dd2f25e56424489465dade6e19f373f86aab3374d824a134d2771556d399a89dd0499276a742686a114e6191629ab1456124c842946b726e9b4d491a76a2a1343509c4529aa5e88fadeb3aaec31337957509a19434d9794266a2f5a689)) (k 7 13 0x11ab136427337bda3ec485ed5686425399a850d33990fa6ade509b6a84d301d2347f5c5214aca0a9e84d86862149ba456e4dd1f9a9a6099a3d0c36e874f4bc34b524891211ba16dc9984ab33712b84c7edaad)))))
(br 132
(br 161
(k 7 14 0x524994cdaf1baa4a676f0a14f9bab3d7c2dac3354cd37692afa66bf169a3aae1465da55715156e284ee0d33992252986b761cbb94d9dabf3755cfe2dc7719d47478a3cacb31865767694a7d2e53c59cecc336d7f1f)
(br 143
(br 105 (k 4 7 0x1b499a529dab47d292d119edd) (br 84 (k 5 7 0x5052b29a4495a50d54469426695b4915a66a9ad1) (br 91 (k 6 15 0x2b457d49585414854d9d94d9b94195a6651e529526e95a6694937526767f0b333d69aaadaa4d149ba9290a5371) (k 4 7 0xdb13ea3abebd9be8d28eafb1261ada9b))))
(br 155 (br 154 (k 5 7 0x186aaaf2ad15a8916e6399ed1282618cf6891349) (br 175 (k 6 13 0x2dc9b2a42dd2b526aa590dd226aa4719b5bcbf2a6f6db97952732c79595245bd070a2de56a113bbb9aa5897e4edbe2dcbf4fd9c5da8aac9559ca827d) (br 182 (k 5 9 0x14f37eeeb7048adeee9f33631d62566ee6ac8d6b1a26689b5891254b3c548bf33d6637c8ec3) (br 84 (k 4 6 0xb3d24a6a2a4e9625276755) (k 7 15 0x31c5beaab9ac648eaeb0945254ad14fa6afb4917958585a6a4253692a2b4446986a0b76f65ed6f53cbf63ccf2cf2351f9e2543eb44a6afb492ceab97e67b77821a3a11a2be9bb491be4fa6533d98bcd84a0d8d5929aa3d9f4ab7))))) (k 4 6 0x29ab634868aa4b7a7b3cc3))))
(br 102
(br 111 (k 6 9 0x9b234dd09b1533750d244a57a618dd5f89d27c94a45660ca3eca49d54c648fa32d11865f96507729e6624ab29d549a70d) (k 7 12 0x8ca8535204c92a4464ad4353e4649bd7d0d3791e5f89ba7b1c9da9ea2859a47194d58f2f26a4d8b336e322cd4d4553e21a8c9869f4b94f30cb3535153757f1f152286c234ca913754a865155b4da869226cc9147a2aae2495799946a934e1a29f434d4d35b5ba5e41d71a912a448edab09298f98d5266f4526e50d6632cf))
(br 97
(br 111 (k 5 7 0x4dcb696d8fa547d0b1b69362666add0a9c48a9b6af70d2ce2a53b59af22a4dd354c98fa5f19) (br 143 (br 167 (k 4 7 0x12ea926cc706f3f8e66383fced2eb712f43) (br 162 (k 5 8 0x296a1da44dc8f528a95990d4bddc8ca6aa1b3c50e1b4d) (br 182 (k 4 7 0x4bc4647f5b92e50d6b5f98f3b) (k 6 15 0xa18b725cbf31e76a51a48ca8691287b32329a8b4cee87a90915b99e5fe7c25f6355d6e639195f99f9528631e778b29a4d5199de04a6a6e50cbb26eb713e979d99f77)))) (k 7 11 0x345192b49dab36f1b62cd79556dad2859ddcdbbdd3c8a955a2945c0945b6ab22a69ebf0b2d556da79554fb1ca4af29ca3250eb22c49baa543a7adeabb3c53ca2adb0d5b86c912a4db66e21ab733d3754a6a4a53316f6333e332f)))
(br 82 (br 167 (k 5 10 0x14756d3b0a997a82948bd45486d0529536771f0d9564b7d26773727691d0d2b) (br 172 (k 3 5 0x9dcdcbf33cdf) (br 177 (k 5 9 0x1b26eadc5b91f2f23e27cb7cd937c292696b1c689ba28b37a4a1adf29286a86cf) (br 182 (k 6 11 0x47e33a11346fa3e89286b1634d9097b44bd32cbf9b98e31cbfa3854b2c99364589b24cb1e3e47cbca96b7a8a2263e8ad25bf3b) (br 187 (br 157 (k 5 15 0x4659f5bc7f5b8ee4392f1f51d5726f2f29c5e66ec726edf) (k 4 7 0x23f0d56d614dc9bc6543)) (k 7 13 0xdf4cc9bace6fa3e979ccadaaa47e929ba32872ae9bb064668eb5a469b0b386896b1d2f28254afe6e17ec7a386cd053315a5bb448a9a2c725e5ba663e2a54d4d4d306e9a23cd24995b9529acddbf3b25e1bec712a97add472d2a6d163e5163247e8695e2c344ad1352de3edd9d8a0b755d4be324ed1f86a5781)))))) (k 5 9 0x10ea3a6e5bc7c8fa9e9729c9ba3ec72926ea32df))))))
(br 149
(br 143 (br 153 (k 5 9 0x30d5f2122bd86870db66d5eaf9dc67212619a6c70ce43ace63b3c4666284986b7) (br 144 (k 6 11 0xc336c5dac73b3350912e30d2f35ccfb1aaea5d0d7b2de33e12b1a762ed5752d866badc498d75b99ed3) (br 165 (k 4 7 0x3353110e6d986244a33645d946955b99f09) (k 7 15 0x1630c733ef66985bb4ede19f5f19f6b54eae57d835dd6b30d53b1d2434cc72de92b0863decd3aaac73b1525b98e30f49698b69bb49abd1caf95258d57a4949a9a760cf325a65496f57a3cc4b78b7639a7412122deabc26925dd6bb199a2af6361949a99495ed5731e9e9797b2a6d358c699a36f2f630e935d9d8b5d248b30d5754c5babf4f989311a2cd18ec335e6a58c54e935734e9b15)))) (k 7 13 0x2bcdba1d5ca1abe5bd2cc71a657c84b4d1963a9690d1c6992d2eec7d5daf59d5e0b784d5cc35f91967884a7296d5ebe2db432dcabb26c7a7b5c426aec38afb78aadbc5bdee4215784add592a6728ccdc6ba329ca632f))
(br 151
(br 143 (br 153 (k 7 14 0x14b32cb38b4a969252515ae8aed2452c645bb76a33b16721e922eda2488d1436774527654535434d14659769d0e5aeceab85da7d672cd6e4557361d235bd4b63b0c5d8659177748cb3454cf438a4ced6b32ece2ed6b4ed4b08752b2d8e2976d53eaecd) (br 144 (k 6 11 0x2dcc72ec62551a5aa6a1d3c525512926cd04916ea2b3b514374a134692949924ca2a34d9ecd19ed7) (k 7 15 0x1610df34e766bd546bcd49dd049dcc491a8658c2926bc8dbea0e6d7362c6f986aed4caed0d762dcc72c687334c318f5350d9616edf34d63435670b6b7e92569a3691be63ace7745131546e24eebaa0957246b4a6267db467a6257712b734c67d7c9bd0e8b4b))) (br 152 (k 4 8 0xdf30c2a4b76f98e69957a4d1451e8b4b) (k 6 15 0xaba8e6396e5aebe2ef2e5fd49698d32bd2345043db59731cb7a2b0c5154b4b55269b34d705dccb57ea2df55e92334d790a2a9ccdc16eaf334cfa59a66ba9f4318759d5731ea2ae9af19)))
(br 153
(br 143
(br 91 (k 7 14 0x524a93649199e17665ddd9b63c68d7ccf52d1433e8b6332e318dd48cfa68a8a264d92c468aa4bf5286ca95224647d355373b1525096229b3b4654b36d220aa5eaa51957937311761a27f16663ace95465459d83f96cdf31c4faec9bc783d9fd9f5bcdf2bc4faec9bbb9966db0cb6b1aa694d197315e55a515424a8a15f43798ed3ab6921966399ea1364c96e856d2521514afd35a309) (br 99 (k 7 15 0x16b14c7b37c2c692b49b2536be53d3b426a23453604acd2933b4c63269e1427ccf5293b5155e0e3191e481344993259a8488d1e471364c93449dc658628ac358d4f4ec689a709cd94414acb66cbb52ebe37e764ed9b54cf6b594d34d1991909465356d93569d876f136578db8499c588f654d3b4f9b6bf) (br 155 (k 7 15 0x68abc2637ba9b56cdddc98d8cbd89b466a6cd5144c55eb2a12afaaea6aa2a2c8c5d996a588caa2cb50d5ec32322bd199894da2b6c91ad65dcafa98a1dad45618b5977316dafcb2ac6aba42a5a82a69493468a516be50545a1949a895151632cf163b5aa64655151646df) (br 171 (k 6 11 0x2d64daef23296b5b3c15e71524dd98b6c2a467a6ca9c6662c32be67ad7630af325b65f99e43c242fc876db16a5d3c4f9b62bd7e67a9e67) (br 67 (br 195 (k 6 10 0x354bb3449532c689972330c919b661951af923a595f30c669f0cb9d9b661afc868db17c9554a32cf) (k 7 15 0xcb30ed668abc8f2d65291ebf2be57936cf37c23ae6418ce14a5d9a2cb23ca3578cb23c98b1b6b5f8672bd9e4eccb59da35ec98a1a68d4cbdc8ccf6fddc32ca35797732d7e67935465a31dd676ff5c3f86e459065d8ce2d631976db30d5e26d776792330ccf68d676ff1c6d9862bcdf9d9499895184e9c6bd4b578579966720c9f2ed7e30dbf97)) (k 7 13 0x9f37caf5aca8c8c4c54557b6ca795ecf2763d8cd4c53bb59be28c7b4ed230f647a869f0ce57b3c26cb3618a530d319199edfbb97748ccf2eedf149519b66facf3bdb9311b6619bf3bd381fc67bba7cc30bd6d986af37f2e5ac4fa8c7b59c4fa3c61afc3db3f0e77))))))
(br 111 (k 7 12 0x712da5f374cba3852d0e61e5d73abcc45bab266a76abd6c5b94b56e1b4f0b753e622da5dcaf69cc6af491314eeae19635556cd0b32fa92afa3c64524d1668a6adaafaa44895e55adcaba8ebdc66626651934549a2a9f37) (br 155 (k 7 15 0x15f53c6d861ad67b16eab32cfe278c3424ce18cb6abf6b45976bf1165d8849cc6b36c9b32c61aed6e9f1566d976658a12bea7cc5675babc244d12c66236cbb26d4236ca4ded6bb3966c70db5451957eae6951957ed653cdbbf95f465516596ecf) (k 5 10 0x5b434cb7b69ba6585bdb4dd32d9f3115f2af0d67d3c21a68d3d9f49276a2a626496e3359f19))))
(br 155
(br 150
(k 0 0 0x0)
(br 145 (br 111 (br 140 (k 3 6 0xb295f56d955aef745) (k 7 15 0x28abd2eca2acc8aade334d19088fd268a8d2bed589cb5caf30c68d149ccc6f61866baecd6515219d8d137531ad8b355adc2354217b6d3369205be16ee19375684afd688dd1891334c9b8a92a9c2466c8431d578499b396ed449496d5548facb49a28a6b33315b4d1616de17a66d26a2554a6cc672a9)) (br 99 (k 6 12 0x294c32445be428aa8b6d0b7a28b78aa737b17ba2a2a9cd7c2926e9ecbb32e1242516524dd618cba7d448f8fe67a9eaf91f2bd4f33931aca6d19) (br 93 (k 5 8 0x45484986688c3ab9b6b70b1354ab84915485a261b5c364529fca984aaebf) (br 69 (k 5 10 0x29ebf2aed3b26a18bd6a9214299632d935ed7eaf16b36eaea8a2b1f) (k 7 15 0x2a757196d5ad65ac7b26dbb66eaf931b6d596b1ed3b56cdb1b7ab212e19a24fab96b1b6b5d5d396acce5accbc990c57abe56cab6acdb67a3e5b0cf6193230c6197e66adf092ae90b455f7b356c9af62bc57c256b2654fab9fc359b673))))) (br 132 (k 7 12 0x6f98e31cbf43cec9da8e32cbb51ec613658ced8e2ed7b2bcc7a9aae54d8f4ed43a5a7cb1a9655e862deb198f3b52ea2c32de6386ededbe27c9b1be63deca4e44cbb1963b98bddbd63a1aae1ab47a5adc63936658c3a595f31ed6cf) (k 7 13 0x6b93b90a637b64d8714d57e2ab0dbcb79219dd0c525314d676afaa659561556864ed6b26a2eccb33d6ba1b0e43632c698d5ca9b02584dd2826fc567630cdfb1d44668a8b362aa6b02292aaa9ab59a3154667698d2c678db61a962aab0b454d9d8cf52ca5b0c6194a5ba9b3b6fa8345))))
(br 157
(br 143 (br 132 (k 7 15 0x4eafaa694d50d247d0a932c589aa5289a2ed26ba50d51a6a54bdaa62d2cce754d544bba9b7da486396f49c2af2ad17f32d5aa49436119a56945535492f856a9b492682b54d588ea44a2b49388ad1f57d33549da8a9d18df1a6b731d96575155352ad118d3354d658cd5369331155524950dfc29472987a4a9c6a215d5262aa0a54649339d5b96f58e862fc9731c29adda6dd) (br 162 (k 7 15 0x525192b4d116e196df2ed86524beb45192b6d230d412923ea326895b69de94130cdfd78df2dcc92965db0f42970976b9867b14b31d86a09a22547d344a16f868d25190ada4a332915a68da541de8b1986bb52cd337f5e34499296c350468942dfd0a94a0986093a4a25611f519285be13e44d25a2b329252d6f6896f618466d34952cd15cc5b692a5d556f187a4ae6b6d75bf23282aeac26f9a34d) (br 165 (k 5 8 0x16edd2c34d0a95792eb3899344c3638955bc5519) (br 168 (k 5 11 0x435496845255a4ada54d1861e92add15daa8df30d5d1749d186ad2f46f986cda4987255bb15) (k 7 13 0x6fe1c638d7699555a4349ab314d54116e9ad3d536fdeca7abea195fa08669bb855d461db6921866fdb69b6f1475cd6b584dfbd8df505a6638a4ac25b491a6adca7ac2a6cd45b9ae5fae743b794d50d7b34f0f210cd68b0eb595331d8661d955ac5796e6bb0c5ba629aa9aa9b7e2b630a565692b68fa52542689bb5d))))) (k 5 10 0x18e344c346531ab898d5d15a7b5cb68ababf458cab690abaa4a9edf))
(br 161
(k 7 14 0x19e5f8ab36d5e2d8fe60cbd15f572fd7636ebe17f7b0e3931a35769b5d4b12ecb96e15f4b36eae6ba8f4f0d75d8cf69aae53cb1aae66c2652a58cb645195268a8a8516136d1456b9ecbd16f6f109bdb76d59b65dd5c2aead1f4d13761266858c24bd976d16bb4cabb2ec38b761d5737612c5ada55d9aa7d2c1a6b761c9755d4d849ae54e9f15918d7115abd3caeadaa7d166b1f)
(br 143
(br 154 (k 6 12 0x2c6c31a2cd35c526aea7855cfee4b3b3158d4fa9c5455549b1d44b18a0abb572bb635bf1631cdf5bd965d9b651ca7abb53bd96d5fc6fd4ee745) (br 160 (k 5 8 0x1574654b153596dadab2265d14a396d1ba6cd44d3a9ad721) (br 152 (br 138 (k 4 7 0x14f17b58d57a4d4ca9abe6399d4d9a630d6f4b) (br 165 (k 5 9 0xb8b86cead36d292b8dd54d18631d5359d96312b4aeb9d336920c358992dac258737edb45) (br 145 (k 5 8 0x1492f6a9869d4dbe61d154f28b6f1bea79a226d6b36e1357) (br 181 (k 3 5 0x1536256f5a55f) (k 6 15 0x10968d7953cc309b32d2661b7c36e126f986bca9f6f09d334dd5554d2f74728e6bd4e124248b33f0e51d53bc865a4ccf2ddbe618bda6cdd32e9f630d153ef6212caaf261db5b5525365d9b757))))) (k 6 12 0xd70b726cd3bcac22ed6b52eaabac2432ebabe8dac889a3885babe65d752a296c39877f1348332d5a28e5fd77abd757358d672bb538c99b60cdb30cabaeab897bbbabe57e9f2319b6354e9345))))
(br 140 (k 5 8 0x94d5586b7d145be8b3106faa7455e663471479cace28ec8d1662d7) (br 152 (br 167 (k 4 4 0x4254b29696adc6fa975f) (k 7 15 0x16e6998f0930c439ae10f870bf2ed0e25b6657d5c96a72d76989c8c3ad90994d5d522ac96d6d4b5b8556b694d14a2d5d4b06ed7eb6cbaf339bb89cddc971065795b69977afd5c7f31c35956b7b7b7c23cb71365db1e122134956dae2b6b752c2dd53ad997454b42a68aaba9696db55f0dd9c996c5a9656cb69c57132e8a96b4dbf47)) (k 3 5 0x28eb3957a7a972d)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, true), (122, false), (121, false), (120, false), (119, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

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
    ClosedState 115 238 (0x400061000000000000000000000000000, 0x11109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x400060000000000000000000000000000, 0x11119fff81100000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 106
(br 134
(k 6 14 0x2bd2322448e3a6193f48e26a3afc2bd61a7a529d89fa07512a39162430e7e97e0579133a8a5f714a63a89c7ca6959618d328f435c5694bd298ea270f10eb4986489394b676b0a2717)
(br 164
(k 7 13 0x1235b53b4a51d44c448b52a572508a12cd152e55e2e489284fe2bd0e478a1122589425cabd2f1f06346d868991a5855144a7a34d7223542bf0a144d7ea71369992325cb5578a122b371432321261c2d03282b8a66a2a125854161c7c46d6685a0691cbd72b7)
(br 158
(br 92 (k 5 9 0xf64bdc4bdb13812c5611155363e9794f8ba1f4122e2dc9b2a66e97ce42a61e5ba6f59) (br 80 (k 5 11 0x22eb750c45d0f4bcfb514e559141455618fa1eaf2b2579929123e57a6d13) (br 56 (k 5 9 0x30d6d2449b2bac092f4750343c9fa4717a89f4a2d8513) (br 50 (k 3 3 0x2648993695) (br 44 (k 2 3 0x1292c541) (br 38 (k 4 6 0x8281185410c240d84b1) (k 5 15 0x30d1326c476a24891dac81063b515c491d486150452a2a76bcac20ff512dd86899367d)))))))
(br 92 (br 170 (k 5 9 0xbd087d74fb414e57d12f07d255671ba0ab2b4db54d) (k 7 15 0x96a9ab72252342d03213174ad1328284c3c28b1d4b54da0c7c23e7b23e9723eb32256933adaab31596afa6757a2828aa7294d759d5f4fa2128aa1f415669b6121221f1d63682a69394a54db0e1446d334ae8a5c42d66f4d8e88fa1eb314d8fa2e87a5c5363e959ee8210f9ba571d5352d456b36d)) (k 5 12 0xa2abd1744c47d3b4cd034bd1ba0a529c891a1e59abd135091355)))))
(br 101
(br 135
(k 7 14 0x29ca914f47616af050c2c6f4bae44a91d6889b50a1a1a297284bf5caac89a342854a9315e4b9525a91342556990954f572212af2164dae4a952a7c4489acf6124f549224a189a3a42ca91fcaf2fd7286b6c4d94a84b248687d2250d29294ae4dd388b91ec89376c209516692388fa5ca7a869bb613084794ea510b4b54b6914a57b751512e3795e97c8da2344b912e9517e1ed634ad3682c3)
(br 139 (br 97 (k 5 9 0x15f20d372fc6717e5b09590c96a469ce4c4fded2f5722c20c8723cbf3993e3391733) (br 134 (k 3 4 0x2669cd4513) (br 92 (k 6 15 0xd32850b10b4d4a98f8bca16a6a3ed337a5c77216239a6871094e58723f6f55d034b88348c7b25d42548a94993ab715225d035ba7c9793e5faacdb) (k 7 13 0x5853913d50d14592548928a9c945a0ae2286c228b41584c228902dd2668a941a2903a7945acb442dc5ba84651c67a42d2a448a08f64fadc7134c9ba3e95c2dba14ab72ec892d4952ada30908aa84655b9a63884cd42b72ecbf2acc96e91229d152650325c9f28cbb12eb52ada31d0a5615239e9ba31da313)))) (br 143 (br 91 (k 7 12 0x28a8e972a12768ea8ad112d8e87f9d89925d695368b4112e3d92d52a2b612e297891d3cc34cd41a2a965365a81d44555615254a5ca1a515ba91ca48a89d5c8b22e4e2a491548c4762a919fc8ac0d4550840d0a4d90e4ba943fa8aa11368ea16b56894528aa5344c910252545a0a64a6aae48cfea2a85bb09) (k 7 13 0x8929663a87234542390e4b90b25d725491d2a2948d117e834511a549a7332c31521669c255e0fa8d1369aae4bb63a94b7a6639a3615d1bab8abadeaf3f91e1bc85852d15154253f5722a84d8c379374b4b84693aaf4385711c87246975fb0c5497e6196ac9)) (br 99 (k 6 11 0x17291cbc97a130b43434d0b97aaf1323697a5689d3c1a2af8592f15e97c2c4693a4dc6d6e0af4be168dadd333726a16e9aa95152be9aaa3239b8b948e5e2e4af85a1a9f11d4264685a2646e9edb) (k 7 14 0x1151568ac4caaa929cc8c13f574af2627cdb218b65da665bc61a3a5c9fc6dd3c5d8da52a7e365153b1a2c314ab9434a7aa29cc8e5e4351b0b92941fef66dd3c9f4be363457b57cde1629b095152f81adc9ba665d9a62e461cde36157378990981a8ebf)))))
(br 91
(br 134
(br 87 (k 4 7 0x25f3f4cd2b25cdd1494b5aea1a5f23) (br 107 (k 6 14 0x1331b5452b4e4565398da2e525298fcfc47545105626892247d034eb0a46eee4e49db48209a34d272712449d9f9ec4894e619a24cacc979765263723) (k 7 15 0x45d0b50ae3394a49cd445391740ea2ac90342e529125e8ba3e7312f5663681a16545598b9514a63e870526e2b09231b4acd14a65e1231b25c8dccd515f897a72c78592d13b99a5ab0d452f2a3398b9715844b9c49f98e96a66a5d45298fb0c8da1655e3e9b)))
(br 110
(br 143 (k 7 14 0x9928ad16057123a5ca84a595e8a91b1749955cb6d368a2372f516765c5151fd458ed043454150e8a2e6372913b9985dd5d4da2d44a694d3f94db8a8a5c545c9b3a2a2d0a8345141a19fd9d5c7122e22ee24852659d27691d36fe1fd9d5c6ea141a19fc3d13a64dc59db58699464b90b0b52d2bab9411c446b44a2a863709) (br 139 (k 7 13 0x12b4f54329ab3a5e9c9394ce864e6564ce7b4114553e724e5455b67b712869593da0da49d93b3e90e4dd73611374cd723e90e4fd15143398e899b45875928a8aa8250d67455458daaeb0a9e47533585379e91b55e5709) (k 7 13 0x1869dc6c4fe364e453e7f1b95b1ca8a862c5519c858ae49cb0d3b8d9572929e8bba0c6e1227661c6d398a94328a2c6922c6722cd43a097f1b8ea5211d30cb3a0a929cc6e5737133a4a9e9c895ae34f21d4927ab6a9ea4b0c9cc753b29ea0a73378dcbc30d4d9fade4754b4ac94a5691d5c9fa97432129d9491677ba79495067f1b9b91528a61a2b2b50e5f0b)))
(br 104
(br 143 (br 92 (k 5 7 0x46caf10a790ba3e95248b4c584fa42a5c4292e65) (k 7 15 0x276a293d61545a8d345169b414a484a776129a59a2a91cbcc8b0a16b3d55da34bd4d616a2b08c8a44a6a3ab523612710529224d213855569abea8a18648a128517452ad67a424288ce84cf57d369614bc84d351a294d76554596850e24992c79d11ac2b3a9ed352f8ed248dac629abed253d45612575635854b4a5510ff099d9755368a969294be3b37)) (br 139 (br 149 (k 3 6 0xa68db1b4cd1523b09) (k 7 15 0x2d6a2ccc8aced2327ea3a8a186a563d3f48eb2a0c6c8ea829aa6691b1eaf991565695467e47d0c8acbc97a5b611459e88ecf682b0891d0eb35b212a0aa2aba5e4bd23a1d3c8aab69fa4623a4890ea11418da7e5db5c81d9e9a57d3fa1a5f37)) (br 129 (k 5 10 0x4550b12b4f53b9fc6ca193f8dc744fd415153d8d93b595418aa6694cdc5249ed463b2f) (br 133 (k 6 14 0xd74bc918a5c755548d2ba6a5ab08aca14b5292a09b57d1748d1f4aca82a4c752d8da5f3726e4795ea7839a9e47c6d6355e8e5191d9fa5f43) (br 149 (k 5 9 0x22b3751ca6a2aa3d3c9bcfc8ea135f0c353e7ea3b1c94a3b2f29aa1a5f23) (k 7 14 0x51c53e36b5aa3230bb4693d5569a4fe86615554d53d51453d1db887a474fea2d2459d43a4d8428aa15553527f435287d4b51d59a47590a52cce6549765d5615362a9fd06373726eab89f554378ff4925a9d96723d43a3dbca4a773f13242a46a1d3c8a94a4ec504fea5455234f8b0a83775ad239f89f4fd7ba7cde36d726e0b56467b494a6372f))))))
(br 92
(br 143
(k 7 11 0x1330a225ee2c0ac226c9758b0c5ea3a55c3eacd154fc924fcb325c49456c22cd3f2e87f2053d0745d1d42e8eaaaa769b410e2428ba47549ba93d1749db093d5b6361ae3f87a2ea14ceaf29eaaa9d2da75a6c2429612575092ea8230caec26c2a4aab29)
(br 139
(k 7 12 0x14d2834314d25d159bd84b0d6c8aab62944da6a464b8db9f9234fe874f25a53589a091d1f6136d2828495b4554db0941426db2b162c4ae2a7b02a2ac21398eb12b2a849118781586b229b81645618485d536833d)
(br 133 (k 6 10 0x2b228cdd2f14d2f49d9bd0415747653374be9e7d07314a7f9b9376393955d4f4bb0c2766eb6a3a48d1d4569b0915eb5a8e61a9e9fa5f43) (br 129 (k 5 6 0x5e56b1f4a39af0927a9ba5f151495067e9ca5f1d) (br 149 (k 6 10 0x2456630d4a8acdca7a8ec727eab986a38de294c351e9e5fb5c3ea9e8e8a561cbc1cd4b4a4b161a1323) (br 151 (k 5 10 0x14916d4d6924fe733d27b234546255f9eadb1d4a543) (br 153 (k 5 10 0x1239ca8248d4b849414e63a96a2a94cdc2fe6ea3a9f43) (br 155 (br 141 (k 6 15 0x11d36d5f05d2753d6044ed34a94e6825c5494249cd063a588b161a948e9624fa82618fa1f48584acc6463a6193d536831511d84a7323) (k 2 3 0x15750d39)) (k 5 10 0x13b4552350e9f1b27aa7ad629ea0ddd6b6b93d91a773f0a0a871b6bd1c51d098da82c7)))))))))
(br 164
(br 143
(k 6 15 0x5a932d708ab5e36a1a5f3b514342a09339909a495842da6afaae94d0b67a5b51a4ec244cae2a096a4552da6a5f1d)
(br 133 (br 100 (k 0 0 0x0) (br 107 (br 129 (k 3 4 0x4dd1d4ad7f) (k 4 15 0x1555049959896529076f4be6f1b55d6352d2b)) (k 3 5 0xa6ac28dc252f))) (br 129 (k 4 8 0x6b9925fc6d334ac46d396bc752f) (br 151 (k 3 4 0xd74ed232371d) (br 149 (k 3 5 0x13fa3b06d721323) (k 5 15 0x9e93d91a76d731c1624fa824eacd3f6ba76a291b55d3991a2a0913f9aea2c6e3a96cdd33))))))
(br 170
(k 7 13 0x10a9cb122b6d7a1c6c41a6f1f2732309ab5c9fcec9ba8e639374d5aea2c2453dae9dce63646caf9792f1099bc6e16322a2ab2b8aa29ccdd5b919414d509534854544ee82b1a66277414f612a2cdc42ae2a8ac2a6a0e3ea1)
(br 158
(br 56 (k 6 12 0x94aa2c312f4e6a294c74af1176493a5ab02a8c244dd354cd034ad170fb158488ba5f515c63a57a72a1) (br 50 (k 5 10 0x1326495281184c8b02abaa294a45412a29b8bba5ea8cdcaf9ca822691545c872454ea1) (br 44 (k 5 8 0x4e5090a3515849105d246c341091d3485a8ac253561a0a72a1) (br 38 (br 80 (br 145 (k 0 0 0x0) (br 143 (k 4 9 0x2d6a2c8d35c5625710d7a6d0484a8b61) (k 6 15 0x1390c48fb6d56d45c0ae2b0971565616254351672a0c6c8bccca295e8ecbc45eb2b0a829ccac9ba7299a564e62a535894fd39283478ea5f03))) (k 4 5 0x24539272815044890361)) (k 7 13 0x47c1146d4c8529121255ea29c904611819c8afc8a0425d154cd044e50246d436268379276205692453f2ce36949374a61220491265098a9094560620e3f6122e51636919595c541585574bc91d448eaa3399b91753d3b2eeada9a8aa4737148a690ab8a36b0a829c9b52d161506369c9f50635d3f1aeb3454872448a96709097a83175da94475156ba5e5fc0d4ea1)))))
(br 143 (k 4 5 0x2766ba6f41282a8941a6a2b09) (k 5 15 0x167411f49d1b5159ba6a2777d9cc6d2d4bc2eca36ba131722a97c0c6ba7657a132b)))))))))
(br 141
(br 107 (br 94 (k 3 5 0xa1cf49a8e2859a6b9) (k 7 15 0x12a48acc2cc834aaeca726c1eca7699233f923a1a164da948f07d45d4a97a8c5191e14638a1ad342c9b58a1c5a885134591947114a95435628d0895d96a0cb1d4f4698e24da1646a549d43562991a25196a6394328d7250ca31392152a4c94638b4d0d26d629f10a1328d1c6da1a35929523a18b52948523e163453d14a4fae66ac3)) (br 95 (k 7 13 0x2e4b5274a15b4671124f93a15543351865e8ba284bd3750a8d0f64f9594a5412c58628626a907b589264fb4c6e8b9112c344e9244ec222ab9254dd9493530c5cac4c9849c42c612324db8987f4d5868f08ea931544cdd2cd7aa3) (br 99 (k 7 14 0x246869ec4a9725e9747108f47cbd6e942991ba289a250864accbd4c8e247d132851e47cf71512b1c4b9af946435a6436169ace4a7a3a8985ea6d0b34d354c8bd2e4924d4b92990b4d4b92e8c344cb93893544c9b51d2c8991d44f3643471284d12890d44d262849eb450d2f6b210250a6d892c489b4d0b4d6725653b44d1d94a142125c947371732baf9234d8dd3466abb) (br 143 (k 5 10 0x43b0cd314a948bb36cc9848714f47d434d14a541618a1a6a54a8d729f) (br 135 (k 6 11 0x2b8dec310a2ed7c42c5d2f0e654a3a868c32f50a9f042a7e1289a527117a2249512a97a9c7f6194a2c4b584a26990a99ea1a89a1c8693d435862c4b5324d3848db34e268f) (k 6 15 0x13b13c4a91250972344b928e6e86a7d2f0d153a1a5f27e2e50d4fa5e6726e9ea1a6f27a1869f13c5fa1a56869dc4c8e25186dae4bd30cf62e4a14fa1a7f1359e93e2a54286a1c30e8695a1a8f))))))
(br 81
(br 156 (k 6 10 0xab5f8d326d8e2adaf130d750d3744d855c94544c4a962a535e7a86c5c5058e256a193eb94362f0b) (k 7 15 0x68a1a474db2f4b1585415c94b170b18bb5caf0bb52d474ed3e545418b9b71f05c9b66497b1f4f91e57c2c516269aa5a81a168b881cf63a2f4a5276b5a9696c7c9fa6a8fa972b40d0ba48a942ca2c7d039488fa168bae4af35e832f0d1282999b6b94362e2969f212a0c5cdb8f8af858af514d75248fa2e85d465f4d))
(br 151
(br 66
(k 6 11 0x22634e3ac745c8ec3c61a7c2f61e9cb5c4e52952626a793d29695a068fd25294e63a4e5156ba3cb9)
(br 61
(k 6 10 0x10f089345a69fa1ed72928fa1ac71ae9f10345d398e91f6182b98643afd1f45ca7898308e68ac3d1742dae8f)
(br 56
(k 6 10 0x1665396ac327c2cc6d6394b0c254d25614e52961a64b09229e9ba5caf448c89375869d8a72fe3ac9)
(br 51
(k 6 11 0x58c4c9ea92b4a529cc7458b5c2c539919568792343d869d8dd1bac334cc915e8b94eab8986ed45815a5294e63a2cc6d48d394fdae99)
(br 46
(br 92 (k 0 0 0x0) (br 134 (k 2 2 0x52539) (br 104 (k 4 7 0x35c5593e5da649aa5aa4ae2b0a82c3) (br 164 (k 4 6 0xdd5849512a26a7a6e98541) (k 5 15 0xa0a72dd3e83a268cb910c335f22950a46e9644a9029cea448e7489282a8a869a941205bb61)))))
(br 41 (k 6 13 0x10d13da88b356e9235e8249292b4e746192945626579af611aea493da8d349aa0685ce42949f2c4bd53c85a6ac34758e40d4e22b132a2b4a7323579131a6b4a531d878d1435ae99) (br 36 (k 6 11 0x15f132a29cc8d031415852957c7ca0a3b0f45c61a3a9f166a6ab691a7e9cb5c21b6351586525714a5398e9154f50d45dae2847d434893751589a3cb9) (br 31 (k 6 9 0x129434579294562642daf61145a0aa34d22654a1681ce42ecb12f58e538c34f88ac4d0f27323578bb34dae99) (br 26 (k 6 14 0x129434579866bd846ea92a8d3434e2685a073912a5a8ca5b491368d130c9f3256d3e885b1d1743ca72acb132485b0dba5e9515b54334e3a4e61a99) (k 7 15 0x14913d3744235d13a4d846ba8b414a44d4d389a1681ce447ca4ad29cc8d0f5788fabe7647c9f29d1743c9cc8d86137619a65d96a5eabd1f45ca714a91a2a6eb1e262ba7f5b4d32929ed442468d34e93815a46ea1b294e63a1ccbb18486d2c309773f4e5ae99))))))))))
(k 6 10 0x44c89cdd154d53326f2b162509bb2340c1f4611c5612c43fa86a19e8712c4a16e8559631d35e1b17)))))))
  · exact (br 100
(br 152
(br 91
(br 129 (k 6 14 0x5aa2e9112f8e8918fa2b770a11f63a95a5214e718aa1b3b16b6306fc351547cb545d225f1be4752937e5e9b88ecec9f32cb18ba2a731620fb2f37e3a8722a8fa1a9b23a8f92f2c62eb9) (br 143 (k 6 12 0xa59775732cd5535610c3246665c92b4ed619fa2a7f2e2b0a9a271868a94c4ad4b4889737cbb4da9a5c8b9b0d1452e2b2f) (k 7 14 0x15f5bcbf53e673733c48b7c2adaa2451548c5f05fada8a9f4d90e27abca2ad55c89d92696a6c9158939544a8ab6c0abeacc549dccc99b2c489723ecb63a1524e94e5b12c6b12e9b2eccb61c5c5a94f32cad9565d9559dcfc5ca2b5754430cb99dce5458bcbc2c52f17699b0c8aa671d8ba7f2b)))
(br 111
(br 143
(br 105 (k 5 10 0x1971751d234ed4d4bcb099a9da5e591625e976651524ba5e7d) (k 7 14 0x52aecc32d45f99e658a117e91225464b93b52c2f5462d92ecb5289bd84d5588a5618d55a9c42d4e263112a79865d86f1ec934ed6a2eef69b1426ea5a28a711ba1c8eb6dd88b59c43adb45dce9535dc65977230ca4eb0c5d93665c5c8ba14524e21c4fa5d4ef126a8cb5154b97899b74195bb6d2d69aa91866687139a50d84daa685daf7454fd15418cd274dd5369335))
(br 137
(br 105
(k 6 12 0x2d4bd2c43693a335625a89d5ea2419a895894e5e9764d17a2f512591625d97a6512d0e4254f49d548b51454a5389dc5d234bd76244b52957a7d22e9796a539770d)
(br 154 (k 5 12 0x22a9fa14a4e74a4e241f4dd529025a942375524e8cd2747d42dd4a8a8a87d842a5434d) (br 77 (k 7 12 0x13d244b12d6a999e9fa1e4f49bcce2f6d276a98cf4ee6eb384fd4d6b4eeae5ae1e20665244bad5e2f7b13bab93b9ba1e26f3320d1d8bd44439268b88a6a84324d3e1229f33d6224cb1538b16191725c895a91730cb1285775f) (br 49 (k 5 11 0x29445af4a72c465ad42945d244bd2dacd434e233cbf1a4c33284352c5920491214fa32dbaa9) (br 42 (k 6 9 0x8b2dac28fa2fcb16e92cb69ba310c7b085acd1942f4cd389292c5ba32875508b54ccdd52c59214faa9) (br 35 (k 6 11 0x4b9227b2b69d96c6b22c5e9865ab2c388ca5081682e71534a1c693d3350d194a11f4b21c4a1428a68bdb2894394f49d267296e962a9) (br 175 (k 6 10 0xcb25c4b99ea51169f29cc32c49ead4aba765cc3b0b2a5af68a1dc8f59c8725ca78793b52e7e29d0f5365aa9) (br 182 (k 6 9 0x9d93b97ec59306b4ef636b1062157b2ba3a66ad3612d7750a11f4853a86e84575536a237485534d59e962a9) (k 7 13 0xa7868ca508fa7527296a7ea5a662bcf4b117a8a94e2d65da0c9da469fc749d98f33d9d445297a5194e5887b2f4a726620ecd52390a59e8eab296209dcbf0aa9a921873b52e7e8b9c6a22b1164552dada960fa75594b131a96a9a4fdbb5154e5c5954566b1a2c5ba8ea7a2ec4fa0c4f976a1186bf0fa61ad2cb13e9da9d537b)))))))))
(br 129 (k 7 15 0x16362c731f4c5a9687334448ca17aa5389356e8711fd3534ce63749d1ba4ea44fa27cb12450e0e2a125ebf2259a2949f28cb51ba4eac5371722f2d4a46e97e658a32fcb12d4e227ca72acb53f8910ca5293ab12d53669c745597e3892d549a62a52d4dc34294e26e942214353766a698449064da44a155887294634d57f15) (br 135 (br 77 (k 6 12 0x9b92d8be6c47686cb64c45e878b22eafdec4de2f7326ea791730e876b25a8a896ac62f5b312286eaa6ccd4b) (br 97 (k 4 8 0x26e6e9967f57d3514a5a962710e2328faa9) (k 7 15 0x14b2be998a9ada962a4d3c592c389125095f2a4d348d8c4f8c7919574f08b979623d8ab52d225f1171572356d4bbb915052d896aa5b188f32d4b2f83392e63c8d15a79a4bd8d3ad8a19a75b2d8d64bc7b659cc25ecb16c7b389562f52d209421a654cbc559a654c5d29489f41eeb625ad6a591628556544a934d228715b549a69a896a18d3b58d628556a5b342f8e6a7897a9751388a7d0d5f3f8cb29da71d))) (br 151 (k 5 9 0x4ecd30fe389a7151a69dce4b1a87452be526a2a1a6a6995b5255330b511ba58aa4d39ca9723) (br 153 (k 7 12 0x2d421d3bab98e30d9f1ce6ea79fc21cc34eeaea7a8e3354f30e6ea9071a3996d314a5f962284832a2a1d6cad9c4a1abeddab8ab56cbb5e8b6e254d96871376760568a8f2a530cb52846196a9b13661aa48eb4d9717) (br 139 (k 7 13 0x56d470b54d8d655a4c54a84bd2b73b0b1549474d8bd0cb3767b57a184da3acb20da7392b69d8714ec508facb4de73512a650d5b31add17eae156adad757499611c438ac2913357a33b5327c20d5fa993e9b30d97451565da6a5e8cd2f5122acbb126893287f26cd5508bd27ca526ce31509d9c463a8b12b69574755f4dd97625152c239db53627271434a1165520fc8332da72d) (k 7 15 0x18f5751d372aea397d8b1165e8d62d99669d3c9ba8e7317a449226a9f41c6ae55eeaa68d332e9ea3a1cb9b1a448b65eb34499969a952c305299a9d9867faf8cd30e6ea387d1bacd2c4c354957a18b169ce44e6ae638d5a7a8f4b0a996266b668753d3b2863e952c3ab96d6385299b435368f2d))))))))
(br 106
(br 95 (k 5 10 0x47d23142284b329cb138d44a385dd5ccb4ee2e97a5643cbb91d0d13) (br 143 (k 5 9 0x1f432d2e5da7e55d2f4fd1569c5cc31a6abccc549a70f) (br 83 (k 6 13 0xab30c1c55b2695750cee659431715734d6b28e7f3b05449aa6cb454a84cb8bccc87cdc6594b87cbc8ba8e9fa5e54cac8789fc5d2f6993713) (k 7 15 0x14717c32ca14fc5c508a98799c899366f03994687c5d3e619dc87a7699a2695cfd374bc4d90a2246d9694245d37878b5c3e5e919fc13654c5d134bd3e87147a19522248343471286b908334d12389726aea72d152cb15258a862e53c5ccfe764ed4332c54c3e6e34e564e4bb1530f4de4697))))
(br 101
(br 103
(k 6 15 0x22ea343c791cc9729c47ad4e250c7322cc621b172d48b0e27d54a941c4dd2855252d333e933af8c62d5179ac4c8710f4cd1f458de12f23475151be9e43c972d225cce2e44d4e53d331fd569b)
(br 95
(k 6 12 0x61c3cbb21e45a064f94e07d5294e44d452e10f8ba66a52e5464cebe711031a52f44e2e18e9e5c98735266539867f22e9994e45d0d0e27d5285d21e4bab27d1649d43586a9)
(br 143
(k 6 14 0xa9a9aee43987572ed0318715054b4c9728cbb2e62e2e4bbb088aa7717978b9a694d999869f16a6184d952c34b854b0d614cd3f0f)
(br 151
(k 5 9 0x1032ec3e94e39a3a5cb4c9aa1c8f0d32a54e8b972618fe45d3f0f)
(br 155
(k 5 11 0x16f2df034cc30ce2a19363194d548ee3f8c353c3d23)
(br 83 (k 5 8 0x50aac4e952c308f2b88a878a526d0f4f8d38e98717) (br 79 (k 6 12 0x2a54a8e90e2ed334d97234d33af933152a521cb9b78a9474ab2e61f171365297245ca554d3c294ab2a61ec3) (br 67 (k 1 1 0xc3) (br 63 (k 3 5 0xc30a91732350d8697) (br 167 (br 129 (k 2 3 0xab1bcdb) (br 145 (k 3 7 0xabb0e975bcd352d33) (k 5 15 0x4546daef5719c45543bba3a61af6b78dea99a71721f474ec61a3aa3cad33))) (k 6 11 0x55c699bd152ae8f40c26c932a4b92ad2e15b25eae95ddcb94762e2a54d99825d4a7118ca91bd870f)))))))))))
(br 156 (k 6 14 0x1172a51334c5fa7e13b36ce35114e29eae9dd0c5d96a5398e478bd67a6c5c94e2d8bd4da7655b4c4ecdb38942a98b8a72a4b51a654abf1797869a5a9da86b944d3f958a550c8baa44ba6e06a3) (br 151 (br 66 (br 97 (k 0 0 0x0) (k 5 15 0xbf61d6f27d46ab9165d98e6988723e1e2a607171f4818fb4f)) (k 7 11 0x2c234cbaa6a9c2e4a53f9a654c5c4d4a981d3cb522a91a3e175755355229da68f0732a656ad8d38a85a99e61cae7ea58872063790ea711645656ad89f9dc5ca591781d3c2254a53972b5519c4224b95a8fa1523fc3da316b87c0d4e1dd867b)) (k 6 11 0x8eb3d3714e5c8bbce95b29cb90da6dabf4514f33ab96b36d33b98a1294b953c7326e0627cdb9dc5c99a9e5392b8b9171ed370f)))))))
(br 148
(br 168 (k 6 10 0xae9612652f3559a8e8a19ab1d5f55d4ad244be3e8991fa19025891f50ca1e14e2b08b3aab1350e72dd) (br 88 (k 7 13 0x2467b61215391224dadcd55544ba465284294b3d25585968a75749eb0d33268d512b794f5c110a4ad863a66ae43346d5f55d4759924692336aa8907197a726a96f0d11d22cb930e3e3b8a34ce7617e931dd1343ec246e72dd) (br 72 (br 134 (k 5 10 0x30d1d47e7e44e0699b7c54a172f14e5fd0c61a66aca064fd4b4ce3ab7) (k 7 15 0x668d46750a519be4d64465226a2a3a14e459773a34b61676faaea546a8a33544763eb7b084763e9794e5fd8686c8943c2ae42a92a54d542690a21f4f4b4a7c6d4356438ac31d1815c4e3451aab0ced132a4fa3285fa1ed523e879a629f1f85c6c85cbd43695733d)) (br 64 (k 7 13 0x47c89a5e9ca768ecf45a99b0d33add0a7c7d728690b4d4dd8990f0e2b92b73d3763a17eb94359b612c28e99a11f4dd0f4b95d9f9bb615c91b40d35aaec4869ba474a96967a2e595352cac4c449bb1d336c3a10ddc0ac64f50d899618e99b9112a139a79c5a55c99b71) (br 176 (br 40 (k 6 9 0x27a8690d8fa1ec323e8190b34d3587ae48da1669a871d217130cd555123ea7a31d72186a52fcbb264b96e96e61) (k 7 15 0x3351d19d6167eadae46a96e7d5549c8879f6b69fcf46593932d4a4cc349c92b8ea1a898a72fcb987b7487a1610b9ea92df4dd0d43c50e7a4fd731f21e8da73776193d5253f4dd2b4349ea1b1f40e764ad0b4dd1f21669c3e3a31ccf34d352730b899c430cb32dcbd2e4f24ed13474dd434b9b491340e722f4922953f09a8921edd1765fc3452ab66eae4c241)) (k 6 12 0x5390f48d7252cf44bd1b4e4d59ec4c3567b4522452a545291250d395c93542e264e68add12a2e5459ed250d))))))
(br 168
(br 164 (br 110 (k 5 8 0x2869ea73234550323b0f25e658c25b859a94cd30cb74c90b1f) (br 74 (k 6 12 0x1232ba96ada85a1eb1a2ac322b3b25e85a1e37d2d3545ba8f4358481cbe3e5853948d2f43e7b1d09d477620859689adf5f51dc488f28567b093223bb1264bea3b89584a16592d5e4b1285675567313) (br 158 (k 4 10 0x32d79c4932b0a7313354b0cec97a1f1d) (k 7 15 0x11330d1d45466a3a8aa6433d6996d85750dad5113968a18e91f668d46697989e144e5156690bbeabb5512d4d49fc75be34d35978cd9c8cd30d1d6a96e4d09a134c328962c2aaa59186668cd4753989994575159d86d6185f4d58fd152d4e51523f036690b27f0f143586da9796e26b6b1f8e85ea3aa123a652aeb0aea4752d97db496a72bce162671)))) (k 7 13 0x2eeada7f1350c26a97a67134552350abaa1d54266df4dd2f33c38b1e2648e86dd0a55e55558452a8497b74918b5978ae3699648d32999f62629e9bc4ec613350b1713ac897b2c91b026eaf44fca18ba4685dce3b3d))
(br 172
(br 156 (k 7 13 0x12d0b5d083a3a9324ec349fab686cf44b51db091d455036e845d3faaae5612965616e5f90b9bae499a6e53e1691c767a18f1d3361a06fcf6f66ea1ad2b2ea91bf0b4d626a10a18999a8e9814d5615c82fd724a942b099fa52a67a19ac8b02552a61a81) (br 80 (k 6 13 0x7b16e9f5dd1d08b4ce366596e6fa14459be1be7b27d774769a211be5bb12353037516ecaa9e6fd8485a866f96e991bed5) (k 6 15 0x50d3d23b0d11b59cb72ce7a3aa2a1ad3a6a8bf143156370f5c8b950cd53282ac6cbf37cd5449234ed2d868df40d334adba91)))
(br 176
(br 156 (br 137 (k 6 10 0x4fd5717a9ea7eabc5c9f92f6399e17a589872f475bf0b2fc4e96237512aa91732d72a4cd45288133e7a58858c34e2a48b14a94944972d3) (br 129 (k 4 9 0x27f172dd2f4b53b4ad0d17e8ba5f1d) (k 7 14 0x13b334c32c6a3c35be9f94f678c329265d15639b8a3986a1d167b1b286a78bd99ea3adca3d0d5f19e2858f0b9ba771d10b8d96e69830cdda2c6e7a8ea6b2f14585a9e5ba6e5f99e30e1b2b0dd9da8a46d865cccf2e658a8edd8e92d2771d25a65b0e1a3031d0dd5ed14c31becb5cd2d9b8b12ba6ea5ab914a6ecec872ee6eb0e56295576056926cc317a50b02b9ad31d37434cb12863acf4fe7b17))) (br 137 (k 6 10 0x2b69ecb53f4ecb3cdc969ab6d1222c8c22d4b12f4e24b52b44972d312d475be6a9970b1624499d4ea7b35) (br 135 (k 5 8 0x95986cb37ca297266a8e42d47a7c6c5dda14fd3d18765a2cbc50d0b9b8d3978d342e7b1d) (k 7 15 0x13f8fa6f4511ba2a7f2f13b51637350cd225458fa7e9ba5ed0a7b2d0bbc7d479da7a18666c6e5e4bd5396c349d85168737436369e89e9a71b978c2ad2b156da196c7433e8a9fa361a6a1c6d2d8ecac619729ea6e9a93f2e65e9592b4dd4b8e8df5751d96c2c2872f4ed2d1cc9b8e8519aa6f9331f6697303))))
(br 180
(br 164 (k 7 14 0x46cb755cd8cbd437145aabb4d5d49ea868513a993544b4b93562a2667a4e86ae846aabb3d2761a6ee0447d1521abdd3d86434bd5d5393568a13bb16562666dc496a8a244c336896b7d2f4e4d566a3a4754d28739214a1a3c47d8648936b71be5fb552a4e4d52725b9ab792d67a4e4851869994eb7355724e5bab1) (k 6 8 0x1733d09d89a9e66c3428ab19c43e973139e866a267186dc4336aa44d436e88eacac0a4d574b67ab1))
(br 184
(br 164 (k 7 15 0x96a462f636715d5392461ba96d1636b1ae49ea6a9ca2a27a4ea1b893744edd5393568a28aabc8d1f456ee4bc36a7a50e1a6ad16da28a58c7d0f2ae9bc6d15b1b0c4354553e368a91b91b342fc429aab10e261a16514a89b42c1926a5fce5124e5723086ab4d0b2a52227a7109d66aa46fa6c979966ac2d4313) (k 6 10 0x91a273730a81a2a918bcdec81af2cecd626dd172a2a0685a5a91d0c85a2a53d374bd0b45e8a50d15b188bdec5ca8b0b0e258972d389cf46698689a5b0d))
(br 164
(br 88
(br 200 (k 6 12 0x50ca94d4b70bf8d94648d136f91d5bce4a2dd48d96e6f9034ad2344ccd436722e495c090d549c45c99a898b734e3a8517237d9ad5) (br 192 (k 6 14 0xb28f95313244a530c6fa726aa6c4d8a2c7d86b729abaa724e54630d1d5b9ab0d4d4528c61bea5859365ba845f90b5b8b7538b71349d61ae426ca92de9a4ae72dd) (br 224 (k 6 10 0x2ae99e640363b5d23b2d1725492d4d7628511da6b3a47762c48d4434c2549c48999a9da3ad521b75) (br 232 (k 6 11 0x96c6c5b9728685cc6cb737cf3b121aa90c78d9462e56e4f4dd6fce45c9126c59950a148690b750a16f97ed5) (k 7 13 0x11b2dca916e24d365491daea5b4d136669728685ba9b0d548b93c9c466a3a11e50c4d376f85cc2d8e5f8b95bce4334a16f94e5c96e5fb545354628d4d2a4e228d0a40d232fe7234ca94d45fce49c8d5751729c8b93c952710a9a6a7e6ea8e36474b523e4aa1a6eb0d6e4b5452a4714e489226a290e4e93666a84dd6f8b522ca7142df2fdabb1)))))
(br 192 (br 56 (k 6 14 0x1a13ac342e97a2dd4d3561b3d3428988e8db89534d59ea551523a86834c4ca52e51d9e93dda872128df26866a3a6109436cf6f227e8fa1f1d3351309a66ae4d58a84d264eaa1) (br 48 (k 5 8 0x12f4c90a47d6eb91bebac342a5352de9a2dcdf9c88b42837d4abd3746d33532a1) (k 7 14 0x2d4b72e8db3d0c34756f1523e35a742f67a8a8794eae423eabadd2f23d865a89b4f49d6f9344d9a630d0a6a8cd2757237cd51b4aa549945367a4f5aaba94d5d53b0d1be4dada37e1654b74979aa5b9754e52f3551622eba2a50b2dcd55386d09436cf4754c84dc4ca2a9454b35bea117252a3a6848535435616b69a65bcf45ca9a4c9aa9d0b1c7c8f2e4a15bc552251))) (br 80 (br 216 (k 6 10 0x22a9ad3c52d1454a1686c4c6aa72978614594e4cc7427242a94912e61637cd54e53623eb92368f94f1d5b9130c24eb3553a1) (br 224 (k 5 7 0x13a969394d59b4f2da2a6be4552d8593d9ac4c5362a9ccec308d5538c79c9331d) (br 232 (k 6 10 0x4f475454d50d4855d4a2b8aba93d6d5a55d53223b1b55d2f23a85d098419a9935743990cd389aa42a76a9) (k 7 14 0x1392e4cd2ba8aa8a2173740d234be731d13d9aabe37d3f695153561713136858b95149b5b86437cd54dada1320c90aa526cb985891a3eb91371d5be844e74253d729d8559730b8988fadc998e99a310d54d8a544cb98596e1ab4521713c8e641ab5d8ea8a8989b1be6ac2c9994e6fadf429110d2f49d8982a985652759aa9)))) (k 6 12 0x2e5995dc2dcd561c54a53350d12a334b91555c85299c4aea1d5652a93d388cd6ad144e89b94395a54b93753d8a899154d5a2b3221ac2cfd7b58d5d40d15d2c744497313))))
(br 88 (k 7 15 0x11d19e2ae96c5ccf2dce30d0d586905550df28ef6af96e37c8f2dca3c08b74f482dd2768ea26a189b2dd438689b2dd5f50e7aa121a6ea249e9039ba265e4dd1473dc0ae49196e6397e4ed1d6154f44d2b6e889a8489b74369ba891ba4eae6aa12d67a7e9798ea31528f3548eade1bb10df8596e9a8899433d3750db990a4dd334bd0d1a71348eae4360791) (br 80 (br 208 (k 6 12 0xcf37c2aadab2291d166e9ed7c95863a4655d5626bca6e44d6353cab26cb34767a31d730b0999f5958999aa911722f4f4ed723750b26691a2f3d4363ab7) (br 216 (k 5 9 0x10b50c8aa46a2a775519aa2a772b04594b0b2f335aac4c4752340e6e9593589b744e9130d) (k 7 15 0x4dd2f4ad0342c8b90ba790bb1ae50d15218edd5566a295952e5455e57343617131ba898a1a17736e4bce74bd9ea1b1d115aa9bab9a1acd2568592b40d0b3769e5568a9da3a152c4a6b55152dd898899564dac6a79665ca3b0b2a48eac6a7ade7a23a9d23b3d86e044353d21b818e94f66851a66a91235aeaab2c2d3589955614dd43677c1))) (k 4 7 0x276268e99b0d2f2b910b89ac6a79733d)))))))))))
(br 148
(br 92
(br 152
(br 161 (k 3 6 0x19b374fd2f47523) (br 151 (k 5 12 0x30ca50569966ad04a72d61e89a3ed321e8fd7c61a06b7) (br 106 (k 4 5 0x1a630cb5a2c7c6d9a66b53d335530f) (br 101 (k 6 15 0x5055955515ababed28c39a9a70f21ea5a668196e91abf37103abac6a5935a2c7c186afa466d83892ec34f95f5731e1f890c35057ad691f4cd374550fc699a8edd42d63e4d4d387a2b61) (k 3 5 0x40e8261c7d23)))))
(br 160
(k 7 15 0x97a9e9b9379fc2c40d1d9b93b4757e63a9e9fa6697c5497a7e6b8d72172f9e94fa1c6c35e365e68a5dcaad156611b9e932aba96b0d3d3b47545b485b8615f832b49531b6e9613767f1f0aac6d575869e669ae8e9aa97a8b0f)
(br 88
(k 7 12 0x25f0f1269dc6d230f655a471324645c7c53cc3166379ba99978d74b63635d1f2bd236ac2c1469930dae5794e46d7e99d0c47c61b5c214e2bf8da733526c6198e6b8dd2fd3f50cd78d9374ce46818911ba990e663b0e3eb7)
(br 72
(k 7 14 0x11f48c1f5558796e29e298f70b2ddae2ea2dd0b34ec2c896b5867b3f225238fb542dcbf51cd79e8d7899470d79f9673d5544ee7f498fc6c61a662ac99a06b7598b34486bcf67e584b72a62b2f0bd619325f51d5aa6647d0348d1b4cd15aab0a1af4f17eb517ec34bc91dac8ea3691ec67a0cd9fc7d031ae8fc6ec343)
(br 64
(br 192 (k 5 11 0xbcc2d0f48d1b44c4b54a9fa471f0d72f4bf216d336e3656d2365846cad85b5e7297cf4dd) (br 200 (k 5 9 0x4d579614dd5544ca1e44d1d5391b43d154b4d2da539a796b61) (br 208 (k 5 8 0x13e8ea2695c6c87a3699b2c4dd13b0ce434d0b2dec24f9572f) (br 216 (k 6 10 0x23723614389533d0a79fa6687b74bad541af7947d0f4c8c74dd1347d0fa78c743d4e156d32deba34d6b61) (br 224 (k 5 10 0x9ca3e56de5551598da3a85a1e4be262de6ea1a3f61) (k 7 15 0x29f9d29ead4e4ce95a48e737927b8508ee74e256b755510b24c9f36e362ad0b50e5e2949756d9623b5d13f8fd3ca75b8772152d32cab36c6ba9e53adc3247c5ba172f14aad8f6cb2d743e486ea644529e612d27d16fa316f8716e65de45bd74a19465ba9cb5188a72d4f229f0b4751b1369ac4e7361))))))
(br 176 (br 40 (k 6 13 0x4556e9a9f4ad294252d46598647d035b9aa791154b6169a90347d6ea1864c689a50e5aae9139e8d38eda49ea0689ce41ecd58590ba18ad355a69a8af31d0314a63c7d6e61) (br 32 (k 6 10 0x1aaa712e63b0c6aa645ea2c6b93740d6e44d7e8f88fa173f3771abd93d2fd1342d1f63869b561e61) (br 24 (k 6 11 0x4dcd747c3d9966ac2c2653932d4a2bcab5e9aad32368fd0c2d4858dcd46ba6e63a064fe3eb705eb2c8fadcd5a789734cdd3553244d0f53887a5c8da5e5bb1d8612e81d0c1ee36659333534d6a71) (br 16 (k 6 11 0x1153744b89b25d0a2a84a5ada432cad6d96e2ddaa374ba191aa7925681a27390b74b95b448c74bd0f8a90b43e7e42d0f6e85bcfe3e61) (k 7 13 0x10a1296aa561513454dd2768e91b43c97c7e9e4ed1d9e8d74bcd58994b4bd0b40d15a1da48da3e89a7a6e91b4bccb2b46194eb70fa5296a1a8aa9916ad5b496b25f5d1aeb7354c32d792190c329cb5528c75e88a43cb56a9e442e569ea6e819374be273908aa5b576b93f63869a7b2f35c6bd0e3635c85cbe266357b2d60619697a369ec2c979966ab4c9b4d61e2c63551ba799a9dcfe3e61))))) (k 6 12 0xbd595455f489cb4d88c31d14f47d478d9969c8b734ca7c2e5e51d2fa1cf421f4f475139ee148d9aa48d3756eae47d37a1889b5e737927247d4325e3653cc34cd6edd)))))))
(br 76
(br 88 (k 7 12 0x272d89b68a34cf4638c7598bb30cc73567f1d23427a6917a49d145b91a916b88f8b7232dc936189cc8c97899694fc49c8d9aad0cd1a55a8e8cd15561474669aaaea3b5123a31a4a245d98e6a8a966c3448d1b6fa1e8f90f03bb7c9f6695f1f6996612691b7ca712e57c3d2f618af26d6edd) (k 7 13 0xc89132c99add1f4ad6143355a6ed250d10d6188dcbd1f37e76668dd5e68b412a2ae94a2bd4523ec2d45136e90f9ea1a7121a699ba66a0416f91568c334cd5336921747d3889794e99a268fa1ec33361a91))
(br 72
(br 84 (br 134 (k 5 7 0x81cc5a6b710f4cdbec315acd0c36fa5e8f95e5653140d6ed5) (br 152 (k 6 13 0xba37d0abd1be5190a7d043d231aa7adf28d7a3e9c4678bd21cbf6f99a4bd866dab48fa46b717a43c5ac7d5a10abd174cd44b5543) (br 158 (k 5 8 0x17461a26ac891c4f2237ca7166c32d70219e3db0d3ba0ab444d9e2dd867d) (br 74 (k 4 8 0x6196e699aaad1742ed747d) (br 62 (k 2 3 0x19133489) (k 7 15 0x3559a96981237a15c6fb4903d96781a4e740856fa366ad557a24cdb35441af422854250f65e9743da155ace8591d4bd4b5628919a328a194e41b0c9b4dccd059aa91f1356e445ea5a27689d2411227912255b8514f0b761d14ceced1356aba71)))))) (k 7 15 0x98b351d2f442eea3511b69a16850cad56144bd1b26855ceb0b612fa4be6285aba2ad5449a268f8df9191f40d5b29e86525716c5915045068ab1a975525b61859364cd030c3a49071f5b91311f50efa8999b4921e8fcc6a26448fa2761113248f20f3bd5e94544e5b492873146ab45ba3a369614746d216366a93daa91348c89d455a950b742daa3549523cb7978c3334bfa1840d5b2f50d1b0d))
(br 68
(br 88 (br 152 (k 5 8 0xa934cad0ad335a633536214cd54b7c545a64d952d523a9ba4743) (br 134 (k 4 6 0x34a3b2f4e4a18d2ad23ad5) (br 110 (k 6 12 0x24652b7d4346ca30a8c7d5b50d376f8c38d946712376119a34ab41865eb7cbf33e26a1a568da3b39) (br 86 (k 6 11 0x1496f94ed721cc323e2fb51a4a9452de46f986691134ad1f69a6abc93b85b345d94311c87c2d9b61) (k 6 15 0x2160caaab0b51664792a45e8e21a90a616c3134ddbe28a9da5e99a06df42d1da18cd2ed43518715d5612155b4fd238d837e3ecd475ab49))))) (br 152 (k 7 13 0x1c7621870f47f3ac4af443d2347d86ad312cd23f7503961891b0caf0e242a957a674fa62461a7e81a3f752b59a86b7c89a3e35a46b0d0d3361ed528a3350d2a38d52c3ea1a8587886b7c7d29cb5819452d4c38fcbd43) (k 6 15 0x89d24515baa50aa92a5d12451214d5a494956b0a44c91d0cad215396e8a586886a954538d443355a52a1a81)))
(br 64
(k 7 13 0xa1c74a1af53d1615553b35d4a3488fb7d2f50e6226735005794c59aad16e5d97e6b99b0d0b59ea1a56a54294cd5689b294e2dd0413eaf2ac87d5667a1631386833cdb899f50d654e25285f96271214ad6e8714f50d16286de67611367ab4dd668ad64c856746e8e2ce89f56b7c47d3f6fdd41c57552adc456268fcbc6693691d0e62a9)
(br 88
(br 110 (br 156 (k 3 7 0x67a8e97a6f1343523) (k 7 15 0x19e4bd0f5453f4cd7e59936df286a31be5f98691a66b72262769761c6c11e7129e365184bb0c9b2bd6e59d574d5232946195eb70bf33d4a2be97618da4d8bf26d5e716fe2424d4a5e94398849b7c8b4ce2626edf2fcbb618479a49366ab433636898932be1f61)) (br 134 (k 6 13 0x1ae50d0b478d327e81c2d4356cbc5189356a8e81ce487a3e5f90f1ec974fd31378b34c526a393391b544ed1f31cbb2fccf5293647d86295ae1af0347e3a40e62b7) (br 152 (k 6 14 0x1612a26f8dfabac2bd6346d28ca8946b0c748d04dc3d374ed3f4cc4dc0ca4a6f1f26a999a7236fab487a068f8bd2b5a62b51a2951faf9532f0ad15b3d8fa46b724743) (br 56 (k 6 10 0x61a9436a3a4b51da18a948e366a8491e41e73a0a461bea945e8b424904428926956d246389b2951d5b90a30cc74791d6a8a298e67a94c30c38fc4d5b3d) (br 158 (k 6 11 0x2d48b16f393036116e54a3c85152d503cd153b27269937136a712524525b10a68b89c08821870b50cd2294aba9ea19a66aad) (k 7 15 0x33b492aa8523aaab553903244d3747f52334b2515812a20daa51a4b24d49b19d433cdf4a791fa295b48e272d18925a1d69aa250e6a1b536cda4837cc2286a5514cd3c893491673a28abd28a5292f3551b8989b66d272229e9da2616d2581c290f4dd1f30235e8a4b57d5290f66d26f2ad2868d9aaaa85e9648d214879ae46d3989a948192611cd342b355b61))))))
(br 152 (br 161 (k 4 6 0x14952c34cd26caba9f23) (br 151 (k 6 10 0x5a54986a94cd544296df5054a5a9870f19e6a956618a2b7cb530d4ac7859214dd49a8f132825a9862d6071f) (br 106 (k 5 8 0x2a28aa8abd27a5d5d487a3e456ea47d7546ab49fa1f0d) (br 111 (k 7 15 0x6ea1a2893d6b443d3f5167ac2acb8d21edd434e3b116b2acc387a0633cb730e3e86e74679374ed3f4cd0d2ae33a6f2347d865bab42467d2b4ba47d3b4cd034344cd9e61c3c5ba6723388c32dc6e99aa52888faf50d334638913755dad99a0647f1a669ad69d59634cd91a1b75) (k 7 13 0x61c7d0d455031333746eb0ac69575167a71437622bcc326695a4681b3cb71165a9871f56829d8699c3c56e1e9996eafcdd032071fce95715aaf51c56a5d3729c30e3eb7c984bac62d5410e24bb0eae53c3cb592e6196e81c7f12cb1969185a986cb8fa7f75))))) (br 160 (k 5 10 0x10f21a43702ca8869c5754e54a2deeec31be8d86ec6e3f3b1baa4b3447dbb45) (k 7 13 0x12f47d2343d867d29430cfb450bd36cc33ec4c96b3abed249e89ea06af26c61c7c61de68a0faa2cf626ad23e99845c7d3f4e52f4dd154cd0f579394bcaf1574dd7a5697edf15752a8b3322e26dd066a27917061a28a66a1b916155a174850c3390c5ba19aad272dd19a308b30d208d55f489a8abe99aad434dda491350c4e54ac0e145151356d244e4a5a7a269dc34e351)))))))))
(br 152
(br 84
(br 88
(br 110 (br 91 (k 1 1 0xaf) (k 6 15 0x11729c244ca5286911459334552049110265a686a2ccbf2f4e21765f93a5ec5d4d48eeadf08ba5edf52926166df91a5686ce4a1a5e9c94ea3)) (br 134 (k 4 6 0x21e1a4858bb54669665d8a526d9ea3206b7) (br 91 (k 2 3 0xc321caf) (br 106 (k 5 8 0x8124d2f4aca3c3d232471710e4d82d926652f4919d59a89) (br 81 (k 5 7 0x1c4d309366a065eb7c1c59b0f0cd2ed3d2f5bf1f) (k 6 15 0x2bd0f2ecbf19d20775625395ea9a0cace92489ce59a2d79d2d69de2575102272cd4f49d2f5269ac4d2f17f0314a33cb54d8cf4797f1717e3351259c8c4b43a26cca1aa7a42c3ce2df))))))
(br 91 (k 6 14 0x32d2f34c6593e619396aad6a6a5e25ed330ca0986a6996dbc68d530d0a30e6a34c976ec5c8194d8ba9e1844540d459984bb2cdd34d2f3e8974bd871f23e61830cfe33cccd38ba5f23) (br 106 (k 6 12 0x50a1e4fc5d2f4ad1527e4f89f87a5f1348c69a7e4da1e9713329c8587abc5254d6252f4f96b879334bd5f1f) (br 101 (k 7 15 0x11348c4cd4f4f9871f17f2f13e6d91f17e66b78e622c9f818bf5d8a322c9d698cf1710a4e9165195622d8940d2f50ca34f9572acabafd2f50d472f8ab14255a869f33c3c3d9165593e619dc27c774de1e979378f9fc535398b90f47d176190247d2d23ea5498c4aeaa6a72a54f95697156af) (k 6 11 0x11714ec30ad8ba5a9595e2b61e91d0c136a38ba562fd8934e269195f391a6538d33355b2f09334d5a85)))))
(br 80
(br 92 (k 7 13 0xdb0a23d87126d35528bacd49b50d615e956cb11732d23a19373926a3f95650caf2ad972f0a5659628525e4ee3e53d339192336e2e27f170c29f8fe189225af330fa18a327caf4db549794b4553ba093f378aba9a7f516664cd7b5149155c672aea6a7297b1c288f65f9ae6da8c8e98e6e97e65a5e2e2fca522ecb35e0623f3345e46b7) (br 156 (k 6 15 0xb51572d6a25bb7c35ce227e5dcdc833753620d3b29cdd5bc5c194cd8bccc8bc746ec352f0b78bcac22ed72bcdf5b93695a1b0319e5397ac18ca5959a33d3713) (k 7 12 0x12328c47d1335cb52ed369ab7c63adcaf8d29a8a7a833528253a365e43d1d48e864b50f2473557c38a07431769b6f92d50d4d4bd2b4750d21b035b89699b514bd0d4752b605136ad246a85e59a36b7c89b55362f4ad9a91a89)))
(br 72
(br 92 (k 7 13 0xd50531ec9b6ad7c5591715f1f6ab4c61abea393e2f4db4ec9db562e45e4681d0c40e8614eb12ac5395e87a7ea5b55a72f1b650c979264395ed52ad4b25da64da8c3798699945a687b4565e266969cda51a6639846aa9a96e0426cab99a14aba6663c54aba866aa5e2e4b4c345c3550a39a9733918d335e06b7) (k 7 13 0x3545363e9790f9591f8193337e468688d89ab41257526dbe4791f48c9b56b742668bb4c5e9869b5682486a2cc9756b4c9b6e9a4124356f94637d4343c8ba3f4156a1a790c33355a6a8428ca5eb7cd52968192e4288ba26bd535be5191486e54b5698d34b46d474aa075668dadf28d3689))
(br 92
(br 91
(br 145 (k 5 7 0x55d4b18e96a96c307f27e7257cdbab95f69c5c1cd3a579564d8732bd3f33) (br 129 (k 5 11 0x28ecb50d2f4b52b47434d063fa3a519ae6dc5c8ea2e6d9f46b93e5f9b6a723f33) (br 139 (k 7 15 0x2ae55e8a6a9969711d6a9065e97eab8d555c7747db6a325aa28c890a2ca0d5f36eae9792da68959b671294cb4ee72c714595a3acdabe4af16b988ecaef655d1f5acf66591d29d564e5574b53f62e7657d3f62d5751686d30c728cd3ab89f6a8cba188564e9a1bd9f1fc9f2fe7333) (k 6 13 0x14555c5068a6bd2d2d4fd7358d3b2c6a5a7f6b2c69d92fa5a5ab5a7e6f2969fb0cab92b52e9a13a8b33))))
(br 106 (k 7 12 0x13743d2f48c3da46459b7172ae2ecdba2a1e99c7c8ba5e21d265795643c216d62168f1753837a8e91c5c8bc7d2ed309fa5c9f8b8b5a7e610c4bca7e712d69fda4bc93f3889255664d387d0c0a347d3f0ae3d8de7f40a5e2e27e99a04b15395e9b) (br 101 (br 87 (k 3 4 0x21e97aac9f) (br 99 (k 6 10 0x40c7d4f43c932f43ca7c27cbd26e1ea5aae1c475a2cd48fa5697a267f0bf43d2f528f625cde318378a2a957f174bd134385162e9192387a9526d3) (k 7 13 0x12d19d16819769b25c81cd481902558bb4f9034566a2be9f63d4fa18a30dda7174bc30c93204e2558186a54b916c0a26714f85591761a5d3630ca793699a869f3f9a70f1031864fc3c7f48cbb18e862d30f2ec91d5ca098715515999a8830a58ba8c9d0f6970858b9164ba1c515158ba3e87a4da6bf))) (br 151 (k 6 13 0xbd5251f40caf29e3920691923a5ab65591c6399a7f1ba4f4dd5e917589563fa8c2bd491fcdd30e1e81a47430de3185198ea52bca740a463d89dc5d2349917439172bcc721e3f90e57a8d7a28d56d3) (k 7 15 0x30c9f23e8ba6c4cd4543e2e43d4b49956d323e57a8a45eaea5cd435e2a55d3b2f5450a72d4db1fd5b032073314662eae818a52c4c399a162e17b171aeab27cb58e24db0e1e4dd1791d0c6b96b2ecdb0a36392ea793e9b10a5ea774310a4ed4a54d1d146b19690e3b851ac49b49893276a326c8735d7a55b4e2e17ea796b28ebea1c5d3f958d72871d0838b956d3818af0a35f8fe578b59fb4e2739)))))
(br 156
(br 137 (k 6 9 0x61ab463b7d332d46696aa325e9f91729d33569171176b48dbe6ab4c679656fa6e9f90a518b5a471722f3f69dec6795e5ac6aa4dbe9b) (br 129 (k 5 8 0x1471d15a8eb4c9b16a998d72ecbf33e2eb74ad0d) (br 149 (k 4 9 0x569066a96ea19bb171baa1c353f) (br 151 (k 3 5 0x1a72322eb74750d) (k 7 15 0x13335c9e8a5336862b4dd6996edf26e5b936c333a5ea7ab50cd498d2c090a5e8b741b6a1265eab48523cd52dd4e2f4b79b8772f48f2ddbb171496fa8e146d35444da0c38adca78ba6f2d06793b6f90a4793b5bc5ce22871744c745b8d2ced2d5392dc89bb0d)))))
(br 68
(br 106 (k 6 13 0xd722ccd21e86a2e8ed0c6656954523668d243b4c022dad4d26a8e40cb49d976692f62e35e46544492d63e9b) (br 111 (k 7 15 0x10f26f2345c9da6697a0614b698ba3a2c25aaf5491352d624ad13b1ecca4bb36a248c9bc5cf2710793895435c872bccd9193f97a0619ea55ad238989da4ca32bca39aea544e3e2944592e268becd247138bb4c89961674719691345c26d469a33e3a6254921ec4aeab096da691f45d131ade59a9b) (k 6 11 0x249ae538d222b4c712346b98666d442b62e1aead8190f40e5686a3a91d0c43caf40ce2334c62ed1a34cd72eccd519031155b2f)))
(br 60
(br 151
(k 5 9 0x47d1348c8fd24c0a8a1466f9c4adb4c3c50e1f4b0ad3762e95a3a8693589cfc9aa866996f03)
(br 111
(br 110 (k 5 12 0x47d1d0931dd1f66a46679865ec3c81a268ecfc47ccd49) (br 164 (k 4 7 0x16e69a6b1f25a99c8d132871d) (br 196 (k 4 5 0x40d2320687d6c9ac4ca7) (br 204 (k 3 4 0x26f1747d13) (br 212 (k 3 6 0x10352d0f4dca715b13) (br 220 (k 5 7 0x1a6ad15a8ea6c91a3b4312d4de2e5a63e89a1f61) (br 50 (k 5 10 0x2d2c6a5aad25a2115a3515a96924852474322e87b928fa4775) (k 6 15 0x14b4cc6697a96c0cb4c7523038a6c554d4b78ba475b21e91cdc9ac4ca72da26e7a2907a9e8d73690f47ca744d5a3522647d13caa825a90343ca744d235693491a6e53a2659))))))))
(k 6 12 0x61a56ad1034ecbd1875b56a6f171032f62e51b751d4352304dd5e2e6ea1a8e8c326cd73763e81881c5d1d47ec2b7)))
(br 52
(k 7 14 0x53461a6c45c9a2fa1ea4d0c21692ad90637e26d329a9689bc0a6aa19132866acb49d476a2312ba8bf2cda69a936df2ae9a936a30a540e2ea098625c93294c321c9b6fab48ba264db544b4ad4f55b87a0630cd78bd0ed2711ab0d0aba26a5a6681a1e8ea3f696fa9a23e5edd)
(br 28 (br 110 (k 3 4 0xdf0d4ad2674d) (k 6 15 0x1be1d1be6adb43091a2d90a4be9eb2a0624e4648e26ad0d4388aa4b50343d1dcaa824d1466a913569945b896b7c91d0d5a0c291e74cdba86aa68ca6a9645b9ab0d)) (br 20 (k 5 9 0x5d4e242a9b2f13a8ea1ab737c5155138b542dcdf249036069add) (br 110 (k 4 6 0x24cbcb713adf23e95a46ad11f99b034d) (br 134 (k 4 7 0x1439796e6a9258114334e5e61) (br 50 (k 5 12 0x8d12d6f9aaa1a9a97a568184db7ca387838b7d3389a3a49) (br 44 (k 6 12 0x10316e53d5a5e8ad66a3b2f09d2f4cd2465bcb51d3892d474dadf19a968ad87a068ed0c958ea4699a5e8cd91dd499a5accb034d23a8fb32c08ead5) (k 6 15 0x22cda4291b1f4bc97a1f2b11b031334291b2311b1319d2b5896f8cd6aaeaa1a9a9793f958cd4b54d8188199b2f3554d899435363a28697ab4a326a9699a8eb7e1e71)))))))))))))))
(br 137
(br 84 (k 2 2 0x284af) (br 77 (k 4 6 0x29e9fb1c972aa2ca9caf) (k 7 15 0x2072f46ccb13f56cd7456c235e9245cbf2bcd7bc9c422a4bb5ec26e917bc8742bcd797a2e28e7e2b1ae5193f8d9964725e8b9796b9545acb530d7963861a5c4bb1e2e4bcd56bc2c22e97a64cb6395e2bcd545dae167b09baaacbc4095a51c5cd79a9fc0d75190b568a24bd9761528bd4c840a5ca72bd562bdaa1ae538a248ee2a5264e2246c729d3f4bc37b5c639aaaf2fd62d3)))
(br 161
(k 7 12 0x27f1d4dd2d4cc55d4185caccfade2768ad3c4fadf376b8d79fc6c6b9632306dcdd4f4fe3699a2a958b191afc6957d42e7abca2a24779376e21c4b8de555408dd1b68eafdaf1ba8aad35f20665a76abd3c9e95930ecb3fb08cd35d3b474bb94a91d149f94aa34cd6223b7955499b768317)
(br 155
(br 133 (k 6 11 0x97a36c72d42bd9f958b32254d978b191881a954d8bd1440e56514a32d6362e76f4fe2f4f05aa8ad72deb78da969f9494b56563c740a525cb363cf49d508c735d02aaa8359) (br 84 (k 4 8 0x3e986acadd2f27a9f9bb17283152b323) (br 77 (k 4 9 0x13eb7097508d6b3aaa4cd6f1722eacc8d03) (br 189 (br 145 (k 3 5 0xb8963453351d) (k 6 15 0x16f6332c52ad617ea4d145ed3cc332d6f1b29f3316f2d0c335d6f150b89715093240962a0c6d5b52d332bd6f1d0d75156e8bcad03)) (br 129 (k 0 0 0x0) (k 6 15 0xac96f4fc5268aa7ab35f5bc6c8bccd2f4b446d6f2b14f35d598da6696a57a5117a799a6bc540a4d7e36c7514a352d335ba5f1d0acb022ad7d42284e235c71206e2d296323))))))
(br 164 (k 5 10 0x35e8f1b27f0b4bd334b51525e6bb02a2c8c9f94f4fe162862a4bcbfd16472b) (br 167 (k 7 14 0x25a97c5d3306aa5ed9b4aa1197712c56e548b13557751d2f69c6c8b91d8a858c5d7197c2c157a68bf792f2afa6abbb4361224dd60e2e1426eac3178aa0634d6340c34c97aba06d71a6586af174fe172b) (br 170 (k 6 11 0x58d5928aace24a90a09872f5bd5f85a468d8b75a4a3514cb2c6acd95570bb31e5ecfcee2e46d5d48e7f2b) (k 7 14 0x5048a9412c46f6bd9f2af6f57e2f7912f8eac61365ba168ec5c4758e6a97eb1cfcaf952b1a172f1175b91785b5d4231c85e057110bc0ae2d758caf8e2b8c750251563474b1e9445d57a2e255f2c69fa3b0b26d633d2c6a5a5e27f0b5ee36115376a71746d4b4be3a14197c2cbf2bf1b1159a965455a62833534ede9792f85abf17159859ae8dcfe57611239792b4bd0b9f9235768f5b))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, false), (104, false), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3.main

end

section

-- Credit: @ordinarybob

/-! Compacted lane-parallel no-fold `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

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
    ClosedState 115 238 (0x100400060000000000000000000000000000, 0x109fff80000000000000000000000000000) ∧
    ClosedState 115 238 (0x400060100000000000000000000000000, 0x11119fff81000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 141
(br 107
(br 104
(br 103 (k 5 9 0x244a10ee4f6069ba3e50ad49e942a729247e0650accc3) (br 97 (k 5 10 0x364fab684ba14b723e7a86a948d0971948d42a642667ac6abab9) (k 7 15 0xb348c38946b52bab9106539469189eaba5d4352352848a956948d6a5c86d5d542b70a15b98e5c976810a52cd235b8b7334b3429768d05d5c842acc3e9b4a548d6e9916a669665c846b653b5249b9731f12246a1446a84995ba7c2836d1747d2473d27a53c356a28ca74c85194e4ccf58d17572d5)))
(br 108 (k 6 11 0x9fa46a1212a0a469d2d42756aa0a950d16a215231754a8d17227b095e452a46b527a9cd056e9f12f4854e4856a58539a0af4504914e89d27d725a94ac3) (br 92 (br 102 (k 4 6 0xd52649f0792867e8aa46db) (k 7 15 0x1295944254248a82244a5504ba133411ecf4419321dc85285b6618a1185b164571116911324b9aa8ad067a7d10a2cc6d96e42d74bb8d0aca13214f50a4fd69455235b842b0d322dd3e584515053d48d4a9d04f9864f54a8322a44dd422ab29eec23396e389aa42b6c9e923b2912993e8db10b3d26db427d2f5397128481ae89127c9935521618b32945d14b614e49935682bd)) (br 132 (k 4 8 0x53b3c9906d28499b68c32653a6467ab5112d5) (br 72 (k 5 9 0x10321438af4cd1f4650a52ccb53d8b529d6e2f5be5190aa1) (br 68 (k 6 12 0x411f57b21334a5184813542726f9aa4ca9c9b2ba9f5e851ad48b37d7e5d8df27e6fa5e52a9d66a1) (k 7 13 0xaa5299a711f45e85e9c47d528a72d52e2d5674109d5a99a5ec845baba9e9324e84ea2a71302a2ce5612657a1235067ab50e2b32465b8415256a41a745fa342756667a468aaf5aa22abd25ca3246bf13ab32ed9a272c755d455ec5ba7c4cc8c368995ead54aa114a6a96a22a3699e91932bd13ab517a46a954281)))))))
(br 111
(br 97 (k 6 10 0x44a42505212456a6e9aa66a643893b48a42245234856a5f976c92cae092a44b62226849c6e24d4932de82a9) (k 7 14 0x4b96ad1284bb3749d1765bb54cb27a2edbac904ca45411c44f98e565774dd9ea111550a8290992a75e891504cb5484993764a8464922a72a57e2444993e67a856668b3427a91255a24397e5489fa2a919216eadc48aa490aecb2afd924496d335aa142b7224cb142b30fea967c249f92e27ea1584d13567657eeeb589f9b8bb2d4a92aaada7e5aa84d13565e14e9baf4c725e2f8d239ad59f13))
(br 143
(br 132 (br 103 (k 5 10 0x57c5268eaf971b2e75c529690a6f752838927ea0d84d5) (br 99 (k 5 10 0x2c6346aab0a82a2ced7159414b41575496e96ab4d7cb48ba9f9bb47) (br 95 (k 5 10 0x61d049f2666ead35f2aaa4a8a90922a0ac33b2be4ad5f69d0eb3b6c3559f4ee7eb49bb47) (br 75 (k 5 9 0x2aab4ced715950b51d5f16b1ab4795936485419b9419f88d37676504a13467ab7) (br 71 (k 3 6 0x1479ea4295a7eb7) (k 7 15 0x4dc9fd1c34e2a6e9661966a9ccd32eede136b35bf3e34cddab85d9ab414eca09ab479fadc6d91513ab33756e6726ea389ec54b33759f0d5399a65ddbc6e99ca0a76a3cfd6e6f1665d9a6618afb44bb36cd33545db0d6e770ee9baae5955f1966193739b8f4122a9fced6e7f196c297661ad25996929439acd6e87)))))) (br 157 (k 7 15 0x14a619dc5062b371a34727e22ad1505612854a1b26da952250533345721ba8a8dcbb1415ae965db5f3f61adc3ba6e1a2a5142911418aa7eb95b9fcb49418a9ba871865a9a2318689cd0d2d67e30cb9598d1504b51229096ac34fa5c57d6d595611868250521998529263e922b72ecb9335a22cadd5a5154fd861773f5ab1c605229093f5868250666a396abf) (k 7 14 0x548cb31d32585b3414cca3abea0b12ba932d12be97a52aa8912a6e22dc9713ec768ac2908db37569282c7cfccfa293d4dc5b8d14baba54d14cfbb8a2aa6dac313db49216ea2a31ea3cfc68da457565a09a290b768a4f451e7e485bab4d16da50d37252a39032a566284d1529126e8893750f4513a6eada97bbae44fcb34553e6399e28f3f37499986cfa29a22ccc33445499261b3eee27d0b31ec6cd)))
(br 151
(br 103 (k 4 8 0x8aa84aeb2ab58c931d919996a68c4cc3) (br 91 (k 6 11 0xaab649355ccb0a9b6843533413646596a86b446ca846c94361528b32ea9fad2a5455233b2ae6584ea7a9f2928aad26ed946ece4cb9da8eb9) (k 7 13 0x344b51325e9764e96ac3042a76a914ac961afc6384e4dd529925eb1e76b9186b68a52a4d5324c34ed7ecd266ae96a61a6e37533344b530d8f13186638c930c61b1e268f099986cd5f9574dc344b552ad28a986c79d9371a2618dac789a7c344498d13d90a65a94bd2bea5b469bb0e761aa4894b3b16727e76c35f9552b6a1192618d152b1e26a7)))
(br 103
(br 163 (k 6 13 0x4e561093525032873ae29414dec240d499c9ab092c24dacaa09ab591092d4e2e28a19c8b52455d426c26a8a168c4cbba8266d7723509506c2324a92ea7214e8997ea12a5aacd) (k 7 13 0x2dc2dca7849cc9b14ecb98ecd17ac344ca094932e121aaa1668cb6189aa85af5e627371135e8c3b2943658cd44c5562661af48499a89c0e7f770b739aee293099b828d42d7af33789dbc1aa9ca854e40d2e424c3638a4c256e0cb21e123559a4d961355af89a8461acd7950e6f5f0b55de124d97726d9a618a12f2cd50ca1b0e6f57))
(br 99
(br 155 (k 7 12 0x30c6190a48d159d8a39f585564de30c854ecc2ab26f1f93b58c9b27840e75af19b792fd7c6c8bd366ce214d932ef227666c8d5b2271525d422dca31ed1535a7c5e9b227cb74d8be1f4b361a273f165ce8d6bc963b3966bf) (br 171 (k 6 11 0xf69192e9f0d34f97b7f1ba91d7c52992bf2ce184972ee8a5dc5f669155dc5f25d5d336125156d555415867662c9193f672468f61a273f) (br 175 (k 6 10 0x5a936cfd1485a8359425631ba91ad33b1492c25db661219a4ba4cbfa2895a53492f6b22ceb0eac6ededb316a84a67bb1418a93e5fa8f8b5ce773f) (br 179 (k 6 14 0x24647e3d7f2fc5157a6195936d2942d0951d45a49096cae6284c3244184d9c0a9666a2ad1266c69b321586764ed478997f3f) (k 7 14 0x12356cbe4794e9f35ab0a16a096d2b289dc569586f6564b6b02aaad2b0ced13a58acc2cb728a84a2747ad827eaab0ced23b9cfc284b93644fb268e2f74758db691afc5a5619d8ac91f4b30e6f34e162945fd6c5fb7485a833fa3dfc2268fc78a556cddbf842d619dada89d554712f455a54b5745ed667f77)))))
(br 95 (br 163 (k 5 7 0xcd1b3094ed132c29c89eae4cd103096a8c5c2559336833f) (br 171 (k 6 12 0xb730c5ba7715143618cb5bb74439869dc8cb1d6c4fa4648541586762b2b6a129dae29158541485864ee273f) (k 7 14 0x2aab0cec9de5d2309eb5e95d655d586d6adadc17ab35e5436193e515136d95b50e46294dd48d159dcdc9da6e4fd3b5ba476f1492f4d9619159d93bb186cb0c6cc8c48a42b0cee7f6733ec5903524d917dc729d9f8499a504d92f5865556159e762aaa78983ed8571505792c6a2a7743212b1a7689a8461ace6f5f))) (k 7 12 0x186a296a6f2764f21261e7d5712e295332e459c245db0f3e9f1861aab913f092ae65b0d3baf9fc56eb29d82f6eea52764d986b356c9dc553f8f06ad65722479f13fb3143771ce1250c59a8749365873f196688d15aca0a9487246769c8aea7ac92ecdd32caea7ad1354bbcfe136f))))))))
(br 111
(br 137
(br 97
(k 6 13 0x48c934d5a1126514a55998855e732324d59a895963d2311a9348aa43e99a4e9514e5335a89d5f854cc576c9057af4c92ec4a8faa92d441a88b0a6ab52bca9388af2d52299)
(br 103
(br 94 (k 5 12 0xb528c9d1463d89b9ec6b52d0b668d243a84c48bab0a6e912bccea5e2bd359c9aaa9) (k 6 15 0xfa2e9ba4edd59d4bd3909fa669caba7d12234a746d50a928199640c6b42ccb39ad453ace9996b48e6e97abcc7))
(br 106 (k 6 14 0x176c9334b52bcbd06526c89989024aaa440a648a92f22a9fc8d7e48d9a4f90b27c933354e4d87b649522253148d6a57a845495e5093148d6ad1) (br 100 (br 151 (k 6 11 0x13d98a466e99b5731cb50a92d616358a32fcf628cc72ff16ad8c71cd773f09f3da7e6eccc10469334915e89529c9d5f97715) (br 133 (k 4 6 0x13914665af4c727eafa9c9fa72b5) (br 139 (k 5 10 0xa326a9eb3a9c8bb2f4b5c4b3669196544a12457a5192e275525aa7ca89baa2a7f1d) (br 145 (k 5 8 0x296a28cd9c939b8a935713e6397e5dcfc2f4b54f98e6597737) (k 7 15 0x137136bb29ca92d497161bba3a2fcbbab9575166e22b3726ea592f574f8bb8e69f2fc3da9c97af8bb2fc7e2eca32fc9ba7c9627ea9196bd2fcc73b0bdaf9765f9bc13f57476768704fceeaec191d9fa4d6b))))) (k 7 12 0x1294545667e516462262a145ba20d449fa668a915248f29ca042747b9f9121269acbc9cced0b8a89f6252f1264fa5f399885554b56cda41945a4ce44997665a6646a11ae5858950a449185128493205359c93f42897a73313773a24532a9)))))
(br 129
(br 100 (br 132 (k 6 13 0x4dc9aa969ba773f454cf4c498a6a51d3b9baac9894b9f93b9ba9d5b26a9f99e6eb1ab69311d59a4eaa45494e5596ebf) (k 7 14 0x56c8914248a74dd0fa6ea1a674aa93ea1aca851ba4ee24b298b4f8f76148cc55d13e4a531585222dec64fd319d9171dcb725848d1c48cfc98c7cbe244d22dcbf398ab28ca70f64badd364ed3333d1f43c744dc834f8a15188308398a2a67a85562644caad4e1c499355522a4a72ad7ecd)) (br 104 (k 7 15 0x2d4abe245a9437513685859974b52a48d2873a15d2e8929123a439ae84a34952871235cb2cc50a4354115eb4ab6988bab52a6eab702fc74d74ec512cd5b25d155b99a65a648e90e848b56b95eada2a4750959b5412a7d234c4a44878ea624c612cf) (br 132 (k 4 9 0x32ca151cb334c4cb3459b3cb7132d5) (k 7 15 0xdd4dca75799a6baf4cb136b517a69926b3102ab2dc27a4690e5fcedaa354bf6b9314dcb3264a72accb2fd9a4d51f28e55a2f3727ed721c27d41b0b3ac4a73315ea844cc9b907315e9564c4872bd9e428dd335329133a2ccbf4286aa8250d146797e912824f96f315784fcc50b0c298943751c49916657b559a2d4b321d36a9))))
(br 133
(br 84 (k 7 11 0x25c5f50559334bd93e4496b3b25291a7648cbe9bb294f53ba8975a09434515e545419da8b390835ee7e449ba6793f33e6a244ab9233f51d4521d359187d2823ab3440a7450cf48b9fc64996a35167309) (br 104 (k 6 12 0x8a842a86124ed5e6b84ed49489494ed473f8eadccd156cb21253a3ac90a15d6122de3a6b99ac711f4ee3a909aeb5) (br 132 (k 6 15 0x9d94213a9b12c4e97c9ea76911cd6e53b24cb0952849da7ea764b1c22a91274ab64912c32bc2859255986cd112d5) (br 100 (k 6 14 0x1bab7242ab2d49fa7a94a76149d8a873f35575a889dcfd75545a1a5902b0a731d0935089f28c90a9d7a214bd28556cd10a25d154893a19d1732d562a2914856ac3) (br 72 (k 3 5 0xbd334b519a42a8495) (br 68 (k 5 8 0x2bca317a5a9aa7116a6e99a612044697a66c8412691af59aa1) (k 6 15 0xc32dc48c971ecdd52ea29ca2a7116a6117a6696b411866396e5a9155ec849d96a639965e88a99e91af4469324f956af14748d7ac766863c8c976ba8435ccd509e4142acadb23455ae3763a81)))))))
(br 83
(k 0 0 0x0)
(br 139
(br 156
(k 6 11 0x12314655b3466b744eccb8e93b32d8666b24265926a99a44c24b18619ba66e84aa97ac9988cbb893ba0902a90d7335099b9066592aa1)
(br 132
(br 91 (k 4 8 0x9adad8b50cab2ec559772327e91a6e989bb3b) (br 103 (k 2 2 0x30cc7) (br 97 (k 4 10 0x1374f53fa8a8298922a90899daca65aacbb) (br 106 (k 2 3 0xab334bf) (br 95 (k 4 5 0x2a4a13346257534a3ac9) (k 5 15 0x9f142312ceaea6927d1d649a66b8a1688d12859a46aac64aecc7))))))
(br 144 (k 5 9 0x50af4dd2da2eb1a469ba9b17a6598e5fb3416edd33592c30cd9da86d7) (br 153 (k 7 14 0x224dd1422856a44855b2cbb549922ee4fa83b11ba4ed93750bd2749f648ab68e25225d49b32d0f31050b2d5626247a464f99ea132c895e98e2ac9da5ec9142d55fb34648cf32da31d159326a2192c9a86a998a82325222475150532c3) (br 168 (k 6 13 0x277575fd4315b9ba3aa0a63751435acd791a3a9958425537a188e97c5ae3e694d548d6bb9ac250a627125676187314deb73f) (br 171 (k 6 11 0x549924f57750cbaac3454ed222a49eaea44aca913e92343cc45f98e5e57acd13125541548f24492248d32c3) (k 7 14 0xacced6b5855f50c50a775b2b2b0e949f8cd244c34c646ad866b44a14c68611f9fceca14c55bb0d14ad95b48e768f84c676b9d6c9daaab5c7e7f750bd66a3a6bdbc4098126aaad84814c89b35ccd68da49ba3e56e762aa6bcec6ba8a66a845b9871f0a14e8a144af67f6311f285415868a48dae4fe3b5d)))))))
(br 151
(k 6 10 0xa0c84aed8c9dd0d4b47466a3b3318e90a2a9f8b5b56ab2429cd2cbb6b9860a1d453268cfd398e8a132435d4268c866323)
(br 153 (k 7 15 0xa5c74af514264a9b5b0ca5996b5b3c438b3a977f5b98f3b28e51c50aab579d84faa4a10c9bab12919882f4af4fa7f572734709f47c4c75635b2cbf17eee3995f3731d9a2ea9cd44aba3e47cc426f7554a45212ae9c9594ed2290a658627351685315c4b5b463b23) (br 145 (br 156 (k 6 10 0x989861c5318499ac91571847f84a8a335554f44dd9a9ee166240aa48e8c71fcb555ea22f4cd90a6432d3126ea3d159aae94755d4517a7120c5dcddae312cd57612a1) (br 159 (k 7 13 0x1774748d2aec335c848be2fcbd13a69addae2fc4f485867b057adcd7b5e2cab9ae4b16c25eee2f8d116ea3a6f45578af62c4b17e12524a3abcbd8e8cd344b52f5ae2445b2bd212f586ab19a284d16b951685713463a486134b050d155e8e8d1285ae19254d4586bb0b3b694262ed6284d16bb12d7862ea29adae3e54547b9aaa56555bf8a8951a3db4aaafa95376af3b) (br 144 (k 6 10 0x5d4a2aeab2d64a1d6cbab4ec9d446b8cd35d09a196d5a5652f3519d8bad45a159579989159ad5c4c55e3761255cb366dbc9893135d09a193b4deff47) (br 138 (k 5 11 0x2aaa8951aca933b2a3434d53d5bc9daaf1f16d669866b8a1d455d4d61337) (br 165 (k 5 9 0x55d314d41c435264d56896f3550d989318fd14344d54c68b47) (k 7 15 0x13531ca1a76aca6eae8a93466aa4d5d69156ad8ceb26b5a65895d7023137b4efa226509e093bd884e912cd2449d9565db5d095084a8e28fe244dd47559929923ad568947084b56aea1aeac4dec68cd663450b6d5d715766ea48bd99757c9a8e51d6919a6ed5e86b5985356622f60b44347d095e5aaecd5cabe4db1165abaeeafa3e55e92c7dd4526aebbadf6b4368b51)))))) (k 7 14 0xb692ab32d4bf14254af45e9525a936c913b5a9525d97e1373b6486bced1d5e9ec4ed7aaba966aa1c06b2d67eabaa28ad8ed65d8234a16897a6e9cc8a8bf9fe9c90ac7651515ad61524959fa4298ad67611d9d9ae84cfcb337531a5adc2bcbb2d4484915a95e934d4b74c93b16b4ee7ea5a4298ad4bf2ed922d65dd8d452873b52c9dc2552c313532e8a26c87262a1a5290e7cb0ad6af30e96cf)))))))))
(br 106
(br 139
(br 103
(k 5 9 0x2f4b530cb717766a262a48b2dcab4d9aea118666953092124da266b986d1)
(br 145
(k 6 14 0x1b53661a26bb22c7328639cfc8992ad31569fade26d7669a5c2ed2e89a3c64a42409b22ad724fd1350afc618a14d97269adcb5a76264d12e576d7)
(br 152
(br 80 (k 6 15 0x1122e76226cb73f152b55152114e4fdec2d67e90dbc672c67325f5722c5b97e2dec6448cd44cb9cbcccab89b334b99fa4297) (k 6 14 0x65a74cd06d25c511a51f32d3a429515149d90a65ce512c9196428891952e4f96ea906932d1f5a90a43552d127247d3b5949fcf52fb693b32c8566a3ab910a448b71a552bd))
(br 68
(k 6 12 0x2071d47d2b4dc2775750d2f4dea2b0975555619ccfc4ed33a88e250d14508e2c885fabe4fccd3f287374bea22a3335c52baad6c4cd2fa88e369)
(br 75 (br 180 (k 1 1 0x121) (br 173 (k 4 8 0x13f27f374f5571722e8dac691a66c852b) (k 7 15 0x2873f6749f994cd1728eb1ab6a7a868b9668d48e93d5c9861b6c3474cd27ab99f944274993e8e643936669b46d89d4f67fbd13b63d6b206ae8188ea6c819ccc30b9b0adaaacee7faf0cd4251d9f91d8195795e842f8e64391d4f57266886a3f3f61e4c6197233a4ca756d8499a4fe3b85))) (br 54 (k 5 8 0x19a5596a44ccd648d76884753e4e92a899f5b33f) (br 159 (br 40 (k 4 9 0x2dcec5fb6d0b0b9539a64f91e5f96e36d867b) (br 33 (k 5 9 0xc321aa723c9f35cbf0e65d8de4f91e30d6e36d476b866a857e7b) (k 7 15 0x26e2e56e5f9ae7f0b95b97e6bc0cd31a2a31725553dbe91da38a16d93db58811518ea1261adc50a9c50afc81a26d7d098d1424aa753dde921346d27b0509f49b1a6b930d6e2854e19aa15f8d12edae19136618bd36543434a15391e2857e0bea32edae27142226669ed3e478a15f8b92f4cd2edae35))) (k 3 4 0x23c9f57cbf))))))))
(br 143
(br 103 (k 5 8 0xb50971cd336196aa928a90aae33666b58af5aa844256a469865492ad1) (br 107 (k 6 10 0x98ad4cd12e578b530d3e10341485312d546b90db24cc39f9121c521598aba975191a646da46ca8b325d31456822d6f21232dd6b3f456d62f532a11666196a428714dd49468a29333d4757223542d1) (br 95 (k 6 11 0x11d12a7d12e4a89599ae4811235cad4891724cd418eb645793a4a99a2836d3351d5cc2410e952e612c90972bc73455336c88ea5d335c992c3) (br 91 (k 7 15 0x51d1d4ec4f50d1a957de91d11b09d08b930c4ec27269727e5ca762349d849448e9366193b2d69ddcc61a0daf4dcd39f9ec4e91a5e9a2649b46196d84a3b850c93463a345722a49d8494b4cd86b30275864db2484aa6a25c95768943232da84c542e4812d4c9236da3692f9e97a4ce3b31) (br 75 (k 5 10 0x68ae4a92ccb530c9f947205234f92337840a645a98e161750e48c6f6185aae4d120d26af) (br 71 (k 5 8 0x10ebb2ccbd2d4c309342cc3ab8c336c4d254ee1669336e8e2cd0eaf) (br 67 (k 5 8 0x19c7328d7740cb316b5f49336e2a368a3364d12a4a123566af) (k 7 13 0x21661abd0312655d7f50d2f4fd1ca38f76719a30d3f58d762ba0642c468d648cc69f28c61a0d5f370c64bc6d454b3499476d89dcdd7f48d4715e8aaee33647574bd3e671319193e85a5e19c4bd668aa624c54591abd039b89f50d2f48e8e6f13148d3f5bd575d8ce399a6819311b4988d114d43a2c8c6d9871510a46acd5e771234bd5e30c97a7cee42d2f1635d95e61a7691a5e9f9b8931763da7eae7f))))))))
(br 129 (k 6 13 0x27a5eae41f5155b9665a4a3334bb2cd321574e67e8ad056b5ca121273f68b5c2cd156babc3b92e5b8cd44c55c266e16f3fab88a96741425aebf1a29ca26284898e99a4fd1d4e6126baaecf) (br 160 (k 0 0 0x0) (br 133 (k 6 11 0x1873f52c9f942af0d1227151b5232cd5f2f2a2b0902908aba9c57a26b55095768a5ecf115578ce9783462a3699eafabac6398fe23c284b52cd3240972af33d2ed7) (br 145 (k 7 13 0x4ac3fcfcbb1736f0d14c55e5dccc578b55d8a19992110264d4499a867ebf51c335214c55e2bd3e5451d9996f2f131548f240a4216b574bda215751d4ba2a62af26ccd44d42cf0b92842d54b3e91a86b46ae978992e425d6aa1142468975ab467e15f3f4bce609cad5433f2bcfe1328116a84c8531132d126244ae576d7) (k 6 13 0x2aea9c545a986998a3a5e9d9b7872629cc2498cccc39fafc4c4a15dd3f5fcdc52cc33450998899424c33453d9f8b9284d18ab5ca5a7e6189fa5ea1142814c666849374fd2f689a6cf)))))))
(br 101
(br 139
(br 97
(k 6 12 0x1ba3d1f33c67a2d2f19c10c8b64c5b2d4a0a462a4cd9889968d149dd44a0a6267ce427d3ab691a66c852e33ccf57)
(br 129
(br 103 (k 5 10 0x27b31344a12eb6d131bad642599f2f8e7092871d584b5a8ea9ac313) (br 156 (k 5 7 0x23aafddcdd23aa2da48e9ba17c2b4dd7e3791f31) (br 176 (k 3 5 0x5ccc51f4d51d) (br 181 (k 5 13 0x5bccd1f4d42aeb2d155154d5b50d7e54d43cfade54d478f8f331) (br 186 (k 4 7 0x98a3f43263412833554d37) (br 191 (k 3 4 0x11f10289cd537) (br 196 (k 4 7 0xc9abcc51d5748fcd533) (k 6 15 0x1370c92f8f33126208d27cb7324e3310e3354ceae0c95fcc51f4d498d0c5fa3cb724931374bbb11b15f91e8f977a1e4cb4aba177d0b1641cc4236626ecd533abe74a8aae99))))))))
(br 153
(br 103 (k 4 9 0xd142428cd189a3a849cc9b19c39a3a4da5e8b) (br 151 (k 4 7 0x5043454a55b34b92b66ec74529bb13) (br 181 (k 5 8 0x15f26c548a92854a649b655afc5c94a2ed1f8e91a339a6b7) (br 161 (k 4 7 0x2be9f47c8f2dcbf09673) (k 7 15 0x574cd13d4d53bbb91a4f55da996eb2a145dd3b54d4a5596f9d13e47a3e990bb2acd328d3e6396e479472775767d7e4c57747545afce455e6255e46ade242af775a54a4e5ba91ab77f2d26ea624255d336af75)))))
(br 105 (k 6 9 0x50d0d28ab0a439f2baa8a124c50d4fdbd8f19a112a584a424e509484b75c9b2bf13b4c68a2de8627cc72fcb7aba431f0dd436732f) (br 99 (k 6 12 0x185325c94298d155d1b35115f27d1f2fd515297b5748413b52ddc4f9b65bcc523508a14c49dc750223a4ea95234c4cd376121bc50a629f2fd726cce44eccd47531376732f) (br 93 (k 5 10 0xa2a94cd2e44bc8fafb455297a5bd5d214245f94355d3e262b4a7d5f13ebf9ca4247d7b7b) (br 69 (k 3 6 0x2e4a72d4bf2f4cf) (br 51 (k 2 2 0x25ccf) (br 45 (k 5 9 0x14a2fa5c875652114e4389b17c874bc245fa5f1317acd) (br 39 (k 4 6 0x4ed93227ab1564f97a345455299ea3) (k 7 15 0x11f23d1333c16aa55fade4ca3e4fa425599f7b137ab2621b49d334ab848bd2955ba2a4226d9ea30b514abf484ab33ef627c1c54abf097bb936cf518dc4d94526d2eaca768993b26c89a764da8e129084ea7290a5d7243)))))))))))
(br 143
(br 151 (k 4 6 0xb9334a5b0d1d15733d0e4ed1d6396f33) (br 176 (k 6 14 0x10363c9f5b986b4a5ca098633613310d3bba6212b49554a8cdc66d0d455053b1036933aa0b2abaa8b3184a945b8af61c5450992cf) (br 181 (k 6 13 0x9194b61abc10ec342d5f5719c29631b0d3b42d7b36d5f3715f4715e64a5c4ce566d8a52bcb94553181adc3990e4d854c255eb68a934586cf) (br 186 (k 6 11 0x9723cbf30cdb19ccf2428495d8eac69da16b705d4f85d91a164c56e4cd4b16c4397e8b24297618a14259e48c9342cb716ec31492342ccf24685b0c8633ef757) (br 191 (k 6 11 0x48c9723c48e12bb9868eac69dadccf51cc3aba5a972a090b54d2316ec933ac4b3d7b848a3abcbb2f59a16e43abc95a5d8757) (br 196 (k 6 10 0x1034cd6e3399ed128541484336124293228290c25451a244cc4ba2e489264522632333d0b16ec3219532f50b33ef757) (br 206 (k 6 8 0x4cd035b99ea3b4484c84688d1988976199a2635f5c4a2a6323848c333491af709429215b5092053357) (k 7 12 0x9733cb1add471419893d50612425214cd8666d5c8e857b0ccd2beb88e2cf56d576a6b2c26ae852c6a390958ca0cc4cd30eae55c972aeb731d0b931ba52a464b91e4753b42481285414856ea38cd151505212e8b2d44a14854121af70916e4f8f6449ba344a191d16ae10e31b0cdb1b6b70b784b1f2699))))))))
(br 151 (k 6 12 0x1474dcc74c499c742d4c35793e2bd4e264c2ad28a9bb5d09352ad4d16399e544a7554d1284cf31e67132828a9869098e2bd4e5b99f0b) (br 99 (k 6 15 0x5ace425e72bfb6c2ba5aa82a55a55b2e4d99cc2d2128aa5cac2771522b0b508a135a6215f0b95cdcaba2b3311e988b7a66a14c66e2bc8f27cbf4dc5caf6aebab1323) (k 6 13 0x11d29699a7313584b0cad231b6454b0aeaaba73315b899a7c5d93199afe462dd2395891a840d512b0ada6ea122d76d508355ccc62622aaf40e164ccc32bd435bc4e69699c4c89caca1c2d9f37)))))
(br 91
(br 151
(k 7 15 0xb49bb3b474618b4a82aad6c9cdbc6bd46764ed830bf98aab5bb193158e873f1866bc844ee7e34463ced4a6e99e5c93b2ed87330ae98715b1aee52e62195b1c554b9da3a14a545ba8acec9da96ae99f1d99c7cb5aae2d5a65d95d51c5db1695cfd4b2e221cd72bd43398e8d198c8c374d9296c79fa7213f154fd395c9214383654b3f485222d55e55d6352c20e2a91abd8655d4b4e5631cdaf0b)
(br 156
(br 139 (k 7 14 0x10b5051d30c9f23cbf0639b70b506126193d5463a5ad6355d559dcfc4ed6547502b8a4369132649b2364a9a091db8a42dd212529866b8d730e8b2313f294bf5c902549922ed3e2bec92beb98e98731152cf) (k 7 15 0x4ed4748c5ca62848a72d541282b9424996b850a42d791cfc84aba9fb1c64a46cf1314259363909aba7e515094c607371095166e5fa0667ccc504c39fa6f2b2fe5793b27aaec267e4ed45ab8c92ae64c24c32dea5a0657a83459b89ec251d67881d5cd34ddaf0b))
(br 176
(k 7 13 0x4a53b52c9f9092bd154feaf3733cd7129a5ac62cccf4553fa1c7c4250d29d5d30eae52d3f0aea974730d5f84af3578fcac5467e2e4c34c51f17321424a2b66b1a7661caeaf170beabb3747d925d8c95f9a66c9374fc84c55316b99e13164c24bf17284b4c8aa62d72126bb3eaf03)
(br 181
(br 171 (k 7 13 0x4ed7734d2b27e85cdccf0bb91b5d4713f42d4b6ba8e35d9f0327e13785a6691cfd674acc5ac623aca5ac0e1259c634ac99cfd039883da165dc0d3f28e9fcadaf1f13626d3bd68872e56326d3bb28d12f4d933d1a4ae1717) (k 7 15 0x40c206af26d8bd394b61881d456530d55bb8b523a61b86cd97f77b1a771f17691a564fc38e4491ae63ed733c8fd1ca5a8a5dd634ee3e2b33f91cdc40f1258f3623ea8cfd5b375318e93358eca40e1717))
(br 186
(br 171 (k 7 14 0x2ba91c2d313569f8a3514af4fe17374cc42e6e98cacbf33c42d2b578fe9f97651b5c4fc50cad316b93b5fcbf4fd5f9b99f0316557e56c596da5945425635b6164c5771f10b5054a3449d2a4c9374a59896d3755d84848a5da5212a94ccbb5758717) (k 6 11 0x6357d57607374cc81cac40e6e6bac70b15d8494b595291bb518e8a5b4555285514868a4a4815c4a1486c658e771f0a147cd999b0e475594c5739f9a658e764ed3129d3756e0717))
(br 191
(br 171 (br 196 (k 5 10 0x10e4cd235c9362ed87171098ba96c733ca09234fe8abbadab1c7c2ee4685a06d7) (k 7 14 0xbbd5499b029123e8bb44c0ab37112e8ac8426e91c2d8b4ad4b84861cad8b52c30e56a0ec68a45d239d93b1a70b48dae12385b1695a9709252a0d148ba473b21691b5f8a7126ea398e425512473f4862e2e60632291acb098f979424a730dae345710d3859769f0dd848bb6ba77232c66be450dd8a1461a1612e99b0cbb2f4c9374d38ba0645d8e4ad9b2ed4b42ca5c263e4fdae99)) (br 196 (k 6 15 0x252475635dd3b68942b8a42a0c7cbf192ac9aecf59c99a9650ae2a0d7cac9034cda250ae2a0a4317) (br 76 (k 5 12 0x23a9dc7d0b48c8fa1681dbd670dd8f942a0a475f216819098fcfd4727e919bb17246d7) (br 66 (k 5 10 0x1594a4aca766bb444fd3368a04a123e8bd449995f8edc484c84919a2509095651d4cee245e439d) (br 56 (br 216 (k 5 11 0x36dab66d3b0c3285215063e9f97f2b2771727eb1c2caeabf23) (k 5 15 0x61cadab66d0b52e3e9d9aea3a2ed12848edc521)) (k 4 6 0x4a4a3b45172048eab37122f21))))))
(br 196
(k 7 14 0x12313fab85dd5e460f661d5e56d731c95a461934348e7ecf0d348cd71aecfabc2c99a1258c5763ab923add22a99d253b688d7426e250a8290830e4694acaafcacafa5267aca35e474b212a0c2cbbabc7cb29b240d3368942b89332e73f51662a0a420916893a5e9ba64cc42fa564fe7642d0e40d37092b657e624fdba91ae4ae89920d5f4ba665db0eaf17)
(br 206
(br 201 (k 7 13 0x4dc8b9ba33e9253b4458d6757d4745da2710b9374a768a04a12ba4fd5d84ad2a5a677123e8bc848ba47312963db165d9565dd9b1ae57c8e5628f2b26cbb62e0623e6794e9bc249babcb930cd7858a542cb930e2f57) (br 171 (br 76 (k 5 9 0x214612ec909226897c2e4d18fa2e9ba5c6b986a545447da2dd) (br 56 (k 6 11 0x1a681a673b6ac99a6e61d2d8b27e9ba4661cac99b364853130e56596971f1378497261ac634dae9dc2c4fe7695a1717) (br 36 (k 5 9 0x619a3232472b1870b212999a3031726ec5d0d1315c971685314866ea49ba5d) (k 7 12 0x2fd374cc30e472b26f0313d84af2ae92161a671f2ca8597261c5c9b89bcecab52e4635d494dd2330e564ad4b8f8b928b1f33cd74de1655464cc57113643a05218b974374bd91a5647cd78588d42d6527e0642cc38ba1a27655c8d2b0c35c94e9bc2ca4a6f031a290c5cba210a5b6aba6ea7a5ea1a52cab47d2b26f0b1a3031656ec5cba35)))) (k 7 12 0xcf2073751d332926ecaca3c2c989a250a4317109645374889dae4dd515a290c7c5163a5eaba4866e485ba34521286923523e4862e4c5219b8d1a49ba4911f35d4745da240909476e25093f52d5f48e62909c4918a493b6ec7d4745da25088ba758d185794564299)))
(br 76
(br 201 (k 6 14 0x4357da491d149212f92a485726ec7d472473728261acb172165c90b578d3849434dd3348d17619af57084aee469866bd5e7e35d03578b29735f6af455b4a089ba830b4ad4babc2452966d74763fd9) (br 211 (k 5 9 0x4ad334dd030a0d5e7e4fadf171211a695a9757848d3b6a771f246d7) (br 216 (k 6 13 0x9da3a6da8261c7d0b48c60e3f3f51c52a1691b5c9fad2919bb172765da56998a548cdd8b8a32ed634cd2b40e6e4545068a5de130b4acbb8f90b48daf57) (br 221 (k 6 10 0x99c7d675bd5f51d3f21691b5c9fc5c9da5661a66424a530e2e4aca140e6e2466ea7f4514785936a5c263e4fdaf57) (br 226 (k 6 11 0x1334ad2148c9dc5c575a250aa290a831f13f57e6ea3a6695a0627d5f8b852a829f9bb45296a0c263e295af57) (k 6 15 0x13751c9fc5c5dea224551c8a42a0c7c9b9ae30d094ed294cd234ad034dcd79f93735d5e2baa0d1459616a0936a5c24d78fd5c45e7e4f95e282bec254535e3fcf))))))
(br 201 (k 6 12 0x12948c8d45d1d5049f8d7b18c5a93092bcb915ec335eaf0b28699a4681a6c8fb6c9ba6695a1642cc35962e1494a7631d8f97747c8d45c849ae91a1b0b21652e46c3596ae85) (br 66 (k 7 13 0x51d334ad0b20699a43170c3b1a129da3b1f2e29886bc2d33213171af034f86edf4bd4558d4d55d9191722e9eb0f2286d5c9b93b8fa564dcd74361623b3f375318b884cfd6f91915375310d7bb91a2ed2b61a17230af30cd7858f64d91f40d769f12b45eb228a5391436afb126695a8e859ae4fe2e4753b8f8c35dc9b9af0b1af0309f2fd871712b5961298c7eafa7) (k 7 12 0x13181b6dab62d3b15d285414863e57e7f2b0976da569dc5caeac658e7f0b11d9f9a72320691b56515812538b5dd6d58caeb0cd78588aa626ecdd331af232de9fc5e76051dddae7b4ed2345c90c2c8d30e5757))))))))))))
(br 151
(br 81
(k 7 14 0x193312765eaae6caa29ea94cf163b59761af516bd975cd6f9d96318f3badcfc66972679af2123a9d99f332c2388a929cb598931b4ab66e99e0bb5399f870d9ad95156d559dc5cada575d1b2d19f8cf26ad9ab75d1ae5399e64dae2a316ceaaa50afca72d6af31ccf99c4c5793b8a9ae67a3a149bb98e8bceca1a96aec74cf99c7c5ea3e8a8c747caf29e7631c8fb18a72bccf456270b)
(br 66
(k 6 10 0x35d1342d1f2268598e2ee2ec90bb64a844cd4a4f992d122e68a3e5395ea90d111ac3578c33351d23a68c8c50c4d8e31e2e1873b14a55987174743e94313538b35a489a2f3f485ae99)
(br 61
(k 6 10 0x22e85b1c8ec7c63a3a85a26a72469fb5c438c35adae5399e2667f1868b2ecc78b8c735e468f863b5e168f)
(br 56
(br 76 (k 6 15 0x42e26999419d96ac734489a3ed3276b324690a7ed718f1717a6b8bd35e262f62ea72769f0c789a468b93b4863e6bb0c30cb53455d4cd232a31763a3ec9) (k 5 12 0x45c89a2ecda2c5b1a160d3f89a2a90a3e8bcac4593f4ae2e91d6c98a3e6bd2c2bd15899af0b))
(br 51 (k 6 11 0x11d4c4d719a6bc5d1f42c6499e61c4c099c55926eb1e262731d44e461773f34cc73762e8f93f30dae99) (br 46 (k 6 13 0x52a2b1335d1d27e989313f9a6c923e85a2ed10af89a62a90c721ca76cc9f326762d49f9baaf27c4ad0b1b58ea78993947521918d322c529bac78b89dc55214763e4fdae99) (br 76 (br 107 (k 4 7 0x2d5175a4b348d2117689a2f3f) (br 143 (k 3 4 0xc713f3b4746396721) (br 139 (k 4 6 0x374ab97669a9c669514cd4a6eb1d21) (br 145 (k 5 7 0x3e972c7266286731d1865597669868976c79f93f13) (k 6 15 0x2bc14b39a7286b1d4a5a9a2559864f859e1cd164cec3752163d8c439869b89992268a9468c5447b758e2bd3e2164993e61873645334e4bb52b1d4f13))))) (k 6 11 0x131474d72671742d1305dc5d2342e7ea5833d431323b1f48e6690dd445d0b9fa968ad846c952204611264f95667a846eaa49f97669b262630caf2a4d7918649431335e1739))))))))
(br 81
(br 156 (br 133 (k 5 9 0xcd2d4bd23c2857259b1c9fad22f48f639b6a72bc54889cfd5745d42a090940a42cf) (br 129 (k 5 8 0x2ac4c5926dc5caf14e44cafa3abeab8a18bb3c22a9eae4d95299ed7) (k 7 14 0x2133b27c4993ec72ad3705c9b28128556d718e4255d9fb3c669422ae6ca773f0a75086d3350dab91d43677316493b6d8d94f45089d5c953310b998da57a2a46c8b99d97a811734109d5c9069bcc42e676b59366d9c54a34cbd594c755d9f170c7a3ad66786391e5f93e559b731294b9acaabb3e2f330a0a9569266b7abeb2cc4cf8ba7f2b))) (k 7 15 0x22cab24c6db5c9fa8ecf1265ed5f14b3b2ed4b4f8bd976a5921456769f6493b4248f51c509665a976d76d91d67c7c67a6e33d578fccc6b8af2f4db33e3f2b0c927d72324d134d6a5d9b627d3f5597a478a52068f91d9db24d934d7e2ecc9262bd538cd2ec9f2fcab6b866ddc7326cd767c5c4ec5e99a68c5d3e4794e579454759f0b))
(br 139 (br 110 (k 3 5 0x63a07412f45e95271) (br 180 (k 4 6 0x31cb540cbd18e6da045f5855559b21) (br 145 (k 4 6 0x2f489a129dd4466a846b99b21) (br 159 (k 6 12 0xb9ac69d93e4b8c325cd7cf9fc1c59a6d13e4792eb5141619765e99a69d5c4eea21a4932f5375cd3a42e7ac727721) (br 79 (k 0 0 0x0) (k 6 15 0x17ac9ae6a5061a9cbf8f6c735dcb6f4538531ed8e6be8593186639af9f529fc14e7f52a2426681a94fe5f10352a3c2858e99a075f)))))) (k 7 12 0x57a94972cca2a43230aea930b8499d8ecfc2f4f633aae55e473b10bc9aaebfcdd330a0a75159fcac4795e4f8ce2929dd449dd84a19f95357450d1eae2cb579bc4ca8937bb93b30e7eb489b99a5aaaf512aea14864648e5614a55e4659aeeaf5fc51d4ab49676f24648eaf5f2af37858a3b3eb34fc9f36e06d7)))))))))
  · exact (br 148
(br 141
(br 137 (k 6 9 0x19e61ded470b26fa5e51549678cf8fd7c8799e2935f6f93b28f3d5263f350a525d1556d3ed311556e6ad7) (br 143 (k 7 15 0x9f28ecf4bc5b8a94d4b75ad2e8799e63b0c9e87b4bc9f176c3a2ddc524e25255a4c89712eb70ddafb1d874f0265ba96add47a78b5adc6eb0d2e8786ed3d3f638ad4b4dda2ae43b8ae67cbb2cd3f5b8b73f89f1bab92444fb0c9b4b8394f46d065d754a6eedcbb638dd32c916fcec9693550efe655452944115c994a93b514cf4fe924b572d7172bba7e6e986cd) (k 7 14 0x2dc8eb3d0f21e4759e63b2d0335c6ba768e8cf4fcdf43ef62e53b5488799f4f37cd71ae639ba295bf3b47616294c718f455650f21f1d25e87ae481b5da630cd74ee6b3d0a4a5b47292b9cfe3a61865a926ea8e3ea9f3b244a3aeeb3a9e9fc7485b35be5c93b40c4553f5714b48eaecf37ca4a073f53daf43)))
(br 161
(br 145 (k 6 14 0x9eb5cb93344a9726ed3c47dbecb86fabf1f5b8cd19a9db7eae2de9e354df9f837cbbceb5aad2358d4f4cd6b93f27e459bf5735d9f451beafa7e254b932e9e9dcb430ccb374b935e9e66af635e7715) (br 133 (k 6 13 0x23aafb7d4b1bed74bd371574ddae57cd72bf574de76aca3b030b7354b29baa4b7d1f4de3a6199a30ccd59d57b18df47e9f3f0df6b99a4dd3f8e86fd9d574de772d) (br 143 (k 7 14 0x169614a79aecf166ce9aa67c745499a5d9be1bea59c4292964d6bcb95993d67555644cbb483252f5737d4b6786fadc5719c6fddd8719ea9abf576ed144aeeec78a79aeb7b592b4dd4b5ad9e4dea73f19ea98b329665b3ca8a5f772d6a9cfe3a1733dddd9b24d5f54d2fa299b03) (k 6 13 0xad2e46a99ed74b4cd028b3e8e51dae2dcdf2acafaa6adb3e7e1963e97257add4723c5ba8ecf147a4996df29e5f1d1478ea5e66a770d))))
(br 111
(br 137
(br 106 (k 4 5 0x26d2323464a46a922b0b) (br 103 (k 6 15 0x47d0352458a141c8c63f91a54abe9aa1643726ad1529aa179d14999a468fa9f89131afa3e9bdd48ad8432ebeada172f) (k 7 13 0x2d4a7334cb3da946f0b1afa9e4b63e9316a18ea52651a3f8a5549a72f16a5495e43d62bfc8c5a54aada468ac2c42d5e539526248edd5615a885ab4a76386b4c42265ad758a7c3747d4352d5d5524750d4f49ad856a26d76474969bb6121562c9)))
(br 133 (k 6 12 0x52c7d2325aa59226ea3f3b5649fac287a764ed3f32cdd8fc74cd0af47d674eccd9fa5f4f14e23ebacfe3a18f3f669ae96c3515) (br 145 (br 191 (k 4 7 0x9a97b9ed1447d975ba6e9ab5ccd) (br 196 (k 4 7 0x5153b13566b1a6ecc50d28b3d) (br 201 (k 4 9 0x28b574353d565374c498a3e9bb3438a6ed7) (br 206 (k 4 7 0xd34f57b57c712349ea6335) (k 5 15 0x514d73343528a4973ca2eedc526e86a7bb119a5d28a6b9c48515b311ae66a63a71aed5))))) (k 7 15 0x4ecb0cc456e622b6b754dae668cd97a670d4dc58ee26ba8e3daeea999e06f65a4ca9a6acf2dd2f28e5ba5e69d2e8a2d75154cd34d65a5ecd32dc9b19f7f32d37819494bccb374b08a2d46926ecfe771f1ae336631523e26ca94d45698e8727cab4bc9198a9e5fd6b6252f57cd38e92f1a69aa5aab669af0f))))
(br 151
(br 133 (k 6 10 0x9faa2a593f40e1a8f99b632ae66a969b8af5267e55d3f5a60614b40e6f556162b3b0ababcd395d3c67a2b13) (k 7 13 0x35c3fc3ca2a971f40c898a563c899757d3254787a3ea923aa785799e234a956d9c6ea3b3135e2652d038fd444c58e868996b89ecb44f9928515664b2e1e35cc74b4c98f8af2c68f47e06d31665d8579a663abf4b2ee8a1465a94a999514f4fb1d22a98a6eaf23ab923b6313186aa24c62b3b23e98d1606b7))
(br 106
(k 7 13 0x23acf40c55d454c59f2344c86a2aa4a6e89a562bcbb91aa253e16d712e5daae9184eef6c4adc8d262a95448ea770b9f8b34fc5999f1d166b944e06256a5adcafaa34748cc933ac69798edd68b1f0cf2acfe2d4c32cd1a193374b52b23a91cf6164ad6b28e919937b263a5187975450b62464dfd530f)
(br 101
(br 176 (k 6 11 0x169c299f1f4dd3b42d5b26e6495151d4b5591d678b4cd55f54586474cd85c3c30c9f42ccf87c5455a3e5b99f03) (br 186 (k 5 9 0x42c53a6e294af5159e4dd8685885cad1343485cdeaf0f16e19e1e33e8b1f) (br 191 (br 99 (k 1 1 0x10f) (br 135 (k 5 7 0x57e56bdb0c5a6d6ad99eab23f0b15e3799e3b92f23) (k 5 15 0x19eaacdc0b92b52ea589693256a5d523399a5a8fe5197745aba071f))) (br 196 (k 6 14 0x14f4bace5384794eab1ed5f27cb1b0d0b17998ac6cfabc3cb731cab8ce638b70ca46b3e8a42e071f) (br 201 (k 6 10 0xa2d5d03246b589f18d7b618a714e992b55685c3c2574540e3e85adca793753d478991f5ad2b44e8a8eb3c8fa1ec7) (k 7 13 0x619728ec3d332af4528aa940d152068f8c327c95234b93261e294952349f63854abcb72165491a4ab0d9e85055a16a71569787a8e226cf9b96e33c9327cb730e3e43c9f63ab45253d4349ea1bc528e9b94fbb2b453a269ba7a86ec461a16a3a47a78789724649d15038f90f27d8e9916b14b48eaf5f14e98aaf3534d0b87889ad70f47523a396e29e968919c499a2d5e3e47d0b43d8f9d))))))
(k 6 13 0x2625ec91aee8a246af975a3d16971f14557e3e679ae9ba972b4cd0d454565ae2d4d72e5318fa6e8ac0c4dd4ba788aa07379d9af0b)))))))
(br 152
(br 129
(br 91 (br 134 (k 2 3 0x64cbd2d) (k 6 15 0x31aad5353d056ac48d4d92259541ac94a1ecab294b15497264c5ca6a872d4ac4bed22b53d4b57254a9264c544fe8620dbe978cb4be9237c489625a936c95269b1d)) (br 101 (k 6 13 0x43e8e9b92e53aa64551d6faac1465f15c67558a52a52e538b56255129c3daa4bb47c5c8712e8fa3425e2e9790e2954ec90afa191a12ea52bd52cf) (br 111 (k 7 15 0x22e96a1a8e854d35756254ab52bc9d926b308eb4c69ab4853c91247692c48a3da4a6a5a895251db6aa22b7175252d4768621552b11465a8935386ec5d2d434449631d2eb1555b2443517163132bd522d4ad2ccfecf) (k 5 10 0xa79478795e6b94956d9e43ccf3d90a47d0c54aa2a195e698b133d1f2f))))
(br 135
(br 106 (k 6 9 0x22559324658c9566867f2b230d93510af868b1544df50e5a29642c353db695aa911230c87245528d) (br 111 (k 7 13 0x13659a94a7166a931c4d94a54ab4529125aa04870a5598a5659525a98e9f0d34d4f22b575216924b51d44952b104db2d494b51f5a9624292d23e2ee243a9628554b2456a3a2b44ba94cd2a5962a542564ad5865aab) (br 101 (k 7 14 0x2055a539123a9529b47466840a9d5a5c85d25d52ab1568e99a8d152538b925e9baa5569f08522d5a5791245caf29d2325c4bdad2f54972c3069aca925c85d21552449595248915e4b90aa92e4b654456d24b92a66ea512e4f942539860fe5391e5d5483fa5e899464552f4f8571fd1ea942972c9) (k 6 13 0x1665a95ecf51cab45c284af248afb08ba3d8b932464a3d0b2f0a52c49f2acb2aa32351c5ba49492e4a9968a3a4749374a9508a92e55e2caa8d24b92a65ead))))
(br 145
(br 153 (k 6 14 0xa9324b95269a2ec5dd6d0ab716e7b23e8f0b98ba3f8926f6b0d32de3ea3a2e6399e4dcd3b5b2c8bad6d52aeb581f8b34d2b4d52ef8926f6b54855a451d2bd6edf) (br 165 (k 5 8 0x11f32cb7149aba8697ab46fabea3a5e8fd349eb542deae55daa2dd512a4d56f8d737e9a53e872d) (k 7 14 0x5eccb354df50c31e5ea18d32ecc7658a93242bccb47c9210a93896f8b928749569ab451be526866a832dbea7d0e5b6916d5256e33d6d6588b2bdaa5b4d52ddbe37ccfa1886b7ccd0c96596e2a4c96fd34d50b15e57254973134b1a4ab68b570ad6f95722caf37daa56d1332e9a35d4fa193d4bc6fa5e5b9934d152ad15ea4b568b51)))
(br 137
(br 106 (k 5 11 0x8124d590bb6fa3e5799e9b0df45d3664db425f3f868ba56a96a2a2a5365aa919e225ae8d) (k 7 13 0x2e4a92cb49514266a530d3e29b374cc99d1d9e47cd32ec4fad73333e2e27caf63b2c9a9a60d46992464d346719e7b17254ab68a293a558d8f3267f2f0b52a4b18b90e4565e498a912fa48522d4af32eb2448255dd52a54f8a914f5322b7713e54a6a318de43cec54a4c639764b5529ac5ca2a6a8acbd922b4892bcc92c49ba8a9fa5a97aa53516a639fd9edf))
(br 149
(k 6 13 0x3fd5cbb31cd30c733d96ab8bb31d434515f699762dd5f34eae34e9a6acb4638fe67ccc5269a235aa5265e11a54a5d9b61cd352d5f4cc5b91a5355269cb596514cb52d4d16f334fdbb1f)
(br 151
(k 6 14 0x56c2d4df31eb69311a69b2ea1ceca132c454a52e56e4685cd6e6aaf9a6ccd5c549439fd44658b79dc7d4b165b18336c6cb2a6bb5cd4b8fa1b45)
(br 143
(br 101 (br 153 (k 4 7 0xa952d3715e8b98f5f5ecb716ed3) (k 6 15 0x2cab8ac2a9cb4d554496b7cabb0e69e254d5d454537a9dac5496e69aa28ad2c6fcec4f9266a96e679862af5f53547a58d5536a745)) (k 6 10 0x17b62d332ed6b52c2e56e6ea934d29b6114a9699a8ea9a2dcc96e8b752d3b9bb7c549922d72d4754da4857a6c3fa966ba8ab72a572d5))
(br 150 (k 7 12 0x2b62dcc930ccf6c596850b92a467b2eaead0b9b1a669f854a6cc32e6aed510a1e4a956854a6e9b35daadf27636abe31cbb34d3b65848b245bae5aa57d51192b7196d36fd845e4b1194ad6a5525e5b95c985675922b55130eb34d) (br 162 (k 6 10 0x24c5acdf99a9e34cb2b7e8637d43596a6cb14d2b4d554bb22dcd532d723759234d5362467e1ef3570a92e69ab09ab81) (br 159 (br 106 (k 3 5 0x619735721a8ececa1) (k 6 15 0x18652aa5592e4c92d2acaea4295a267af1dc8f5cd976e93b2acbe59452d5d060b12aca5224a3b4992aca6c48ab26494ab72a6b69bb7c6e9725a4a9374a74dcb9b295f5cd422b4dd29cb956eaf43)) (br 168 (k 6 12 0x2b4915b48919aa90d59ea3ac926ea194e29d5bab85db7ceeb2869ddc9f54c55a6d1d30ccd31d9637e7733) (k 7 13 0x56e76a0abea9b7d613542ddbe37d5f6993bb1d0c619aaa6972152b72b4bab12a1ad6b2b7cd5508b723c50b7cee23cc70a3a6a869f23a61b3cc49a6afa862a8ab324ad2945f33552df658b799b4d63c5b9a6c4b7d6b9dccc2a5aa5ec3f28d6e57cb654cce3f89f5d98e324896f8cf0abb6b7c631fc8d0ab564c94d94a61972b719f430b74f8dd32dbed3196b5d7e6757))))))))))))
(br 160
(br 143
(br 142 (br 92 (k 4 7 0x29a48adc48b54cb1aa9f9e4a5) (k 6 15 0x99de5914f5d5a88f24888aa8a87de70259d5d58547dc95160479d48a2adcc3357329906fac532659a4c494b4b6864b6c26588acb53f2d5aa2d69b49)) (br 162 (k 7 13 0x21b4d2ccdd0ad35752aaaa42a2dd549962c5a1245511372232d8d1a6aab0e249a94d55ea255cab8eb1b3554d5494d0eaa92494d14add2c91b1bd474d4d37916667a7e792c2537326e88db76f2aaae4b2aa246ca8d36f236a752c6c369) (br 157 (k 7 14 0x63dbcbb34cdf1ab7b2beb0ad25ab1a636de2c33d2358d334ddbda1b1b2d2588dd9eb1a46cdf4bca530d75534d58ad7412ab735e374b17b57555529866a95351292b495d435558dad646ec2375496f9ab3f0cb37d1b52ad6152a4a94912e56f33) (k 7 15 0x65b466eda465a1ea929a6ed244b9522933d4b53f15f8dc554b5c52f5b92d09455064491e562454b35353f6aae4c88a55c8979ab3d234afd3692265692baa6ae549bbb5c8791b2bc8d9ab3f2975716e9aaa2c726b0fa7a66c3097d24cb2e69e4bd86cd))))
(br 135
(br 106 (k 4 8 0x8ea9ea3ab3435448d186a9) (k 7 15 0xcf45d1547433dae61a9e8ecb44b533b4aee50eb64762a6792b4cd15476ea14b2b56d2d4555f51d0b2568ab3ed6cb14396a6f5710b33cc3a4aae1521c8a726a94cf6593d5e4b133e5b1b11530ec613ccd455ae595554dd51a2cbc66a8a8e9595254a548b34c91d4f94f5151d5899edf))
(br 139 (br 149 (k 5 11 0xb199a549a65dd352f354334c365c6c4f4b18d99e6aa9b2d25b33) (br 134 (k 4 7 0xa9566373b28b2f2f2c4ad3332b2549ab2d) (br 155 (k 6 13 0x4ed33514c3474d713b8dadeb1aa214b3b5968a99a0779061a9532a3a6a69276a912f819454cd96b9155baa864fec359) (k 7 15 0xb4a9a6ea2b1b28eaca3a5c987332672f4d42dab0aaaacc6d514ccb09ab2d1336f8df37a5a4fa6e76207695bdc9625594b52f4d69e56496a5e9ad3d86454b09ab2d5444ccbd356b8d2b32c0c6cacccc4cd463b3d)))) (br 133 (k 6 14 0x29eb7b5cc757d3551d3f0a7cecc319a5ab5cc733e3737434a493b2e4d79e86bcf54f4de2a9fcbc6f98e67a8e9f89dc6d75574cb2bd3f9bc74ac959a4a3a2a56986a9b2d12f9fa5b2b) (br 138 (k 5 14 0x1be67a7e1aeb727c65b0c40d6e6fd7c57d6e6fd0ccf2a66f1b2769fcb5354cca7a872f) (k 7 15 0x4ad3319b2f19a27632d8614248cecc3b78cb5244d2869eb79ba7e4ed4f51461ac49e962b93365e16eabdbc8f256a4a773f0e74f1374fe769f0ee96b0c4fa7f4727b2f6b857e6ea1cec50cd59da445ba7e4f92da3a5ed7335be2a44bd9696b0c97a5a50e929ab5d9f1b29228f1b5467a37e769f899134692e55d2f2a1d24a4ab26399ea1286cb9b8acb7cc74fd5b4f5379994929ed731c526373f4de571d))))))
(br 172
(br 168 (k 7 14 0x5350f9ec8d0b40c55d3b30cd79ea9f171aa48e9b1d0dd4f68a87a0699a1622f3343d0b48e3b4313f91a1681a2e9d856b7db13555796c3421b1735d474fe9a4b533ab9332d4a72a453589174ad5aa7c89152af09f5694ec7264bb12d5494a6394e5ab25bf13) (br 137 (k 5 7 0x51cdf3551b09a8e91a56a8467aae9f91b878d56f9ac6a9bed7) (k 7 15 0x96a8a32d454cc6b9be6aa66ccd367a515339b945a1c8c6a90b4dd5d6fa8696a96a2c7495a769ba5a99c0c6b8b35365aa29239a86ba173f5bcdf1aeb7b3c5198e67d1d571aa55d3f85953372af359e8d716e54a6acf959351459ba8eabde6871b25656aeab086194f4cd5b91a8f1b9e923ab86bcf5be5851d4d6870f)))
(br 176
(br 164
(br 143 (br 102 (k 4 8 0x26446d4d4fd264f90eb115ac3) (br 142 (k 5 9 0x13d15196a1ecf15f9da5681a1f7725a97a778525a19f4334e569ec5434e2b4d) (k 7 15 0x1350a12d4892654ad715db19546b8aba96059526a4d52d6bae4295a9d0b6a589a6a889fa36a5155812e67a8a830e2aa52e5959ac4c2c51554452b53a1969155366b4f27ac2a7f3b362c38b4a7eadce91a4d5935c53f96abb45))) (br 137 (k 6 12 0x10b4d4ad3348d11a4561651c8d42cd34d4d78b26a46a162a32d5151b51d3f2368acd53b358b2a2b9d0a5325be6a9348f6728e54557265454fe5e21f3534e364bc9f24d3542dbe42daad7) (br 135 (k 5 7 0x11b4552d4d45165e65cacb39424bcdf6bcdcb195ba28a8a2b2d4be3b43) (br 133 (k 5 9 0x46d635454b4fd4f1aea7c545b5af2d0c728caf52e6ea7a8f1d) (br 138 (k 4 5 0x16ed73351d13e35d864759f1b) (k 6 15 0xa1cbccf35d4753cb3b0623a6191e508fe16ab76bdb5a55ec9db4c9dcd67a23b5f51d3ba1c6ca38c333ca3af69a9a6d750e372b))))))
(k 7 12 0x11525f13434a2a871f4ec8acdc47e8a9e93d8a91356d4f47ca5cf481a973b8e9174553d9ae248ba1e89a2a9e88fd1676133151126f9aea2c3e6a43c81cee3a204c3354b196de447e5e5156d9e88fa07459d856df54d375554f66a204d52c65b6928a61a7e4fe5e81a1630d4f8792f14d96c7c8fcec87cf63a2d267ab6a69472d4d51d1a685cbe26c9))
(br 180
(br 164 (br 137 (k 7 11 0x12f4fc6fd5c97abe5366a5343596aa28ad9c858b168515b3e74afa8e87de453596baaae42c85d35575d5be30e6798f2d4cd039789ecd4d35ee371f11a264ad97896a8a9aac485abcb52edbe28e67cd57b13ed38d90b51daad7) (br 143 (br 162 (k 6 11 0x17b545352be56aa29acbc4cb3a0cd22ce246ac5512462556d0c4bcdd5753dd8b8ace8b14f55b1b135294b76eafa4d59b75) (k 6 15 0x4b9a74757c58a2b4d54e5a9aa7e5367a2bf1b535432ca9fab456b2d87630c3b1b3457cd358912bdaa22bf4d2a3579e8afd34df5d55746e2b4f21646d4357e2a11a6ec6e6aa5aa25453599a7f3b)) (k 7 15 0x4f58113f2caa8cbd0fa28d74d52f29e9da676b2774d9ec8c5ae46b1887aa2bcd1563a1cb5030a196ece9aab1b5e5a9dc2c26aa6b076d6b95fa2a7628eb8887a7f6d918d397b5cb6b0d3558c16e859a74f4d5ae638c730cd797cec4eedabdd167b1b11b4edae42d034cd2da78b1a674387c5496a76a589ecbd4fa28d758d458da068588db5e2a2c74328b2f46e1f2b))) (br 134 (k 4 7 0x145133a69bf1328b2322ea294d91cf4d89ab2d) (br 158 (k 6 10 0x12f21eaf52d3c2075550e2e9189ac554b8fcec8784cb7cad8f8ab9578fb82cb3e923536da29557536f31315a4c92db6b5c47d2d40d3b97917a192d40d13b59ab45) (k 7 13 0xb9c8d6540d174ed331436e95abcafb1f2c6a7a7697a6681a1630c32f62cd35d792b5458fcb440e5e9991f9688fa8e96acf45bca1651646b6d3453e5eb6af22feb5992df0d7b6af28532c34996ad2f34d96c4c9197d3754d8f8c2cbcbe9baa6c7e762da693251f9693b52e271511f4b465dce261aea2c7d7559c6ed36f2adaab35))))
(br 184
(br 164 (br 137 (k 7 12 0x534df3551b1be51ca6d9d9e294b11e4c963a1ea12366a93542d438b142a69ab792aea3a1e4769e3b957534df3551bb3885cbc8dcfd47c5947bc9ac4fd33a6aeaab8cf9792f33e3623ab132cc72ec63a94c96f90b6ac7c28e5e4d4d38d89aa16b12bcbb6f9aad7) (br 143 (k 6 15 0x916a5811532498616a965a4b51aa69ba9e8a6af32d3753d5cd8c6052f5467a43e6b4f15a6aa7e146ad4fefa46e7a2b5bb4519d6f99da1a5e50ca2cbf12455aa40d814569b1d) (k 7 14 0x35dbf4528a85cbd354cd2d1233552d9fa671523a96a8e99c0c6c63aa29234ce9e97a8f1b25e6588ee05458dc3c5153d8da6655d6f5455352e5e968d758d778a8d5302b7a5a97d363a2cc96a46bbb5d1d85a062157587cdca292f43d378e8a8c75354be161476bcb4a8b12a6c75770a8af2b289bb13889ba5e6bd45655e55b45918326c2db65abab5ccd392d8c7491abe99d163743))) (k 6 13 0x189215961ae8e99b4d17485625be475ab7927aa78bcc7d3d27b2f4b50327e52c5d0fa296d6a5852aea694779898df50d9aa929a5b46ad158621e6794ecb25a2e8fadf5d626c9))
(br 188
(br 164
(br 161 (k 7 11 0x2ef2354c5fd6f57e3691cdc30aadb5e364b647471aea2a3a8191b4ad354cd23a3b3c335458da66ab935859514554757ca2a2b5791b7c574dd336c648d534d68a28cb517b96c0cb1aa7455463a2f66b94715165bba47459dc7c5b5ae6686bc8d5ba288aa65234b63b0f) (br 111 (k 7 14 0x28a8aa168191f5155f8dcec8da1e4d52d5163ed726a99a5a81a168aabc51d235150f46d4d9ea5b1d334514cd57ccf8da669686a99f1b8a91b8e9455751555d514ce4647e0687cdc9191b47d239ba6a162679ab6b46c85aaf4d96a6713) (br 135 (k 5 10 0x324cf11d67abec29baada471b2377515f96a8e9ea6f57) (br 107 (k 6 11 0x12312396a3a47d13a2a2ac493b47523bfb557523a33d5ba3a46455239d95b9ac6c3137555e2aae91d9691d4552dcc8696844d636aea67034d) (k 7 15 0x28f57534a6a2b1b11f516d65bca2c7e3626d6d2e4c34ce9a23ec3af85c90e4d9868ea8b1fa7945ab933a3adc12d30ed6bab2c81a674d23aa2b563eaf23681a9c4b69a85a262bebf8ec674b4afa171f2768e99a89d1e3623aa29454b54b1f25b4765b1c1a62a46d1f61a8a28f6b5351b8993747e3acf)))))
(br 100
(k 6 12 0x29b1f216a1a3f3b22a539338ba1663a1ec305ae9a6ec7e661ba99c7e765365a4b69ead94343cd52674d9ec7437c8528c5dd8932c4aea4cd2dab896b02b6a8a8eb7e9b13)
(br 68 (k 6 9 0x1334dd154b44ed37a288fcee3a8a8c2d348596b7ca2a769ba2a5366a96b2c47d4596a2a868d730d1f1f45d4363ad5) (br 52 (k 6 11 0x5791567a1ecb21a85a1e8ba4696b7cad14557986d51aea18af294ab658b321687a4659aac919669f2ec66ac5be2bcc335daa99) (br 76 (br 154 (k 3 5 0x55b7cb75d489a7b4d) (br 155 (k 5 7 0x14b1743d132f6abc8c8ba47152ae9196d35e9b3d) (br 153 (k 4 8 0x19aa2c7d4729ac9b0aadc5d2343d13) (br 145 (k 3 6 0x29e86a7b4552d0f) (k 5 15 0x50d0b2b71744d4b1438bab6a798e16e66a9edf30cd55355752d438fa1689c550f))))) (k 5 9 0xcd44c40d134554aca99b890dd2148d3352d6f90d42d1740d2d5b9aab1))))))
(br 164
(br 161
(br 168 (k 6 10 0x2fa669bb234cd03123595babec7caeac62ba6ec7d0b40e77151156ba8ab1cb4648d221e65c8c81cbd3b4c92359d0b40d0f14581a1f2f4ef126555d1944d5b5ab1d) (br 200 (k 6 14 0x9ba5a66c5429bb16657d18562625b926cdd8a95d43d15666cb1d4d43362a247158eddc4c8d20da66a5aaea3a4966446aa5622c55d2449a0e2b15d4ad308ea13491b74d52b6cb45) (br 138 (k 6 12 0x43cce99a6254d5dd6b1125ccd583596dad71be91ace5ecbba8e3e46d239b8df87c74afaee85d8cb795e53891a07376f97b28daeb3848b0fb167ebf3b) (br 178 (k 5 10 0x27f234ec91cdc4de472f4cd031b191a7f2b1930f19dcc887e26ba049d2cfcceb1345d8a9b1d) (k 7 15 0x1326ad152d1331d0d756e3691a1e1ba6795357d555f6ee9fc7d1b2ba577625ed778fb2f2356e8a29b850cd60e476d5165a10351a1f8510b46d4627f4d5adb57d8eac48da4616a87a8bb16263a11b43eeaa2ec66a75)))))
(br 143
(br 106 (k 6 12 0x16ead1746d5455d2be858abe854d454cde2551c085c975233d18653d72605ae5357d89cb45967a2a2adbe8da4693f96abb452161fca315e5c986912d6d6a6a5f1d) (br 141 (k 6 9 0x16f574c2a9b3b44d63186899ae9dcd46055d67889c28b12269b2d0c94f96e6793561c549792d376be9da7f45) (br 111 (k 7 13 0x1529ac8c528df0b1ae4d96f6152d2a54a7b13526ca958a1c8d27a4767e96a6a48e8a8aa4c5991229a97c753315d91d153558a2a990a5c491d588a528848cf48eac5154c89ea2a99144322649147452474bdaaebad152d1c896c74f22949154adc44e7a96a6a4d68a6254d8eb3c96a9a25b9d265894bd4d8e9154ce76545356268ac9) (k 7 14 0x16353c91a6b4527e8aa669aa5a34ac0ad73f22b7522b5d55c58a2b2d1473313f4b63b035bd344f5158999aa2a9e12ec322a99a06b7324cfb58c743d3328a89d5f122673b28a66a1691a8f57bf915516ea26e9ac55334b69acb2762a699b7499ddcaba672333e8a1a62b6bf45a596b55d5d2ae67d9d6f5365a42ccf2de072f))))
(br 137
(br 107 (k 6 13 0x12d4d45465a9e9464ca8a34e7f2f10f9a9a71b0a6ac4c72d4bb20caf919264561629a8dac53edf216d5) (k 7 12 0xa6a2adf25eaba9a454cacb1bed546c48e5e51d9e55d1b8793f4bd576f9575349919edf3551bb39ac9799e46e1e6f8a695a6aa36b11d487c5565189575623aa2abaaca35b3e7487aaea392e4d48d42d8e3551d3345894a8d2388d538ee312baaaea6b2c9994d96b7cd525ea3a1f1bb3897a1f3527e8ac2f16a1))
(br 155 (k 7 15 0xa3a2b1b40d0b23a9da672329a37c474fea2adc61b3e3646d5152e5e9591b4be162be064bd1b87acc2ce4dc6e7643d1b669673563aa10b737e7eabaa297957a289da8e8aa6c4d9fc3c8429e562284422852d1c9724cadcbaa9b358d8b7aeaaec6c8dd5caf52d5123b2d858a8cbcdf87885aeeb29ab1543e06d7362b7a6695aea81a1e236d74ed638aa6b55) (br 149 (k 6 13 0x65d3d97996abd14abcb46ba9eb1a8b1b27e96861b3cd78dc74ab9aa658d78dc542dd8b35e3a8ac0caba8e6b8d76a99697c2c30ccd479424f4b7a7b4597a370f) (br 135 (k 4 6 0x8ea8b2f25ecb55c91a5ea3a6b1b) (br 129 (k 4 7 0x28e67c752f4b496c5533) (br 133 (k 5 8 0x1ae67a8f1b55c236c72cedf8ecfc9da7f2f0aba2b6d605af2d) (br 151 (k 5 9 0x316ced151b14f8dae4c30d38da6ad729b3b2371d) (br 153 (k 2 2 0x37d57) (k 6 15 0x3173fa2b3a8e94b1455bcfdaedf32c6ba9ec0d342baadacebd9a6d7919236f9232a56f67c6d5709196e389a71d8daaf471be51e372d4d48da6a8eaa237ebe4d68f3b)))))))))))
(br 100
(br 137 (k 5 8 0x22e97a1e6794ecb23e50a8c4b585b38fa25aa931cbb2d63e4b542df) (k 7 15 0x45d5547d3d22ea18a2cf5a9614dd8fcec9db134f26a96a2a979631cc96aed338ba16539375358e5ad434be1ec31032c4c397a1e85a46454d5276995d49da474db693b6e899c5d4f4bd3f42c65c3e7a2542d74d26497b552b9129abf933cd27bc116a52986cb3626aa9a97a7a2dca52cf12e09c4a6b74c4b626aed46eea63f1d))
(br 84
(k 7 15 0x12322f2f47d32a69ab451326f95b132268aa3e86a5a56b348793b3362a8f94d516264ed238694d2965a9aea44694a429aa455324556b535354b51343753a125a4294d44d43437526aac4b5aea4b5134f65e3534543434cf52d2c686515abc913d47d0d9d90d4f6264359bb90dda2a26a6a2a22e879bb45a1b0a22a87a94c344c61a26529bb459e85167b1f43d1728aa6c8e1b89)
(br 76
(br 212
(k 6 12 0x43d1f29a6ecdd132276d12f40d0f48d3b47d13ccc5450f328990f606db1d14d99a769fc348faab35)
(br 220
(k 5 12 0x2269dac6b6cf491a7697897ab689a1b91c4b6a32cd55352f9eadb1d23a44edaaac5535)
(br 228 (k 6 12 0x12f43d233753744c89db4a190b43d1744d81c4cf49d94a66a264ed8533513c4c54c48978dd6f9ab899eadb1d11fa19aabac3535) (br 196 (br 134 (k 4 6 0x27699d154d07b18c74cd) (br 194 (k 1 1 0x13d) (br 170 (k 4 7 0x40d0f45c81a1687a2f3d4d4a199b15) (br 218 (k 5 10 0x1351564f97658986604855b91f59d964d533ab9ab3d) (br 158 (k 5 15 0x48cc345457e2aa7aae97a16819af3b44d991865bc74c5b338135456e8644ed6ab903979bb45) (k 5 9 0x4753348d7359d5b23a97a674f267130dd8fab735)))))) (k 6 13 0x13b48d2f11791a5e99a0687d0c669bb1f55489a3e91cf49da3f0d2468f90348d1f66a27151655fe5e8993b8690f436da4be7a4f7031d)))))
(k 5 10 0x354249ab1d246b3ab74d555154d48aa6b136150d)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
  · exact use [(114, true), (123, false), (115, false), (116, false), (117, false), (118, false), (113, true), (124, false), (125, false), (126, false), (127, false), (128, false), (130, true), (131, false), (136, false), (140, false), (144, false), (108, false), (132, false), (104, true), (122, false), (121, false), (120, false), (119, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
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

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4

theorem omaChildProof3 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
