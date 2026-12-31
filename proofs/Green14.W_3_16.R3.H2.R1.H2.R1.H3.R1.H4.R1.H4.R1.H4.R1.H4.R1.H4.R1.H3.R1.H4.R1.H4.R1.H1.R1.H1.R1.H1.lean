import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Balanced 3-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1` (p = 114). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-- Refined cube subset 1 for p = 114. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 114. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 1), (136, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 114. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 114 ≤ p → p ≤ 114 →
    (∃ F ∈ ([
      [(119, 0), (116, 1), (136, 1), (127, 0)],
      [(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  rcases two (c 116) with e116_0 | e116_0
  ·
    refine h1 c p hlo hhi ⟨[(119, 0), (116, 0)], by decide, ?_⟩ hp hq hsym hr hb
    intro q hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    · exact hmem (119, 0) (by decide)
    · exact e116_0
  ·
    rcases two (c 136) with e136_1 | e136_1
    ·
      refine h2 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl
      · exact hmem (119, 0) (by decide)
      · exact e116_0
      · exact e136_1
    ·
      rcases two (c 127) with e127_2 | e127_2
      ·
        refine h3 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl
        · exact hmem (119, 0) (by decide)
        · exact e116_0
        · exact e136_1
        · exact e127_2
      ·
        rcases two (c 106) with e106_3 | e106_3
        ·
          refine h2 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 0) (by decide)
          · exact e116_0
          · exact e136_1
          · exact e127_2
          · exact e106_3
        ·
          rcases two (c 133) with e133_4 | e133_4
          ·
            refine h3 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e116_0
            · exact e136_1
            · exact e127_2
            · exact e106_3
            · exact e133_4
          ·
            refine h1 c p hlo hhi ⟨[(119, 0), (116, 1), (136, 1), (127, 1), (106, 1), (133, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 0) (by decide)
            · exact e116_0
            · exact e136_1
            · exact e127_2
            · exact e106_3
            · exact e133_4

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0x4a0000000000000000000000000000, 0x10000000000000000000000000000000) ∧
    ClosedState 114 238 (0x420000000000000000000000000000, 0x9050080200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 135
(br 141 (k 7 19 0x2a238cd51d05192e6299a579a653a1c57b566a5665ac112396aa45894b15e4fd0e46ac9238ba3b210a726e6a9ea1691a3ac92944f666538c154672ab8ad2ecc1324d39a86099339192aacd6164850d8bc2433569425394867eaa8abad335495514ad5b2a2b0cb539a6863cd53985c6418b5b2cf431aa629774b9ca3aaba4229ac7304d529c9f34e56304c527cd326e4711) (br 96 (br 144 (k 7 19 0x5c545287394f42f25a9e492afa595a48fa25094e5562ceb6ac7792f2591a5095a70649539426e3410c1a8b2b2653fb5ae6444d5266c7652929ca8a29687a0d656116b2ee862ad7b5accdb1a97470894253955913318ab584ea50d1f22ca1d2d2743cd42bc9729cd3b59165ad4364cc329e9634e572324717) (br 136 (k 7 13 0x52c52e869ea8b254551756c55c6750e96b1b1a4f54ba8a2b2b08730e96a194b1e53d95ce4578f22667a5894a479aa3552b4b94e4f4b127b71619a723176156c5374a32ecc7a5855b14dd28cc72ed6327) (k 8 20 0x29c994f4a9166549772d2265d96128caf47d9aac82b6f252cb238b2291a9e7919a1b4595c4bdb4a5a89166c917ad6b322cd642df8b478b2a19674992971524ac992a4c967a2b214e59d2cadb4aa3256252d14b92a5b5758495a3e91a5b439a844c955758461a9666d2454d4f92a5a99d662b411562874b1accd95ace59e469384d5235050e2acd651d2c2766a2f682a3d64a3cf45d88f5254ecd928cd56491cf4a3969552d52d14b92aceaaa3eada674119b2319a59ab247c2e2b390799a9624d5439e94f3254d51c9c993359293d525354e4d3919239393d176c98b94f4f4a396c0423c9728cd3a68cd28c4d68699a1c55aaea9a6b1396899a7f4151d6b156b5d3461aef398f8a4d34a6cb5535053527a9ace64e4d5272ae2f09))) (k 8 16 0x48d3f2cd6b0142519242cd0d63c90e66b245cb14dd26a8fa3a296879c96242cbb56d3f0bb96a4e909ec8ca8248a43396688a967395e9162a4b34051931cbd699392f4b12d5baa32028ea2a1926ec9d1f45e124050920284a1d2728d059cab427ecd484bb2f4c337562568a2b4e0218e6199a58a14992b5932512549c528c6a691259ac44652ba6966b9638b130d761394893942572c76eab62e4a9264bb6289eb15a711272a689144d194b4a95c845887ad956b32bcc56986995f19233394859ad5)))
(br 138
(br 96 (br 156 (br 144 (k 3 6 0x196d3cbd114ad23) (k 8 20 0xaf25ccf16a99216ab056d9f32caa561e4cd2d53248d9e29caf3358655a049799a48d53504bf3332f33503d5095a1c91b3d954096a1d0a71ba99cc8c4a0887256cf264ab4084ad0e5059e810eeb44ad0e67956452dc2175f2bc99a58ddba887ac8996697e2831f46d477113a569ba3c96a2649d23cce2886950451b7451282a29e4fa21d67336de4fc95a7eb3cbd4d506b2bd12f54cab4445e44dcc8a34d146668a6aa28cbfd28cd28e5a47cab4b48fb0cf24bd5348cab6eaa42d5454cd3791a2295a1749)) (k 8 13 0x49c45e93372aa9ba8a92cbc12287a58f29b94f97cac4469245d1b4cd0b5c50614a4ccbccd95899133495d8bd16481445ad57452f12992252331186559964bc97d65239595e264892dd2226ea2c45175dc842c77956a922b6b24855d615225d841a7f2f6144514a5ad2491aa8ad2ecb512289b8d0466a968991746d0b44c2a549a6a833341850502a321d134882d69aa0ccca9a228ba372717f37568a4952992acb730d7709)) (k 8 17 0x204489028d256dd2f58e6d85d942ad6184bd423caf4b32eda646c9ca8c996685f976992de42a9262b89025792213ebd29cbb2bd9a52897af4b32fcc70712bc81244db5e89cb358f1b2ecb730d52146bd2ac5359a52952bb2cccf2fcc32dd426ec641124cab69a6690b4a6728b951224a115a89ca46695a5b9baac9b70b45e36264cd65c246797e4c8a294648b6cc332d2f33c1965992b4b28d2f4897e28cbf2548d5a552c734d5b11))
(br 132
(br 141 (br 96 (k 7 15 0x50a427520cbb244509964187a258b245d7f485222a4a3276dd29e722ceacb1c1eb2ca756a1c554eabe9ba4c9224195a8119a6393a429225d88156ac49c96a28d134850b6eadc9ea8a9c8a2aa55d6169a33539b88bbb58872c4cdb2939536be4f6b22866a31ccb8589ea9ccb8bb2452cb198a26ac8aed557d214bb2d67aa5) (k 8 16 0x4fd392dc25c6d4c56eb5262254913daec445229c9762ec9158848a1c812dc4bac4a556856a5c544bb2deb22067a7b1b531649274e4bb2b56ac71762b4a52bc94a9a85a8ca6a237525464cf52163b745894a16248932a525d76294895689764898b24912b53927eacc856acb0a1a84911424aac45092ab50f66e94ab95db6c2ecc927d394b94d644a1484da2ecb51dc5d93eb1284c9988b909951a42bb040aa5925da62c73d8a6a7d4b4fd3944b345d84ca5c5f534895681b4a1a6b24af2ec895494a2bccb2ed9a294ad1134d5656ad3)) (br 137 (k 7 13 0x34cb52bc4ed1e0c399d372628f3349cf62bc8b97b2d64f4dbf8a3ccd171871f19327486eac115e1a64b95f334851f60dac608c1678aa95a48b04af6999aa313345d3d4ed45186339932d28e8bc85835715e619b65f946b711f9e95a8b8c133cd32c4a936e4e34e5311) (br 133 (k 5 10 0x5fadca332c304ad27b39639436499a6dc7c2c4cb36e62abc4517) (br 139 (k 7 17 0x2ecbf19a2fe662ad43938a9a4e99b3d462fca32c5431ed61244ab374a55db046499ead0b54b91609536d3d5ad6d7b5cd3354c3256a5697e55d0c9d9389095ab516b335199a0ee4b93ea9dbd8727639ccca1c9d76cb1295d9434c64eab95311) (br 83 (k 0 0 0x0) (br 153 (k 6 13 0x1512762f69aa933d52d47a69494f521bab04a6a76bab2c64ca0d36aa3591e98ce461549a6aca4a54da0a8f4313b535636095a2633b536731f) (k 8 20 0x1836354d3f17f608cf4b0ad63daca30b1d357b63a9651adc14c675acb728e9651d3bb1ce452d3b69a7e2c73b63d0c50d8e4b8dbe7d8b2a4c336e96242c131da7110bf52e82a8962156259764c53da58f74d29a5da97414d5731562ee9a11757a3d6ca591eabd4c3d91ea595b4deaf3b2829d95b52e9b7f29a9d94da4a7a5368290dd5821933b54d414a4a0ab4a9a7a62d551b6966dd346495a4f54b36e9b9d19236e9a94e4c4f69a94e24aaa9a534fa8691f7f276a9a525550da6dd5962ad3b54d4d4a490a7a2ecc9a08aba38bba6aa6c12021ec894c4dd94acaa9860aee9aa317e3c8af4392951962a5ab686505292eaada7698a864c5654d53bcfafc2bc6d28d82a0aa298b345c96a4ca625d97e33596db29a94cf67231ccf2964388331d7e90b04a90a321c43c85822ed7e6798edd2964a8cf31ca15fab46dac62327)))))))
(br 141 (k 8 20 0xb5485459898eb12a5393540f2bb2c4955a952c9058ced4d4e58e6d9929a9ab19048b2672a88c998a42d318a2e4b1a6a62ad94a4e5ba2c521658872aa418834c95aa3204b125c4895a41962af1219ca5641adcbb14656902245695292120562cb0872c55e2c56e5db1441851ae4a9276724b9395b8834f54e95b55822b53d2254d295313749e9392a29d6ea9a52ae4518a1ab4af286a32a50e12e51a1d273d9022a4795a54ac10ad438c6a6ac58e095a1d2154b1410e91aa4a52b58a53b5429e5629ca349e725d95ac169c4454a5a908a92b5924a4c92257a25c5c98a7b2245454ec94859a5a897c45254b53532583131254b4af48ac64f89e91966ae4999c85393ecd272a932d92335454e52d326624e531889312b56a1329dae2914f45396229d2e5099663b2429d0e518a366a7b3913d9c93956c45830b) (br 105 (br 150 (k 5 9 0x6494692c4d211528994b19156245551495396ac989976c123293a3a9cc0505) (k 8 20 0xc910d94a32a922698a46c115e54976628971564bc4c8731ca34bd831124a296c12b6228ca7b010992a5666589199e59c4482d0d2f32d8a66891ad2cb5a92b4dd2f28e95c8c2ae8f1328e41a571f2ecff0d521d279da6ea1a5632d4391c0583210a9524bb889fe868ad808a910e7f959524a980b0643450599965d98e578cb3056a54c052f909218ca3e86a0b3f23260a22808cb04da7e4499e48d669928e0297a0a8ea1ab51525aa0ac53344ae229a8a72d64697a3e2969921cd52971f7fb06433957c908c1486268e8bd2bc978c86082a95e995ac85195154d808a92b5015360b33)) (br 102 (k 6 11 0x6099298c2d290c985a631945c6a99292983134144bccb2a4a182a4647c9d92e95bfd238ca2e3555715f2589c8419297ca52189a722bcbb32ca30db97a4b138c9218ba6327) (br 79 (k 0 0 0x0) (br 144 (br 96 (k 7 20 0x14b4ad370bb93cec52caf4ed614cad254dc495a6e4e5619dd956b4cd591162d8f6a193965853b3e9695a772f26e96cd4578af618a129d9e2c49765c8cb8a7250ec61566798f2755cbb5f4b2ae2aba8ebb9716ed2e5618aa5aae9398f2b9b92b978a3d2c65c9e47110a29879324b69a5c7c1572728d332eca980c5c328a2c8ad25093b3c8871ecab659524cd868fbfcb186b52d3b4cd27a38abd2d3349e5713) (k 4 8 0x9fcbd530547482c6458c445895301)) (k 6 11 0x324b1a86304912a4bba594b95887535631112b88c7488a5b1927210e67b04ad2c6224b4c92d63b01)))))))))
  · exact (br 129
(br 95
(br 87 (k 8 17 0xa74ddbe6a9644b20d6256888b4e90a6e53b7ccd5ae025ccec8b23a90a76444a2c55219b921b393b93aac57d1da1a269388305d6311db398eb7831d9d6f49d3718e1bd399c93a6e31cb799ed64b2ac31e728e95a55d0c47511096cdc86ee14f012b480c750528a90c46cedf9da1c21d4356eeea9a7610ec7e1d3b0a5b7da750ccb43ddca7a789da8725454a1c76be262a094f1d4b67e25b3920cad4066f0b051957392ec6ea72ad609314dd294cd3b49c8ec2d135c90624339474bb58952ff) (br 102 (k 8 17 0x7fd2d514dd414b46aa7c6aa27634741b4432cd3e9daec4f82565dcc62b2f49d0b2631d4c9154fc4553e938a327e1731659156a9beb909f518e26f972a90a718c94a1c29d9e96a6f1542e56456aa29576c112a42d3e4150b2932126244c95322d29fc75252cd0b0db216a88ea1c931275309d28662ada7f0b6f8355432142d82c926e0c997aa6a7a769bcc5552ce4a0ee93b5452966df13ecb8e8d5031cbd9e55e7694d2d732772d4de4301) (br 127 (k 8 16 0x354c525c9d2ec7d21c474a5989aa14b315dac42b58aa90a32a44f946bb8a8bb8ea4e89ae4549765c9972913a5c8b39288365855966b71166e966ad121544aac08fa9954b242ecbc8daaac96829a92d4ae6224aaab24c59492952caa969125332349d5d64a6ab2499a4ead1925298abb8692b24a36b24ad43616153a591665a1655ce52910e4b10b9c996670b59cd8cad2ee2a52d2750537069508fa594759889ba5b312ce4a86b2498a4a9ba833907d434a11a59262aec5998a4ccc53e8d24dcc5d4ab642c1) (br 92 (k 8 18 0x4396ea2b7cbb31c80a724b5399899e9d12eb394e63ad454c4ad4b2ee9f2f5151d9c851a7c932acb7155274574cace4b94e60b3e622dccf4bd554e49f2ed454dc5dcc463c76531510e55abe5b99e63a53051572726e50a6257d874de5a82851cb4c72729d262a1a72b58e84de9ea2a3b390dfaa965566728e93f318ac2c16edf33e5237e6264c4c374958b797c55462629c9e58e5d90b24cb721c7f11d4ae16bdaae5196edf10b4ac6b4ed0e1c4a349b1ccf4e8ab156978ab5bd5ca314a4b9328594e51b1d8213b49eaea28fe56b3c9d8b685b1d5311) (k 8 17 0x13b50d932accb182374c19d93a65cbc5dd439db1c156a2a5a2ad0adf648993560225c63a15625552d4e9424ecab5d9463246496edf444a3284e65ac742dd524bc5b93ea9648abadc5b92c5b0a35b94e2dcbd824585bb0460963310df5482dd464b16c8b2ecab60ca4548b760c4429d565ba4f213e84ae5e9d956c1156b70ce5ba4e45a5c9d92b5bb7d0f131be44c5da6293c344acbb98c55825484f98aa9152b1284ab94663b062218aa9284bd99686a5656976c147652277251832925a608939965d9272f4ad8f1124a988c79ba7e95a5a9dc2c28a9edd45d6bf695056aa893a96c7602a5)))))
(br 90
(br 128 (br 144 (k 5 8 0x31289524a90cf32e6231ccb578a966d2c5b956245276a9766399b3712d989663559ac9) (k 8 19 0x1412732d4dc166c729c5c97a649aa51a4c6aa7e5e26357126c70856697252a9c97678b128c2be595c4a9a2a5a51a94af192e15b864a4c6a9c25d97a26d924aadc52c6f5396e4bb3e7626e9dd049ed14608c1b4a8b31131639aa65ce45a68a98cb6171b4cc33e76b5abf072b227a99d06ea4cf22c6b02a2899e6daf66975525996055dc38792e549266fa5553d4bd33b99314cc6aa92b0d56d2266b6dd54557431d624a99a9ed06be255671455c9372f2c46ab35926745273acd25e797343cd54650cf449925ca54a396c74505695fcc96a95a33d962948919e65cb65e28ccd4ec559359e9355188b66b3c9d9965dcbe0e17766a7ac186a92341aca76cf192969874fd7367cbe372714b506625295e5d4c72eccb33c98b263a15667d564f0d)) (br 144 (br 96 (k 8 20 0x524a14353d2f2c4acaa087913513626c6282a1a451258eb2a48e10f331624895668e287312bc62b84ff9c8ff386563855b4b29213291868cf265424e55b7d1472b5c251cad89a4e7fdcccb8895668ea0afe4f50d506e2506723855b690891a4792866244ce162a7aa4cb42449d13b489aa4dce42952489558ab35616dd0b8a46767fa6a97a72568a3a7295adf86142b7cbcdc244969e56b29a96c4e6225e9132e7fad73b5cd272771322648d061a3855ac9) (k 8 17 0xd52b45b9261966aa44cd67d6424d9a57d24658659aa56a459e790cb37d6e6e902668913359e89147316265d856a1ad52ecc57f98e4d91b1747137cd566aa4668cd4dd4218aa18293a9912266996638af4169a4ad1d244c5334bb31c31d77379888291eaf3fcd52ecc74b9bab11399ea0aa494b46e629684b96e82a6482964794dd2d62854a8c2a6c64ea36ad6e8793752d5d84dd2d38cc462de56d5253d25449b758e66b8459a86132e10cb7f916489c36d1ff616285351f2153932c99448d659a6c59b84cd1c2c5a485ba5e4c9aa65bfc11ab72651259a6c4c9966aa461a29a9cadcb5b2cdf26426485489c27fb1446ccb37d8a5345d37eda410a75f5378da5a4d0795ad133346a2649a592362e91b5f53758c9d5b8896f9944da5ea19968d89d46d6e6fc3662c9)) (br 112 (k 7 15 0x5854925f31292a19929c9766399b41145505494c60e2934397d5456a362ce9eb3e72979725d9074bd8edd1492a539478c5236cf3354625f1f49d1b44d8246d1d23a5d97aa15bcb44c5414b56d133555087fa3b555052a14e83b3dba5c9762e58e15685b749ca56b9608a346d072aa9aa6e991c451cc59b1504a942b7282ad8f8b72b6264c4952e4bb3362b05) (k 8 15 0x11d19a8113666a170510293c357110d7f897a5a918ea0a37446ec2388d541c7148cb4256c248c542462b055c883a2a82ae5533921615a4a996cf2ae2a254d528e3a8288d9be6ac4c67838dd5594a8d541e2666c741c73a49d1d3369226b0a4acb5934128411283adccb4889ba498a82ac446d1f27a2e6562f58548ae241e8e64cb68247d0b3fc7fa7650cc993c3672224a52e55915a4bca35cce4a0d262ac122647e0a2d31386a4e10d97da5414b496923138e9134bd05194a5a2682c3536415137f8711959a55428d32b0da4a0b353925e66899679ba2bd8f150cd658ab6f9472d05db2e2a51a3e89c157222a82a64cb37ca3508b4a8b1f44c6399644d92a0a0b0d2824c9bb1d5894b2966ea6f6325f5525f392172b0a699f1ba591b49e7a20d4654cff89cb4b1b0aa1a8e49cb7c4d929cc358331))))
(br 130
(br 102
(k 8 17 0x2a5665dc8459a632945494c4c5497229cc7c48671d48324571624e22e6ea106891a3292e6c20b6a599c911d4bb27c6896238996ae314959065db4497ab331a6a8c89913224694a546852421224fac4a92f4b922694a2a90a9c4c4c52a6429494a8ab1c1bc9f9893127c70a84b98aa5226ea4d448b27642bb97a644f8891e499489315da562bd634ac979febb688d11e5522d69facc9d2c4bb2629f9129964c944bd762bcc70ff8aaeda222a7fa1690abc1432f3fe2abb708ada9a27d0b98c84a4a826889f4ae6252c7c5da5725589311314fc550b5cb2c8fa8e5252590a6247d2114931531246434758892a1690a9ca914ebd31d92df)
(br 99
(k 8 18 0x434b364933214b52917b1124ad11926884349d33d6e6e897598df33d4ec9146bd3142646990a8a3147d9c992b11254bd6e53b4523311a24c9624b48ad16520ead12c662a50d69b99616331295155b92634616af09990a3e96a2a14d688e2a498a4ac844be430d4556e04ec854595a5a8acbd4612f214b4265a3156584e992a49524a9bb214b437553159c84c52b4eb7495434d13149ea9286aa622e104c4f32f4a6724bd3b4a68a548cf9684c53abaa5b2f24d5333e2a2b44c6728aa5b2b858b7264ad32e3eb9)
(br 111 (k 6 12 0x13951485285152a4263394a4a15752296857c4d521633190b1490a5231a244aa4293b2547c26d62558a8a456f214b6625152d4a4a293a96cc626c90a558992cb) (br 87 (k 7 13 0x24b112a42454719cbb176aad356e4a55a10ba8a445dc845b9772d928504b19dadd5315a932ae22d11251634d4e4b95b890ade22216b75195a54b142433724286d2dfe3fed6af8369157fcdea649521a78a195aa6c85294368e22ae1314ad2c496b4529131a3c863e2b4d125a68abb1f4352528e4bc861651d5327e66cb) (br 93 (br 101 (k 6 10 0x2dd6b57c90d1c4849d98a8a344bd2b62b2f1ec435c24ca5258a942b7379094a8689bb44509a2e18abfc4bd6b8a9feb9) (br 100 (k 6 10 0x1362627d2624ba444bb849b5bc844c498d35575bc4c2cdfe3fd6d3d82766e95bfeb29d93125d6e4d8a9275754b62725) (k 7 20 0x1392a41325e922b29733197a66a4a564ac2c765989bb2f90a5a26321a685b8977758c56cecb9a1a5226694a5ab7131538ee0a1549334d455315bcbe260ab8aa5ae11a45ba6cb98885452296cc44c64254bfd1392b4492a528692d889720b948c45259c8d14e552122368f2e11227094254bfe42c5))) (br 78 (k 6 14 0xb12e4ad1565b94acf19ebd3744adc255890c349b44c852647fa2725649665884ca26c92c5ba5c97aa9) (br 75 (k 6 12 0x7f9222448352b449d95688a72e111156a72b9374b12cc44c90d356e4ca722dcad26e4ac915a9cb14244835b8b7495114e58a6e925445392b59e2e596a3) (k 8 19 0xa699c837095b2104c4d190a1ae115198bfca55895acb1132965626ca541aaab722a29433c5596b92cc528ad68af47095a5e972dd1665694a6e97a254bd294cb2acad68b3c344b99685ba724c8f2e190b142428a94b2b1d490a2292a0d6e0f68aadc9b28d5a20d2b588a3adcab1c28994b2b4e49f0f289ab495a265152d88a721ec5b4ac9356ae59e11556a72b96e92f494b9294ff4e4dd20cab2c57a086a54a127d6e4855a54532ff067ab4a4a1a3cade4295890d25799ca5ae128a96a4a94c4d92146ff44cb962aa44454615252a26ad2627faf4b9678a5896d3d133fe8ebb85cce52142d6e3fceea362855ad641adcc523e90a164851fa195aa316e4d98a226b72b4bd2e5472f0a95b97b2568870a26b72659291))))))))
(br 110
(br 144
(br 103 (k 4 6 0xad64aa4c515a64966548b3324c52a5c2c7) (br 133 (k 5 10 0x2ccd131c55966519a26298e43cc4215156092a5898a6894758d2b3258ee11a25998f1d) (k 8 17 0x1762729cb34dc70a2657922abd3cec2b2bb26cdf29c26caf4ba4e53aae778f07094ebb26cb33545257695a3a2be72ab31e765712e2f98e4d9be5994e0ff13474af50c3b92e579bf3b55ddc5393625d56599374b53a6f98e6f1134ad821224688f559be4d94ec19d84e55e93b04a326daa598df1826faacb3648b3474af63a1c2bcd114e57b1e769325a9b815e75baa6ac109160b54b32ec384916095a6fb2444d4654889164a957b1556272226709d6ea42b0489a3a11e1faac8b579be2a5464d95ad52cc559be4d966c922270992c743d1c51ca9629929f14e5d87516392ced4d21e622b4bb344c518ab110a56b241bd8e5192c5894e571626298e631666888aaa4b363a1c9f70856b1c6493ebb8e8a728c5cc5718d41709363056264aee4f2f)))
(br 152 (k 8 18 0x2e50d02e53d0b57a4ca449eaaac588a3ab2a4b3911d64a1a508c5344c94967285063ce565214a54962286a743453992d1413a52ae56921428c8faa90a79888b2c448f216c2a691f9c84ec2e363464a2e4c76f9932d0a329c51ae5372bc29d46e15e8e1244ab5d8e1204990874de5e4ae9651ae58e156b90a35cb1caf25ebb68c54a9a169790a228b4cbc8751c9caaeaa5a5396290b2ad552d2bca938d31a42dc47516255b1a89b24bb2aa5de0539929515a4325712eed2a8c9445155392145797655b14b48b144d925daa3358693d3255928ca5a27252a67fa8f553165a1394acbd29d8e5d86f1ed46abcbc44d575312faa92f9cbfcaca56b1c2e2ac1) (br 136 (br 138 (k 6 16 0x13927cad6a4bb5fe9ea1ac72f296b1cac33e9eb1cb537052d0baaaff4f50c9f58e5e50e5a304cf14ec7958b32ac9f9b85ca724fcbd592ad76e108593ea35c8c756956599be5dc749ba36af) (br 96 (k 7 17 0x14663c9c5da568d936e12b24d841aec9b938709724d9069bcbd3d2c676276bb37c9b89913b585d9be4d94f3ba9a8e7b1aa0d63d9372f4ad1b709478985193663d1d3725e4e5788d8ad92a5aaf26cb329e768713b3850e9e94628ce19592b8984ea8d130b1bda26874ee4e0b268d6441a56995264aab12d214551d4c55d5c24ac912b5730b) (k 8 18 0x6399eb9344892b4992c45795a5da546512a56a4e9d95e67b54ceafacaacac6857af4a72b4b12eccf354f219ec55544f92f27d27aa95436b557217267b0a5e8943d1b5321722caf2bd4345553d5ea1ab8b145e57a638af628da950da4ad941b57267b5672176679426a9e4992aabea1a8eaca6ace6d249c95b0ab2d6452aca992e44f6ab3919ed5aea442f4d12bcbb9ca14898df2bc3865e4faecf2314a32bcdf4482a7555ea4489354d19c82958e0b2aea72bd5d99e2eca32bd8a6aa4451851af4af3ca84d1ac8a883218a047d2845798e5d9a2678499167512b0a1a8ca2eccf52850a8caf33daa790559646d28daa5e99e33d8e5da45732d15e96a4a2932f2eb2b25f274945ccb42bd27396384acb37090e52972c7679aa9d))) (br 112 (k 8 19 0x4bd831f25f1304dcf69e982bb23cb328c63978a34392faf92628d9e85c6c59d5729d0751a361733d9fea354d0b10695aad82578c1598a346caf256c15c85ca8caf688a92e497678a7a964d94b29f6b68e722f4a929e572f272b8cd55324c95c2d8e1464d91a1bd023193f2f2ad771505dcbe4e18eb18795d99e60cbc60977338a8c18f96333cc92ee370d1152c5a2324c525a3cae4856384fcbcab46cad5d95f1d) (br 104 (k 7 15 0x97c6d4742c85c943fe4b4524a89cf44491f5568a29489176eaa885db72a95a4da14ab92acc92f4af2eca29aa929b65a1532560d049692d8f852c960f4923e2bd5326cff92ce412ba79459ca82b19772f5ca1624aaf2accf7f8b1d052f4acbb89c5407a338c3151e455a45726790b26c4cae424545186722aa2aad2958e3fc35475488918aaac992c4c757864a5aab455771d) (k 8 15 0x146979bf1f2771b05c53b588c2d52ecc71c4cf3c82cb5565314756b46d48c744893221d5654c519532f3fd7a5d84ccbd8e152871ac7967c543a875ba836902916a856a568915e7f88d34aa45da56aad664a10f252e42acbd7fabe0abacaeaff92a5f1f12792c6e7215755c4caf42caaae2ff0a321dfe2ac872657297ce62a51c912ec92a669789d9772f93893a673b5784ca8ca72ccab156597fce61a21aff055ce4bb869fe85a6c7fa3eaf2e485cb44e5597fa1715a4b0495a3e7f9721525d98fbd15731c91deb04a891360e344b9763f98e30551acdd45498e5dd14839aa639be22725355832da0860d066a47c93c6c4ed367fc96724ed5d5144bcc12c64e7fce493a3e7fa8b49868314b948a5a6390b3912263d048daee3ac9))))))
(br 100
(br 102
(br 93 (k 7 20 0x1062fa9e9b9ec138834de5e46cc1264df3b04d9666f97e0c1c2a7da5414dcf61399b11cc71fc6f5048dcde777704e9ed8e1ecc141d4e3f8cc4c92a404de1eee63f12a4d92c4ad9b4dcf625866572776b57c929835318283d1c929828d98c4ca0e9f182ff) (k 8 18 0xa5a76af846a5f2147507a3a1c60bfd0b12a3393b4392fa393b51e0e589bc5365e4399b20e763fc928ea9ac851b24a98aa64e92250c2d82113252555524b4b4c82367bcd8b49ed06bea5aa5ced53091a58aeb592d5acf72f83a9c4ed0e66d8720c9953a4ca38fe1bd1b57d478390e216aa8f643b043dc1d4e9b20e10e8551c398fed528f0759a7c8397254890e1d731bc1b63690b0420e768da9707336c3ae6a5906995386f26485498c38de42c6c92a5246e3b0759b3c45841c2d5351cf63188da5a7b52e7646c16f373b4388728498a0eb920c3d86639906a72f4a94f8a9906a749849ae63d906a74db7c97a765cc6f6784aaaaa72e4a94c841a4c8d2549b274bd2650a13b3d8c620d26a72f4b92a5be254a92369da96a9a9c9da972f26e0ec7))
(br 111
(k 8 15 0xaaa5256455d2cb183c9492a5aadc2c494fab38b750c84508b72ad0a1e52f4e89d5885464a629e56717b2f2e2b1042d9525316d24ecef214892f2446b1695b94e96c84e65a4216d29b1dd0f31155486768f8851626d0c54851291b48316429cda52d506622752d83897962b72b4cb0b148a8aab196739fc744ba96182549236915c936ac8d97aa62a49d21a9aa4ac14b494d446093aa2a5b310db4914b9d957bb96b8fc856e5149d0da83a1aa920f2d4853f1323a9884aa5c6a98a1b4c3694cc7f31e5a4fd31a283a92b2d23b014e84fe8b2913f50d078ece53127522b9)
(br 96
(br 137 (k 7 17 0x15741d427d13ce10b69b12283a1c2b60e970a1166ea9a84d6165a3e92d989753852daa96917d5b682b0aaaa6a9250642d524375267358689b4ccb4aa2914864ab71291d5314b6aa086903314a4fb69156348e69796f5708a40a1a9128321928929f5294b46d4866aa70d24891b568a15489aa84835b83eda46d48491538e11f49155b3c3e85ba9c91869697f9422dd36bb) (br 112 (k 6 16 0x12f1b6d29bcd42acca1a8aa3691a42a6f6598c84b2a6b2d585550855d4754d642ad16950642c096957527aaaea14f2f5d66b0d) (br 127 (k 7 17 0x214d550c85291f425f655b5372854b4b49b956423aa53315542db7559642ad25e29339588d79f4a4a34d525f2d5f57307daca5e8f967372eaa4d04558b39ba8265166ad90c944bd219292d496625095b0b262afa4e272a0cbd4baaaea4e4a0cbd219292149dab0d) (br 147 (k 5 8 0x18e658df2f2ac63921678418dec79792147e8e485568712f929aaaa9425561a91) (k 8 20 0x4852d1699daa697a524e5219ba824865b250589f489b4a1aa0a5b6524b5512192a1aadace2c49ba5b21ca8b1487524343c9772134858a1a9ca4325554a1488ab9569b93b214351f5044de42a5a5e94a145890e908b4d2d6555e5f2525e5a55d48529a5a8335556624bc4956297d5cc7484639a492aaa50a444852f92b0a9a8794a696a0aab31bb9354b51f4a48da1696b570227697c950b14b4dd419dc8490a531fb6858adc571bcab2368fa1c4ef2e5dc86c62ea96a73252854942c92c848fa8211a9bc85714b5492f49d928bb4a54b5066a4b6ab31ac921242ab2630b4b41ee76af892afea785c6e9e9b)))))
(br 99 (k 8 20 0x26d27474989274c69a24a972cd311374d9d93bb58a767925476162a4bb10eb1428a92f4b12cca7122b92494d12e53b3d5f42ca614d9d9ec8713642a9b2f14eafa96cf2e84c54d9db06ad9ed6b42ccf33927384b938c6c92a92868a991a5e84f48a6c43a5c16c974da7486ac6620b69b2b290a5cafac49d8e896a6a98c6d1d23ea1a925989d98c845493b0d7084be368fcb52925a48c7572b7079488874e886c9ce1548852542ce634b5cca396e97cde429903f137bb8961fa567637abe4951d4b5835b841a559e11d60d6e2ba546f54ccf2e84ee3a86aa69399e95b38a933cd61ed3711d43525cdabe9bcec4de2cbb5ae5e49696244b92a563072424ed472372f26e4e4e4b4c844daaa90a763a4e572ad) (br 78 (k 6 11 0x2ac80a5ae125aff243131569b10d495075365e47535435594e52a89889a4ab732d1b1564fa5f079684d92f219b92541ebebb) (br 84 (k 8 18 0x21c2b4991070743a9c21d9e9705460e4bced0e4caac55aeca3a5e5d89710e4bacca72ee769b05698a6a9335869b6929b250dabad554b94899882baab3251b6925a44897a56af6aa9072dcd52b6d2bac96825248da5e929ab29a28d1355553152524a49533839aa50d05499686ad042856e56d15751ab29868a6adcbb2ac55a5c5691f8db3e431323e9b8b18f2a8ced1f49d474bd3752e425352f5242b6d2a8c948f9664d93ed5a08b0a4aa4c867225f1349d2547e521399fadc7127e458c5b49ec3e922991664d93ed58689cc95493145098a4fb565aff097a9cabaaa925341754d4a95b5589a3e8da8a5347551442db54990829ab74a95b29595495042b6d2a0c84755161a282a2c6d0b28b0d8087d4065ae1) (k 7 13 0x1372c498c4c89889d563aa2a82514b198959514b19292586a44315498ea62255412c61a41cb34c5455d4612c64a42ce4123074e4cb60d2f8ea369292546eb259d254bc4ed2f5b9564fc1c97c6e272d1329ca366589cbfd3bad8ff25c5f49ce126e9a19692d444de5e9d96e55d8c4ee6f1b10a3aa8a92df4a6a8f2d9887fa656721)))))))
(br 150
(br 85
(br 111 (k 5 9 0x4751f1e515139445725096690b54bd083b4a42c1) (br 93 (k 6 10 0x4c5492e4888b741e2692a3a284a990b144a47d89a8e93a3a44d1528dc22dd534755e41cc128d72d1) (br 96 (k 8 15 0x555391a2b0a4b590d1acb129ca52355733d28692afe65a0f4b1aa83a4b1323ea59399e92989f0c8390b344d53850e2472222c5ca5291c18e153eeaac92b555291aa83a4a9189e34709720d6b93aa0249c989a292ac283d6483a874b24a85a0f3d4891147d0b08588a5292a3e93a0f3d21683d2cdb7b0d55650624b5948a0241e7a2454f556276928e2822291acb12f0b33cd53a95f54d4742d0623e794e4929aa891aab948a02a3147418e19592948a0321) (br 84 (k 6 12 0x2dc8993f0711594a2290888a72b92952167966d5172e127288a0e8093b385135b8505154187d48a02b757b444a54a41d394ad729095e7fb14bd) (k 8 20 0x16e3ba0ea312a5288ab2d1141c258ea4fa8d725989ea3d13172a35e85ca8d8a679aa6d1c2262c5344d557c84a2942529c24797a629aa9090116e43a0f4b68d351a292c7d467911e6297a839aa23f2741d46679fc6599e2dca52f4cf70a028508aa8d722e5aa7f99e59a2c49507272b0a4a5ea8da24551141cbd10e65a8d7250d114e5c22bd3922a5cc45216a99e59a4442ca35c92b4044891e83abd3b6889f1d58a678b9172a348448b45aa9703fb2c42d9683abda232c49d96a37096e5999e0af65b45aa9d)))))
(br 75
(br 127 (k 5 8 0xe1214c5b0b0539060c858b250b99c8b330642d5) (br 133 (k 6 11 0x2a44ed2b4e53747d8eb9172e115f4fd7228dc2cb1674dd3f98a76245c2c1088a3e915c982a4a42d5) (br 103 (k 6 11 0x255153551b0f6498b6b70f247b1452d132d927226b72e492a94a748a6690b0444d825494e659135ba8c274a329dc229e4e8e8519ac3b528489ed72c7) (br 79 (k 4 7 0x8fa52a9ae4b70e12a6bec525288a42d5) (k 8 20 0x37cd131c709598ea8a8991d44cc644d2b56d8b11d689be243316398a6ad9c6398a6ae5d9f11ba0a4a909aa8ee3c6a98b07136959777f18a314b9b29ab374fe763851312280a5650576bfa7f3bc1adc5c86093a6f9aa62a3a4c58f6712241a0295cdd3f5b870adc60a95762e4df3054e7b1138da5616ec72bcdf23a89b1457a6a6f966d59da4c88a266a89dafeafa2a9fa3a8fa9679254a3176629bf135b83564e9ea267b2273b1ad2753)))))
(br 156
(k 0 0 0x0)
(br 65
(k 8 15 0x5b976d11765395ee119a489766796f011465b95e52b1231cbb2dc9b274afa48e144d3b2ecb726caf94885a8cb744b04579c2608b763976a911b33c368723ca8c91274df5e952384bd33cd52a4df32d6e1964fb84a92dc90b542956e4090ed11fe4fb155e21d3128ca72bd5f54c539373b22653a4e95a765299647916cf12b898875295e17676b72629dc2d82304a524e29676a9a8e7b085255a22bd8a65adc90bfd76a1)
(br 60
(k 8 16 0x41d8e4592218f11525014e9766fae4cf2a440572549c2cd107669965d8951c572d1222488e244a4aa4a4268b54345015189b5b9722e475404bb549015794ac10c722d46689262bc93709724a8e152b14a18cd17349314491c48594931708bb2dccf80a42474bb2f45262a5d215a22bc9d2f4a323ad137c54b3e2222c315154891e4d90ab710a870c5488daa5131aa9a2bd608555726295e60ca4152c1aac445495ed118267c85aaa1)
(br 55
(k 7 13 0x16e5db448902ca94b362912e10449c2b3669a26596f0116e528b72cc67a949d348c5c4869ac8722ec71585492dcb326cd14065244b04668c533576335212ed01609be19a62cc498c84295826693a5db44e1ac8b732cc537c49e56808eac10d2bba4848af4b71076697a8896e6aacc46ca566996bb37c2ee4e485fec1948c129c3559ab32dc9d37d12a1)
(br 50 (k 7 13 0x52652c1256892aa98912a4b846599e5d96e70c04245825b92a4e94e5db4437ce2124912e898b1cdf314d1889aa0ea809769aa74809769b29582b91214d5828a99a2f4c135430642889c2c5345124ad1d2ec1a58acaa2b31068b04a3889c355ac8305aa62a8b211bea5a0f3123a5db45011965bb86920491a58270d5470d2448a3a5db445e9830194931384679747116e6299e52b0428d831129288b5572a1) (br 45 (k 7 15 0xc724cb73149512b2450160a8c479165c9be19f47638439264a9feb928d6ea90e1aa9228e8cf2dcc180acc41d1137d722973b3fd665ba9c2a6767f96ebb048b55722a47f2457a2a5a228cb762996354d14e8d526ccb2147f926b33159a10a3a98a6a83fef665ca4d14c6aa912429da6285a0e88d1c6794e5ba6f2b405824ad0126d136f870ced4717aff1464aadd76a1) (br 40 (k 8 18 0x15558d1d183012ec31522b1a8e8ea025d8a7164a31528547c5da56c7c385ba16a32bca72249d52453ae4a3a5692912a9e18d11264eae4894a45d9a295a4a44aa75e114c525254a1497a4e9db1d1f4d736470a9524e1aa8a395a3a5da0248866abc9d0bb5c91e92912a928c8f5f1c24be8e51e56262b91a5292a522526034b10b47d2f41e8e44531484e12a5223fd76958bb524e1346033715558d1d4acbbb08c516915654d5314b2334d53147d428af8f8316c247eaa9115f1d404bb2428ea021fd76332164da028e9761fb98b711328d2f5b91c474d14050f6716f0719aacd1c5b82c4ad015ba8e8387ebe4c4e12634719d616c2b1a8e4a4e1aa98a98a450116e7fa8f2ba58c128a99a434712157966914052b16e7faee6ea1) (br 35 (br 80 (k 8 19 0x93d1cff54d5b16ecb2ec53d6327e5f1b25e4fa2c97a3f0b122908909478d16483d851f6289127d474752b6a8565b15a6c2c68bd234d52ca44a9ccc6d47e2a1ff291643193e891c2a942e1c32f0e2ed2ba39fe46d47979474fd2f85a77c319a8f91d42d1b47e5e404bb51a428984858a6aa2b8d1aa4858a592627fa576147c44e5254a170faf25ec7953b3a0e58d593fe8e33cbb3fe4e8f9210a6c84a3c6b145571ad545483d84448b259976949528547f0f9b1229994617649c4d2f28d6e2451d404bbb38cd474bb28e0e5645da8e8f5f099a4251a1c6722677c394e1968da86b1a4501b39754be8e4551383d2c3fd5e5e9be2bcbd2a4df4f8c14fd66498df5b97737) (k 6 13 0x11301599965797654b343e912c10dfaaaea888c13a9555249f2231d2ee2a9aae451d555ca4a90b5488902448cd5c895976a360b145b972659764e94ed1)) (br 155 (k 8 18 0x3fc689822ecbc6a9a25e982872b2939a294a029513b42cfe488d1a2a66cd18298c842ec7f9792a23f451fd33668939087c2565dced630875ca7644ab2b4d3c629a34549e2221ccd988d19089fb34b72ecd18085d9ec8532cc1708e10d168dbf9d9c31141d1f454ff1ff2794a3424caf32cea80a562a53e0fe93a8e7f9ec5ca0254a7cb75d8658f659d1c669be54a7d2b4043d9214f96ebb508cc182b94948931622a48c5525c2334bb98a0268a42176609bf2f174839826ab3460888d55496aa1c2cdfe98c85423d) (br 165 (k 8 15 0x51c51a9c97a77070c64489b215464aadca394e29d9e29d3e7f891263474ac9f5ba34a394e6793e7f89f5b854a79c2445294868e51d074f89f80831adcc751e561f0a353a0e174852556e4052b1529f0f898a0f4727d014ac5399e4f9fe27d6e0b468a428d4e8389118d6e16e9f4ad010f91122298a02b92aa92a635925680d244fa8e80ca51a3d1fe4a52147e8e28e5ba0eaf1fc85274df28ca94f9254850b27e023fd47958e14a49ea2283a63471529f19e7fa8f2b24285c047a33) (k 8 16 0x2ee269e92a51adc4a89ea395c5bd9c4fc1c8ea565db1c334a3a38bb1753d28d6e27e0e4acbb638f48093e16e4f9ec3dbfd53bdb1651d8f54eb62dc9f5d9838d91d858bb23f471276741c8ea8e456565db1c959965d94642e8e28ece304bb28e0ea1af9276ed7b62d5b16e4faed1b23b0b25665976519834f68eb38bb28d7b8392b2ed8f5fd792709f3daa77b24e99d6c5b9febb46c8ec2cb194759d5e1bf47dbade41f3e32c732eef61b96741d469991d4acbb63d7f364749f2024fb2cc1c6c8ec2cbb15eb4a665198e5d8b70585ba8e3b9b533176a350d7f0e33)))))))))))))
(br 85
(br 160
(br 93 (k 5 6 0x1154dd2b49d212264e6224e5318e94d3064250d3f4de2ad1) (br 96 (k 8 17 0x1254d50d44d2745470c8494aca98a1a9a93538643472ceaca7a899075534a2c91235565ae8a999f794a62a5c92535492a7ab6abb2159486a423aaba6aa25152e6c614688a4ab29aa89164b95671a12189a9e93b545cd968e2269eca459222b9566aa911273fe4a246f249cffb6ac2aa9c24a5074d50b49d115c8ff86ce493a263fd1392a6a47e1a889138a92720d753854990ab4898b92a2a5a9f1349e229ca6a988a5aa313496523fd49386432b) (br 111 (k 5 10 0x22ab944501484b12cc54431284a52b522255118aa42cb0f29f94a48962bd) (k 8 20 0x121083aa62bd3151890a6245b4a7a91235a23454a246021a288a452150848abca1295c256adcb3222405119c8d513168a8e2a70ae49f8f68392e4fc949255ae8a4fd079cabd220ee839e48894a6a89528da2af8a949384a12b42bda26a95b151ec9753642cb0b78a8cb4e42b5a31551af44c450b84ff2948994ad55bb3c95a02111175214368aaf2429592f131699ca56ff4056e202b77091538501445725990722651adcb36797aa9))))
(br 170
(k 7 13 0x32c549675d9be951224e96960a8b592233d15e2be722a685b44ad15ebd33e2a33cd54053a2e492a1ad52f4c5549be45495a529aa4a868aeca5258fa2a8d12545539988a37090d9da275324b651259d97295a3e89b55834b)
(br 175
(k 6 14 0x4ecff868aba9b472b49f899398aca437e762dd8757a27250e18aac6a7a4a1832938460a9b1167c915fc3f55e267fcac44cff516528aa4b1f1454ecff92a529a9298fa2b37)
(br 180 (k 8 17 0xcb2e42650748a02d12f490b1420d01aca7a47d3f405623fd354a642c110b9ca8e4893e80aa44868ed5aa648676df11568857c850762aec7096256a0249672aeaa222c28d8a5b9a26aabe422bc9f2b62a15ecb242d533d2227ea34b8b2a4a91044abd6f4fe8e928e19cac6832a658ab45cc05824e5471a25ea445ea7d01548273254a6769a885a73254d6624a51f52b04ad2cc98adc60af448676a2b54b96fd2d1d) (br 185 (k 6 11 0x1472b49f89a7f29226386872107f95ac1516529c9392ce428ac7ca2a272512547d15a9868997217f91f41e8e47e1737) (br 190 (k 7 13 0x2a29ca8b1124b0b272aec7c4ac5424b31455a26f9966ac848399e2be421ab3958d2b8a8b12f52133cd5429154fca5354b333d2210b3caa29fa8d2e162cb2b4d52dcb32f4cf4e888a5270adcb92cccf2f4c55486ac851345498a27252232b1214551ac4ca58225290a56c1355bf4b) (br 195 (k 7 14 0x22285d4424aabd6567328f33957515131a3a23212a6589aa19691575154846a9624c529a995785b046599e9d19e89a9e7f972a337cca14789a9ed53fcb10b9454d5316b2a3c2c92d4cf25952529288a53216344ad2960921579be4ed757515a95c551a4dd1f227214ad434b) (br 200 (k 7 14 0x42ca2a731147d290a4cecff4453560a6259c8490c54314cf41c83eacf227279235ab2a939ba9162c4b920ed12f49cb155e2f4b32dcd533d3a1069592270adcb92cccf2f4c554856a02a325656d5c809b48aa4446aca859ab2160844676495359894ac12e4bd172a7b2dbf4b) (br 80 (k 7 16 0x47d15254b11828a967210af8aaa2162cb454ad314d52cccf90868abd2216eaf4e890a1b4725286a2a91404ad1972b6096327d2b4055218265c852b6fd2c4a8ff4c4b34564258889ca44c5224f95b154ad1f068abc91989fe89c86979b) (br 70 (k 8 15 0x13115a809314a68b4b2537513764d825999f21163a5a565da3b1528abaa428af0c305312ce42a2859c850742eba8a9291966798b45223752528893b5d07d38582346626796721111b1ae295c5697b91966093a31576549be2cabaaba8aa64a912b88a02b91b960a2aa29526fca697af28aae87f9c2c14c4b390a2a080d753d94a6a92b057510b452a42652960916549be57c84b1a5656c5697a512540696b1a4e1c23866ec11a29bcc4b333e424a52b15750cdf90a1737ae86ad2e2b9b) (k 8 17 0x12b4951f4a5150c55d9bf21272949728aa7e45891215155788aa4a95a6492a03591fe70ce4b92a66aca582344cb33d3a25252b04cb2f4b96fd2c98aee4f89f7fa8e4ad1f4561651c94a6a5dca533d3f41e76d52767fac46096e5c97a514b96a98b0b1965e99e9fa5a3a27eb12b44ae2ab9344bd314cf1aa67a7442d5950cd59c931a395ab192980a56c124ab8ac69593e80aa4486762449d294b998b7c4f5252b5964e9524edbe5e976405252b5aa54d476898b37d2845b046086e4badc9d2bc5bd0c6a99e4ba8ca3a3ecb41c2e662304b92f676df24a9a957baaa28a95751e43cd272a8aba1c27fb04a3cc64229731484ff8acdf3679)))))))))))
(br 155 (br 70 (k 7 17 0xd53152242a4e98c450117270a0268aa45d676859fec125694d743fe964ac54385319d93e344d54adff2112f334a98f95b1765796ec10bb1366aa2cc4b390a1615345127bab052188870972af0cd4852997abe7faecb32dcad2a4df15e859be5bb0494b562a304bb23693a5290b3602a1) (br 65 (k 7 15 0x2c4a526c445314f7363d8c6a98a2c9521242a6a0e92974909529514e76b70e14c4a5304d55b8d11ad5e65a1c579be63a4c9f16e65c2cff1824b93b42c6a98a9f3fd5e49898c84909ab151c25eaa46a98ac15b8af6f84552137cbc57a76b73fd76a1) (br 60 (k 7 16 0x18254c7c525a25ca62948bb2f4a915ecd70c545d5824e907a88e18a8bb2f4a93568b111825d99b010c557976988d560a2b211726f9366a89b1cc630864d8f7771965dd4c4d8e6298f624ad1304c55da573b5b8631ec46d8f3b4384ad8f3b2dd261c29ca6a92a3e98b1caf454d518270a3e9aa6292b2cc585885adc31642bb7f8ff2dc458f6cb2ed3e97) (br 55 (k 6 10 0x12aa526c9dabe439264fa16e12764dc9cff166335212cd824b93a5b866c85270993065e4bd433059b151829099b1b5d8cd4edbea1) (br 50 (k 7 19 0x111405154848587b5b9164d99659b049d13e49b7c90a02cd22a9389f90aec1aa62a449d306229e880c2e72272a2c466299a569aa4e8f8d527a58b064a2ecdf306521fe872562a16e3d90f3b27c929aa57bfe4297) (br 45 (k 6 13 0x2e9721992a26d62b716e65a1c930b93856e49d7c5b9275308aae4e1639970b0c15b9215dbfc222d1484bd1aa62b044db7d6e2dcd53fcbd384cd5993b51c70adc5b8fe93bfd76a1) (k 8 16 0x65a1c314c12ecd188a3eb14847f90732c85d9d59439299e9314cd274d454c951f5885dcec9f176ff9093b27d0b4ada418d29639762a4b12eda2658b14d5674c529608958a85dcec9f3fe43411fe0b9495524e982d527656b1cd121660b2d0e46d3349d1f4d5293067a4e5695749d16ea94552b550cd68a925c8a920e4cb35c22a4a8887a2a449d25ec11c3151c32b49e2251497a961772f42d9b1598895b84df354c19a8c10cd7f8df3366270a571549c66c7e520df9da62b724c9f19a98cbc6a9634ae5e58eaeff19a585319aa8b479085cb54a9384bb2f48da4e94a42cd80a8442c8aa42ff579be0e6af27490b04a95b926335661dcb151c5892a3dadc3f95e93bfd7613b4a9319092158adc3d8c631e768718aa9a4c2b2a5a1c952c58e579aa6598b0b0d542cc55b9665dbfd2e51))))))) (k 8 16 0x28cad2bd1515e7f93f41d728aa1aa9293212c454a0290acc1471522abb1215657621ce151a44555638a91590a22a95b962d11223ca22bd04ba1d4b2555e519be2dc873fd0b11141cb997aeca337e2a4554d90b2c2f475a292a6a931385118a8952aa4f95b1524e95c450d12b01548a92ce42cf12b53575294bdd56263564e7f8576ab2f0a3ba94b2b14a28c9b2bdab278885d9295beab5d5a66213b44e52a4a944a522d586a6a4a465a9e564b9488af41d5448af69ad8ca7ab4bb8a83edd4455595e5223eb553590b046aa8a5154daa8c12be269397627755345618d8304af41d556327cbb8a8574cb55514b1aaa4f9771598a6a2bc518ce93c6c7123c2e50e93b2ca4b563a15ed532c5554f4c65e536761aab967c6c8da570b80824a3a54a2b494d642cd)))))))))
(br 111
(br 128
(br 147
(br 139 (k 6 12 0x32ca5354c10a95293358e622ec732748322ccd0f68760afc2e57eab08756cb95f91e499362e5565d9494ad5798b246a93b56d1319) (br 97 (k 7 17 0xc92ad3526ab513d2c56aa2a734113d9da529acb41fc609aa9292a52ab698d2d564e68252c285832f2565a2752d2a57f110a1b05696494b5a8f65fa624d5319bc84548ab2b49d2a5925296a5f8b52fca5aac344ed331eed225b3b58d5383c7497a8e14b526b76723d9d448a8ab2abcec94d6cb9cce0f19) (br 151 (k 6 12 0x4750d1294eed2c92aab510e06bc1a7687334b95f96b4b0c156e36928c124e232d1318dd043797e59d2956d1224c8d9ee7f19) (k 8 19 0x6497660a9c8f26ccb19a3994abf111a5a829683dd6e320cc8f14a60a9caf112529829ca4abf9d89db2519c78c117e4dcef0614e63b249dac6adafc44a0f19bba1c16d6a9b992378a55f99693286a5ab6b19369b8c132cae2e4c1294bf378506fe92d2c5b183634384c49b5a9425295acb22254ae45697252afc4d972c90b4d2d2d88a42c1a395b62d7b4852b17e9ea433bd38a5b2cbb324bf1625f90ec14842e4c92fd129894a4452d60d1f3629696b047b222a54c52b50c609aaa0a5a5052d83a3290cef1e13b596969bb04bb1365cb2488a4a8ca1abfc18bf325194851d19d69e0ea1a4a9c89cb2cbf3263250d3990ceeeeab05dcfeeaa1860962519aa4aaac2e51d2c556bf24e220cba58b95892a51aac64a4e0e304bb2fc7b3261b53))))
(br 141 (k 8 16 0x85a76cd2a4bb0a13c9129c8915c89da9ab745d2f6092f52d215d8a14ecaf6698f3719a9884dcbd965090b2dd5e2e4b72ec9ca7acb27ac19d92f15958a7a97cec97a76cd2ec8392e97b2c5c5265bb1e822853b2bcb72e4bb13b5ba5ec131e6e1075798f0b27e96b516a9793b24cb54845aa430b4bd9a5d96e42d5f2165aa42b714a5c99a5aa432f6085bc2d2f63cb45e5552856e5d94b25d4e4eccb4b46d1625d9ed8541d3f8e85a8c11d4b54b4852581248559ca92d9ea6c53942879884a8f32d2d5724bc3dceca11614ba4c2a5425a90a96a7c9690ac766b242e4b32ec9132e764ec9f2dcbb5792d1625c96a21c935789ba4d6665ceca6a5a5998e65cbc85a7d9b19) (br 139 (k 7 13 0x4e45a952608aaafd059ccec609aa91294354852d57e26d922d49182a6e354b9524bf29249cdc5a97f059ccc4a8a76b187917f633053798a7a9484fad44ed624f95259c14bf4de72cd19298852da53165c745fa0a9b955277af20c526aabf19a5fc1454702b1d7d3799d14496628e99a09b609933b4749db366e26ecd5f93b24450d0b45aa2cd828a8cee3321) (br 131 (k 7 16 0xaf2ec33676a3c15414dc172c310ecd9da6f191833118e4b8ab609728cc452914724ec6465294451d1674dc9be0d86a094e49d8c94a2249d5e7631d254669656d63105afa8e58eced5cec57e775719263d2e1612a5199b1da1cb45d91d465562bd2656464a8296c76173f276a5a5a9b94b4dea658c6696a659925d83d8ee59dcccd9bd873b27e3333) (br 133 (k 8 13 0xc3554bf13b4ba6260c95354bcb52832b17e5b59a61c64b88c166a8a98931648adadeabd153b4c6564ec60b52ccad3450da2a93a4f54b60cc6222249753632155b0a22a3da5318ecb4326764893b1559dadb394b59a276bf61cab25ab2a9f755ac96d0e3a2fc9da934161c58d9a8ea629dcb4669225cc665686cfcb893f9d95630d314ec9914d4ed5e61afc6097e51d6761aac66b269631c2c67e45aa2cd19a5595a5ba4498a762a59a25d965babc9d8b532662a6b0e0a14560abcc9182a6b0cbca76cd4c51d968aca5a15c6d9db3432cbf9dadaaf30e3321) (br 153 (k 5 10 0x465534749d9632cf3b276b32773f8c94b4152d286b3d3cb3cee42a2a1a4fcb34ee3b2f) (k 8 20 0x30ccb2fe5e2e4a5d14afa632b96c44b1a56acc644496695c750d50c2632da3a528cad68e95b1ed51304ada56a5d3ca594d8cd643069695d1482a56116c3aa30553697314765f2130619acebbb661b8ae12239a2c833390da98ee5b8c64c52b54d773d85fa2d531eccb56d2655a9e57cfc8894d19b3f8c91d446822cf2d03da9eee29ece4856f3f15f5baef9f06696e61c65114857e446bf572429faaf4b97cec8ca52a7896aa2a5cec30d824499b4f2cb319089dacec188a3a27698c85254468a485199c888cb5451a14f49ed6d864bc851d95a7f37)))))))
(br 130
(br 100 (br 137 (k 6 11 0x18b692d65b310a72fe6296b342d52d98d4454e6296ab3452764fa2e9796b25b3b45e633312fa8a8a6699d6147d315694f65b2904292f59532baa4b33382bfa74b5a884b99553cfd9b19) (br 102 (k 7 16 0x1c4896448f50cacc852924217f2147d134908919693855e417f214a5123edb4287234a5074951f44d84a4d5448d2d5393e137216189f252a75e8a75f9175acc4a4a7e968a4afc9726c45a7ca72a6422fc9726c9f2f4a723f5398a84839124ba46988c323c8b25cbf12f9d90b48eeea79f92f5651f12f30e7f3b116a8b83319081f56723d4e6197f3b4c67319) (k 8 16 0x21699d45452e227cbb4fcc72d48baac9d5e917ab89293abd9dce4b2aae9da3e4ed1fb491f5449daae9ba668fcfc8b3bc84123398ca624965e8593986892a933909d2ae9da92b524673318b93194a3e16a53cc52996897a17755451f4b4214b5a891696cc42ecb598d66424b498c850d262b1c2e9e47c96a4331a2a6c466bab491942d23a895198a524bd315455942d0d4a68a49498c2d0d50d374cd2f1075bd3f31e7698c8d299c91f4a65a52d3b09fd5d12ad8da4edba2dd6731e630b2629dcdd3313b48b02b6a62a28c721d371dd45d4cbc4c54f15eee6393b9bc8e42c3))) (br 136 (k 6 14 0x51459d499dabea38c730cc598a52093254bf5898a54b0c30d624c9529b978c30c74898b3151646314ab2dc9d26ca98bce462861b14a154cb42bdba9198e4a8c309161b75425293315) (br 88 (k 8 14 0x6696a5b9863353b63a4489aec58d1366a7c13291a8889a329f12548cfd9b3127e38ac2a6d1413a7d2769116b952777761923578af32c164a7bf8bae8561646d219d2f45cee259992f4a948cec2eaa8ac2c8cecb24fddd9a0fa339269fced330a4da5536689d619652bd814ed232314991cbc9d99632e4697a930b0bd52676a3ae22f5715261635649d4d4b9ba665c4a3d26472509d27c972cca36684e956cb2d4bb2dcdd4d97f1798ce498a8a4d8b523cab2544eccb33916cd19a9b29691a6e99abe724c53b27ea8916cd262c712f4dd3348e72c34884b916cd266af2d4dd2dc57b153e272a2b0d5a26cc32bd7721) (k 8 15 0x25f1312f89c34a7a772315a5da8e66cfc86a5f3918a9ea732d054b14bb32d5e2d462aa54510a5491248923b8971b4ab492ce4bb6191742d252c292dc450a9292d1d39668a931cc52929cb35332128e5dcc44da26083518914faf44ed2344d4e51afc9c9224fad44fabd9a043672914557b312dcbf26d136e858c9f2ed6a2f67290b0c5eabc448e2a089f90891505219cb345e9766e97f13548b8ac65db0ccb0b52bd0629cb352d214f851accb548b345997e4fd2166aa4275861233f27d9a17761266a2246cd2fc258ee2549db086ac38aaf54319))))
(br 134
(br 100 (k 8 17 0x1431b4ccce917466af39196abc841e495485562ad766394e17aa723c53a4c508b65e926bd8f6bf15acb17a8f91e6399747116b189a918f66aaac55c5d0f2724a8da6629b2f46d33908a71ec631bc932ac4992b531571793a6c2750e4869aaf894a32a951494b04548e65d8872552f42d1660c8542204b523c9f224515524592260a84ee48d071163d9372749893a7e85a0eab2fc9f2b4b56585a9573f2749fd14a5a66a9c9c4be728cd8e3ec32c290a828c8ab2fd452b4a0ab298a5eb52632165aca5144393721a4939274ad0f297936b58fc74a296a216c130e7e28b2f45d4b9982f56e5d986c158ca2ad33f28a5a9831ba085097ac12aeb2a924997a4896b459885ea3ec19484c69a4fddc53d1f55e8299ab298dac61aeb294744cc2c54949539864fc8e4313) (br 140 (k 6 13 0xaacfd151074cd5363444244af2fd6a1865f8dab550a221d4b5548b52fcbb30dba4e5ab27042d22cb2f4af2fd6a1865fad5426e9474e5aa88cc4355331d) (br 136 (k 7 15 0xb89774f4bd1f44d1d0c10bd355574b151274a9a5ab355242bf151a597e90c8e8e242dd48e5e28e5597e91b066327152152a4a3b231235593d14909274c51d9185db0521545bb1b28294a3aaaa3e8ba4e132bd12746d1748b15553546aaea62b05ba45d7f39) (k 8 16 0x30d75181919bb274fc6299660cab2277f56929566e219593912691f493d64ac95345a392f46d135d8a3a5ea0d6469224a0ca45a9566eaa5224ca3b2124f3917e51dba5dcc4a283eb522d4dd48c9c48b0d45a39235c54d2fcab569762428dd3c2955ab18892f5225dc4c15435314a5548a39a489b4d16820a9aad2fa5852d1c32d1aa98d2ad27a90a46466ec9c48553939274fd3d48646b6a826eb0c5fa462edbb139488926529216439868b95763041da64e59e662caa4c8cabb7642a2d1c2adba5fa82bb9890b16a55b0c6ecc44bd216ec9c42d3357afe72c1))))
(br 133
(br 144
(br 87 (k 7 16 0x4c5825a99a8928359464a92644794b4d9233994ea099c558c52856a5dca751d7f91a329115953c48cc68e830a761d475f96a5253f91925a086a99a549233b2ca8acc6333915751d9a5b99648d8a9f17e54932304c344e46ad09fa8f2358a5b1d) (br 142 (k 6 14 0x48c9dab226e92dd19615b9b29c972fd735052d9d85517cc326d5625b3b50e2ec9196a494991ae6991622fd2d6293311) (br 137 (k 6 13 0x4642b93f53c316e34b12eb9a973b2329945d6e5dcb745d7e29f7124b8d53b245f96a648a32fdba91ab43257f53d57a5a2e91a7c5ed6e247a76fdb753b0e48cdda7ade61eaf2b) (br 102 (k 6 13 0x13b9faa28dad4a727c2256a4697eb0a468ca4aa909da9c9b6393e619522a57ec90972363291992b10995398a58b0460a36277471332b3249a4ac83132c92467ea1) (k 8 18 0x6096c6f18265aad4b07364afe2ac6fd58c1546969ca8f490a160a64659b414e55a65923a8a595645b2506325199c93e055d94b531525b4b2450d2c65c8c639626ea2b19488b127c9143cc495925456e2a68574fd564ad4b1399e8ae88dc4ab5368a4ad2f5bcb716f5759f3e53448b74a4a72c14545265a9c9395369691d172a29b4755d6731cb8873258fec1d1716246a9156c94e54929a244b56ea2b59c08c94bd474e49197ea5d16ee4ad395c54d2ac55a9b45b69754b48894296b74ab8e75b2a34d0a5a6c731fcab3c8c65ccab47b0455cfe762ac51ee6dd2cea3aae9fd04316e29ca7f4b073a3ad69fc8e9e21c3b8ea4791651d0e9da9aa124c649629b27c2baae62c3)))))
(br 138 (k 7 13 0x23691a5ead24571256488a09bb1d244a499696cac4c8cd09559b0d55733114148d555b45557f495c8b92acb55a5555652f989222aa5aad2bf2acc148d333914f4c5ba9697e9c91d30ca4b752d95a3691c4413598af427d7a5fa859a48d5e17ecd1465797ebd2dcdd3562655c5b6193133539285225053148c5094e3a93598cac1d6633906f97a3691a7ca0a72aca457319) (br 159 (k 8 17 0xa78999b2b51c5ca773912b5ca7283a8650cc49da8a3ea624c63e55d1f66a463154920f3189b243756a328ea4284992347916b10aeab1235a922a120e2d57baca76a9618c32fccb2f55e131969319c9d44c55996aa25ab249caa2ba96a915c8990935f9775398618ea330c93b1af4c0abc244ee33a0e6392ecb18657aee6bec698c7c31863539af3d8bd9ed7e659861bcbf4994757cec5a94663cb424c8b28cafaf8575dd2f57668a730cb725c54932509d4bdad26715244932830972dd6abd95f25cb7abb24aaaea9189c654f2922c555504dd246621bb314c8cd3742d5862f8d29c8fa66ac430ccb5899a6ea444e67657a3ea4a5ab98c86f0fc4e69265a5b5f0af97f415a551baa36bfa733b1224b57223c5f15cbf61aac9892232ea2a4a65931d) (br 141 (k 7 11 0x282a727d9aa895952cbd33662c927210666ce582514a5a7b311234c58ea293ecd64cb448c833766248d2d27665a5b312774164c744c54f476465653d96883475bb111ba5b9923246eb1ccb4d85aa45391d49f5c8cb2f55e32c4c71acfa766d2726493eb52829da629126232d1f2f5223393b64b1d9b19) (br 162 (k 7 12 0x2ae46a0b04bf17ea919a98b249ea92aa8ab20e4697a82183314bd7f114d4b524683a231d28e958b926cc34746e98aada5692d05922252b524a1a565352ba3aaab929657d175c6c2a1b26625853d4c4a12e46297a65a7c5497355476232d) (br 165 (k 7 13 0x286ab15550d9a61b244ed63bcaaa61c64a499229b3b55633314bc8ca9b1f0bd5c55398aca8fa93230c598a8291a5e8c92318b31a4aa7110f2ccab22f4bf30e322aa5aaaf134ed49505395491150456581b8aa6a4ce42d5576198a66a7d7255c832929ace5823345ecc44c6333b149abc4d932d) (br 150 (k 8 16 0xcb2564193ecd13166986bd0792d4a79895918a5acc53e2d4d52c8a1ac3318e859d133369a83cc444ccd4f66361564eab929a6299a5aacb4120e3353d98a76ac92341d755663b3917e6597a62875083b1cb2a5254d515795a8e4c53e9c9138e9b4664da27d2a5e9542c93e9d5cc44334af30c5365697a7b130ce3acee32a092f48ca0c4c9ccee22a916941eb24d88fa5c7b41d23668aa8c6479bb195067652462d063a50450a823e9b4a0ab2a8ad4ab96b198986396a61b345c986bf0b95acf4b496b1398b24505112b33961861cacc917e97ce676256a3a94af293591725a54b3d28e64d9e625a43fce5576692f47d2b2ae5ab2626c1) (k 8 15 0xbf334305076697152466b05550cd9dc1d86c9066aca8fdc4bf6b4bd52592aacc42c4bf989532320e5551f504a6a0f6366935534579aa6195556d93752dab4ab69aa3e6b6aaa6b34a6aaabf4be765353d29b5d2b658e5e9ed549eb556598c649892e5754927aa4a3f6919aaca7b316494947c65a928fae4a4a3ec991a824c54950498d1d1f28eb5c8e331d0aacc52f4757e25f3b2aa6acc51d8c83c97e97cc64711))))))))
(br 136 (k 7 16 0x8c9174add491a2e98d549198e6e98365246c511d5649dc4ed25658359d3d5cca7d6d13ab88e976abced233f860ced236391351cb4316622774727d2396d2c9e8aba5a6ea0906277135645ccf4acd2ca396d1432ec651583ad95126f590f77359c9bac4619bc1228eb0ccbb9a1d4b9d8834981d6725da3b3b558ab52c26c834758628d56dda98a5962c1a2691296c1a26834741577b54d633991c9c93a6f15) (br 140 (br 84 (k 7 15 0xbb1674f6769f93d96899ac263cb6b2c31aaaf1865e9aab90b59d9234ed6399a961ed1727e5a4ec8727e369fb349d9335353f619334ee2e91c4c9b9365dd862b830c8f26ca79d96c6191d8352c834385b4dc8349864972619ab3b55864ad248a733b4cd3752e4727) (k 8 17 0x1136185ab0d7aa131c6395e2468316a3fa668da2a9f16a8aa4542cd00d641a859a8ea7ca75a9123351d5995627d86d5374348b62ad7a57861ad46aa5cab988911ab514c4fa26636a2a6196a9f1d46696a8aa4461a2e55946bb5084f97acd28d66b911e3e8b22454254581575394b67a25ac34c496c74d62a2954b461ac84aaac9f1ae962ac5c957512143fa672d438b923693ad461a2f2d898a70a14faf4c71364fb0d9ac926289a66a58915051d48e4e8d91324a6a90a5accc8e91d91c9c91c6ea24752309127cc764ccc4fc6c61cfd9a0b31277559e76c30cb9dabc59ae46198e65a471d06f2ae7652647270c32bcbd5aacb311173c8bd1b54925e4aca955ba8794766a648c35ab3672b1)) (br 88 (k 6 13 0xafae69bce58691b751725c0caaf9ca4eab065926c349c45ceecd9c90aa4b242761b4b565ce45ad25931d093a74cd293396493949d59558b52ac4d4b58dd445a98b398e94331) (br 100 (k 8 14 0x12349cbcaab252f2b3cf493a7ea88c32e49f24eab0c389a4b5f18689c8d4796d0429713565273765a28f2da0cd493a46a3a2e091275869552d3d2a69ec9c0f6a745c9f5eb364b39139546968999a24b3b30cab49c89c8d4745e5b312c207d24ccbbaa5a955653d33672574cd4e52d9886398b2d2449e956b5a0c7466d8332c9daac83938c126eaaa44a9ac91d359574fc8ece52d9e93b55c3792f332472725a60c6e264ed2317a54a7cc730d9b29) (k 8 18 0xc311d65aacbd19b1510e5592e8da469692345cb508749d3d92aaccd125aca7a5aa4666b0e7216a55d05178ab045292e29643c95565aa2a26e9f29461ad493a2a51aad73310a34f4354c538aa2409e4551865aa292d4de2a2359a15a53a27230c35698e5d97230d174d94edd25c4e67a359474e48343aad821394566e43946ab27266a272348ca46ea2a608668a3cf58360a272394a6410f598aa9625ac389a36919414dc2ed8d5c923a3cb6620bb51d3760923590c35d92227696b0d5348d1760c4c4b5374f92224582cd28e52a10953067212d51cb6afa8496a0c96a5c8bb7454e4e51aac49cb9a489f555494b5474e67a89c8c4f4cd93a2f37948ab45c66a266ea829fa6e55ca64aa9)))))))))
(br 102
(br 130
(br 138 (br 131 (k 7 14 0x1f4895eb0a9acc4611c426d7a911619ca322044092da497b39989315d922b9098cfd2f2a697ccc4fcd6324fcb994a844a5425caa42bcc74184659696d8cbd30c85abd3e2f522172ff57caf86597a7ca8c5cdb122c35db44509314cd354e55e2669cabd96e1) (k 8 18 0xc717a96aec2e58e1a3314a4ab86d3394e52a2ea15da644c98e2ecabcae7e999ec2665671073959763390e3fd4e344b98b8a731d1f13e488bf339764eaa3574b4344e1aa82f57e7b33c9395cfd3358e5ea30e22aac6af4af988bd2c2aab22811025ea7e9993285a5f31505722657148a5290952099abc652d2bdc21fe98c648ca5a57b851f390b2a8b02388b0a724acc3311044e6628c9c45dd05720974f8b233906282ff4ccabcbc975dc649997329508af18651a7d391377fa2ebb9081e53e49932b94ac5ca8c8313ea1132a531cc3146bd0a197a2e17241cdd177f9173fd7abb6884faaa9cabcc7142328ff8c92f45c20e6eff68aec5553957b0dc2cb)) (br 153 (k 8 15 0x1c317405234a480cbc48e6254aa26487d59ca6cc53b3fe02ac9019485ccc5512a497b262f0750ca4a76ac89595349565c213ed151cbb2466211e38cc4e16482c922688f263da4b4aa450ed2b8a62c980c94a395747e2e4b42d5465d8a33d9742ed4650d4f3dd34809c428e024ee3268a145198e5d93a999795e20298a14775953b2be7218b5751c64d3f33e8ec38bb2fcc5aba6eff29a67cac64c7e4a2eca6cbd1f28f2b29a97a8e9cc8d9721) (br 156 (k 7 15 0x2e662ac95270a8c83a16958891c5924055270c94658b957865cc53b63a7f230a32ed7254993174a44ee7eb1aae5d867cac4bc5d0b9295e17e58a9c4c6169ba5e91b1c9893b8c98abb0faaf4a5325e561494589527099e4c5326d98b5710b33cbfab8b51bcbf979fe8ba4c7fa8e52e5ea1a2f4927f730992253f55e16a1abd462bc988f64495e91ac462a4ae10c75895e4b97e5d8815ac059721) (br 159 (k 7 17 0x2868b51d630b0eac935399e63aaf2b56d3b0de41aec3d87b52d6237ac67f9c25dc7358d9e4acff58d26a315258d465395729d7628e7b48d8e9990cbc1fe97c0531b49c2a48a764952405315185398eabced4317ed7b0ea597733d2f2b4dc9ba5655e76ff47e432514b80a16aca5307) (br 162 (k 6 13 0xcf56ca4cc5615364289a8cb0ab2a8a82195c294a02344af4054948d4d5652990b2c161b893e5da8eb998ab2a495294a0307) (br 165 (k 7 14 0x68947254bc98a52708c72d6464064acb1311e602b8952a8a92a399268a4a544c989c1c2ecda918be4488550d3b4dd1f4ac719292d13180a8e4b6c61bd772f50cb683f98f2fb1a871f25e679b72b3fd4610e4f9fe91ac48fa6e98a46af31c4f9b67fa8c970c7979fe4baed9721) (k 8 16 0x23e8f63901345762ed012a55e11aacb4491224a94c50151c942ee62ac949a895224abb31d921773b48e0294c1c2cad23c9a21a291abd12246af4aca32ed42257312ed415c92b18f235260294b2cb197658d5753d3b4a58f2f23e4c62e2fd5e5d8b114947cff4ad625397e59a8c51cc333e56c710ba3a9e2fe869da6e7fabc2cd179da6ea1a56bb92825e166d88325e3e7fa2ea323e4ba769b9377fabc8b9febb12685b1c5897e5bd5f236586713c61d6267966875dc62c5c91a9e659239589d2d4c92cccfb1b1c51cf66787b2c65b2c6bf2c77351d5c5cd37ada62958519bcc30ce6d17cb3b1aee5f21)))))))
(br 133
(br 138 (k 8 18 0x2ab5148c971c4911229adb41aa811c57e37d8454899308f20fa59ce52b388599c512184751c57220e519265eaa49932d224dd2f25e9fd8c9fa475526e911472b50c648c94265d042fc795e95e1552d569465354ca2ecb132519aa9cabc1ec26b5502c2cb42649f5faf5721029ac749115e6193e48c652b50cc48ea5618e3e97acb28d07aa827e5e95a72a317e57a64aa94235b2c9fa6f078c85fa83652f48ca82cb2372d98897a6f1948cbf4ae4ae104cabcd5142cb8ca624664b21065906af196a315e51a9c652a4b930e32378a346c9f14a4c946af2a4c35098ed109897268cb4752fec62fc96cc4bd3467228e56c1) (br 141 (br 100 (k 7 18 0x4dd7745c5a937071664d8b3379263d8bd24c26c931ee5a5e87f0e2649b24c7bab8a14ecbd55e7e16c8caf4399363dcb46e35439936caafe9eb049e1d53b2f42baaf0745c99338931ed16a717c349264684f4d33b47c46a142fa4d665082851f31b543324c7b26572970672860e2190a4c92e45a7c2a5268f97a12c9baae1992e9b4ec5f3d83d92e59cb4690f6bd83889276b32c49d0f63eaf50ac7) (br 140 (k 8 17 0x3440cb9dac4a12a4da518995a8bd2bc4b9973b2cf1f14f2fb1a0c4b56abaa4a17499496aa5554138531d4931cd9955f57555525c689fab75548efe4bd3b50531b1a44aface4f6b270b2ac0b16989b32bd57aa96755ca741ec641d23bfa7c5365e91a4a55d219fa829ba5a2d4b90d54b8de428f633acc2c5aa42abc4bb2e770129619a469b85895e3393e7726f3d28cb94b870ad48e2bcb9288989b48941c589523d8ee51a7a5ca5cb616698ad55535525328b32e48fa5a2ce76b53786b26a7d356969079dd551f2aa42cc4f229a9fde49dac7552469fe2ca6a7f1f2aa6acc50739) (k 8 14 0x155578855998f01173314d480a722cdc31d089809c2609722a460a02b9468b94e4ca10146a8268ae4c14e4de31c60a34f224252d46972f5072d23a8fa629aa4260870b3280a24aad64a906a97a9127cc598a02b99690150535122a09a270c766ea10c2caafe3c92e4c952344bd98f015c862e553d5fcaaa7a5ca5e732301649f96cc572a09524b5c212a81384710b2b11aa791312cca39ca2451d6424daa4693eb92a602314892853140454c8d2d50642b5))) (br 156 (k 7 15 0xdb32c25e0e979aa60d2c98a32608c9204bd22cc3839973f0e12e5966a8cb50d0752cb6464bf3faae5aabc47c8fd2caad5c70cfd2e2e4e14056a45d7e68a8c5989d8c6af8eac92f60e2bd9651b1c1466598e97344b39a9aa9284d6329898a9927e9892ecb3556a4ed012a4b28c725e774b5fa824fcc752e464fc4cb1d9321) (br 159 (k 7 15 0x304b0aaea1a5e31d32c932cab8b54f5356596b196abd35356ac646a8af6094765c8c659834111a5f95559d370af4bace9bd844bd5cb4973436583fe3289a8e5e247014f4c52e4d1565414dce112bb0a6ea3cc582345590a2318a9528ea3d9b62ccaf31d7a31d8612eb320ca730d93191865c9a260993138394d4f42d52f55ca350b021fd6928ec23264319192b1a563255d3060ea1cc5ab2d) (k 8 17 0x8fc6445ca721d122f821d1768a268d2fd825294750e0e2431f41d2f2d24a2c292d1d3b8ca4650d2521480b04d51fc809c2b52268fa8c518a7a1c846a94725d37659464dca392ec3a276383dee5aaf0b52cd7325e32505921a307304d51014ad824ed59659372c701839aa970b6af92b4052ea396d5c4ac914063264a46344c90c52d54d2f66280a422fcbd709a2cb4bc50d2f5f92ea3143648649733b4752f8c91d809a30796b1c34489ab259a62a3928a348e5e13ea1244b918a5798ed115f4bf0292a7698a47011664293e58d314058ec9839632af47404c96084c5063a9731930498b25aa13238c9462a3e59a6292a86a31312cd23a38ea48a0264b5428c974057e9189764b06434b16a4968252cc764a4632cd541c51d01609aa83d2c70a4298a025c9012e6aea31c28e854c94a3809012a642af19683b1e5b45)))))
(br 127
(br 138 (k 8 17 0x13917e9f89165946838b55045d9972d197230a3408e2a0afe72b9052561265352f5423eca42648194ae5764a4b94948d488cf2646a99e92afe72c111d1291772f3066e5fa47611764fa476d508fa4aa4b2112e9197e16a594a92520b22c28b5bc9233882d52ab8d56da2d471b091226e8fb2c990b5c4e5ea350d0750b842a4bd2ec7b09f19c6f535765297a991074a5772f0bb65d042f576c148d4241c9f26ebb4bb447097268896d2d3f0d541e96b5887384993459763419414dc6194e5994652eff2f167254884cad4b92a4c329cb32fc59a5c16b534ca0e6aabc8fa8e721352d6c6ad9173744d23050906af6aa5e2be0e1219ba46af65d2c7b25ca34f8bd6045849150d5c93aae8f4b458e6e9392d97c1c5192e83a6f391a3251259383f91f27978a59fc9f83827e96c69534d541b1a844a54d505426b9bb2d7719) (br 144 (k 8 18 0x27ab534455d1f8ca9f35524285769a96a629015cd2350455d7693c652b47a3f2f29a3d8c59f96650672a3202b1ad69d85f97661a6b192d69a52c73276af2eeb64b455e6a5ac650117e7e26a61c652d2fcf64fd274dd1791b2ca2945a4864d2517b2a6a3e896a471347d8a53464a721468d2c4c94e4cb651547517e649295265b4580854a35a2c10c947d1d2fac6acaa2a9a474cb4923a8be74a4e44a09418fa2f8526e8ea9379508fa2c67a25ea1102bf4e4b5142609625852f534d225cbf2d67323266938a79fb260251c9f2c501325390a15794e2bca15a986389662be022d5522cd934d25664cb44fa73358cb542ee2e8fa0247d524189764467e6c45e5baf2cd1f61d73649012a4c95f91f45e6e17f13a093b4b4af13f25d76618975793f49f828f14d4fd765498625d5f8b1575467eb499f7929249a7657ace3325) (br 153 (k 6 12 0x12320f2925ea1cf5414d4b2a731d47c6497f25041d55355422cd125cd259220e51a5f1345d1d949177093b2dea5a76a7c8d29476032d) (br 156 (k 7 17 0x10716b232fd375045b53d47d675a92b15ea8ac73b1323ad255747eaa2db3b2ce406ab4947eea29b3b55c58d251f6ac642773f2776933e322a7194de0e8fc95354a434692b2a3f1d05964a5cced925aa86a58bb26e939139b54ccb2a77b25e6acec6ad2d2b8ca5227b2752e464ad238f870982bb256a38b8b94663b2d) (br 159 (k 7 15 0x4bd254b45a9734edaa52c8b0fecb196bb292a397949535532aaa6a93695464a4ed4b2a64be7695c941de5e92ac2aba6ecb07f2d4a355d2f50b02b0b565b1905d9973b54e322a7555754d4f535a58a6c6545474e14d56a0fe7b2b69daed4b30d921766592f9dc642bca92f6026099325475494a5432326a98264a934b96c1c16a51aae97a8581244bcd8632609c23868313) (br 162 (k 5 9 0x12352d1f4dd414d494a8264c75251296085dd25416492519695c7dc2496032d) (br 165 (k 7 14 0x23e93aaaa4b05232e4c941c4ecc3a691291854eaaa6ced3d8398f5242ee0e51d555d978c96a828d9654a94d525c2ecb52f4a35095264c1ccf96c6420e4b99ea138632a0a4f3519224ecb8ca4689ca4192a4c8ca396a5e27a4be5b0715593b2ca4aaa9eb563301) (k 8 17 0x13b22c23f6344d166591795a8c89a4658d432e501474c141d2365820dab194a52344e76af24a518a565894b052f898cb4a62e0a158479246c7192e4c14a5010c93050146aca97ac73b839074be3abb0cb4be0292925a09a29489e92e41923232aaa14d44064694c75251254a676ad92e6191d4a576c905d97a851bda3809932d11d80ad60e23a94b24b512570a532d203238b87097264cb51d4a63e1426d544835a47f172b511619c8b1b47f3d996c993d537121b4b5bfb546aa8c648a55359651d5c5d8cba685fd36762ec5dafc6f5ceb691cbc97a9aadb26c5b06bdae64de46a986310680abccd96297aec43b2ccf9dc1cbd89754ce15d847a0cbf65ae631b071765497a5797e6591369534cf9d97731acf95c963327))))))))
(br 143
(k 0 0 0x0)
(br 137
(k 8 18 0x11d068a84c15fc795daaa8e88eb44c1418571bd5f36c8ba669f5352f2901e52f4faeca9294c32bda25c9835111d25d7260cc41773b4be5a1872d9f827d765798667957556772d51e662764fb6ccf8d9534bd6325ebb93c64a9a76a3d2c4bc5d93f2d2771b49c891329114267ae63258d475491d5891d70ad469d8f57c574bd1727d764b92f62d5b52c4665ebb33c979382caa7214e6358f64db3c9727cbb8db242bd7f3264f23)
(br 138
(k 7 14 0x12912f2be8bcb54968a62252aca449baed8223a97cc4bb305722bdc2344e1a5a845d8bb2529c9a32d8baa62cdb6a5a5c4dd065086d93f71267552ee524e66a28cc72ec1c5224f976a127e3c9766397261b2c4cec693cb65f1923a9689f33e720bd339aa96cbd358c897adb1945d52284714c419e5f192bdc2b5)
(br 131
(br 141
(br 145 (k 8 20 0x324c14042ce3294a028e8b564845ccf64acc53b04c512eb90f6469aaa92d4b6474c911a3daca6aa3a5b1886749c8eb1c7e324599525b2d49a0ce93a9c234b959a5c4391ecf23294b1cd33b166348469ab3b47527bd85996c8be18c920f3e17254b24a52358e404d14c666a29015acb4a28ce37891514b55391e4b8914d8a725c8f6d9653251d678b299c974fa844589e4188b439452e4b5338b94b89720c9b6388c99c97294c54fb2c2cd622d53eb2965145539ecb62c5652785399ec932cb50b3c9d1e8326d8ebd16699b3e63a8a40545c79192c458ce51d4050e2d51916b9904a5adb5832f53eaf) (k 8 17 0x17b014c539139404da48a671909b80a333717a16d2753b241a592508c94e4b5b29aa2629298f7708f1ac87598cf9b0b5809c29ca4b65356769a8675553911ac9949294e45ab25554de3acf1275d67633e6e4cd394d4ab8a726d3725d8e0b6a723c9b4dd9e2af9b5cd373368d598b14e4735dcee324053547480833accc729c972aebbcd8c75163ab29ab3b11d63aae6790e51e0e5a7b08e4d6969b85dd16b1a9e1f1422465a7316aa30bb65a5c5565a92a6a94d5ebe9f070c754d4d54213e5da3b2913b949723cc043ccc53920e5a4b696474e14d51a4ed290d59d8e19aa526d27e93a52a31779da46322e6968b12cd77356769ac64e14756adb1962631d4cd355097a284bd2eb3b4dd922029ad556a23a2e4bd648c9608b968cc4a2a7a64ab28eca45ace65b17))
(br 153
(k 8 15 0x6294248c8c91ce4bb172c907b33caab0cd54f6764eea62447516b39324bb97975544912ab3932647194d494a9b310c32dab897aaf91ab2296af2d460b0cc92ee765449dcf45ace5295165f011865d92f30d5333e329bc94176b91aac9989526885dcbc6ad1c97b131707b45d1a678bfb36831bd865655152e5e6acec4397ab8837b0c43cbcd59d93b3562f630bd3468eac8d59dcc63251cba8c341b369792e6acec97c5d4553e521ab3b59464b0c9f5349fa932f2628cb3e4a2aab3c052917b491a25ca9252d933115551c5cb2652988c380cec98a9294d16472d)
(br 156 (k 8 17 0x277014d5314742e73b56d5317a6595f23534b9a92589466faa90a32d552549d9beea2a6a4aaf3b92c641532358d073719e19ca99da5e48ccf80a629a8a4c663ab50de2d67643a5c0c6a79dab64d866cf65464631cec3dd6c9b6389d96a5b1a4856192e4ed2f5db244f9274954b5489ddd4a6a2f55495358c84fae48c93f015a93b4dd234bc4ee3294a4a27d3b8baed4b186a3a5f3f1865da5e60a63276483db6d1727d2f2d) (br 159 (k 7 14 0x4ecc3324d12be97a8e55cafb1c7f25caf9d8379aa5eb6c4595e9bb0ec625e6ab6e97190d59d88ccee3aa1ca4465019d89db25455265e36e972514e5191612e12d7f6399625d7696ced4319651d4d373d82e7194d5254b5299daa6832b6459bd376182ec9730e76a49971912f8c98294a632d4ddb727) (br 162 (k 6 12 0x22e93893aaf015649398eabca676475494c517b191da1cb54b18e9492915594a458d2537f4764f23097aa72751c9f80a2eb5) (br 165 (k 7 16 0x34549163a38bd57d8321d596654997a6a1ab47988cf4be7719149324c735662356772302c5776d9ab3b33c33e77530e132eaa3a9925dcbc64c8e320bb9d99e91c667a246cb2bd574b6629a867c64973264a10e26cc737c8c63946cf565532aa96aca98a4a4c4cb31ca3a9cbe0327) (br 150 (k 8 16 0x31d570a9465464649b5785797668993478ea9e4669b6315bc18bb29b636dc9c80aa20fe236d251d3d51a4e63c6463b1e929765464f01b1cbc18268a8ec655c9b92e244a34f8856dd8d77171b66186497a529ec8eacadb30ef6325015a8afc649736ccf45eae66d3716c971226daec33ec67f12ed5e7caa93d55632556037b07f9b92f570c3809525c992b5938a912225ec9389731924b310f64b9025c95252b458e55cc72d48ca4a42a4e1b8fe8712c6357cec97880a14c79d8b95454918e93b24d18e8c70a964c9e53430b5a7a3a689011d51d12e61b24a1a9a50e9298dec50e5264a62910851c60264ad64e12f93a86a6a9f014ec4ed925ccc44064eafb02a7b0f293458f23) (br 145 (br 142 (k 5 8 0x17301324d1276adabaa9a6e97c645a54ec1b3349) (k 7 20 0x555375740a1ba9326a9833baaaa6a8a9ea1ca57f534609c2a8cf42c5518c943492aaa4acb314d45097214dbaaa33b4bd378ca7a9aa62c926e524b4aa33b32e7a50d3d136add24cb1833b948af22ca9b2e6301)) (k 8 16 0x48a3a57977294d5312a698c0405bcda9cf64d829c9d3d9379b6380cea721f365b61863b873b0871fccf252c79ddec92a3a98d8d0626cc356f0e07b20d4f3b202c7b985498e9b19c54b0e6e252beae6136259dc671fe6f3b2e641cbd76c91511bc5721cdb9d8c9b18cb36ea69702bd5161ced534be029aa62b5129a4a6eab86dcdd31a98cb167a4d6e5e4bee6196abd35494dd53196b9cbec606731d864b8974ddb629d0f63155b1ab6abeaca4ab29d1ad5d8cf32cc71866396caaa93ab58cbbcd9555fd1d58cacaeee62866f7532231c975a99630d2f5dd4431d065391e16c7f5ed0e2582da1cbb31abe7719)))))))))
(br 141
(br 90
(k 8 19 0x1234b49792d2ae4bced1d6793e4ec5725e476109392ecfa0a324be5a8e93e3251991dd42f59e31c732bd265893f390a725cbb2ccde23459cbd264f88967939464c99d832b24795e63a850a19188d4759e4993e464c94ed1d4297420e5e4fad619f2f428bd284af2728ca1646166939bc9721442c8c42b3e76670bd2864648e76232bd1dca127285679c4166cf498ee2cacf4bd23508cf10290cbeae24c49a5c77166cf9d840a4c91a7d5ed512e478ce978c4a3c8b31c9315d271729791b2c708a95e539465596793e8ea8c5d451ce4d532eaa90951484b9ad69da86afaab3991a6f17)
(br 100
(br 106 (k 5 10 0x1230875392f3b13429e766955c85276979729310a9f) (br 96 (k 5 10 0x4b4f4b650916a726c9712d5393626c875e90a1955550b3c9dad6af8c64de2ebb) (br 66 (k 5 10 0x9f25d3b26d1708727aae3dacc4f48d59ac4bd31c2349b27d665092ecf) (k 8 20 0xbd67a7a5ca554512a4feaa551d41a4a12e4891470a484ea32a8a32a7b1233dcb44aaf4a1ba8d45e942968afa569a22aca534eb9d0a14b4bd4a88ab292323ceb8908f4a85ea54422289dd54348a385115751a8353a875a2d84918bb9d92631d7b250f691a2e29d264b8a9254a72f4b92843da5d9e25d3e1523c93a599732d595572f58e4bd3b45d7649137ab9164b92f29e23e4f2357e5a29c9f2cc4eb1cbb5e8a72827325c4792ecf0f68baee765308f1673b2d89dc9455194d218f251144e994755e865509744186d25ac748646b584192ea748c9b2ce7625cc7678c725445e4a4551458976651d51e67081235661369323d2d54853936999cc612a46d5e9765889529a679954271))))
(br 140 (k 7 14 0x5054d0bb2a4b131d4a449554f67e4b4a1a688d59cbc978a34852da6a52db172599429697acf0bd5cc63a42cb356da10a6adcccb2978f93c8c2ea9a3292d5352a2f648a67559c8b32aeaf2f4bb17a5d19e4a5454d528b30f66daecb13895765859ddc8d4bcb14285c9b4b8ac457d5d33485ab3b) (br 145 (k 7 17 0x1212cc42abcc71aac10a749d5e2bd2d285665e98f29065135750d4a5355422bcc72f652591814b5219494235471214cb3051a6915e639e42f4b124d8e6d9364f95e4b9274ece2608c74ecaf304f223cc146942a918f4ddaa3a82bcb636b54c1bd891cf9179998eb92fa21d4d4dc679266395e65a5eaa25e8231e5a49c5898e5ca5cca4b4cb20cde26f5521496dd525354f339) (br 150 (k 6 12 0x4bc50b3cdb4ed7911a60946b91663395ea594660942a94e4ad99e609e446a0c94a3a4a5399dabe57d3e252c12e59e97) (br 155 (br 70 (k 4 6 0x284c117252982d52bc85) (k 6 20 0x45d3b2bc2e4a52793a035afa3a999b6b9294b12bdaa908d244952a10a9509c4578b92252150b048513b5d9574ed393059e6395e791395d9365798e83)) (k 5 12 0x12a624ae91448a54816a99625546b9176578678f6d55c9e4528610a43cae4af6aca46aa24a9)))))))
(br 150 (k 7 13 0x1474eca58a9326c658e8a07b64a52bb4ce772f1333465e0bb479464fd972fb18cb25d332be77190bed6d4b97a4a5f59627e67cbea6b88cb9da5327183230c72ec4595b3d9366d89f5da8e5e14a9f8b991cbc91d85971d) (br 144 (k 8 13 0x4942159e49e7694cbc319872b0596aae265a76b50d59786acbd824ee4a2532f998c14962e51493d949dc944fa664ba56d5a5b2430a8597899d5c536c69fcecaf9288f5e4a16585994242cbccb4f56a27657a2f4d4f5ab1922e9792745d474a44ed295dcbcaf60cdc9f94262d5b93a6612ebba7a8ecfc3267e8b17e58c9d331394098358abdaa2bcc730c46a3250ac45518658922d527649c978bad59622caf27254c9c99a4e234b157b558323) (k 8 17 0x16313abc90eb1a4abf286b993b5ce4a6ab242d67232e87231514289d9972f9e92f5189fac633cbc97dd44fccf9797432ca51265ea3aa95525e9e8e2b55d4850bf25cb5aaa7acb9c8919491425cb2cafba8cfaba735531616327542bf1e444ac6b52bc43ac4c9a4ae36d6a84f6d2a8a94616768ba5c9da8f3f33e4a25c17aca96b2365a82a3ce6bb1903da84af28ee656d3b2ca91a3ca3978b525d2316a91cbd9615ed5246cb28e8615f192fc58b264b1d)))))))))))
(br 138
(br 99
(br 134 (k 5 10 0x48461ce45fca4994c44e66261c640ea94b74a092f91a0c972fd19aa8275ba5fcbd6b30d76e1) (br 130 (k 8 18 0x2568f92b41e224cd550d135a524e49d564d14a53faa8fb2b29323a78a7c4519b6976b92b2222ad54a322b441cada7c4488a336d5c979555a2c31395ca421c4b0a4622116ad2e4912a53f544af68d145794a6e8cb28b2f09da488a5e90232d6b391ad2f672910992de5e658919cd54bb5ca42374a505ea752d95a6e83a3eb9888b920c83a44bb5c5a331030ae5a966579564a92229115283aa833d5c4fc9dabb028fcbd2d11696c44cb9588ca624eae44a972b51baa99c94b5dc9b25f2b5ad3326e99d7d5330d76e1) (k 8 17 0x29631abcc36893552c5ecbd1d708c36092f5cb7430ca9419ba9c977190e197a96b50a32556e971724c952a49a2505315142551925cb57097226525989a3554884b5c355bf8aaa465aa3296a9a9bb84c31c2a4d14afad62fccb97cc65656498c84aca5460952264c12b2a2982595cafc609525ca5e72484d1568bf4e428cbf5c96ae148490b463b0b12f52dba4b88e91d2b54b2566e970b3ae4ad484d18ec8c564c3aa9379595a0ad43d9ca3565218eb74a48a9aa8ce21ca54c6565155a294b9374e18eafe1711)))
(br 96
(br 127
(br 93 (k 6 14 0xc3234cb29494ac6152a14a47d4953161a7270cb44a4d150894a82b1a865e1968d49e43370af2150d70a5c506424b62651aac4c4a94350a5784c9ecaf28d96bf) (br 86 (k 7 17 0x5e4b92a45095e6597a434812f6ab290a9a0dc45c9522bd334fe53611baa5aaa33caba0d64032a2c9b57b74ab2151a3d8d228d9609b9ecd2cf146cba09874917a61ce4524b92a5614e529a592989a5ed1186558cf5a97e5854d4bd39918cf49e6f21) (br 156 (k 8 17 0x52d7b5ac5ac2c9fa432317b3312e5187f21d2128d5e25edd48cbf2d6679b25a859965597e5ad8c5c9a228c7b6e8b95adfc25ed1146bd6ea5a918b95585c9e45d4856a9117e25caf1fca36e9565a8dd2acb54884c4dd2d44a92aa8b55ca4a525352f5ba6885592e2e4f34b4852f28d222108728d2f6ea829b8dd96a462e50d5a8a35f8bc578814d4bd518a321d234bcbf9996a9085e9a2dd2acb5488f428c874bdba3765a2d646147410ccc35597e4b1722bca72cc4de96874bdba52d2121c4387790abd562bd335f867d2c87484bf4b9649b87921d2f3361992e378f6a36e8979189b4cc2e6963792ea31472f0cb86a6e91c856a55ca34b4a5a16af32d7e67) (br 177 (k 5 10 0x999a292a6e97d054b264e1112ac93232ca15c9a25e4995664291) (br 170 (k 8 18 0x598ee5391edd3325ea523c932a117a349327d30a22caf28e9240ae497b4438532504d15c897cdd231732d9497115694af6b2910b9246522f6b2a8929375892e559a08c35069268dfc4a4795093292949574ca3e9495c9a224655a5b29252991a2b917ab8d65221315665ad65254da5899937a5ca4a5cc422d6461d2455ad741db95711655b751f25e659bca492f94d2f362f259a9b29545492f259a9b41bf92f688842cca71ddba26542264fa524815c9a226468ae4919572917b59488bc284bd32d734b65224a86ca551506f22f6b261599574315c8a0b74cba49a23d00ede4b321dba4a5491e49950929284993e8815c94138496ca5226892c244e15c897d453266450af541ac8552e5c1a49641e49950a4a328993e8815c9a22e4992835924696ca52267) (k 6 18 0x121098a1a6e9e4875fc98a476b584e1546964c52548d2d899465852590de4374ab2d662a8a42990a5a16a9ac32d98a8a92aa25864359161345259ba464ba5b29))))))
(br 133 (k 8 14 0x131344a091391a6e96a4a16a46cc4c32497f54d112cde42234b989c291a4292a64a8a42a2a4b591564b9495a97e222e14fd1330dba107a5cc51746d3f4bebe0a32d6968ba7f3130c98b865a2acb5262dd113bccb498a3696a43b916a96ea41bb315e6bb5916a991119695e68ae5236325e4fd1b2372f48e829b9a214ec390ab457abe5aa6e5f8bd3568aac92d0db5a95697cdc19ccb28d5ebf9887d082988e25ec95795b5610b254ae5c22ad2361ce429c972dd379f8a497add14e5ba2eabcb5472b) (br 136 (k 5 10 0x15e61cb52914b374a1cb5b65158667c9d1714b508e12ecc3147276ecbca989749cbb6da5f37) (k 8 20 0x52d494848dd041c261d0552a8932a492794d5425f29164a9525176e8ab45d7e0af285bb2954549aa8e1524c308dabb6d2f50d3346e82bb24657a9e61867c4c6dabd4f1565396ac3a08a2c8cab2d4bf52e42ad091957413ca429893228293aaaa1a7eab45d2394a449897f390a36ea6e4dc0bb9fa96ab8990f5f1576b1492a4b913389ca5429ba5a55a72cf0b55ea922d4ab658912ee5a9cb6c49d3321e26c3a0816dba99b0d77354b1aaa93a369289196a7299d06b24dc89ac6aa9552b56393a4a49d3f94a729b8b730e6741a98a0e3571565514a45b84e932b96d986bb1c25798696ce66a0dd8d976db2668714f2365a70a8e2e13f49d4b21aad2ee82a14e4556625caa256a7270ad45e94249f1e505554a53996b753797c1d2b))))
(br 93 (br 134 (k 6 16 0x41c917f8a52347b939b661c64dd0979fe4ba4ecb8c95622ecb5f82d32f4cd2745cf22c92f8ca36bd274bf6e889add86e109f2ad1770a728c9196192f2ad172bd7ea9) (br 127 (k 8 19 0x6d2747950af4a50a15ea4415a7f26d1a57882cdd174f94ab9232a7849d334b9891a56c844dd425ca4a0ce5b9ac4d66e93a5e795652128e32232aca84b945e0ae125e27d279092a10a4792a48adc9f2f44aa642a65e44e6aaf9e63212f5366ea1378284cb97a6e25513a9a7e93c650616954d42b72068227e93c65374b85a57fabadc5496325a6645ed24a6fe5cc1c508a1556ae4c5295ecbc1325793f5312cb99b96383a2ecb82847abcbd55b44465275c9429495a9089928c93a4aa57089f1163d91b2705ca7c73ab95e5e4e5294862ebf1075097a2855a4bc93c655f5554b10750cdc83a9a2f55797aa7052ada22b572c3) (br 131 (k 8 16 0xc312f4158711082a5f1161a853114229a93a856a6ec64529564a94e2f8ce56ae499061c65395491d266222633912d4f8fe6916c5851d4e6623e9dc45e0a1f5ba1fc9f55c4572db2529783ed7c9faac7b36c6d93f2f8991318c7b36ce64e54926496aca4ca463a0e6db93882a7c971ec99222b5aad2f5c90527d135786da664de5e89b7499a0c465379795f464dd89a84b18b998a265ae67052ad8613255ae496a931d8bb4415e8eb45115b83f97b2f4fa2ecb) (k 8 17 0x4b44cb1254c45a25f996e12be6d956b92943456e52d3788b0c5949f1574ca5a28d574cc915089f54b84245c345132b96894a2156305ac64a94a54288a5ab726655ca7afae641a3c9b96e53ab5865f85ca8b630bf4fa8b571dc688d170a8ab765cbc13256b6c446623ba5ad11324fb2d7209927cb74ce62d14d84dd215162296b443462242a5adb1424693a5cb2dc20b970b2d4b1701dd861ddb75f5dd832928cd356e13f5b8ee53aaed115ac32fe5f13)))) (k 8 15 0x32ca8922d530c6a99632cc34a97e978cb51bfc65987072f23890248a9305099a1a83a84b96185e986a1264679724cd54caada2cd73391aa5e9869f1ba22d9e5792e917f84cb54db2fc33d425c9329f245554ae261428d9528320e8da1a914ae4f190af30cbf35465a66c632d0b266aa17eff2bd059ca564ad39449071c51b32c8519667a652232d2f55539096a371d2452b6a9392452b58d9661c2c4fa96978f251a730713329339659224f99e61c1573311fe65a5648a4e8996e6d97e678d5374bf15ec319e4dec227c918c91d4be62ff13e30ccf569230d057ead954ac8b1dd8667c154211f435196abfcbf0ee9ba4e5bb0d532116e9788b42dba0b331255192e45ad1b6054246d2646ca3abc1c8396e2dcb655bfd9e2ab074c49789aa8d3349d1b2be0e46e16dd5e89995f072dd86e1))))
(br 141
(br 93
(br 131 (br 139 (k 5 9 0x1014e45c9a254a529ccb480ad45892d8e8b19d972c9252dd) (br 109 (k 6 11 0x469532d252dd464b51596093254a022d4a38c89f94a94566829c95225a9ccee32869198084fa5c7920d1994a441e5294e5a24b6031d0a0ad48d96a76146772ee7f29d42b9) (br 79 (k 5 10 0xaf11a62848a265487d925a94544eae1724894a5f58d134bd7c8e9726498b6b) (k 7 20 0x232af47469d371dc4e31cc52b8831f9cf11d735ac58aca8e8dd464c72d7362bee6a5d9dc72d2a296aa5ebc5ac9cd9d2e18f6741e9c59c9b649ba8c967a5e7ca2a97972322bc6ea5e9f8f119b3a9e2c513b9965a5cfc96a028ecdd6f3b1926ea6e375294048ea26c913b80ad56f771963258e52cb128e623054a253751065293767564a38e894a62c108d4896ac9316275f)))) (k 8 20 0x46470a6a8e8a5284a9384c12825097ac9272dd554b7aceabc66764d4465554fd060de9637cef06b718e465c24c4e1488c152a3b6b13966c339894a464c970a3a384a1374c114265b24de464e1284c5374c131854a72dd55519324f72f0bd64a7c23a50c85baaca724ca32465214756adb2ae5092a4e5ba5aaab17192608b5464a1325966889692f25d5970972c9304c73d89894ab51ec9716a968a525e32cb0854b52e8cb440c670a5d36c904297ac94d95e52b056e4b5191c24d972c912ed14f9452a448676a0a3a50442c75215097b370a35c957949529c8c13c88d418a53052f2d0b99d9c3196d84c52150b6cd12f42153d988b38ea4e70972c90cb2e592b58bc04658c74b52ea5a822ba4b51d4292adb32d424ed278c8a1a629cb74992a470c661b11152445354bd692a5baaa89fa596a1825eced9313))
(br 79
(k 0 0 0x0)
(br 90
(br 96 (k 8 19 0x5c9c291099489c237537215fc48d2d62973392b44b4e19895ac92424caa245e72169b8a446597ac90a59ba9133e7665ce6624e64e485411b652e173908d5ba46832b55e58c995554b0d44c8b93243444e5b3148aaa3a90d2c5136495a2bcb99c9c3074ac59992658fe1fcc923cb307f4db2ccf22c4db1c4d9629728e622c4c933d3b1dcbd2a91733cbe2423c8d69b28ce631c5eb3ca393852cb2a2d64995292f1aa7928d721393197293c8d5f564356173b2dd5f01) (k 8 16 0x13125b1d11ea595a4b63acf0cf93a3a0c68f20cb3709722dd214dcbc479964bcee33858e3d211e4938a7a7cbd5f31879484951f8cb5548f4c4962bc9b294e12b89353d1d384a52e4de4b4bd67c8c4e5c2649721265797a42b854580858c047998a6a404b72e442a733d1732f152792565a20331192e12be420dd90a149715fb2a7696ce63b0b14147602968e124e8ec042451eaac652a4b4499964da5706384a919f013593913d4ed261ad9f272a4f24ed6b57c80a5a24d2a15cf3232630bb386794a5797293c6496cc501a590149c9d9971d06b19d261f96eaf295630713964952162914e4c9406622453b33e4e4063a0b78ca4285a46b11265e96f015794b0d))
(br 87
(k 8 16 0x94ad631b7415296add063389d926b74a52231b1f192324aa965dd63231c2555398c88926521464a9554ad91c34474ad91c441625e8ce6590e56a0e47012468e95a245018cc2c6d89d9a29712e12f65356763c96246b6c509074d0a1808975695d16d3f9cc2c4396e50c1e6e5948d05ca5c8d48afe2d2afd153b809379cc2d132aa80a7285c1e5a107552423c91254ab43c89ca0c8d588d59088d53d2731d0e066a8891486ee972ef3712e9bd3db7010916d9394050e4e5019b94e63c2c2354143870a1e96435624e4b185c1e4648c9cca52d2529cadc9c8514c743a9690ce6766da465049c9124cced2348c35bac1)
(br 99
(br 128 (k 8 14 0x12753d1d18256cdc5baae2dd2659e5aa5d7c555674c4b388926306b724ebeb9ddcab896d9d5f5cdb35dc9b9bc2c2e5212c6627092d8e8e12c45e1274f477a6254a7a6f2738499c77360a95e9a25694e2548558c9c98a6d1d09554962e141c8c538855e93a4bc54d045e9264e84daa4a796c8e4e1654a8ea42aa454cb49d2f4b37085993a53cb63a0f65bcb4615cb242ca92ce4b1cb5c20bd5493a596732333e4f19) (br 134 (k 7 19 0x2f40fb2158865932b170c745893290ab4a9060de5692a6235513254a4e5289dae29170a3add1c258849a6d71273615644da4b2149c34b85312be48c694da4e24dc23f242609344853698a4e28aa97096e76485414c454a4eca4c4a5abe49b8527ab867ce5274c4e15e8c1535214e46093a5e94554b85278fb242f455565a8ac467ce433e72c993a62529c319) (br 136 (k 5 13 0x262ab9391d4ad2771d3849b3664dedc70a3b9b9ba5c4dd5f4bc8c98aaa56a3add26270a7319) (br 133 (k 7 17 0x2b555474304c54b97254afe8eaaa4ece19ccb48eaaa5692d66d2f232421674b4f52f14f212c6622433b2152d8e892a5aa9274bd7083dcb572c9151708c95465a384b93268a9aa6217f58d5251b853190aaa569218eb7412d185219d93a53b24d12a4bd4d90e5284aa44a95c8c9485c22e4aacc67319) (br 103 (k 5 13 0xdd2342e592a89c298a728ea333d2338311d64a33591314653996a4b4b232a3) (k 8 20 0x8caf51d32c64a3215260e6c96f0d379e8cdae641a6eb71069b86c272ee3312c3f2329695c529726f4a89c953192832da5854c651d325633b2324e4c92e637a6e41a5496a8b3d12ea0a6e54a8ab19da4c94a3b6b19241ab2465622752d2a44b91d64a335960c8cd9c33739544a9294b98ca624c65b4b23aa313964ca98cac56f5f05d64906aa8a2ca5515683caf52d596728e8a795c3f1bc9e63c29c7749ddd670b964aaa8e8fd5f12c4894a8e9c25725a6f4a89697a7925696294a29971d272aa99254c656323))))))
(br 128 (k 7 13 0x589155d484a5a7a90b3cd136cb311a658a91e529528894e66225c755c86594f3b4be4f2d14b1e52f678972948b6d9665164226c4be8ab2ae494a9467a5f2796a8414ed54953624a9b4389b29e9e36c4bb2c53d3d4a2cca71aaa5a5d7225ecf1223f92ecb93c8c2f4a132cca11a4e9973b544bd4b64a4f58352d2f53d0a2848553ca76a93b14296adccf32c9da9e8a28aa722c9714e9b32e4ec9) (br 149 (k 0 0 0x0) (br 134 (k 7 14 0x876ea0e93a2ea31ba4ba9ccb079225ba495329148c51646548899aaa9a0d5436e269d87949d21384892a646ad12f4699e9e86ad74a127a26e96bd32e62282cf1422852eb789a4e5153533ccb495c2125515373b196e119f1390b243b92e30a22598548fe6592c6133d92244c5444bd27665b26623764f39) (k 8 16 0x32c70c8c8d1c293b742c662a893d70a4ec9067891aed8e8236d1720c58db6972d25cced239885cab2913a8accc4a9aa8a58f29ecc5276496549cb9506732d0aaa725ecf46ab6e46554834e65a28dba49c6ad9d932906e97341286c63a9a2568e1648e12e6729a8d5215251795644b907692e45c9d65b6312d4bce452cb1929c2c9988c93752d0911d65a9184cadc50a9ccb6485bced1f32d239ccc451b86430b0975b9461232d2b4c9679b7131aa173314f68a2629e9315bd2f41cb45396eddb1afe48cdd56896a5e7311)))))))))
(br 144
(br 96
(br 128
(br 150 (k 6 12 0xa6b2a85923254d4b506f59592aecb5619233b12931cbb61d149da46af0972364a328ea9a8c92bd7952529a285364ab2a8ac933cd26252948bfc95a16a1949a6a4731) (br 145 (k 7 12 0xa7adabbaf6af52c5b55e348fad49233f31c57a6663b0cb5a8eb394e9b935998b3ccd7b4b94d15f6ba583ea1aaf6a4919fcec4f53f51c34d267216224586b5292d5a18b68d3494e53597c9c30c9da4686b5a5e29b49266a5cedaa4ed279a897a9ac75ecad95b5753d9cc9ecb31) (k 8 16 0x131245ab0b11a6abfc6595e1e6e29db0ccf2169593b50e4eab25e99a2e25d4b2ae4e292971965dd2c93aadfe354b52929d9974b2ad8618e55d3727149998d5a5bfc93a169998e5db0f3629b255d4d50ab2ed974b214a112f5ae976518e3fcbba588e4bd5f2212e99bfc9998ec32cb27c389da7aa1aaeb2c9499a4ed512eb525e98a7699894b0e56858d57fd2efa22f2714265a7699a16c312e5d897a5bfee6c9129a59332ec6599e5adab4b7f84b9965d946ffb990b4fd3349d5ebf01a99e851dc6aa5ea17f899a8586495292af3593861aec97d2c30eaea1c9e762acabad65b98668bfd5f37)))
(br 133 (br 99 (k 7 12 0x5bc9755d4b2643752d48ccb48cc4a0a466e96a2d52216b2d1534148e56296bf296b55067216c691664ec7c852d592e10b491a8924b0d2b592918a3a9264a56a71229b07346a7a88ab4b76e86ea6cb12b56ac314b448ea6292256833911a5a349196931918752b57eaf) (k 8 16 0x2ff4ec3a9c50a777715d5718630cdb3397e2a5395385f99c4d96655a1c525c2899fea7a58ab14ea3d2eae8ba2c13970c457347ed644d6e5042b932a4b5246a7ac92829d9ff6329688ab4a0ce52bab939272a6996e11694f6aea6c4cb491aff9fa5c44cff32ce11c369558ff384cb5a91132d7e3fd3122697a7e8316f7f9c2a3aaf2b2d244a465a4452d2a4b4a22a4952e14c5baa328e28f4b20c48a5c62ce44694e4bab56a52cb721c972d45b92e5a9d42de9643a0d5616b4c4a3a5d1d770a3a5a9c15ac39febbd2d3fb5996975f8a395a9caee4bdbca3cfe462936f2a55d52c98a7a929a24b1565928e5b92e53a0cb78abd6696428894ba465aaf)) (br 136 (k 6 14 0x51d6b4ec6ac4cb1a720f29498abb24539938a3a97279d9392463e4ee26dd0a2d1cdb2de96a1a722b5399d94b4ee5ebf1632ee2697d0418ab2a8b2728b4b31e8e293455955b23) (br 137 (k 7 14 0x15e0c955d1cdbab93f4ce3eb5b7447caf18c5ae3e87a39874b1aa619476e993291929485bd854d12f6b55e973b157a2ad658cb4aecc95264a5a8a49934b2a5ab411479f9472b55e5364f2312e435764ed294d54d27628e8f57a597529ac529ab54d464a92d5192b197725a0855dc492a9a61ac2bb16ecbb0f2b142928a0c94a13eb265a171b09ab3f2be46ff) (br 139 (k 5 9 0x9dc945d85dcc6762af315857347e672d2c6c9ab64e667372929ba9f23) (br 134 (br 145 (k 7 15 0x58543070a62a2a3c32e4ea5a679728b3f4a69a5257332e5e32b3b4c545b0a86276a7a8b614bd4348d1c4885970949a28ca384af628915a8a4d16caad0ff4c69a9789729b27292c7a2aea5fd6b50c9392ecb5cd495a893cec98d25aac9) (k 8 15 0x276ff49c4c98623e99ce6772f534a694d5aaea24ea1d364a25d276a861ced6d3854528a5366270cbc2af2f9d9c2a3a633325e43c9c5268a29d6a6abfe96c9157536967f94b949279d85ae767fa9a94d2e3eab1290854eccb9792f99b869627218c79568c55da534b7f887252ff57afc2b74758e92a5939b99b628eab1eeae35652525632969cac648d5e5e18f4b55d3f2c77328aa88a4b54b5496faa5c9e764a53b0aba6d4b9d922495c32f9988324f391aac91279ca5e91252979c3698fb74ab992a588d5d963635399f94ba389dbfc5db0c92a8a525ba62b865e2daff386661654fd233b5dc61db4559ba62b84a5d163f41)) (k 6 10 0x12b5c49151c49e7629b45314b5d9696ab0adb6af2584c528f311e696b52969992f2b6c6297594bd299ca8f372572d04d4a6962ccb730c7f9985aa8aad4c499c964ec9)))))))
(br 128 (k 7 12 0x2169925e99a46c92969199696a449792625f65524ad32d43918ad2d59f271235a97e9ba8628e5a0915ac8d971d05aa8696cc6161055890b5ab2cad919265babca4aae9682db246f20d192d56e9295ac3) (br 130 (k 8 18 0x52c834dc5f55c7b25d3347d231925a9a223e1f50a28d272f0a7649764e9ba62963251239daaf3948997311766e96a688b12ecdd344a992892ac4dd2d4a99c89d2568f9ec68cc4b313a46966dd5b83cc7c850d242aa491272b123e4bd25d5ad2c9568a9176d11a2dd88b0cb5b0655d9e3253912da5b0ecf10a3ba22dd2cc3365fcaeae7b97896997632634b1ba67cae8e2157355c2665e619a52d24e7e374b31ec5fb372b9d8b31eccf4ae6e12d518cf4b4c52cd6e4c9972f9985a96259cbc325474ad6f4d2641ed524c98a6196658c9459c44cb8f84c67299534ab92696a8c28cc56ea62a69672532e1628ea6d253b4b51132e46e108332cad9d8b3a383a9a248cc4b385a6e9991115a85b2e46af) (k 8 19 0x25eb109faaeb1cecad1c333a088fadc61ab696c916a97192bf04897662cbdc22dc4d1a4a2d249347d92dd15aa58c928dbb270a4a873b2bd5a15ab165c8caba964b82656e5397e5ab24c52c662048b75524b98a5f96658c942cd925aa46990672d8dea5a725f92ea3162cb70923131649bb250892cd316496a325bab719224b4951559224916ea46ad618b52b52315256afd5f0b0a49272f162cb919baa0891a833916a4ba5acb85c741764ca54852d65e5192f4cd6e2d59632e4625c2d532aba9a51a4a65b84b1ab248abcc28992dccb5356a9acc4918b9cec875356e92b0e17190ad2fa3cac4e12a64648e828f92310a92a75ba27aa0a96a2a924bc8c48a3a5698add162599ba7095ebf85a6f11))))
(br 128 (k 8 16 0x32d5b26c25a4b54e96ad90d295315d85b1bcc920c252cb52afd272f08b1326490694a4e5e57119126bf9798c8ca5a6497e324832b6bf979ec64a728ea5a43622a088929632870a5a1e1a3da828ea320f7194765a55d196491d5ad1c5495a5c96a4bd39496328e91950e2286b3c4dd4125f2d839394961a888c92d48f8cb0c4b6b64d87b22c9b1172f52cb18382f56a4e9532f4c85ec1d0d568bd0c34d91658c1d822c4968bd5acbd9632c56e7a65865ad48397963079c951056cbd36a59652b596831bca5962972961269d65afe221492f4932bd6b5b18b458ac45dec3b52c969827b32e8723) (br 136 (k 7 17 0x50ca32c72f52c58a5ea5c8c548912e65abf8c3b1a3a256724ec9dcbd4b5d89da972d46c64b383c93a60a6f3b5dcbd98353276cfac856ac77314e56a0c9b2ee5ea587b54cbb51b74254b160c6f54ca33d926971855347b9d92615aa282aab54529552488eb5525ea597f4712a5fdc42c4e14ea8b1d91ac6244894e45793a51b05ba0b14a4bd48d445d97aa92ab398cc352b) (br 149 (k 0 0 0x0) (br 140 (k 8 16 0x589233b51c549319ccbc4e65ea32725a9c2cb0b12e44999eb52a44ca4a54d552224cc3bf8122b5545273b08523e7645ab6c3b184194a4b9ba5cd442e4e14998667adeb58e8a9296b52c59225f5157429c774188e2da6ec35d89da477567ccf17325c3f1bc939d89da5646a999f672ea328b1324a9aaaca5acbc4999e4ba8c56ccb91cf67216762d2b3b0b99dcf4cf28c56d49b9cbc2553d9d9595454d2f65f6352e5b07) (k 8 17 0x68ce4a9304bb0f29ca7e1064d976954bea260b242ed929ecdc378ae6ea5ca28c12a6aa64a724e45467657aa52b230c94985553d505933b3d931344a52e59e2e49d937add649dcf456ee6d7cbd86555314e4b9172c917268a546492b4b1929ccbe472d2725492f28c8b52d821629ece4c1544bb52d921929ccee5a4bc9417a4bcb1a4b04134939daae5ea44e14a4136bd2b50e6798649da59213960992709263868f555f85d8ea48b85314e4c925e2532f9d986c16e86496b2f10e5aaa33b18256b0e9651c2a4872d4c36096270b24a6a87511933115183996192c15469b2991c34918709a32337424b39276764292f564b1a4b24264855246b22dc2b5272948b5215932d83c74569626e92ea596b1f)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, false), (132, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0x8000420000000000000000000000000000, 0x10080000000000000000000000000000) ∧
    ClosedState 114 238 (0x420200000000000000000000000000, 0x8050080000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 97
(br 96
(br 136
(br 88 (k 7 16 0x28e6dd54102a4a12adaacad854f4376aac2c7c2aeab230816ea9280dd5210bd656924867a80a9b451793c86fda5122ad4d0f232a8a4eaf4bae16b21a559516920aaab2f48d27553250ca468652364a1f67a851092a69aa5) (br 109 (k 7 16 0x1071ed0e8b24eb589b2cc8722e0eab93c5e94216c4f5495c43a0e5f10e4d81bd0e3d9363c964475689d1f49b5e8d52345116c7954966672ec22a9d3557226c8354976599fc21d224591a50abcbd9768f) (br 144 (k 7 11 0x52451542595455687d4267a2eaa2a1d296894d4a5756ea149e8a4a7b45569ba5516d21542a091a2ad834a54d5693728691ce494d25ba282a2a1c3e93aab4a5a31508e708452b48d276b24b44e9bf594494b42d4d2d7434b6d22ad9551446b86921e48d2acb354c94689669e8b3275ba4b56551542d5) (br 158 (k 6 12 0x294b92ccaf2a423cae83aac92a5a94885d3d7b91a5687129bd88e56509b2a72918cc92ab2b1a12411525592d4a52b48d0e4f2724b525a794b63cb3c2cbb4de8a11d4fb19e42ae3e95945536465d) (br 165 (k 8 17 0x2bc6f09c5795241b1c1bc8e7f19c9b98e5388d298a726c6f338a719d6342efe1fc8b19c9b29eae22c6fa189b0beab6f9e45595e508ce1fd4e4d8672ac572bcd61714323aaea38ad374b90de41a84ae3398e2854e2511a5293a5593626d4e332026e8622aca7ca4e1a48ab3854d369296897a4106b2b8a719cc73791f4968e4f18e60e4ea3a86a0a7217a559c2799192755d7731ca79597463cb655a1624a95ddd8f60d0bbf94763d8342cb3dfcce22c432bc4f59cc70af558d65328e67b59234ac91c9ca759e86172a9244bd2ac95a85be87) (k 8 18 0x85cb5395ad2349d290bd448bd4a48e9c9c214a53dd433abc8341f065d54915c95ddf3e58d7b5ad4342ece4dc93d0d0b22a29eea31d072b4385d9375321c439576324a9ca5b0b2ea15cac2e14abd18c95ca4ab53d393848597520e5687128bdc2c3b12c8fa12ab26ca196cbb198bb50d154e49ca52d10c468a7259534928ca8a94abd1298ab1a7ea13492089cb7d2b257431c36316d0b216a3a1c9e3365dc9c93c5422b7552463a0d0f2b2172d2e88d29ea525a94a4e2a4ab95a1cd759))))))
(br 87
(br 83 (k 5 7 0x41896671fc8708f419664b52350c2c418b6318febb) (br 71 (k 7 17 0x4548b7953450a1d6348490a2654d6360c9aaa691dde4e2c6bda2727a39214546e12566cfd53547b1c9d130a743438b14f51321e0eab2c699815d47b1a86918872741d564b14d2cf024867231e2a2c6b9dde4e8b10a8a963484f218d424687955c8d3390edb28651d1328e8ad0ef2a693f5ad779094728e1fe0d7793a0ebb0a1ce64a80a5a9189ece6421b63590f2d48cb130a2b0b) (k 8 16 0x55c652d4215155494cae2f87e83a24a5143244ae83a841762b1124891a29cded6bfa4e14c5b2358e4dc4b58c5b2ae0e83091284d61da166705315a448ca59a35b62361635817ab2a2a3094c3f54a25561ac3b20c858c74307f6b06149cd61da1667508db0ec5b2ad0b50d6b488912ac5b83a1c16a449ba5721d2220d5636c4b2ecab4694a7f1696ac6159c4b2b88e639211426b1e4b116687a18a12cc2e24e43d0efe0d6870dc1848d9bdacc71f8470a1a5ad64dec657d6b89806a195ca5b06b9a26a1c9d47ab9134a5231628990f475de0e8b)))
(br 80
(br 83 (k 6 13 0x2464a576b5a5685b344a44b42d2b339074b086a3d070f683a0d762469ab1ea39ed0718d4b2d8949ec4b5ad2b33c4c4788f20c2beac9621535b4a4f2111548cb92d886838f687) (br 67 (k 8 14 0x12b10a4304c95aa43daf4b1a56a596ba3a4e42d2358c85d2c37e47271f83ba194750d2b3d96b5ed4358e0e4f4dc48ece938a3ccd234acfd3d9673f45490a2b959309eed66bd231ee860b24e8d77562c56d2491a575f28e576f93351d2948e0e8b29e90a86485299b929c3a0e53d3322645d9da7266a786ba5c9d079184152d8b20d07c189193641decbd88ab19ac5ec468b52d6b136b581e8e107474de16672c285a9a2ef4b42d336f9fa57c66a430b52e8629ea0a8b2328f634dd432f691cce0e53d375dccf91a239732350c6aa0cf65b) (k 7 12 0x4dc7e4dd473dd34a38ae96ca4bd1d44189ba86cd36c6e242ab0f68b20c9b2b8459ecb350c8e24266ac2df19b43a383ad252d08ad4d6348d3685b347933845ac6db13348d634db360e6f1a280a52267072a6c1aef2751c2ba8e678982b97747234d5aae8a99c44d23559365da57279087b09e9b4ac94aec4d8d6676696f21abb1232b93c94a47074adb68f)))
(br 94
(br 128 (k 6 13 0x14b2ee4e94d5494855116aa1e927b294b6914a66a4f2d09cac4db928ea5294420e4a3aa6a94a5a5b0875388923d6223c89112834e95a5299450c7b13c5b4396252aac2448958a5ab5) (br 148 (k 6 15 0x37d045a447569665394a2b4b329ca5aa8a486aaa688f444cb444d574d9225996c569664494e529943f9134ad0eab115568e22b51e44889539522454a7908f569125994edd) (k 8 20 0x29244c95454f45264b2342ca49a93442d92359125792ac23ead1f4b11d522529e4328ea8914b490ad0d51f5553652aa64a5ad04089a38f2a6d643c8d351087539564dd2456956a992b84449ba70ab24ad5350c13d3d3354b36ea6b5a668fa874711f52543a28db70c8c419570b92ce442889a9d1210aa758966568dd1944e4fa2521536969254ecd42ccab127539e4a52a682564a9a888736e7219ad4b02168d34151692aa95921cdb112a4c4d5a52479545396890b6ec545b4a50814d93a24b869250512505521626dc951f1b69ea87279cc34244795695238891275a2fd)))
(br 143
(k 8 16 0xdf106528df2acbe4d95c13c9c4ea6e22cde4705f22caba6c832b88b238db2962b9b68b10a41aac9b939fc2868b1be27d8c9e9368994a430529368b64c4337d0a118d3472b82c6a6b1a86cdaad2b93a3c26cab3f8b92cc8664cb5d8d4b156b3a4e53156a5d0c7b278569a259a149b05cdf4588d1946f2ac831896364cdf18f48d0ba58df99ac76769c52d735bd63c1b4ebbc9c4cd63b58f7371f848e8e99b7c85a6ea5d0c7b2da1c0ea4491e48906872527e9e4a6c855a1c29b5a8cda6d4b5992117241a1d3a29aad2456220c7b2cc9b5494ac7)
(br 150
(k 8 19 0x44a9c8d2e44daccb51b666a9446992a91619ea4289aac458964d88f5d937859b669c26d4e83d7d532bf2318eb3c2d29d589b18ea52862ed0b23a9cb3c785395c3a9c294a9b4757eae6914a538a548852c95013751e2ad1262c4fec6158870b10e47b6c47cac4e94abb3481c2969236cda68a4229d52152529f5432d45390e4714a8f27a66a4253952b3348545294e4887d404dd478a944d162ccbb176a711aa9294b53488c5992250c7d2cd4e5494a1f46b15f4d95653acd43268c41f5363454a26cc75484eaccb52ec8f2c28498e4daa43791e63a94d23f04199361424c7549225d83d8fa68a1cdf1fd5613a4190f0b1123eaacbb53925195152438b21689a47790cb672ae6fb57554d92136d665b1214e64a32a7a4e529224fa10eb3274bb1234a642a76e8a7295a285)
(br 171
(k 7 16 0xae7f19c18d5a4d9625994a8f1624d95f648f2a70cdaf7470fc4f513559764d93542562529155a95c92a2a94c1d1e24f474a4ce16a5763c1f4ae59ddcfe13c7b26c3c99c7f53a1423894abe85539be5b)
(br 164 (br 45 (k 5 11 0xfe5c97659a348b2c49d0bb83a6c4da9c90a4a224b3164f64852953879375532362a85) (br 38 (k 6 10 0x94abe70a6c3f55a5999a8f15ab111a5aa941fd1a3c98e4d992a911e44a9ca6a4a9e8b394a1a29d2b84a2a85) (br 31 (k 6 10 0x26cbb11a44a2cb11628f29a6dabe536a691a169d11a648f2a911e8398e9ba944a5394d509436da18f0d164b33d9134862a23e5685) (br 24 (k 6 13 0x194710b254992ad22453b74d115992aca8a885a56a72ec8b1669b2a4a5a6853c9513203234aebe2e5c22965269) (br 17 (k 7 13 0xa70ca3888f2755a599725494e8714a649ba5ad341fd5a589365a95253972e108d569165c9665294e54ca4116675bc5124343212b35688aab46b2cca72c9c5389155b4a7868478b2ad2d44da8a84acc9d29dba5c4a94a5a285) (br 10 (k 7 13 0xb30dd70a7a90a1294a9c94c5447cac5da2a52e8242d4e95848d655650bcaa1c2a64a86a42e125691d7c59d55569725995252ca7561c2a6d55670f74310e470b14da966dc34b3c789390e8f41cdf2a410c8b43a52a69ec94a9b15136a5a9ee669) (k 8 18 0x5dc8aa4286c8d5f213531665595252ca4b3c2c48515bc915a1ace425214561a59e3c48d655650b217a7439254252142dc214f2b20e53c8ebe11e4daaa86ab4b92cca92965224651f2a53a1caaa42b3a862396b869674d2429a97292a1ae124a95d7f1e690515bd594794d6fa0ea18b343543b69295362a0de9d2a49b294f642c9b52d4e21aa19667b21aa1db489a9715166a742dcc4a45493a9594f2511e35967c509b53adb9519246d944e91b552da95d14aa21c6319b295362a15253ca55f144e11a86f144c91e48a528b35a9291ba46c5431d078a93c43a9c47cad0a07))))))) (k 5 10 0x24f391475364ab08719e9a3214550d121869bb09)))))))))
(br 136
(br 93 (k 7 15 0xb9514e123c5e9775a4f282962253093f54d5690aa50b9ac8d69ea0a588a4d0e9abb86394eabd36567b26e538a73787e18b2123b3d2c68e4f51d4b71e1294aa4b590bd489a33d36d0517aa6a0ab1a9892d0ed637d570ff2715a41b1c56a9e5618aaa95a5317258942df2de3f50e96dd2929ba8a54d739387d4b5594869e49cc712755cc7c1c8505a195514c638fcb594f433f69715127c1a8e9ca5a9ea0b07) (br 111 (k 8 17 0x26f7b0872f68f8b0b12fc5fca525476f75329e438b3a3858c9c93a8e571ab378ae2f91f07a9aaca2a82b1a7290dac8489f5ac8763c13aae6390f830874725393448b92f889bb863a2c9f2ac9b528bf27c4719cc759894a4f094849d4e5bb4b17765cc7a596b66d4ba782e68eab5c56b54e3a53d0793c8c29e21cc58ec8c9ed34a53768e48d39bb94b63ace3325ea83479685095eaf0b0bf9bb0e9398e588c74dd275669a2e49d27aa52fcb16e9592fd218aa472b) (br 99 (k 8 18 0x22a96a4a2cd3d2c505a985c8f658a1c58c9ce191ac616647d4d431589e9634358c7651d7741c2cea62ce867b2d86e9125990647a86a39ecd77b047ab37b6aea65ee86b189624a909634348d176b2a623c7ba3963b592753e469b143a68ad2f4a529dba5ae2a5af3623eee5dd155e49d58ea691cac51e4a8c94396a722cd4d375398f96f5c545385675ae4650d63959435ad159bc2c8f966578563584b26d8f54c5342c2bbf8aa96635e4cce48d675551fb583c8de9d545631ccb329c46abe874b) (br 87 (br 165 (k 7 14 0xdb26e8529c2ba6e9383e97e574294e01d5c9b94eab8ad93d0ca1890a336b9ba4e15c2ba1527ab8fc17a3f2bafea1a8e938b34394e4928e938ab4394e49d375ad5717c6327ccfaaea196d5a5316b1e4aea3a469386d2cd0e538938ae43a2ca196cabad6db569742c4d6258b36d9472cd2350c4fb6d0b5699cbba52345614962a21d194e5714a4a16e9664a646d5) (br 133 (k 5 8 0x10f43286bbdfc2b94e56d5c43a463f10a8a96651e466714a91b54529668a947a1a468f) (k 7 20 0x5288f83dec05d296f66b1fc83429aa47b575314aa6a2b63083c755328f27bd953d5c8c06bc990ea6a191d49543107a1c8ef64951f2428acdec656567414b16ac9bd8d4348c576b10a6a9fa2250717e83b5556568ec24eabb1a46218e64b16c62d0e478438af7b20f8ba3aee4dd1f28e2bace4550e83d0ed659c5749cbdb668396747b374791a2ca993733953b591e91b6ca7))) (k 7 17 0xad5547b32eaaa528facc1c4fe4f90aa541c539365ec5b52d6333a121233791f2721ca72968a966b199c538b33390c50e465b4e84ed2c91cac93b6ce649d4124f2b4a4969454ec8ca53c895ae4d50ab939234394ea91394eb44fe2c64ea5a8494aa92c4d14285cc8cb32949cc548aa8e9196652aa51622ca5274b327254c5522fd)))))
(br 126
(br 104 (k 7 13 0x5799c4795ec729c92a4e15e54aacdba9ad64b527a1927b185cd1d0554e670726ca49729c855abcbd24e9fa6aa1a0a3a11ea1a7f495051f4ce0b1515eb2a5a3a9565e8bd28e8ec7d2d9c8b94e6a24b60323) (br 128 (k 6 11 0x142a4cad331732d46499a4abb8df94894a5777a0933a6a9493927a9ad62bd2525292dad534b6664b53951d534d5335ae87071079998ea1acc57857b6d6b4ad4ba79162537b15eab52e4f23) (k 8 17 0x57a549d2948515e47495429f49393f4b69a2da52c9d3f4ae82505338ea843ea8252893a5b4d505426927e5994a27b5118539589c452942a0a2a7916a5e91d2cca558a04294b3a0a7e8fa5696a3a23b072cca558a4493a5a9ea721f4b322c792bd3fa0896a73070faa5a3aa44b53d28f27a6a3a1a4b128eaca3a93c7cb5a569313a4898e54af672b9127669be5d97a4fcaf1413c9579f95e96d3c628fa3095a525424b6834512da9a46a5c9c48a975954aa22f4a124451559458f29f93396aa4294bd256e2b0aa2c72ed732924e949334a70a2d47f244a92bc67172c72562da8ea5956a79f858a96d215593a3e94a853d464b5232b12528f8bb96926b9a696b0dba0a6b2724ea3a7e99c6493ac71d13f5a93da197289a672d4a60e25a9ad0d3352d2947d6709)))
(br 106
(k 8 18 0xc92145cc652124e454a52cd078c8815ca85012423744d51d48e42d13c8275156ea1a374612ada248c86b220eacb4682375231b7159c842a5515294ad08f29d232ce428aa842946d20da2911e65213a94b7507454a515729d3749e2a598b583a863216aa134491a0e9180abc0ea7f8c8ad2864264907295150794b4d61d8b621d1620ca1559b72922a59ce45094e59c6420ca78aa4619d672157aa47b23e969591e4b52a450a46429c907224b322a83966a18c8891b493c8cdd41d9222b1915296ca53910e59c7d7225290a8602df0794a912134536b254a53215b5423e8712d435a16288db59885174733d8db8384552a8410f1541ca5509e436c9f26a5929aa9508a147e8238a26322548fc94a0c642cca98c8674b54b4ae5262d1d90adaa1648810f24ea8490a4e91a0e40abe02cd)
(br 111
(br 80 (br 51 (k 7 17 0x4ac91c1da765ca9a1767247272528cd1c8aa562533759c8cc1ed69198b5ae8e85d248394ba3a4659e17c72964dd672870724ed658d4ba394749e4659e17b90ddb3a4e60d2383eac83923939294668e1159bace83dad23316b5d1d0ba4e749094b939212e64695e3c44d3648e5685cb4465094069a48cdd4550e4260b65216bd) (k 8 20 0xcdaf77751ca5a66b1a86958138f74d294dd4557f28e499174348c29556399364585e4e6f25626c2748d43938fc25abe12c4e3986b038bdb169b22c91aacde50cab48c7f070cda3b7eaf88348c418f691d1d3741cde470de1f84e24659d1c8eab94709c6f8393c1ed23a38831cc8b1eeee49849d4d779b88b2ac9383895a87575dc9099b4712155a57274795c3988366d53107470d647d5c8e29b2b50d4b54c84ac6a9cdd7748c6e94a91d1cae455294cd2383a7c238ae1bafc448b5ccd2750cab83885274916e89499a96b25515043ca5b212c4b9919192b4854862a87)) (br 94 (k 5 9 0x10279245514b5532913a9c90754c64545398ca0ab1) (br 73 (k 6 11 0x57d232c62c454a1c6731d176b0bf4592c5b02b8cf53bd916919ec5ad8f3390e9b0dd5368652a2aa7a470b) (br 66 (k 6 10 0xc52d456a42488f24095309464448e24892d2563dd248fa5b299189f2ca8fab49d2fdba5447112a66a049183b242ce422b4c5849072ce32b1) (br 143 (k 7 16 0x15259c24b14645495a5ab24b94a49b06e936ad2a4b3848dd8c92d58d09648a9454b39082ce428b425624d152649224a459c2519326822acc5334b52a4b390962151721e4b548d626488f2cc9b10e8b3488c2ce125ca52648b39088720c9b2ccd2312c294a325496164929294c5334b546499aa4c9a08ab2ccb52a6422ac7b26cdd294b3588fc54972375231ed622b536599535dc7b2cd1548d565b) (k 8 18 0xad2a4b94549ca2a90a134d24a95a475f24a90a1280a2b054a458529545726696a8ca4217e3cae4b58089b2fcab648aba6f611669b31d522a69b25284a823890290a02bb22a91cad0b3486296aa916b0109b5497e55b24a08a21a4e24e529a893d2fe02b90a9194850925685c045352395a16c9118629026ec251925284a72b8ae52116b0110b48cd62ee8662b246209f1fe8699aec7b26cab2832b17655d4d232ae91c2c7f2d09b2fcbb2cc91a16ab969225b))))))
(br 131
(br 93
(k 7 13 0x1074757c9b28e84a5293a3c5f0bda3a7c27c8b4291eaf3069e99aa6a8a828a116c58aa2a4a14af8e8d18a88f29e4e4f4cd25a4295f1da3d0c2bc858ea036b10a39889a15054f8f6534c9274a390a57a5a6117ab5da48d49d1e63a7b33)
(br 87
(k 7 13 0x8f4723d7710e238ba4782d59a9f1066e84950a1c930ce0fd1622d2643a14531a2a09625488570a125d0670de8e8ab4ebb97743a3cd622c976b01fdecd64f8c64590e1848504fa716ba3efcc1a463f17ba9ddd4d109a1a1d1eab)
(br 99 (k 6 13 0x4dd7748d331a248c47d4d5fa4ae648d5f968a71c258aee8f0ce47a6d7a50d535dc9ba6cb626c5b4b4d77b123969268b13626d7b8b0a9454cda4893b98e134529429154a57b6b) (br 90 (k 6 12 0x2a699a269199c3722c2852d55c8f458e78b17a479532af4733882962852b46727a8f45dec48d1e27c9345daca793e27d19386c6b9ad62e44327ea691b6cab) (br 102 (br 181 (k 5 7 0x284a71635099d5714a852925393e431294d9b6bd) (br 109 (k 5 8 0x2cc9b2263392d19e46476c639a3c5493648c8f5090a59a1c9f) (br 197 (k 4 6 0xa721c286a6b1a6c4d8d64396c73) (br 189 (k 7 20 0xce13d0e4d8a1b068715c671b8bd0fd1e0bc37539ec1308d539224392d49d534cd36230673d9664186c3314c339525989b5393e2b17a1475390e673d90c53833886bd215363b11e339aca3a0a8ea2a91a667313628e7b538a3aee7b438d65b) (k 4 7 0x24e9bd8d1348d3314e5b))))) (k 4 6 0x13d2acdb1cc4b6269393394a1ca7))))))
(br 86 (br 146 (k 6 12 0x1214a4909125496349404bd10ea6a0a1528b5ac3b11edb42da236e5227491aa527808914e521112a970abc4dcc79f89d485292c5ba8a94abb) (br 156 (k 7 13 0x13f2cc4548516e924ad6b51d2342e3e5eb1c448c749e3e4dcabd1c8499d2731d0a8088fd5d3749d26b511ea1aae28f5719d435fe96a98dd4552321ed61d8e122ad1405b620323534892cd1585abc5e95e212852bcbd6e9212e62abb) (br 171 (k 6 11 0x2cc28505549c252e1280a164850145527a1abc535124853d4d5ba1572159a0a8aa02b52022c4b94069abb) (br 176 (k 6 9 0x1492d48485b20e3eb290ac7142bb152a094e8aabc51c8726f0b52d5e285475d8ab4ad6a1925ac7c852bd8f43) (k 8 20 0x424bd31caf24ea38bd6395e5da3c284bd5d91f2f58e7b1210a9858b63da56a5c7c90a14bd6395628463a6e8ac2d8b52d2b2ad6a57d094dcaf94718f23bdb168b0ec53a8e9ba2b0b57890b75694fca524263abea9973155dd0c52d0b639214556a5d9094055e2428ac2d7b1ec90aecaba1e4c6d9561925c9c2b52bd0933976424af2ec70a12b54551e17ac73d83c92152e3e4297ac711585b16a5a5655ad45ed8b458764f616af1212c52b415356ea7e2f94a8aaee8789068a531f214bd6394342c80b6d5e29b2731d76385015adfc535298f97a12124515a1b4e47a2c3b42cdb5793a2bd65115a191ea12f576424e12e449b25015add4d3b7eaf9216ead2528c72d646344a12e62a17a42b1c84abcbb2d51518eb4c869b6b))))) (k 8 16 0x790a5668f2731c26d1fc29d625e9365994a11ea72cc599c2c914e4391a47ac494a959a8517aaba3e348b126c48592469bab32f4a51295994acd42a4449a2a969224d94a8b05894a856892264a029d14a2427b19d066491aa908f29e7e4b44e8fa378fe53a14f62144697a9b29c9d17a489ecb16e8bd234d14849d2162a52aec63a4e1c268cdc3eb1c6891a8729ed6232709a2329ba5f95d2729eae1394a91253b84b1346862ec455233c94d6e95c5ed63afad62368e8722a85916c729c2aef65dc9d1e12a4699a62b8470c849134455af65d9016da3ca61224692a6698ae146446966a90f22d90655a2a23ca9918b16eb44ba126489ac3b22a919670b162db06ea7a46d1c876da3cceaf))))))))
(br 133
(br 142
(br 111 (k 6 14 0x2934f46d1f4b8b191a2b3922b4129453d2d47d2e1733d5292d47dbb09165a7a06a4a5aa1c84225253758e2e4a54b58a29e91aa73d4b5255fc4519) (k 8 16 0x5cb54b152541484e109ca2ab9465216a9c2af0ad2655e4849d58b444b879245394f4d12469f96653d3d4bc84b957b143031146d3962933093242e4b1576124fc99708b13849d162d113da4a3e968f6b9172c99c89cc7d6540caf2155a179524b9a1c8d1912ea8a8a90cf49ea328f92345687390d14e4b9a1cb44e5155172633915b592d4e5b32bc73a1cde225952d0b943ac622ca70ac854e55f43554c096388acb3d8d891966b4ce49d1934592b1c4fe12909c223ea31ec859c84c95f736049c99270d94aacb6364650392850c649cb25216ab346399231c709725f98a669228aa66722b4c53751e5288925cb3454ad36ca537546212589c29ca82c52e4c74b4c98d8a12c4c9485aab5))
(br 132
(br 96 (k 8 17 0x282a28a4b0b9560d4d18f5f12eab0855291e879e8b5504c99cc7c638af2ae3f371722be7b351473194347854a3e9a514b0a3e2ae7a4f46f2ad8b65297499f8b3ab6baadac550d494f6823143355f3d9ac842aeee28f0e33aae0de4b0dc8753a6e3851f2ca52c458f2b18a6e9394dd21a488f293354ad39ab826ed6cb8c647cd51b4853750c5c5192128d566d88ba8cc729cb3258a536caba2ea32ccab1b664957632f89cb6d214f5011571f4dd3612e8d146a538451aad5e23e8ba568f142a5256634dd0f2d) (br 102 (k 7 14 0x47d170a59692d9fa7a9a93f8fa2e95896a3f3f23eb32335b9c92d4d5212969aa327a9aa7218b394853d1578ca7a9bcd50a214b92989cabca726aa32e93956d3f15e5994e85338a727a9ca6a52a8ce2464ada7f6d0db57e7f5729ca54c8aba4d652149ba84f71b12b4e52dad92b5a5124d4bf31eee2c4b92fe9a17f2d45c286832b46d4adf) (k 8 17 0x25d3f236a512c146a5a9622ab14a50a7cb31114e63e46e6e9a843c6d1190843a8e5aaf06f62962548b125ac59ca9a2c4c518b1f59451abe364f4c0ade9c9524bb1622272a6c7c9ca4295c445994aaf56b1c9c8b325d5a27cb38d89c92f1b2b58eb509f54a36889214b453c448fa42ad26f1b63b748895a56d8527d690a196a2e4f4c795a36a5628a348496b1ca72b5ba55b7c4e5465996a8d8b3579324e53f27eb4c7d3527256a232b4648891b2d638a525688a368fb1dbe27e8ca5696a0ac76eae45a93e4e5358d8972ce22db22e15ec5534dd51921465391432b4b5be0dd6fc85374e52b5693d2ef2b4e5371bec595f2d88afc45d1f9c88fad4a129c9d8d91b2b58e9694f2569ca5b5b15663ddc96b75bec9)))
(br 112
(br 96 (k 8 17 0x28ab2a9b491f495a82c53744d94e184973348d194ad3155e58551257493250a26ca5096af12eab1369bb6e3e2a454d446dd24c95ec94b6a922b47d3142f6fa6517a8f9e45699a5fb254192ce4b914956450eb2a498b4592a364951b9b95955d494de56524b91e673111416045fd24c94e4a6d664a496c210ea736cbf2f4928eaa32d5ba2d4a514b615c851a2495a8aabd24b94e58b2d26e2a288de5992645e95e96ce4a295e96d664a2b29cc96da25addb092b4dd174b57315) (br 102 (k 6 12 0x11254cb48ca4268a0a62862ab32d51ce4a694a0df1529497518793d915535234cc9448d5e4b9365293e142af6d9394fd4628cdb388bd27ca136cf6465331b) (br 90 (k 4 7 0x6498a8a947390c98ca5a80c6cad) (k 8 20 0x1214152508f3c9068d946bd2b468ae4bf1112833923e799093992a0a24aa396b1407943d9d835165a2be4280862d25652bd1f0de3c92ea39c8a5a434320a58a428f1525f98a6497a4d9623f16253a8629cb12f51e5d08f5498a5e94e531455b6468a8a926dba671c4a1a6e7b14552dbabba9a8a92ea324248e728aa664a1529cc95192be8ca4a58eceaccb457c863614b59e87234651f484a2c94a9a8e9282a50f4355519b397e90ab32d159a1a929ccac5c97a5497e57cde22c718a272a692ec72c4bd374c518b2151937564c52b32b486225699303))))
(br 102 (br 140 (k 8 14 0x55d1f18e59d648fae64de5a87146929be496b29b0a7455aa455321331b28d2513547d4280b56daaf31e54e3e1376aa366fcb4af47eb39f0a1b99218f86acb4a147c8d946aface54a0a8e3551b9fe2c4d4a58da4a6f850cd5254f539405aa4d49aa7ad5494dface0414b1b5798e598f65f91f51a4a2aaa1405aa31cb31155797ed523ea3a7a95a8d25ac9bf772f2aa893162a336c96abcbf6a95b51c89455be5063763) (br 128 (k 8 16 0x10545c96aca81bb68710359aaa50a6c92a7290abcb29425797a5055550d67aba074f2722872d4e5214952b45e8b9f17990aaa29b4392a725848bda53957464c868b95123a0a722872d45d2b14b255a539a2e2c95a0a9c9435564a11792aa46d29b215768b811579ea4a4dc57c952ba2ddc5e4c94e64a8b8a1958aece541918c990db496a7a496829f9435e541959414f6368b969665792a4c990d8c37ca359526287254fd414dd21819214dd4150860c953f41539504a34855f59) (k 8 16 0xaf2f5733928ab0963bc91f2f552132af594bd47e72506b32514a9a97aac8c19c8b956d2ba2cb496c144b582112549828aa8e4a8d94f29e51c546f5652d9cb445052330431ab2b39297250a0ac915260b32b485f91aa918a60a649c941b4ac429d8259b264a53d634aca286e31c96f210e62b06da51d7947cc0acc4c952c5b08a94fd2a5a41351b9aab650e7e969572463e32497565575de57610c7910c53189960e7f79286958af62db5421626492b3f0c52d52537c7b355523156d4c993819e93f4553946c8ac944c8a346b05a321))) (br 92 (br 167 (k 5 11 0x4ad1748c26ad59ca2e9ba466e9a3150df4b94e51d4391a6e14ec195c448ba4705) (k 8 20 0x19268d650536c4b58e4b5c76f9014558230aa4a071112b639aa6dc049c94ab5b068a870994e493639ba6d9a264849b1cdd36cbd3268a9b15746ca396a328a8b5c45154d50550501a2abc8ca72355756162280a0a8aa2e27a8aa3e9ca9291ad7114153f25a9aa7295a2f013268b9f30e9ba2e4f880a22c7354db344e623e96a2ac7374db354d122ac14389cb1cdd36cd1305154d949405193455e23e91a2b114d4aacb5053248ba6b01a2e548aa0a96a3646e6a9c92d415118f88d9aa8bc05395251544505a2e2c88992a0a3280a0ac292d415a24b4c19aa928a83265b014550513d54d6150e5a50cc136cdf91a3f11a2e048c95188a0a4e5178a92b09cc6e6e1bf3d91c45354542468ab1e7264c168b7715188a6a8ca0a4e62a13d525039ca6e616371145505a2db4535433565a88a0a8aa2e8ca36454d14666a4463f63)) (br 100 (k 0 0 0x0) (br 140 (k 0 0 0x0) (k 8 19 0x1254545f8892b58e1565faa4895258a6ac445a9826d9ab0129a1a3219e921404d10629674992b068225e7e534ab92e59a8f259c96b9b9854fe6a18b391a29cc946098a6894e43c863629d4725e4610e9bb462a153254d51505897ec518a7d28552284f2146c536ca12b56144c4492a469bd2455ee2a491b88a6a8aa0b392f28fac250d424554d928a94e67aa4c848da5a6396a5f9696ac068a26ea38fc688d192a431b27e9aa2a8dd5c4e5354551b43aaea317e225375a53988aa248d3747e924dca18aa6a8292556d1f1533d526424e5374d4b531cbf80d16ee48d350c1b493ac4a7325415150876096a629a253c8488a9252642508d580d16da4945a64b414fd1522b3546c18a9eaa642a8ad2a48ccad2a4b14bd354c7888c72d4bf3560345b1892a9288a428fa5a8a901285aac11aa8aa5abf1825496a56b1c92b46b2af))))))))
(br 109
(br 87
(br 141
(br 155 (k 6 15 0x4e4acc641aab291a58d154f385826884fd3ce1515835d97b1110e53e9a466e25e9c3411416692d7092d2e68b350c6439c31d) (k 8 20 0x5ad4d6cc9f69ca0a7b8f0bd5368288a7a4266b7729a1c25ead7775368294cfc478fa6e95a224a10b6afa3c270cc478ae1997c3b11e50aec529626b1426360840b049f598a16a842ac489b05a2304e14656a23b9512a8d11f3d66a5cc7b7e4f8a6a528e8af3f4cd23d393fcb891b34d14b99c27a92d2ca0dad1dbba4625c94a5a9ad7c86e3c5731faf28284a6a88a7b77ab941476667729a4b9652349eac64e69f772ee46e9d820a1bba8246b0566142598eec16a846a82c1182599196eb5572222dd4cd7a87))
(br 81
(k 8 16 0x157a99fc5316c7327b834ccabace5094952d1f23b16c189317c5b26ea64f6b77707316c4ed7afe136298be49d4d33d38fca5b36c5b06a9a678f05311a731825c9a28b27c8f472668fa7e29a61574c591fb5a66adce4733368e27e476c6b5d1d1f21333d3892ad74756cb3ccc494fd56c534ce8f3f28e99c7f2e19a9c8b339d1d1f0e733c392127c92a5296d1cd3ac73f28ea9ad6d3c7eae182449e48d1726897a99b74a3d6e4e672ee4f8c12735ba38a3b1e4fd14cd12160c2450dde9662d7766cc9aeed19a366ca65270f5313923f7731787a9efc9e94286e3c2f61b8321b5b93847a1a50d1e667722a184469aa446b699c9d3911f4cd5b93c55824448913910c91455aaa08d2c1688449c24ca34a166879594ab3757a87)
(br 71
(br 93 (k 5 13 0x56c1f52d929254cd132665b48582a6875235ba59d1c9984ebba5c226c13768e999dd11) (br 94 (k 5 11 0x4e529244a92c51105719c7748c879295a88b8416c933cb345058258a3313) (br 104 (k 5 10 0x484ab13b1d3840992067e99a5e4a7e942cd1422968ac1) (br 106 (k 5 9 0x404808ca5892e50b3410f2956582909628cc4d1d) (k 7 20 0xb1404264671dc874689d21cf20e6898c73f4cd234bc943c92f3913f2dac654e26ad82de0442e4c4590a10aab1a48d204ae52aa539142cd1332b81c272ab1a475294812b8dc18cae27a3842a7266d1c8aa72ada47773b8a9cfda71c3234cdbf65c91ddc198c62389d2e55c16c7518d1b4709cce28b235ac90d8d5b28a89ad71f11b3343b044ba1219c8760a3ab3)))))
(br 171 (br 137 (k 6 14 0x15f18c69294bda087f1dc9b19c97a99414692142562c114760a5299182ad172589a2305154fe42d51414164a27f415365a4b612fd) (br 173 (k 5 8 0x14f27f6b4b5832129be3c609aa7ea72304d596d1c5268e94a22d9b072728ea0a2b77) (br 177 (k 5 11 0x17757c3864a9a8d53f65b47141c5af222e92b3aaa9ea1b271932b87eb5d3c2ba0a3353f37) (k 8 18 0x4dc49cb3c7a8e1b83f9271fbbabe4df0e5b129385114263e9f829c7d6768e4f9311f51e8a70a129390c5264e25e7e49e6e56aecd5a6ed786ae4d3ebf9092129fcd8a0c9c92a4294d150910dd5b2759c79a32b293e4d9b24acbe3e8e28a849dc97af81b0732b955444ee5327acdebdc7bb825e4377a7d2c33b46c388fa7ea396fb65d8aaddc45b478f3475f1a3c78b3a3b361b99e9649c5cd1d5f0e192a4e86d4c7ea7e2c47d25435371597626a94d1492a1a8fd6462e4a9eddd0924a8fc9d4f12ea7cde978309cd4d77669532ee47d0da994cc7b06a3aee8b68e4e5053721b5370893b04225834b444fd84a9f7b1af2cc270dc77a394d51d15bb94510d9298256b85090fea77324ab39594263e3866e29f29293212ee3ea9e53eab252b284c7e976b)))) (br 181 (k 8 18 0x1631365d97c26cae8b1ac6311d4586635926470353e8c6358d511c6b50aaab38a595c6bbf95b52e2226cab11c930bbbb97ea6971365d95616a5d95d163184e22c8f471fc8ea429c870ab337a994533509a5a265de3e770a2a2c3711c6324c9f2f2999ac8aa3b55093bbc7e6e2aaa7d2d1f29699cdd0e14b3e8d76514f3ee05492935547e8e22c9327c371564697e8713e43d1ece531368f8d5214d62b8fe4dd4b47cee0d68fcdc8759ca6170474b8fe3b85aa7c5f92e873587713e6b298dd56d4d03c5727c974d9374fd1f4999ca5a7e3192647470a8a8ee3c498c6458932c51d33e9c9f9b93752d3369d0e1a4332c49f474609847ea73690cf532e68e3f) (br 191 (k 8 19 0x1a724c66d23a5a2699ab648d5f47c6ad2d130fdc7ccece52f8e2976753f6ed389ca9a6ad2d674754f111a5c9d1f24693a9f5bbba1ca5ab648ece56c8fa2691d9dd7cdb4ecb94f0b52ed163f8e74b47d3fbb95d53266d9b064371e21a84d2d5b54cadb26c1a472747eee7724a4dab663ec614ca5ac699a1ece11a6ad2d134cd5b6fd8358c4e52cb1ccd136cd2356c5fb363e8d6a98fe4d927672b93f54c87d3852d3356d2f8f60da74ff2e21f0e670386829ed8c6ad2f1ed394b60d7b44d3348d5b0d64d9276733b2e1ccbb2ac9359c4eaf8fd021d0535b1af699ab72775d7371db724f4b53cb28ae59e828ec8d5f69d0e3f) (k 8 15 0x29e444d5a5a6689ab7670c14395b54f5ec192221cfd54d7b4724ccba963f583494bda39dc5f9a214a46e144d6099a3856b270d54e511b38ee48d5360c88e3dbf15b43e1e4e1833913f4d0ca48b5444d455656332c968e0d5a3d35256cd11cb9494d4aacf56728f374fc9c9a39bb0e9f9a31ac933b649967374fd2e35737b38b34fe8f530e1123096089cac693b5572305a2494fd5eccc21d82485aa34515929fb130e64392e8ea2623a89d1f0e4353393c8f4e29ac1202d52b6a9ce4a9c9447527a3ace4dd676adbf68ea61c284d9d8799953899052cf4db1e9f7667)))))))
(br 102
(br 93 (k 8 18 0x82ce50926427c7b4b87e2b91e3f913234b9414792d4ef572ae45e4a23cb3839fa28c8f20cb9314ee27c8f118406aa37ace35a0cb9314b31887f27c8f2647e314b923cb3268608f246ac49d264b623cb33150b4926e93ad6a5883946771bc8f0eea7946978d87b48499294554f652ca50160895a3a94c2494c6dfaa124e8b84e902a12547d3b8952b8be59895ddc231cc5f44d1e304794fcfebd0b923c42a6b5712e3ba6f614e582183411653948519385019282fa5c7729f174de3628f8b53d2718284a329fc4c8cc6e0f2d) (br 89 (k 7 15 0x44af5494b493808a3355075c9075889d2245e90e8fa6d826f55c51d3741e5a1fc9fab891464b142a3e49a3424a69a4885ab9014251911a43aa65a55d269714b48d638391b8b8b1c6c44a8c4a4455190c370fd41ec6a49cc93438a5c1d572af173f86aa422c9bc63236872c4934b90946d3ea11425490784a42b5) (br 79 (k 6 12 0x4b942a90993f50748d8a4d92a35542b52744a519404a16aa361cc9b5244ca860e51ae45a8b53386e21942146e12652eb1) (br 75 (k 6 10 0x850f63790ea12ae3f542b12a4b50c55548f2849b58893284b15483e912479a47722e4d8c543932a160842a5ac507326c5e41a856aa3) (br 73 (k 4 8 0xfd4944553f378ce478ad9cc3794b273b90ea3) (k 8 18 0x1dc11a3cb04713ba722f64a7e90a1be3e4f23e3597c5897a5aa2e0b23eaf51f3799c25a9aa524dc1d42163073e98a8f881234852391b4555b8b823a3e629bc4d9824492239a84b53b82f4fa2398aa4a3e6f33a8c3d83eaf51f3387b23e673b8e658d5317a6096b0707d3152d47e4e3999c5de3e6288fd4d7f5dd6f51d834ae4e2f4e64d9dd468314258d2b4cc8e314304961ea862e2f437c7c5f33850d2e0e284ee07b6094640932a1117509bc792a44ca0eb9132b54d90719c6f1d49909591c279383f3b97352e0ea3419fc8f8fe5047b5e8ce41c7b1e47f2855226572096a0cd26a8f64b4fd47d1a1947b3544550b0446a9437942b921420c5b194b93494220cf6bd51a1c07b27b0542528e6339521bcbd285620de1a51f46844a1d42c11424091aa90509349d1d4d2a984393682bd0ce4760e3bac5468f))))))
(br 96
(br 89
(k 6 13 0x1171fc5f19c8f9425569e2855994a1c28636908b0a0e4565d5350652215174e52911f1bab96356d21a491763d474fd3354e5a4a55352d1b88a3f09)
(br 95
(k 8 16 0x4bd3c3db4f270d2a08ae589563708b2ac7e298ce3d92c549565512e5597cb584325c9916cad3d888c9cce87252a083daae1f9f5421f65a2fa922d6a14b50f1308325c875165243602939274b52b4a612a5084a648d2d4a5274ee2a455ab446a2a992762211aa92d4a52765a10e549ec438fc2b50ae4292530591f552529ec674288b21cad2aca51f8ad16a5694a55a149a292269ec3fb987b19cb62947f25cabab8ab2e4b52943d8ce9707f731725a94a4bd5cee2348b07b2355a97172992ae222a4a52ae5ae1)
(br 93
(k 8 18 0x2ef1307e158a6518f72724a8da27070a10de9e95a6717172529562954228d070a52c4f6aba0e51d6c9baaf2b1422454649537abd4d33938a11c25caa6ab2c4962aca533ea1899dc838ee5f0589ec2fa8ca541e4e374c50a5a7a4e4ca86120c542a222b4d34f67c968b78b0f651c9c5f7092d5255741e269722e9b88db843f1b8be259375c93549465d3352cee1f895c471ea32efa703fadacebda660fe977f939bc4255ba392283a2e8d92b23695b8491bb97725d072f85e9f45f244bb8bda392e2acdd274eee129250c36268f)
(br 85 (br 75 (k 6 12 0x11e83d5cab93444c91ab96ca31535948d1dd362f89a2d90f490e144d1e839472d20e5192215dc247843b149b2261311) (k 8 18 0xbbc1c83ad7bf10683aceab8fc839070ad6bbb8dd8f2ae51a47170528d5294ea41a8c3714a7086e91a2e4e1c291a2c5b25841d5babad68b64cab8568396e265ad5745d367709b8b9472e51707e8b8569b44cee4f15741d2344d6b458b60ac832ae3f1225c844d2325915364194b5ad573b9492852d55c77388b7073f95c4452d83a2e2268b13c5b11641a8cee5f11a2b8459dcbd04fa09aa3fbf8772f4b38fc7fb59275ad2944da748d252265b08d91a26b59fe0e2f52d47c2da3496a3e52b5546870d5438ee1ab4b4fc5cd4c91a2c5b838a620e3bd05532c443a2e3bb55466f1475dd1f48c5f41c77146877083fb85364b5394a53f54d1f14143cae12129ab97a8f917470a556d2345b2648cb67725291a5b07356b1a1e268f)) (br 75 (k 7 17 0x11d3c3e90727154a78a193a444897c1a542047114b41d87511a864e8725a1f6223bb84118be3b90ea50a5175525a884a5a5a94a231c2afa528beaca4e3c86a5a478fb810f651dcc70d948bd5cd2404dd22ea54b470a8c86ad4ee2263e9ec8d21294a94b54283d91a47ab43e93a3d902a92c50988863052ca4a9424632baee4262e7b1bc44cf651a1d429b) (br 71 (k 6 14 0x41a8d29096d8e8e839358b8becfaee5048d438ee56d53117230cc792346f4db842154258a725488d2c475204a51ba50aa53951c24458fe3391b13) (br 69 (k 7 13 0x7715d412c445e228fb4e67079438ce158ff6b07923525438939c32357d4b4dd63379233fc1c4a4992e71356cee33d5c1aa8726d7758d72296449842b10f392a6122cf8f55d7751c8ba8e17eee45c3f37d6ca3a52ade2c88aaeade0c34a2241d436323f3393888a0ec559c7d435c2a3) (br 67 (k 8 15 0x1a4611fd9b5dd410fe570f2505652790c8d2823700c214a527542329ba2f6a3b56b5b275b4dc9e7b05c8fa224293a89879214dd548695c83da0c652746f5e99c509474a533938a15de120f377708a1cd86890650b027ec9caab84a5b291528ecd91fc194f95a6727143091525ea5a3cb84a5a091b21a7923e93a8e830a9274658495b4ce4ea13d888a5a50a3f27384a54692d2856353c4e6229694b4ce3f27295aaa3) (br 55 (k 7 14 0x7d5e9274256246c1ca7a6e8b9ec2e62248d4b4de3e968891628a9f49bab67b5e99c838bd137a9a471f338dc24ea5a46bd2660e338b9284f67f1422057218a3aca499222b9a3e9aa5a80a2ab93e92717345153939dc949730745c2e60f4f4d888a9a7ec9c1d64e4f185398492d2f49b1ddc2a32728492719d071ddc224f0715369e4e8b9459199c7b1fc19c7745e4ea32a68bc253683) (k 8 15 0x1875ac8648d6bbd96ba5d1ca3a6eb5affbf20eabd7cadaaeb5c5c838aed3b1ebb8d3b1e58caebd384d28b9024c85095c99c5cf67f0164ae19c1cfe3d87e5f0b94c8f611793a1289ac42f61ab52e4ee6707bbb8418fd5766d771392b58d330a1258a641a67278b82e22f2d47cbd2f9361063f2e51717c3da6cce838b9136e11394db16bbc24a9a425255568d1f2929ed6caba9a7ea4b4b4ce8e5fd6524a86a0ea4d4ca3e2c44525a5e0c9ea4b332a699afeb7aaf2bc783c942419235351ca497a50d2d5bbb8a14cc838bc9ceea3))))))))))
(br 90 (k 7 15 0x598b334c244f962911469184993250a5d235689f8d850c750583b8489a3a58889ad649e970722e3bc6e1241ca32642c541265429ebf4b352862a331b264ad70aec628a3142bb838ce4c91d4663656ae42f896a7a4e5c8e1284b9568732329ea95fabf14749e32272b98e8ab8996248a42d526c5052d45d4d5464e9ca3628ca14b51b2fdc2bd) (br 126 (k 7 14 0x4ba52107348f6a32757a2a4a14657e2c4d53152252c9c1524eaf64e9b0b16897e4ec7426d7a6a88392e8aaec9b2c4bd68c4c14aa14457627e2c54aa327cbf2cc911325894224c4d4a449eee59c44a154a5c52966bb6293709) (br 77 (k 0 0 0x0) (br 93 (br 136 (k 7 15 0x58a5c589dc7f2568da2e9ba0e15d1741e9e2b68a0ee5fd6c8bdec3f9ba8ab4eabd4c83d2e4eb91371c47d378ee4f91e17f371dc554f727a69272f87715a4ec9d1714256cddba485252aa50d3c94aa7b367c8d91e5f15babb4ebf946a5c9d2e2972b514cfcde2ae125629f5b3762e59848942c5384b117d2e54c316935b52e4e83c24bba0e5ae6e22aa341e4e2ce371d) (k 8 16 0x17ae1294b915523cc5265c28e8b1374c5605731dd2d848995c83150a5eb851d2e55b39094d3cb2c4d424cd8f8b81bdc252d9450a5e6e5ad7352d373b89bb854f25286c4cb9ab8a7a568ca6ee12e51d12f139689bb85135ec6cbb8a14769e9b939275774dd273b89f57d8f4b94747929504d14d51d2929eaca5ed1c94d5d3f12f278994f5dc516528491da3a7f13b98b923313475098d884ca535b58a5464a0a9a4bc9e9707121549626889ba2ea94e5454544ba2f491dc4dd532d15a23d52bd708428ee5ea5ae1938e1464992c50152a3b25)) (k 6 15 0x3753f2cc2c52647a5ca0c6c0ba450cc752ee9f19cb12648f2ad2e5251f59c445053f54e52939298dc1c49d6b4ae22bf))))))))
(br 139
(br 102
(br 141 (k 7 15 0x425390b3a7859d3d6f59d239ea869aa6e4857156539555251395895259c04e1b2a4c90a021754ce02bc98a95d15735553594a845369e5b4d1243090eebac05599e829576499677753d855364a56480cf656182accf5559a95ba1d5c909a27094a2b2aaa9b4f94cb4929c25c942123aa8ca5ace4a18089ea7215e9f776b4516aa9aa4b8966e52bd) (br 106 (k 5 8 0x119253575952d096afcd33ddec6b1195087b5950b6b08ad5e728ca5b2b) (br 111 (k 7 14 0x48c3da861ed461ed26b191e4b97724d63599774fd6cbb8be5dd0e5193348d19cfdac58d8b5dd1548d57b59666b1094d52116ba4acb37465422d892e2d3358d5b9684f94ab328cc92d50a19d5b324b321d269b2caa9839e7db362d634f91e1cc5f58d2e27cb16995b455472b) (k 8 19 0x4552107b61e4e49d21b1d6c84aec8acac385215f96b538d34d897454bd5d826d27a9aec99dad4310e4a52da6a2b2b51ce44f8a52a57e5391e12ca6a2b2b518a3146d32fcf6598b123ca3246b34d9430f2bd605651c2a1d24abacaa1daca6a2b2b1932d5dc9449cf61467bab93d48501a18a325c8f29e43a9c51b4ed614e4b91e699eef617aabac4a5292aaaaea1087478b1338f6abab6b32a699ab6b5a8c1ecb249555404faa74d8aca8aa7acb254b451c9cddd3492a5a94a02b3a7b574dc386529bd6d8309b49d57a9dec29f259ca6eaddacc5ccc48515424b1939572f69f435d846a8c8f2c49712712c873da9c21d4e5898c5390ed30849ec3d8fe4e29c7f0fcb1a7aee56c1))))
(br 112
(k 8 18 0x16abf495110835f96212708c874b54e7bbd8484fe7b18c67b5ab610a3a90ea918cb12d4ad087484793d962a74588747856cf645afd2e21d36c146c1a4a4a34b12f4496aa3ea1a7b25ab0a564da366f60a8cd11394951b5eca7dad3356d4320add0733d87325d3e82a4315688ad5f856932a511e8db758a242dd46c996481ec3fa787150cc993896bf29262c8426cee2b50a4957ab10662e50d3daee118964da8d82bb)
(br 132
(br 100 (k 5 10 0x1a660dcc375be56a36598b31dd6a10ab3698ab28583572b6a69832d) (k 8 17 0x4b8f42f294ad1062b8f64444392290a8556478bf4bb0458a6c445625faa6b328c2b67b2ad7e4d966b927c56d439089e589270dd434ac735faec6fa425d96a24d5a2ee2211abf21d2160b745692b46c10e9f458b75b6f95b1ac54c6d660b1adc455610e558a18da5ca52564ac9758eb6bbb7cb3518872944b16c572564389645ad68da8c8dacc4f52146aa658aad822cc912ad6a2946f2ac4deee4b12b48622b2a924acc128d3996d3c55c9d76c51118d85095aa50b3569272ce22b12d70a444bb46cb51578dac6b3bb8ad2cc56aec56ad69a2944cd368d956b322256aeed22946f95a88afc4cc874da36b3142548a94faec8d94ab56e92113ca30f6bf17e5994e8717e51a9451a7a95aac2ad475309597669a48a517c875cc55d5d0a52446b148988ac582d3))
(br 142 (k 5 9 0x2852d0a15252d5994a8ab4c64a32b511948692b2a5adf) (br 92 (k 7 14 0x8aa5a4ec44888a396b444cb14c90a3438e6c59624d8bb1153dafcc6a6a58a7aab26e4e2b72748d1bbb86e936a92445fd149d456dab18b12cc4451954a2a4eafc48b26b2df25a829428ca02b525a0a1519662855687b398b21cd1c9c95a6ea4ddc88a5add1ab4f58d7e28b112229ad244da9f2d49e7a2fc7921c96b449ca2296b76b2c1) (br 147 (br 67 (k 7 19 0x8b20c1dca63daac67094a42a120d826488b03db06b12b5163993b5b163d58b6ab2b6cfa872b5fb7c0f658af52d444aca847760a3c930f63494233a5c1ed829b063a1b263d91ea718a1ec5eaac9b60a8c58d7e0bd2848560a2a344a5cdb774362c6fc8d5640454796c7b7ec3d8d335bc80d3d779593348d36d3) (br 77 (k 6 11 0x2ae158f655b0448d63bf926559535cd333daaed317b58d8266cab69b7c258c611eb1162df256a654ef699aec68976a3) (br 62 (k 6 12 0x2f4d12a4484b160a2a3daec9724c609526fa8c6094649952a70ab28d826e8ab66e46d31825154f4ad4388a0268a32a5) (br 57 (k 3 6 0x2ec9325cd328cbf) (k 8 20 0xc117a6e9aa628ad314a160c442ad2b5f9aa5ec046ac64d10b1a9836318f6162c1324d10ba418d67f558bb2d4a94b8a52ac676984448560ac4a92d4bb5385b1ac8b1ecab5192691058b04a92d556698ab5d946498f6230f63196227a58b04c9345564b9a62c54e2ad4649854c44316234917635ca5193454a2d1825494a1eca55d858b04c92eca56f852a3c531ed2e6983f5f8dc8a8c63d858b04c934556698c12c4a92d4bb53845b047b2ad46498c10c13769294c445f9aa5ec05193454a4116a4f495559a6499212554e18a6f19ca75185dc44b5146c11aa5ec05193454a4b0c188a32809a228c62992855cd114b4588f669956bd24d2255052aad822adbe17a9694aab1dc9369880cacab5f97c458b656d5312c631ed76498936987b12c93518bb34cad8d33dafc3d8d6459a65a976a324d4a69))))) (k 6 11 0x244d5304a10b1698a12ed7a2b4a1609aa10e5197e58aa48916250d258b1112b5f9ab01162628a329d82d1)))))))
(br 145
(br 147
(br 85 (k 8 19 0x2152d47a0ec52f4b92fc6297e0aa5b53572d528eada86e5b7615f5b5dd6f17f532425f96343d5bb644c43abc972debbaa7abc98b15dc2c692aaaeeb78b1ada8fb92a621c9f9f26ef659c58ded775bcc5d1c21cde4497f41c7e57d6c1beb6bbadfab4594d10e508ee3849e21d5e5ed0c86c1e96c10d52158a5c97a5f8bb93658dec21c7fa1a0f4b112d3a2d82a9141578af5c93a25b41445296097a5f857c45394a58afd0e12e58a2152d649aa5ead424252d0d82284bd5692d2bca56a929a68a1a92b148622d308eb24b1444bd34c5ea5a88b050e445222f572444952d54adf) (br 165 (k 7 17 0xcd57a1cfd31c43b7e53d0c41866df14e57a8e8392e5f8444c56f9a38d1549710188a92c715a4ca0e60abd0e8b0df4394310f073555e15e874b9acbb98e9b15e458876f88b41d8e4d8fc579be4d98e23446962bf132a68cd83abc9b31d0e2bc9bbba8e4b01da2c4b64d0e4444b5392e4d91118b433555e570bd2d4c71cd4e334b66f90650d4d3f42c567a1c45074592e359366f) (br 77 (k 6 10 0x2f645b04fd44466c1d0d15a4e4794858253dfa48622376bdcf4cd83b1c47ab65e87e83926af16754d5b9c9390f75b60b1652622d3) (br 173 (br 45 (k 6 9 0x83b342f55a7e8cd83b1c5897219a8753b7c63a5c5398ed31114387ea3aee21c43d1e86dd8875de0eaf) (k 8 20 0x15e2befd77287472227e8c73f4aa31c7e33888955be83888a1adf2bd07b9a1c50cfd4b49337d07639424b9bc08d73545ab4cc735e97b4ccee42a5a4586719a6f90cc75cc3250fab22c73538c7498cd10a3b926c709d7721d2e17a1f911b9845b7d6f3f4c73ba1c6fa0289a7b770e6458eea1d1d7e14a8724c8f14a56b1da67b0b92d452b4d264b88b25c6351d7e578ac22c7337d0e1bc73538c6498c721d774b9a60c134efe7b0f6df24c635f8ec1cc8b539260c131d0e349c28b0ac7318c4599a935f90723d5e4b)) (k 8 16 0x5697375274c110f2d25a43a0c2147f668b399d82292e3b5f435bd530df6763a9c4458e9316763a66971494f68e49a66df222336ea28634d24bba8511608c1444d596afc60d5e6994e306875fb0e1bcbfa3c57c1ece162c724c2c53d63d0c43abc3f43b3050ed39bebfbd8c5c1c487166f94e62d7f43b99075eeee50ca708763e878bb798b12143b06c734c1827ed0d0e298876f8c13f4a934cdf3dafc24343c5abe8e1dc10f07b391ea3abcd32fe662e6b2b07430af2fd675968617f43a6ded6f12d5cc37ded65a18a72fe929ed1d33cd89e93d5d6e689d542fe86c3d45772aaa8dbf568b)))))
(br 112
(br 85 (k 6 14 0x20ec52f4b92fcbb88710e5765d4729d0750e9651d494b4bd41e261dd4716b57ddd7e4452d5de4217aa4c94a4ad3354e52158b046097ab5) (br 87 (k 8 13 0x56a0f4916483ca423acd314c18398e3f083a2c5bad907a5d1c31e36272425890719d43a59675dc41d334196c738d91141d77162a0d2c66c6cd61629946d0717e53972c11a2ad45a1c1f8ee5388b2fc5b1ad4ba388b46d9b296ada362d90645ac422d828da0f412371d4392c1837746cd618a63d0c5346d16478b3a8f4b11ebfd6c56d1e9b10db3c6cc6571074295a08d429331b14e8b26d8e2b56a5c8b15e91b2659a22d7e93) (k 7 14 0x12d2f4cd952a19531bcb11ed7a0fa5cc4e5a88b04b515222d62a594945411ea929cb9a4ce51f4c8b912c8b2d6a1d2c50ca94e6928fac52160894d3c8726c58af46299a90cb63609d549725a962a599b4919a58a96bd8389688ea1e87672eea9d2c96a8b0548622c717a96a222e4a725ca51dc22d5b111430ac3fb5af6ad8977312f2d6089924a90a2222c8312ee64ae5ac1548c12859a3056abf)))
(br 137 (k 8 14 0x1ab2d47caf15ebd20ea592d6a9a6ab19761d6741e5a86a3a494b50a7c3aeedf24aa2a5a66b0507a4896972a0b7cb541d4d292c1a8b243dad692a0e25a5ebf48fa5a5e99262c94d514b5795307a086294f252cf07a4b44354b96297a5f852e3e5ea5a6aaacaf84e1987e2b88d43abcbba8ebf608b92f5250f695896a5936c1126af2fd9a2b64b5565f94eb5b04d528f25698c52f52d0a16690a4997a96a9c53aeebf34dbf290b695e3499aa2d2457dcd2d6085859a57a9c775dc57d1daa2b6b9adf975fc56d4f875dcbbd3c53d2dbf21) (br 142 (k 8 14 0xd5292cd2fc5a93d2fca4b36c2172cd2d4e22ce66c7d2d489492fea2c929247c26e928fd7c8f96aab60d92b112d524ab64d04a115e6382755e69ce49ca82fd589512c7064e5415467a08757a5b395059ad115634cc7334b294296b24d18d868d95499c855a9eaf34d2d335aa2caa4a5b4f25b476fc84132ad344b16388ab1d726a842abd8a2acb5b1d7e18eb12acb30b163ae4bf3553a1396397f4347dfa525394f4a1a7b212d6adafda62fd215edbb66cab53d6b27b5f54dbf11) (br 162 (br 82 (k 6 12 0x52d753349e9ba314ad1c583291ba89252a125282ae492d24b1050e96c7314d3438d6575992a5492e54d58a0a14e63a86a39ec6b2ad7f1118e24aa1a1e7a455296684ec456250e0ad1) (k 8 14 0xb531c6396a608a73ccf46b18ea3afc24d8e5ac14639beb10a725d621e4b14697a25d0761d474f96b2428f20b0720f4711ea395c6a9a247a0e9755911414bf504b118f2149abc4b49d455be83846962c72f539314d17e93d6082dd2d6b2d6a1a0e8b20ea3a966b18a5e97261d476097e69aac5c9825e8b16e9a653a0f1b57a1c6394e55a5618a63c451f2f6968296248469ac4bd354571169f18a5e9a663a4c25daa69aad5e911a224cd12825e926b9639a664a6c8385ea6a8ab446aa6ac19c847e4b49284b94d505648b9324525125c98ac12aa62907a4a849cb46520c13264a68972bd2bd2d5951fa086fd25434e53d3451b35642cd)) (br 102 (br 187 (k 6 13 0x11b28e4fd4727307ceaf52127eb4a437328290d946fa0f4947c55702484d1406cab99252b6a5966dfa491bb396b46c8e126bf2bc9b2b890a831b37d8e83a8f4f) (br 192 (k 7 15 0x47d7292ca541524a122a9ca92c120ed29aa82b24b0a9a82aaa2f571948bd35672aea9301272a0b4a2db446fc841355c9524ad853d4965258929415926895b0858dab6959832d415292ab25808df53507494b359e922cb1b356434f) (k 8 18 0x14b46ca5cacafaa6292439eef64aeb62845f8decc3ea3e304fd46d075997546d3e34e3dab7476987d53a6c356523ca72a49424c9a2908a0c6c6b4386ad9cc751cae51d5b26d1b4f9411370148526af1a2326822831b6ac5096662d6c90cae5a11a9ead32111ab4d06ca5ac4fe531b14d8dad64dc86e665c6fe1d472cc59c1d25314a5d9e934f1664d85253e49abc8dd3ece29ec146cfd4384d94953d6657a1f0e20268ca54948539639013444d98f2915f3983e7caeaaaa6ad213ebd5951f9c846f1ed5b3aaf2852b47e522d6a5b050737e924ae422d6b2a5b215848db56adad695a9729166166a5a85be9298ab3d269f9518f5cd5e5093924ad5d05655e8a3a86c1296dfa48c78f894a432d28290aa76525290dccb592b5ad4b6fd269f8b))) (k 8 16 0x8d9ecb38891b9687b5e862cad0756d1b49b1cab0c74392e53966314d54f95618f2d27592df27a526965fb04b9ad4b5a8683834d1a4c9628715c50e22a093f5065290a4c9f12633aee838cf86693638ae363268757d770d34397a58869a1e831b2963995c69a4c83d6cb610d9334c18a9f24d2e43a0f1b0c9a7c67495aa3560f4b358c148422aa62bb44990455360e2ba8ed534d56af15e9096a24cb320eaf6384f956af688a7699929b0871e4b18d91b52d4735842a1d5625ca92744b4bd639aa6fbf4b510e4d8d6c109326d8f0134572a5)))))))
(br 163
(br 85
(br 147 (br 96 (k 8 20 0x29b435dd13226a1d4c5b42f4a39ea4baf04f2c4d322d1e3790e6fc7ec6c9a9e5654d30b6302340cafb1e4cb1e3cc2b1ec9d5d4f21b83a18a7ac4a7a8cbfa98589463dd35253f6279b2ae1ecaa9343d8cc4850d8f8a952562428f7850478ee3dd5c9e57e4c6ad3686a7b2e55c8f9625d95f4365c57d3e0615eb10ee57c7d4f2eebfa9decc29439097ec8b06bd8a31012a54958e14bfa9925435293f593899832fc8f88b64cd328cbfabc4d7b596ef8b1136ed1e23f26a194615c8f6f858af4852222170aa10cc284851b5be9b2050e5f8b13554e13dbb2ecdf50ca30384f34c45b862c57669d0c3d89b69e4cbbb7284962a33b8699dd112425f962892f4a3ab8abb26772ae8b26ca330a40a1d5f5b2222bcbd4446fd0ec5c7d462125c93677146af09ca7ab8bd4953d04e43b9621c7dbf4b) (k 8 16 0x2e48755ca71115eb4c215bea195ac9354a4aa6a78c5594d5a1a26a585c9aadf42443aae899224db4cb516a5c97a5f9a6afad91950c6aa22a1aaf5bd79494651352c4a96aa2a1a2d58a6ad6f2653d0324286d0d1352c6995a5a9fa6f9576ad6f0a2b68fb7cd510dada068fce525bba242c58a07a56ac4bb699922bcbb37c5790e81a26a1b4cae6a856a4aa1a06c935443936d33dd345f95e5a9765e9c24258a2f4b5699a2a5)) (br 137 (k 7 18 0x2521ee428cb5410355daa6497b0d1576aa8a890c5aba9ae153e52206aba93219e9572bd4b9f9032f5499a854e2c4d4ef6b52caf316a5a1e3ec128a15f41485494348fb26e153d4d6081dcbfab97a8fb06ee2eb294f54552844a1a11ebb0c147aa4a31bdc21b94f8b52e7f25232fd15111270949a7b0464c26523253f4f63a1c2a7b05453f64b07) (br 112 (k 7 16 0x536222f94a51a0eaf14abb2d454d4392a52968acca5354b52543888dac6f29d0755d1fa596511e50c4f494ee43a3492a73419097712da092d46a1d07518aca9e564a753d45a98851bcaf29ec6a5c9492a6b0d424a1a963ba6e43c7d62c1092abca355d11147292aa92cb582bf1656254154d823056a5db24445072655e54976d1) (k 8 16 0xd1404a7ca53721b252971f092a52c1252a52250e3545350cae4b52583881a3c92daca5ac6add5c528874e582a325b07a2abca2a82888c1544fd27aaaa3f4504dd16b6bd94581ad76d94a6a8c8ac95f5b26d7b28b0350e5a2b32d4d51fb18af5445d8b657a072da7ae4628af1a6649725f9767bad8d152857b173928cad3f52529e7e2e43e92257aecdf2d47ea5a8890a5ab145d96ac9838d32449d2d5671d0ad5997628c8ea535b295771fa1bac656cfcb323a96a9707628a32c52147c9ea6e9ca6a2349bd4e5258d5396b158211da19dc875f888953969378fb04b9182bb11f60976d36f890d9494a33570f6839832d1669fc7d9309))))
(br 159
(k 0 0 0x0)
(br 61
(br 67 (k 8 18 0x23b3937d4d127b9a6e83a9ec3ccc2427eb05256994f1323a90a3e11f495826997a5ca8c8f27ca7152bf899091a210ac16997f134750799892d3e876b069b05af4d96619a9b8392747507a188ea0f33b58519a64797ec13f50789e2c4970a49539598d5b4927a68b3838cd25a8fc24599ba83c74668e61351d6158e4451e53c9e86425814754347ed620ec0a5acd47d774854f14e599a71d1294458e4dc9e077b0b95eae681a9229b4f514a19fa83c265a202839a6a0d1509889595157753e7a40ca7a132d9c9090dabaa0f2d9b9098c859b174f5149695aa1a2309908c12f43cb348b32439a3c64a6c304bd4d9166491ed306ed95459c8c934e9a7e92d2f4bdc0d85a1b1c52a8aaa85eb4ccd268661b70a2b4a937e3f33afe4e355074645257760e9b273f6262cc6497e59b349d1666497ed314381a9296b1e3b5b) (k 8 17 0x6fa94b341c4b59a84a3290a3b5b2b6599ba8386e335333f4ce4597c29d21476b6a1a662b699c273629c374cd761728ed6ca50a3adc1d734cf16e39cc334fd2ec92a3b435ccd337ef623b7b99899b3509cd91d4a521b58b934d0914259b16cd22321476b64452123a52dae074f2d6c586f8def68385ca13294dd211aa88c76b6335454851f2531d81ddc334fd539222c4a73751d29466ae4b36f967474331dda69b0d5494fd29d07b58d328d07cd82a49d689928499b073f57634d3621329486b713))
(br 55
(k 8 18 0x20649f461c2c1424fd40f0640f36a3206c7173518e629a9cdf093d6c6e9839b14b60e2c2e736c58cdb351825a8c33638bd698c737cd33196c3b5ec206c13758b08d355826386d46142a3259a631cd33056631a2c6b1a65e94e28c55194d223cdf34c66304688c14b57aa322c51a9cdf34c9631a6c354675190940dbe334669bab32ce8989619b4c669ba69b7d3628cdf26cd637c9d2d4c9344d345888b74b3294c5a9f4314f44dba52966a337d769f)
(br 49
(k 8 15 0x50d13294df15e4e9bf070c70c1579a663a3c60d0cb618239abc8b83d6c5f98e4251d14d5e83dac0c1478a63360f6b5796b5f9acb30ce0a2a27af64ca6afb5925445192ce0e4252731dbf4b052ab4bd639669b0af45857966cd324d14d911264fd55d0737c444df6ea0e4ddad7622cbb26c5d93689e4c891335d8af4d917071075dacf161675716667374444ad2955e5ddac70a8a84a2289c1c84b7e9634c991779350c8f0cd4751926577072b6b69f)
(br 43
(k 8 15 0x69a965b5ec5320c3b1ac259a26484b639a657a2ccda0e47a6ca5906bd87635936331a60cda729cc74d89612cc75ecd326caf45ecc2e4a50c1244a5509a66eabc299be284cebf3594ead8c715b534a5298dd1fabd161ba3f0cd1fb1c8f41ca74ddac19c73089af4c9449bad30cd345126eabd36224dd0dd295aaaf1ccbf26cd644c1f82fa1a8529a86358e15150944d1e6fb742133355d4b2592d427363354bb5c1c889fa839bea55d8bb2bcdf354d352c3251f8495e70e6c9084cac5218e8af89dad169f)
(br 37 (br 79 (k 8 15 0xdd21c4cd136eebc435dc6fc1c0ceaf5dd663749997c5316a6897e8b1a22359a8729a2d5036e9666751866c64669fb258388322dbf4b0c52d513344bf4596314c6ea1c1948d6296a6897e8b19d46224a5475a76b1219ca0e9b9be2bca929c5c962df2d4d12fd175b17765d8351a0e6f8d5264a69baa337cbfb58af2fc41d5e96a8cdf1cf3616a6fb75072cf166b0215033386e4190edf29c40d6383966af668dd294df2cda656ca523da29b14d2cc3e8f25f14c529326fa2c59a128999a8f2388f53847b74a53b889a12c52c51909984b3444d4bbca6e38b460ebb) (br 165 (k 7 19 0x9b1421824494a831e4a115e81b75620a757a2242a06b15dc661e4c2a0ca1a088ca7b1123e88c94fd46881c4d27335aaa305fd948a3f51a49d132e4a72ccbf6ab765316f2079b2d2509baa6ab78362d4617cb6398a14598b235366397e5991f5bd8bdd99c6697a1ac83639362f57e53b7c6a8cd514772f51192a2707) (k 8 17 0x162579724b5825ea8c5e982a731cbf0a7518862f8c11a68ed0d136e96631cb3339be2bcdf83aee2bc629a2355412068d2c58263a8c6088d1a3835194c16d035197e6399c5f98edf1826f94f07ad9af2cc6737d075dc284af40d462bc7716703298a32fcc7338c1839bf5bcda2c6e8e144d09d794544d1db4aee2fcbe30537ad85ca8cdf34cc729d4a3569a20aaf37e0f6b23aaf8ee28cdf31cbdbbb5e3f4df1df0e2ccd131d1f2f4d3cd858a3a6fa0f5b6ce0634e2641e66182a32f4cd29cc724b9b1628e98e3fb98c137c6fb74b36bc9cac2889bf5b2c70725283ecc23aa369e4ab0dcc6f96683ccf16182d337ccd29cb931c5398ebdb5a6c69a06899330a0972cd2a6c64851d4a5078191947666af37c2255ed326c152afb1afed66b))) (br 67 (br 193 (k 7 15 0x1ccc70dc6393edf41c818a541c8ea06dd22283579be2bda64f97f6b143d794a59aee8988cc454d584fd24e57d0c88a066714c8195996a3290a4edfad859d0d6337ef60be3b83548d385824731c3b13c36a314c285035198e5f96667a584251140f5edd5a48fa4ac1252a1a6f5b536d68b) (br 181 (k 8 17 0x4d463cdd1f182a6a0f331fa2f5a653c4c474549729ba13635151340dba485452428fae71324289a8b25608d54451d4651f50d3728b2537d4a18a494b160abca726e0e8b1110a341d5e81a9241ee68b14e52a18bd1296e8be60a2e7222c539bd6c5f9361b89e5398e0fd5e2bc86198b91549f324888aabf31ca62851f0a1609ba374a1a6aeecda2d4623ea337cc741d2c15e65244a726dba44862abca726e0e344dd41d063b1aa355a631cd32fc4cabd1217e892f862972af34cbf26c5491a6f972c76e8a9244b910635542af37c9b34cbf60853085469bac734c9b27ca1afd4a1296098a2859aaf26e0e6b) (k 8 20 0xc131e672b5465f94337ce625aa337d074dd6c11949cb75b51a0eb9a8689e2c47a866f8bd31ca70c7278466741c2f08f6397c771336fa0e334d85093c7710a3b8cc224bd17add41cc1172608ce568ceb65b5185ea8c5117cc141c032981993d0719d661466f9aa5fa245139866a8ca7324bf0a39ca4a7ea0e6fa6c7619c770cef61395797a1f50d8182da6ac1375421da8c4db7c92c1c57a065e94c732ce9641c6744c83d2d43358c72fcb30c12cc8e278c12da8cd7ab62f8da6711f285296e98252b7c6a98a59c1d179b))) (br 69 (k 6 11 0x7326ca5384af0af15f4d56c1b95e89b7489a948e26c5f172708be4dd3489d6cce26d4e44e0f6b068abc47ddc7e91e5dc4c8e22689374ce5380783) (k 8 20 0xd564c6741d5eb1d4d1315e3337c20d5e5a9726e82d60eaf6286ea0e52abcfd689925f9bf6b0d533452b4507226709dd5e6f8e79b099579be2bd1137c57dae0e28c7723c7110c73529678b15e6f8669aa4cabcbfb5dec0a323dba2454a5991c1e4b53246652ed7072f94e2942954d92a227ea0ecdb063755b41f160d97cc1886a9c4c14d0aaf3b90720699aa74f44caf1dcd629c330a150d4bc1c1cb339aec374ce478ee2f8d63340a13383e3b8bf0720f5b2cd9a68abc334d133a9c6e966bb0eed320c2e4c933b7ea6042abcb323d9a5d9bb0737c662b6a69926e9be671ba529dc1ac7d28501669725d9bf07089434ce41a9ed69b))))))))))
(br 169
(br 85
(br 147
(br 95 (k 5 10 0xc9384af1bf352c54b2de770f6ab9bf771bea18dca7) (br 137 (k 6 14 0x83ca50919b56d2b52d5760a0e0bd1354947e82a6aa296b064ae110d608c192a0ec920e69eae94b44648af94a32d5) (br 81 (k 7 14 0x26abba9637b14d5344d334ebba3cdf18b52cfe298d3498b641abc35572579c2528be08ac5344d529b0e1ab2b47c2fe2d5bbb95b176a5ab653172849013e9c2b7efc7e294de770abae4e1294bb1d4ad628abae4e12949168848b04b56aa5c63c6f60837b44a15c96a5dc6f5e98f59c6f2af7756d4b629bf07) (k 8 16 0x92a5a94c7d3516a5e95ed313592aaae108f50d824ba0ed120e4ca6a8e95e5696ad5182ada0ec91727095e4d86fe3c5720e6fddc66314d534cd63149e34cd51a65a9be57dd776324df34cd53175a16a6f69c6295c9cddf3e2bc535926894abb2d42155e5a9a6c5c88d534c2bc9729f1e1f8b53788fcdd8b4ad5bbbdd7069513950d07378df41d432ef1ebb86495cdf16a6f20e6fddd2b6715e14c7f29c6495c1b8a777ab9571587e15c3555e6fd4d3fddc5a9be0e08326ca7609e45294ed56fd2c5495e1c34337c8fa68f623cdf1ed77ad83729c57a3c7b4b8429aaaf37e0e15729da66fa6cc520286a4492a1ae118a6aabd82b1))))
(br 131 (k 7 11 0xd527a828c1222af42549a7a7f291a25a9aa182c534460b5460a12c994c4c344bd5798a4d99234460b262622651a22c10a360af4c5325c32512942511628b9315a2524a164c745c9665a97a848b516d9319) (br 83 (k 6 12 0x14b37c8ea122d5c24b0dc37abe4742e5be6acb5254af4e2ec7b14f8e0d55c9c32d4a51db3d3ca5a6c25a95e9c3fad78f2af5f609a25a9ab13) (br 59 (k 7 15 0x4fe8aaf29463c9f57b84629a664c249b1a25f9296a99214c375acf69fc4c44ca392972869254e489b05a25f8e14952b4758a30470a8a4e9368ec95924749b6988ca56b92948fc743ea32304a994c4dab7722651962c78a34e511305a21c2c1648af3851d62855c535c97caf475aa9725644f164f93614192a7a9fa3b1322669caeef871c28498a8fa864753650ce14251d5794b4145ea3e530fc849eeef37) (br 75 (k 8 16 0x1132c4a3226afb444b5822ee4a9cb24df2262c6b7b06c5c4ebec50c5d7e263155e273548995e9f24a58e578f0a691526b04b53f4df2c6d52163e1fa609aa7b29e89a8c60b7e06314c937d260b92d4d16a982531826a8ac6aa3d5f7712537e064ac9b0a6c5ad68ca5713abe9c37d365ad5e40d11146305bf2d4f5351825d927290a6afa791f4669625aabb04fd89d9c30592295be2646d474a5172af6a8a5dac7b55d052c5a255d4f4758b37) (k 7 16 0x17711214a18e95e70a129f17e2d8be5e95e81ddc475be84a866f35e0b8a63d91d53dbea18af26f1e18a699ac9327a27862abd63828306d6c5899fc5793689a3c64afc9ea9689d7c8aa7c84b7eae1fcbf14c7b50cdf1be14c9b7092b84892a32a4a5b8b6ad2b5ae2757d39094751f14c699ecdf18a5796a5f992282a5a7e9ec4c81c7d82699bf57bb860a2256a86e15151d25b1353ece57))))))
(br 61 (br 79 (k 8 17 0x41d334ad1f050a3e598dc325766991c239baae958bb47d2e83ddcd3ad6155cfb06df5ac6e2fcbb0b16f8dd2e1be5fa56d3ad7373384e63a94dad334b6ce2ec5d866df59d4e40cdf2cca312ca2dae0f4f1375d85557950e6e8691ebb2cc6e51868aec8e4acce19c474deae8397c9ea829691f59d5741d46334df218c93849ea5b5b8183464b5729d6737d771314e6e8b10a1669bab92cdbe68866a3b375dd571dda69b) (k 7 20 0x34c93a0e17a2395a6992e5394f63c9c49d462317c53a6d1337893a9ec72fc938bed32b886a0e28e932712751c4c81cdeeec7d6c046c725c9b29cd36fc575de9e1374e5433c911849434ea5ac735496afe4e2fe277b17e51a068f8e149451af669ca51da78462f8df47ca74d8a35ee276b029c4e1faeecd5195a5e9ba6492708ca312c51ddd8e25a3cb35513261f8aebbb1d7f2b)) (br 79 (br 149 (k 6 13 0x23ea31135d9be6984eddd6344d0937d2f5719cc5847aeca334eee5dd1337d2e770a3bb8cea7e1c37d6ba78e1b1aef3705deac93a784b2ef16aba26a7) (k 8 20 0x26eaf2fcfd2d4df1be5fa0c6facc598abc953383a8c13d33c1d3949450a9a285129914285107225725ab7c1bea12d46f3391e37c8f1bacc4c90aa7668a91be42a245f1bedd06723d9ab3648a2d5d77115338cd2c6d6499062f82c5fa4cb34af371dca76983b8a133abca7374a568a6c4de221ddbe5384755ecd324df83d6c2d4265425889928e1252c9928dc2af6684b8dea311525d5ed5385722d5ba20ea6a7292a225aa96673544b8ee83a8d2d6284b942b188a99ca33f48a4449ad2d3aaf6899217c4b53d7e41d660297374cd43839a26729ad519a99b5abcbfbd83ca4a4c9a26eabd366b08f3f49937e26a18372bc7e9154cdad431c35737e6e24a6fc4d4322a3f6277761cab9fa425bf373b86fd3d4b26d1353925085669a229bf5110a657a6e26627572eea78f284a5ab3a8d2ebb)) (k 8 19 0x2b8de2fa2a5999c37b7c2cc9d649376395f0708f638dd5794e55d677b08cd5cc741cacb4e44499496eec7a0e6acdd4347d5e4dc9741cbe12e4c9aaaf13ca334c6999d6741c5190a838aec7a7a263342b9779ba3ec707731e6ed334e83a26a74d8b1b1c5799c4f2fcd311f63aaea318e5385769a6c976b13757a0e53d19bb8be19a571a6639bc51a6e455be83dde4e20f294fd2d49e262d6839bf3719b2744d360fd5f083c9d37bb907af96c975b07762aae5a9c225c8f0be7719d9a5e9ba14384a5a3383614d629baa31186725d3c25d4d18a6f519152946f47915a1c9c5354a448939ad2e6e9fb63638a319c51b1c4b55c2b8df2744d4e16c6394e31c77276ee04b93ac6c755c7ec7a8c93d0d7e127a6927bba2acd24e94a9ea2a94dd1112b54a6ec25a72b))))
(br 175
(br 73
(k 7 15 0x286af37c0a7578dab645a56971465991d8700f4b53544e3645ab767056359be69936770732ce361ce5645a9c2ccdf2f4d58d9164dc1c5495e4056a5984392e83a26fd1414a4b184a26a91c2b50a54392eaf6297a6484daaec9294b32f5be2568729c7769aacc7)
(br 67
(br 99 (k 0 0 0x0) (br 85 (k 8 18 0x14f23adf2d68f91f898a2ca43551194d3c8f9fb1337e9622729ad8a2cb45c98a6f96664c76876714396a728a8a1b864a8ea5222b1dad96b45626182adc24a0ab68ac4e566ad8b4ad1d2c6a6ab68995b5365694a3aa3a7929455254752b6fe1ca592e125535826ad2d6347cfd579a618a9ca9e70a132b1a24297a629434b2571f518a3256a12bd1fdd8425472b53f4e24aa6d2d6340f2621270cad1e475bf772f64b515476b6b58d52132d476868985262670c969707) (k 7 17 0x46c3b26c8b28618c6989d9310c69d6ca1a66a52ce3646c76236af35936294d3324a1a3e69b75151fa4345d9c889fa6f9161227e952c5334c98d96651a5c34cc90ecdd849c2096d337c519cc3b2ce362bcb3358d1314c934cdf4ad1b459378725223a94c6c9b60e9e09292d46c9a379b2b6c9a3783a58669725997a6a9931b26e3e0b925916a395ddc6f87325cbd20cb328e36359363451707)))
(br 55 (k 7 19 0x37c95a8c34ca323cdfcd8a323cdf11f0625ddda72578729f672b68d9162374b50dbe26d67072561cc4b44d764d92b26da6a711f51895ac689a8d2e4ad1e22681ddd6326d4fc989591e5f53c9bdb88f1b88f2b9be4b5034474ec3913b3a861a62312c8f44c9b5394f44cdf24b4b25b4383aacc7) (br 49 (k 7 16 0x7717d1d0a53b92f1312f4f1826fa6c4babc8da568987137c9d0bf4d225152ceae296ada5647a9f2e1cd2b06f4f26f0e53c9b44ece224dd3b857a276b69c5299a39b7c66a271b15e89d5d2e0c55d9be8dc744b59309206aba362f89635a96cd0bb2cd9a5ea6d1383a7cc7) (br 43 (k 8 18 0x478e2399bebb0ec83a6c8308f37c662bcdf359a646ca71be97398af459379b23e959a75391b19a849c39babace252829ba5e9a2bb20a5eb7ca5b360e4b14552c95c4eae0d65346cdf2ec834b85da5ece2268daaf352af2950e0f6b19215e8fd2c57a3f132991e52cb12d4c16f860b8422e86bdad6af1434aeb38b092b14bd3555f4b26c2d6a5d04e192a329fa5a9594b4ae5313ab8a5abd1f40c4b91e2334b57d5cdfbb92b23d93172849c21ab4b4fd5e4d96b52d3f4ae27573b8a1a96abd8ca5c4d4f26d4e14f44ca644c9b47a5d43b391d4954d29f5b5ac1c28ee2d5b9fc4d570d52f63262a22384df92d2c8ea5aa7d0e0eab) (br 99 (k 0 0 0x0) (br 75 (k 8 17 0x1be999acb328cbb56c8b2ae4d53da5a2646c8b2ce3ea7e0c6fcac60e3645a6695ecc60c68ddd0755e36d9ab628e5646d6755c2fc1d7633053359760eec5344cd2ed466f88dabc89a8cbbab8af44d4f4cd1bdb92b55f4e0d52655e6b28c8b2eece83dac1dcafa0aca58862e3f1356c44e529f91f9ca6a384af92a0f4b10a889035dc855192d2bcb6d3aceb5a0f4f2272b629254b5354a481a2257d2c60c7c2d95f4f2272b6886095b4127cb12e51d6494f3048f22c534adbe11f2f91fb1ae452d3fab91eaf1724295f4f0b52be9e8fc75aaab) (br 83 (k 6 11 0x2ec3c99a56d4b14b1b2592b41cbb199cc46cee9b0e689a568f11b26cb1669aa689a6831928b12b14c5b52c9f20ec656c47cac83d2e26a7936ab) (br 131 (k 7 15 0x2b6b597c4951dc5ab71352c17e3a96d0cdf53ca0a72047ada26bb58d1b226b5ac68d9ac2fa6c8330673a7889aecb3ab82fc75150bf1b156c1b36c5ad68dd3ce5b06199cd63a1859557524bd9ac653d444669c3251572f66a9cc6e969f) (k 8 19 0x9b32670889ab74b47d2bbbe6c14c9adde3695e0c89a576b068eaf13c5b562278b6ae7eb5af64d4b94249b25313226a2a1377a5ab614a70ddc5f958299474b4ac8fe38e142484d0686ab177cd95bc1ad668d935ed6b4fd1311f89a8a849c25291f64cbe4fd5e384af9aa3b7726d57b717762d13c18e1256ad909a5ddc52d46bfb2627f8b5359352d2babc4c9b55894a5713b58fc37cafa59a68fa5610c5f29489456ae52d2b23c89870b0499649fa888e1629a7575592cc9993aba6652d2b14aa2a127095ea364c8f0b926d09a58a59fb411ab2964d2d89a7e95d5d579709bcdb06b58505454fd1dc5b26cdc4d7b5ac89cad5b28295d0d5623650d6b4ad1355d5c9787))))))))))
(br 142 (k 6 16 0xd13152e53a2b394953541c3ba0e53cfd5b58cb38d38aa7e5294983d0c8c862abcbf34cbb37e2258e9337292d3aceb193fa1c7d13) (br 137 (k 7 14 0x6a8c5384d1324d392ab68cd0505326519a612e5dd0e53b0451b55092be97291827e96a1b8ae4b897a794f53862d2e0e17a57a42c134cfdb38a72bd4fb1cd43f692a6a9e58d5d1de822b8934b94e182add050529f0e2934d416af2b0bb8ae3052f57a0a6b1f) (br 112 (k 7 19 0x20e51abc4952ebb2d49b95a504a32bc851de4a848bd40e1a505374e4b98aa3e484a395841e832515b21426b24952b4251515b219a8871dd072974123e819ee5212b46e24b3a9651d959b095a350e3388b0410e770ee53d5caf44582bf10d4a494a4b4160b248f93a28d5e29d76d1) (br 132 (k 6 16 0x1770c934eaedf93e4dd394fd3550d2b4676e4af4e47d2bcb91947d2bbb95ca188fddd8a649dc95a7294a3e46464cad1fbb860b14c99ba1c44521223294d58a64a5c52d9262a8707) (br 92 (k 6 18 0x82cac416569fa0f294449489fa2aa5a86a0a231f4648192e53a6eaba232b6a9764acdf4657e5e860ca45dcad19688b564d648ca3f630d52f4d18aa0230622445575253f2f451a0eaf24e534f) (br 143 (k 0 0 0x0) (k 6 20 0x111060d2e9f2903169f4b92a869ca6e809fa9a95725ec653d2134eb24869a82841e9f2556d4315b90cdd398889aa4ad18a86164aa4d2d0706ad2d374392e83d3d0394a32af14b579929b)))))))))))))))
  · exact (br 132
(br 141
(br 103
(k 8 15 0x2a49ea4251ab44b92647893568a94f857e3e4292b556228baa5462b44b27c875088f23ebfaaa8ea8cad2654ac511e4291f2148f24d5a2b454a3c996291321d3e2b54224249ab48f2854ec9095aaa9da72a96294e42b344795749c488c63da5d424858e2453623c9126d4a12f1323d5a0972b5c5392b4914051f51889ab2c594666a4220932692beadaae8b95d4ec115a0af57276ada27274798e52c6948513294284a918d1ecd5388528442d951f44d3e24e2fa4ca147ca551ad4a58399535745d4f4dd4b1366b0ce422789b214a723e8f66899c5cc747ca7519034ed114dd0eb3)
(br 79 (k 7 15 0xa128699b2d11193572665aaca2d6ae88da498a42606529c8cb9991595e1cabad37d15a242c58896b3702aac4b52bc6f28c6591e519765797c28d625a97643988b12bc2b334cb162bb4b847b14b52b437d4d5e6aa5c66286ac42c58a5aa44a9528ad2fe4c672c529c62b35122ecad8ad7d19) (br 175 (k 7 12 0x13598ac5592624bb34284a76158252ad22945295489989ba872626e8b4ac4a74398c5899a609ba3754a5a95a5d9bc5184bcdd33b986360c93b28439a45dd94499764da9eb14759650d37888a728eaf17) (br 73 (k 8 17 0x8e91a29546b532cc92b4536aab9852b2cb5b4ac45799656912163552b54a0f64b94ab1243410b564a029cd969a19a5aaaf553245ac0539988b56ecec93afab7aae2b4c92593753d064de562b54f12e2b90edf131374b6a715a2b7421b24249ece692deabeec66ce44bc7c4e6625569a244ad529ba4b2622b54a6e84c25caf2956207e57ac4f22d6424a8af25d9a29caf43a0caaa828892131d2e2b54a6eede777712e4c539a79559594d4466e2aa9cb14aba42cd324ad23a4790a56ad6776b) (br 139 (br 155 (k 5 10 0x98a5d62374b58eaee1fc971dd76684b15dd673b1662c577110c6cb) (br 110 (k 3 5 0x22252cf462a1d21) (k 8 20 0xaecf52755c9ea4e94a734f0f74308728d822f8da3d8df5296637c50a1c65b34a32ae9dcf583988aba22b11a4889ecabe249ed969a2851d0d241a64c9c2898a85118ad544d966519554ad2e4ed4355d4e2b33b59c5367773444dfaf13d476769ca529aa4e998b332e862626914e4b946a127677276c18c6cb18b11aae944b942aba22658875193d5384b946a13066955c19c9755d465db2c5894711aae6c55cabaceeec294f50d828a8b3182c486955d6d4ca7288cc585456ab91266a28cba194395aaf8714d9ea4eab939a794d18262a1c65942a5326ab7d08953ca7aed6217631ac5961435540480ac4a34858229ca32c4a55a82d5628ececcb55d9369))) (br 90 (k 0 0 0x0) (k 8 20 0x23cbb2cc4b9365d9665289c15a3b0cd1b81e13a0c774b8ad1dc8e2f8fe25c5b1dd1e2c58e2c4cd59ddc6395e398c123c99598a929c4cac53626ca12bc60a9cb64c489314dd3344bb048f26c22a8459efa228be63a6eb33d8b1658aaa0c7519b1d52a1c314c11e4b12958e479065d8484675999657cdc2da9cc718f27438fcbb8fe4198e2a43d9326e9824da6252b1c448c5529521399a6eabc325628ea9d0e4b1765693663966528638be50acc7720c9726d6234f7363d972b37f52c14e831d6aa9ca036723b374395c09cb115d2e2f8ee3f82ba5c3f4198e31d662cd1e14d58a5ccb23caf0229eece638679bacc57966a72aa8ea950e6315a589764d867598529364bac4a72cd0e6f)))))))
(br 136
(br 98 (br 139 (k 7 15 0xb1484a3a8aa8a9313162112b148cecaa9ba96c9c4c8914f95625ca1588dc30499b8a4241132389521aca34892c9099e609ba98a925516254835dad3b32d225f07b27c8d5188927ca95f8a92660a1b5991074949ca958a9494a5a1475551505a48b22c4da276cf2ccc1549a44e4aba1a8e89a4e1fc9108d24cb12ad4a6092ea3959962c67687) (k 8 19 0x32c558b3d8d9f67d2c25cc765a9655d4cb584853e51b674731c9615731ed6cf12c6f54ec633c25ebf634995622c63b3cafaacd9aef474389339caca38f66390e55d0c5bd7f33d8e58d21bba8eab849ac505484cf52cab8fcec52cab58a424ec65a1cab33e57371575ac589ec6f9d905174b1a38bbac657d1d534f8972958b17caf5595731ca5ddd474ed9f032ce8fa7661d1f4ed565a52151495a63031312a68a90d2c98a3f6328b6fa39214ac7b0afa3aaca3d7d3babc4ca584c73619b075b15725cac5954151aaf4b679260fa5790e90d1d562c45fa3e9cd552d9d89351cab52ea727)) (br 110 (k 6 14 0xbf17ead2bcab12610e51accbb52a442fcad2acaf2cd4a36a6444d4b48576484a359912a11218b90e1d43a91a56ed5a5655850d485194489465daab6545556c1) (br 96 (k 7 15 0x2d2a0d74a908a3695528ab2dc442a8bad35ab29b5993ecc45f836ae2489f52b2ee638511598de41f48d54cab98db44688d5290e4daca6591739d24468fa428eabaa2a4c70abcada51d2b2454289094c4d4b11abf22e55ac6aa429134a521a2a2a17e469635551515b6ab4898cf9588d5063e59545908a5234ae90254d54cf5055a5548551599616633d) (k 8 19 0xa2cc442ed4958bf31e626532abaa0b9d0da113655f485415454e51d32e444ac852ee638533ac2de56d0da0db05634a5409f4a2aea429451b52b55d4aa112b55cdf528599b4fb550bb5288b9666d2ea52a05213ecf420542588b1ae87f28cc716289946a6e354a63489828bf52d0531ca38a8b12268a11258b4b050fe63a9444d142fcfea298f151e8a3166892c50a293554552128a8aa24a2aaa908fab12a8b3196449671724ccf48ab40f64cb3c8d17e9f24d5aa9))))
(br 101
(br 139 (br 153 (k 6 10 0x12c9b1823797ea517e870ee338a530531263395350e07f4d50cdeb11164b90ec90a5244cd314be2ecc94d8d9ac4c53250e9f) (br 149 (k 6 11 0x122ad314cd1225099a4dd55465625aa944b5294654a891052851955562202b12fcbb668559c5a55a8b12ec55ad4a164cc4324d226256d55629ba5ac10a15a9565698315) (br 157 (k 7 17 0x1694c45f9815749e669762fc3f9f0c12b4de5d8b13150e670c15594a5f89b25d5a5d860ac4c5294bf2b4bb2aef65dca2ac51ded8a525d772869ccc79e245214b5450bbb483e30a7a3bdef86df18252a622f8ce2aca54392e3aedc2ecce238ab2ecee2c4ab2950e244755146d4bdbc10ea5226864ba9a9cc9c324c5304ab3b8ce294ad4b97f57) (br 181 (k 5 9 0xbb82ad2aacc51d4a4d5ae7372428e96955537bd89bddc404bb98a3b9f62f0f43) (br 185 (k 5 9 0x12d4a5274dc13cdf67d87378a5438ab28cee2b4874757f43) (k 8 19 0x47d3549eeea7afeabe6ccfaaf5f2628ea429ca4f872726494a5dc149498261ed2a68c18ad553730e5fd876ae4e49d4f5dd874df2649f6caf849e4ece20369545454e6ee24464a9b5563d6793f2c4a49ed251fcf91f4bb0eb7aae5dd9757c9cdbc9ca5296d5d8730fc72f8c3aff9f71c98a736f253574d8b7b0eaba7cc39bdfe5254393a9e14d5866294a7aa1e7db313eff2869cd3d27cd82d66260a2b3924f43262b498231a5252d5f575328ad5931aba5225c94d5cdf9c9314770e9386094a82aab5733e5f8dfafe4c98a3e90e1c3b91655c9e86b7e2c9bb165253761ec24c5294b6ae2eed5da53757cbbb7d8b2beaad5cbbe1e87830c1456528ea425c6629c91f829779b89f2ec47d3d1ecde4c5151ecee2b4bb4fa6c262aaa6c9f9ca8aa1e2c8faae11ddc3259f37ade33d3ea77b)))))) (br 127 (k 7 16 0x91183896b457ddd4194a5a325318c87b305319085155db5d6d6350d394563b3704999d971dc874de428c93794cec4f9364795e304b169d873387f19c9ca96a1a76af9bc7c2bcad2ff7e2acbf2b46e45891404c92b6ae163df89345d0f4e2b4c92023395a64d5d1dce92923b4354f262ad712652954c52d5f12286c12244780e5f90ea5456fe17e43b0456aaea5456ea2ecc9a68c14c67327) (k 8 18 0x1b95e9f37eaebb92e06e9f9b98f530c74b537a98df632a74b15763d772b953105b1ddcaf4baacab9870dc4715c7722a52a5ac7cdd572dea7aaeafddd5624c5b07e2b98e5f12c3753c6318e6f2aea72b29e6fac65ecdf9b931b78b1ab86392e931bc5dd2eab8fcec47ea64dd671dc96b58f643ccc27d0d47487af95725cab53d4b09657a5ab1a9e8acdea7030df139dfced263345ccf73b0cd2b5214995f4e31c535395fcf73b1f8b129a8aa4f1e29ab5324a6ac4ad17e5d95a6496225d3955cdf498af3b52eee29457d0d4d4e50e1635b0871bd0d4d06f574e42bc971df1e1f8af5316a5894d55e7a21e961dcdf12cafa9ddd5727)))
(br 111
(br 139 (br 149 (k 5 7 0x1374b45f97655cc43190e5d956c11766097edd19b15) (br 137 (k 5 10 0x5253d4b4568589ec9b5d97f3b58c96d7c9dac651c7d27) (br 161 (k 6 9 0x1664fe2c4e49fa4acab9dac32526439673b0a16099249aac485655096349c732ae92166649fcab1de76bb) (k 8 20 0x56992609578b29298a8e94a7293e6c96aec5a551bf8ddd9489176ee46561b795d4b5515bf3a1756522496a6f6fba8bb29555a6a72515555353951f865fd3951f6e1122a36517489bfe7d39d5864c653dab8b4a43494e55729b3d4b51993cec334c94d9762b4c91625495a64a4c4da1cbf0f63b8de4daec43aae777b28e9ea6ebd8b28c9bae7c1667b2af3f7f1934d4e45597f7b1565f9269cc9e7645dcc52557989579ca529b93d465551666ec753126f6f113b733fab4e45f97655decaaa7ab3d5e76afdac4e5271af16bd95754d1d4e537b583155a6496254a4c530e6972cc5687e969269b21e763055613b5f8d68292a7f2457763)))) (k 8 20 0x10e53aac5698a98a7a10f7715b6755e424e65a8ecec55ad6ad843956a5c8539243319da5a50e3b470b12949caec8f2fc448ada694a939da9612c9b16c908b7431934d4e50e1533da62c9305561925896d8326c6312c6b52c4da733b1765f9212450e519ed530f6989824857657aae8f2702bca6763195696abea3a2a2fd5714d9da4cab93cdc60962598c12cd56162569933b2ad271f24e3753156e8e479464b93109746a8258aa652b0452aed572b12157d159b889294dd456569f256294b12fcbb0a764a56879da4f13))
(br 96
(br 161 (k 7 14 0x12712d49cf649e6f3b4cd2b47c95a2a9ba676b57d5303b9ed764586f599462ed4e1ec6619a9928c5d966519eca5324962ecb32fcae10a3b97f6b4ad3b43c5c4293b454ee278fe0cc4f2c54e478be51d3b4dc8190b271294854242c5d0e21ca352aac93a96589474e501244ad5191e1224c9568728cb1598ad2957eff) (br 171 (k 8 14 0x12111f272fd130b144ca54d8b32fcb62ccbf17eb1294f61ed161eca532496958974ac4b16c338fe8b16245a9c2c676b331c5c164c93b8fe5391e10a5ab24ad4d88f2f9211acb128d221aca352aac5394b5a5375064207e33d2d3d3589b282a72959a0a7348fa99234a51ed7e25a56d43274ccafa5b2b256a5c7d46cf1565283fa3455e2577156599ae42157212e8b599c8f1fc971dd462a4c528cb32959a1525a947012b53920480a64a55f89b2acc51569712e672fd62ff) (br 156 (k 6 11 0x17e8f99a51c5c66946ff0991ed7e3599a4b51f51b3c9394e4b9224d94631cb329ca34ca1c98a1a56b245262e9d91786a062764cbfd178fa56b112747d629ea9624546ab) (br 181 (k 6 13 0x4dc53666a7a6e4dea65dd652cb4d9dc5c4f53b4d62f0d27729262a5a6f151775069ac794da48b15057712cab9dc4c4ed0e4ed9e2848555cac4ed4190a6a94a2a4865703) (br 186 (k 7 15 0x25acddfc94a8e8b917c999ca39567fa3c96942a311f3391e51efc9d9fe8bd4c94a769bddc4852d46d943fc8747915bf91351d0445466c7d21bf953c99134795ca3a429b917485299dab64cd214b6264560654d3b4dd478f9ec47cab25a8fcec99c5c9da3f773d88fa06ad9ef1232501b293d52ca3a9850d24dd4f4649c489a093b40d2147d634d) (br 191 (k 6 11 0x559fe4ecff99c7c1471f9ec5d15226a4a7a449ba80cb45658aa2b12bbacb21276a9a832b09eccd218ba5a8a93b4852d89a060f73b276ab26689c5cff9398b2c693adf3b52c52aae3f4d) (br 196 (k 6 11 0x11747c535fea98cfa394733d0e25abb26d2b8b99cab2a6998c5d1d7b8990360565ad91f44d2745f767b0cf198c647cf6bbabe55aa6335fe8f22e2ad2d89a4e958ee3fd471ed172aca5d363ea3) (k 8 16 0x89a7a58ab49ab250126e93a268baec89a4e8be746788aa0831c5d6223f3b2ad173fc55b3cf633567a98ff33d1754c554a5456266697e316427bb0849e76a39ed533fc4db3cab1533dd845645ca09ed655dd53282b2aeea9d347e21cb119e55a2ea39173fccf2ae9a7b29e9c23e95a4ecd67a424ac4bcec636ee264cd274ad0e534876ed5624f2159ccd7f843cec3da562959a9090e35b3cab57cffce8cd59c6296aa6c84bba7713d3a3c4cd9e3d84b1ee26559477f88b2ad2b8b87523e8ba0c2ad42ad4069aa328eaf9567fa2e2aeeeb28ff4dd17a991345cae45d5b44cf61623d956a99ff270f655abe58c4c66d472c6971f2f6a9c5e9b93))))))))
(br 86
(br 156 (k 6 15 0x8ba6e24e4e37657570dd9391752e6e45e668aa568ed246e9bd2257d33d4d375419386ec9e5233e568ecec9ea9a6793d939272c61a26f29376568a93d8ec0c8a8c74aace59d46a58919e9631f13eaf) (br 171 (k 6 12 0x14b18ea51562657e5798edd27655a96b356c9e94b2c54154e4e9b92727e6651caacce524ed558b8ab2d62662cab28258d2e3f4d) (br 176 (k 6 13 0xa9aee9dc7d135154145d1522f291538b98e4ba533323f371212fe6e2b89361cce95ace52459c7c5fcee2e454a5293175398f43) (br 181 (k 5 7 0x2a69dc5ca4a7657c4c4ee4294c0c51e06958349ff490ff3b8b98f43) (br 186 (k 7 14 0x8f0bd9cd5d9dab699890ced1fbb9172149347f127b2669ba2e9f1014a91751a0b5311353e4e8aa528fa669bd043e94ab10c957c8babe9327ca5bfce623f4d23b5b14242acd153e849ac49916247a854a1665b214932852247cff52c9f2ed5f43) (k 8 18 0x99a6f71635010ff47eee4cd27a093ea9a3c2ad424995e8fa8c2ecb12fe4e8f9274dd1f22d2b49abea394715c7f192a74dd5657c5719d334ad6729d3e2c44795f270af93ddc8ea5299d1c8ad9dfe1763765655d24ae8b35d95293cec8ac7e2f431fe6785b1fd2131cf60d242a068f9eca624f415dc9f54d1e49c932bd1f5192b17e57c9c3fa4e278be4ed7e4fc5c59e76a3a564f9fe4ee2e6719f2fc4f8ba3e9995e9395c5593e8ba9c5fb1e87a7055214f65dc93d049f4791747d46588ab24286a3a2fc932ae4e2ae3e95ced5f23a8aace2bcbf3264eff0bb4acaba48a9575279d9158fc5e879d15352e4e9ba2e62d3752e3e2ad5f29655bfc49a928fc5e879311345d2b508a5d34c78f88f6858b57ca3abf438195f8922e5063e3fd179384ee2e9398e3f9992727c4fc5c9393b8b99c9d9564fa0657a9c5fb1e877f))))))
(br 156 (br 71 (k 5 10 0x2a4dd31491059cf4954156a21d8a24d1f64867926b527ca72ecaf2059a99) (br 66 (k 6 12 0x19e6761c62acab9a768f95f33162549ba62993571927f20258ad4375522c902910a920482ac70245cff49d5b4af8645d2bcb8c52c4f216262c5d2bb5a52a3) (k 8 17 0x3744ec938b9494ee5681dac2fccd2b86695eca2d4c5334d258cc92cd3e25cb3588cf162b33747f5711f599ba98a2b4303aa0241a256a1564fad5522a5ba505512643e8f25acc58a0d25995ec54884995e8fcc54d156972cd62a310e5599e22e7f957771576523e57a7c62c744bac532531015a9924499a6296204b8ba9e439fe93a4c49dcc63c7caf4b5465d1526e98a0d25995ec5488ff5882ee2f6516a6498b532068fa7d1d262b14c99c11f679a47726d6a4392a55926668ab21c79628972cd62314b32ad2223eb3149146354c58a3a8ca9707fad4a72c59a62a241a51d5a8894c58acf034aa4b328cab628955ab745a99b154c9c424d2d8b9fe99a3e23e48a62c50fa2ed2ab118a989565db244c5625db35327b))) (k 6 11 0x15351c7b21d33147ada56a5c9cbda96b5bfc3144faccbf2d4b1b0e498ac5a92c6bb5848a0b315551595c5c5550e3145e8e93e49c9f5796280922ab))))))))
(br 127
(br 150
(k 8 15 0xcb2d414ab52ad9625e4fb2d7a51c64b0a924ed4b2d4af2ce324654998a82d550c4bd414794646541314cd2bcb36aa863552f4ed4b9c93994aa449c675db569d8571dc6721c5498a599563ba5d27232a48bb2ce628592a9612a9f1234fa3aa0aac55a84c512ab50be3da7ebb659694fc1eef623c979d936b33148c912b56ab2455a86659294e54632d9a9789dce45f947314a62e45d2f919634cd232c694a971f908a4a632149527818aaa529109b25d425e96a55b2415eae33a2eb3a5ebb8985196b3926693aee2ac115255d924392e4cccdacac4a6aa6b04a332e429490591a4e1eca332c9f8ca3b01)
(br 138
(k 8 18 0x9fa4ea6ab49390f2f292b0a62d51616aa9a4dd1f97b345d8dd3089f4e45266e4ba4ebb38939988af2d459b56424dc871ec850bb24cb8af4a59ba4e4dd6acb28c2d4b34fb55424e4dd272d54089ba3e6aa7d2f49498a433944c65430a32d6725d8bf4e49f08f5a97e57ab4bb9084871aa0ab5714e652a90bd56a864864a16733a4ebb978bd294a924aaf6691d14510e6e91a429f13a274978867f4faf44fa3aa51174fa3aab2424a95e27c9333a2e93ab42a65709c633fa4e338f637a2e0f6138873745d3ebb65b4450852a865232a4a3e9a224325374d116626d6a559645e95651884caafe678ee518bc909565a9463d1665a9565192e722d45e9465ace4ce2072950423d372fcf621536cf11aab13665956bd1a245d3794a955a07f26ea6469573714281a5d1749d76c1)
(br 129
(br 144 (br 96 (br 155 (k 4 5 0x2cc2988d3da5ca39dcbf) (br 165 (k 2 3 0xab21c97) (br 185 (k 3 6 0x49d5b53d4744d1f) (k 7 20 0x59d774bd1f51d271634ed7759d5b4353193a9e49c8797a2658dab5ed2f8f897a3f655d54d4d68f6923ea3ebc97a8e9384e6af3b65d7751d274bd1fb4e948fa8ead89daf6b5c950d10f2f44d1f51ed39b27621e5e2b66a15d75526839128e89a9e97e1c92a628993197a8f7d)))) (k 7 13 0x11f51d3b49c5a89bab592689373dce43166244966568f72f23e50676978ee4383dda573938b34c66f2504baa55a49d1347e4a979428f15222c9b23d2e314b1334f64ed1f4dd6652d9ed524aa49a250897e0d8b52d6b9896b218bf25e9aa3b31368be3d82b4f7375aeb610f2f49e9acb)) (k 7 15 0x272a2c94a08ad5d56752d2f9c925988ad2d459b561a13a4899b2547e0ac9262a121a89a0aa9272a295a66925264ca922a2ab55250ca44e99a9ca62545454e45798a5da5ecd8e8c390e66c960a12e3b90f252b626d12969799a2ab575454b89855e2648a5c774e58721d37928b14a4cd9396a11e6717e772265fa9648a5c9ca1c2c5225ac9e1ac1))
(br 144 (br 96 (k 8 20 0x55c8f4bc4de4a5268a9a96a1279dc95454d4b5b9931344bb08f2b8daa4c050db29451669891e89a1aa0a973bab9a424a86ac5363f90e4591e5f880a3d0d224c52fd6a40556518abc04c9c78c921b01b989daeb012ae48c36ca0eb01326927714ba69579a86a3aa8a6289ad5eea1d4c5b596a14962ed6baa9aa2a6b0144d31314989230d6a848b54c5434b5b0a5ea108797a7e918a5c9d3f48e029b94f2af3b8bb2c51d2fb19255352f2cf419d84db67579984ba5f3b24eabb9a6e55d614bd4d44d29346971f) (br 101 (k 8 18 0x58d5d4d2af9f2329bcc53f2aea69614e5572266e29f579d94749e5e49d571dd379fd6c56d4d4fe778313955e6e273315353f9ddec49d2f4eeb6a69379fdcc61c8955e6e1de7e176aea733167d5b5353f9ddac6aa5e2d4c54153526b315144c44ebca8b8544927c98ab2185da0331369272fab61b45f64e9a49d379fd2c10f01436964146295e87c3b4ecba7e3b93b5352f4fd4b938adb071d9b8526d6c1cdd4f4ee2f230c1a653b2ae3e47e0a4ee022af1f49c5fa68558be49c9d574de7f63) (br 106 (k 7 15 0x23e498dab52cc2b49f6296a2bc71668ad59aa45a99a912d221e824c49748d7e6690d5a966b104c99a4692aaf27cad262b15f99e11e86c8ccf272b5cc56a0c2669a4b1276b58d64dabd67010a925491274ad2c4b534a3e2d4ee4fb246489b314a32c4cd2fcf617e9f9ee4619a1e57e589ed4b2966b16256a2c9b4b9011d48347487244a9314ad26d9e11730e049d14553602b0a326493ecd25c64aa566a1) (k 8 17 0x1ed891f5411a433d423495e49aa4649543daca4fa744c992b52928f931224972cd621575896b055b5353493e8e89dc7c9312668abd5a29e98cec93524a292ab2a6a49ab51f3dce43d93e34a3a47d4719c57a5d271768f92657ce55a8f1425792655a0258d6b52e72a30bb2d5421928e966a14c95721c4cc9d379d88f4994b8f95721b2751d4f4dd1f569472f2760b32cb5646ac6ae2c47e9784db24ab24c9f2bc4b90eb312e57aed1e2ccaf0ee8f95e992991f1dc932bc8f95e49a64ba276448da991334d0bb31562689933133cce2c4d13882c52f4ccec5f9562a4c527d1e7719e5596259c7c933d85f9667b1663f93e4b26cbb29a67c7caf24d5a26d6315f6b44d4725)))) (br 156 (k 8 19 0x2d34358caa92e67ceca993b488b65ac8c4ed4955d3213daaaeb6963557112b5658a92d5ab192aa5a555a9a8e55553a1ac66457558d3d8cc95292521ec9733c5a922c94a4a4b06aa3249797ec1b48d532e330d0b19d90d4a6871f0cb5251f64a5268c74477162aec64c5964d8c111260b2c7ba9a8caaad29e8c13253d04dd8244a629b2ed7a5d53d4c6929dc062e97917948abd7ca4aaf555a64a4ed29919252655b0a329299589ba5acc44c4cf92b24494dd2d48f989930d0afc3a2f234bc64a47298298b5ec93b4e8ba5f3b52d3524660b45318f8d14a63b33) (br 159 (k 6 11 0x8e95f6b28c2d69dc164a9789789d5c92a2691a3a7724a97a528ed1d3728692a5e98a9a948d519aa8c945d92651cbe324a54d4652f918a1b2cbb28b254be3b27) (br 162 (k 6 13 0x1253551d13b47e4a40529a69aa971dc609aaa1c5c8ed1d3711fa4a825cd334ed2f94a629aa02ada4649465a4b0154491cc61a56e3b27) (k 8 16 0x10129b190a3356324661a94892da602a90a0cbd4d28c64b563248d4d50e6223aa0d0c67dd602b520264a6a948cb2eca699f3b1aaa6a5f5b8ca4632c97d6cbb8ea3ecd0a1a8e9ac04d19289ac061a4355b9895b4ee5291a8228d0d4a5318fb0425f294944a55992b4492c05521623485dc4d234be8298c3421e5e5f864aa55d2ec9789a462fd598bca457e6a98a5292a4701608c92c447e4a8ea82d122e9aab2a0a468fb0451d1d929aa60c059a1232bd1d6a983015accc29a6eb44c14c64a8092f28d43192c19492986a463252550d2f8e82ecc994b0498b562e9b9314a4a9ac6658cb56e9a518c9405aa62d5592c648ca03230d5496028ca530d1aa65a4a10f193452997c764f511826aa3e97894a0b1347eaea3a6e0c19496aa88c998c342a6ae4a687010bd51936649761a264d34438af2f658a68eb47404c96ac664f4b))))))))
(br 128
(br 87
(k 8 17 0x52c6697a5985992c9781ced3317a4ca624bc9c096270fc5757d0248865b54a11aa8ead4d14c85f99721236b54b48d8f292b351a10c5f29c975897a1625ea6435a3c589429699acb43c8cb3abeab94dbba6e19a5ec6e62ad8be0cd8da9e7e4b853d31b3aee4392e63a6f1b2369dcfc4fe77394b64610e66c6c6b2b6a7a6c4295aad91b4957f9f8aaaa31b446464bcee4e9309755c8759e361624a99a43c6e6e2833759e66a38a3b2cb3c6c65a3aa3a6e4dccc32e63394b6469f1965d90d5a97a2d4bd2773f17d3125e4e48539139939aab5345114b5252f646ab)
(br 102
(br 139 (k 8 18 0x5a512218a2bb8f64ba9ab12a4b5162c12cc27e720774d942b12d4bf2cdbe16651a845992f3b276bf276b56a82f86f4d86ab12a18f6b12fd0e9dcc54d25d9632d3b9184f676b18eb555d5451464c542d560ccc26d432864bb2c9292f3b2eed21625ece5455253d285290c7872537d24aa1a7a50d3365a777360851a6d3b4ad9e0bba9ce5574cd434ae624e54391c9c4ec9b143b9a84776a85a53760cee4a4982d4b3c08bf2ced631cec4f983436f845dac9b518a6a6291ac4a1162a32ec91ad4c165c849ea52a6925476762d6729994f55d434cd1d2668e8f49dae6616febbaceab95c6099ec2a632729b75aa832eab3349d2bc393d2cb4313951475609aaba975a6d56fa4c545286a7ce44dccebe59493262bd4ee6e13ebd153651933b32e471b) (br 145 (k 6 13 0x4b44ed2d2856a599275e843accb129c53ad50a2f492ac443a6e9faccf71b099a364bacca72fcb19d9212431da48a4a7321b2b5451d629392e5f96acb122bda662caa132d2d1d642c1) (k 8 16 0xa5a764993e324c167c84a3a76a9b7c4e5259da524395b4fe8e3559e25c8751ccf8e8bb2fc2691e68a1c7518c6f4a51d27e4ba4c60a7292b3e432728e8caa64ecc1475534c64f3317637d4332d2543aeeb58d54993e3059e0a1678f66496259b5459b7ccb8ec0c25d626097a478b15d966196b105760a9aa72a4bd26eb3475334389b2cc873788f0a1354ae2af3b3390e9bacc509524284151af44d965538574bab221c8f25e9a51b0427e93ced59479aa51ad51d678b34c42768f354852854e29cee5150e9b850952c14bb3ebe07d2867e98ac4bd262b5141234d528c854756a28c851ed7acf498bd28ca72ccb55646a9961dd9533e9b5f0972ccbd2a6bf294753f1b)))
(br 142
(k 7 13 0xad214a1354266aca1c915897e4cd232cd3fba91b4cd3f17f51b4a7425c368f27d2cc9b589a210ab14a4a1354d148d1493a36a4aca22ea3a06b34fee61aacb594795264613a569423e922d520775596d3210df32d925197f2d25a8191b4b4cb918a15983cb3d232cc679669946522b5)
(br 147
(br 67 (k 8 18 0x1435a54b0a5d558360a8695863ad92d2f66217f5b62cf7112232527292c642422d8c13693ab118264aa4bd4d89d2857e0f7114951b32d2e09125a1a90a5643536c12fd4f3b17a5492e9302456289284d16597a649450da48cec5091e94c84a5c35824ba6218264c85195d6eeab09d25d965f9925e92128d331434f5259da3769125b4a4299e6c444f25a702319a39123695e1cb48f231a537d28a2b292a8f459d8a728e86b18d550e675560894d0d4758d335566317090d0d822ad2121a90d0d962f4cb284b129c48b2a3a90ac18d8368b64888f26d8f551d623231415e8c1508a12143a90abd2555222c9b5385e92aa96397e1531b29d214959221a90a84bf28daacf) (br 62 (k 7 16 0x27562519ec58a4237d1b495112f4de146c12f4ad3dc5c1b4ee21896358b62b87e3794e479beab18e930bd51a96ac92acf12115653ac47925676a0853aae8e1e454ac52125646498b11565390a50946c12b4d1254a918298a32bb12abd8b8d52359e91) (br 57 (k 6 11 0xa92b67acf48c6b22e67a4721123868d69552c86a2e4ed1751d23908cfaca96284a72ecf23592a91) (br 52 (k 6 11 0xad2a4bb1ac952f446cde3da4649ac48d99667a8c46d9e86d2c5892a5e890946c12245dcc4bd8b8952f6462f59e344c733d2691) (br 47 (k 6 14 0xab09ec3545565556092e3593346e631709ea42c12249752e1a4851f3b23688c8c23d5acf176479262733b504a594711558c72f51191855946c14c52325e2e12347ab59e91) (br 42 (k 6 12 0x28d8244a625ec5c53c8c5aa4c2556a6097acf21a4e5119187725cad21a2d8d698a225e9bc35a1a578b8a9cc489498c92b59e9b) (br 37 (k 6 15 0xc145cab24c4862e55cc4518f6cf2da98c8c12a299beab1ec8322cbb28cde24cbb3b8c1254a3344bb5398e15d4128c7b3559e91) (k 8 15 0xc1274b510d5589dda62e498c13259f4548c565214f5834cd1b8b91b446462f59f3112a196b115c7b2f6462ea4c9bc6891e4717a589be5716a305624aa9c91996975583c8cb58a43234ed262f49715558a7a908ba51b04ac889565214a47928ed3312322f67a9092b238b853946c12b4952a4a18d68d92ab52f59e9128e8b853aad176091798851a42c12f4c9679214c5119193d15649c84499e44a8ea7b08f5594e5195a6592ad51a22ad333552a4509318cee6394e55ac5222d1568b99e2ad1733eb22ad1733e8a2466f2467b2accf9883797b230bd3788f14cdf2b8cb4b8a153aac146bd378d518cef170a3609524a8a15a97acf488dc8ca2221a7b1b4899d92621ac11ad318b91b11e2cce531446462f4ad678bb26c4594f230bd9da4c1b88f238ae24ccb6f94eab07719ca755582989112f4cb91c5c6a9825eb3d2241))))))))
(br 77 (k 8 17 0x2924fad4d516698a92accec4994d5755114d5dcfa67a6250dec15ed24c60b570b3286feabd8e772129a565216086ad54b3286d25653d17b052143793eb5356633316555d8b4858361d7d4cc88cdc5ac9358b075f8b8c12ccbd3559e2c5594f4549665e897589ec2c4c196a9e92aacd562eaf9bc4c9424e992659214e49d589335487f4cd7a2c54e87262931214f5825495a6497acf9dc6ca6a824ed5b9ea66a8aea82888c6d3b51e964f54b414a5a0b3b9c93b5dc5fccb9dd1c9dcdd6d9082d60a8da7a90cc56f9689096b1b1214f54b8dced334b69f2315743676af890a5a9490f3ba383b859c850e498df3b8dc0c9ea765493b9095757ccf2aa285552ce6e45eae52ebf3b8d882a7a8d942305694154d35677179989dc6e0745) (k 7 16 0x234bb08a42aac486d2243251a485bc921576b2414452050d21672b10ca9290a82a64588b1a2a0a9d2849ca069692d9290a82af427dbe42890a8293234ab658b1235822349f2c532b5027642a1ccf48d4e4e94251c6c50c853360890ac4a1658992256ad5))))))
(br 130
(br 137
(k 7 16 0x1924e96b314a53247851aab195045499266ca4d19992923ca3a2847c0e7e4662a96cbc4e99a28eabad69799f512a298a74b493e9799ecd999339f9315065b2513b99a7e45c8727d2f2632d40d3f64952a084fa46a99486ec5c8727d2f4fd158cb7c51ea297abaa293a4ec9d92a629592914b62a7aa93465b11)
(br 87 (k 6 11 0x4855f4b4ab24d3b0b59899a4468a1bf3151465d3e429f8d1968cd4e62b2309b66eaeb39255348f37ccb2b45154fa39364bace9f91ccc4d91f25c7755825ceccb51d0e50d3f03) (br 102 (br 104 (k 6 12 0x26ca925cbb29c4f94a5397a5da7e81843af4a78aa642c4bb99a5a8527e9097a4fd62a309f999468aa061dc95c85035889f2c576cb) (k 8 17 0x5362e92a473304fa25960ee993e84f932cb628629124ba64711ee4a1972f47c48c5d461969d9228fd1d716fc845d9be629969292595898a4a9f1dc938fc0c81a569994990d049da92628277535a4a36fcc62e2caa6cc543554c54bd4f99933958b313b98b7d2b4ce4a0cb216d2a9cc6473913113e5da56b19993b1629899f33277234ae7209b97a4a6f88bcc46b47d96b10774c93a5191ea7049cbd2345c9f4cad4b3132bb9091f48e2a4948517a5294e5d96a9948c649fca44991e37d2f628dfc28dfb68fa33d3f23c9d2ccbf92892c8497a4b3345423cbd24e77398c8c54951994aa445d664e9765883ea632117653c9497ce52d4787d16a53a247140d321f44993e45d0347d36b1123588a981a9cbd22e4fad5bec9)) (br 82 (k 6 16 0xad1491652931c894295636b2e8ad1264a2ac4514a92765e92a564f4d15165a8ac443165a6f9326e89689f8a922bd534c7315a25a881a6745545633122b19) (br 152 (br 67 (k 6 17 0x244589a2519662f4b34ed2333091514d18895192c0c32d624e91e4c9465399e63966489ba6898b2118a68cb515) (br 62 (k 6 14 0x1230bd8ba5e958df91a1b390df48a07451624e91a3253223e4991e3bb2522629bb210bd48e7217b39998b132643190bd316731112288b4417a5594ec9484a34891a4e98a68cb46893b15) (k 8 19 0x11f40d1113e5599e49d8c6493921525589a24b6233b1214c9216f94668d3c2ca6a1662ac9344ad4652759225ac95e9ba4e45a93adf1765aa724eb2ca3588bd2c6220db2117655c55a29b092b457a21592224c95a83691a30927212d56223e26cab29d92df264a314697c64d10d2b167296c45224b02462e91a5692ac486b25039c848a56b1374c50da4e996c9908c9a28589126e98b39889a232511968d13748d2249d8a9542f4bb6f99645c5719c7b25ca308ba47396fa669290a915892f26cabadf034b515889a25f0bb484a72d479649ba0db210f251ad49d58a224852d17663c55a20dd3153224a4a5190ab10bd6f90ac934496c45226916a8a9ba40c81a5a916486397696a44c5889a273))) (k 6 13 0x4651153d254a4b194ea5aae1f4b38b8975354b8f94b91c8412ec932cb32f48d0ee4bac4f61625a97b194a4c9378b12f4b343ccc53e42aaa7a86a6a4365229b57275974e64b030d192a7b2d))))))
(br 129
(br 85
(k 8 15 0xc5c450d48464a522829bc850d9daee256a61ad1160e8f271629ea421a2954f460e8e93c85221dd112fc74608abced9b28ea7dacf61825d9dc6f158c12a51e2ae53a4f2518267c4493b552211e3f8ef5725d272fc4ca38c92ce3a304cb4452b474608f61f91f3b93860a2292a9e939ec60a3e2687043b0727cd87b89af6a58bfa9ed39ec15c7f53a9f5737e37a3c90a5a94a4a8eb7e765ed4b11353eaed3a3b3b5fc9da3edf32eee056b04bd88a5b3b4748e8cb588d64ac9ea623b3b337134debe9b1aa6f932658a95e96a474659bf31262449bb2125d622643a91d48b2da2af0891e522525824c81e57a4c982912ed1d9892d454990bb2b61a65b0652244bb3055249c48a1d136892aa5)
(br 103
(k 8 14 0x2cc59b34c52fcad10d6aa366e94e47a1c4ad47668ad4ae4e1aacd4ec5fc4d272b652a9090a3cd52b5534110e3ece53125a97a36a38879d8bf31cc52b4919385094a6394e91316622a49f2f4a72fe261223e97e89ab4c53542957e62a863b112d28d93a6389d2f4b52b54f10e4bced224ac41cc54f0768d90e25ced4a2425ad1d6749c2da9cbf12297898a12a4a522a8da9c8b106bf66b044b98e31d663351347448c85324753952454c950a0a190a2644c8b86a9cc76084bc4d5ac9)
(br 79
(k 7 12 0x874748da3acd08797a8f1312e28f132bc62b36529caa44754798ac49baa6a3858a4487989314d94746d5e4bd478e9692455d274a3d152d89c444c90ea692b252598eb371668711ea7668dd4b63a161a68f659a929eb3495c746e91288c4c4de5e21cc96f91e4d4c9314bb65cc68f21)
(br 73 (br 169 (k 5 9 0x8f95ad14c42833149e3a86ac4474adc9d3758a7a4ed6b9797f1123a66a3ec9) (k 8 20 0xaa95a9cd9d7f47498a434f19393cfd5719abfa3aaba363351d3de6d4322c8ecac96a729aa62948264b548906339aa334a13d91e56da431d365799b412626fcdd2d9085dd27b4a82b128296b463a15a47d055586868ac4a12a4af354ad10e97aee58af4588bac5142bf88cec5299a4a63a524994e4a90df2b49662e363dd045c4af296362c2a4dde3b6922264a4a86a3b559ddac66a3a18ea556c770c788b753f25e775f)) (br 67 (br 163 (k 6 13 0x5dcb14aca5a5a9ccc44be63450cb2cd9a1669bcd5459886b32d5f212b69da56bab06978cdab69da6c8f31ca929caf90c9c4c4a53756232d5e23d114bd671d09b609925e95f13) (br 175 (k 6 11 0x1553343756264a2a59c75130b3304bf31c96958326368eb1c6d69c8f37d363055b2fc8f11e8eb1cb73b) (br 181 (k 6 10 0x1670b3b392d8f2aa8eacf775bd2b18e4e6ce31c97bbade7b0fec391614b875991e47596325134e6ce256a54758e324b314c42a2d4f2f) (k 8 19 0x17f6350f9695a362fcc765d73516964b59ca7a96b398c4e543b394f273678d9ec2878b6383089646c6f2ead898a3686b2511282b2a1b5526286d8c98ce6ce16c9b31d67b786396c9b23ca19ed1b93864c6d112375558d2b9b9672ab9797ceccbb168d898c850d0a764aab13b3931346de49ca759c8b1214b6cf3b65d1346d934acb3a56c9d0c44c33b1a36a1a578723a89a3773131c3d2e5f9b17352f363191d3d91d14e9b91e6396caa92f46cdf64a3a9b0c72cd92aaa3a7b9de3c32e5e1a2265232faa89158ee23551b37c5399659cbd924ed5b8ee0c89a3a1229cc45154759666d394763609619b073153ccda58c722ca72428ea279b9590d18256d4988a5268a633908324622304bf898c186d54909bf630d1909218994b3561ac9282286d2aac7497cae7777)))) (br 61 (k 8 19 0x5ce4e98a3a898369bc5f152c715c9399c66cdd578da6c14b31336368eb06b350c8b04e2b8ce3f92744c8d47aeca198eaba6ec1b2c26c915499a62877136974dd624754a0691f592975697a3f891132468955ea6c4da958e25c52b1d1e0ef1322286c9c93c7458b343fa9576334a55dd1d23a5894ac714a669bf3759cec9085a55559cbe3a25d4a6685789dac3351d4da9e0de33c9d574dd76b594125e9e9631116297a7b1d336775306f98f9b4d9664591319d4f5dad612d4dd365d93766c8490c9c446d2aaa5b1d44e7747) (k 7 20 0x9b2c4ad245130cd2941b0adc367d3f9da2653d935ccb667c7f4da369585d91130536671fd3fb3a9c4ad4b26d4f87306324fe2c4c19fddc29d36899969592b446974716a1d8b6274a7334a55d8bb479675cc92d4c09d776bc5ac4d7f5cd670d82ecb1188ad2d8dc6725aa79b12925a9ea9ead1b21a92ced36052dcd379b04b5deac8f18d165fc9c52a4e058a0c739da9695a9d22c7)))))))
(br 100 (br 137 (k 6 12 0x48c50da44bc879384bd174d93567b0497d14b599d242af45304b58d8c130f452d6674109199ad3290bba5c6f29d4b12e879d93e525651dd3b9191b48d9f21) (br 142 (k 5 9 0x1565396632d625692f4fccf4c53b3924e6792933d3b97c842cd22b5) (k 8 18 0x1aa67ccd252af2f52d4524a97c7c8cc5c978cf3562f3928a5a97348d4b908cab04b3534cf9c9392d6331b22e8ca963049d2d53b4e45517c589a4a59cc2c5824ea727d8da7e52e662cf234be422bac12374518a92ce49da6691c850f311825a921274b5ac860a4a8725eaace460da5592e721a289aa4a9d1b497ad6622a4ab2c454af422d821dc8f4e8f25d9523056a9b208cb152608c15a9234868aac85a9e6629b25867c847127290b05312a8b130436a8aab2f417a3bb0531a28b648cbb909235a98e9b2f8a2b05312d4a592b69564182a6a1d6298ab3394643050e67a47213489da367b24d2345c60b3c5094e873991754c609635523f875f569276a6ad221e472156460a7290cc5193e9230c14c62e56d3f9dce45567260ca44fd4b9d9564be47212429cc652327))) (br 96 (k 8 14 0x4452754ccf47d1345c5e91b48595515714d890c4cfa4a64e07993c452952ab49d8aea8b492a483939be089aa65e8353d3b5268224f6d0ad93adaa79339da94b6c565355143b491b4ce82246979e6420ab4eee279989312d2a0c45214485d64f710baa857993d55214fe529109388e4ba947d276913d93b4a4c6b5823e4e3394f2fa984bc79b4cc52917b132c62e45d56bb13319485354b597aea267172668758a9621ccf909564bc46e768733d332ac2aebeb4c5e62117cd8b1354f69b0514de9b978aac5d626ad4c0f69b2e7175897b3b0a748a4251a7aab25e9ea42cf25e2b72f589aabb956678a292255dcd559da1e4f39) (k 8 15 0x12f4c44993e5599f5919e691362ad5e0f31d2750f4916a8909f33d6a2453b5ec6412371474bb9090b2908993b93a46a22f46d052ad2bd3c8d244a44df06922522c5a2893a62bd314ad356722b456a8448b1448b5643112269d976106bd2b49158cbb939be17a629ab272be7224c8d2accf1f49f21c5dc4c9193eaf908af22ebb27c8ad54978dd554d52464e57ce6520fb392ec9f0ab5a93e912946aabe32a9127658cb9c854c9daa0af9ccee360bb8dad53f51432c465228ececaf8dce48ba4727988a4a95192149da464ed4993d44a9176d4a462a6aa8e8a98dd144ee3a5795b535313764f3988844c9b464f73b1374d226632bc4895e8e91d93a268711d536e6a0a32b5a4c9f08cc9e768faac10f498ec8e42b1))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.main

end

section

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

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
private lemma two_pow_256_lt_360 : 2 ^ 256 < 2 ^ 360 := two_pow_lt_n 256 360 (by decide)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp360 : p < 2 ^ 360 := lt_trans hlt two_pow_256_lt_360
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 360 * j + x - k = 360 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp360 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) by omega] at ht
        have hpx := (tile_bit g hp360 (by omega) (by omega)).mp ht
        have hlt := hsmall _ hpx
        have he := (hq _ hlt hpx).1
        have hbound := Nat.xor_lt_two_pow (n := 8) hlt (by change k < 256; omega)
        rw [he] at hbound
        change 360 + x - k + k < 256 at hbound
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp360 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 360 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_360 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 5] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0x40420000000000000000000000000000, 0x8010080000000000000000000000000000) ∧
    ClosedState 114 238 (0x1000420000000000000000000000000000, 0x8050080200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 92
(br 140
(br 93 (k 7 13 0x14d56c4ac1c82cc51520e29c7f1bc3b94e3faacf61046b2c4e2c320e98a2adf2fc4ecaf7f84aa64f628441c7b509a3492bd3e11562cd0529374aa0b3b54d473d91549d0761b1c1fca57f8de8d9074fb2c6395eb3) (br 79 (k 8 19 0xaf15e9729240ad4ac9fea90afcc5012c55e47c932bd4695897a471b53b349d2f411348d429728d9abf15e9b9aa8aa9a91a0e3d96e2bd2e3791a53889ac6af28d56d1025d46a54cd234563e334d52bc9d1464ba9515989232ae99a372b446aa15e99a36cd50b2c3349744e9648d2f4de368e84daa666cf0e65b93a65a528386741c87274cb45b0c958af4b662ac923898b9a85492bd9a284912c57a2cd861ad3156596df) (br 128 (k 8 16 0x15ed55d45e952a50b6ab95eb52ba5e893a46972acca37ca9228a3335aa5a8bd27297a668da469535467ad42dcc31b4bd4e9946b55040b5457ad6da5d4a52d56555d2d2bcbdb38b3ad42f6cea5ce867c9d2f4cc4e90ea6c8eaa6b12a5284bd54a5594ca1269737955594d52951a2a4df294cf30d23559f41b59a618c34a894a9a95205aa5a94aa12760c337e76b5ab8c331e5a8895e5e8cd102d52d4a5509232dcdf31d2e55acc58ea294abaa6ada25d23594b52946527e919af163356d19a63e2cfb2b) (br 72 (k 7 15 0x28443962b328c9513a234453286b2c52a8a88d5ab2c2292a3c996bd04b8db5532aea2a4af8292f8a8b71f52ad106b3356a3d93d8292a19c46a231b10f2f2647b2dccbaa9534bc6bbf87b4be721525accd27a38cd2d63acf08d2f60a2292a12b2711a7f22d3a2cd6a20e3f966955944a96665454b54a5bec3) (br 51 (br 142 (k 6 12 0x1134bca31e4a133433c97aaace33e3e3e97e5984cb35429524e25dbe16e7fa5c5ba84bf578872cd46d5186468ff4c99eb5) (br 149 (k 7 16 0x4fc975351548c4b8ec548f25a904889344ba46531949f8f64492e8aa466b29c30e22969f428c6f6a8ca829379f8ff4b8da4be2a91a846396a27497c5946195152d4d54c8d5454da99cc4a58de4ba7e8a93b4fc9325e471f) (k 8 20 0x19a578a154b545518e51a662dd5e4ec14a891f28442162a1d4a5450a62b5091aa688a5c6f2fdaa2286aa5cc32a8cab28c34c62a425114c60a1acb347d610c326503315ace497ad6998b5595059d85495ed519e63c1450a3e95186b5a3e344b9393e84b9aece454b519e91d1e3e50dfc8fa66caaca354c35aa0a2845195257b544ae556519e63c1467ad68f7120a30d6a5f883a6287226b715e53bfcb530e8f630955e99e4c4b19d92f48d4d4457e54d3b3fd2e3fe0a535315a849d2fad9ed332973f0cb2d96a61cc44596a6698ecf113a8a7e57c8e8f55))) (k 8 16 0x5a9345a9944990e559465b98f8b19a4453b22b394a52dc59f42867e534bf1bd3f3da2a91d546a99617e65a46a54558e6f9574ed9a31ca75acc46688aa347963c7c4595e6688b3e866a8caf31ccab28a31a2cd4e52a1c5312856a31c8b4cca3528cd1424b9be1b54966b544512e5f943755948d0cb63a9422a9240ad47a1b47d15e639956519a9ca545999eb52944b9be668a13288ab291a17ec752898a64cf5a8f45f1d4f49d))))))
(br 130
(br 132 (k 7 15 0x63d5c5b95661b2d3b051d4d5f51ca3b34cf30d3e1464e98e6199b3164d7795961204b15693133cc348c7c6599e6198e2b74b2ed572fcbba62c730e57110bb556569fa66968a32d4bb988bb6197e27c936694767c4ca6947988cf30e5251d392ee5a47d634fe56ff) (br 136 (k 7 16 0x4c52d4bd3e56854d2d3925e9cd8d8aa315a2ad1347d2362abc62a569d93b4b6260dec597aec6295e48952bd274bf2bea396e559632ee569da3e15aaf22e46cb1314a60640d2ecf176c308acbd3b9c89795e9dce515aa8aaa773953e468f95531445a5a4ecc4c309d31662675b496cec1bd3752a9b63959234ac9dac71f5692f30d76c7) (br 156 (k 6 13 0x2bf9d5557a40a93311869126a9bd84277314f6661455e95f314ed8ea5a7f2318e9fa772d262409224b53b4fe472b123b0a7b29) (br 104 (k 7 15 0x27ea6c7cbb0a313655abcff4f977310c7989772f091234bb98cb42366296d8427657ac6bb98c1c28ccd98828ebb9327d3354663cc63f2b1634ad813ea6a58e8abc97a2be9f2ec9aab45195ebda49314bed22b6c24ac545798f2323ea397683866a7cbb9884ed765ecc65b59) (k 8 18 0x12d52cc74fcc312250d153b19a5798e99c8d072eca2c54a9a6a47d4bafa0e54cc357e5a9783e8af33c7d2f165074b68e19a9799eaf9869faa845204b533c665452f63ecd30d2212f40b1576204cd2f4bf274c308a2ca6a5e93a25d8e6199b1f959874fcaf948c357d2f17a57ec2b6cac1872b97ad6afd549118665aee2a22c9d25caf31c4e92e57a455512d2f696a2cae473126624418662dc53e2d4972bca3334c54888a5e4c35ea6b318fa0e30cbf33e275915f95a7e99a6e7f8cf334c314d6298e4e98666cac668bd314cf30d3f554ec96a7f478f92b2ecad13e9fa5656c7e52838a32bca5aec97926cd2f4bf16ac333e2749)))))
(br 145
(br 128 (k 7 13 0x13b2852d1425a8e64b9572724e8b13e4b967332629daf650d4f93abc3356ac712f3367e2bccd998af274b2b364e32d8f1d29a4aaca334c16a88d528af2742250e6692a97328cd31c9d37865254d53c8c1262a6a52d5254a5508a8b352f286aa9673d27697cc46799660cb56b1b12a68894c9c8b608c18d9522fd75354952f55e17e5947452cc5432cd8f11) (br 156 (k 6 10 0x96927070b1a2a7693c4466c7447d2b66acf1514b3352f8392f8e96d5e54b475618aad493a7e6f89123adf588dfa5aac4f68a2f6aa6a92a585318e9fe54a2abf) (k 8 18 0x2aa8ea56970bd8d9fe89a3e47cbd142c519a8da3eb54884e93f1b29693c4eaa2de57a670731d1fa38df47d3b13b6f9428fdec57aa36f4b44eccb66a5f1b17e32c7b66cce3a226a3a3edf25ec795cc44a98a2f4af2da8faa69724eab23496de6aa4552d49d1bd48bd0f658a5c8dcd849f12bcd56fe49c339529d17e735bc55b7c55abc46b1e8e09950956df25c264aa4497aaf11ab8a631b4f88b2bd1b0a9c48af5f92f4528b1512f512ad5a26e98b7d1b1624a8621628dd88f2a897ec7087234992af4e44abe3a18ec391d4ed3da39134eea2df17e89deca8a269ea636f28e4f4bf63af72d454c3aee314c3638a5314d598a274b95c446692a514ca6284c59b1b4ccaf27aa5a2adf4f94b4f4952fd5a52d0718f1fa394b18ea7c453b47d3f3fe5729)))
(br 95
(br 137 (k 6 12 0x25edf30ccf222578b537cc33344b99a51d7d2d958579bf4940d114b63a22c7b2ad3e27cff2ad77312be50aae4995e2ee9a88a5b09) (k 8 18 0xff5545455f9aaab2b09f2ad763055a4bccd30d6d5153795ca44bc97d56a2584e22f54998ce44fcff4dd96b2933818c74d56d4bd373fd03a49010d54554549e92819e551948b14c67254501b990349ed20d65099f011c5494e4c296a6acc65a4fc9733c81a5b3115151d8332ca19595b97a6f49aac753d25a989319b8639be67aa661d2c529822759f6b1ed5b2ee5e5254d5d5514e5431824bd54274c1aa94a6acc42deee4f8a5356634b0d5508fa306ab370d598cb4c3199aeaeaa8a5a9bc76564052b51cbb1866797552e8e52cbb97d546199f7d0c12acdfaadcc8ea6257cb467cde4f1123a2858f2ab494dd2d1be6098e61c44658c730e22bea6f299588ebfc88b3d4760c61926679ff2d4de4f09))
(br 90
(br 128 (k 6 11 0x19e254cd4e6769b8a34b63b274bc2ac9faac0c4bd3d28e5aa5c1c4f51a6aa3a969554753d4b65e4b53f1b) (br 156 (k 6 13 0x52d378fa62ff4bc4bcab4d62a9dcaca1a572d1358ac0c9ac1ca6a7709212b4a0683a6f2719a4aa5e4be5b1d) (k 8 20 0x8fadab8a0440a5a95a368ed846198aa1147aaa3a9119e59a2a47c84a373b32cde238cf3fca34b8a35588dd5ccb40ca6a8e97abb1f2373ba592f51c4bd6b51d4dcca1355c38cd28cccb132f25ea6a774bbe8bb23e81a7c25e5b2ae3a5d93e61d56d24eccb4551f0cf89a3a27d5b8db1246e128ad56be27ccf176a3a3b2f28f4b9b8afa9b1f40d0746c9dc4d1d2265996cc45da8e46c89a368ae65854d6aa555272ed474766e237556551396d648e9134251b4554b9890951d3d4ae6e1031346d8596d4495a4e8e92f25699a4e30cdf3149733e26848c38ad5433e2651cb467a5e9dd2e634920e2ae561fe29e5f314895ac1)))
(br 150
(br 85 (k 7 11 0x84929255074d6032740c939fe5d927176ff64546ba927acc74262b4a8c958ea9a345312cccf4f93148c7c9d94b28ea39585192b011466a92a912ee4f110d5254ff488c3304c55d8bb8e9073fcc333d3f13) (br 75 (k 7 16 0xc7344cb8e8c134b06b72524043d19c9143865cecae4a4de31a3446d1d9db542352a9ea262450e4054a29daa7b2769ea2651a4c4ad1f44d6e28d1349d4c35488b2cd14391b41e525ba7c3562268a124fa7229545426024d4a52549f4e53a4051f6091d63b3c98a52679824c4c141daaff) (br 156 (k 0 0 0x0) (br 60 (k 5 11 0x1013046f99e5498e60a949515491222d512a629aa6094aa1) (br 55 (k 6 11 0xc131c59aecdf0b388ab36525e89cd463a52679543065e32d0e89a94d52548da5e1b4c132d01518619664fa2ca36f91328d762224ab0d3aa1) (k 8 18 0x63cbc9517ab3a5ea128c619666094a6a8c28faa55548dcd46fb5488a129546d2c5265eacace9ea2627c9792a8d44e9651dcc84a02a596752cbd43a5e1ad3529495b5480a129546cdc3058a255aa52888a12954bc874a4cf13a6098e959774b10eb8a5267e1c57982639775f25e6a8af31d2a89dcd1a330c16294a0879e86a164faa522298a52d5468f41b4c16294a295aa4a48990ea50d69499e5512948b551a47089e153d1f54a2bca52a9014a9aa488c316e5e926c54d4a5252d55094416e9561a8a608bd24d8a47491255aa1ad132533518e659a29512295b551a5b088d2cd62224c6b29d2bcc737d0e5252997911424cf8992a605715a55152444cb62f6be9b949a58932f547314a4618a365c054265))))))
(br 85 (br 170 (k 6 12 0xcf88a07273fc445394893f1f4ac6fa565dc75152862b7113fd314053d9389fa44ad27e3e25693c454d8a8bb2b49f89a6b4b) (br 175 (k 6 10 0x454bd405034ec2c73195a77112631322a80c1c4ba0661d6751c772dd471f20e95a06476222bd038fa2b37) (k 8 20 0x912628aa7cad213011bf1d11dac8a94a9764ae7a589135d53f22cc5424455228095ac137c80aa4bba58952ed3d2c42b5826f9525dd2ca3a523a4392a4ae7a58891404455225690980b04df1a26faee968d0cb4a96212a912ec9f20683c0696a115e45ac6a886f9771dacaea202af3050e4451f2ed629ea561769591156923273fd03257150ad93c1c95a4e9dc4c4fc7e9791107ac9274391f9e88d5894210160c0d2722c970ff8fa5250a8c81a3e83b7c6fa0ebba5e1ca6a72a8856c7d1d41eb240d27438d52f4d1314bb588a999eb5a77113fd031771541c98a2a9fa7693c4c4893e56c7e977d1be5497615e5dc751faca7a4251147d62293271fe81a2b2927e8aa9a9c93f1fa5dcc898c137d5a9c91544d7649e02354df2ee3b69))) (k 8 19 0x16d162c5294ad28a6a8ce4eccf3fe3a568cf8097664656512722549cac63a2631b47603691094e5358fa0281927888a5c44ff95888ddd655ac2c6235f0b188a1298ced358d8b125487223594fe3a334958ad545893a548b15da5e5e8b74bdbe162af2a5aa1ec8732d8254410b1a9f97b3130424d8a4ac250166a8423e489ae7a27880a573b5acacb075f24ccf27cff1016098f4b4f50e354c733cd11a31f2cd2a10e9f33d9a18a5ea1c954bc439265eb3542650952c4cb5b95f439264f8ad4059e2cd077f94737cb32dcc113252962bb275426f1962dca94f86d3055e474262b780a3a5698e65a573b11b1accb5bd7c4ad6e40d275325243a7cff11b5693e59ccd8e91b80b3d2e791a2849114f4952c55a4f8d1212cd254b18e8cd344cf8089f3fd7654cff13d88a135595898a1280b3466b04669624a8c194b2d428d))))))))
(br 96
(br 145
(br 148 (k 6 15 0xb0c55354949eaea2bd8a92a2a4f54b2fd21444ff4551f5691147d1541dc49291141d1f56dfc9ea0e92d1cd29115497a5746d6a9219aa4a49eeb0122a8f9ff2b) (k 8 19 0x16141c63cac88ab488a6266c04839154fcff31e564455a29689d0449555a0c5449d2da0c6c95a268dc851f0d18998693c445a98a92a8e31e573126a675b91a4a14b51198c04f3790237559d95e5ea268fe645797a9da3f474ae624c555889479084d55e50a23270c75797a88cc492a6a90a4e88cee022aa8faf2a3a573122b112ba68c075213557c048d99a4058d2255f3147f129911b92a7a4953d6255aa3a562ca62abaad12752d1b3e941604d3554f599888ad51d2b4b6c218aad51e422ab3d2f32548602a914b46c9d989328fa26548d1284c5889815cd3b29663832a8a6acc4cf1147d07a3892a6a7fa8e89d045755315d3c98aa988a5e953555c68aa8c442bd8abaaca9ac855a19a6d574d11ab21242692421ab212f555494ad348e46aaea9296a49242334f2591aa892a60369))
(br 95
(k 8 16 0x176ff334af046bfc7b264db2ad7649caf568a12b6aa4c53749d21336571551c57a5b0107d314ad2855244855e56969572be8e8914baba0657a66620af33d1c98aecadb48a3a4a892b5552a6c225b552ed472b6b22636956499a885295e50b155513557cd34b54b9595fa3821cea33656a1496aa2ad7731a49575245599f411fe67b4d2d90c4c5765e14ba3a1c658cb52b3d532acbbb6e4e1566da5eb98872ee86a9c9d37a29310875493258b14a4952908a52c8ce69d4fa3976a12625d545a4a2495a42ad89856a6e80b6d5e59c4415f472ee624c66a9684b8ceaba8e43b6c43aacb7958b79b9134a4b733e660c55d97126656444cb41b6ca3aad3722265b3e4e49cad196afcac95ca5ff09)
(br 105
(k 8 19 0x9123692a228aa9c88d1cc70cd90a4a23c974dc5d9dcc78da668f86725e2619d3731e5e4bea644d1f4be8e7b05657798a8284ad23ad544d99a84c063659e664865629d7f26d2b8992129511494aea9639c4d3714152e273324289c0e8e0929a3554d94a4794e63a0c91088e1c7f53a6e63cac26c8b4ad5b8999a90a4b4797a1c3e98a928a71229bb185194e4dc4c2d63e9d94e9ba670914f03a3888a2a84a9c9d494bd2d4c5aa91b4ec4bc4c25e2651c255a15a5e96a51c6ccd42602cf13648a2a0c588a53094954547ca54565626d1f454a58181122ed7d3b43cad472949b2064ba44ad2ee26ab13716a9ac4e4214648c4d2f55425d4789aee6244e5a10e5068f1392a520ab5693b48c8456922b8ca4aaa5214667a3cc63e14233a6ead26ebb8a8a4a6ea0c85354c490cb456ca612ff)
(br 90
(k 8 17 0x23e48c24539a47922647e13474ac4c841cc6d2a1109266624c46a12295933314270b791070ab4da1257a0ca3b3a75282aea4496cae6289141297475c4a0caca3cde636d03d143a906a2696465418a13a915c6afe456e222681a43414de560ab93a3f0928f132bc51e12579d52b44d2450612accf4398812c55e7f89948921506e23fc4b9024ca44ab95b142129950ae23caf2286d2b0ab2a8881a12a1a494957481286828ad54aca922be6e44d070d248c551ba093550455c4ca384ab49a899b0caf4b64295867c9e124248495f214b63701)
(br 85
(br 160
(k 7 18 0x28ea325cbb4ecc31124dcf2549624d833d8b494dd315553d2b6132726e95a8b291092bd8a6aa6b212520ad62d25654d642ff4942455990a630314b2b349177315564e556864866e52d3781c5451cad3c912548ad84a5a1e4a92262a32c8951cbb94c1c5d952849794f555314acd250918aa92e95708140d76aa8a195aa4629e72220c8aac292a4481a4e9f9fe419232b2b51313)
(br 150 (k 6 11 0x44d032f4a70a131612889a3550af8fa6e7fa0e49cff81d1c36cc58490944d4d4454a7f9872b222c49121f4892861294a444264e81a0e92a43010c3142c584a9217652bb) (br 170 (k 6 13 0x10940c4264e9ec444195a81c7d2b4951521254a2a09793c4461c551f4aef692850c24489fe99186a923855d4393c452b1a31f44d152e88fc26ca1867fd244bc25974b) (br 175 (k 5 11 0x107212898877f8ee83a8d3f25656a029713549626bb40c8fa0737) (br 180 (k 5 9 0xa72dc84a2294ab4424ffb1cdc28d27a5d1c89a0e9baec14b4b2c64e90a4a84a0f01) (br 185 (k 5 12 0x12741d033fc424794a5652255ac68ff4eec641d2740e8e44d075d883a872740e034b) (br 190 (k 5 14 0x12b3fd2541d15424444ff4c54d41d4793a5649e26356424c62a92a534b) (br 195 (k 5 11 0x12b4a54d3fd471376daa6b5889a8c234a151c9cbb40e8e7f909a6927424ff30e534b) (k 8 16 0x9ba767fded2912b2ecfa809a25d10194872cb2028927649e23c30cb90a566d96220292ded651fe4da2444b2e97b911254a528490127681dec7f936895944da52cba5ebc9394a57915576622c5fe848992a56532c4da2509a5e6c1d5153551254932848a517480c2488a76578bab2a6448a0289329092029298a992a42a113895e4b8896809772926a62c24a9149295646da64a9424b113254af284aca65d2c7a24a62ca5092a4a3a5101658ba4487f9874b1a238a9262a025d1012ee9c202c4a34c32c696cb1064895a80a27723fc95c9caf186314ba448a325d974bcd87f9874b25288a02cb69c8895a80a241947598a7a629774a790c5356426d89b15c65a2a8d1224d94ad50ee5390eb2996c3a5a843fec64257680a561113cde480d643cd2448a028924280aa495a428892b8fc269791)))))))))
(br 150 (br 75 (k 6 10 0x1a262adc958ded511a6a9ec89d4c3a9414a5222954924f094a5761429ac24a95265641e02db2565d9aaff24a6889ec25294891246e02cf) (br 65 (k 6 12 0x4893a4d94b01129124ca988ea1a501529f450547a4c94809aaa9344425464e95257a244693a3e97a36caf09acfb0cea51531245aa6147d5288729452aeccb2bd8aa1) (k 8 17 0x15514268a4a62aec59143011165995e5198e36ca34bd425552b165012ec675f136659a2405124a46d9867529248a52d5294c5508b72cca929484912949714a692a11e851a1c9b1fc890b7a39664d8b355e0221cdb2de565da34674b196449a229687484db4bd433711e358e259912688872f457890aecaf619967509495922d50915b9b643b144bc87c286a3ea9542472023e9a223e90d249a8876294b0917680da480ca542511a2389129a8893a9aa11321db6619d4d1122d516e43b15425b0d1a4ab21c9214d549406121d52b4488935652404890bb89a3e80a434926a90c2480a9329509942ce02294fa929a2449694a490d249aa4309509bc80aaa9a9aa959222a4ea52888a0f470fa52cacbca52914054279))) (br 80 (br 165 (k 6 13 0xa6cc56d314ad33a224fab695a62de5612a490a6a4451b2ee62b0da456ac309256a395a62a1290ca48995f2f57694929b89095691348657491077f894bfca54256e598ff51d536591141db737) (br 170 (k 6 15 0x1153fd273345dcbc4464e99a5e95a029aa0edb06aade7fa07314d50745434e04989ab6d22acda486199b155486d9fe61994753161341) (br 175 (k 5 10 0xa3cc5334aca9262b6a93094a49890355e5f11252a4c5426b1b4a5b62ed572de5f37) (k 8 18 0x4c4a3c1d4313b88a0e58d338493b8d895a9ad55953512256c54b79b23651494b548dcd6624d4d5de8d5a696122349d08c34be2a5249aa8f31253618396d42494a1331584c8ac32b2c307d7a0c206b732ca79597656a5ca38a396695b544456e57b14cb9093b54c4550948576a3a56ff6691129a9d93254c6d076d8abac6bb1531b97cdca6aca88a8ea9a5e6d9712f46a85a3aa9a5ea24baa42b2a0e2b62b4922a62aa48aa424bd61484db8dca452a8a514ea94a9b09a0e1c6aa2a18b795b5612a54922b2929b0917ab8a9a1f15a5d996b28cf0e4254340d1146d21454d53785ba4ec5294d548515418c52dca53552e3fd532a6cd14d8da0edb2228dcbd479bdf42a5a24a509b6911485294d515a4935b08425215da8e568f2ff2dd2f36e6f732525e8c54d506b8935569355d8af242d4aec90a5ead20e8fd1c90c066f69)))) (k 6 14 0x8fced093fc5491162a4a688815752534522212cf54cff22a83b6cb156d5446d076d96e7faec1aa68abcb71ee76afaa624b3b4c55352521445334d5296d91b67c041bd8e5b9ff2b))))))))
(br 132
(br 102
(br 80 (k 8 14 0x32c9b28cdb29cc341c28ade548fa3fc83a1cc33394949d194c4b34723e49d1947c62c6d0755196518a55395214edb4ed473fd6a5f8539b499a7e419eca561cac585355266e1ecb369a821b6971b5694fd072ceaa1669530a65214b58cc744a91a5894a5254d41c8d29a93a52a52c5fe264a529aafa534116b1922690a53056d8829eca541d86bb17e2ca650d48c97f85528499b77b1cd4f4a8db4296b0129a99a6a8ea52a19474c5298fa0e29b3147c83ccc5a92a83cd62612f7715fd5aa646cc65618d1b4891bcee30afe46d7e369f) (k 8 15 0x4f99eb534c478d2519214d52623a9340859a3a814c5b67f9b54047d0b382a626546831404592054a2865998e5f96b014a8a0a62a52bcb562a2462a424a93d5549523690c056a5d5851414e52a3e869534871d6035515ea50e2b58c8a6d245b2bd7e2da388fa27d8b21505552060aa918a05a711f4955f529a896d11b4920a4a96b199085195e5dd4c7b234a4a3e578c29f9885aa24952a502990b529b055d5351a8d32a2b2cac674d4bb4770a2d4aecc49a4667a21427e3f050c893e9ce660a42c64fa4ad3915d828aaba96a52c656d4489f276a9a8e7fb4c41a728e93eb5242243318fa7305628850e2a51864fad602b1))
(br 98
(br 80 (k 8 19 0x8761451264b11a44c962579562ec8b55ca334d333fc9bc9cf68dd6c2acafad9b4b2a3a4c95e488d22a4a32bcda37cf73f1523d97e569fe19c832b51d5b9324f969438b723a9321c9f56d222eeb727d5e9723e8da262d2add2585092955d889adc872b48f5791f44d276fa9488aa6a0a8e96a869fa769ba6654d474ee3e7f947938bf34c970692456e58956a31563a9224fabcda28ca0a4f4918893d05534a6ba90cc4939414c63650537949555e5854de3b07) (br 72 (k 7 12 0x58df4651e43fd46579275dcb45497627d1d96d7c7fa3a988511b53196d54968ff4f9634b0ad579be5d99e9893196d04b888a13ea3c4cb1548229533bc291d23b2d28f4b2db4190883adcc327d2ab51465d83d916df2a445ad4af8f890a631f4a666263214ac5195f1f7f92b4b42bc8a5555136cc627052a67f89f1ec8710f3b3fd4752836cec4fd4d4725aff486624ed473fd1346eb63fd1b598ad2d59ed3) (br 88 (k 7 12 0x873fcaf13f5192e20c9f57aac9093b47452d1e3e999472ad3b8992126e99c75fe4ee36d315e49e22bf13e10b1d5553927d5e2a8a934986b5036a43311ec972953f95a6628eb8cc6262aab6ae3314863f05) (br 84 (k 7 13 0x4b47920cbf2d427f49565915763e94a73050ab2d4bf93a5a51c52a5b279592b94a374125a5a9410a32d20cbf94a376125a5a91f1872b8292b51e6e2b65658d4b67f494a53da08cf4fc8415737aa92b2ae8233cb396913828aac9d371865292f2b5f90711) (k 8 18 0x18cc441262a488311254c8aca8ea9298c845a9290b63aa57412643e95e212dac8ac2419087b474a3a3a2bc7a5ad04a206220a432b05d6369290d1c9f4e66247482aca968cfa0c849ca3a95a4f491666d20a9588a244b5798890518882294a25a86d2d682127a492b115c4b516a82c85325909f474832b546338da399164292e6f98e0b212e7321e427b20bad6247fa7c52d4d1d4c9844c4a8c14b5a48822c94135a2086236cc457c14b5449a40ee49a940c47730a1c695182ad465fa1cda3990a458734b9be6396a11f9ba9682c8459254310656d60a612d5327112d8e8cb2bc57a5495a3a6853f93d268214a5acac90d1d399891d46d2923a3d9c4a98d23dcc48ec853279)))))
(br 88 (k 8 16 0xaf24e872dc9344c214a5254a12be3225d5614aa15a855489b294288aaf274cc5d94b2b5fb6d1f0af2752a3c941214838f6951bea5508af176b724c9dbfd6a5f848a149391983a3eaf2d4938ee83a8d5647c51cae0acb1069592214aaf9e8b36f90729576294b30bb4aa0a5a967555b4579773150845ad4a937c4c632bb388df0b54d60e52c9d3120e52a6659c75214ae0256b0c5994256a6a98aaa99a868e93729a9d99c33acd4714ab58f855a7633a8e53842b2d0f3125c43a9656156bb21c51d3ebf898cb2d53b8db4c5295e2565d92e41a553d0fa57d54ad9d81f6aa56a622f94b3b3791d406be55539474ad4393747e8e12b192d49595b055b880c6456c1586c7) (br 84 (k 6 13 0x1873f2cc89226cf10e679be9715ebf28424ec346e0e599195292e449273fd7e9b838a3cb32fc48a2489a3e8dab493a424855f8dc059e2248140452adc83b0c82b3d8eb5) (br 82 (k 7 13 0x404a4b3289127a4b328ea84205310932dd465f98f014499d5e53147501176659a749508d4508db1e5491a89144a0385102102918c949615425366228cbf80994c2a9223681266033d105489022567fa66c2afc87509111a6a10c350a3a8123a99a4891bc881196919e8cf4dcc72fe02ad) (br 80 (k 6 14 0x13e45ddd2e55ab69f8f683b2cb330c59b4c27e0e1452d4b9664889092a82adcff1d420c914b96edb1b67f95e816584b9764fa3adb2bd7e44d852932729b21127898bb55d276dc1cb3619a6b5) (br 78 (k 6 12 0x2ac2dcdf44aaa4cc144c986bf05f2cc3895acf36d22122ab1bc692dcbf234db31d1211e5991256b3cbf2ecdb40532b5) (br 76 (k 6 14 0x34c6faecb71a65fb1ccf0ff449660893b90a499cc4796656a44569a59e5b8cf2bd7e5d84492eb72428db3d8e12abb2fdb6b5) (k 8 20 0x46d9e5d98e2cd86b50af6596e598ab236b32fda66798e0975b9fe408972bc9b6d86da6d56cb12655b4c204aca8238902ad405313988fce420547474742cab4d2cf14733e425fb1d6a891a66382cd3e49956d331d5a1865f98eb580a546999e6189518c931d48112e8eaac5c505484cb9888227c9aecb0a2e331614e2449131e5055555a6152141e02cf166389124ab6c59a6265aec1460e2ac8b27d9e59b0c9b8ad678a24492a59b4d6a91)))))))))
(br 136
(br 88
(br 82 (k 7 15 0x69942ca98c4bceca0a8b0553430c2c9f4719887d2b67a03eb3b69baa76b6d05454f60279131414a1626ba2c8a3535024aa24475016397631caf44d7e58d5d44d1d698a36a8af2ed87192322fcd32c862466ba4ad64415866a98aa9) (br 97 (k 6 11 0x414bf2acc50c5215056f93a2631941576639ec41662a69426d0aa32c5590c5f57916a588715c671dd275ddbe10a8341454a358f231be8f98eb3) (br 87 (k 8 15 0x105284d31aa22b0a42a8a40d39829425658b3124e8190c2fca1628d34292a61575596322733147d1382a241b48ca7495215a2829a64dcd3414ab6291927cab414d35d97e9726e238ae33a4e64c9fa398e18e62933a718a5518abd36882b445917ec52843249d4746cd331c314aa5e9b44e18a82e9c9c8c5369548298b8d152bd1a98d1541ea8282ce4689965e98f1917a63aa48613f472331d0fa62aca8c92a82ce50144855b550521495152c52fd2f23) (br 77 (k 6 13 0x22d0365a74b32dc82a8cbd12e59aecdf29a5e84ec97689765ed55752aaca4bd2340c9cd144b9765ec4e0ad3146db15228497438d31f89d31956d5) (k 8 19 0x9893abf2844e58e6f99653c8c4192eab18e6594f3b15b2250352d7e539472f097272d328daa097276324cab2872252a6284a90b1956499224821aa62a8cc72ec95258d31be63c8c6d224568d1aa98a8fa5d312a8a326e33b4c20cbf6392e18b234ed636fa36518c569a1cbe13a6fc8d31224689a6429aa9734c746998aa288c8b2549f5595151d3d9051e5592666234c8737ca94481ed3e5594ed32a4df49e4634d2e0b27b0bb3148c892088c952a2ab34d1465d8bb3110e6f9528914b45a4e54c8c9611636b4c6897a62a8c9d1a697132bb2a84eb44c52fcbb17e62b7d230ced316e5f9aa8d9be69a1cbe4ec69d3434cdf274bb2fd3ebd8bb311168924f2325cd313036b14ad6993125632828d31e51926305448c549cbb4b8d332c972a48290654b16462150525482b156691)))))
(br 104 (k 8 19 0x2a4a131462aaca72f455a326993a4657663c7423ad3569165189925467ab4a32a58e08541662aca8ad328d7a31c975b91b4bc9f5da6c549a62a55627cab2b4a32757a2ac27d53a59564b51d81a8d5746c975b8699773e9ec2f60a3a98aa2cc4558994fa9e9726d77130fa34a8a0db36a844293ebd1aa4fa743aa0a4fa645e93a1b542439884ecc4be24e8faad2d236d31064fc15124754f05da3b374b5195b9024c9262653f1b1564f95a8ec4c8dc7c4090e3193255927274b91f46d278a86da429d24e952b4152abb7843aae4e8db149913ebd31e46af1399195233e32469563f833e4ea94588317d1f4543c9529ca33235792b465314bd2720a55c55762a4ad153052358ec3) (br 106 (k 7 20 0xb329c9533cc31492053a4aa2444829516b18c52cda64b93a44c1d57925b1092294d24491a4293b6925f5114a57996619e69222c7f1e42fc8b2154a349366598ad306523485b48a548c923cabc8e8d2a2aaa9d2c8b330cc5408972941263242abca312e529e5294a88ed24c51f642a11a64dd2d5b94e254a1578af27ca3284b7628df61a448994a284ab62855c8ca54558667966a9) (br 98 (k 8 16 0xbb99e59124894a42bd2144931949312be730519e830974155f23035af58548579448d24767220b314ee52d30da2c8bb2bd2a51857a951d0d32268b52a4e8e9862fd5e490af248e4459a65195e69a48558ea4093eaf1a45195e8711630a949097a9144898a952713eaf15ec394a848994a578af22d1b919132bcc38289f2f493a1ca530c49d868b2bd7e25b1317645a94c32464b91e52abd5628acac4d3b2bc0cb0c43a46579a44ba469150aa44b942518d348d5517e10a4bacda6509468717c691ce3a34c9717aa322cbb2a455a465f1a469a467389869da48b12e51994a8ac645ab2a7a630511d69a8450c6ca95282f48198a76898ca476aad30bd98c152299) (k 8 16 0x4292a3ea2444a6257986bd1053c84e60a42b4d12134b25b459a545d966450cf4ab6a551a6388b24aa14758c89196667a54d34c6aa34e022ecc333c3cb4d5a1a6328fb555848917aa2c05311552c8ea2cd2a38913192353a911069b9012cda65f91936c38a446dc4caf2260a6150a8a89b2bd014a9272f49b12e5fa0ac718ecf07541626d356a641ed151d505659662bd7e2bd13698598f2af2ed861a66dc4c5193a6da6c466aa4aa0a8aa444653a5db0d7aa1089418b28c92a5d81d16d075a665a2459255222ae021968d932bb2fc7f14b989311fd7e9da26d350828da661a44475136999e9910557922a591369986a156a9463a32aaa02244c34554208710f559395ebf2dcb32ec44d5e2aa80c8e4e5db0c4695e5b986c70c35fb3d5aa9)))))
(br 128
(br 141 (br 90 (k 7 15 0x2cccd2f4cb27ed31128c93224da65e8af2958e2765ec659a54c8cac8b152ccd4b4a9466475f1a64c8cb264b32f4d331c49e32cd91923af9bc3349b2954e5197a5d8cd49d1d26d8f2f23a4c9765e9a69f2324484bced1d659765e8af63adc35844a449191299988a3276aca5e4aa464e12a918e8256828ea42895e444c64449e45b555256829ea42a91123ca059acf) (k 8 20 0x2bd6ed12cc4c94a56aec56676cd31ccf19a5495a5b97a0f244adc2259b4152daa4ecb765a8418e5eda5794a4995793a4a59a31ccf2aacd49d5218eaf19f3b16266b2cf2252cd354cf3451a152cd2f5432315236cd15d8bd32d571552954e1552d90a8d285666597a5dcec2cccb2ee77810a1599466589528d7a63ddc5d9665ed642ee76a68a52265f636682c450a1c6324d9a659765e94d41c8368cec29aa8ced736059a6597a63c8d5e2f4cb2ecaaa96adc8c639772f33e4f1923a49ca14c57b2d26e63a628e99a12f3b3d967378c719a59e76bd3550e3353f15a5eced262f42c63a66c8c5e98e56a4ebe3354d1671d19a4b6628ec8d3e0874b4854d92ab3264a3474a7354c72b59ed3)) (br 131 (br 140 (k 7 16 0x13354c659be6a99e688a8a66bb55cdf6186190f6732d3d57ceca98d12f6775915e56455942b12da4894ab5618b1564c74a5be2c4bd65896ad59e18ec3246af688af37dab27176638cb5a942528b537daa4fd631d196578bd254a527657aa491225061f4b325471224d1288af2a4b6244ca112bd2ccde4ec852c4cb10e4fabcf232caf4b8c327ccf5a8aaaa2baabb3348d294749da5e91a52aec9d42cd) (k 8 20 0x4ece549276678c34ec32e7681abd3f22d564b943414d53719e43a774b1969da92508b128ccd5a867aacb52866f1d09dad58643a969bccc18667c9d5f52d6a9bcbc2d4d19793d52e762d4a12963b2d0c79b8d53349793a5b2918e49d4727f3b176679a34b558d196c94558549aa2a52f5ab0cbd14158b0697b4443a7acb12f5ab3c9eacaaaa628e9535548725e72cd938c34b4bd35457b449c8f294b2e662953b2a4cda5895334b11946f25a7925d8f23)) (br 129 (k 6 11 0x1a2a5a5a67cec196915a95eb4a5b3109327ccf5cd2b698a12d49f4bd299b97ecd49c5d88919e795244cd556a1665ad04bb3354233c95a675f5cd695557e14f3f51c90ced2b698a54a65b1d) (br 140 (k 8 16 0x51cdb58c6f96da5aee2f557b1cbd1d07317c4997a6dd8d7797896cae3aaccfc5d9beb1a3a47656c30bb66986528b32ec61976df97cecaf2c6bba7695a3a57cdcb19864ed1d16eb356c9dcfe5f332665e8afc0ae615f475dc9731d964e469c8419d47668e63e92252cfc6992e65d2c579964d8afa3cce761479dccd7731d861aa51d3757ae69d9973334cc70db335969dcfe3b2319a6a95b54ca4a6ea0a4c24d5e659ab3b17aab44866cbc731f54703db34d153cecab2be7e15ecd2a6cb28ec75289321cab4b8d50b147acebc8af50a958632ca72f4bf30c5397a5fb34a917ac727e4f68e21d755e6aaaf16752d754beaa90a764613655a46934b53b0895a9a2cb27e96af59f27) (k 8 15 0x9dd2d9a61ad4a5afc67a7e999335fa6f1d0b52ee3a5ecb54125b29276969864cca4d049fb4c9dcdd2d8ecac4752d30e57251864ed565fa6e16a4ba7e67d046199eaaafc67cdc5094b2d8ec9c32ede69a7e99854a534f66899d3d862a2cd0cdb799699a7eaf266a5b0e762bc9d15b15f3b478d64eecf3d175aed0d3f13baeaca3ea7215e9d9968f9e95da1d1c9799662eb74f2774b9386599e32d224e586b513b4c93b9cb549cb366229ca12c45a64e63a7e506668924e30ccf9d92fb9a5a79162679275cd2d3cde46997e6784eac5a263a663b23)))))
(br 104
(br 156
(br 105 (k 6 13 0x27c4b93eb12bcab2b43fedac08fa4895eb18bb2c52566a63190bd2edfe6395e2ed9b1524a2be2b030c59192e2c4c52ed9a90931ac8a72ee5f1d) (br 85 (k 7 15 0x484db52c58c0c8b11f2ce90a4f234c63a4fc9ba4f234c63247606484db8a91522a8713eb125b5983abc4f84e9d4992c49e9329127d5e9716e629272bd86a9155595258ca0690a3a4ae2abb0919395e4fd2747c994663aa3) (br 75 (k 6 15 0x14d1259d8cd4f5fe8ec64aca775552c678cd2a4b18cd053505323c6747d1541d5e136b15395a6299e26d8e13eaf52cc765c8c8fa472d) (br 140 (br 55 (k 3 5 0xb128cc72dc4ae2abb) (br 50 (k 4 7 0x274cd244a5872952642653b506aa8a9aa79) (k 8 20 0x2bcc71474b1075799a5498f2322a98a4b3710a3aa2a3886d1ed69534cf45716454d5bc915b39694554daa91d2c8af4b4933e91598a0ca58bd91a6e23ca0d5531418a43f9234c51541d5e6394623c552aacd164499f51d4c506331323a9524298b5564a588b12a5aa3d0bd5564a3a90a2bca38a8b72a5aa0ab5521498c5445716aac94d54191c4e97a5b8cd549468e86aac43ea549924e45a74b699aa941944474914a8ea428af28e2a1228f47555928af2a4a36a82ecaf2a95258d54850bb7fa63151214f51eaac944eb544891e3ea55065b))) (k 4 7 0x36d374c439a966397b22d5f074849ba5715)))))
(br 140
(br 142
(k 8 19 0x13f4cd632775127f5d5652d09d9f947838734b93e60d2f918b767d5417451aab7bc51474eeaa0cf75a0a5bb517347e7e9ba76b8ada4be5a276b38513fa893f96aba5b66f952ba2c4c32acbb12db39b6acabeaa1564ccfc9ba5b0733eea5516e5d89dd5559c28bb2a9149ba76968af2acac98e97adc97aeeaa65066abcab2dcbbaa93f4bd3319f4119e9fd7559ba9d425ca0c9d62679865bb54565556595557a762648127693252b22c9224c96234cc70c783aecca1769d234b11a8915448d229635464b65)
(br 149 (k 7 14 0x32c854566254a4451a364893f4ba6212d4ecfa34d3450d6c9dcc576122a14c57a4ec7d495631316251893af54e5491f24ab128ca76389f4bd76cd17a5b8974c576ff09d31d95214d5988ab3d8419574d54d2f8aa46c3) (br 93 (k 7 15 0x654cd24a96a5e9ba662ab4d8d9ec594cb9daa6829274dd1ba68cb46eb6972c6aaa82a4a96a8a3619b3b2767fa9289b0cdb9388dac66dcec9dc9d4952c61d1e5a276c32dc9f0b741a9747998c3abea5d949f979275e66f070ab2a64e90a661fe93a27650de69a7e5e095a9bfd6d49e6f1524e7fa369793e6589f1964f94697a170a4ed3328ea6a77134be0a25ea0a7c7332e2b31) (br 79 (k 7 12 0x50af4b729c34d7a25d6f130b16996e9b14d555479893141ec6acabc19c952154234d32246d32bca35e8835494e1f455114af91e8549562cd17a668f6459625496e44d0748d5e2dd374bbfc3f883a3f3348d5ec3) (br 72 (br 177 (k 5 10 0x49a8c9d34cab29ca90aeaf15e4c4af51adc558af22e0ec3) (k 8 20 0x28ccd29ca912d548a74eb0cb70ae9199610d86af156469a64b946668575794e5487f22cab2a4af6189dabd1b28d6f551a64b9466694e5496e22c5499b27618c357f4ca8aca92aba96a824ce2a988454556d10e96b4b31aaf1428ccf5e94e5496e1a55e29ca961edc45505a0a4aaca5aa8941495319d91b4b53313b3baaea45b986578ab34cf6196af29cb72a4cd368bd29ca32a59f9b24a7faba98ab282898c55055d525a0843b4a4ecc515aae344b5418392e28d9e24f415462a25c871150524e669b515aadfc22cd32be462be0e34cf628d9e2bca72a4b7369854166347)) (br 65 (br 177 (k 6 11 0x33432cb77f9865ee2699a5f3f19624d5e5b98e22cc717d870725e2152fc2a0a6acc4979b67f95e559522bcff5b92f17d8715) (k 8 18 0x669ac7d284969ab311328288a2a8ca6aa4a3d1aa9296449d5e459a6750bd9393b28f275784ec9c7f22cc70beaf618c728ca92bc82ac59a1567f22c972bcd37fd54999819d89db35816564e536627f9334ed7b155596469899f27276c734e8fc50d59893b918af839234c4be678bd997312629d9ff232471529663ae6b3c1c51d2f939fe6d25c2f48b2acc74e92e5b946cfaaedc8dab2939fe49d4d9d85b99f3315e93cec91a5ec734e8fa9193aa8cb59547838549473fc9321d5e5131e464be2a48d070879395e6689b9d8d37fd54da46cf62f48b2aca331d9f9b1414c6468d8b3ae73b5064e12f4b34dfe227234c451c1c7b18ecfa3e3424eaf2764628e0e678cd30c4be0ea68a92be468a92f2714b83a3667d6469bfeab7f24e49e6627b2727ea8ced3191a3634dfe153273348b19aa30ab918be83abcc734e8f71)) (k 7 13 0x33c519525399e6196e63d2c3c91a152792364e89c8d3716e639bc2629b5891e5198e5794ed31525555e5386182bd553242abd9a2a4a76785090a4eabd96274ab284d3214cd5e8af11b32d5f555b8af264a710abd34c5790a5e91acd2a48dadec675)))))))
(br 164
(k 8 19 0x13a4b93e45976ff30c9b17a5d95a469522ca3a9aaba8cd9ac4c604d2988bb66c549aa5e98c1c8aa4e9f915356431d50d048fa5e93a562b4bb4ae2a4fccf8e8669b6a14bd1d839312428ea84c5418a9468cb2426da7aaf2a4bb55cdc15e33d8d2b2ed2f89a0e2bcbb15e5593e5da7463b163b2d0bb4ce769ba62a299a2433b5153d50c90a97334dd354c5fe5565e968cd30d259595517731838669d4a692e3d99e9f4ac9fab63e0bb7fccd3f15a5dcdd0315b1f0c761cae2a24aa958c5b95e6697b4718aad18a21d4666cac6295a5d55122caf4c8a13145228c57a64720b6b1a9aa12b492454c554aee2705056cee429fa6a9ba664865e96a5613e3aa5662b363e13e55aec57b34d5af62626e8fa5c9acc53f8e95309f5ebfca72b4bb176ab31e2ad3)
(br 168
(k 8 18 0x4dd3d0a3c0c9127d5f55e27314b48acac9aa5e82c845c53f57a966998f2325e9199f1b0d3b9a062765b1d236335150f58db18a1a369fb89074ed2f4b5034551baa931505354b521a38812f55a33c6698e69d8c91a5e8394296a068aa375520a969a662921455425eaec4c60a908b12f5a69ba5a91d1c8da762862661ab4d244c1e4e6428ad81abcaaae256a5c3ea7461b1c7fa2661aec9258d712368ad5490d1cad06d5891b2c57a4b95a31542692cda4136bb2bc56a56972ae6e314ad2bcbd284ab91855ec7314f4cc8da3dad24ba7f250c72b65ea1a7e4be6e9ac549d93b979ff2115a63c8e0a1475c4f71313190c0d2b4951b4748e8f72315e5595a63c54b4a7a3baa68e90e51a5da6991134c52546d1d23a996982c98a4ea5e5a19e47a87250f23ecc4898b25ecb44c95b21829254b5214755759)
(br 152
(br 180 (k 7 16 0x48c63a4657c145194e5eb4c4b54282956699052acaf2853f4dc698e7134b52349e8e832768d88f9e68e4cdc448d1b455075515f4dc8348cab5793a2c6a5c7d211575895e55c4c97a2715699714b91350d074bd462c6af26e369f0b12f45e8c2a1234d22495613ed32429793f052ad32bb) (br 172 (k 6 10 0x9d35458a3a5d8c596a5c46d1d92b2a52f0a5066a46eaad31064893eb8aaa4b63a5d932ab28e7f9635c44caee26234bd968912c69f5c5478f8ff2ee4305) (br 76 (k 8 15 0x4146992f4ad2582a47554d53d1234170290d3491dc48ea2a46d15aa8a3a5f5523b5d5366e284b12acc52f51f9193f51c4fa0e97a568aa47552af4d4f60b99246a5a6e4ad474f60bd911d4bd35535219b889455a65360a9189eb15155548ea8eb6a9b37236bda6690a4f23115aaaae9e8a3a6c1733b9115aa9274ce460b147733554d54d9b9234554d82ea43145545535699355366e918d5316fa4692129691cf5355360b79) (k 8 15 0xd34b4579463a99a5e91a4ea7c62a2a911a6a0a5a91cac4f85ec14ab57d358fa6e96a4e91a0e90d1c81a5b1d17a6991a47d2d485238297909230884bcb32aeea4a6a7624379a3a5b8d4184699e55d1c7a2f4b716e6dabc5199a57a0c961053547dbcd1cb22bc9731cea54d2f4eca0b13474892348483e2428cb72a6af829424695696d8d3e5052d32cb134d27274ff31c415626397acd95818b795794e58a844eaad2318a90cb63a89))))
(br 172 (k 7 9 0x4744b976a388d8ecb44b6269a9079292d2b6af2ee3aab24a4fe3ad32da9e867d5d4b9289f09789aed4796c14207134755624aaba088ed85259689f9ed4d276971224fa25a619f374949d99a61c7c67c0e0b21) (br 176 (k 6 10 0xb727eb119a8991a8ee2450905489aabc8d333462474d525b79ccd043368209aac59ac0b1321a3869d8c44e82ad2428daec4164347554d36924696850ccd232ac91957254f449626a2cb682a9) (br 184 (k 7 17 0x60462aaa92d149125aceada92ea448d054d52d0668a25b451eada40d2d8e9152a5056692d515a93351dcc9154890519a8a9e4937937a82a2a9e90548ca154e24125554968ac487d627322a4d34892d8e96466a4b69) (br 180 (k 7 15 0x534a1a5a414cfb1a7c414a9c0adad4ac6ad30a50d379aa9a96a7b4722aa695255a5a82aec97a36107214b52746c62a872510692b0266e7483a376d4f6c6105b68fadea8a7914392a7a291635798e49164485074552582a4650aa55a4f5354dd274b52341e8e234a697a82a42b6a4a9e9a41a752a2a7a595dd0555) (br 76 (k 5 12 0x9aa7aa6b4caeacad08cfc8ada92a7b372f2b6a7aa6c8c6694d7fa77052a49ea9b99) (br 84 (k 8 15 0x91a8f896852266adb5d20a4b9562eedaa5d353d4b49584fb362a9684db7a91514cd92889a3691e04dea44cd9e87d176c52cadeafac0ab44852b41e0b6d20a8de7459716ce8b262a868ac9460ccf2ae2a82d575249492b3aad4acbb51c90db48aa0b554f792604cd5553d494829ab6ddc892a570524a95aac57c8c82aaaa1c4d04b699a9ea5a5d45355f50a4655c553d1234851b629aa236c5a2cb4bb99e978cf90a0e8ac168379) (k 8 18 0x8ed756d24682d352504a99acb40e3a95905b6b3a3164b4124b8109b9a71d6054b41482b36bab6aca9ea5a4741d47a2a99b8115e6998e668c44148d4b4aa1e90566c844a98a2f55e6999a91103899362ad2d8e89ea0b7723a4fac48ea8b3526d5e48d152f5a630d05639152f505669e682081c74f35d5b5654f52d0aa3fcaf1e8a14159a2bd2244d1d20a415629aabc91a2ad320ac727e8ab34f3411c83ca0b5d5b5654f52d082ddd352c55e4559a6384aa0aaf17acd31d134124848d378e99a8299f5d5952d4f45e95f2454d50945474912f5a63158e5dd04b223a188cf9092245496a1c2df067520e8ad7cbd33c95a43053cd04d379))))))))))))
(br 88
(br 140
(br 80 (k 8 19 0xd55945b97f052d4578fa9515e69986a712a8d16a4ad744a97a2d4a53547a14a89264528fa791087b1b4a5d48b51f48535495c688941d23296fe1e499b892e8315d9899a25e0a6754a4a9641659a468fa4e9be5997a5b97e61841c1c975a931204316a87d4ad54898b5087c29aa854159a7f8b5618d352cac2387db29962f43137d652fccb8286d57459528314a8a52fc975aaec3392637c97bb86db18d52d536348cd2ecfa438d32ec975288dcc5635792b2af2f1052fcd5abcc5332f62610ad325cbb2bdfe9f1022c231ae87d6154a2bb51b2aaa2daaad74312053b2656a0f281165aa4cc5dd456110f5d5052b1d) (br 74 (k 8 16 0xc727c93a36a0a669b852b0cd3354c7b9abc34ab2564912c84636d1e35966bd1665284696a4bc74af2958e31cb35e9be07b41da45d9071eece3110648977832cd861f4b327263a965d92f554ada66acec27c932bcff2cca5698bb245862dc972adaa63d5c93a364ecc332a59133ba9b6c1c7559246aa0b29dc8c639eca5118af244c3295576e4abd54af9873b3589130cff1eca547b2c4fd231eca5658671dc976997a49ca56383dcfc7fc8cb3295871f) (br 62 (k 8 16 0x99c4ca5186639ab273fd1d19a619a6638a346cd3b28c737f1e9314d42a0a6a8c726f8fb48c74c885494d566a36215053549911acddc9253548ea149fc14a546f56484669a6639777346f3a24652b0cdb354d331d1bb2abc6a92b2ec9f5f8cd82857a7c9327eff698d5559992049346d5c9c94b474af2958e23e66106c719cab93a36156c36f852b0d76699b62aa1b4592a73305114c2a1525668958f2cd274b72adab3b15e20d8e6994d554856687934cb32adab1f) (br 56 (k 8 19 0x131262834e49f2e31d2eca8a9a19a334c3a694bb5564dac756a242555451d564a5b288f88165926a5ba8ceaeecd19aff30ca544c9ca42a8a9b318292b27c4fd3440c75aa3523aba9055d58d4773a536ae6757bcd10535485988d2ac86590a6aac6cd26c87564549a4a54186a90a41b345e90ab29aa872625a8f6c329ab2b52a8905989a425a965612eb50ee65966a55d8a51aaff4f95d5663b852ae8f9965f89c93e5d92e9b334c35a85511dc296acd428bd1a4bf31ca8aba4af0abab34c382934b2a3e4ec3694b634188532d761aaff44d3e19ab5596733d0bd4ecd62aecd27c90b0cbb2f51e2ec9f2f56725) (br 38 (k 8 18 0x914e51d0bd3387a4fab248a3a8f1214ad395754d5a8b5228aa20c9f24465a832b4e54d828816acc4668a38843d4e52b2456a1215f68eb4cc5655754d828816ac7c3c93240941565315a4814699a25f3156c8948c9714124d59988df919718392f55276319333d1874d5a91d3354d5646f52266ab2b5ba82249748ab2b5b289ea6245a448d1e489228794857119a5b8d2a9205aa1a64bbfc8744cc730c5a986912aab09614e56f9097d715696a595a8ae2aeaeacd2fe0a1074fd63116aa8303caa58b8392e9b29c89079264912259a2a91d46a3e4a59) (br 32 (k 7 14 0x1b4812a48f96d576622bb6d18a0c54abb391fe52a632b4749117a47c944756abaaca8294a3345508f2fc9b064bea682faa2bd98849922bd2a60eb5356aa294690b4813567a2462e30748d3f296f2478cdaaa0c8d34e4a59) (br 26 (k 8 16 0x1523ce349894a1771a8311a5a8aa4294a3d19a5794a294bd2147a354bdc6afe9f23e988cd349fe528432b03f36d5d3381759a67108b54147a335671ab1f418cd3553e3566339165ae8d540c74a8a9a6d49899a52d3444a9a5e8ba3091b5d5a91d14a66ab28ee76ea475592a2a5b28a6aa2cd294a691b3182898941dadf4ace558d0634d595aa0f331335592a469204a50f240b5452c167a11a4ed6a0a8b51b57b310f236aba5ac746916a3cb345ed64a9114cc8d240952d519b05aa8d32f2832f2cb10254a245293a8f11a228c24e8aa3490236d54b32f64a59) (k 8 19 0x48954452f46d00a123051aa8293ec6da55d988354b56696605243312969a294d5aca3b85141534576cebca3e484d598a0ca095290a46c65855d5045a8912290331a39415754d6751f2ba7f96a228aa8294a6acc656081348aa22ad4d59c8312063b6d10a4688a2a94a31d1e47567250aa5e9324e9952d4a8ab3652b3754754a4c60a5951d6a89116f36952cd2748d1223c99a2fc489e57a1dc9b126cb2fc9936a9a196639b4bd0f2cd5a6ba2f48d409544ea3aca87aae902b8952ac99a2e8944891a2f48d574aa452461265f8bdac97e622069a262bd2653b534b7864432a60e31d2eb50f24c85d40952d5aa88105fcc53f534be2660e31d2eb51021699a45186638c746c1447a942a8ba52b567a2f48332d2b2a254a422a2a5b89055ede44751a4e94a2757a8f0ba2a9025e8db5518e619265eace4a59))))))))
(br 156
(k 7 15 0x23a81a3ea6b142c31d47d8b6d2663fcb381a3f254f42256a5996e5e8fa929aa6181aadab517140a42c54963a224c55152b49d2547606494c552cb583907574bd496aa2a70750d3b4cd3f17b03207712ee9b8bd2bf3a5c4bdc09556654d9dc8d2f4ac44a4aa6c860b31)
(br 160
(k 7 14 0x8eda51254ab250832ca143a24792a4ab0f371416f2c515a3148f4b9695e51b9f967251791c5523ccf482a0666435368b257891ab97a20a7d5b54255d8a40e3a0f3131771b48c9a9ab1d1032528e4fa3ac5b4851903a3c4d2748d1b20682a472b4748da4e44d23a395d1b5354963b694491b2ed475552740d2541caec76b331)
(br 168
(br 172 (k 3 5 0x49492a0e8da3b31) (br 76 (k 7 20 0x5b53d49482a368e9aa1232850a48cc7829aa7d2269592b91a3a249366a35505e091326b1dd6882c4f0a1633ec14d52d642ae87d574825e883ad4829f4b29290323a91a77212f58a61491a973535525414e331) (k 6 14 0x2b47d4f5252da9ea4a7920ac890355e2690a468da568e881a771341d1b28e4fc8c1f66aaac748da3a90924aaa8a529053e9648ec94a3aaa4f8794863ac5b4cc46547d6153d23691da5253166389)))
(br 172 (k 6 11 0x14b5a8c0a2459b4b14226d24dd67250cb2ecc3314d55591357c89a251d2e28eb156a494a53541a8aa529aa7d24251c8a5e8d2c5226c6a3689699134757e1a65f9f6ab31) (br 176 (k 7 15 0x12b382a9a56493329f31289a568dd8c4193eb1e04c4a44afc7498a7e91b1233656488bcc14a14f882d1d4d4eec620b89d4923414b991a82e273256a3b210a1225252b4d249489c093b48eda51cc524682a7d3d494bb6694f8e85ead5453548ea9417f478985fc4d374fa0e28ab68c734f0b478fa468da3a894944868eaaa3ac598da4a9) (br 152 (br 68 (k 7 18 0x5fcbcdb2ad5341457ed2aeced4d24682afa24b020cf033fd7d2071341ca5c8d270cd418d331d1abbc7ed20f4bd1b6bc916da48d2748481e269a28bb51f59d63447d2744ed37d535252cd1c1e485698cd4590357921495be519132d244cdfa9c15074949aa5e82a9b2128d1bb1a7c16a91af505486daaea4453626908b6e647924521828c4c4d05afa468dcac47d3b9b96f143aeb7d1b4ce471d) (br 180 (k 8 17 0x2148d2f46d06aabd1b1e8a2484aa7d051699035f85fd1d5527cbb829232f45ea6ab5514d511d36a95426904754a8288bad28e9eaaa91a3a5acd4bd34904698d52d5420bb8290a41b34d52465a9aaa12f5324d20a6993f5f9422141450a4e8aab883a369f532391355756d4296a3691a2d4a5349242656aa29aa528d513a69234fa5906aceada1546b68a454d44d68f21634514a522a6b713e9232463d5c45aa849a14a7d2c905154a1aa881a0e90a36cb36c91b34b72f4bf4f8db2dcbf30c529f63a7911d2ee6ae0ae25553522a42408794dd232c955474d325082d557123e93a26919b7474189fa05218e85f9426d2f53e1345523b212f532c5) (k 8 19 0x24293a4692d1c4851b237236596e6d97e6697a9f11f82a4e90a468dcac9aabaa2a7a514fa5e891dc64a591635c459614bda2abab6a84a38cec50b5628b29123e81c742e8c23c90a214b5234bd829aa35555474c6a3a49eab355c49a9e49120a6ac84fa21505354829aaa1268822427d184b2928b535505494e215461175211225198ebd629215c55d2f4cc8fa3096426d6a2aa0a714942ea425eb17720b535505cca8446a0a3c9222c9f52520ac5d4a64a2ada295053e92220a7d2f4b2091b352b50c14d52d532928672445ea658b89))) (k 6 13 0x28e3c96db48d5c49234bd4752d37414d5bc899352a95a69ac54d45a8f2b49234df5222656c8ef22a4e33d179b294b2f365b4a7b25))))))))
(br 84
(br 140 (br 106 (k 7 14 0x4ca6ca33fc9f29490902b0907c083da2aa1b695527eb252b0c50871254a713ea161b342256acf18652aac2b23cc84b21888241c9f4549750902af272b3057aaa94a8541b68579fea1484579fe593487527d21ac94ab7) (k 8 18 0x41ca52cc49cb78a84a9dcb7838be52966c307f49d86bf12aa3aaa122ff30e724fb3c1230748cb361b7c4a966389364094ac70413591e40a3e4888326c7fafc176052470a2e3851a89b6723d1f388a514b6110421cbf174e22fc828296a691866f99e82a44b2176c3122df50af45a9665f84ee574d4953951c5f9455915330d7a3b9277138841937255b44d22aa3a736715735de4aba54ab95f5510630a3cb315e7d27e8230c5a87d82a4b3923e57d1c6197e8dcac5a97e9f90844ad51f24cb32369faf52227cbd1b47d23427c93aa92b1645ea45852e91a2525d234fb051414f8c395a8e27d2bba89f15e5f97b052ceaa35256aaa8e1e8b22510648a542cd266d98641c974fad542cd)) (br 156 (k 5 7 0x41c5664a9ec151f4545fa8291862a57255260b21) (k 8 17 0x17e82b14ad49482a6e558ad5751a96a44a6a04ae979969a90a2cd4a69a4ec56ca54d596da48c9da532d9e882a8ebcd952d92c845e45da9ab1db4208d5348fa48d9b3d2ca96c96422523367a56a4b21b8da4949295a56516d106434d5145da8eb8a432d62a84a3a764f51b316465f93b9b93b5365a2372323456a5d4b2ac8aafc4eee32d94d8422b054dd2d48ac21fe9d95e61c14792d482de450e0a2ee6f6d18b611695858a5c54766c96435955418a66dc466a3ea1829155fa6e968579fe1e4c32bd8a28f872576328f3f2bd9b050bb355fe57a4e3499a8acdc89cb6434913b50d2b40d4b5164a918ad2ed2b8d9498a85665a4995ec6aeb134141424995ec53362644d6a82979b2a076d2da2dabaab3054555a2da2d3358b49049a5a57b16261f6073d20a5d97e62895c1457afd9b2590aab41)))
(br 140
(br 72
(k 7 14 0x1351e59b3cb737cdb2ec294836985923db66f89b90e57b4cdb3fd66bd1f4294b3619be24ca51d59669898a4ebb12d5d90ec3274a309528966df1b6cb14689a62d35e91aa10b1a3bab23aaae548eaaa3ea35535994665851944cb27d6f13e469f5765546549b9d02a1698536c145b47a36a94338a2955e8bd5bc2cc895e99c2e8d2935a833ce24dad4a528c47aeca71f532cd)
(br 68 (k 7 14 0x23b5d2056a16a32a0a52d1d8127d2b4e57a6acc424ca35f8972349f5786527295ddc669ff2f5948d5a93b210934ad1d659be6984f88357c14a7194851062ca9449a3ab52cd9a2d565195051a6278fea514b471be751a63f9be9f5e8b68d22d4b36694a8ed2427e9298a3bad13e8ee145aa05aaa1) (br 64 (k 7 14 0x9b3fcaf07527d5eb52751d1b667a9418cb36199669843bfc9b1be23c675db0d7a1b47903cb0cd327f0ab78618f2352f48f34ccb96ad54aa12347d08eb4d662bc732947720c715a8db28d210864b8d252ad47d24e21e0e8a8db2894e3d94ac313e8eacd42d5) (br 60 (k 7 13 0x5f86727d7a7114a6a9842d4a51c4bf5e8b5668fb314848a94a30cb74a96d474622c9631f6420994b8da1fd6f52abca70ce4acb225d4955d3e8eafd9a4ad051865b90c8ea626599b070750e8458c2498d4652ca956a09f3d9942519a619fe950a3aa9d4b51867f85d2d49566c5466c1c45465669b43f88769a957aa1) (br 56 (k 8 15 0x105254bf2ed1f1fe4ed491a51f66ad45aa942fc9b5a9265294e55966d530252aca4f9635dc5dc4cbb93eff4ecb3a884ab35279c85a94b8516a4d19432ce662bd042c74ff274df5f966274a56186055752467959491b47a2aea4cacb25263abf09930c314a8ca42a2a65aec2c976b36689f166c32644cc744cb340e8852ca956a22b8165421e2a82cc4414b5959155d8692650541b342d0249cd9a0d4491d56a36a957aa1) (br 80 (br 106 (k 8 15 0x1152cc8d3349f0eb7515195a3a335754f9246696a990b71464b8e867958a32acb726506185990c4ea334ff30caf25d1d09230a953e950253293a2e85aa2b813a86696a4e932428bb1d4ac2951d3289a4c91a2ea7c1668386515c09d41210495b351d18d2457893a67714a59a29299dc63a0651d34a82555954752d4548eda42744a668a9a4f555e515654bb997548eeb6625905ab0c619f45ab365658d314f8a36c59554432df41ee152d29ab2c8c334d328d7e4e9565b9ee8f21) (br 94 (k 7 18 0xd2cd07f99cdabb062a31465d27430cce2c87f265760bb33a36cd30cd34f99489a4e7f9876503349b44d31a88323517654656251764934827e5e91b35273fc9b36951124a32e93b150d21fc831743f9a60e20c8659ad4438bb6189f2ec392de1cca33da7e91a0e5f9a4512d2d8a52654b5456a25966a5434f02041aae05314e9813696a2d4594c4627513e4189f3f97607f419a56a3a87f34cdaa5) (k 8 17 0x294348678392d2181d1649352966c30a561afc41cb361b7c24c75838864b8bf52b2c5254a49b4c4594e6f8c308526cfa338769f10e30c875293e831854aaea4294b1d57818d5f4153e95c550725cdb12e93264429062ca956a2d4a52ae590f43d90e28e8b21caf6199c6052a2950a5ac7448da6999234cd2e9f5f9315c48dd8cff1a6999471d598839668d276b5aa6a3947399967b2d434dfea516a52cbc12e991eccb1392f41c97a3a90c4d1bbc9473fe56af91e9f1323d94647b6c19e0e41e2a5284719c8b1ccf647b0d76cd))) (k 7 18 0x41d5485295052ed2b2e24eb5a2d3550acaa2b4955052d6aa429052d49a315e94a6a96417ed5b88dad694a7d17d4a9256d55511e5990665085329044d092955e89890ab36a944164955a85d94a5f9659a6117e598bf28d1f12e4fabcbb6693a0c24d19f3d19497176b319e59a556b21)))))))
(k 8 15 0x82a2a990512cd323c94747512b523a4dd0a1a8db30c8d13e5d986599660a2ed1d30e2a2bc44db64f926cd166c35ad248ea2a48c3691b052148e987154d6520b30545692215122d2695e45ba256b61115194755d5054d65225cf220acb37cd34493222661db51522a6928261c7692ad28e22abf2cd321563fe829b92f96c744b8f698a7c98a2b2b26347a4922525794a6c2d52e21b68221cab4142bcea2e8871d50553682408af55e25122b4569022b4a23351da0a26d2244cd2c857922ff49cc333434eb69f9374ad2f1d94861c744155e61cc4c4902a0a52cda4891c4c5d92eff0ff48d6d4157e6d9465db3532c5))))))))))
  · exact (br 99
(br 97
(br 131 (k 8 17 0x2e4c1047b993b54ebe9b8b61228d3785dac4a941c64ad139246769b880d55191774193867c666649e624f65a15e8f2dcad8e9274761a8aad42b4715e4b92729bc653524e9ac34cdccd312c29c95b1d1552e4ad4aa7a66ca6760b99dc9d334c459d594f67699c66ca4ed5f12729ab92949c40923194f4a1a4e99c05312e65ac90a72bca52b49daaea9a8693a676724e9be7c969293864e4b667910af93a6f8319256dd52a13b41c9d374cd2d4a45caf3194467add) (k 8 16 0x1162d5050ec4bb1dac5b1ed532deb1b56b5a6ca1a722d4dd609378885b1cdab58d376f8ad37c5b9be5b9fcec50cbb11c1f37ebe4e493379066091f3250555c3f5692d25a831be22305112226f98241d54ad9bcac96845a774d2d69da5656ce54331695aa69db063f33162529522729d90ea1a9b37166471ba8a96c4e9bd6e37d1e414529669fc7d374e53523f2b2731d454af568b50b590a2add3258214a8ab74b188c2c419191724ea624d982c9374836f8c14789da571f26e41abc349069ba3ec956896d64244e16ea55212c62327))
(br 133
(br 100 (k 7 16 0x4ad2d2572147c9fa620fa972cd314751f4c8994f51d4b51f4c51f391315bd0c9f8338e25b91f3b12f632be9b4987b276b734836932b72cb8f69c5757e3e555014c4dd262b781c6c414cd27eaf92e9523491539314d93a12ecd255722761b896a72757e17e4b9ec9326d5223f3f12a80a5d3158b7c9093f3748b9593940e3a3763ead101374ad908d65897ec1) (br 95 (k 8 19 0x11911130497294a717cf62d4a74599632c7b445261eca32065dd471114a51b7c26ea54392651b2c9624c458a3498a36592c421624592c9304b659262bcfc43a7747197371784b962539ec88a2c3da4c5a896cb1ecac9fa6e277114668e2068aa2299222b19c99c9b852dbc67275038896340cb5cfd962749e91266a94c509633ac5be27e4b51c744ba060fecb28c8b9595e4ae22294819972b8a93f5350537642ad2728ea429893195a6f01) (br 130 (k 7 16 0x454276974de7e4ad21bbad26ea2a22aada6957246c2b70ce51847a5c25eaea4a773f2de569ba6a30eafcae624c4b73865a2e4a92d48f384b74de2a2772b56ce44549b92f6b5fd75102669c3619582dcb29753457e569bcc52d456724851556b2c12eb9c7d21455229c95adf) (br 110 (k 8 16 0xe115aa392257e3a9ba2a8c9554651f8d91d2465a304ad95a628723a8aa322b44cade569f8b79692d4fd4dcf888cad1546d1947d2dc8937465432872b5ac794b53fc191f4652db3a548fa8e9b947988b70b95292a5bc44c1262a795a3212233953555fe3626e9fc6cdf2de3a47d11236a3cdc88c748fcad5b3d05f21c238b63792c3792e438be564c52ba383aae4a58e90324c7b25c871bd2216c9f9bcce4ad3f56a8c37afe2a4a72d656314a92dcb5a3a3a28a4aa355b21) (k 8 16 0x28c8f27e8a952b737c2a4b90fa5ca949d958ce48b040deafb04cd2e48fa1e5614a70b2cc14e51148a3a4fce180844722708b926c9d2dd97552b266963390cd385965b8f71d2723063e9a895889118e9678aab42f936aba3b010cb2dd6b4391157cb7398be9daaf2b9ba5c5ad1b438be18c7b4d9579d888cad1d4e5012929ea628d96d048a94d3870e24d2e378ad405474d5312371d4552b9b89ccdd1f4d521456e6476d2256cb4e5155348aa3737304adaf9150954c8cf1b29a98a2a52962cb2dcadaa975534a5272a6adcc196ad48da72ba93f9a912988b746d4a0cb9fa369bc0458a44594b85891f3927280c6c9cadc2dccd2c6734d5a8df46d1b19)))))
(br 103
(br 130 (k 5 8 0x4de56b725656ce42e4ad314e10ad4baa6560f6a0cae6f11) (br 136 (k 5 10 0x31423b854e63695cf5674843143ca94ad9e8871ac79ac94151a42dd18a5c9366e9072d) (k 8 20 0x1551948eb0eb9abeb50c570922dd1299da3ec92365ba6b1920f2d12b5b91f40d5a09b20f36af88d57d414d52d466b33b2f6b5ab7374cc8b0839dab64d91699d9e0e324b5375192829da3b8311f40e82506b29aa528edd6367914a14a8f2762963e95adc5494a4dc1c419925ab067a6b0c52e4b39c8c940d5a15a2da069706940d5ac96091f23e81b24a7a3e4766edd466368709b4ad6e32462b75190a99da3f378d8c9293374b58321152538404c55ad049aa3e9dc653709926c9d2cca964a327b8d880ad48d0a92d4b31a67696a06c912d53a6e8383b344d9074683da5653637030fc5b4b45396ea6a0e936ea32a3)))
(br 91
(br 141 (k 8 18 0x48aaf3b4d54d13b24c5298269bb935c4898ced4d4d562127115ad3b8e94d4ed1d5a8989773b4d449c7454a2a8ead51b371962af554c676555012e4b14c6beb58b491a950bb3b91ab4ac45da073d4856b4126eb1a869fabe255392a4df2aa98a1a9c9a486a625c8c49b8fc58a3a4d9d8aaabea0cef022be4853da0ced2b2d93b5044fe8295b1e5b2eb5fb296957cae92e54a4c4b95269ab883966a6b069521b5921a98ac52181843b17412aaa0a6f3b57d298fb244ad4388aca3baae57857a429ed0457a3f29476d65cd575951d27a90c451fcd91d324bbc789347caf4a511c18951768ecf44752aa298b210f61ec8dcdacb833b6c193c64963909379ed042b52e9bd5e764754d4444c6228fa77671068e976a3afb74acaceb1acaaba564c451962acd06be32d572be6a55c09a9faa49d649225da729517654a72b52967719) (br 131 (k 7 19 0x1925a9ba86a229aa5a8cac73b53d3323a94a2b4327699a228aa3296d644a52d4652b83094a6a8ca567617695a184652d4aced6b99d9c504b98e91d6e99286a669893b8ca2296cf440d924ee3212f3b99a6288ac4a3) (br 129 (k 7 15 0x1312663d9769da5654cb11ed772ed2b12d4acb188a429891137ec24c52baba9b3b9ba5c4552a3c9414de4247562b509b94a3e8e89b9764da77294751f4aa56534b3306b25884da770d4c642c928e51e5296a42998554c54b8fb77484a3cc6565dc4a8fa47a632b4ce2a51e3f05) (br 153 (k 6 12 0x12d2d6a9b2ca18975cc65a575fa08b5b2e0a13da0acb6ba68631ed73d388ea6d8b5ec649ba829ed2b0c14dabf3658c2b26d7b32f1e2bf41536a6263392823dd36771f) (k 8 18 0x15f1be51d4c55505b1dac7b2a6b5b2d432ae4a482d5c82a86a0c470e58c8cd5f5e5bd3f0964a959439624e53f55e0bb31054f5ba448aba73054f6628a96150d3d9fa4ebe6ccb7e2d4f13953d435062377cd8a793d5254145551af93d96c44a4b7d3f2bf43c19634641fa53752aea7b37592c447ec73da987755c43ac71f32ed6096dd4fd3127e7321c55f0ecd90688ddc88a5b4fa3cac464dd244bdb56273c39fd047b419ab11db79cc1c922b9d8d2e20a8c92e7b27247539b7b564e5a79fd04b628248ded63af8c5dbdab55c9f96cbb27e5ad4f4fd574b8dfc30bb52912565ba2c5822af054f6629fd7c68d4fab9bebde6e573b16b4da7e65af65ad7b16ccbb1a8660d7b192cda3b6f13148b07639d894a5d192d44a5960c5b1a429788ddc56899628fadd16290b04bbb073f0abad68d82c565737)))))
(br 163
(k 8 16 0x4b48cc9d2b47c60a228311993a67731be88982419114e48d1dc2d8e6a720e4e99afc50c832ee064c63f37286b5ab657c4b55f2dc0e765acaf12d81ced0612d47ef6ada76a1c0e6e325054de6613157e868896c6fa6258a0d379585b0ad2db25190f6959119da0e4e56c6b58c304dd4c62250cee96cac20c5b93ac73b4dd335fa1c418835f89d911304b126e069596c9da5658a0cbf4395c9396f20d5f0b65f91141c9d579da7e9b9439989da1e3e6320635a229ba664b5119589696b9b57c3d87b5f90637d925aa5a8cc9d372866f95b93a7f2b4ce766f)
(br 67
(k 8 16 0x272a1ae6d5af6b196c2d9235f222608f665a0c37cb639ac6cb99697058b7cad444b63752d464de2b488c74c95f8c1444cb4191132d2f2728665864d0ccb93cdca69054663f33139444f61627b0ce35afc88a5d5fb58911ac9b9ecbfa18a4aaaa1c75314d5214a5be4151f030b5d551da7b7a2e93144996534b929aad685855a453e6eb31355695f86b05316487b2444c522c1d9c9b8c94769eb28bb3d28a62c85ba2d223e9a952d298967551625995535296331b06097e7b132679c91e4e55a5ada75fcbf99c8f8895fa18a517e5bd835ad035fd1f4b9ec989adbe2fcad26e24d2e41d8c5fa329890660ded972b)
(br 175
(k 6 12 0xcb4fd1f177519962ee6ec4539b1963a7cac4f6c6aba7eb3ab226f634c5115896929464a7eb114e48d9c64d649f94acd8d88f46d374d5294b6064456b23d4313fb18b539b2e5650ccb46cb7a5e3f3b)
(br 55
(k 8 20 0xa32d6726fa232741c2358c6b0a350f0e93a6f2b32c0dd8e8ae58a663612a2da660e29d3f2cc5b3389d2fcb36f81b3365b1ad1e46d9632d4323e562ecad14a5d94e59cb4830e29e9354f5725688a1418da1aa727438a7247a6eb32e4aaa1a9b9729937cad4a99b5cd2b4dccaa2b24314f22e846d92a7274ad2cd2a31642dd0c98da72bfb56cfa7e999761928ea9cb92eca5938a7418bb4ba569bc6481a6e99ae7052866f888a9c9320c4453241aee4e99afcf73b)
(br 49
(k 6 13 0xcb0f61ed2e486e61ed7e3352d464670badd06916cf2358a79099a2726eb992e932ff1e25c5b20c5c94b190f290b75050e22dae6264cb41d06932fcae0cc5b19293126bf17e49cdc7f3b)
(br 43 (k 7 14 0x2228341cdf32c93a9e970cb93a3f730df8ea564744ca452b4b8c1182499c297464539665d86b484954b83e25c6b4848edd11137e069fa668fc1412a976ea7296a0bc33d91b41ccb0995494e56a0a2eca741ccb8ca5a7b4186fa4465a0c29ca932d06267591773d485ba96a0a7bb98243572aedf3da7f2b4cd7f3b) (br 37 (k 7 16 0x37695a4cb627cec1964f49a0ca308395a078760c3da06bf17f6b2569f9032aa2067b41afab4e6c2bca941c64b519b9ea42dd4142d5264196657cdc2948c9ee363360f73024cb72710d4c91abb1ccf681afe777726e19296a0a7b12b4996657cde76093a36b79eee73b2d85b49c2964e9340d7e3f) (br 31 (k 6 13 0xb1a03374ac3a8df26592066bb976c924e9ea42bbb740cd77192721f4149396cf63257723abb89937d9295a4c648c954d1d3da6caf9b8939125b19c2329993ace46aed374ccb325664a4d7f3b) (br 187 (br 157 (br 25 (k 6 13 0x4cc6c58c1cdf0592d9068f4ac3a906cb25619a5c9d490a1a5113d274b34ab859212e9b9061dae73d20e4ad9d216e864a6e8ee6c834ae3226e9fcad7382865aec830cb17ce62d8cb5dcad7e7b) (br 19 (k 6 10 0x5cd3712b8312a4117411e9316c839e9aca0ae624e6e5aa332112e5a8979bb344dccb95c14659be0b6d58df50ef7273da06bf) (k 8 20 0x2d61fc772c636991624ac1c14e599522f1fcb639859a5cd6df16a4196220d7ecb08341cb6959963b8e635a3c1271b485274b8aaa0cb6958b1486fa13d2c4b7555f73613daaa1b27486e62e4ad19153ce18db3e659beb791b32e4e95a5cb39b9554c5672365d94e60927484eac9a08834dc2ea5d731acbab06b3a54baa8a62c85ba1922c96d372368399641d4e8323639dfd2b8c865a6f2b8281597ca725c4ac932d9fc37cb61f04649dec731ac3f81e3b8be24ce63b22256996475f9eccd89ee0ccd92b67127216e8975aa0a0fa1dade972cc659be932be6e09711d76bd8e67b40d7e1b))) (k 3 7 0x444df9bae72753caf)) (k 8 18 0x106959972708d632bc9b0539065d96c41cdf13cb6932973620dc30587b20c8e306d5afea7a7e5d8c193a6681a36e19ed2e1be99c9d1f53c307273daff07b98bf94d5fd4393a9e7b40d7f3b13665ab609c25427839578d96c09cb183a8665cdc649237309703d21255ba49d354751f33613a3e97aa9211ac47eaa556eaa2b268220e979690747d1b25e3209ca0967aaa32dba5f862872746d1f09919b76c1a7a9089ee624e8fd544b967292f68d996a1aec4d9664b94332d76279b9ecbf9de3c959c35ccbf09709cf61eee65fe3e776b))))))))))))))
(br 141
(br 110
(br 103 (k 7 17 0x2aaa2a7232571554ad4e6ee15a9cd14324ad41eab7561495a72c5454a5a08959929cd06ca26695c4cdb22ca3af8ad4e4aaa8ac99496351539595552969a61d734dd218baa49caca2b4a3a09390a3a08aeada689d9a495d95218b93d4863ab5) (br 100 (k 7 15 0x24d2aa2aa42a8ea4a836e0c4f1ed2b42921398f232a9e91a85554aba3e42954aba4299a55522264ab7d3ab740c4867650845154752969ed5442d956ec110e909291263d90f3b1330b0d643c5d5281acc5088f29c3f0c590a8a9989a42adc475415b98c899be76af8bbcee2ebb) (br 96 (k 7 16 0x10e8d384506aa505769ca56536ca2af2b2ed39948a344d2188852ceb5524299aed399dadc2aa5da571359cb4a1c1d6824451aa35b851a76b737d7c2aa62d2e6295a9e5c67290842d967a28cb32ec97444af8f64396aa12725aabe8228abb4e4418b75da736517641a73419d8a2aaabb1d69a1ed392ed2b50652db03aa56b729d0e20c7b2349c922b32229daedb62d54590c5c5194e50d1f4eec6bf95b0b) (k 7 20 0x4e442d52a3146b537c4ba424e47325d6a51adc8ea722829ec7450a3a9c8f3555babc8babe22690946a11e56e4744c53f515334869aafa2e8ea52a1141b29a449d427713329e39a272950dcc478de3a94a28253a84a95bcec505315089162973110855095248972284a92454aaf6daecad))))
(br 140
(br 103 (k 7 12 0x28424d3b3da0eb929421a8d1a592596029c865dd48999b61161b2a2a869c539a089f4e66a3249ece447a7e9ab51394054d27d6a5ba8c324b9aa96ab294a2cd3725635324b294a8a9c539a08aad06b22aa90ad4a12ae3fa424faca5ab269aa9) (k 8 20 0x48a029c8ea409325284aadeeeaf84e6cb3b53448a7295d045095db62028925d39454a536e16b5202b8a72e109ca0d0136c9f578a52d52245ac40ee1aadd6a9d16aa32760e1a0a854d033ab3655a9523848fa08a924533485625ccecaf6daec58976df23e3d97729d271ee8232e6a15e8327a42a9b010b54cd62a0ce4599ecbb9d837e835f0aaa9b57afcd53e4ec2d5075526a9ba7c4f6769bc049a883456f65a9473985b345a93a9a9be14eb723c3d96e4ba7ea92e49b15258b342273d6549fa356eb50f60f75510e8f4fd525aacc2dd6acb30aa0adea6a7e1fd21214f6bb9d9770fc632d47b282b2a9a42854c84916f84291a49a5d6ab70b2ade76bbb58a704b234735a8b54cd766fadc87af8a6d7d3e10ab327ca71315b93e5388559ad4539965bb7c5396a59b3616c9))
(br 100
(br 133
(k 7 13 0x974c4505739d8ea7b26248ad44b8a2368f6a920250b049e8b59886f15c932852e17290b34a93d8ad40ca160a9c57e62498c15ba6c45e625492e2fa7c4f682a2a4210a951ad6a589312b53d2c582214c166acc0574aa5d6a2c582cb)
(br 139 (k 7 12 0x5a44999a6f936609666790b731075895a1a521474b15a893a5d7621d2113a48ac582cb19a60996336beb4d5c9aa62909af19f9b14e5da0c452ab7319737bb8bb2d2975dc5dcdfaf2ea284cbaae6cb49bf7317659cdd6220ebbaeccd17666acc66b3e3b3b) (br 103 (k 7 16 0x5554b234a2a962c2c55d67a90d04a5aab6514189a735f1614353d55682504ab5913d62a8b29069485453ad34a5a52afa144b95242a7256535474f215b414d54da591d2e93523f375064247c8511e8394f3b4d626b510d54a74aaa022aaa129d61404ada58ad29ccb9e94b565294d537506425dc852844bc7c2d54f0389b045556150a029e8a12156654847a0642c056a0ea9a8975ceae99a6e7b41d72cd) (br 79 (k 5 13 0x13125d07196bb37ca904890a49b7cb5334bb32d2e2f8df2ee621764b93b695ec54a44b555e0f5f) (br 175 (k 6 12 0x60a9c2ee0e2c535069bbacb3b4772a1ccb0a62bb2744352ea6a62df21a43a0258b06d225c6d15307202c1177314695531501309035cadc25d072d56e4c45ba5d076f99a4d99693) (br 181 (k 7 13 0x12e33a0666a1c631ec4fcb33389e838914b89126aa0a8b692caa0d34a5cfc94a83316f87d5553d4350110659c0d82106478ea4690a49a5d035aadc254b150883ddc52c833494b42adc5b8d21b107bb8cc5b8fc4b11d5056e1f98e764ee06bb) (br 73 (k 6 12 0x5b1b4634badccb0ad2556e4d9071b49753966b516e6fa7434a0e4b9221f90e4f5952833f1429741d6e4d84bb5eb9ced664ec9b9baa44b932a09366fa6ecd) (br 67 (k 6 14 0xb4d9db72c6a5ddd2e9889960adc9b0b1245411ee76b313b285823c92245a9c53a3a9d28aa6982838aab023da5247ced664d83fa9648a42a292b3b53aa45d54152d4e4d92e90a66cd) (k 8 17 0x127509bc1825bb98cd254dea714e8305b20c6f53a3c11e4c8eaa2ddc271bd76549be9726c53ae69baccab82541329a08a0a0ca72589b9734d5051d28329384f641d3108d4889553aaf772aebb9145dc955d93a6093d56575aa8bb5566e7b2ae4c53faa8c1b48a99b859952512e43fbbac44047ae1aaeba9634e696436ab6524299a8a25d4d4c5071b56a18501097bba9a83cf5525c8a5cfd4d4c5be2d58341137555be5aa0e9f9671d9d9414a4b31ec1e4b129eb7a3eb0a63410f37d4b890d0513239413789767d6fb98bb9b8588d2b1a5c9ba5cef1e2d27b33654ac45d907549be60d04b7aaeb3d941a4d63046d2a4df4189625ce61533b5654d26e754a4e13d88353ddf06b7)))))))))
(br 90
(br 155
(k 7 18 0x4895a95a829c93b8eadc5bc2d1727c3992e498b19d8952c6be5dca52c62e254ad315312c53d85b2cb32b69f96695b8465ae42dc81294b16593ebb052a5e1626493579665d8498ce4bb2cb38b8af2cd0745d3ecd090adcb3629968bb04aaa3e47cd627cf212f3b282cb47e420694b9673b27d4da589f2cc7141d9acf)
(br 165
(k 7 13 0x4e682c527acb2ca2c5964695eab85cdc4bb176b1d7ce1a0b6c284cb47db66f13d1dc63659392edb74d0ee5567a55539629c2608b12c2506636321a5cdc45970a54ab35518a98973396dcec5149cd952e5395729d665c48fcac56c0539a0865cad3155d1f4eebe506b22b5399aa9acf18a1dc692848547d9e3156e23ecf23edb2dcbba6a7c27caaadd8a23ec52e5b6538a755ca319c712659b0b)
(br 175 (k 7 13 0x18267ce53113abc931b1cd46698b1d16f6593a4cee6ab8c1b1c5cb0a634d131294b1659b662c2c2ed39162cb2a56e7098266957306aca8cbfac695c4cab946cd678cf2eccd4f853a0cb1b1e9123f2b27c9daedb636ca755e1741) (br 180 (k 6 13 0x4ec2648124d2a3c946475b658b2cc129a56a02cf1272c676ac9612c63a85b1428d13485755854d6789127db65d98a2b58341) (br 185 (k 6 10 0x588cf8e9779ea733b0cfa8ae3352cab89634d1b64a9626299a4548e9629d535971709729515659b662c2c5b89dadd966099a60cb5a8caaac7133359e24c6596e37a449fc74832edb63361741) (br 190 (k 7 13 0x3344eb2eee585595e5314e736b29633b09da7fad50a1a5698b1d21a9895b4d42c56996304a7858c532d6e4f85daaf4d19660cecaadc4e16d90332d1f126319b649d1f5bd4f4ad334ef365b336d79bc384a55189fb2d3b55db666a5d9f41) (br 195 (k 6 14 0x2429ca4c99e6c6360e82cf19e9f15767dac256a119ecb47d57a0b6c67b066dad6b2c744e541659c26d98a60c2c859394cca1b2aaf17) (br 205 (k 8 18 0x29aaca3a2754d8b931858b19db2c4c561508cb5ca02cd30459a762ce2e8ea16c51334e69aac8caa9ab2cf513566764ce3acf11f4ad3353d9e018c629ecf498cf18ce1535b641cc12de76858cb3349f14690a2666b3c28d4257996db2ae8fc2d2e2ae89a9e95a66cf1968faaedb60d6b19e31ced0b198abb6c9f2668fb3c90a266697665ced0b2396b27d0b36d274189cd3d2747cdf410c19d85999a89b1aaca733b6793eb59b6274b39aa2e4d5312cd1585853c2d6b0bb4e58a65adc9f1c2db11d27ce225d5a60a7253d1f2392b53d3337b3e8391) (br 65 (k 7 12 0x8bb2c283c365b6c6daec8592738682c51b63793e50616cd10b097a0ced17659c25d8aab6c9f42d9a5051762e940b1659826299b559d95e196b75dd278fa07af1854c6768e8cb8ba1636d0ba086091298ced2b4cf5f91) (k 8 16 0x226cf19e6097665adc9f196abb6cabc2c32cdb2c4c1a69174ecb662966314db85d54a696631617cd19e6da3a2cf632c6b896c9d53676284934eccb8b85bb2cc536e1619a51b3c9f2dc27eaedb27e8fc2e83c30cd6791f4c6764c53d6d9314f61611e4cb34bb272c51466692acb304608c15654298af2dbaaee43359e304cb5b93e32db68590b2ecb736cc53046d96e85b2c65abc2b5313493a5bcec49d9e859970327685c7eaba51b6aca3a16f77474b19d95729acb8ba1614689b3c65adc9f10d2875a54a56db42e8259d63505074fc304cf336ab3b63d032ee93c7cde19ecd44c60b6c67a1655db7410cf9da06c7a3e6f2398f2765be83634ac9da3e45d966f2debc9da4ea0a068f8273ad4d571bbaca58cec2de771d1664e6c71715a659b70b18a6599a28ccd6793e55c932bccb6d91f85d052f91))))))))))
(br 155 (br 70 (k 6 11 0x48a5d6e4f842c2c9f2b55e2dcaf6089f45d76c52c695982e12168b976cd042a85520c59d90a8fa5c8b26d82cf) (br 65 (k 6 11 0x4fb2c55452c753962adc45d6edf2a4122b757d8a6f8de32e2ebb177504b15b8de26cf6af8b18ba16c10bb9da16cd) (br 60 (k 5 12 0x914e4ad11d5bb7d1709f5c53957b2c075509c2b72655f45d8abb2a42bcdaaba665db3431552cf) (br 55 (k 5 7 0x659c2c12be8b93ebb1424f97690a66cd045ddd411ed82cf) (br 50 (k 6 9 0x5553d276c52e459972df2168ba76cd22ebb162809772c62e3d90185b042024e97213d5a9726d82cf) (br 45 (k 6 11 0x4893258839adc935795259b144ed8aafa2edf13f18d0b579becb166cd2aa318a94fe425553f27ea99ea964e99acf) (k 8 15 0x5c94aaf3843863ab18912c499aab14a915562aecc10c1aab3c99b34122908daaf629522dcb15d8b757d0b6099a4f4c1484cd67d044855a58852c74ad6296752cb14057227caf32dbe11762a5462c84b15d95255d3b45d0b6694119b58d019090eb742d822a4bb93f4b09b4d46960c8460966cd67a84588ad4e58a5c8af2ccb712ea5ae5be2cd524f462c84b15d8509ed412c55f45d0b6089da2ea155d334859a12162972972ee48682c13359e3d13b5ba161726b2a4df9e85b9264fa2ec59084e58a59972af4397745d5f1965bc2d8227aa58da99a4297242730cb4f52152d2ec167867a849dd5ca08f667ccd216691c4758a23a95b15be54862952b72c5761427b5050b2c58242d9a0c526d533d52c95a0321274cd4759e51))))))) (k 8 15 0x14a8eafeaa9318593eaf131122975b8b75293e548b92a4e112ec513338a95b6bb056a44af5b9294f976df2165c96223a80adc6314b5b8c6abd7c2deeeaba0e90a7d0b36d5e518b74ed76cb0a36c52716d7b4cd21203576d901474bb9d95748616cd08d438ac95262c4d4b087278da94a8cb1c856e294b1a445b8634694abb09aadebebb8a332d0e93a532b6da16c1080add55594b92aa5550e56835a1c4b3a93e5146d34972c545552146565235548428d6e3b891194692e47d2952e53a4f2b09b8991ea58c54d64224e8393d46ad6090128cb33059acf))))))
(br 136
(br 96
(br 110 (br 138 (k 6 9 0x36c439b645d0b5f9fc1d4fe4197649634a5a725f95b5710ba590b47d2b505396da44a9ad62832747d076d9075ba16a3) (br 98 (k 6 12 0x12740c9712eb7156bb2e4b308d5596eaf1210ce6d469654e512a317521692524b2156af368bb51caf90a845195e9110a4e5295553d614625243a4891749cb299) (k 8 19 0x90aaf470febb25ab8a452b0fe1ed23391414e63e81a0e89a2e277414e64e5b53d9590b54d4120571969d4a6a7aa491a505395e54d4b45ccf4ea151219e87da6875486da2525a5053d4b4ea9c8d4489725d87d5194e2ed2b4e50a5516e2851f95ae2b1853576b1a57215c4811b549428bb4ac8b851226506daeb0ab8a9227b5d5c5492c9024f48fa56db27295a1cbf4286d1644adb64397e850a895e658505932dc442d244a4b57131b2b4e4b4aec6a2ec8b651224e8fa064b9135020e979188812c95a274b91b441a34ada48ad1463695a8dae83d8aec4aee244e1636a6a08135d2ba3116451aa6a0d24c4aa65d51b710aea0a04ea146539223e9b428d53506924b6e27512881274409f4ad282a4902b89d46a1f4812b44396e8b95d615b6409d48b55))) (br 95 (k 7 14 0x10b272830b4dca594614b7937eae2969bd5c7f216a333896b153d90833d5c9bc847a2967f0f757484b32b22a42899628c5c694b42cfea294618b8d1e8c54546528d4525ce49088aa06621fd69514a34858a256b3a73491653144a0c938e155931284c52e5278b9175bd4b243276daec28e56a2a268aa164de2e22e7f51c46a82a3938c551642ad) (br 150 (k 8 13 0x2945656590a72596e24ac5b94abb20cabc2b14619134692e31294af2b4a2b5d1b65155d51e1433cea1aa2aa95087b2a4519b6c28b254a84ab045075915e4b9b8a358b5505d645ad3e872449ad628c528d1318adb558899b6ab1646d07489315060ea3eb6c891911057d2fa45b8b151a36d5d1b65d8dab3e15433110a156a92458a164bb2454a29485314de3144125d0616521574ca2a45e64218b151a6155d18aa925d733d) (k 8 19 0x16b51c89a4e83a8e5be6c98a3e939572459f95d4c4850749c40cc51b892628aa7240e5254e4e9095c83a0695d944495a2b58ab123e98a869d95351e562ee26c32728aa430b16da592baf9451764894256a944e4ad5195e5db1515558b92b447b14891223397656a2a8f8a595a42a12383e98b274f53918b2b484a24c53948455cad152d8a3c9d3d28f3106faae4ea5cacb2a8b214e4ca2e4ad224c51b6628b2cca923694590a84de152c522481996ad054afb6d5558aa294a8aa85062065dcc5151b69dc9c30ef6c694662caca2c851a49d394c448cac5dc844c52b18b2167848976c56d94952a852f4115342c85aae962b6b25044ba96abcac54aaf2945e7a58945909411212caf2c528b4910254ab462a253141898a52a2d2d591033d2c462a8b214690312ba486d55d4554d2ca2c854337))))
(br 111
(br 101 (k 6 10 0xab2fd0512755a2e0feab9b842d56a363545968a5254a34b8bb5fae4282952c4a34854b508b996a0ac5) (k 8 19 0x285050ce8eafc12a7b2ad7ebb16621d294b54225a9514b4b2c5560fe548b22d9472b19c22ea53f946a2a628aaec5dd4a8a946a2c757eb911d275394c87f28c59657575c8910fe478952ad0548a944b52a1e49152a2a82a42a113aaab0aba8bf52a2ab961b7495a629dabe2c4a92aa954845796e95a5e6e28cbb2bcb32565da8425ac44b94a59aa57e27293a52a329424c9f5792e519175994a910af2cca54896452a62449841b522690a528d227122e98a5252495aaacaa113d36b0aa4ae2b931aba87a12ab72cd0a48a65ba27cb71474e599526633b4845eea29e86d525719893b9ca43172629da2f13153a3ae2b1c7e0a15e9f1fc5fa8cb30624a8b22aa944acbbcc86dc28492152a90a84368a1c2ae24a8952aae4528934b96683aa65ac5))
(br 84 (br 97 (k 5 10 0x11f2872b14b130a12ae3e89a0eaf18a4a90a19e8a96caa9fd215f8af55a5b2725652a2a5160ebb) (br 103 (k 7 14 0x4dd072529da7296a6e958a4a9e96cad4152d3b4dd1faba5c2af2b47d1729643a84ab62966568aacad4b5fa8c384abaee96b16562ad2da3a0e9dc0c51d55628fa8aa6e968f21ecb95595a25ac5555392e44cab57f27) (br 112 (k 2 2 0x4acbb) (k 7 20 0x1565fae449cbb2bd5611755a8cbb40e0a21c732ae519ed7e055db6a9cad1747e0a27e5aa34dc4c96243afc1dd3eab2bc96a6e5f95e2647b55e4c49d469b97e578af55e152e22e85a8c0f64cd54eaa38b25daac832fc2be0a49d7f775291f2ad6645c558d251d3f2d25293a860ec5)))) (br 93 (br 101 (k 6 12 0x1366f828ce4797e96850a5a7bb785b28d2d15e4f1717e4ace152d2e1bcbf25e2e83a7c3152a58a7a90a961c290b165a45e0ab7) (k 8 18 0x2e41654a294b35694917c511647b428d25a4a3514b4946450c25925a51a5521215422b4692a882da498a0e7f28c39967214c9052b4a32348288a214b2908974aa7c994ec12a97bbad22360e98add220aa4a9fd8d28d4512a4ca4572c52c427cb320d0548839a97074c54224e7b17c2acbf93a2f152cc514a396957075c88f17328d2a28eaa2546a254af22aca4ec911f4af4293144d2982a843489f2cd22c50a13f92251ae5ba27cab2cc2927b938dd95966a12644564e388fa9d7089521562db26ca594e3396e2de6ea385585bac6a19ba96a3b764215a5ca545de874b13150b6c3dac4274c56ea9b21938a0a97272dc6ea83478981b689c9dba910854554256da54528ac528ab92c60ec3)) (k 8 18 0xa99562ad6e2de56226a59bc8d20d2d2dc4ad2189aae8e4854b4b6160ea4195aab5dcbf93b1425d0749d8a5992b5bb3c57ccf95a86bbace83a4ecb26c5894a23f055696f52d2711d2850a5685b1ad0b5b88b2851a52d0349d07370a34852229531509c24192741c8f4bcb41d4a0a7d394751211285174b220c9f475422148f58aac9d94b55e3e9b8b8cc52d89c158a1469f54d3b24c23a895191e28d42ab2268f93b22cab93856c7e96c320650acc8f9576286b2ac9b89adc996e883922b717450a0aa35c9b640d4b49c8aaaa83a06bfa3a12f3b54cdb938acd5696a120654d2136e4e16f1f4ec58a733741d27a5aac4892741d7210ea12254a5553d70cb4b89875ed5a4dd5f2dcab81c15960c3a38c3bb926264cb9d9b7274dc4c9965694690af70b40d7eaf)))))
(br 156
(br 96
(br 100 (k 6 12 0x852044111749d3d4397e58ab41148156994b296a9a9c4b2a8a188da5175aaecc45f8ca52e6aba94ba29275ac345f8ea22a8a4290dba927116cadd) (br 110 (k 7 14 0x4cd2b47c3d895d055315e96152a3ac88b95c83d4d416d91754c519ee7a224ad214572757eab12e5a93a4d8974fcbb2bdb6aca7a25cab29c9d5f8891d4451ed46b71fe45e7a3d93b4a5535347b6d825cdf8ba52690fe7b5f946992ca629032bcb637caf3f83498a8ad95411ed2237d03c68afa28939b7411ed468724e26c87a59299e89d26db6c3) (k 8 17 0x47d354ad29145454ca15730e7ab3ab24399b292931722e83aa8b92151528cdc352c8b15562aec22aeaa36d373357286d0433cb736c131feae36c8720522202cf38462a0232902db51b1a1f5552ec914044baae4890b5190f4b2aa62cf42258b5936d5619e5ba8c7f10ec694648aad072d22e9393d0c695a24c54050d23e86dd48ad9d2735ab228285aac4cadc2046d434d239b3ce15191f4d5334ad072768aa2e265729898b5517262cb4b0aaa86d05b640448903551126292295d2d4158ad442d8ab2a2a455294dcca45d1549f2242d3728899a6f174351549d6a36d1722f2b4352909925e762ad96c49ec6297280a2b650a78b95c2b62e95a1ab1aa9294acb1a582ae9bc5e56b9ab69d9ec2dd3795a2f0b9688ad556d43682bf)))
(br 102
(br 131 (k 6 13 0x404c54c51522e45d6b3752c27d015acb4256aa42a6a8a89f2c52e2e4972d8ca25cde30c992ecb14184ecce8badee154432aaab1277014c56b19179585554c6764ed614f4d22af194f50ab2a5ac9) (br 111 (k 6 13 0x162379671920cbf23ec941456d4daaaea8a91724d7e47d9245529829677b058a5d35456329b90b27cc36492b5f9194b5174a53782d5c27d725398631552599fc5fa0aa3) (br 101 (k 7 15 0x1330934ba5a17d2c8969927d7e25d3382ae41bcff42d7ea313241a0a5fabc104795cb1457b0c45cff4c93ebb1311e55120501499614f47127a4aa04535378ba766d8af85cc53261ad4aaa624fd4d2caaacc56a45e0ab1) (k 8 17 0x524af47ca495e3263f7f0db4b95e5ddac9e8c5708b922495408bf2bc57a7e6258d5c5aaaa82993431725d8838c8e14c44a8ca59906812c48922f015a87711725d3e931330b2bd7e17315465474ccff4a422d3e25a665dc5e0aa310b9888eae483224954088f8fb19254c57096216c3865a9716a6f0b58fa5694d2c4056b411622e47d2552e328df1923e9695e8316355e2f05216bf5199c6293a548695f9266d93658927539762325fd24a08971f4b445c4b8297e932ed46710abae47d314629fd2e3253793a660b73b5d845d3f82d24a4c654110b5f91782a4c95a2e939772d519ec6291240962828b51c258a63190fa94c153264a142ecaf2c6328299211258ad497256a1a8e579769fa667fc15468f))))
(br 111
(br 100 (k 8 18 0x2053122e8ea06b150445dba5069a54e0e55505316627f23e9f84a8fa3aa5d074fcdd4c6aa2dccb2ec8ba069f6294b5653db28b2c1cddbaa0a2cb672caaad64b2dd505c6a449688bafd672174b4f6aa52d2922898d54ca59d593a8ad2fcadac531628a5c7d2b42d27b292940e0a41d4d4fe6b5728e1b4514167e45d03a695d1d571414c54366245d2b40d1f6e8b3ab2a5cec8ba96cb40e0f7b0dd41522b0a8258a62ada9b45) (k 7 15 0xab414ad1054493222e8e9b55751562bf0bf58aa4415524e84ad5a9161b74a0a6e969ba3b90b30c9525693a2f3b4b48596e58c0c93abd7eb925615eab28a57ac57ebb14b5597e22e4ca5c51a7a41e96ab2be859562650e61a8abf5ca0a2aabaa8a52e6a4aaacaba8abf41562cb22e1174ad237160495a53615446125295a4f414c5ba2e42a5bb414c65a265312a48eac57e2629ac5d2d42e0ac5))
(br 93 (k 8 17 0x15eab549227095a555054c89120a995bb14b12328098a6e91741d274292741ceeb98549625cc1c3497258a66762c64fa96afa8f074ed174ac8f22eb79695edb096a929dad45aa0c58a76ab0db4f522dd83869454af56b0c95a2e12e55abe215621632745eb2a5cee0e24e94c1ee6232aaab29ea970796858cec9f57cb7818414f68ecec86a3b034cb2483898c9d37455077f8588f73125d1541e2e4f46498a56932954148ca0ab15b895a2e975353117d1541ce10f683ac44a94682b153ecb) (br 87 (br 98 (k 5 11 0x41d034cc52d554de7e598b76ec7d3123b2d1c248ca441cad9daa62b68f27) (k 7 20 0x989074548fa0f4b28b3d36d5615d0b21c9f204994b97e4a60a1074ddfeafaa62ba3aab18d3b0912066e2b8ceab92f0b09193a664cabe85b6c80add6a4c49bc9d1d1359f93b83a63192fd0558901708bf4155acb11d4c946dd1129f8be98a2a1338cac60e404b1275055b883ad5017084ec1dba5491f27b27454bf11d708f221d2745522dd4155ac3)) (br 84 (k 8 19 0x3d93e9913ea31468badc0cea36e827d1f3d28d4b41482922895a9032d55a52d3746487414ab5988a9463eb8451a06b727681ab57ecf16e5683dc0c9b24d1f0934ba06b741d9eb92c45a96680972276995fb6c16b19388e14a8856e8b52561a127294344aa7a5fc9c9dc5c67c7d5a0b567957274fd4b4cc94a5b038380c31f2d90b4ad171ccd23758d2d65a49a5c95ac238a5a244b52c61b035bb244adbd3889f4896213e58591228b8cae16278d2715445dd3f8fa4e85d04b109fcb52e6ea45464155525a5f9bab0aa2a089f2ac8248962a33d90a27cab08258922a34788fa4e449c4829849156855cec4990a9da0648ca52d45e0ec513b94a3e2264e16a55c9d338396ec3) (br 90 (br 81 (k 6 12 0x71504b1081265014986912c8f26d6212eb955b2c95b845590b4c9621c541384b162b6cdd1ba40996bf2624c8d221a56a0a6926502808712644669269205c2cf) (k 8 18 0x9392e26cec93a4c8ac0c33cf224e4fb0d2b1f09d9fe4993edd5f8e12c5315593612b349724fa16bf6d85f95c4ed4d54e92868da690978fa069f4759e1b45c95a972cccf64a6421a44a6505679622fdb60dd33c974d5c258922994b58a4d8ad6493351c6749d86850c9245564d9624f9ba53845a573d59c6b4159e61a3c458ce5666eb3836d1258a834d2eea993d7fcfc6d97ecf2a7319393f4ed3747e961171756d1511e56b3e661c48132449a7a4097e4aae49b1b69e9024aa45014b882aacb117e649630b20acf81b2c99ace5c98a6e9676192d4cd1749e7a2acc532c8eb0d621565393613b3799c8b61c9c65a2e976d84593e999ba67c65153169707085d2e7a3154f406a64ad1f678c52fccf09f8ba0e95a3e73998959ff3d33d539f8a4a7b1d4ac6499f1f1124a97e70c5606b7)) (k 5 9 0x286a5a0acb20ac515662afc315562ad0b59e824c4c58297eb917edd282b1))))))))
(br 96
(br 161
(br 100 (k 7 14 0x5044a51749d0e42cd64b642669d452ccd94a8221ac29b55d3367a6516d5754d508fa6e9639e8b15694d101b6a969eca450cb6ea852164dd1f6f8ff9fa665dd1451cb7155458fa6229a98a82b8994859388fa155596d9433553819314f501505374ce4295886b7d338ba5b352021ae1a23d5ab5) (br 95 (k 8 17 0x43d253d4a6aac3a5aa0c9d214dd0b27e49d154feaa6e90b969274a521a0a9652d77243411ec3fc2d3f2c845a0651a3481a7f0b2c4260f75561d0b57d4b5045a8df4553faa9ba42e5a48682a592c424f52714e8b96e4392c5e55cb54cc1664e8aa535561cdd4b54b1e88722b5561c51a534152ccf2b12b1ee7628cb54d5454cd2b455fe162df49ca38b9214d5154dd1785ab426690c9db6af8cfa4251a8f274dd56135a49359d9975557c9da66b1cde2e5ae06bb) (br 110 (k 8 16 0xdf61c519bd3727a4b5374cd2745eea36ca35a8a5c9d3b4f5374cd2d2966dc5436902b8ca517aa9d451d378fa6228f3d435319393b30a62d045a98b479095342e2a27a6daad3329e2e9110e1466fd1d5755a2e28db628d2152d4e2aca7618a5b7c508b696a8d6f2b175314c32dd4545e422de9645d07157272bdb640cb751aec252df49d0329cb324eaf4382ad373a86a2add46551461a2e55ad64216a8ac0c31134a12bd46ad) (br 90 (k 6 13 0x35a42751645b9572b244ad06f12c672c5377fa76859378bb2c29b4b3592d4de4249d1f4ad62c3256488ab23ca356b845596e578a698aa0c9d0743517456aa49e8e28cb730e56db) (k 8 19 0x404ad0ea94a9a2e48910ea684594a8448542659691c949b69da9a23e95b6c90976c31332bd6f37e8e3fd2babace4a60e8d28e85aa7879696c519b666850ca51547e5b5f043b1413d8a409f501518bb5994a21d4d4ed292425199a6dd0494915a0a2f8728e2ee5b730bb96da46f8db96d7c3368355509bc5d96e95ac6282a6a52db24ec320295bfd0b96d2c1865ba174b22f210c35db354258cdc9a8c394a9a859294ac93a5694a43751279595a5db142464e86a3f654d45dc56824552714793a7686a2a55d1594a429ad06e6296ad58d472ed17406d2296a2ca51528f1f45ebe5342c4db2ca9eac6a355d075364e86a2a36d834f652146e1c9d2995d053545eaa57d0b12795a8e4897680a8c8fa4e406533d14193a2a95a3edb13f85a068fc865a29a9aa174b45c81a2e93c845dac66eab)))))
(br 166
(br 100 (k 8 14 0x13d4cd311ba98c9c8fa2e94870d2d2d9092d4c527b2a144a5219ea037526256942809171629ec9d296961b5511786a626e9215696248498c4c58c5d0b4513d4c4859393b4cd458996990a5a312429a4b18bcd44050a58885569571b48fd15652155217f0d22e98a033548485243455953a4ed0326b755156553931585014c95450933227571fccd4f46daa850d54dd4853d406ea1ed5330ccb9a9614c501a29d4358825893226861ac486cf4e244d5ab5) (br 128 (k 4 7 0x4de0699ca4859fe9fa66b4c8499933aaa6f17) (br 93 (k 6 11 0xff1869096e6d9273fd0355d05170cd50cdc24ec32dca550956143313e9732d25a2eea52c62e7f88ba82df40d5645ca0c9db6bf28aaaa52988bac84a393852d872799a6e36c3eaae2e14690aae06dd) (br 86 (k 7 12 0x28a8a9377530c5150d678cb2129432afa5094545682af8a0ca535aaa2eab067a84ab43963370a5349563d921a0a1645d62bf051b2d9e4dd564853761ad443a8a4dd2745d292855644d292d2a2c8586dd) (br 163 (k 7 13 0x4d531485293fd0b4dca290b2d0c3a288598685baaaadd0992deca859132bd864f5555a5629bad428a5196b0d4c4a1a59555f91f4cd179b9495e5559697515e99947451548195e5b946b5555ba8326e0a13d9875596889a42c342d6a1a493b0c52642b8dd4a4d55ba75) (br 65 (k 8 20 0x2eeb3ac298889a1ab59e97f4b2664f53b93a2b41186a0965605492438950662614a0cc41db0cb447d1785a823493361b7426ea0b826d524a4ad450693154d4a9508bf9e855a5a9acc44132893a769aa668aa2eb5252bf5061a13ab51d5bb551ba4568230a2caba90a83315cd4f283491bb61968bf4ed33505291f52d4c48a96aa10eaddaaea44c5354ee964ed0b4cd0d48515a084d6146516ab2cc452a2a0ed865a30d4128375595ba292615495aa6a8a952a14f45f956969944cd7e509154cd6aa0c34408ea2ab76ab9b25aa08fa45d336e890cb541988949b65de26a11948ba52ddaae3445d274cdbaafa825854f28349968968db5aa82a1292651422c9f4b08cb3d13a3aa524a4aaddaadfc4b662a58fa0a5968a75aafb31c2ada2632d506c28695328d4130dba4cca0a6b0d376ab71) (k 6 11 0x22c4e932b518954ca59466930e5a5aa6e10e47c4e82a11569694136ccb509f45c8c350502cc8aba07992c94145ee2276db21d2d45e92dd)))))))
(br 131
(br 139 (k 6 11 0x8d595532c4588b16599e5b9bb33066a356596956648cd9b962bb19a4396289b7c28f6356c2451346d5d33147516c699d965aa3) (k 8 18 0x1ba9996a9bcecb6a92648b128cdbaad0426ec326ea0b42dd906ab9d99e6d8dd326b33d1552ecc9a0cc4518c6ab9552b5735a8ad5c6d25da822a7554fcbb9b88733593351426da7a0ced55015590ea3cf450b366e36c93a1ca36e8c3504abcf45090a9ab35932913530dfe6d8cd36d3d2aaada7b6519a6db0e76262a4d8cbb326820bb7f99ecd2c244d64a32faadcf4999b7891274399a6da66c31b69ed06532d1294d52726b33a093349d6a262b9aae7d2b4aa90a98a859237d27187336e8b197664d0436d76648c5aa93355cdf2d48961cec234c3aa9933596c4c9d9533fd926e8dd326530d0a9d568219eb892e70d0451a2661b76662aa50d0452e82ab2ee62171489335dd065a9b91336cdd4b537948ab2d5374b66b15))
(br 111
(br 171
(k 7 15 0x49d3713b54e4e9fa6e51d5f95858c8e2b95f478faac95a5a86a2a4f5212c63e282c958d2b24626b70ab5cd3793a2a4a63e4a53b89b0c2dac9314ad4f547524a5c06429a93f1932d8f95f95a2b0b21a14265afc32d7e58aaeaa2aebe15abf4845bc4dba2ac753265b17)
(br 181
(k 7 15 0x14190cecaa898d1d772dd564b8b727687485ba555931f4542456e2b58640d1f4ed925fc4c2e2c1d2d4137642374c98fa2b0b08fd056e27f4154d2947f0e5168e53d47aaabf2b28e4ed92b993b47d29485baafc5c25ca5558b15b8f62ef3b8ba2a2f6b1cee5737)
(br 191
(k 8 15 0x282baa6b2b47d2917e94a3e326272d14719280cee4e25b3b51e2e81a1651d632b4c98f9354352944d0342d1f1bda452aca6292745d2b2aa9faba374c99eca493d24db7b14947d2b44cc39d847d3d2164e95ced56a9a162aa96ced1f4ad538b9fc296872c63e86830e96a9c7cbf94a2a9a92947d3b45e2622e61aa689cb54152e574513d8fa1a4ad0b89a2e0c99eced1793a2a103a5aac9eb26529114559535226b3cb67656c2ae5aa0a972b40e8e5953511a4c96e65b16164b62f21)
(br 196 (k 7 15 0x94d54b94349eb3e94b1a968b94f68a53d5b909d5652da80a7a86cd4b69424b602515216ea1a850915ba164c962c50b18fa4e8991f85a95152eec7aca4aebeacaa615b1f485152bf2b8591fa393d4851354e2f61) (br 201 (k 6 11 0x4ad4757c95ca48fa8eafa6f1754c3063dc7e8e24f475593544d86a9abe56d6344d538b91f28e8fcae1775) (br 206 (k 6 11 0x10d21a96a945514a8bd948bad3552168fa2ec545496859404c923e8b96d15bd96d15ac559555296d22268fcecb2c5d0b3f864ca5154891730c80cb4c937541155654d64375) (br 211 (k 7 11 0x17e4391f89ac6969b43354a62da427695c5d4f42d7e439fc649ba9ba4462acb2123e8ba2a45d3d2532722f6311396e34da4a52747d55314a5b489da9e95a16bf27685a1cfe10f3d5651544cb1488a4cb49eb74a3a2f3726e5527b41594a09ba96b14a0cd64375) (br 216 (k 7 12 0x16723e94a1b4b1566ea2e96cf495a824561681afc45e8a2aaaa52a2b1328ecd117a292d45eca62c849492b455172d9290db35554c5296d2c6858c5d4b44c89a7a58c7d0d23f29a2893a268fcecbbacaa9c5c95c2cfe5050d21b3d4545055664ca522293374b54151e4375) (br 221 (k 7 14 0x12d5b50d25689a2f4513b4693a5c91f45d0a2ad949684d404ad4357e9b99aa510e85a2ec519b151294dca3c7c958e65d8b1506c637a292947d27bd9274a50144d4542d1fb488ba3e89d1489a2f7b23f692d93b42c96a6f173f93749c89a4f41193294889ea56dd28f2d27ab6a934125737909375ed412462b75) (br 226 (k 7 11 0x12b21a8bcf458d7b8ba1a8aa52bf2a694a76bba2f13216a3b344a58a4b68a51d17b2c8496a5249d174a515bd9294d55525293b14a5b48c34eca9c5d0b3f858c5c9ac4c58c7d0d4a68a49d154a52229f2d253372dab4acaa4d064375) (k 8 16 0x12928f6727685a6e96a574b25286a2f3d2b6c3a8eb194795a824ad1585a06bf256949675de765162f1312d85a8ecd117a290b2658a3154745ecb2111396a525049da3f2952494a1a89a3e8b96d15bd88f90136a155517656b14a5b488fa573b2eeb2aa6b4af7172570b3f89e9629aa6f1714f96a571343489a7a58c7c8fca68a12ba5aac93a2add3249ecdcb1488a3a9f2d25aa7a929e977a298add2da9ea934120651e573790dd423f674de76bb91f61d2b5de16276bbc4ea64ae8e484bf13bbbaa7378b84f4a15266e9ac5d1343451d8d81ca444dba55c7cd79714a541a28a7c4cbfc691fb4cb440491b4c9c51d4953e5a47d0b4ad7145dba4f56d5268245e6f2121648c56ebcf)))))))))))
(br 171
(br 149 (k 7 17 0x8d594b1252515423e94951529629314a6bedd1754a53540ebec919b1ecb1a4a8a99a7a49c93afe8e5167649d634f66a5e65245cc34ec9eca5636e93322666962554fd935508b85ea3a1648a8d56d78a3a8d3fc38ae99a48a8ebe57c54e925967a28e8a5669f172be629b73b2ab354b86dc9c3d91a64c5d3512e93ced7f2d0ab2dcb130e76a9a173715349cc6aa95336cc3948a714eab206b736c5bb0e8f4b) (br 128 (k 6 12 0xbf28d212ca61aa72d434325febbaa6a38b1cb4c95cc3dafc9aa76a9cdd9e4b4a13244a51657cdd872719e9b96f032970b099afcb5aaabf17) (br 100 (k 7 10 0x10b2171345c94a2e89a3e2fcff3321a334b18b92113ccd2c63e1363dadc42aae26242dd284ad4d6169721a98aaa9a955948ab2de270308b1fd564b97e24275215352d6e60fb312422ea270d374aa376b327) (br 86 (k 6 13 0x25d1751aac4a5571326a4d545a0c848aa2e8990d0cf31b2eb5a8e89d2e42b50b5516422acaf89946dd252858c333e4337116658f68b88d679175287b15d56bf08f5597eb1) (br 72 (k 7 15 0xa0a6e469175acc44c55b15f134de5a45d6ac54349da06859fe8bb744ce2ea590d49e7614261cb65249e824f4b19bd54454a39892128c51b16c2b69728692128dba49d174ec9d27a58cdeab9b14198a522de8adc65a58a6f8d1ba9693b4a5412cc9daadfc49e821b45920489dc415697dbc865a146ab36cff30dba9bd8c93a4213d4c559a5c851749d6a49d0321556297315549396b3d9688f1feaf29dbb47) (br 58 (k 8 20 0x4c498931a0aac9aa2eafad44cd3fa48b59ea632d25a4b45bdbd33629334b6eadd1ba06dd6952a4a6b2d374b5468969ba5aa349dcd89da6ab522e9da52ddbb93b276dd2acf6374a1618b3336823366f5525a2f24ec4d6722e8fb6eaa9b99b8d296afa5a5b575315ba1ba5596a8d7444551a2293b9b22a94a3f771ec55942c3506ab7f25a5b56a575756e8469872d315414dc96a829ba5cb52829da2e9bb76ab711272ae5a6e9354ed41aaa6f63) (k 6 12 0x2a4852dcb4c3b74b504d94f274351f44d0b5a8a72dd0b6e8c35650b50d2c18cb11ac45b6c7b93a769f93b52e26bf)))))))
(br 176 (br 148 (k 7 14 0xa74ad4717789a8e9b98152ccb95a2ebb61ca9b12a0ad290a5c47cff4ae96a329689a76555472b63eaf1414dee629eff504db54e5a3fe7665a2e95ccc62a669592b52a2b3f13d485553a95328ea5aa6bbdd5954285bafd2d6292b4de2b03) (br 139 (k 7 16 0x2df3b27a9daa72d0bfbdcdc62c8451dba9b9065f8459665ddbc6761c7f4551a51547c48bf21d21b2aa7332429b92d66d5f28b895955399a5cd6ab2c4aeea9a17630aacb4bf998a4aaa98a8aa7cb6c6a3) (br 133 (k 6 8 0x4b4a0a6e58e5a2b5931f165a5ae6b4a5b211414b55f4de7e57d414de072b0b8a46629b9459595b15) (k 8 17 0x98b750352d554dc61ccc2362661cb45b986bbaaa9bcac2dd67a5a6f1f13360d3f5de26a7a5a06da86669fd5455ab45ab263e2669fa071f9b8bbcfca5a7e9daef1f4de574122a5054b4b4c98fd94a28a15565ab6a7aa48aacee62554ad3263e176b7a969fd04a75dd3795832683334c501869334de2b5f12189a6e485379594b4de3e4cd494f4a5aee9f88ad68a5ab70a4ae931f1b53aa929e9ba62cb447d4958e6696c56835913d524a595a64d063e1931f4c61a27ea7acf2d25aaea7ea5ced1f89a575313ba289da06b52954598a922073b4fd3390a6e263034ed495152195830c83234672a67a98d2c55b0e81d05373263f4713f4ccbb2fe624cd0328f4b1925ad9caaac656a8ea33363e2dd7751e564c61a15da3d2c516b2aecdc9fa932d28ab2cee42ff)))) (k 6 10 0x42c95a7e85aa64adff870eea5ddc40cb12ed9225d6a5fd9c9f92e5555e99a565da1737162b2aa625cbf5d94717)))))))
(br 111
(br 88
(br 155 (k 7 14 0xb197b2ed926299b3b11227d216698b492b6a1a76cb11d619966694d64c7d4f2d25a63abda8a48a62ab8649b4918cc1c51e43032ae52a7f2b26aab8a541d4355d4d9d8a6ceeee2ecaf1762f95e65aaea727) (br 95 (k 7 14 0x40535474a1ae6a488757aaf4714a56a9a296eaa1aaf3b24e296aaaf850ac69dcc4976495a4ed438e87b2cca55dc5c325019092198865c8531326322eb694863b0b276a6a6a5354f90a4e569273397713282a191d3264298a270305da7f55504f64493f4b8bd9b557515219894b2b) (k 8 18 0x4049f2b456ced4d57c14f3d93a42808634ed4d57e7e2be8522eafe24afd366210ea6e1c9fa9b7307e289bcf60dea5cc4315231d2e6498dea5c9e0ec909da96a7a56871a4912568ea2e9f26c49a9d929723e8ea56839214752741d176596623a8bb2d725d85566aa0c9d4540d0b042da62f314ac9f92e98c7c83c7498c8592ab08717c9b24556595474ad3e1563c9428515575257351435512295658912ea4ae6a4ab2d72244855b9665d8ab96c6492a46a6b21245861928e8c99aa14a692b9a914551928e9944ae6b7507d404aa32d559b1915a489764c497648a1a7d3b3259a42cad526424ed4b51d3f8c82154d649225dcc626334cb818ad2629f92ec918a64a463f05)))
(br 98
(br 155 (k 7 13 0x4ec9d96e4ee8f294b49d95e4ec37a774b618c3a38d58e6a2af6b1cec9dd2d6f1f02a5755dcedba16e379973b4bb26ada7f2b27a66a3a96a630723eb9aa6635455cd7b2451fb18b3adebb2eea9ae6b796c83ad7ab58d7b9d823accb72fc5c9483daec49abe762bcbaaeea727) (br 150 (k 8 17 0x14a611b4a12564fa3a5d9c44f8dd4fd064b97ea914246ae454b24508cd2ece228ca52a8f211a509c5721b47964ec42a4b928543518a9286423f895a7c27dba9fb26af9d1925c836a84cd1e422edd41d3e49aa46ea0e98b24e38922e9089f4a4bb2e2acaa6afa2e9da8edd64c2a53e5d972509935b2cd0738dd414b2b484bb326ea28375a49ba1a1baa8521bca7a98864a84474bb51a423faae71ce85bcacbb4744b97654b26c23526245d2b51c95a0d422877155d074c445e564f9218ea5361448b712ebf64924619665f9a127c46e245dca54230c9732cbb27d922855285) (k 8 15 0x11f41c95a0f8310f270b6b98fc43ac251121515576193e4996f292ea1aac256cec94a6a85a575f282afa622bea5cacad2ed422a25866225cb7295435557d3221ca554afc8fa0689a4e2dccb368bb2dca927cf623e52e7e47d0bb4adca92568ba7ccb4b8bf2ecb926444d725da7e6213ebb2b4a983b2428e5baaf0b95a1a17f318b84bcf571285815249dd044cb13318f95741d474fd3b2ae9dcac50a62626831f45e5224551123418e854c2c9dc4d034ac4756dceb125c53bba8422a46b4145e4221d5323a5d97e5c94ac345e4edd1329d8a3aaa6355a5567741091326c2a0cf4aaa8e64ae2a4933318f8b8932a4cc62e47cbb51c50e16a4a8f3f4c4569773b27703263179093140d139a9434fd3d16e9da8f1f53c81a3e9d935ba971abc4e5305)))
(br 102
(k 8 17 0xf73b2424ba4d0b4149f27e9ba4e14ec989853cac9687f25d424e952c92961650d2b0f64494b2743889a169393ac947483498b9a5b0b2173b0a543947274de8e4dd0b5948d0a546c051d3262ebf055455324d5151d446942990ea8aa1d4e29d2e4d99622a4aa853759450a334932c64c0ca98364e961b4cb53e51ae422d1a4cabe105b090b3f25d152948ea66164052655d4720b4306d94a43372cea9c4ca9c1d3eaf11a8297e8b91d49881aa6a1465052d71725d3eb317e2fd5222aaf2cc1c52aaaaa63227d0113f571064fa568097e6d106aba025b48542226a1a6e9f1435582836a428b21c4acf69fa0ea927d92c3)
(br 100
(br 75
(br 83 (k 4 8 0x4ad53138b954eee7b1425717e9325681926ab) (br 95 (k 5 8 0x126aba273b4dc9d90eafcacada569d91a8ec5c9d86e2a8be3eaeb0b) (k 7 20 0x15505091419051ac8750835886298b631d5d690fb21154388c65f0f6872d2914aadc9593ead0aa284914a8a1256951553eb92422d9229b23c8b9574fe564a50d4744a93721818312e49d968b921cad26c9d90e5b8f8ad2429b1544aa448742926ab0914a8409f53222d015693a2168bab4874f9425153d21d72cb)))
(br 131 (k 6 13 0x27c8ea7e9ba2e46517968ba8de9bced832ad5393a548ca3a968f2c291d4b52a256ca2ee6b5927624eb1ceed214e54d573b606f649eca96aaf3d15a5393b27d175dc4c96a4f4b) (br 110 (br 162 (k 6 9 0x2532b13d90a6296a3b0b0bb2756e43931b3c4c5f91d9d89f1565b17157535565c95a234ad2756f1f) (k 8 20 0x1515c48eded911cc50a7d0d0a123d1f3bb2aa9ad29e84eebb215c5695456d2434d4f4914750a2b45d252a8ada9ea3a8522890a7aab2fcbb29cb9329534f490a7a48a14eb8509b549023c9220c321584968da811c44ee42a127a8ea450a2a46d24236a146a20491122852a881c850d465274ad2d3add4284ba4c95a17654903412452a1b5691a8792548a2528ea5b615d498d34a0aa2ad2ad544ee629f9318ca7a9ba26486062dcad322c38f91f94c1496a629ea3a49d0d4650b475031432b1565bc7d2a0db7b27442d0b575a46a4b51daa89d2629ea3a855548a4649342d034ad1d1571f329314660b65)) (br 152 (k 8 17 0x1c5610835093a8510a4ea16991724c8bf44c874153a264f21c4ce97482a652213243aacb930cfe10eab30cbf429b42c855a284e9566a2760a2e4bb328ab2fcbb4282c2769ab086d20b611d542275051d5322aea12756d428644c84c9b436d85223c9054e9762705589a855094e5d97254d0b4e8d43690a29cfe5d86d4e85393e4e9b572430558fea11d4da4c8fa5d8f21d5220fa3993643a8450a450a4153a7b1564e9865f9764f5725f) (br 159 (br 47 (k 5 13 0x152399224eadcad22c8f30c48986ab32cbb296b9) (k 8 20 0x414ab5a49dc8442d146271642d532b8e242933572076b12a2a91a4e90142d8489a074d0911e4851cc9d5b89dadd264591e21a7d1cd7e65890a027d15556157614353d6189d5c9b412641248412e91340e9a2b90a4ca3a2acb71e4a916e55a14da190da23cb929d222fcab30d525d89c5494e559325c93a17e82aa479214c0a42809f4732c29ea1ac3116b9368d44e8f228a49484562ba3a418a72dca9156853690c4c901428e221471266d6254992149db089dc4d03a68ab2dc7924430d568518648aa4da51)) (k 7 13 0x13755c4b68e5d5579daa7271579d93f1340c90a570b24e55caac9e76a3a6e8f9614050d81894aa49d22c5b9971f4dc80c0c605134654290a83272a634c5cda1a5532529ba4ec324e9da8e9ba3e819eca230ccb274b92dc8fa26819ecbf4d))))))
(br 101 (k 7 12 0x2968ea2f072251525c8a8954b9433702ca55128a92ebf11744a5222f374a62b0514b28d424c88ba7d2e25c9120e93a2ea31323e95a1f52b3d25693a0f4b5587b15b0b1464392a57aac55b0d7eb910e4a94628cbb5f8bb5084392ea355825e829baac43a84a2946bf5692928e0aa5) (br 110 (k 8 16 0x2b4670c24094a594346b1f48e95a9910656a7450469294b21e92b4a52741895a6e89adcce56aa48f8612c91e5290523a8aa4285a269589b9cc8920b218fab522484a515a4d93e914c4f2408914e898a4443ab45794a56c9ca393f212428ac2c93a53071224855a4fc4c36a42a28ad4893b2b50b0c8f8b69d8ee508a14893a4b42ca3a339dc85957032bd7eb90af5585a4914864e9b8915160e60656a12269eae586bb) (k 8 19 0x44c7c8555443a9690a84429433705495c4759c878fa6a90c1422ca3274550b286a5449a1494a270544849d564992b8b986859fc8ed1485abca352895b0d1742e2a1169912645a852e21d172649754afc15e3e1839daaf1730d7eb323e45616958a11cc792649d2a57eb713a2763225459d2c95c4d421223fa965b28556077528aa8a9fca928c4ba625167e8a96422c0d8e659508b6818bc51616469863d2524ad378c93b938a2a85374ee2f01186a399c295153fad2a29464e8ab4dd2757c742ad0b8195ead5fae42d896c4d4b509562855a8284c8998bae42e4a55090a57aad7ebb)))))))
(br 131
(br 102
(br 100 (k 7 13 0x10352c5496a40c81a6f1d25d673b2963373347566ff0739994f1712e9f07e4cf1ebb8b4cb533336bbca51d7fabe232ff4ccb5a393e2632d4ee2ebb1665496a2d64e2a4b381b3c27d7617b53aecb613ebb5a8da9faae23d2927e6616cb51528cccce6c3) (br 140 (k 7 12 0x9993b5a99e5488b1cd33618ff57a0c998a79f95e51896a8c61abd3733d1c618c396861ced5345e6693c044ed374f56a589722ccc39f93f45d4630c874ed5f1d11a45ca532cf64d53b197174c87b265016d88a96a8d5c962085b4a661a56aa161aecaba9645e6e4c68e9e91744e5a2ed538e8a3d2cbb9a8abc5cabd1e669f) (k 8 20 0x9f2aa5da022ec2e90b0151e52a10a92ccbb58d43150c333e4e25c9f1fd769fc74286bba49969dc5c4cd3f8a93b525474fe3a31e99175792cd4d9a8a99e9274566262527262995d5616293149e0230c6f27ccf4cd3118667c542eccfa49969dadf179b91d4c51744ebeb526a9885a95e834049d8c6bb939274ee274b1669d9b6658b951cdb30d7611a4fa2e679fc8accd579babe44d47a58b92a427d3328d76a389d9fca38ea02a12381468d294c35da3a53602a12028911aa6ae4a92884551d7f9b68ba348715262b3c14e4da66a12bd76c32d827d1d646aa2bcc380a621658aa119e4f91ab9224ca13ea12e489294a732cc530cde23a4fa84f2266c3147998fe51aed062048ed841a5865293ea14c49d99eafa8e4fc056a23aff21d5f45c8ea0254b6c98a96809fe6da7d2f2d)))
(br 87
(k 8 14 0x44d3d087a089ea15334c66e2ee32b12a45aab449d0e23a5d585562aa55c9d6a2b3294f4b14c49fc766ea584914298a156196b142d4d645885558a093f9bc75334349b9572962b8450a9a448adac8418b695b390e24e56a8491898ad2aca59e84fca49fa7681c75276291d5c89552c911224693e792a4b95db7421cc32d6660c5aaa02ab1566313b55a1ca996a9b90155b0e4e49e1a49d3b15393a7f378e9371864fa851d09f3692251a66b10ab30eaa1d8ce80a3ab52e6324dca325c28d42832ae524ec9f3fe5acb)
(br 93
(br 101 (k 6 14 0x2d55f12a62a325295a5a8999e91945696465334c51758adc6705aa556e8ba5c4c8f67f048a84c91fc979ba669f) (br 109 (k 7 13 0x14d4a682a11dc4bae73b11398a2a94d7c4ee82ab21415c9ddde4f4b13b52412a2ea15a9524ed73190ab25c914fcb99d9414ee4e44d27282a2cee52dd0a324545215421a47527cc30e22850a915a89112721542b5514a3528a08f64fb7552584b52142d92e42a454b2a58a8087b28c5f19cddb0e8b9fcc3a7d732d) (br 97 (k 8 20 0x13749ee6c0a852d33e99a4f3b26a99933435199d89da9c99a8a48a3c549dc8a976e6b28a1324a52a4c596a93590771ac9f4886e5ae0c28e8326c2b4b541abe8f4a8ce4fd9c2539f19c5ac9d339d9274a5454ce5aa4cf407eb55169a57e6aa3a525dc4f16d5f0b796a633f19d9f9d834ecfb86cda8e83479373b17c6709ddcd6f4c5067763c5b27d8799a4f132769ba6a4ee66989310a6a0e77338988516a48a667719e4eb1) (br 164 (k 0 0 0x0) (br 110 (k 6 11 0x294732263c946b92a49d93e9122e559294351349d2d45ed227d174884b941435295bced4727d17998fec9) (br 100 (k 8 20 0x12724eaead24892e3f87f25e669f8a5a7f194349e9623ba7f1d4a56e4651d49d4b318a08f258c9d0d4cd314a5fe2dc4b18d338b80d49d93a7e89a965b0fc48a15573b16e4f9567fa8e4ce322153f94a4e8b893ad533e4b76d687fc193b58d334fe7a58541ac8ab27d330b55edff27a593b12e7b15cab27d1789cb42c2869c49ba1a9aa6694a2e4ecab93924488fea923a9d2e68510b91071215223fe0c3d9fe8b93f671338ca4f4b4a898da41ed419d8ae4fa2e98ccc9189962a10bda549f94a6a86a6698a5a938475334a52ab7b393b51d5f16aab27e2649d6303) (k 6 12 0x13f412ad032149d90a819039ecdc4ec7793d2c0a34c56e71215220fea1528a5a853e558ab27d72295532d)))))))
(br 84 (k 7 16 0x5054d93a669bad45aab44ba1a8b85549faba5e520b6a5acc9727c9d94239ade6612a4284ad56a29fca419e42d854280cb60613d2c4f73b0fe870fe4baac5596a42bfc1ec9326cab3a88a4296acf93b245683da2e4995699a5485648c928d6edd24e45ae4db06ea8d3f40e528b86493ea0ca44fc5e5a54c9ea6ea5cec9736cab93b144f49ba328b9989ba1ca720c6b26cdb1922b73a8096cab22e4ec3) (k 8 19 0x49d4b27c8733cc518b2d37422d46598ad5585192755d4c55d7c9e8f24a96249cec1fd2645a96529625594b51bfc9692e39adc2c667176591749dc26e88ea62a3cfd4b49c41a2a9692d488ab4ee3a8bb2db651c24ca72ae76ad88ba589321a45a9cab6da27270a0d55012b4a9c764ea3a2ea31279e94b22ccb51a27331832773d93a8e99a1a8a8ad5fd6351c9f89899a5b13a5c0d9e27a898b144e7e32cb33fc9f9985b9fe4fc645b94e4fc4e96972967f1fe6587f5591367c9c5599e4c4c52e4ad89a1a24f752c63b03649134cd150754d8ee1bcff4199e479130dedb45c9c2564e9fb066d9cd86b5)))))
(br 101
(br 93
(k 8 17 0xa7dacb7d4c5bd7ca9d0c4c53f5ba873b16e589375359b20d2d464bf316bbe1cf616a1dd065f8dca697e1ccee5b94fc993c99936bbe1d4a4dcbf0e199c152d8a8b75ad3b4b83c9067b1055bac24fa945dd4f3d93e97b7c5c9593725cb74351da98b7b59374aebf0303fd34a6a3296c5cbcace95a77773d8bf5cc8345cc645ea727048506578f6b79fa5613ea54845b93f151ee6e4562e45c22e998a94b5328a909ec5ba2f655049fa685bdac3da9b374ad17c98b5adc8acdc9bcac3d94b2745f1253515bf88ba948b94b4d17c8bad715ba817f5b4c53f3d89f3862a244b552cdc8c96a1ed92b713b5bd4a5bcf68ac5ec2ff)
(br 102
(br 166 (k 6 12 0x2fcdb9390e4b8af2d4bf2643eac6aab8a0c0ff5558d4230cde28cb14191f4de3242d335f9332fd2e28cb18ba7c8ca2f01) (k 8 17 0x4c55b4fd1522a4cd3f40e56b88ea4cd3f40e3a809c44fe329ba9682a142d451afcb1418a3259038e8b93a95e20c4aafd3e992664fcaaa3aaf40d339b90328c95ac680cfeee28d3f4cd0b40ece27c7b24cdb15f0b4bd84b1881cceaa23f3f4cd038ea0225d158b85796aa12e48fa669f47501b0e244cd77438ae33ace4b9158ba4f7f095ccd5158d4b267035293725d17b4ab68a895a774b40c6da7733b0dd48c9865a9721b69da2e85ad46dae4bf30cb1958578ce818fe790fe57a8445d4142c815c95e971fe1469d4848b4ce2ebf4f8a125c428a352afc42d214996261ad6035705b5cd5f1be82a588ea866e2c298aaa80abca32e49bad65a4fc93a0699a7f1d149554b98e964671469f5f894a6285a42999152963e8ba7cab8ce8bcae0b43))
(br 87
(k 8 18 0x2428adc555474a1943436aa8095a8ecfc8ca429495b3b172629c22dc872763490e97488b7204db2c4ce2ab4b4ed7b2ab3f418abe4d7b28c529624c58a122a2f055928eab4b0508f2492154abba9a8a957434f9775345f454b52a69da5d3f56a3b1f14116e8753505b595f2595f16b4d47586505574154d26ec3a9891475b659d4b534979dccc27d7f2b63e8a89790841956b719c9ecdcb5a5e7e5bef62ab1f4ed2d4d5154844ba7c90ab501abc2c52e3e9994152ca6cb4afaa69fa96ab2be99c156e16f3342d3fcb8c3a66a9c7d4f42d3f4b85fa7f2927f1fbb8a9a9699a86b726687b38b0a9b5520c99ca42d6c296a2a9123e9989794ab5219bc0c30cdb4895a80896bfd5336d3b23a80aac559b69dafe862e44ed628316a4bab69b27)
(br 90
(br 166 (k 7 11 0x10b30cb76d946a10d29911919f4b4b64e36c934b9335b845702a15c5414c4b1aaa0c284a38fa1a998712055126430d7ea193a2e186a5ac28926642ad22e45d27bb93148519b28973fd0349ea6256821566d17d8640d62c9) (br 181 (k 6 12 0x8ba2d1512b45d0b21b564dc34aa75747d0bb18cf36d1614a9b4ecdb33e669722e338679565ccad0b45d3f4cd2ea311f1dd374d4db459464ba674b0ff42eaec3ace4d48faad0b4b89120c7725d6f03) (br 161 (k 6 13 0x8bab48bc04484ee3396e2f8aaad2a5a5aff36d5393cfc8ba075b055d064e8bcc44152d546568e861a8541aa9231508f2acbf81a6636c8f4583a9dd46a5) (br 186 (k 6 13 0x23a9da83331558fa5686d2d03030cfe39917274cd0328d9e45d3b42eb6604a0d548f11eaaa169126d2e14258caca0a2e95a17012454b57) (br 191 (k 6 12 0x13b54e2f332574b25699c0ca9a073f0a36789b2aca322d4a2b52b2462a9f899c5d5f60d534ed410e6b7122ab09195b6d2f57) (br 196 (k 6 11 0x40ca30b77fa06a9cfd332a71715336cb8d064e819039fa665657754d5f958a79369728d032951585842eaa36f0247a5c99aa6cf4562f57) (br 201 (k 7 14 0x1314f50ac91d48ba169125aafa9701192338ea4895f52e025d121648ea48858a168580f655516225ccf648b130d0b809239d09134aa61b69728e1658a64a998685ab481a6e618a37fa3a595534ce2f61) (k 8 16 0x5b98655972489632b12e93a0648d8c5b963011364a962c922e284b1246564b54b808974c4cf648c92444b66a8caa301eca1445e02649174eeee25ca3a99221b6972430328e1616598aa290cac91349629919ead9815552e9f9375a54b5c541554918aab42832b58d534ed374752e54d379f8bbcacad5051d5193b9993f28dfe57c98ddd53476062b6c5b06b99659da5d1554ca9cccb2dbe2f6127e4ad374fd1d4b9465051d81a668b881264a52843ba4e259a48194a9e9470b30cb114130e4e9fa0695a165950b2c62f01216618c35050b8096267133a0abe9584cc9d3f4ce76456169110b2acb724d2e594695059e25d039fb246b53b16d5fa098685ab6af9d))))))))
(k 6 11 0x102cf42cb12e4a0870d052e50d4b4394d93aac5084392e9f1d4675c89756963051732d0ce4ba4ebf)))))
(br 91
(br 171
(br 87 (k 6 10 0xa111280ad4a92c45690b4f93b44c4bc2d2227d62c5156e12e42b6962da767089f62b744893e85a02db) (k 8 20 0xc927c9923c4ad414051247ad436d524fa149b0db26d6a911b626d6a9d256558d611a950d2755150514d4acb42ccb71f05b2352a568c44d0953d8d639a84936482868ab28938292ac9295ba245015c8508772b1ec958f6a596d7e6d870a55014c491234751228f2b44d8663495a7324c112509ace6c53747090adb09e359b6cf0a59595a80afd6a9720a5591f4552b5a93b4dd3326e80c843da9655c4d2b14e5699e80a62b564895c15722a4ab5f92147c4bcad0b2ad8b0313e998ce7f8a92649d29480ad4dd679b65897228e44e565850b265224fc14bf0ea338b14fad58aa3))
(br 176 (k 7 18 0x12b62c912754b18a6d972a32969989fa3ac52ae166dabc255ba98a2a9f95557d053262e9baec52d379888d5995e4853f2d5924c5763249d5fa2b0319261a3e3250a4e85966625642a2896d2d334c521145775ab24b90ab5aa02cf36d2e374e136cb9519171339da2ec92be9fb0d371174ed92ff5d890b245590d48592b528c90aec5a95685946bf8185a8ff6e9c280952c32e55f4d) (br 181 (k 6 13 0x11fa5a7655a166dabcc9156c3a2ebb20aa58bb6497e8ac0c085a5b24cf5aa666d841a02cf2e5466193b45d760f6c94ecab2d4a342cbb2fe0616270a32144e12c56a3fcbb6eb0d5f4d) (br 186 (k 7 13 0x4542bdba818f65d88fabd4a59b14b915eb19155db0c81afc6e922b496ac919e61a3e325014288fad5334b841a02cf2c4b95191745496a2edd30d37192ff5d8b525a9096ac98185a8ff385bac32e55f4d) (br 191 (k 7 14 0x62972a3055b762e8aa7ebb07b829425596a649765fa2b030dda5a76559b65dabc6d96a1ed0a4e82d63e99d2c9d8f655cfcb92fcdb4b841a02cf2e5461354a5429d8ef1316a999333db2494a5ac33fd761565ab24a32ecbf8189aa5296a32144e12c56a23e7fa8571544e16eb0cab2e55f4d) (br 196 (k 7 13 0x14b31462972a3296859b6af1428ba2a9fa6696ae69b95ebb20a509565796a64931295765fa2b0305ad2c7b26cbf42cdb4b8cf2e54626694dcd8f5949fa9f2d45c64bfd762ac7b26ca342cbb2fe061c26eb0c992e55f4d) (br 201 (k 7 13 0x1ec62972a3216559b6af25aa5a2e579869baec5a976579315a4b321d925fc0c26c7b2acbf42cdb4b8cf2e54625a5a53d4b4776dc4c99a96c34dc64bfd7612954d7655b24bf42e061fe2c5012b616c32e55f4d) (k 8 16 0x192a5aa42158a549b6a31ba3da7e52a2a1b6853262e9baec5590a5a8ba5d8a92cd925fc0c8e9ba6da025dabc2d606314db2a5465d95e9913b57a065d96a559ba5c97e2d592ad192618c34289f2d53a2763d9560eb4b4cc735ab24b906b2ad6acf36d2e33cdb2e5462c44ce7696b242c52d27d928a8f71713f508ee485928bb742e7219fa9699b0d371174ed92ff5d89dad486aaa809315ab24a3242bb2fe061c296a32384b15a98347c893fdbac32e55f4d0bea7a764ce2e414a12acb51ba52abc6ea2ebb6297209351b74db5f885abca5aed862ecb564852d926d94b67ad4679873328c968ee14254cfd868b89096b1364a6e7faec15ab564c0c2c4e11c2b5113509c2dd4f5865cabe9b9d))))))))
(br 86 (br 171 (k 7 12 0x2a45f93e5389722eb35ab24b91538ba3e2fe4e49e062fcb54b87b27d534eb3c44e6611eb593890a2693ad51649d3ac30678f8a72ae4e29cbf9f89f1fc8f2ce6616ac93160648893b0cb940cc94ed0c16acf2c4b9a6a8c52c8fa4e89a2d3b22b0b6197247d2149d8aaf) (k 8 17 0x40d3349d1744d2924219c8f50a0242dc219c8f40955242a14155216b8fcdc5097244a2b275a9334a5154dc5095f275db0c45d372e4c324ea5a069dafd5224e9ba965b22e93cec61aad6acf0b327ccf8fa2e4ed1f9384bc7c6924e8524d6a4851f4dd27282b581b24485292855e54890abc2bd539bace53c14828de9d6195611f9ba3a8bacc4315e55a96278af3c92a51a251529d6a22a2fb0d175d88fa76b52ed722bca92ec7b15e43a953f0fe93a7611252c9d0b578af4e92b0634ed13275ab0d7e10a81aa49d2d4934ecaf26e19d3b23cbf9388fa2e8e47d2756c3b16d3b57b0c12b2761956818a52acb98baedba1eca5acd3f23c930bec327c9da9c45d6653ad59343)) (k 8 16 0x96a922ad4b1fc7750c9d3345c8e9225d8ab24d1e5797749c52d1d5516a9f4745293ebb142913b85da4e6f24f4b3384893edd2844faacaf43a2ec514e8b8892650b45ce13753e27cce45d76bf0b3449025493f19d2b404bb52d4226a8f90b47e826f2838711faada57314e8bd7c6d9fe405265293f2d23e93d2d6a0de33d1c4388e2d8cea5cac328de5aa7cbb8284fe56c3a5a57c2d4b49d5712795c5d471638ba7ca393e670a11dc9f2155f8baed7ecd)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, false), (132, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.main

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
