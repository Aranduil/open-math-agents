import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Range split of `OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H1` on the innermost unequal reflection pair position `p`. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-- Innermost unequal reflection pair in [102, 102]. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 102 ≤ p → p ≤ 102 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- Innermost unequal reflection pair in [103, 103]. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 103 ≤ p → p ≤ 103 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- Innermost unequal reflection pair in [104, 104]. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 104 ≤ p → p ≤ 104 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hs : (102 ≤ p ∧ p ≤ 102) ∨ (103 ≤ p ∧ p ≤ 103) ∨ (104 ≤ p ∧ p ≤ 104) := by omega
  rcases hs with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
  · exact h1 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb
  · exact h2 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb
  · exact h3 c p hlo' hhi' hp1 hp2 hsym h110 h127 hr hb

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

section

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1` (p = 102).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hs : Sym 103 238 c)
    (hcl : ClosedState 103 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 103 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns hs
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedRoot : ClosedState 103 238 (0x40000000000000000000000000, 0x8080004000000000000000000000000000) :=
(br 113
(k 0 0 0x0)
(br 118
(br 106
(br 109 (k 3 4 0x36c64df2766592323) (br 116 (k 7 16 0x54845a2f4b31c97599364f8c761a8e0b69da96419367f2969d90d831375b51d5e14238a631d48d7f2d1179694a5c987330af28696618ee2fcb526a54934c0a63b505997fb550b0238a62a88d45798e5a9226596c54d9) (br 108 (k 6 12 0x97883a9a765b9bebf17e31e526f85f966a18ec8c2a325599525898e12254c956e166a12263a6fb245bad4e7) (k 8 17 0x1194a40f6cdb07474d632948a2a6d4b8b828e7b4bd924196f1945d299d83da76c9304a94a6472d162df1664c9722aa639232339e522149e899a84854b662b327a4b662af26291b1c4fd64e76487b10e91acc276c92c4f637b1c5c899ceca710a9b6495eb70b1599165ba7e326fc6c2d572588af49d1b2668daccdf6492f13b99a7e57cb52713f1b1338ba46df23657ade32266ab9232d1665bc6d27949cf1313f49cdf50a7a10723475272852a92850a4b271423eabd3f4ccdf64850ca449d3d94cb51537d821272bd932d4a51537e621c5510df4193337d234f92748e3aa124e63a242a4e29882a5579dab6739995e898a14c64e26cbf6fb2632c3031a7f315865a8ea4e8a92d4a692729ce15e9f2368a8f64cd2748d1b1fd3e52c9f54d2310733a3a8493c74266a14c53e3aa3ab98c85449f8cc6c27e331539d62cb))))
(br 111
(k 8 23 0x4a569b0a928ba266b8d754c849bcc428d264d860d3ecf9aebd23596578936196605ecae2a30ccb2cc4a2969f2452b3290abaa84d794827d4791a56a19b98f192a689a644c64624c9b30d3d44d6a469214dd415084f8c649b2c9b28cb30912256a4692f610b2155211148d8a90b7d22a5aa564dcdc59b1e32b12ca8f9228e93e11950a3450ac450819d174a8ca8ac8d3328e329f659360af5262e9722b1913ea12d5660b7598a151c6451c8cbf89ae44a51e5f98e8e82aea71de768b9ae4f98649cd727cc33d906959168f0c3a4d15538997211e409724bc4cd74db245991a5c8b950ab220d1d4aca15f92528592d91864dc9eca65e16290cdc814a62e485614753d17a5397e619633156e5689b4c266978ba824aca4cdd614a63269b6ce9)
(br 116
(br 104 (k 0 0 0x0) (br 108 (k 5 10 0xa5264bd27ccb26c5995251976a1234b716e23c5546e42b5) (br 112 (k 7 16 0x2cd3a47aee5194f23d3f3ba4e6196f2d13a55d4ba9c5c287174ec85375153314f49b5621849a5ede10e4997a50a5eb655c8749d5945d3528a99c9455e829ac8450539ada6299c755e12699abc77518a518298cb5211429893262c75771b) (br 105 (k 7 15 0x12751d3b4ac294a93042da66bb09f4e4a32d6928f93a5625d578e8bc94aa6abca98b91739d4c8aa4247a764852d4ad5747667610c13149da94a92d64e97a562849513d51d7ea5314a92d62e242a52a454a5e3b370abcc55e4556a5d8854ed831b) (br 145 (k 3 4 0x12f2d12ea3a9f3f) (br 90 (k 6 10 0x9796d15410b745e5a8f11796cd4b911ea095e5cc9c44aee57a4e8ac6c22889324bb2ce824f941479412ed4b39a3721) (k 8 17 0xaf55c2bcbb2f51b92c9d2109522c9b1dd2726317579175989b2bc8b5b89b22c7b26493256459264a936b712a3da7c4da8c2453e5e91e09d60acabd4daec498815e86b2aebbc6c8b4491b4a5795272e2047f0b63f8d625a248bb08b74dacd2e08b26d6e144815ea5c52d3b5bcfc4bc9b4ba9f1b49c4f932bb30cde136972ae3f92eaf2ecc33c84babc4f926b32dd0645c9712a9924eabab69f92e4caeca90ca8d93a51b04abaf424c9b4ba9e27cce8bacc94aa6bb9299391ec350cb461ade55c514b623d162354120d363dc855e1363d91eaf304bd284b9242a5acd2e61c25d364a967575dcb711e5b8ee4bc85765149a93aa2c84a2aa7259f89b11253536af05b2464a9a93a90a52a1304bd2e423d5ec39384feae93abc9fa8496af425d2757b04b9121ab91ebb92f2a64691e894bace36c9)))))))
(br 108
(k 8 19 0x2bea5ac4d109f65946b3093b2c8da428523d3e23d2623e764552546d3b24e6e68aec0c729d7645cbd3b21c2b9024493a9f23ad14c88a8be44a4c9f345464955511290a7c94c7427d2b8aa3ab93456e0b98aa7c27e5e8722a90a4a4e932b716ed165afc4f851d368e9228728c5ca7d6246ca332c23aaaaee93c6d4e0f6a75192a65a0d8e5fc31cf61ed431b53450a3aa693ea3a8c488874dd4731d4a4fb2d2f5988ea564fc9453a4e4fa8c51821cdd274fb2d7f231463890a28c992bf1b4dd765f88748d961314ad1d44c556e11f2f32cb726e5516f1b90ad45d8c72a431d12a7097a1c9f5997a4dc9f588b32c58e85166bb152429625d9667b9289d92791a5ea72a4b113b27d734bcf6bb09d93e919eefe495551c4c2b38d8bf2cc1ecbf17cb39289bcc6427d0a6acd3f26f31929c42751b4de42486628ea256ec9384e7)
(br 114
(k 7 17 0x11950c988da2452e4c94260b2c65c6d230b92c4c15da86285665f8972fc51e32990b92cc9321d478ca2ea117ec1659292fe4661c544a44f96652afcc3091a25665db2582262c92a7194ee371324a4e8ab93aa3a5699adc5b9872f4963289a6e5ac8f25cc10fa24d3320c9b8c92a62adc8ba8abb8db8425a57c553f2963291896b2d19509c2d102665e49c6596d7)
(br 105
(br 141
(br 115 (k 5 10 0x60997552d45a9833915e4a9361326d4cc975494e27a9ca6aa760853cc56ac916abb) (br 109 (k 5 8 0x8f1ec5355e58a2442962509128cacc5054b4a8b3aa98b311296290ac1) (br 139 (k 7 16 0x266ab96a51a846094e598994a9133d2424854a59929485392ed82c508d2d656b8976a6a726494d2ccc9aa9554acc94ef4a4ad4f0bba7a7a95d57365c4bb325390e24396664d572255d4d196abd570e4e54f5342850ea696664d56fa4ee6f31) (br 157 (k 6 12 0x2d5331ec9892e9316660a62438c64ccf60b5479b4851ec9749b2455cb5aadc45a93153667390671dd373d8974996a1de66bb0a152a7a6293d315671d) (br 151 (k 6 10 0x16729d2711f5186729d275aa673912e338b53054e9b8b58c75b0ce4ba4c49a9d0f2b13d3e853cc52a4c6c22c4b32f51f8c93550b2453a4299aec5ce9e9ba7b1d) (k 8 21 0x26f06cd8cb49a847d224a6a533113294a3ac5039936a71dd5715e97af864a5cbbbb91f55c8faae7716aabc9c99aae39a5c4c8eaa74f88f17c53a7c578e65ee9e671574fb1f270d8a931471272a5a7a8929b191389f55c8f92eabafe5dddc47d3ec7aaf271995719c98aae60c9c7f531152954e2f8ce265333b92e47c7d2ab2912e93af49930ab689a398b23292a3e8c128eaa62d7d3e4b2ae63d770ee4ba4eaba7c3f13e4ba9dac535354c54244875265294758a314539964fad495a3b572af7b119abacf33a995c536aeb394e29c53b3f8729f6715f5715798a3327a995724ea7d4ed66304f9f454a544fa24aba669ac66a66f2eeb3a4e476ae7b133484b5508fa4a85aa8495aa8a132caf6294e87))))))
(br 81 (k 7 17 0x6bcbca39ae35e5e73d0cdb0e7979b733087a39b66bcac618f62253e739af13112549426d9ae1af310b535cc1c28fa306dab0a7a89132aaa5495a3a41a846ba3ee736d035314754d123e8714a9ce6ba3a5891d509b61d4d7186439cec136ca1479944e5124ca6a608d730662aa8ca10e46b0469264a9628871864385e10cad8d55497c7483509ce45d334adb729) (br 101 (k 8 18 0x5bc90aecbd2c45095323d4a24ea15a85ad4e662d50217e52cad3935d12256409dcd758a4c9398c5a9631f23e589af5f1bc9b9214a64e99a1c1fd57a994d1026d4e449d5e4e0a5d352993d4d8335e6614da9a4e8f2aab1cdd1d4a4d71ae94e0c49cd7a9a57778fa7c25d214748735d274084c64f5325c8735d1e1b4a5224bf1429704bb18574da9e9f1154f6563a93e2c63a9ca1c2c63aa5a727b9b92b0a148481b0c75394f53135e532f16b4e54d4c6664cd1db492b474da1dcb119caf0ea875aa421d52f4752b5d5434e4924c55148495a84c1272abdbce61f4651ae89112952a6a12a64492a6ba63a715398943991124a939989af8b0d7449437d03ad4eaa959aec4afe2d6ea4ccb59caaf6f409312253d2ae99b152194c5c4856a60976e7) (br 96 (k 8 14 0x2aaa1224978cea1aae6dc7d2b45451d3b898874ee4e8f96b50c5b739b609b3153e739b71f4ac27c8950aaa629cf27a9a3c30ce736e3e95826d3e739b71f1b690cac73c544548550a7a449cf1347d845285e962654d47544897a2f533e9ce811394bc9c9ec5f8fe2e455334ad27438655b4854d4abd548ba4e8fb143148b52e3f314f4b591e894f893a56a14f447a258623e2da7cbb73cdc2c2a5455351529ad55429e82aaa11deae9692b8fa7c4e485979ecaaa63174ec50a1d8a555b729) (k 8 19 0x4f55539c4498a409cf375841137b2d5578ba3e730a727d123d92e8f4a431a8e73883379ae4f92e52952538d75d98a1429e91221d2b6135c214b550ada2fd129e8fb7d39d0213e33aec508fa5d93e4b8b54493159d7e295316295c45cae3d93e3b1426292a98a425892454d6d508fa4a91598a7a81242e79b9154c48935c5291298b153d39e5213b2f63244a5662a84e735c0b4658c98aaf9ae73d445353b8cabe739af31286c391d4e52babaee232bd5368e224226764c96c52a2b2b22cbb5389b16c7b4387b4b9ae73d8447d2b45542738e7464d79895723a4baaf3b2c713152649772b35ce7b0e6439d4251cc55ee624e48fa2a95a26a135c2948550a82909af1923eb2a77311128ecf4c539ec37d14d5098a988a6449ce5ad5b2ed51a98bb476762947d4549795cdc8a90a529419ea626b98a73ca51f2f)))))
(br 109
(br 141 (br 140 (k 7 12 0xa0a44a11e4d1302a7a762bd3b9e94d96a545096268896d3d1f5652a2a8eb751525c9a25dd8527668cfd231474d4a8518f65ba546a48d3f14696d34ca12e58dec7b1c4cb28d332ad542bc9f2ccb132ef62474f5194f4dd3b565299994d909a325162284892a4d19093748cb3999462f52d25a2891a50a1522a5) (k 8 17 0x832de5da636310c2f51e2198b3324c4fd12b3166578652252e173773b94533a8fa8c711128f252855385296644a9c77c386510a52a245c91277ab8873564691e3c97242aec4790ab1a86af2ce6ea134498a9a609a23049591e97345522dd31304d15c8a7b054d9489c95297344f24c54d3044baa4d11e460a9b294181952b9898259ae42ab4fa69672929a9598259aa5432d04867a448876f1bc5e95e44a629dccca7346722f52d29caf4c53b9492d14ebd2bd521a2af3c97227a3594e68ce47913357a76a91394dd1799922b94694f29c92b0aba90a52a24304cab92a54323)) (k 7 15 0x50c6091f2f25ec1a2e59926972c212ecb274a14a5379f929a584e6cac2a34a157c8c2de3e919a2d724a6b92f9bc6454a9232d2f8e94527f1d949c24a51d918a99284fea6a5a525ccbd2525f3711ee18c94b4fcaf247312ae97c74e18f9ae23363384d768cb4b0a7297a6e929258c93128665c74b0a7f2948d2526ea489db159548e5321054d4d292e65e959c292c64d1969af33))
(br 112
(br 104 (k 3 6 0x5094a90b2d2f13aa3) (br 141 (br 145 (k 6 11 0x12d2f49730460d0eb1899306ce339193164e2738f9ba2eaf17a57a8c4ca422c63a585319c8af4e632cb) (br 139 (k 6 11 0x64a572527a95cb51d0cb2ce4abc92b515b4a116e5a9663c850a65762f5924b657310b38ea56c525a92925516623158339) (k 8 17 0x16d92d041964b51584c5243311532d24a98a5a95c644e52b8c9459888fd064b6b3129cadabc864977414e64a98a5b6503db26ee635632de33cad39a0d6458834b24b115932a63414e64a6293914d92d06335f27a9c8b12634110695dde326294d1773192a5b350ada24994e4b36293d4aa4a26457b2539988b2aae65cc4c52cebf1d27e18a4ad5d5e19d66658cb2bcb34b8ee1764c4c1152b364a569cc9459ab652aae9996a24c9555ccb2ce9b191572f36532d2d4e662ad9671d5b825ca5305364798a3588ea5cc11828f96d062323e93a9b5dadc4756eb332cc612564a5a9ca568eadc5baccf7530b5286321312d6331f9cafe96a3a9594627e60a63396584d9671917b310a58ca62a2a3aa1315772f))) (k 8 16 0x4bcc32ed532dc9d13b21242b7abea3ccc495869797f27145988af4f5125098a5b8348f24caed2b08faca4457cde4a147570999296e65aeefe28f25314abd2569ba8a5d557f4765e2eccb1491a5762ed928ed14a1a5f3712a9d909251375164a62b044ea8a96cc56948e7248c44a8c571768f1769d93c5c126cb264aa94752a6a0eb574293251a9a55499c7547978659ca765a16e9722cbb2bca322e5da8e5b9476f2ae51a9a9cdf44ecb748edf21478b18bb30d3acb1394ea8d254be4f19)))
(br 107 (k 8 20 0x12b1464bca5c8d968996f191120a525d973b12631caca313765c8d13091cdc9d65a2689146918cc9c13a63b2d1328d258cab2991236592344ca2cbe62aca824d4bd246cb2dc8994995cc489a87418aae49385cc55965ba4b2912f4a5964acb38c85ca52a314b5cb2e4629a95947194a4b9058972cb8c9372393ce49394628d2745d423d8e62c4b739c39d62bb09321e5e4f9cea195ab616a5793e4bd624c9cecba18cb26e2ee5e8fa0d4313218c8324d96a19d847a6e891947d2924496a57849d8ea5946b12bd97191329bb149128628e5ea19184be328bb2c6594248c8d672127695a4622a8bb2c51adc91ce49da47295ccb42ce2690b2492a2a5ba42d1) (br 89 (k 0 0 0x0) (br 104 (br 144 (k 7 12 0x177b7a5a15e894e4a9beafc4b57d5fd2c54a844ca665793359d972311f65a4a45539bec645d8b72bc98aaebb8c8a1a32a0aeccb50a471b2568e9762d246a5a990675295ecb0ce5da3aa35f93150d2b918bb4e52514a92a3632c7) (br 141 (k 7 13 0x2d92263a4c6398c0deae489cc63a6e26eb78aa7f3318d5b93e538b72f546146b729d37578a32dc674dd968309f28cb99893128d965293960933305761773f10a9acc4a58ca344658e4dd7728cc757c8c419462672d5049290a4c93f195d9575dd3745d96a122a9289913f791e662ac89fa629ad545e9e48d11f5192263cb672e7) (br 153 (k 7 16 0x26eb732c6596e60a4a286af28cc12dccb2f6722ee8232cb749632bf26ea09378ca0ca098f232d28ca844c672a0b9c73a4649561988a19823ca9b3139d7213731e4aa6cc6b254cb92a559a09154c6332d) (br 156 (k 7 14 0xb715e519825b8bb2bca36584fa8caf5e8af5cccb21d8ebf09d8c93f9ba0c63a3b232623d90a9295331d374c8a72a4b9131205465bb0ccb0f6bb07f5da7e51b051a18654972c732e461833f2ec28f635da7f6912453a2e27d1d5c8b932902a30a1cc55958d329d90e474bb49b1d7e14e43a8e9d10e812b28ecdd072d08b91857996518cb532753731e2ae7) (k 8 16 0x17e53986466a273a744caa28113e8e9ceb91193f841b2cb7b4869464b9518739429f13a40a6e834765aaf0a3c954325e3fb0e5b86e51d34f62f89b93aa123579504b960937226284af32ec649afc50d045ca6f198aaec32e6257a3a7392f24abfaea4c498d8e8697a328d159338b25d851d0e3abf39e5ac72aa8a82ed5996d4c9d2a719196619273750941469cf5726a9ba469891358cbccc45fae44dcc792a3f5996863a447573896a6f254be334b15552d415fa6e32cc7919574be3273831d5765a5f192d25c88ede569a1cc65b3f))))) (k 7 14 0x2bcbd2a210b29ada431b2372f2fcc108cc6d3690adca58af93a329987b226366092390a8c2a52199946c305349f5dc6c29b1b4ad215b97e236b76592b29a9cc6d76998c8949199cc6d334ac5ba931330d215492f11430e5e89a664cd13a395553647192045ba63490b78cd0499a564be4689c856208f2fe7290c8d2b44d1b1465f9214e94158b2c90a369ca9aa0aed8315))))))))))))
(br 117
(br 103
(br 116 (k 7 14 0x2fc61982a517a5d9725192b53c5dc7d23a198c92883224b9a1abe28ca59a9c49ab6e63a7eaf91eada6ea78a127e56919fc16ece3784763e959deae2fca32ed0e4b957a7a6c53ca7a3b3347a8ea197e16c7724d36b7) (br 115 (k 6 13 0x49c8105caf2b4d46569aa329092b8b943466464acd793c4493aa69a9ae24e99284a8ad4d78883ac445d2055954d3b2f53535e5739) (br 107 (k 6 13 0x1254e5532b6b29269695b24ee6a9c9c93a4b371364f885a98c64b53555d474dec6162854446951c6c56eae28e5a88973a3cac4faca5cc8cdb24ad9) (br 109 (k 3 7 0x48cd95ba4a9ca9cb9) (br 112 (k 6 13 0x11d1765597e5898a20d4f570bb5bd0ca10c3a3a2f1125a90b12474832ec88a7659bc883a4c94958a18ec6cd9) (br 98 (k 5 9 0xc147c8fa6e2c47a4dc962cce48daae60cac958b3250a3b042254b2541a5723) (br 95 (k 8 17 0x5252d4e4a7c6d434fd7f13f1f36450cd9bb8a34f9872b2ec54622928a74952b1399998692d0e4e49e364955f6c9114e4c122260946a74963e236b79bc7499afe9ba566cd4c5ae22a19434acc199aa66193f238722f66193e30e57114fc95ccc4768695ac71f31895c45334dcfe4748dccd375bd1c2dc3fa7e4dcae2226e3f411254dc13a83baa4a30d3323872474ff119384a96a52a8b1156632474d95bcec2669f28cc3939438f8b9466564ad3f5d8a09865b21c4d9c9b250495a369ba4a134754aa6453a6ea0a4ac12362164e3063e893663b35) (k 8 15 0x2dc5bd65232825bd949c8a08f6932573327d3227d2b50c752dd1b919b33516eb11278da46a19235baf426e3e6c94f0d258945a0c7ca79513066651521a1c9c8fa9f179c83669e63c9d8fa731918d271fc3a8aa9292a9b4f84dd3c4fa8258c7c25d3717365760e293c7c5ba7a2dcd93ba9e8e20c6336451ee6af933364714649bcd95f20f7ed69ec5a90a4ab5a929a4929776b4d99a8d98c8fe495369f0c19aa4a5ad0445e6a5d4a742ac65711))))))))
(br 107
(k 8 20 0x27d492d4ad224b312559913133254fadca78c727d5aab39c2658e59a42aaa9ea19aa58656b692131d133552b2869a9367da48c713e598b35bc4d433543f9415b6c2a4a872b5692b44c95acc4d47f95a7d7227c4fd45ceb11254ac5bcc4d516e52a56739aa770fe5ba6aaf8df478b846aa289ac4ab3558e2c513354bf59aec9092b3549ba263f9f535a486aa84659293f4ad35988d54d52b73ca449ca54bd3739d314ad239088b2dc5b9dc2a6770f2ad26e4a89aac89a56b1236e78b84be26b1226ad4c4898eeab63b1492a222e4266c23b93615c9b2651d5fc956e1723ec953e0b53893a3294b256488bae56273b642144d5b9822a34f1729caa2648d36126e4a3e8b927c5192e559668d065524894288f9686f2cceeb78d84b50aae8eeb730626db)
(br 106
(br 108 (k 6 12 0x889254862eb726c9f186aca9aa392716f299d8a6ae3198bacc45d66a124a9e8b794929a384f96f3d4652588b2ce13a4e7) (br 93 (k 8 16 0x2dc3ea26b188631a7c13f6b2955661935484bd5ba9a23e9f2f68e1346913e3f9dcbd2671f8b846a552546622a716e4f91718244add4e9b11347c3cc458e2651990889986318c24acb4771452c6331147e2ead14e5a8ad4cd252d4445193e9199296a9f9d84b8ab1f17a539fc2d5254866a88a7e8e12a4b90e7f0bc44d4b4cf0609b2d446d69da3ca592f1f23e4b098a3256a4a2292a978f8fe6326252c5b25e4a0f258c46329f8bacc50e6a4cd3e266424857a4ce2ee713e5e84da653330e4289966e9) (br 88 (k 7 15 0x65a7c9b13eab23cc70fe1c8d2a724e4d98e1369f45d6602c932a8ca53e419fc4fc5d4ea107d4f93213e6f1f48b45d664d8b731d175391750a249784f52db1c448990622e889f54e2cd128522e88a7697a84a4a2297a429ab2d3e484eb192328fa564b62e45d45535474f64252497a5690cf499adeada3e9ec64c92432d88ab4e126a2f54ea196ee7) (br 83 (k 8 20 0x12ab731cc32669f2aa4fa0d514ac2349b5dc465426093f31d136b11955542284ca4ad64af96a61982a518335046d0a6f1dd12b74f89a94390adcb531cc3488910b594a46cfd3531e32c341a57291355989aa7c75244ad55c7c23f254c692b489e8a147e4a8d050aa29f598a14c525559fc59a425eade53470911a52a254e228661ca451cfea1d2527509494a64a568b8a7cad4d633112565eb84386924b5124c82dd12608aa3e9369ad249aa8e5ecc4a4a23252844b53f4fc652b948949124ca7c754acada883490a9aa2531284445454d53f192b666266ab58c559194d48d4fa56b38fc5c6089f5b95ae7) (k 8 22 0x4ece139d2f1927f1198ba9a45cbd286769aa5e4d52f659c273ccc2555a59895accc99a9c227cad2862e73e0c9097a2331159a2f792569aa2e59dbc6596639d3e45d5a64d948b9ce70942385862f5975b0ad8ba5645d3520d2b59d44e909f2dd1759942569c2739d3470c74497a5a85ba546907d4fc64a109faa69da2693a7d55c18509969f44e66b789f49c9b15c2f3389f4fe564184ba35432de8e890ab92e938ce4da253e279ac50832ca1214de30a7c83449fd662d49b284a527cc31669d749cf291494a44b94a4ab24ad8b825c878bb24833f8c1254384bd439fe8e1351fe2ec920cde09b8ba8e6f1f42f52a5ad334ee4a419fd3e12a41a4a9f4e860d6d4d529346b9a7699c5cbd3facce938475559ce4441fd929589655acce1638b331c998792848959a7d971f)))))
(br 115
(br 104 (k 5 10 0xff395fa8ca714671236a1a144e6525ea64273353a94d4b5325eb04c7) (br 139 (k 6 14 0x1328c9472f305254848fa5223e664d44fae4b54a45253526c7f4fac42baa4cce323f9364c95126d62ad53850956934a423d7244d2b47d5ab163858ab4a761828d333bc7c3f8ee4fa9c95a6d7711) (k 8 18 0x12929c95282a691a648fa9ea668f8b713e5f9565356f494ae524a51f92b1c28f6150d624cc53d6e5f94f3994c848f93a538f64c96e95943908a79c982bd18b08f19ca34f90245c7d2f9a9330994fb4640972a1ac52913638a6a3b89b4d516a7151afaae17ca79fa9e8f85f26ccb4f89f47ceebb30e561629ad3d5f16ebda6b4750d3f2869accd2f14f94a722c53999c9c5894e61cac5c9024a97f1f26691aee421565c9271f1274ad1f5689593e8f2b5425cac4a793e50a3ebb63c4494a5a9085397eada3ea1987352268fa872116a26d35539872b88a771b1294cd8e918a726ccb1515c5294967ea691f4ce72a2a929f09b5d94e274755153ea4a5447d3e9792b4acd44ad62949764ce3ec788a4319)))
(br 109 (k 7 14 0x5455f2b443a6d1923ad11a23663a4755a8d92992a9ca68898da5a5e8a7a9e525ca7614157d4fb2a92852f53b08f42ab6466c8588b14753156c4c5ea4a6ca825895a9b97adc2c51d4a5424da4a47d254848fa829b07529cc94dc748ec655a226ad4a56ec7) (br 112 (k 7 15 0x4acab8893548632919b31f4dc5697a12658a9ead5982c58251acd4e236c52f4b12cc4fceeaf97aa76183b98653aec24ab353a5f1f479b3170c59783163258a3a889772f90a8e9b9354ed19445665bd5f2b44be5a2b52f9289158cad8cb1496a3a8cac43b8ad24d124793653aee2e2ed7ab708f4bd564851f44d8a5e91f53976bf) (br 104 (k 8 17 0x2649eba4b90e94aab65ca264daacb3060d6d1d254b98fa7a1836721e3249e264dc8fa263a9b32f0939729ba8d134c4fe3ace493a8e9bc6d7a28c97c658626f2948450c74ada6e9ec7dd2bf23e44cb35594a44d1f7497661c5c214a16094646d7e18251c7d76464ab89aa66731f0c18fa8f432331b2367b11d23a933a81fe331f52ab55622ec128cad46c9cc65432fd86a7042a9d5aa1a5e5981d63a5291f55531465350fd33391336164c57471555358fa7b5726a0618ea7a8ca431f56d0c4b5354ccbc569ed56c7) (br 108 (k 7 15 0x1254c566e905fe4b174dc92aaab98988cc453765859a27176282759919d8758e6ea3c85112e64495aa6892a429acdd673bc5dd2b717745d2732dd264c7c32d138897a8e82e56e5ec4d4d24aa395ac58ba3ea70892864a98a32092cbd5f8ec7d925e849d6f1313e5c96a5689aa44b561c6622bf) (br 116 (k 7 15 0x50c3257e47ccd76c74ad2717a0871dd364baecab2748d12e7f49d3f1f0aac86524a54763844a7298d45379f93e2ee5e4864e2cd2f2acad252b72958a2f4c12acbb8fc4d1b05993695c953a8f8972e64d91ec792d49549a7adc4faac44a565096a55b1c8ec7c5595a129969a4afa4d6e52b162717) (br 101 (k 8 18 0x2c42ec5aac5674a56e4652d4cd2929e9f132321631363a6a90cbc638ea5a933255295ba5a4ce33272fc31cbf9e8b15caf4c312a5aa6aa789ad1d3b93a5e5f9872b0b72ed7e91891aed8e23ab731ca38132a4de68e9f61a9e4f2502828b4febaa4b1cb328321a28aa3aa3a5a84f93237ae5199a89aa7d235389da5f49292948e2125293a96a25ea1924794acf44a9414cc991bc972fe8ab91299e89925c6f2fd733527b1d5ea4b1f) (k 8 17 0x275432cca71496155da28ea45cc70a32653e5398f1f4f66ab104662eb1598928e3172c48b96252accbd5d81ac754f6a28fa4ea197ab908526572b16384bc92a757227c9d2cd37334a45148528b474f572b12ed6e13eb30b15cb1d4231c93a3e28f458baca52acc8b9454f51f5caf492a324cc2cd678b92753e4aa2d1d729eadd4e29c3c8ca2651763956b12ec2dc794643ca3285232a558acc8ba4a9e9174f56663a3e4eb255b130ad5989fa7d3514a9aacd2f618b39e899a8e93a5297adc4aa865094abd13e1439faf56ea7899762e497a824fcf5451359ec745d87f598bd27ab29fd1d2ed56476760feab2ec6f978318b92acd49b4fb263ebf)))))))))))
(br 116
(br 115
(br 105 (k 4 8 0x23d3746d211aabb4546ab3cd1) (br 106 (k 4 8 0x4852944d2347c22e42bb224cf) (br 104 (k 5 9 0xb72d4a127ca30893056e8116f2927428e62bba7e609131b) (br 103 (k 6 13 0x2db412276156529624511335f13240d0c3268335544408af61af237881b5aba1fd3247d3745c84648e2a7aa315) (br 137 (k 7 12 0x5451b135ad89ad352393ca49aa4660902a093225d494d52394cb411e4fade4657c8426e4e55ade61a371f142b0aa2b895195a929092954d493325d186949d69a24329b2855a8e61c85320b7448d63ab1d9315) (br 94 (k 0 0 0x0) (br 139 (k 7 13 0x2feb69fa46c54a491a744fd694e92691c8494a6727292928c746d579e9499391f9f895d252147e6649cc54f66226250a64690a188a06b217e95996c529290d44ad9fca4a5e9fa6d279496f5f41ae56ad9965fb1c88d4c62a4e50aa329a682be568f1dd5b26cbf47d9315) (k 8 18 0xa7d4465a629192e5794733275291964f936bb2562e49d4c48b5dc7c8face9999695b0a26e94a3e5fa66bb4ac99ac693a8a3da767e91c842767e2865617f3349c93a673f26665a4e91c8449ea72b0ad15ab72a4c59599632d7e32c8326698cae4ec78892756c5f9963faa25ba4ec709f53caf4fd6e2bc9f62971526a32b2aa5f9869997b5453395c865249c99aa6a2cad3f04498a8d174691d6564aee6b3ab64cd2f6597ec70b7314a15465729a68b716f2954caf04cd274794249abe56b3ab65fb1d931512b2fd279492b6485fa6e95890aecbf8f8994ecfc5da5c4cc9930d8a27cc75dcc4548af30e5630d8f1548e231b))))))))
(br 103
(br 105 (k 6 13 0x142b4cbc4bd024bcb7d0b22b8aa23acd422d4f52d945f9572de9e5e53d1d66f1d12b4b66a0859ba06aab28d28ed04569125295257b54e5) (br 114 (k 5 9 0x2226aa82a1286969533725252a3a95a6e8d9aabf0bf2ce862cd6ec9) (br 141 (k 8 16 0x26d2b25f135644a89a95a2735265112224ce6a0e22fd44852a35549495099309124bf4244c8960a7a9caa3351354957a1c902a9a0a840fcc150aea3ca5a0ee35a24b9132ad1028f0654957a9a92a144bd88902a154855525214a550d44296a24bd7c2954244db45471a9f8de63aae3ca8b3538cdc59a9e51c974dc8c9b8e62c98251c61a5cab85c19e8e3b16651a47372432512eb954823e3b1acb34ad534728e97a3ea7ae62a52596abf872394711f27d2b2da1c974dafc9195e1eebe22d2eab95753cae24d0e165a29b1ac91396a7341145a0aa76b28e95ccca0c966ac9) (br 138 (k 7 12 0x11f4cc1149f528a53484fa94ea40c8c53d2f91cd49794366d254cc1a5425bd3d8951e472914f30d0220450d519aa853229f332872f44e532d05dc7c40ae260d3d1629290e245ba4729182b4cd44d97e95dc6660e2579437113b99c85324a4af96f7116ea1ad32192b24d5) (br 153 (k 7 15 0x1375b44d97695afc57d5751d365bb25233546aabe5b683770b750e6e9197e97c741fd925f8a3afe473b17617ba3aae9fa6d452fe8630e9b30f7b09b64e6d5f48d432f69dafe9e16e63d3eb615764d4d2f0bf61a5eab96f350add15956070ed3945bbaaf418f8a0cfcaf97f4f95929545432a66e2fdab2d) (br 156 (k 6 11 0x324bf17ec3494508a1544759aab247d2f948754d5922573522695e54408a250a568223f41544c992cb4d5) (br 159 (k 8 14 0x4456b51c89cdca0a5651e5ebf2be4b97e4ac56d5fa0ced135b89bc38c63fa86b5b24a2ac62db654a54727751a0c8c2dd35a0a4a565295742763e2762695d045f50294e04beaca4ca532112530e2691c44a0a6a94b052e44d372534311192a6cb291294cd488a6a4aaa54256d371258fabe958abd6c7797a269b25e94d0c9e84cd95754a9652a911504693aaaa4464ab72d647cb34bd13a0a2335649254bd1f4dc9bcad7f2d) (k 8 16 0x51d3750cb723ea3a76a18fe919492665f7b3548e92f48d37b696f2128e9b8fe4bd1347d379091f44d674dcbf061a4b2d8fa464ca5d466ad8c2a65e95a9e132949aa7f1aa94cd4a95094f4de2244d6328eafc8c3f8e254cbcd590b1c9582653597a568f9356acb54223f354948fc8592af03797f4f576c217f4f575828894f50d3b47e826a8d5276b6d7579506435704ad37969aac72835711f96aec3565aaf50896c7d554ad23242b1aaf374b91f4acd51aabb5fd4427aada57372b230e6a2153288cb52e2cb4f5ac4a8fe5bd058129ea0b0451e9e9da6f114946147f4ae8292c8592256a312f47d3796aed7f45))))))))
(br 105
(k 7 19 0x1274793670a4c7f14ac52ec3f92b499769f22a62aa45da8e9ec8490a6a2549f5d844cad352e4e18a832d3e2f8eea7cdda2b7090c6d4f048eae88cd51d4b53d575499bb15154f84b66ec5485522225363b3746da2bf1964da5e4f80c140afe66b95f44ddbc16b155793e5fc6d37499154dcfe22b1b4dd12474a526e9f13e54afd8a4ac32e6ebf68c5c579c215e4089b09e9518e5b211dc8b545155db54e5)
(br 114
(br 104 (k 0 0 0x0) (br 106 (k 4 7 0x4d4bd2bcbb1565d993152fd33) (br 138 (k 8 20 0xaf26c9f1294998692acca90b3ab922234b72cd8e2c2a890298a4b2b24b1b4bc9ac4e5a25e9126b3120511b483fc4d2f45c9bafaac618c355a4a8305ba364f9565696691166584b769968b33f8da97222548cb26c4458e4fabca92b48ea2292aecb39694aa125a40ab2529435515e5596e29e47acca525c9d18eaf18ebb2acb74585793a8b2acb73088f2e4bb2acb74c91b44d1f618c31de2ec91968d84aefe5f15e88a3e26d6c639c4aab2cb98b911235293e93150d292231b4ec40a371f6192946e4abf2568f863c44a4a229dca64a31d32252bf58cab17ec749e2f23) (br 137 (k 6 15 0x98abca92cc4451d969452447f2ecf60fec322d6652982ab0ab2a4af2b4bb2ce5a970892ce5aa1554559353163a9c89fc465a988972ae533712561d8eb5895c9567231865593f23d66c9) (br 136 (k 8 19 0x196bd27cb32ecad13f25c935da964f9525295a5796663a84526822cc7b57ca795b355b54b514afccd512e62ce9f254a66e53cadcde368baac2ba8ea8aafcc430e636953d2514598d0666a48a59d8a0cc4972cca58d83fad248a2e61a5ca58f8a94a4ad2829f2ec4f8961fcad619ec4fb16a795a6197c234712a49f61acc971512da8d1e586a59bafca1a668ba3627e7b25c4fd8692ace6e2ce9e1d48118e59a369ba349b95f4fd3746ca259aac9798cb447ca52ad37479065089ba2e61a94975f8c322d1b59b2426cada288bc7ede94a865149bccd6b28a94a6f2545d7e13f45ce64dafd5626d3724abf5d898a4ab9a2ebf50d8e4fc5dc535f936c2c94ad08f17ccaaf93656a2d6723) (k 7 11 0x534a8ab2bd4d42fd8f411325ea6b1b09acc55124a5c93b415f8bfa599217292afcc747e4696ca454c8da53415f446ebf73153afa6b695f8bf2834f4952b559251419ed6d4f1565fcae964a52b53ca998e8dcc65b1d))))))
(br 108
(k 8 17 0x4c51165c8c989662cd319086d32c51295215a824a7f4ad4a88a62ab4fda2129b7a7f414cd2527e53196afa7f2b17c92b0e378a645ace4737454494a55596a0be52aac3694ab594a2a13ebb898c96829996a46add1591c7c9ea9e156b7a18b332c2cd56b7a082756662952ab2c658d3154cd155ade6e27a90cdd1a2acb3508b32dd1f91c5c11b4fa8299cdd27419664dc88da4a7a5656c8c4be52504c388acd155591b48c994a48d45542c71215aa9691a2ad5)
(br 104
(k 6 13 0x1431747c8f894adcb35ac9ce123eb78a54d4752749ad85534a67e1c33f62d5345d2999976bf1669b84ee6260ab69f93f5c4b54d6233711d5e943175fa5e93a3f1b)
(br 106
(k 8 17 0x8fcb44ec9d2ee6e649499182ccbf44891545773515f17031b1d774996812a919acb5815c531a2830cbf48b0250cb67f2925b3314399abe4faa29493324f29639295987f1864ccb44ca6661b244cc7d4bc8c4d89b42893ab4b9348695ead4246811b49f4c89f5aa66bf1163f88baf93127ea24eaad761332d5772d0b52ae5ac38fc84509868f85f97661a665a87f57b1d172765095e5dacd922d49727c0fe89b1d42ab0b53f92e55abc5aaec2d5335088b9fcb32ed5ebfa58b0a56810a14c5619faa440b5a94aa24c5531717e44c3b14c711dc8323c45a8e8b96ab32fcfe31d6352d3349cd65dd242d5665f9124cd171665fa276a0e8285027f29e93a935156961b697735969c315)
(br 112
(k 7 13 0x2ecc524a9698a1124795b215dc7d1149c4851d55e3e51a96628186972963f2131622a3a4eb70934aca94451d8f92f11b40a5e8ec857662afc65942485825295a44490a956d578a549d6e1254b51d8d93aaf49c494812b71d8dafd8a4fc44d4c9d4de3f17)
(br 138
(br 137 (k 8 18 0xa118b4b9497356d6d4ae6ab531e5b830cb59aa869da568da249d5789aecd43b7a9ec929f2325a9184ea35234b41a676a495e91a5ab725aa5a47436492d51d234c856ad4b2d3c5e54fb0cb4a7c8e6a53d238ecfcaba92528af2de6a142af2429aade5229361644c1544244712858e8d94f5a503352d2a88b299135578b0d255154d8f299692131e96acc932ec9d2ae579264c65ac7292aba5ab764863dad8735acd8f74f91c9c9494a2057d1612c293d3cada9f5163cd4b0cfe5a16a5dacc24aa79c6a2a1a4e9a9354fe5ac7649353249ad3c4b5932591cbc4ca7e23665c9d8716a55ade6a1255bc853f648a913f5bcd6471f) (br 143 (k 6 11 0x99a9e92aa49f45c11e8b5f46d5b97e1175f6c6cc93a9fadd2ac909993f28e9e56aa56e25d7616a99cfd7e2acbf32e2e32e5723) (br 147 (k 8 17 0x25698a865b1615de56a188d9732b32c32d86cdd3d2515a95d0d6b4b25a6f25a6588d92596ad58f7324aa193e57824ccb5ab1cb330cb716a9fc953196a0c92a865785996e6195f2b27f2527e57d0e5a972a66184993a61cac9faa64ed0e5aa10c72ce56a7827c994fd8e5796f2b4c4a9d3e5b5f0ad2e65624b8954d6631e864d9865d8959367f274bb57831256b5336a59874f5bb24a1859d0d8e9994b62ccb2dcc7197438b82375ac711a64add9b4769f23) (br 139 (br 152 (k 5 9 0x55d3f4cc30d564b9532b73f53ecab6999197859ecb451d4f96da446aa661a5ac9) (br 177 (k 4 5 0x5257359c5792d61d3c3256743) (br 182 (k 6 14 0x2ce65ab6a7a4a56e66a1d2ca1e440bf90ad73da5a3694df492da432d1b196c79e94ba1a67231365f92959b2453d5b62e96b785af02c4e1463e64cb9ea6b2d) (k 8 19 0x17e5b93ea9ad2afa6ca5a5aaf1663b936658af46d7e2956e65d6f2bfbf46d3e4ad434b569d696955cc724696adead286afdcd4746eca27b2d50d5fa9d3cb98af558af5f824b4f9498eb7d2d2d3fb0ca189fc8d334b71246ccba36b7e6c96ad3ada78a79365f9fd87b31435e57317f252a29aa7e5964a9ed3e964ac4fe4b4f4d53d9696527aa1a374f91ea4c2ae6b39352dea5986a9a372ba79599e8acaa74b61c659376f4fe4b9f143526caaf93d495694b71216a5fa369f25bad292afa8765a78cb2d49692e5f9fd8664e5492a924f65a91abe18f4b5ecbf55c18ec3a5adeaf46d53a7e2ca1abeacad231d1b4cd3f15b40b0b3d9693d30d9381064a3e9ea18a527c2be96c9af69fd3d7e5cd694b54f6585fb158777)))) (k 8 17 0x494fe61851cb55f99a36a9186b305f95661cad35968bfb992b4f696af8b52fcc917e55b15512d692d7c0cba7aacc930e5b339f8a495725265872d692cfd574cc2cf0e998ab08f2cee656d454315ac99fd3e462fc9ab24a7c8d2d8db1c2652530d525986f24a2d52595cfc3796a57d239fccd1b176c363a5c6296aaf95b5f865dbc7f2eca792ebf91863d2d238da7c52d525992b132bf32569061cacfe286c4aa5356067f2d156c517e4a91e59a4d8e324934b4bb8dabc96992afa462a6afaa5239984ed7d95b249704967f2ba5afaab5a4a7a7a9aa862d4c318699a9e2772265a4b3f95cb4928478be59d1e9e99c8d8eb7)))))
(br 139 (br 136 (k 8 17 0x13118e9fc94ada62cad748134298d9449475a5adeabc84a527ab18cb56c4a96b372632b96a6b332629b84dafc5d565469369d9ea6b1b49c4d4a598f37165b6cf65a9fa669394f52d354b63729123565414c57e48d4b505561b5775a94b26254d0563544b59a8639965991eab0c728d6628a62b71663da6217d409533155abc988b7ad8b723cc72ad665b091408b25499432cbe3d854b1ca3599bc44d2b23d8e65c8c184990749126d2a9a952b52b627eadcf5372c85b4ccc2c6caf4087b2cd529aafe5a5352525698cb496c8e4ec52669f89acdec71f) (k 8 14 0x25caf13f2e53790b268e83251d9fd4cb9bd921abadc9f8fe9baaec30659674f4bd539684dadcab2bec615e65a24ad11a5b8bdd3d379acb58e0b753ef6a8adb2d0b9a9f7b96c76ae53c49a7c971219a8c6af1665595ebd9867f123cfb1ea7adca8a4a9d50e9623f354745badaa894f9acb67329153adaf2b7846aba54cc6ca1572cd1a51abcc794a46245815056a18ea9ade8d2664ac51413252352c64942526ea68591546aa5a8c162cb4a698231cb7918a14856a64cd6522d64b27)) (br 136 (br 143 (k 7 15 0x7f2ec9d51455893976b5284da495455b5274ba634113fa08c92953193ccc55a6212b4bab698add935f0cb4eec23b95a4fd45077b9c953d90cdc23cb99392e32c2e52e3c8ee9eaee6e27e4b9279baec93509569f2665d85dd053b9fafc9ba7a52a624b9564dca92f53d2944da5d7e17e52b15862fcb53253d57c6d23) (br 147 (k 7 16 0x204478ee4ed44568a099291cfd8f57d4fa88c92a256a5cb3bc891c4ccbb7b1c4792e32c8f63a7c2cd92af098b1e56a189ba96c748e9e4d94612e52ad4a128b2365986243372469ad3d4326d76274cb284bb57ccc24d4f9a96e5356aae8a7aec9d57592a285aa67214fe4627ea9cdd439692d57ca494aa2129598da4cb1c1b4511ed8e619669f13e36add6a31ca4a7d2d4748ed9e46c5) (k 8 20 0x1435fd76c3a833f0a7ca4a7cf49ea8f259fcb42d4996298690829e98966d3d958eb0965b796ec556c62d1d219fa532b0a0a4b2317cb362a8f131524ba5662a525d931197614f55f0c52ecbf9f8b1cfe6b430952be7e9298a49cac31657570bf16ec54a4bb0cb629467e91d3d8e4fe433313a2d4ad4756b2429fa8f135d8c74d44fc9963cad8a14f9892eaf95f3167e54b1c2754f4f67e49af45baa262cacb689fcf52b9285dd94a58ec86661535e95295926474a54fe4333256c52eca2c8d7f3713d4b4c359a462eca091a5aa6a9e91da593d91b14a0992af976af9f898b1c2a4814f67e4c4a59a8c359a561164c94f99cfd7727aa2a7f2326b3163b1454adaa8a8a9e92b2558a9d1356393e0814767e4c66a52966bf62aee6f1b))) (br 143 (k 8 15 0x136908bd4a42a72db5a8a4b4b5bdab721ab8ab24a5a88964a477b01fe82bd909935b4ee7eb72425049d0974de3a92cb67ecb26a16f255e8972ac94855d3fa991e9796a6e0c1a2a9a9ad04c30814bc95921dcad23d56b790aec2d67e516ae1212f6fab5927571565353558c4eaf33f908b2a9b3f29b6392860c8652b796854c9aa3b635baaf2daf84fd5b4ecab5b93a49425e829b30d772164abc28a2ee4ab730d9214592d04b95a85db1665cd66e3265a534608bb32e6f3594c9c5d9569b890aec90a6b2d57a531b) (k 8 18 0x5053b4d52d16f52432525536a2a189295a999acfe42a78b78eb1c4951d9fc6c48cc19a8449355469ac796a73292bc18f259682354d50d532258f2d94cbca694aaaaba2bb739a8a6c84224ad53ccb5269ac70b56594253d6fa4cd44d4c7648498fea5d356aaf94857967294e8b72ed7718291cd55d524b095ab9aa653e9a102b0aa2a0d351252d4950646c79684855ec94b64b2716a52c2659749d359fade3fc858e9ba5e061c859327578a8d155550c59cd4bb992a0a47274dd2f9489aa4ec74dd2f25f298dd1c9b85063a98aa294b1d3796848e3b3f5b94d4a4306532d0b79ac8e4ec5)))))))))))))
(br 115
(br 105
(br 114 (k 0 0 0x0) (br 103 (k 6 13 0x4dc2f4c99cc7c32652b597a3256ba09279a84d47627a044e503290ad2e47627b24bd0f65598e5f1309b18d5b2337cd5) (k 8 20 0x11a9ea4c27cad4c8ea4c51aa7224d535c97a4629d1f2ee824684fa9cbb5a5238891137c2252b6913ea39766fc8e5229c22d323b972bb6a9af2113156ccb8da7653d5b12665c6e666ba6e978814862614298a4329919134bcfe6a8a1444cb495390c14c5925795a10e46a3c6f2bd523ba426b89e9aec14f9bf1b111284d754a4245a632f11a2852194c8cd5538305aa50a4e8da5455a7d773514791a5e93a266b9aa37e42136309062aef74727c45936c90d53fce4bd9929c9acd71125c9d426d929c93f6718251e626a8ea4f9af218f85ac6c4dc8c46cab35d825bc7cd55d8612049b23e2f9064793946ca34d997538aaf42ac47cfe4494f7f1068994f714f8a74dc53a8453cc51f9c88344c4fc7c20e229aa9e8e47ccbaa91b305aed1)))
(br 104
(br 114 (k 5 8 0x57a4c9f045c455e8da6c53a864ad36b716ec725240a36639726094ecb) (br 138 (k 8 16 0x92ce4691e43c8cb449b92052b1437165589506728daf42de6240a364e84f8c4d86c6a3b0539262b3c9428d561fd3a39b2e829926e4996e3aa8e329568d8c4ae737194aba08991e6c2a898f4d2c6aaa561ad2ba692312b57a7e63ade7253489a6eaace5464e52b296b79293317a44a8c49a472731d96544ad997554e5258dca444ca720d2b5449b495315b9314fc730ff33112c765865ca63613244b2d2544c44a0d46b11579c854e6eaba9f39b8ac64e4228ebb90bacc54db4dc68e2725c55fa3cc5414970a3145f28ebf2f2cbbd8a9a477f0b598a9e91ce56351e7e53d332d34758ece58c53997331964ecfca6a632731e5711) (br 141 (k 8 16 0x1129f91f60cd4b8a8e60c945489f20c79589021224cd71aad353222446aa66a5ecc498898a7d3f48d624c8814d499aaa8f592660cb93abf3147c754fe9a263716557a4951f4ce6b39286b6a4ab8961aa8288db311ec93c8c4ca9b3fc685f53f3d5454b13d8ba4e8f955b3907312aa4c543b38cebdaa641d34beae33fba89f14e7b1445f20ca1a7b2307b48eaa8fd365a4f55f2873f27f1f9cca43047b48c51aae639425adc45756a63dfd3e0a92e4ab47d1ac89426d14ea328632e62c74cc4f98a53ad67247c9ba3e5a98eabcf535a3c4444a52d7) (br 153 (k 5 9 0x15712b98b2ca30a353d9657a243f88b5f95e51b044e5972309fcad4748d96564a0a658292cb4d7) (br 156 (k 7 18 0x1234fc453148fcd428e9a8d1462a87b16e57a25234093f28d2365ca42567f9f959535295193744ca74ac9f57a6457996638499333f256a7aba23e6b57547a6c4525368137134fd1f94ade9b972b749446a8c51a4a42b1c358facb4483187e35906498a64f9fc41916b755caf1025ea8cbcb2d824f45fa8489b1462cdd552aacb918ab32d2b15695a6432ea6ba9759b98f1110251b12a68ca55af66327) (k 8 17 0x812ad29494d7262993044dc65aaab195e9f2451298943494f609fabac7415353560a8c146b114744e1682a694353652534a3585434954120662c7137a6902a094d9a94117240cd58224547256a3b04a147e4a6b8d736a4632d692d263d841d69ac4aca9a9aea9264a30a6a64bd558ca6b8a322502c12d3259895148c9aa466bd5c48d31aa8a8aeb315eec68bd365218f2b2d2bad1cb4a0ca30b9a0a6ea39b45593a9b9465cb052388c9c9aa864d58292927a3a2251ceaaa9af4b12b4d622aa953a8a7a4dc51b1e6248d115365232d355355750ca6840dc686b1ca65b3f))))))
(br 137
(br 114
(k 7 18 0xa2ad3355349913211755a72a92449930c549234d3d83e879538a14c9358ba4aab1224a932cb30d824951b47d274e52e1369945d2518254b0e4667c44b912e2874d4caee40a466788baf244d3448a5c40c552354856a5d694552333d6225d691b5235cca430d820972a5575b05d55996c148cc38892325d15224a946892b049d25d234c9714d5235e91548e531908f1ed4e5f98e678bf61916c9)
(br 144
(br 106 (k 5 8 0x9b2e56253abc24ab1a3c6c29e37291434ad5733) (br 103 (k 5 8 0xb78ab4ac9b9398e51c444c97a0de5ac9cc78897339) (br 138 (k 7 11 0x14b132ab98292a734709965ac22c64a2a67365196608cb3057b2304fac5962f582464a1306c37d08131d62558b152d825084fac44fa659627c63a974792899c64c531e73411321976109d58d965d1969928eae5089998ecb28c48eda5498aa3a867329) (br 145 (k 6 13 0x30d6f51cbf97eb7a7a3168f4b0b12562c93ec530d4788a8624cc35b982af28e4e67a2de5215e935f8bd1328bb14a096a8bca44fa733d65c9c17288ca56f113654e89cca5262454e20c9127d62a3) (br 96 (k 8 15 0x2551713a8b8c555a2c4e94ea8a7aa312a9cb0c26661d567214d729685cb153347e82c4a0417240cce6a53df429d512066a4d58b710a9285266183aaa4b75397729e7a4e63e2a47d2051729254a2ccb62c44b494214593a969eb151f2c6aa96351d554f66f33a093dc489d29d11be89ea22c5b8a644d5715596e22ca927d4e28e45c9ca346c9aa8295ccc5a53e95cf596b1196559425051715665d1d4e14e4a913779e9474ac9f0fe998894fa56cb58a3ebd) (k 8 17 0x14326427c714ad6246932cb15250932a0ce48ba824cc9446cb95b9424d88326cbfb1d4624d4e18f4f1fd9f57c8dc7d86126b92a4b1145562dc94acaa91d4548ae45a65412845bac525095db5655755227d423153231c9f19d2311b48b9252991d4b14945493248c4446d25446be2aca3bf8ccafe4ac6d274ce3e55d33a7ddf7a0998da4a5baacc31623f94ea31969ca4a4a4c788da75e1435c94e990e2949331b2aaa0a3339117589332518711099624aaa6b3994a828c9255897d4a62369d088da4a5baac3f94e8fa66a328e5bd9f47e72c3222928ce2ad1655d8b2853a47d55cc94747ec696da7269710a92a724ca82264628b2409325cc445b8a792a22b14b85ccd499444da444f785))))))
(br 138 (k 8 20 0x2774d0992b522baaa22656259ec251da12b561a6ca5393042396222c9b2c51e2cb2414fb8aa271244b0961b8889489032954851c654251492ca494d444a59692d254158939273495c43ea724893e1d8a2d8d058226c2936f2528fa92a92fd46a715e53a2592bd0aba4eb1af5254b6e2c8848aa454a8652c0893ac692a5b711025e953295894d19692ca6d2152b15f4bd0bd588ad5355329a88a6d1d3b1251dc812f5625355329a48a154491c667214245a9c9512529d692d55e9b11e9f2969389b57adc9995ec364849e9a64c6497a773960cac2b45aa6661aa652a0892987712a4bd18a56ca42b55531653492e24097a5569341588b717a97d04b523e47d2f2fe827505ba4f414cceaa30a230a8226d42c31712054656ac4948c63a91b4bd462556e9364b1ccf) (br 141 (br 106 (k 3 6 0x24a998c250ca4c1) (br 96 (k 7 13 0x58a971114e5fb2427d4e589862a55d4cc7d30e2217b54c7c5493ac3ccc4b53ec59c83aa9cc92a489274b115622d334f962c58ccd426735538a3a3e4ecd6220c24493b3526632951339a9324cc990fa4caacb7116a732cc3888a74cd116493d4ce732b09aa7b395393a58851a9c53ac632bd) (br 166 (k 7 14 0x2c44ae665a99292863de4b54945166a6396b335092b31ca92f563295c494d846192b2c64a2c35f55d2f99d4451c64592a8cccc59a863a66a8a444d52bbca66a194ce4516569aa92285615465228a30d1c5ed45624aca931d8b190629636b28ebecccc39a935aeaa60db354a95f129afb1e2d4c322d8a6d9585797e932c58e4cd5d0af53cac54b14f711) (k 8 14 0x9aca457e6b330ee4593ea70919ab149a9335d2528c98d5ce2264cac4a54ebd0b932462a67394666a6395f9589ace54728e9998b1913e4a98e5e8b1a495f4be57291355492a5fd5f27e5711ad93531d2b0958d6c529d5661d6f269725627ca132d2e0de5f93e4ac8b2f52f5b53853cd4c78f81ec8f54ca4ad98f1122222e5319629b41735b889322a49d314998c8ada9d1f5e8446675b47d93851199aaba958b8c649aa7b474e430cb54cd8e4ce6a57cafb0d2f958b74cd7b29ad8b8ce4a94670a89)))) (br 153 (k 7 18 0x11fb4aacaf20c55886a314fb4b2c2ac990a12449936a4e228fa522bca3589934d095aac8331ca34bd6c2acc70c5276228cb2d2e5f1114a51955865cd4b1c5d2b49820d56519735b4e9ec409626394626b294951965a248881ec9155a9b39504c9192959a8af5e9113262e0c52c55649a7c9753d5f126af95b049592f13760c5c95d05920c1b08c9a1864b065f358c8a6d2465c5ca19973594cb4d5) (br 156 (k 6 12 0x2528fa973527b2b1862d5255ca3226a8947d3d64b1ccf1112e445b0440aa499628316b665cd65208b25d41495573526a88b1e3e12b4c8de2ad6a5cc45352f44c96a95936c967c9cd5) (k 8 18 0x4d53d33cb79aa32d2f3562e45d5e55d6129b17a588ba8d4ba9853ec665a974d50cd59a8162c3a1d6ca1996b0da455d634d6399f2918e6788ba9a91ac53518f2914b5358f1f33d93411174d68252d8a8fb040c98ba76be982b1a8851997174d48b986c71ee5319044d1d178ca5a9a8536a319a09432862222e22e8eb7b2d829185253751d515065653d419a856aacbf06b4f95a95b2e2e0978b96ab92a56963c452d0c72a5624c947514c788a8319629354b4a4b24c59e97953c58912bd14944ab64bae2c70a6ab55e26d7e558abab855946971ec3255e51c8e2228c7b2fcab64e5e15f498af7f246b4dc4a6ad35565c5c1ed4f8894d48d6e65ac3359483c9725498f11324bd26b298f8515351445aca5420554fd1d2b4cc4425717264b588ae488cbc4db259f27)))))))
(br 101
(br 106
(k 6 10 0x1238bca6363f93199ac48b94e2c9ae559231533335d6207f5894e6baa5332116e5594e32962409526bc442557688912b9)
(br 107 (k 4 5 0x2ed294443051b5eac48d97717) (br 111 (k 6 14 0x4cca3a6694c8c13f91a6695986a913eb96289f5384fc8d63110525595550290aa4ad5058a4497212b94c8d412d32144563171291e55958a3248d1315) (br 114 (k 7 14 0x2053194aa45598a46d695b95a266a1d34a1a6636cfc9746d32156994093308d2ae664ccfe23523311890de66313333f9227b25d52264bb2b499aa51b50d831108925e52b9143a094354d3194a6a53d2f95898ccc4c666a926ea1b0450d8298d4c2b4a930d824bc6e231911948aa29c8e298a825058249ca93048bc6e2315) (br 139 (k 8 17 0x544c512727175b895aa892b9886f09fa49529318b9391a6289f4ad525ec8d632917b31652a8d044eb122653e929255dc8456493af66231682c113a25d312d6362d58a5385cb15432c49494e1225f982932c56f29eff1b4f8931271b126918b58db14a723691ac55a48c27eb6638bf94aa3432fa25d6a4c9235c96260c6d762ed5b2b697a6260c6e5649c4dd2328d3e56c6c91aec18ab3af291b89774b09797a9e4f98e5d88f93cae2a046258e6bb13a5dc9d150b931e362e51e153bbb3f1b33f274fcae6648d1b50d25091963293153da18932c46b8d94e9f4cc99a868d92e9189f2553225c7b505235c96260aee4311) (br 141 (k 8 17 0x292a931cbd024d61bc93f4ae67292f5529154471054a5663de462ccd2594cc431e324a52f95aa24fc94dfd6f26692a7e92233334952f98ac45e8bd6244fd7a95d66329885494da4a571958b041953dae94e2354799828f3f488a756ad441b0c51c3798739a4ccc9993a51d635d0a3c3853963875aa66aed4d5216a99304a4abab116a99972a913a58a0499e3c2d5177f09e95133549735f1728f093538870dc974fe669f958c6946a2a9c57cab60a9a9fccc62962c39a8978bca679f4ad4326cc39f97c24646511766d25e13a53b0e7e972fac19086118a499523cad46f04b21e666293a810deb922ab12664cd624ed7436a2a4ba2d8f11) (br 140 (k 7 15 0x50c496873f1379999fa8a8f2b31c5ba4ab5a8e24263d0529999254ce5613abd2b44acb0d6589099a78c2539877104326cb15c57a13eb126e42a4d053a94d549393999897c792a4cd3e2aa9cdc58909119cbd27d63415664295a3c2c642368b154b164715) (br 138 (k 8 14 0x88aec586520991c56145c84a958982292a5aa52b88db44f98222d62369334fc9754b1430e524cd4b889570b1982a9316665dcdd3d90e244ad494ce8e152a48b1514ab4cd1c5957162563231632f908a4a5e92c8682a6848d3ba4af22c298d2666a931cb0a5f3f0a9d3d335e6c2ceb1297c8652246999334fc849bcacc708f959e4919232b52b5a856ac7494852b99aa451d3154d3f5493e638a4a42a8b153195ac6222fb211331153490d042ad492e9492ae8e524a991af58327) (k 7 15 0x19ca318aa1aec5b54f9490f332565db0a9e8a7cf6873f08f5492a4f946458a92e58e3044fd32308fa9f266309325aaa4126a95a99c3291e8b1512d53f54972c76289922d230a36092e91ccd3a14591a974f26a90ccca7a66a998e2736590ad6521825cc852b0862c8f29a98250d7294a7c3598aa187598b1d7627f434ad330792653e4592b51d52c11295492990c8d6327)))))))))
(br 97
(br 103 (k 5 10 0x46451c84e54e4df246729bf11063d0ca32ed534ad2390a2ea1) (br 111 (k 6 10 0x95ac51f12b4fd3ba6ab294862cac952a52191c64918255525b96b1f152c59588aa472b58c4422228646b12a491c665648c6d4555b17) (br 114 (k 7 11 0x99324c12d697a3e2a56b5f8ad1329b152bfa191f1ac8fab44c9529b08b1ec9b54afe4711063c7d2f152bf88c6c50d1b0f638ccc3d9368d89b9192e99324c188c64609371bc9b2fd1f8d862cdd1f2fe4715) (br 138 (br 141 (k 7 17 0x94a8e88cfc989764daf4192888f65f4dc5c17b1c54862c467e5e81acc62f3714e29cc718e2f9784a9dd2f29c9e25288a84889427d4c5550a9508faaaa628ccbc2326797e7cbe17f1e0c71794f2f1114bd4223a623e97efe0ad19e52a92f4b72645694ec92c4c1af8ad284b1314a7578c930464a3260d551f2b1499489cb14a788875649494449d316a64462e2a4a15eafc888b1638c14e57a46547446571f) (k 8 14 0x27654a728ca22c7272bd0bb88a829dc8463953156c788888b1e7228aa998f4b58e5f2b22260a32aa9422b58a8f85a952b10c52851f54c445496ec12226d0c54592e57a042a4a194a3295958a13144aa3c9f91e97a6c54a9c5492f62a334f22250afe42142909471924ab12a429d1f23e32c15ec8c09997cad23949513168298a425ecc52ec8f95e2648f4b97663cac54a5664977338892357d512520c797a6e232b9291f4ad5f5458317)) (k 8 17 0xbba7f2b2ecc112952e8e2d73726f675254329e724f54727e47b3eb6a9f299597723183171925d8c2499024e98213197cdd4314eaf18a4eafca3a722d4a3d1899a74a7314a2b7cfcbda3e518973055157539b7b1335548c524c9d2557b13a62d5c62ad44e94ec1106569369795e4794ec92c44e98258a042c4c51b6ae8fa662c56aa9958c118a53962ad25658964588af9599c5454e45962c92ee2e29c284c5959359c94f3f26e2bcf6bb2569bac65dac49c94e5dacf2314ec19088f0a6a6255c7d4237aec9fa744bac58f1b)))))
(br 93
(br 106 (k 6 10 0x8b8eec91238bca4cf111a1a526b8b12e4cf918a8b042351f4aae4992c4d799c8424b214d9ae484bf35d8223ea19829f28646a3e955c88ba44494cc54652989b5931b) (br 107 (k 5 10 0x27f1b49c29e3f2b237171829c96e2c4264a749632485459cb055b8daf4cf) (br 103 (k 5 10 0x39458ab5231314a64e90a72a308ba6c4f916bf14750e62a8a6b2b939279c9cb11) (br 136 (br 114 (k 5 8 0x47c9b2fc50c7b39a4b371329d4a417f5d5ae8a8b937ab98f1b) (br 145 (k 6 12 0x2851f3151b29e4a46ba1c9c5ee7e287178d8b918a9d93a7c49e6ea789b93e9b49d4f50827d1b4ca525ca2f3717e538c14f9734f6293929f2951e872128e9484e92aa147c5098236b162b2b) (br 141 (k 8 15 0x39946a72873311f999369b95b5385a99f62c19a1e66bf35e999228ac7caba2a369729b11f2fce63188f98c7399a9e7e9f266488998e649afca1266a9a92a726d3e8b0a717250ad453a4442aee9acccbe4cc934589e18a2e4c14accc398932ad16911151b4974aad63e265634cca713736937999268b5785f4dc8fa542996ab93149996a5c9dc51d5f4fd1f31862a14632dd353988fd4d632d486a706d2873f454e61da6d3f2b14b26651a4e57afeb62c651d6d3654450db53526c49b166e27c9b0f64a982bfa182d4913b94e4da7e5717132488a2ad4a12f845a6491289170b98f8ee9f4b85c9333f3d826542c52dd832123e9b87e4f97e2fc5fd0c9318d6a3792b27cb1b1698a7e8ac7c43afe660f6bf4ae2ec7) (k 8 14 0x5967e1625c9329728e66368c5645411732b2dd831f092ae5828f8974c58e0b95f5535fa3e9bb06421ecc18b89f1223da5490a2e12aab3153f7d26c1429f2555625662274af5309f9299947d21286299369f4c89f5a84f9dc9b8bae48fabea793e144bebb8f6324b1989439fb1c5098a316b62b5575ae673795c9c90828e6ebf8b89f274c713e4cc73358734cd4e27d371795862c5d214fc5acb75593a2d4ad19cb763cae3f15)))) (k 8 17 0xad30498c6c236bd5195a14e4e8a720d378d91b4e666939398faf429d7b4909cc8c93508bd47d2298cace54c8929ca5704fce646729cc9897e489194a542285364c52993aa31b27645c9f8da4648c9f9ca8c8f89b20d1f8d91f91848c8d1f539cab7648519195ec8c51d599da57252de42465312552112b4145c1cd3e49e2ec93949991f41a362851f91899d1d2345e564ed3326ea3aa31b3944653a9ba372345d4ebd609314851727ce5136a313e8fa4272adcc109b47e2e47d8e72ab56315)))))
(br 145 (k 8 18 0x139464950c92c54e5faa494c5c486d6192af8baba3156d4654e5bc44e507d5397e64a62d50b154899afd3d26cb129e2e1829d272a72c45fa9f3390a3e22264afd1f15511c8fa4aa6a796a53cb5a9f3f5396ea901cd923a962a712250afe3227294a9d522a4c15b93f93af420c91538aaa9d6e25e88d05335f92f4469f2104fc4521b68624752b54f1123688ca52154888afd4f93c5e2a4fd53233214d44797f176f9434c43268727454a193f2102857e5896ac927cad93c44df679aaa3) (br 81 (k 8 17 0x1314fc7b56cbf25c4fc3acf5522624bb24ad8ba42a70b75f92e59d7756d311524aa5d4f2904e67e56aa6b1aa48b4854e2a49f485831f0a754a426395a4f982b10a1465829d0b3a6eaf8c9265292776b0fb954ce7ea72ac09b9fb248d2654e4fe665aafd522b2a6a4b190a15454ec914e47a3e9da6e99a4b3126e5fd242fe67295e92f4449bccd25638ad31c2a2bd2549b25eafab6a95ed9215b5ed9288aa4c1488b156a9c1d457a4e93649822b622bf1524daa2326226085faa49b54663378bc5427f214463e53a528bb5cd5) (br 153 (k 8 23 0x971fcc78ac44a49473051f9598e2fd470971ac8310a58a9d3e4c45c8d653a5cadb678721d9f8f88b25c8747820d8a498be8b2555f2b010f5b1cd635391f4595e9f2a58229d2e13e549ec952be9b350af50afb212721ed5e1ec97b196ac788c6c50c7b0afa4ab655c779bb1422caf6d53725d8a8f11f4592e63ab495182b988898c46332709bab6a1d8c93877254b92f91b22c9753b1e3f92762c8727d1e2e48f57a3f2b88c5c0735390647a5e366c11ed7f118db9458a2a53b7c37d1f95a6288b54d7) (br 73 (k 8 17 0x4b4d733c2bc8f305318ac5c22b171722e56aa923e950be3f95e8b889ae1171135d9f2716ec723267b94244c73948f906534be3951e579b40a242c7c4f2bc9595a2e54d6c549cac114e57a5cbcaba8b8ce14e99244a1394da2645aa2f2929ce53d8af10c5bad853a7ca917e539629ec5ce531e629b8885b97e53a7c5797f17132588e2264712d95ea9394479423896e8c8fa3264ac70a154a4a4a848c44a93062e639caab8ac6cdf) (br 69 (k 8 19 0x23e444bd5362a6f99f27394d50994d95d2bca7132aea6e22729ae6a9bf1b0c1ab68fc464e8b9be679ae2564d95290a9cb50a76092e832565e9071512b88c5cd7354df8dd8c5ccc18c625ea747c8355c444dc5ce535cd537e362624ae9a23f2b8aa2f1b35cdf354cfb19cc31453e225ea9b1545e4e53888c9e3e6b9be7299e6a8a3b24a3a62b1162ab5345389b92ca490855ab773466d62fd32314b15a8a7276ba51d5bc3c4453936ad8735fc5ce535c26d6298982d537e37532a618e2254e2e6a9ae729be23ca9c7c29cc71b11b88a4317394df354cf35d56262535564ad494fe2b1b45ce535cd533ce74b1ae6a9ca17e31ce58fa6f1535cd537e373b) (br 141 (k 8 20 0x2bb4d1cb313044d91e2acaf13ea79597a72c54445363b91e14eab959cb1735cd50c731454a9e6215ea7368af60892aac55a9c5e8ce630a9bcad69291e5f94eaf31e2a2bcab04ae229b5798f5b2224a51110d36a714ebf8b86319caf6a8af13dae72d4c0da9925c62aac4e9cb171452ad8ab588836aadae6ad0c2a54e1323896e5fdcd439f89f4fd2e13e54a9cb1988a760859d4eb99639bd24264c15596e2dcab53a4b2b14e5f96f3f8a8122c92c5114c90aa74dc53aacbf50e2e2dcbf17e97aad457282c4b932536a71829d225aa4fcd5305ae7311e5f9110c988a6d4e6b9aa15c1674fc4536a751c8f2fce51172b915ad8972bd4e7298cd513ad7b182d435c5e22c5396867b0971337927ce52ad4e136a7b584d97f29928ab5745152127ce54da9e222249d2adaa6ba0cdf) (k 6 18 0x63c552d464cf35c928505153f98e830dc630a9906998a94d250feb5889ae4d4d767c9c67a7a18f112a456cc4c11ce2a96c5c8a96253b7c909bed522e8c99ee5)))))))))))))
(br 114
(br 109
(br 112 (k 6 11 0x2ccaf2ad1f2f504b7495451455dcaf5994e4092313647acd6e5353b56a4b1f12f314c32de8a4292f5aedf17) (br 107 (k 4 8 0x11910a2cd971f33cc114f27e868c99f1b48cd5) (br 140 (k 8 19 0x44982aaa2b2f2b29293d1836d53c690b3608d248972495435916655972495437197af4285595c49b2e57b2312e5091a236b2a7a8a5162e28465cf4a94554552d048d8c79ca3e2a2a5a7ea0cdd7731d6192846d824bd769e2368fa874fbe863a4aa1ba8a9ac33331d41496da2ba4fccc37153b19fd6d5492218a8b9968d2b43d95a25cd24fd1f4dc60dcd1b46a8411eb32ae668d92e30d419ba468a46c59a96a192e9faa68dd154f96c44656d2a0ab2266bd98f63ae888c94a5baafa4bd1f48d1b57533aa89198f1b9e95d27e8dc97029683ab04a52833fa7888da4a0cfe8b29) (br 145 (k 7 14 0xad17b255042a5335689d5ccab31d2926661cdd362ac949869b26661ab5671118a30d5d5056f23e8623d2f59c6c5bcab31cb950d36b3c5c5fd6f8bcac928b95b5954a682bb8bd2957d5054225644d4c4e91e33df5374685b97283286771f0a192972d5) (k 8 16 0x4e52b1c47b21463aa6a2c44a297a63c949896652c6c8db3c29cb397a7616ea5dcc4796ea58e7631314a683338b92f4ae2a27ca093ec525e47a5659adca98d99e52d3f4ec25ca5a0ace59c6c99ac653c5d1533ebe4bd334a450666b1c5ccfaa9aaab1458d854c464a9593b8a9aa6783c95226d3ba2acb114ac62a871b222629365894acf355423051523c2368a9a4594e6229db14d513988a2a959aa9b2a55633d1f94cdc454a527cb9a9e9bcbe369593b92a3e679332cc1ecb35095646d372b49b4baa414255ccd3b4ded2790a7c6ccf287373cde5398891b4eccf47e532d)))))
(br 112
(br 140 (br 95 (k 7 14 0x50d6122e8fac2c14943435791a3a55e8e55e2e55d6e2dd5a182754f67217b2345cb792ac28f28a598bd4b56e5688524caf60aac4d6a62d74154d6e25d354c58618341a3945122a2d253313661ac7570a138a4a42af6471b) (k 8 17 0x2aec150c48eae2668b255849d46c25e919bc8d24d1e23d32a131497ab4499174be3e96849a86bea3c47d843d94a4ba74af9779aad6a3a471b4d84b98291c6c1fd0a8f92e9d62adcd110e1268f2756ea708f5094e123ab8fe4889b99a14934b4bd5baac378c543926558ad1369d2ac5593ac55b9a2af044a369ca4c46c951e56a5e3187d08ed853aa98d25868a4d6362728f14b1b1fc7c4a9564e51b49491328913e8710b655d2465272954e95a9323a52cb41d4a72acfa52af223e979c53abd5b9a2b31322b4fe48895314af304ad23e73a28a58b38fac293adc5795a42ce52f2653a12a992ccc12b55615b2f1bd4f0979aa5f1f8d9a2c3)) (k 8 17 0x10e4c8a15f98a6097a569594e4995794e2b58656d315bd145d9422c4ad2dc952aca12ecde55d9f514589524d92a56add1e525314e4aba8a5367a4e58ac6d045b95a349529cc5c4e4a9a0987355f8af95751587415363f1b182979125098a92855b149ca628bab648d31559824cd52bf0499567b5fa9e9792e4391eb308f1bcbf9284d98d26d7e932152a5252d62adc2253623d665098a314a1a2aee371d029d7e61a245fa54c5608ab26262b0c5095662aee3615659dbc4ed7f610bb55b0c61939a39771b92c4c568a129cf62863a49556152348f3255bb54d1))
(br 104
(k 8 19 0x253114fb0c1acb34fc952b1254f98e46d1332d299694a95a3412931e86959672591adc5b89125485182429d4579155cc3aacd9696ade52182634a44d4754b65263ade2224660a0c732eca72751b31c1ccb946d06b72bc419bd320e61fd3a63a3638acd231524d9768db0410a2bd5d1132d2d9492f53e3663add1a44435a642dd135991360a344294e609295b56e57842c44ad4a4b744d66834f8cb3048badc4bccb949439ba361cc5746d6e830471646b196b7419bd4b1905396649b1e4a95a849ba8658a56d7)
(br 107
(k 7 15 0x4c4d519e458e623258a6b2f4e4c133d264dcac6ad0c679292e5563d916399062776320d3627cd554e871b17213e55c6d4e46cfa67acc56850e832f15350a8e93a5644a4e3228481232a588849911b4c644bc938c912c14c8b35c85391b378a12b5694ca23192e5566ab2c15a5c9aabb2565c9aaab4ca6323)
(br 106
(k 7 19 0x2fc6904e93693a857e795596254850ceca5849d5150d2e92284d252cf2ab2a689a67370f289cb455aa5962ac27492cdd56bf2de46679771116e4953391a5eb9055c457e4457667b042ad4e9784c5768da26a72663a12abb48c5fa8622c9)
(br 103 (k 8 19 0x11317689a373788a6260aac266a7a4b3720c4b626ab24cbb88899c44a98b982a12535508361a561432753661c4637192528ea4a0a94dc44939531d8d89b2951713788a851d224b293652a3aa92229da3a8bb26264451d4a46322519232c95d986bf1434ac99cdcbf1565fa6ec1466364441bc9988a633745c1695592e994e4a988cb62612d4ca8298aac88aa4bf13244a3b1961b14236a1a572f162b76485f87d1ec8f55ccc2b69bac27b26c719990a52a8424e660f7330ea1caf2ada2d2a5094ac90a99993328525969064cc8b64ac41ec9b46ca5509656359258d0cbb152b4a5a5899292c4c548e241b0e221134ad7e55aa444666958b15bb2652b3) (br 100 (k 8 17 0x12347461a5625655c651560a37172464c45d1c5865d92345cb3508c76053112a9bd151d0c7ae945a0a3a0e43e88a7522d2927e6199acc99d0c1856696a6b1b11d1f50a46d6e4a4852748dadd2a38b0ca298e2828bd14c7476462daee33110ab84fd5d571748c4c62e538a1559671d5f83d95729475862fc94956c38a8c313abf45c8f0bb2ac8bcc5615fa544c4639c4c15fa9c2acbb30cf6608e248c9f15694b0d66126bf2ed1e135291d49d4752a0e2bf53c6423c4286f2a51eab2624b9ec25cab2752647a2c99916b35f9175da862228418e9327cab4cd7e61cc4988ab30e22a38bf18626c466b19454449429a8bf54c76364cc4c48d178c88ec6e26b9) (br 136 (br 88 (k 5 11 0x4de76a1a46c331ca116609b2666e968af91b1462ab5865dc4c09b6198ec52b646509771f) (br 94 (k 8 14 0x592844a47b1e49d8c8e2c312d1229487d54aac264792a65a2a543a08b39ba864a25f2524f414dc71a4892a6e97a2ea18f8970729493a911223a9523cb049f85723d2e9905524492a3a6da883d9e4592cc974ea842ac9748952125476f2c69b4bc9e49d509345084d0e4da09a1c93aa19f8de468a1599c431a4d12e25c720e4b35104d924193d9664ba75421d4998ff3f304975499632cb059a6e91d26261e43d92e8a83dc4d6691a8569564812a529928b344c5f25d1b0b7a2c8ca91443e8391352927522590fa79089a369196eb34e89d5447552861a2ea548c7b549c42ad2346c9a128725984ba4c9f2acb3bc88f4ea8632bf) (br 97 (br 95 (k 8 16 0x2a4b49659731047d22a92894aad152c514a4752d4a9292551a3e8a54a517151274cb5598a11b5b9448d94d149498b2d47523190ab45e320a29dcdcab12a8d548a9464851f454a324aa36532512224579628370ae55a6e7f1252d2528b917a292a22ead9698a918c84a4ab5985698b19288f6195194ba464a691253488d2ca2e8c9190c634ade2e91952a74528c54951928a77372328bc6d527102dc7b9489b1922f1f49666274652acfe0e256c4c28a2e94c7c135568b859a93454952d94c6522790328e331548a928696af3139285864aa962848a5c54c8d152963e81) (k 8 20 0x94c64464fe5395e7b04b94463549c4152468faab4a632c109986f4bcafa5aae4a8f889982ab1c66226ea1c9682133259689d1c44d252319567f46c26aa212a29d2746acca54c6528b84acc4b355ccc11aab15643975664a83f89e978deab1cc953d94a4b87b294972688745ce209e3f8612765e8faccca91039135794a5225289ba952a1567f1ac9346b0406b55a8641964f6528bcaad824b883234ab4aa6632cb01a4fe9155828a2ea4a44244a28baa49fa644892d3f9024bd32ab65ab491889c8d322652e44c89a5d1548d561063da464ba1c696544692f7145c2ac26d567f3d8ad2ae4616c7f2452e998c82751b2890e4cc644d91919c9526d964549f48d3253caf27e26ab2328987b1c440a369948a5d52c5)) (k 8 17 0x8d8529571b2a57f1915b2ac9b99894cce8624b33938a0a46362ac5946d820ab998d31908f53c69a2a5b1b1238ccc47162acc2868ec8e32bb13525d1d1824a4a98dafd669d848afca99188cc8d771f26611abf48a829682db8b35a864752d988832ac8f5988d0288f2828ecc4b3d2846a3b312cca7330831bcab999fca0a4e50e4a8b84688ab31b47b56c62a533112d5b4c25153594aa21c53aa518a7518a989466653ca9b0b454d636918c92d4cd4311a41883528ab1e4da50d1b4bc653225c54c54a515345d412668ac2859d16fa516ea4cd4bb6aba8e9332451d54c663ecb)))) (k 8 20 0x44c0a28cac150e4b414b62e53c307179347ca592e55cac476977356c4bd1f50657531894bd39508a138922c8945a08a9aad4560ccc639724ed0cc29539fabe29d5627e52a842d8e35123aa9956c18bc4d158c91744d374b42442a512c18ba2b1994b2c8d88ea37135c9150ab02f16c9d9c8a51ec9d38a4aa124aa98ba2b1965865a669192589a371722e8dc6652bf0af156b90c126e56305254b57e5395a62c64bb2331f2529292d9889113998ccc998de558ab5295350c934ba6455a864ba62b98cb2e2eb72c44942624baac24a4b2965c651b2b62e62851e6f1d4d51b09ba5a8cc759659ca52312394ab62607925cab6585592f1d4d52950cc589a2b192b5234c811b25466528ea6e55c8c89a8212e1c51a32957198bb2d8218256a531324a8fc5d62c3)))))))))
(br 111
(br 112
(br 104 (k 5 10 0x579365fd4ca390eb0a4e15a9549aca1ed6a3f962ab) (br 103 (k 6 13 0x2aaaf36c26d4a5b8fa40889a6d5248d1247b24929a69aa6698a8e978934be2628234a4cab919b2ad3541b275aa844936af24cd9569b6b3) (k 8 19 0x2a4c95ea6a90c751316e91a5e126a1126952a649cc62226b25098cd4bd52526952b63a24da648d2f262a4c7424d2a24e631134cc26a91d44cd3354d61025fadc909bc870d2468ad8ea4cd53a898c8d2f13116f49598a4acca932d7a1665eadc87b38b795c74d3246d544c7c2cd452a67a23cab4a92f5de624c5355242c3235353195a6b47157338e9235bd1f2469796f374ce266991d51d236aa9c27697a6ab32a66e244ad24d1e1cc8f2b63a559a66aac4a9a5e083558b19baa7311535696658cf6466a953898951f4c988b649d8a72ce5e53c6d12e25d5b375342be6eb350c4aaeaa1cc4569375994e55cbc54a8a64cce3a5353f4c4b31d44770ad2a54a6d14a5959b25e5313264a2c4b71945999258996732668ea22812676126e98a3e2644da6db)))
(br 104
(br 109 (k 0 0 0x0) (br 85 (k 8 17 0x14152c91873564b9b3a9cd336416a9ac9d15474d9a08b54d64669b2c246792e57a2bca14ca224563a6cafc88a8e4c4af2f49aafcd9aa911204d913254a726ccfcb6da49dd6c0f3754d6f22c6d2549b331a0939445410b19c8d22c5325cdb5351355c9526cc744beaa9a9b3319193169cac2656d9188ad054b14f2398d0ca095f51e46698af4ec9a88b3aac4508bf57a76990b53a85a9a9a71198cf41ac8329cbf0a72fd2b57e72349526c9a6a10b14f672a8d0e462f5410a153ac4d9988bd282b18ac9424e9934e62d717a2a651a866ccfd852736956cae93653cc69617a8e9b57e0ea9e8b55893f58d5910e6a58e573905facb1234ad229d72554aa9d5335127a98b0a1d51d29d6b1136646256a9c8d3169869cc5af1f) (k 7 16 0x2048f936b534cbf0a9cac6594e592b54b508a326d6a69ac4588a707744d1f33896932dd6a19d2b2b42cad5425fb1c889b2469962c4a7235a647cd94457e5aae44191f4457e50a642e4934194e44c9b31d6a0d665b1cb5246732e56269a7cd70a3509a66b8a322c9f2d4659b32352cd32fc5a9424fb5ea632d4329cd90a34292a555694c922bf0952457e6cd2c791b28d34d72bd)))
(br 108
(k 8 22 0x2844a45054f91a2f1964a3a8888cb251d6188ea53195e88c95b1d4466216f1930d119584657b1d45c47e4644a2ac99291722eb730e26bf051af63a155515258eaf446885155564f89f2cd2aba823d5646a1563118c8b145cbf28626b90bf28481295862fc9927ca588b1409fa38ce43c8c46559a3ae289a4b1747586cb040b2c852949523aad5591a286358faad649174c52546542db041936b98c88cca51d2e64664859a851d2e49b5f9b6d50b8c65555c95a559b664b3c14b26e6e3988d316531913f56c7b48c956e24a8aa52b8a22c552462a528aa268fa848952852994712257ad7)
(br 106
(k 7 16 0x1194fca44de526491d90cac26aa7225721564ae62b9166a11425aa9d62648b12cd3d4cd29908b312753967218c99f232328ba668ac4c5b5554c5624c63e1473256253912b99499ed330c58a762acd35992950b6cd7)
(br 137
(br 107 (k 4 9 0x9345c7d2dcc5324d346431d9315) (br 109 (k 8 17 0xa52a4a4a724495222f874fd62b31623a94aad29a97a82af87523e76a733c5169a4ce2e47a76a988d2c459c44a2d342a2a5234b1a6cbca0a4258a22a6a633b9b8888a22cc938ba7737afa849e8755398a26341282b15099f5529a8ea22174a09a475234b14566e4451db09411422bf3f2a34d5a66e9cc445f5415352e41c768a22e65a3ab14458f190a9328974451e1d4634458e67825e768b9ac90a2aa2a668ca6e8e93ba0a2e8f1f4cf568c733c478fa67ab53626e3f2673b144a2c5d1922f212cb1150b24d3) (k 8 19 0xc52fcb918a2e5631934c2fe3e4dc732654e132a75c8b54648b09722ce699514c7204918511a632b96285a541628b328d729726e9d85cc5c994f862ce64657c2d2653b45c8babf4b48e56a109e8fab327ca1429962a8ea1d4851b4a92858b190a96290263ad45cb4d6311131918a12e62245e42699191168c91ab934c27e2ea12228eb2d62126a09965ac7488c7d4e2e5352dca29733b4bc2ce3288919589731799891ae62abd121508c74763228a8cccd1f8884c48f91a83110992a6462a56b2146422f2388847c44992c6334562824d428f5f9a6c3024e9645937172dcc318f2f48d111d63e18e95987238a92312349936c7539150c753c8d1f1219193e97a324dac458a668fc4448936464914ac44a6d6299c5c58a3e5eb4d72c90b58897209b4f682ad09ba08f72f445925053569856b2646cf)))
(br 145 (k 8 18 0x44529959259b911599a6b10c915b29499a6bf111588bd31d9228a5eac62e1631145d6669864916325172dd111cd567f1325b843c4556a722431d9288a4cb3019516a9324fe49b0c61b4d7f1f16a5c85aac4b92a298b1cb4ad72b8ca726984892a50c656d4c4b923b2b54c988b2509722d52b8cac6229a92b16b190a2a22a0d1d5b12258a73332ab1f4a6322c529456562e494c664abd8b8b12fc2aca94a563194544a5194ed632b02bc648f498a94d4fe15c872231758c7d86cb2328f9666989721c952044ad5d94aa6a92228c962b317e2c56395895c7e2215a48925549664fca4948ea658c9a717485862cd17494c35bb14444c934e3ecf) (br 139 (br 109 (br 105 (k 3 4 0x2cd29314cf) (br 100 (k 6 9 0x9724ccf13b568a4ab68667a3c295421ac9731d1247cac2c52e52851d6d432949724a3290a5298e895099e9b) (k 8 17 0x9309d936b11d5114a70e9c96eb313f0b337abf639489bbe98ebb899d6d2ba2911081526825893f5265288d8e6e15195d15730a4d044f408a23494a58cde76252638b14466f632fb6d5169626e5172eb9a7b4152eaaa130e39a725b8494a55793958cdd4265a341f435d059632d1e32d364a93f196959363fa954227688d04a5cad85040a5341a4942ad4f456df41529cdbd99a0afb7312b2deccdcc50ab53da0da566678cb2e639ac6b34aebe284656153daa8999268f26c9fa7652a8461cf294911548cf5ba7250ace6eab18a2b4a9254c5349293a8c58888f2b4735152932cc7588911e51121423c712167eb12223e952b3254ad55895314889a442a2262a76a2ac5420a9514854966e2c4a94788528556b308f1968a4e46955b2d1b19))) (k 7 18 0x88ac4215551552558acc4693e58a24d3232444a959a4a4448ca4a934558647da6bf12b5894a47c50c574ae5232c658669b140a15a6db3749d41314b534e56314b58c95523a514b534c8fd0d62126b128d43a38a194747ad88ea4cb1998a8d16531914756d629d997614bf8fa2b2522269a5299a3e8acac2c4d38c9d57a24a94ac52b444948ea13349ca55222329589571961b2c18aa165b5ccf)) (k 7 18 0x12b25658c441571195afcd3314444d349849c468e444d3528a12e51934c4ac918ca92329724a92b194952e458c662269a6a46652bd55b2c2c6324658a16319094cae32c5888629261572b32c6b24e97115faaa315a6c317e69b2469b3c23255a8596d7))))))))
(br 112
(br 103
(br 108
(k 6 10 0x4d52114e599b6484db56cbc10f474a952242691664790e7b4bd5a25e6dab445aa4b330d4f11135a3a464388f087649ed6648d2f25e9544d5b1b12f4ac8f2a5665895ad5)
(br 105
(k 6 13 0x12d9b9374d6575726e9ac6c8ea6725095a9575496769a95e1379aa4a58ab5421629eab65a4750b2f354db)
(br 144 (br 151 (k 8 18 0xa9a4661966af1933f0971dc4ecdd364797e59aed1b17657a369f91b1fcaf2ecb15990661d944b646a1eacaa94a2b4c94ae7e59cb75da37a10af2ee86318b75992d62e466196932488accc3b2e5c45b0ecbaee30d23b396e2b47f9f91d4b8b3445768de3411755296de1774dd376f55cb35da378327657a225a45155519a98af2ed0661955c1de450d2330d572cd5e474c98d8ad324b355e7e232ad5dd6cc092d595255555a46491a22bf2cd7617753e93652db252dac0d5592595114ee3b33) (k 8 18 0x50c14ac94b4af88ccd63091dbd3330252c455e3fcdcaa8a4c46669723aa497e29622bb5ac58e8264aa688b0e5da6725192a4824ef254993652152d5268250c64cdd87acaa6325412ca6494588a93378e96d167379191161c1dcb35799215f414465737afc6c47666a1a56b5ab291a822cd3325e761332ed1bc1d0460cb1a0dc48d91d99ac7652cd6b28692a375f5655314f608bba18b38dc8c64a565d8c92ed3d4acacad29b216ca8ec44a0a5a6484f59d1d4bcee6f57236b5a5aab814aa4a8ab32b0d0e549d6052a62549b2ad292923a2b24b2986bb88aa62fea4b1a5259295c6c568ceb5976a499325a08abc9492ab4abdac754ac64c46773f)) (br 153 (k 8 14 0x4fd52c4a6b115c55322292c8c9fced41256a195a9286988d1c4d4812dc874197e5994149511214c1a384ca6ca12cd7610289164992d24da8ea0aa51956cbc2b4bb4ad472ced24ad4754cdc5da5625cc3d6d7f44e3aafaa655e462fcb315289ab42bd6ec91931d978adc64a919b4c54fabaeebb125bb94fabb252b9f91928a8ca6aa8c44bc94164b12d0d952d2a25498264d268e475411118e97789054e0545a0a8e88de44f54588a82c928f499b9ab1b) (br 141 (br 162 (k 7 14 0xa4a6ec913764dc4abaed632c31d4ac56589bf941193314a9996e589565319bada5b693652d6b1aaeaf898d966f8323a2e2b197664d049bd6561526cb7926e9a92526e92d646926579568891e5768ed443255acba7a58d1d4f52da794fababe4766e2a6bb3267f5b0b33b95362526265795650a25ec95651988895a82c322244567a358d53b284caeb594665b47) (br 171 (br 36 (k 6 11 0x5693625cda3b9029312e1586e278ce6315a5f8ad4d9ccad8e656e46474774989b2b4c640aec2a63a649ec4796e9595a294a1648ad5d9aab3) (k 8 19 0x5996e671425f9668caec164d5ac8d28cab4a1a332b09b9e5415f6f2504a1a4c74445661cd5a2b4d25095ec9192928ca628c9464c12a54a1934318c649ccadacc498c78328ea8d4c8e993231b88cacd8358d4348caf1a459a8746505254bd3726e64c8ede2a495c644a9425fb24a2194448c6a11450a6a9b42cd498ea56464b35d919568ad2ec69284af64891a8664a6f6f0978895e50e8c9292a512b285354da010d1d04a11e5193243a25f7756ca7c8d37b7873288a11450a6a8670795057dbc94223e931d1672b1828c96ebb2b234a32ad12a92a6ec91b84c356b247692474754acd22b4d58c8af524a49833d51d9252492aa4d5161465499eab65655b356cb812cb991123563264e345c6b2a4d44da2517e599aa24cce2c8b72a48f284bf1aab38e8891a492a6e6aaa4994655a232b324e5656c52a6b49495925b)) (k 8 22 0x2fcb33545b98a5f99c4798a59c74adb229ba266aab45068e8bb243556649a6f2b0ace04c9a0ac288a328ea924fe6a6a985214c54d4d5de9414f53558519524d5d295bcc89aaa5795654747549356a215f8323b9923a655b6ea4ac2dd5e42aca88a932f13d4952b326ee23cbf2b52f3f2f259581aca222ee9264c5c264c1546922645142949544795092f30d1d88d1cd5c6965354b195a8e9ab8118a9a9abbd2928ee959927a8edd450511aca928caf29e860d248526aa4a858f44479a39ab8dea864d0d3d44491a574f1139ecbc22519c699295cfc64cdc3271a47561575515651988d1cd5e188ba7b2b48d25222a8cd450a232f31a54623472a337357624fd1d1493271b172a2a7a1c91a4a9aabe97adcacaa227e60e3551a494945d4224a97e3497dd6cb473573e6d))) (k 7 14 0x51ca1ae6aa9dca936c6055526f7f29cabc955a5550645d372ce566dabc959066d83ad5c8336d2e8b26e419b61b69daa69acdd17579251fd176309758c9292e5a6de9e9249ba4a7f5689921511304ad29325a39111fd37496573f17e50858ab4bf448f230c888fe16e5e61a64794084096c409fcb20b61ba6ca12b4c610e3710e7f2fd16495111e566bb))))))
(br 106
(k 5 13 0xa4a5615661d252b8f9631d06196f1f9aa3a5fc6c8dcfc8dccd110ee42a225892b99a3ed3186d9)
(br 95
(br 105 (k 3 4 0xbb3445da3d1b) (br 144 (br 104 (k 3 4 0x177675dd27) (br 83 (k 6 11 0x48e2f3d3151f2665da8a9e8c588a3e8ea2602b608f6475962f5473d58c2254a3499245aee2e730e60c52b6228ccfd271831f458c94757aab) (br 93 (k 8 17 0x236874457712f1f10e8c88725e372f1679eade46e662631b4665f2349c2b566294b514aaf28c51acce609339ab49945949265391a4c925e32a24a58929973d47eae32cadb687d32cad48d4c5b553adaf24e52d12dabd4e7a24c6f8fe9c516a232753ad9454c5394bd2d4d63f9925e9ca22659454b63e4e511222b344e7b8b15a448fb7d408af126c110d2325c48c43a29b424d8297a2219249d4e4ab322d1e1f56d4d4b1aa3252b4a4a4aadb1462aba8ea6b7924a5669e49541a4a636524a6351da4932494b59c9933d8dc5ca9a4646d19978ae4650e55d6b4bc88a1e3ebba4eab) (k 8 14 0x4651147488d4c4d541a996791c6c4f535a6935aba72979393252b5e549193258895389849ab55758cb1ce49f95ec98b9391179cd152f2a6a2c44ea16ec94e52b446362ae9796f535149296e55d9697c5c55ea71323264953b1a563252b97c6d131f15a9ca8a224994ac919459796ea0ce5638d834b5b596374928b855563a15a33a56ab5153d8c8ab46e262571144c4be722d52f4b54195ac71b8f88caad1d9388909fa7a4949c8b265222655a2b4998ea72810892655a183492663a9cc6e2ec5)))) (br 136 (k 7 13 0x4e519514ab62823d0e37a8b2f5dacca914ebd10eb3a8ed1051a9747a2aa22cc439328f22c98a4a815d82ed32c48d29ca058b17192afa46a3a562728c94547692b328e9aa8abf95b3f27f2b0a4adb3d4d52d9c95a95c5d8a16e60accad4ac244c92b5669597a938f8498304a2c4a4e7e919191347d314512b65e37acc4c93d5095a51d5b4f58a1973d9893d272c54c65a4fd319ac5d771b) (k 8 16 0x23eb34d499af444cc128c4bc898fa7a89a3cab598295965ba253d5e8ab11eb315695156bd93c6423e97a2547a495a16b5798840d25414e58a292a0a7224b14a715a8f9394756ca3a7b450bb96a3e3317232d102fa26c5096ab50e4d526bb0c1a48e31f5982cd8622d6e49849a73353aa5f1f0a6d1e6abfac64d656c54a84d5123aa7a96a5f1f5e8449666095a28cb598c5d2b2b60b52ee932f598b3958a4b04a0e14624b330692bca835b8bb15338ec6c51d5b5d8bb8cac2898b34d4bd056acc6491256b05318ba4655852579506b71762c763646e665389e98b1796a3f25))))
(br 91
(br 105 (k 6 15 0x15a0894aaaa92d4d7d598adb084aa4a3b912b32b66e225258dc7c5e95abb05195c4959916b11214d4485829512a44acc4496aa947a9cdb) (br 109 (k 5 10 0xaf12e52a46578a95154999cbd2515b4de5e99ac713464145168c89b30d5f1f) (br 93 (k 8 20 0x1538fa8f1948ca98d3114bc1a4194ab4e58a4799656d063615634c6d0215699a3753506322b525888a2b1579525250ada5759265395e49696aa0d258a47941658591a4894e57956a631b23699adf199788ea5e91a571b12d6289ea72a556a4b119b93728b194764f21196629822247d29cad11252a46c515a9ea6a590cb4093a6315a629b432e8a1bd3a47953a1a5e8b909311f48eab45aa3ac58d8a293a2b51f5715a62c6d2f1dc5698a60c765a46c98902224971454db051e204659ba3721929313152515a27234a04772758a92a632d888692744bcaf4ecb432e8b27286918ee93a3c939b633171258e91b25b1f25f3345e32282918c9555255062e8ea5e891124923e998ae97c6642295114748d8af1912e40a44219068f24c1c632475129d6582668fd0491c764e4b447c9e5f1913a47a4f174454ebd) (k 8 16 0x18a9ca625795a3164f1723e26cc50c54b9468f95e64a742cd2e57a3e2f21162a38b325f214b58a2829796c978f8c52831f92c6c57a36a38c54847f97862c6e3e53c448f91b04bcd52b8dc7c7f5994523f2b938318971fcaf9a8ee9dc7d2f90823d672d13b278bc64998a791e8fa5d3390a5e9395f54d234bc57a4e97c763615a974c447ab653d2f23d1f4bc8447cb190abc12e9d4091e2bc8f25e3b270b18e98aa3c6c90c962e29655cbd330934ccc32ce6a2c699cd6a611f4cd67355265f1b26a978a9a92b1c7e36bd0632f497a768b8fc844cc5bd6125d3a55a36a2a66b3a489ea75252aca0d16432712d4b91e5796f24ca72c5470b14592e8f93c5e324cc6713390cbc9cad222e671f45c8ba3eaf05256690b14932929bd1d398f84ab151f978c54c4938bc6e22cb))))
(br 87
(br 108 (k 0 0 0x0) (br 105 (k 5 9 0x1bd3310e5e986bb2c49325e39aa6d12565e9663793768c7cdb) (br 109 (k 5 10 0x54a3268b2d3949429c770ae97479a247c85554a54e969524d1a29572f11f3465f37) (br 97 (k 8 14 0x68856a9292c7cbb0b2c534643110cb4be4225e88c7d7a68c64a4a629c98a688c588a4a4f4bd346323253723c889929d27292a2232539979971f2c4bb0cb254892b5024eb14d190c5c4758a589925d91d272958794e63ac523ab115a25d1d4b5255097abb8b9414f535039982ad4998a5dc452d1921354bd1262acd0e3b92e5ec65258fc6cb79312ee8a62a5a928a32c4a4b14bb8da3e1671d689211dd2b45cbd2c4bb2425ec7e3327) (br 93 (k 8 21 0x4da2498ab444a72c590a565e92d09d21d8a5a55b214acbd8882649d2f6a72123c0a2c4a1d335992d9097b1b8ccbc48e372710e4652e9191993a3a9ba229325e9c8ad27b313162258c996264a13ab317aadade8fd4c938c8ad4448f08f4dca8cbd114e49eaa2add5c326a6d9cfd662a7574e6c6570892b42b4ca64acd0eb19ccaba7288c8c2b4e621d0c27aa8dacabd6d3713d54696abab7832d69ca236359939446464dca71cc53a193a6f1664ca222cc8b5691150c8b62a4e4212f4e5315993991927454b423ab350e8b2512324d43a2c644097a9d938648c936d5c490b3a4a829cd141828914b2559837a25364e55a2cd2321c934e58b2102b92634a352d1458a2655a48c52acd43118dc5c1664293a325091e5eaac2ae4299a4ed1) (k 7 14 0x315338ecbd2711f90a5a10f2f1bd2346d664ecab93c6449642539214763f1101264234b15195691b15790a4e8da32c58e82cca348cae35adec55467248454e4262946ad4748c95a8ec9d4e475620de9cc85238fc5c90a3a99a4ed1))))))
(br 104 (k 0 0 0x0) (br 139 (br 109 (k 3 3 0x26e30e8ad9) (br 101 (k 8 18 0x2431f4bca588cd5d6f4949c8a556c863e97a5c4e91915b211ed2f3f14ea304f2f53a40a7e09e1fa5cae31aec3152e5da7e51a7212f2124236aed1d9b8c52ed026f1762ed2e27258977210bb3993b199f9dc2ed2e4867e9c8a317a4aa5d3a23b454089089239cfc8fa965da5ea62969709790cfe6e8713a11290a723712d7623aa3a5d3f1219ea8ea3226bb8e643916bb53a3c2fa5e4752f5384be7aa747a6296a4a13f53d1547057e8ac7a5f3d53a3e3209e9d2044f4bb2c6328f28b2d0a74790325b7c9c53c4b21cc5c8576a3850d53a7a5ebb8ea4a25f214d52d4951d62c6c568bb8ca6a27642d9) (br 89 (k 7 18 0x12124226b214764a23e62c851d978c518b2d88a5c015a5cca891f44993a9ba5e53b16422751329e323152d8884851960a5d37928975195a2b50e484574444864a88af4378fc2d8de4457a4b12f90a3211337c864a88a721bd92a72229c83e8724d1ebb23a5688eb048ea3cad5d8bb97824d8256aec47cbe320bd4b4b59629721c935da3c8192c9c2226f182888fc9bc75250ee88a3d771b232d9) (k 8 19 0x1114750232962c509b09cc858a8eb049940860b14994e862b04ca136812649d3e842a6c9944844a32c31bd1e11e4ec451d5089d4dc4ca3d5abb18a04ccf5431109e9aa5a97b14ad15a47a5f1d11e9fc95771b1255d98a316324a84eaee4223d1b56c9c1f5192249691b4e5138ea4a4964e8ca84ad5d830ca55dc6d8aa311e2f4aaac69c95a64c867e12e952f6961cc8f275461cc9d0a521ce69b8ad28d3a7723c4be328e9255fd6b50c61cbca344642bd5d88f08ca3abd47aec304a31dc6322d769d9384897656c451950db2a7)))) (k 8 17 0x1190cb8c982b34aca94944ccad2f55697856c44b344d772108caf53f4952e54888a5d1390976c31375bd865d865cf4c52ed5b9183f89633aac9d2929cd1451d1f33af4919562f48b21c599168f266ab97aec568ab5db324bd3aa2c852b1669097a9691f4f5474c523a29473151f4aec2c38c8a2d24a2afac31455bcab5eaed2b8ec9c2b59623e47e4661b2d438ca22d92666cb6c2cc8b4784a917214acb38f9b6d3))))))))
(k 0 0 0x0)))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 102 := by omega
  subst hpeq
  have hs : Sym 103 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(102,true),(135,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1.result

end

section

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2` (p = 103).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hs : Sym 104 238 c)
    (hcl : ClosedState 104 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 104 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns hs
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedRoot : ClosedState 104 238 (0x80000000000000000000000000, 0x4080004000000000000000000000000000) :=
(br 115
(br 112
(k 7 18 0x5acf49d1b4772ec9527a9f2aaa5ac62e4955789eabd064f8cb2e5771722271c7c22c9ba7e2271c744b49daaa5647e725dc6497a569bb5c475595053b99aa71323a94a4a9184fa22b9296422d5218f95aa9962554b12449f6ab7ca1324d1)
(br 113
(br 107 (k 0 0 0x0) (br 105 (k 5 12 0x127455215090a5594ec12bc4852d60ad4929274ce22b9089a84b52aca74dd8264966ed) (br 99 (k 8 19 0x2751947d1144c51ce98ca7a8ea6a8fa2289b044ee5e89ad48989f51ce947474c4ced9d9633a516314ed4dc848ca22979d276911465473a64f4514124d433b64e748b524a74c8626223273a4ed4be8b4b1825195a74cfc90874e2c7b5ed5b8c92752e224ed2f56e27330e949e273915b5ed3b9395b324ed2e6329ca972d1255ea32628c5465825a8ad47456ccd3b9392525e519933b5ac9b8989b0b32d65e60a4b3b4ce2e136ad30cb3136bd2d5da304c527c61ab5d315) (k 8 17 0x3144ad39496dabe939aec9c53946ed05ab14ed4b9373f9d25193951c9ccace993c4c958c528e2674c752d4fc3a52b99a7e22d3b4ace993c644ba5a9f92750ec6aa8559974344d3b8ec5c2b5258f897546262b4cb76864c9476a272f938e91da7491f3a52f4b4648f9d28bcfc50956748b0a4a979d27f1cebe2ae322844b986ad76ccc2c74b27a9092688cad3b508abcac4ab256a1db4b4ad3b226975696325c4bab489cad1d559d327609273b440a347d11747ce9a894b1ac8b23aab4ece9938e98c88fa5b552b53976b05464dc5431642495134ad1915695c564e296b59566294b2ad2b93c556a2b65a256b5c551356dd298936af))))
(br 117
(br 104 (k 5 11 0x2e4af0a727e3ea7898a5a91a3e8798d6754e86a3262a1a722943cd648914a9ace63a50e1ec1) (br 105 (k 3 5 0x1735d5ec7ca7) (br 111 (k 6 10 0x18a99c8553524c723e9196b110b190a92638914a58b190a749d7a6591e4dc74589724189bae2aaa42836291e2c4a53151d4d93f17) (br 107 (k 4 6 0x589172b4849f0f2449795265e49d2b88a4b17) (br 138 (k 7 13 0x8b45c93af4c92d45a89bb152726e2e4a8c363846ac51d90a3c49e2e5faa690a8c4d93a5392a1364b94ec50c395d44b0947a9a57275e8b129c93a46bd4f84ea549f0474c64ebd31642cb15e9397e26d5f49c9ec84c75896b1108d5aa4ea498e90a3325) (br 139 (k 6 12 0xa315760ab6a711950535495824ccac1ad2a52d2750861cd51907fa8a6a93a532b478a2c641bd7251cd63e4fc589475b48c20d725d99a58a472b4d9291c4555825349f255625cc649b53c4537) (br 140 (k 6 12 0x4ad2114a5443eac52a23e5897f3f4f8a1cae9209b589764acad9a494991329f5c895a548fa1e51a7e6a11d4aa52669732b26c999731f63c44c5) (k 8 21 0x286136a0a8cc1266ce53a3e9faf45393e609332b27a9ca8695a4e8f858972cb9787d20d1f254a727d47350a7172cb22e6a293355055156e57250a330e8695a5e29c29d7ac32ecb9162c565a4b2114e4a4b98f90f93927064c948b4cc993fa4e2bce29524a4c94e45a6c5784cae4cd4a9645095e2c5362ec8f32c9b324aea66b12e4af28693ad52a630b93244da94a72d52a6d13252982539161764391f435a9dc2748558860a549d26d5e5094a6199a50d275aa065625691a3e9b2467f266919472728a107519586769e7e0e31f9992b28e1e2c4b93364f354f84f935459864ca74a1a6b3d13350d7e5d986cd2944c94e14a22c94994aae642142cd5b4951427f57c5ccd42e4e29ac7c66a9b2726d8f1115e5f84952a6594e4fcad1f60a4e17657b25399a98e159a19329527d2731d6a908b50cb256babd17b354861f1d))))))))
(br 105
(br 114 (k 0 0 0x0) (br 118 (k 7 13 0xcd1ac874794ec1266a31294d53351ab4648cd4d927ad8539825aa4ec94e48fa9ea4a3293ab67630c56ac69c9673b22c8ca7b6b24ea9a535b999451cd534a537a5cbca2a522ac9ea4296d858258c731369dd1464a8f2997c4c49d298995b11) (br 99 (k 8 20 0x90a7b3725e55d3cc592fbd956083304bb2f1e44e5255e848b248129582a3183219dc7c47e5e4d4932a71f09b59d538faf54647d835b12f44455d4d218fccc51a3e999670f09f41896399660ad25992832cd4628c4e5712cca8ab56f97a1e939159b859d215096a8f14264a5caf2b4b3121479665799c7da39aed6051ced825a992ad0b54790e5995eb92d821d424b8b319c93dad5a6b16c304d62d91264966a3ad8509d49f244368febda6a489025551f5cab51107d56a1e9c922a30184972465ea32ba2228d3b9a91ec94d88a942c126d5713127484691dd82e9) (br 94 (k 8 19 0x15944d3d2b693a1f5312298a9b4926ead89154d218f94b4ec9b56e4e51cb5ab69dd75358983ea448fa26c91d4920c713298909731f49c31c4cba44e1f2f25e91894cbeb687856d164bcbe3e671165a96621e8155d4d21ec9485327b2ae97b02b8a6248a92909232cc50a43132a6566431f47864c4d1f43ca613793a268f132b9336ac97687c85352e92356c47972b893390c7d0f338b93246f47c9943cf72500ed35ad891a4acc8fa0c2cc4f41c4d022431320e529b815a4489ac6a1478508fa41897391d49a88f44f0ac943c4091e3ea4536a32961ac7b5bd2923c9b9781ad36a7a6e3ba0449e6e8f2e6462e44d977538f89b47cb9878479235d2e448ca451539aeac2810c24e5034989ab41ac5b1ed1e23d020af370c6a9852cec7648d163da3d42c1090d3d1f5988397a1edf166244bb4d8af23c9b2ed5ad5) (k 8 17 0x6729622b937c2267520d0f539be66b04e9041ae48d3a4914d94a53982d5122b504899a41a1ea7609764d88f29d6a749aa8b0e95c9165d9826a96a772225294629d826f9d2226ad2acbb11e0f68f284a789b0444d5a479372743ce99aa7c4e532468f6429354a64a31a755353d2162243dbe25e992734928c489432544492a23215a881103495684a55a9297288c4c5148f5bc9b89ab6a5cbc5cc8d0f13d4c65eb5aae1b531a6846a6b2f26a874f64a4a442a72815191e2048f56d4c4bd935fd755854d5ad3955c8f102a315740ab6a75d648b92348343d552ec438bb1e46d574df908bb37e92992b5aab3)))))
(br 111
(k 8 19 0x10f3949d947332ac7299a51c8c5e936bb21e729232aa5dc5d1f396426a82ee9e9bc8d2f09f6598699c5ce547cd5948cb26cb331c23d0f61927658bb9981476148a8e56a05374a44851745a3c2ce7e9d91af4cd8cac48c890b2d4b30cbb1962c56630e425dc664626691c663e27b4354d4b2ab332669695ebb1438ea3e5db0c2768696ab620586a985dd0d3799ca49e99a4de43231216584b205862ed1d998b11e52133647198b8b32f4c719699c661e2ed0f4ed1d48daab91614a443d6a579763689f8f31f53c814293ab9095b0a94b1162c516a52962e5598b1ae4b129651a424ce2eb518a4ce2e9ac3c52b959647cb3a3f0f20ce523c2671751e1e72b2d866688bae4b11628b93ec53349bc84e591c44e9)
(br 114
(br 104 (k 6 13 0x12d524c4ca44594658446a7a4eca566638992848b2cd5e5ac94598b36498e47a4a62ce426d3aa688b579922c58e6296a2746d534c74a5671111514a4c91a9d0d28f4a5664db2c45546c1) (br 136 (br 145 (k 6 11 0xb1224914d8b64596f224995da742eca32fd364789b315195984d9674358d391372751e27450c34d9431cd275d8c32d627370cd4da4e3263329) (br 93 (k 4 6 0x264c10a53993a60b2ca1) (br 137 (k 8 15 0x49cc3314b32662fe6a59abe93945586d69b937518c1619ec388c6938c5598c161d2c4e9395184e6323198a9d59d6c9c91727cb3938ad94c7d30cb5318509f46099a4a94cc32c29cb46998c87b23cbf3f87d2d442a6456ac44ca858aab081488a693244c9d515a8ab6294a31aa5b469aaacbf12e9ca8c315569bab4a5608972fca329592cb0991d5423298a52912264ad1323928d620c5484b1a1ab6a5c5d229b) (k 8 18 0x1325aaad6b1ed5b0913d95656d9252c64266922f906274abadb14adae6630631c49b498e618a4493327598ab122ad28c93abab50e2a517e52b248ba8a52d279bb06662cd3726c55a6e9ca9733adb2c9390ab68c5a58c5b584e9eeb6028a0526912245725c49886388c64bad4a32fc5188f18d6ab31029b9124da94264b522566c516a6297ec914a56b05974321e8b93618acb20c8ca52b326e8612e9b588c519618a9cc65295988318a94ace8699998832accb52d82c3)))) (k 8 17 0x4dab4ab5048f26447a8d2f4548bc8490a72a12c22a262d649ada48998a4a4c8bd908c58ab0451a5e12e4c529519331708d8ba959659b24156b798f1760a5245d931d2521665dc94c94bcc1919866582f4ad314c1a1992cb045c9d5d32597330cb316864d97ec311e60a57238bc6452ab292a468e8a2cd51d6091d23a5e9465697e2ad8ac19c85ed1cc548c5e9513163ac190899c954333652119224b35e9328ec9419aad28e6aa9a468e89949643390f6498a555b05422acc326ca32768ba6b2114b94d0cc15889993225291544a3599394dd4a2c3295ab2c8ca7265b059313089ab427545a1aa695a26998ca624bd315889098b134ac18cc546556a2b2d8216a6297a3996652b2d930f)))
(br 135
(br 99
(br 116 (k 5 7 0x7b4ec628a62c49d2e64a45acc96a76bda96b595b52e4b13) (br 96 (k 7 17 0x14c8319d2f2f66b2874b16c25d8a528ce4f8c53ba3e224912f9253587d419251f51750aac7b22c569064a8ab298fa99a8c445069085097a58a0c5f38ace484147399aa42989c63e284ad2e407244973359ca86909c62647d1d44c8f9733923f15106978c897142bdc4cc6c30d6d1) (k 8 16 0x29648566ad97695a66b9334b111d24e265057699b25310872c56621c954db44121a1b0d5b4d88caf62659852c8b4ee66b326c2bca54d9124a925598a62ccde99c4d92334832cd622924b5152764ab3286439354755e9b68a8c25689b34b316689b15625a88314c41b0c4e5869b08fc94c34dc4d72282851e47d115a0a4a8b96ab34cc4d9ec26cc25aca61ad3b3787b99a8d92ad04f686b94191f3b828495224e220c6b5cd0c2f6831ac7ba196a6304192a3dd0d9b1952d86b394b1926330d193156627290ae53650c8324c49a6c6495a58a322b536274b12b58ab316aab09b4d5195089b2cc4ea869aa3339485725ab0e5628c42946b7ce4b5455a311)))
(br 102
(k 8 18 0x28cc12b4d513e5e888a429b518bd8f94e6ac8c0a641cd4a9af576539aa8b9af3304295a60a557211f60ae53e6b97a1ae5cb04ca6acac2d411f5ca65491f525a18c6494af1fd069f0c5d0e2228677609722e526a9a3317091356225ca32959584e68220c7729e226acac31f4395c5cd799aac27c892c66a5192b648c123499324a3356721ecab26ca34ae3214ec132b254d5652c4d5908484b957ac64ea6cd55ec4c26542589126298246535224274a340932c14a921444da4acc129e2e2c44e9028f94ec15eb0ca084ea6c4ec4d1f4c57a6a92559c4da274147d6515f1135642e9)
(br 96
(br 106 (k 4 10 0x1123c9325c9165ea426baed13) (br 92 (k 7 15 0x1114d441a46899966d18b2d12b9aa3a494991859614f354855614c61265769f0cb9ea9632e5e48cc39094f1703fa32c34cc8ccad5b418419fd27918ee485350814466a26642959fc206224c95519658c348e3e4753530c5546626953a42559653a3ed1) (br 85 (k 7 15 0xa74089741163110ad5362658a3a08189ccca32994f352260d61c47720c994b4b298a059652c2a94b2b139a0a6a8ec4d8a475432108314c5f28656619270fa96a5c5f1469f11999a8677658cb30d4f1708314c62a9c52a2298a865661a2c9eace51a96d1) (br 78 (k 8 20 0x9f2545892a09549912b518a8b29e422df635dc45c9c4594f8b12a90a6b458884a9849718a319268b29e324844158672cb045ce24492ab52648b286afa6b6712a9c8fe7d6594253a3e2f55327c4c95353c8626a312e3d9260d54e4191220c8c8fea323ea72857a0c68cb2ca129e2e142bd45cda0b220c474545f1ecfe38d2451a3e890cb4b947194a82ca32cb1967d2851f45b0c484a3059318722aa3244a5506568610c6b3a2c991f596254892b63ebb2429fba427693a8c9529d9674b4465a72ad976a9a56d7) (br 169 (k 5 11 0xbb20d1330ca7314d73a4d10a752c6b16d864591320ca7519d247ce9689ae81) (k 8 23 0xa734490a2e2953568cb49a9626497432e2e748a322da27d0c39a9438b9d2ad35c484bd4d5196584bb2e868f9ae22c9735e5647c7720c7d284d75d89728c838991952469265861434ed198b949445414e5199aa7e2f53d4b642cb47cd72c6bba4e9d9af2b26a9097a4192127d47130b165a3e41919539194e55ac3409d212730d3bcb8a3178beb3b2c619d2a724295c7c5e9353a4bd4f8c395c4cd70f811c2f93a761b882258fa29c932fb2d1f1968f906569424654ec308caa29527e6a24e564d47120cc52864313196418fa50aece935c5a1439d93b5dc9611c2f938932fb2c4d5464d5271317a9092a45b0c418fa50aece9186d71d83e9465e9ae3156a588d756b2c4659641a56484bda1a3e6bb0ca4a4232d7b131426baece924818d023b917354fc50d968988329d865d9d3210a32b5962f8ee32cc3539af172b9a345))))))
(br 90 (br 104 (k 6 11 0x113114544562292845ce69da4ecb51a72ab052a22ab2cd966bdbc4456665ae459d4347d46559af53) (k 8 16 0x29d7a8e9aea30fe62a64226953153213a8b29c2748914e468ce93a544a9dcd790a2eab6581c4651f48965a051f29cd704ca62cb388faa9942bd27d46b10d7a198a5248b9384896343909274e4993148959862932cb47c62acd8613d2c58acb27cd729252539284893198ab3998b30b32c69290c9e462642acb1a48d72c512ac9272ccc54cdf657110c55996d47d431c55107f3147165a72928711fd4b41093acc93a559632e5e53c76425686d0ee53c5c11d2b2567f658ee8fa549f1969093d4749d62ace22b924a988b332e222641634598a5a9cb2c539174e52d65a8c9698a8aa565ec4d021665dd2449d965997717b788b97acb2ecae17acb0bd65d0d3b28a35a8c446869daeca2c8ca744ce6102b31cc8b116a30e6bba98b32b48b85523566cb0b34c95a65c4d72c9)) (br 81 (k 6 15 0x9d30c465314dac41cd62196b14eaeca117a588b35dba451533598e648d4e14ba9a6a39acc9f899d2166359d24a9424da3f4515d76c932e23afe56d665fc2311c23acd3a4e55353b44ab35cd5) (br 78 (k 7 13 0x995992ab92c4bd35426d4b356a64f84c94ebd294d59084cacc839fba4889664cb44232cb225329c8f65091730c852329088ec853930b2c4645523566995c888a5539568a9a3abd4fc5ec85d26b9aabb) (k 8 19 0xbb31459ba4d13545c9624c4995d9d2324b9444c33a4bd172bb2ae72689aa791115c98a6a851536a594ebd254a1294d5748474969b596888f274ae45894274af44ca4ad55dc843a5613995612b599265db252109364ab4b144452c7b2ed6690ba4d1584ab57c542629ca047310232d4d665d89ca4288accab1252c52132c4dc456622265c852abb5c8ad62921445aa176b3354469ab21749392e51168a1424a998f688b24c5598991ed11689d228ac922abd5d9566aa2c2329094a485195ca6426573112b411b452e5325298a655985cacd21749aa6b956688194e9648ae50d14ad090962991eccb444e9598e94f865914ad184e94aae4bd2acd71d2d55da444fdd2619ae12296a429c9d24fae4d75d8bb559a297)))))))
(br 138
(br 99 (k 8 16 0x4651731499895498c92432746458b15660aba4f1764acd372b11792a56569331fc9b88aec58a3288982c3055ac4712f5618c94617b192d64a9c92590927276bda66a5a4ea324ca695120d2d2bd2b5264a9b6491918c8ca4c46676a5a8cab49c40962c560c4c2ad828cbb4478d64d956445669c9468991360b44b5a7697849533418a62d862a2cd6b1095285511334a91b195899ac31275098aaf062a0d4999986ad95862caece2934f11662cad2f1112764f2530d6624eb59f4545625799b2530e26e9) (br 102 (k 7 18 0x47d392b48891f6095a22292a429b1928b962bd27c1365f9cc53a748f5ea43192428bc9c60a32ed51c8c939daa58bf45ced2b577331429093a60a72888994d95b2b0ce3d946928c55462224a5195b238c91f45c47c44a32b5622571960853b05dac318625cbb4cc2bcbb4ce2298983171696657d88a628cc9e56ab272978a7285826192795862a3260ce4a0c964276c4c2bcc195a42e9) (br 93 (k 7 15 0xcb4ae4ea8c442571193a648893251895c9c7765ac43e8ee4aa3448e32253274648cc8d9632c91a6a724a55a24f294e49d50af4282acaa28cb2c59a8cca196a7c9d374cd233992349c091b6a34bd91c96524651f9c8730db2988b244ec5595b2b19650a7c4ea768fa56bd9388ca7d2b13a3faf6464ac95c9e2ec1182998c195bb42532759a42e9) (br 87 (k 5 9 0x24662accc319258c4cab0b329d3751a22d103daf6264dd13688c33a4d1958c344cd155b049b) (br 81 (k 7 14 0xcb4ed3793a3e91a26c9284b1129445924f8c99294f4dd139cb44ed09da668eaf49f938cb2332126e8f88f6588ca433732e4ebd9188c92193af493a7e2611153d3193b2cc38b9172732313965cccc32ad1376989444b188f1ad318e8994c53f49157446c64fde42866e89ce5a274b049b) (k 8 18 0x12222d2959cac12276d2e4e0c53b696918b92799b2c7698a314ed59c8cc308b59a845ea2e49e568f85ec9cc5918cb8992544586b113754e4e12ec5123459264bc9e2e5e899a469ea57270cb4458aa8a4e8b59a26c92669388f29cbf2ce229c9560b139ccc5fc9d96d112e9997354c2f49f4dd1d90a2f3324225d7b4b9389cccd537688f20c4864e76d4c4664f371199392e1032746666ab9592726645d2b2b49f2ae4ecb4982c88e9d09d458fe4fb149093e5ec9ced24e76d4c7695c505212ab1727e4e4cd274ae3276a3c4fd8a769212f4ed93cde462f45ea572727c4866693aaced20c4a93e9389832d7a4aa5c899fc8ca2c6345c2b2a12ad16ed61852a232706b478995f9494e54e4dd7d95a2c1ce661fe4ecb688a2aa72b485d2c1))))))
(br 102
(br 107 (k 2 3 0xc12c52d) (br 106 (k 5 10 0x9f3a5372189abcab1233a642bb05c91b212b57691a262a321749db33) (br 137 (br 147 (k 8 17 0x31d4b3b42985a8ac5b31c7f479db2b1212fc4e8fabd27c5c8c23eb1d1e2e4bf42840b1c3fa7c95569da484952f4ed4ca6c3b532568ad478b1444851023a962ad04fc85174ad93579da994d9826b13523d3e9589491e9f8b8da4a9da2549f3b4bd2fc5eabd367b0fe4d92e26e424f89b2c58e7697a830ad254d616c8b98ead1ae962f44fc85173d88ba6b294e5191b5114849511764a32888fac74d9daa30fa16288c9412f114a4a34faa6991115c962b59083391f11305190992d6229cc865631a42937112236b12d351713172b8891149642445754be52818b9111332146450a8c5ca5d2a0a69296b1146462ac58eab09bbdb16486d6a58a88f2969ad7b6391124a5ed4656e9) (k 7 16 0x4d9d3213b48ba5676a5274851d0c3bc45474952b3a6434b12b4f84fa8e95a97114944da9695ba642af1922c6325c9d2252a49731113ea3a9695c9457ba642c70b93a58e09b4faf674a565eabca1a6a6295f4b0af58cb55097274b1e43392c2a49da948c1aa9929593909951cb12f4ed60d0c29cb52649151d5631e72bda9618ec595c442caaba3a5676c94264c19c8eaaaa56c322292a72a5a7676a8e4333)) (k 7 15 0xbb13e4a84aa0c934586b27c9b5d85592a49a644fad5722ec8b2d58e2e76558d5b9bc9c4993a64cc6ad2a8d0d56adc5c8fa56242c722e90afd3726b1f05d49d63a6ebb18a8b41862a2c9525d1f2b93ccc5fa8c50c9b29ebb8b89b50ca1aecc590a572313341a8e31e565d932608b125543132c591a2ec30af30e569189f314c728c8b2ecaf93845cac5d95e5fc8666e9))))
(br 99 (br 104 (k 4 7 0x9b44c712ac47d372ae72a316b11146c1) (br 137 (k 8 16 0x141a2ca464cbc51a5f1914b2ad6ba2a83110c92b4bd48c9451a235d122e9095937112b5725897a74a74464d65ae560538bc455674b046496694895c452955ad424f2b5c97a27a1bc9b30d3a8eae4b118a938e2b58885ad2d1723a95b0c7320c61a4a62aad8224aa112529986c15185ec942bd7ac3305d32117a889193158214b5ea84b3518c14add20c1465115196674af66b12674cac4ae8292a6c6096aab93ce4499465998a28c9393847c9c27292a3e4e33a4cc39588bc84451f4b528c8ca5e14c14e23352954210aac94a5d4749d12b8eb164256b05569dccc2ad82519d2256c931456ae435a5655b0495ba64f2d) (k 7 17 0xa1ac5210544f64991e2264a50992b531539484b193acc6085dae63e5aa5e8e94b2d4c1959dac30574955d966b94d4c13163e8e85692a83095535228e992296319ed7262962314b156acca30b92b5061927b28cad59aee4f3313750e8a4ea42e9))) (k 8 18 0xcb2ed4709245b149b89bccd436584dd16cb2ee462d48b26ecb2ee572725661c7c91a86559868fa565dbb417a7112e5ea4b351d22652e7fa5857d478894792a727f272a594b2ae3a27e2232caba388e956aad2cc7430a627d4e6191d58d2a5ecd6662966b3a47b4ac10b3350aad5e11fc58cbb7a6f332bd8a13250e7a4ea4a5b673410ab516babe89f2553b1124a4ecd427d4148d9641a6abd3a64e282b592e9ac9d61296a34ccc376c4ca58cb2ee4620d1f32d2361865a3ebb99855997272c2a1ccc768bdaad2d7f0af4b4ed5594618b5d49ef62aceda5d8c9a8a5ccd3d0f64faad3ba199662c76271714151d2b26b39998bd3a64f190a1a6b33266b94ad7689b548b8a1c9d96959aad7)))))))))))
(br 118
(br 114
(br 108 (k 5 10 0x9192f2520d114cc92c9cb2982468d55f90e5a993132942cca55096a2cd2b356465f9931d) (br 100 (k 5 11 0x4e4287314ed1d48b2d232eccd12d4a6622acb52ee42296afcd63260c4d41) (br 96 (k 7 18 0x50ccd30d2313e4ed2f65a86519761299dab5254c44c67755505232d587111429195a50c1125196a29d8d2350ebec5cc4c58899b1b4cc36922a289dca515484a1157115f8ab156c354e465ac4c14a9899b2944d115f9429091b276ab20ca39196b1712791a2aa9893c453d454b5898a0c953d2d636d5) (k 8 17 0xcd474b344c296ab2b4bd2d626226ab2d49d8e936528ad28c9b16e973544484ee6e89a46c3187895955a6aaac2b5123c932b5262919294b53189a371935d231111b494ad89a469ba2a32d2f48dae14365a365dc9c918a39698a5a9ab1318b1d0895a499b0847da46aa2b59166aaa535e22276a1a463ca931135cd54ce8210a38a94c5494449ae1e5592254aa49aa62c4662295231664994691c4495c548da4699c9d1d13a2f4a52d51e55aa62973554d3353e371329688a46d72265da66479326b97ecd8ca8446d9a61a7650d1b4b4509335ea5a8dc64b5899aa23a52c8d4b50d3b3542ad1b3f96d519225a9ab13091a267f55ca35f9555251348ca35596ac3889aea9))))
(br 108
(br 105
(k 6 10 0x1212fc2fd5a449436112790a529da2b4d12b47d79568c728aada48ad1f67a52e632f113568adaa8bd304bb2b4899e9a162d2198c6c1f67ab08adaa87d1c66311)
(br 112
(k 7 14 0x12f46d2315a608a2b0aad4f56188a3e91a37291234ae224ad3d8fa36b0a93392462ae571048326623314d45151b1292c935d49452d4a5c8db4d485d1853dc8e144e9569ede55a44847c6ccb3048998a9321)
(br 100
(k 8 16 0x25f1b98a442f64a93c7c116aa46e8a4a82ee3655d04959772f07d12c5517c872389121cba57d2f39ca64a0954890f259a8c8d5535514256d22cc73a5aab2598c4c284a72a4b348d1f928652145997615ca58ac413d9332524b318d846d1f5397f255bb34544895064a272a0a24949c47d9885149da48da549f442932cd0b7274ca8da1d4225e92a36a1a1c229527d50420d3a8d956a156c7446cafa77251a4a4d062644d232851b4c63a1665a8f698c6d231429904e98f4b44a8254add9b21)
(br 145
(k 7 15 0x2ac9532cb32f4a4a426aa23270d55f94e549662cd8e1965aa756f46cc743855b1cb348c74a39aa49511486764954948515b192548515a7971245692b52554549285218e91193911494a332cc198a9494a3a27d1d14c4bacea3a4ecb19e2224ecb9c85ac451519e5e8d91b127254774b93ecb47c732368faad5a15663c45156091d6aae48a8b32fca192a4e234b549cc78d929475aacd)
(br 95
(br 165
(k 5 10 0xb7494d51552b64a888a7a1a566ac4d3909f8895a559579589f2b6526aa26b9)
(br 175 (k 7 13 0x16e51aac25d7631e389662bca47313f65a569d9169d3563a7d276b18659269d916cca756f08eccca4d58ea1c4ae4a5196e455aacd0ab2de2a1772f27689a9f2b888a0942b74bc6712655ab63a475354cd2b4a59632daab9) (br 180 (k 5 8 0x55ac61f4b95dc4c6a972495393568298c74355728ea27150bb89a3b11) (br 185 (k 6 12 0x830a150596458a1444509ab413ec7456a5ea088e9772f4a52b49e2253d431ccab22d2b8a9aab91aacd2565d95713) (br 190 (k 6 14 0x1113541aa55d45295686a956ad88a4a3548750a624a545354aba0c742dd564ecbb3e86acecb343c4c2d4652549ca524115d758892f4cd29444b78a82dc55ab67eacd558d8e9aab922a909aacd) (br 195 (k 5 12 0x1559493a6a9571d25ea4a6a9892f2b5418ea5293975889aab91aa90b342e576b595713) (br 200 (k 5 10 0x2ad5a5da57130fb1d22a98a528eae4cd25e88a5293a4a668b7899aa24b454a5532acd52e63b55) (br 205 (k 6 11 0x94aa66a9f48ea26872825b9aacd22a6a91549d113551dc686a9652945746262a1b33114a495c543995713356ee454d5446c2b9) (k 8 19 0xe643c4c94a8a559aa5a8d52ad4298c742ecad2dd398aa5693a22665318e9aab911d92a5e5c96ecd14554d29354731dca2a53a34d4ab8e87321e2628cb73559a25650c9343cbc95a63114a5274d45596f1325e5693f88876aca6b1d5cd54898ab8e9154757266898cbc98c45294d527494cd129bba4f1335415a92d156f4a6ee2ad292c8de664596aa6b1daaf34257114a5275c99a9aa4a1577749e266a86f68cab4d63bc312b2ee262ae3a33298c752923b155c99a2526a9571d0e643c4c6ab344bc9f156575d6229a92f4c5334a62a2233f5663ab9aaee4514d521e3a475155c8d5898b7668a2aa6949aa399571d1aacd23ab916e6ac4eabaf1318ea264752945513355724bcb92dd9a2a6949aa55c7443c4c9296e6ab3450e2293a268eae6aba5)))))))))
(br 90 (k 7 13 0x272a48c12b6826aae42e4b7a0b34a0a945c8a12653dac8ad2e4cb66557356829cc74a0838cbd1b505398ead33123a98a4e086b0e1c49a5cb0b1aab0b3bb8869eac3731553565eb0a7b5f5c86591e6aae54b11293211424a8cb355725685093ea53364225698ae45ca96234b) (br 160 (k 8 21 0x1aa7d2e4cd023c95554c636a9891336c2586524088aa6a98d858553d1d5c9ab8710e908b3304bb8988d91b50e3a948ae479ab13488a4ada6166495528d54a535475722e59b5f24e5c99a2ecd589a6a44ccd8a88744c5cb363b730d58999a5c8b332d5b4b12753d454742156e6091f131aca3166479969552893862a116e93ab4c11ac56a8c898a198a552215a5b98313196955caac359464a8892a4958985d9662dc933e9ab132266aa8c9515aa39228e9aa8714952a3a89c842eca72a6364894647b35426f044ab54a8e92216c455c8cd14daaadb294d5312ea42946569ab1d485427911e6a9026682dccb1fd12569464aa9459a45568305c94a66cbd4225421e2666a86529ea729a850c54859897532d574e63a05956a9495284cd23b3d90a34928a544c9121e52b0aa62951e4097224456a624aa9489ae55697) (k 5 7 0x9915a5092a51d671309dddcae456a646a949a9454ed1394a6215a7b27e22b9))))))))
(br 105
(br 116
(k 7 12 0x4651d4848f514c7242a9a8a478ad63cac90a3218660916c795cec56d3590a32152bf33488b14c115261982c795cdcb3aae25d57476a6a2a6e2b58f3314a50952668a15d98a294a72a4ad152bb478a93144992ead10a96a76c124299aee6e1f48930cc12569dab4a7639b727047aa49f28c4c52688a94444db4c4e29a90ea76288526e6da853b6089dcdc9b25c67123275d83eaa4c12b58f1b)
(br 136
(br 113 (k 5 8 0x11328549146559666089ba7b415f5555484fafd1d2ad42c5) (br 98 (k 8 14 0x52451c7c2aa7b8baaf3749c9ba9298a532f27a90892474c39792fab93730c8749d6f4789149c3070228d2e871a58e5f5752849cd565228d1d0c1519f4c355cac18693cdd6f186ab4a6575b24e4f5552e847cad27439291cd455fcec4eefe1524ccf63a52c9ea968762ca5c9e564f4bd504b55e67228ca5abf2b45c51e16aa52d3998c6c96a7627698d553d4b6520e74b4bd3ba28992a47317ca530d562b4a749ca0a629ecacbdd563713) (k 8 15 0x2ed36519564f54e5fb04791465e9669110aa4a6227c6513f4509f42cc57a1223ccf53152a2425cbb0ea528ca61246c2bcada988592f42fc5dae8b236d5428d564ad3b9ba8b4960a84454a5a48a13eaaa23d1f59d552ce7aa91c448937514a2a3659edf3d1068da56485236125641923314489da2e8f8631265647d841962647d1447a573723a4dd3baaa631b50ad41bb3dd2e6e28a5acf54952e5e5256d9391d64d3d5552712fa2956488ab51a425ad2c5592f9dd8e3e52cbf28d3d4beb627a8ea949ca7a51a961557f552aa9ead45fa5f15959454556128d2b2b2a5d545a94aa2aaa29532165212663b3d8d89125297921b0a929ed1428499b09229ea9451ad23f9a748941a2d54aa8c39ead626ad)))
(br 141
(br 109 (k 5 8 0x9327c60a8c51af44baac5e95266aec43acc23c9962956a7) (br 140 (k 8 18 0x1134ec16ac92ee5e284752d4cd9aa642a4895a97a285925dd3497a9666ce42d5924d6565da721d5123505aafe5dcbd3b4c855cacbb1a89f2ee9a336723f0592256a5294e2ed4214129656a14e4a72ecb3668ab2d4a7285924923e9aa763e8ee5994e268ca4494c4d4a94557a5398e55848a84a75a9745297612250a3c7721d6a638b531d1231d660e6b55399c03f8f8ee50a3d6a594b5649c4599426383ea84b35d9562f5522ed9a7b16a5e94248a8c52a6a4bca12ecbd3c9154d5552e87913e961767a2d5359093b89946ad) (br 98 (k 8 18 0x16a9f132a70e6ab2b44f67264a3a4ad1d326ae27b1d325373352b596e685294244c9328ee449511e559174bca8d21336ae718711e4894845190e3ca44e3ce92b4df1e505695553138f02112569934138c3b912719326494443a46e6931815ce5e93a6655a827195f45ca0a6aa9a8b771292ace3a5a834f14b516ee53a1ca0c9e564ad274a54b51535aa8bba4f2b2b4c91c6b2d56261572b27cc92ae66a431d5566e296abcad5524291324e398a84326ba4863a282b4c744890e4996642b267a9caaa2b466a7b1d5566e9895589cec3c946899134c6fe51416d375690b41584a0cf531958a0d3d3744c48cf53164864d853d4c672bd1770aebb92c7367d2724f13a08554cda0c9ea62727317d9f44e5e2aaad244c94e6771f) (br 152 (k 7 15 0x27ca32aca529c6694ab338c16acd44d21c6889a42c12cc42ad74e282a5cacc95e85e982559232b51a8428ca71762ca4251a85824c9566396651455a15924ec7729c90a856a719c42d4ab31cbd958bd29cab10aa2a2ec14fa7289) (k 8 18 0x59535a0cf459a3eab8599f51f9e90421539489325499aa098227b9d62cb356e44489822f53b55d8b2cc52a2b1f569644863e24481605210ae9a95a36b067b791598f96619a60a14acc7c933e9c41763ec591e598b5296423054647cbd2ce27611418f8ee4986923f3d52c93c4ca327a51d5c9356d544696a47c8524c3caf6da17aad33abca3f2b2ca8fce67a8938c429224ada96368a8a937485139a96a4a53322f2b29aa2a2b372ee53a57131774dd5a959931fb0890cad3717360521e0d3ca2a66506564ae3e4766f61c28a7a9aa2a269b94595a53614d6f221cad1e44d5294ed1fbb935c3a4f130752b4916096aa316a599925db36aaa1)))))
(br 96
(br 109 (k 4 6 0x252a9a569dc7c5587b4ae5317) (br 98 (k 8 22 0x2424a5531cd3738d9a0af291cd3738d7e2a7274853735d5c4cc71c5cb1c7eaea304deaf29486568fa2fbb2668b9c61c6cd1f49195ec4243579595671aa7a72ae1c69dd5e4e908e34de2e4cd3b8fe74ab8669465fa7b5793a428ba3f9315738d372ae2e908cd8fe248f9c68bdfcab8bf214a193a4228ccd4853b8fa2f752ae8ba422864f6b1734ee5252d6354d3350466cee3e4dce32ae2f6144c4ad4b2a539a2afa39917a991f9b9212ae9da3f2b4e65247d8f2f) (br 80 (k 8 19 0x44d2747e5295aa69b9c655e9c7199a3592743a42276ddc4ca3caec20b589a4361ce8b5515353352121f4e8f15a4a4ab38cb5b0a8c4dce3a49294ed3747eaa4b5495153b4dce31c69bcad17b0e4c2a4e3aa88f28e624a5334dd2b45ce3b0e2447a6a9da66b7a568baa645d564adc77f12128d56a9a8a28c9da428f45ec223cae22b615565223e6e0ea9390a87245c7751554c652909314a67659d1738e669b890d1c974dd17959374ee4f6b2aa192aaa52cd28cbf38e4e1c72b9089bd2d7358d5b4ad338f871a8c71afccd8bd5c89a56a4a620bb56d3b5e62690d852b2771f4c51e51531524ae0c34ee3e93a3ea652d534ad1545c2ee76a5992579b852d84652c3155148acc6532f) (k 8 18 0xc744c95a268f1958b2266b2267d0cb1f12d2f4851dd1e3589b9c64e64f673e945535392caa2a66a6a72898fcf44d6ae9c8654d4b55ad4d44e741f65e9c844a731f9ee444bd3e23e9f4ac959925da9a7d9ee148ba265397e7192d235692d512224e32c88516a46a24e37923e1d4b5214691dc5aaf5136d282b48aa468bd5a921b2a8a59c8999a4dc7c5a90a8fa4d848fa5a9cd5417515484bf44cb2174bf28d27455133e89589daced38be9ca6c979793c52a52558cab496aa30c92d49a949741cec2559459492997c4e3e23e9792720c4c55a8d1e2af1f0d3d863ea4c4c4f8b6bf055d85395363ea3aaab42ac8b8f99a9d96a1bcab428ee2949f2d4a34189791ea555c4889b47a8cab3e8a5334855bd17146aba724d65e7d5389dd85374a57e2ca5e994a29545f94e55a15352d51331))))
(br 151 (br 81 (k 7 12 0x28499a96b51429c922bd2aeb394ead19a4193626d665395f56d4c5083aa856a20d391d57a488b556df42b51d5092252cbd14ead40d14a985b958762d4d64d916a2a3c47d4b4ad795699a4ad1d4e48f629419e8bd98ca44ad5362848af55ac7) (br 86 (k 8 14 0x993086242d74bd2a4c90f294a265f8224b58f8b24f22a5d2fec2811522cc9940885389571267164d4494a6e2342da252b6391e13cbf1e5021048f98a4f18a7964d042cd794667662967315334993b52d338fc845a90a2ec97214a9106b51764b9523b057528fa619266e5053b2322ed4ca9df48faaea8921a4d142ed155a95242d8502314c310a9b2951e3031523f4510aa531652a111f2849bac62daf4f247d19586262d45ecd4ba91) (br 66 (k 6 10 0x22450ca45da526518a449cc5f96a64a041c461245123348132662116448d6b52eca93254222d8a8f) (br 61 (k 5 10 0x2f4bb28e23d768e9865f966a128a3aaa45097654b245494217a992a5666197ec5) (br 56 (k 6 10 0x52952811d4731424c9528a9768f1194791254c32a622a5534de328f508d2b528a47c695ab24594d2499422a4414f4652251ec5) (br 51 (k 6 10 0x2ec508fa4497e3994e81116c7147475394ad8a8aca44ecb6127add4cd60b1d859a2eced16153191f57655d632a719506568f) (k 8 21 0x19a5499235a8489314599126294729c9700e870a72d967534785a9525b1525ab247329cb316a50a7a44d85022ed5b1924863b3b25ab1d2c17b1955c97509123ea7a62cae6e2d445b14896382f52290a6250b151594a641525aa3cc9508a13e9134d0cd8c9459ea624d5453e8914c54162ce411cb559542448b52a4b32fc8926290b14989f41b4b52b8b511d1e94902a14c8d44c94a66992548cd3e93761d4711ca749c5dd342d6a6328b547a52995089d91695a658a3f1124dd531952916a489768f508fa2442451e892fc9588f1f57648a857a1f5312859213b2b8e73717b2931c359168f629245a94a9b952638b52a5123e9295f4c75158a5312208f5a8eaa2d854214e5fad48d2f421c7950b34ca3e9120bba9d9535514c92d6622d67a54cc711635a3d8a5d))))))) (k 8 16 0x132bd4c4c92d41c655a8d415a9225497a890e332662a088728d22c536c16532718db2456a1c6c52247d36d521cce3668c5649c42ccab28cdb629928f9ec2ac81519b68524e1c48166ab2314a91c6b551d332f5464ee3e6da3caa8e21231747e96544919e8a914b54a04aaa6a42a45464a4735f8514ab8fd2c1e6329097f3b2965fcdc9e9468a97e90a53330abd2f12b1aee26ea2dde764f6a717133b092149d1f5591f4f5559493ba2c4e9aad))))))
(br 99 (k 6 12 0x12239a625ea5cb930d1916a2448324a5bb251d8c85ccdd1988b8cab1155595a8ca6246d8218695c9cb3888cd5151574b54e1) (br 102 (k 8 20 0x11b92c9d210a0949265463f92254c9d2a4c1b4a84835164e28450936bb2a423d463f927a2af52e25d292ed6f2d0a5a5cb75d8a592ebb9085dc84b39f84daecbd2e64e2e4672ce36c91214ba8e26d4b93c8c5da429984ba424ca75251765ba3e3250c1cc93aba5c9287d96a3250aee2e1326093a5296a7123eb34b45993a5295260a244c9926093a5492559912989f48f8b51dd1f294b3988a52a64a951923ca5a4c9665296a54a8425c955b8f66094252966c525a5a942529572dd3959977198db8427f2f50ca38e9c260a4a918a33854b8f8498c15ca721832911ea94b8973ccb4498655191224e6e59a844b943230a5488b3bd84a9665da8547198d89315294cb4549769b966a110a50929628a159c8d1990b6c14254acc8b232c33a6662329892960b0ce99389194a54a84b346636d52426496e2ecb75c9176db5ce3) (br 96 (k 8 17 0x50cfcbb2ae55d3ba1a4650cbb89b841969fd8d8348d574b9165a5771113b446268bb8c4aec6a19d251a464dd2d2fd239891f438e923f4b28d36db1723153524a90942c92d6261e52f48c2267ab09732d29697cc4a5a7b2914348d33569434cd2362a632111750d3390c944bb0e5bc4dc209723e5aa52629daa6519c6a10b745d3752aac98c8c284e39689f54d5645e46b96d84da5ca1176c936dd20f2ab2829dc4c95ca4e36ac6c969429091b4b537718c546d2d8892938daa6dc9c2b49ba4897a7ea7d55492acb52fe26285862747d14e559d44b17e96a82670d62090e89a445fab57244c99a26c32271b6aa46514b92851f0a9525424194f2d749c315) (k 8 15 0x137226399532d464a2a42c94e4166a11f49bae53d4c44f9794b297194f4f21965c98c7327b433583a91132c822e85d92ab4714c5199092f0ad3b88e2bddc888c3d95115cebe9689ba7ade26e1026e912954255c751956823a2e54a84ab465725eb6c50a5a4b9725f94925689c6465ae44ad7265c44bd6b92711b5ccc44654548850aa2a0922cb2265fab5722b52761b8d11091d255925689a471924711508568e2559972b13165d2d2344d72d75a9c315)))))))
(br 117
(br 107
(br 113
(k 4 6 0x125314a74ac3162e9eac4b9)
(br 109
(k 6 11 0xeeb716e14f4323c7f24639ade36b9236c92469495126cb711d91d0d374d64a4dd3f45b04e91726489ac95830f)
(br 108
(k 6 11 0xaba4ecb5353917236a9a9ec44529469a93529cc92e4e23f8b530e6497f3f93aa20e240a74c911722d3ab92d4a323aa12956f25)
(br 139
(br 155 (k 8 17 0x5cd6516f492c6a9c84b9cd4545356096e4b54964d5397864a8c738d8b91a4c992a542dc854aa92909369a89c4a8a354c8348d8a256a2292959a8c44a925a9a463b16e4d47f234b75190639aa646c8eb05394952a4516b00c3312c7b2e7b3193a3518e64bd25216a69193c28546398b749aa624c32962a11a4854a9648e8a3c99061f4a3a7f2d2a2b6d941f52d8d96f49b18c55b551a9a46631652b2bccb58ab68b72a29aada95a4aaa929b48d9399893554692b6a4a81) (k 7 15 0x2e52332427f0a4aa6a40b04b194791aa653d4739163b295ea4aa72f272918e6a98a9c9d35544c510639a46a9d3c1a56a608a9c9d355c993852096328d1b54c64a052329847a5e41d8d1b52c7327ea388f1ecb18d6b7a5a4cb2c8d533b848d6e4fa4e9aae4c9328c91a5390d2b4983654dc94535394bd1143d26cd9114e6e6237275b6a6304b52c44bd394a93f4b095b993e4713549d2a40a2b0f51a472b))
(br 144 (k 6 11 0x12b1438da4e11e65b143157ecd2a649ae6568b0a5629724b5392c52a315024fa9c5c98a4093f4124e9194f3118a2ca723489f13ab6a5a956488b1cd6554d0f4bca1adb2b15350d3a66c9c93a7d7325) (br 79 (k 6 12 0x32eb639aa659d3d2e6461368f215355fd1b9fa5f251359292548d1b9ec9ce91369388d1fd275c8936499a5cc972fd161d31da083a6965fa733526c3a5725fc9e4a15ea348c8d49d6a19a46a4d4f2b) (br 149 (br 64 (k 6 15 0x1424892e4d9926697e6094a6314e6094c49c8d5a94a66982a324ce90f64d9762349b2ee460ba1691ab51bc489927d3189e93a9391ab5284a532546499d295) (br 59 (k 6 10 0x2e4a5324e930462984bbade879bc3d9374f08f54c973d8d65d91ab512e8790f1bcbf14e86284a5499d28b) (br 54 (k 6 11 0x3597623546b518258926a70b524d422857e529764893960c94e924a53892b054a525116699229292b2c8514aa1143318e293c456a28c2e8dea15f9d28b) (br 49 (k 7 17 0x234284715797e5d94a519d2629927d172749932508f2bca33ea4e50c4298257cd5279ea3a46ad447a7e45462c3d3fbbabe4465e222969926295e971bc9ec3c50936bfa1897d0f261425293711524af1424db2f0623697a14c12becba9822aaf6288d49d6a28583370cc609930f2fd4628ccb499d28b) (k 8 19 0x5094a46a8c933a44bd0fa1887b1546498a3294cd3f93674d249795329864abd2d214cb51925499d335062ad4a5458b15395e162a72bd964d97610c3326cbb9185d1a48d29446ad4c95186115e8b13d4758234a4aa74992574a5410c33919762d4c951861304c929d26748509c4c525ab983e19959324a5a994c3f98a46a8c5c9465094a669925792f4558a933a51631087d4ca643ca9cdcbf518538f26096a64a8c5198288c8d2a22dd23b0f65d8430ccbb9188d11ab5325462e4c1324a7499d20cd38d0d2715e54ca6c51fc3066a8d07f314f63a90e46a8c5c8c957a4c5c982e945914538a1304a7224b53254610fa994c49d6354e6e8787b1d57ea3459d24f17626e46304c9518bb29d267487b1d4870a1a994c669925057e5a91aa31424e94660992933a51659))))) (k 6 17 0x25a8aa5293a2c192a8ab2cb4a67a44a922697e4f50ab529d4f19657a7e54e1e2e51b9ba5e4a64693a232513d91a2a4f4a787cc4e9))))))))
(br 111
(k 8 19 0x11f4a494947272bd0d2cda969099726e5ec914691ca451936b18f9654a4c489b5899d12eb2324831dc9b94c7e6f174c4a6a2e45d621455563f1731e2226f1748d2962c640b99aa425ec445ec763e11d9faa462c8632cb2722552f28c818f9278a82aeaab1c7d4727d7254855a556d584892e5271558f93f1902ac97aaa563e97c756217238c7d494c57ae32829a8aaa72a75ea3a52c21e9655a8c7330e55a9743272a1a977314e29d0ea594697c8e3e172a48a364c7e7a27263c7d2d29d2771b4491a6a909314863ae136ce9)
(br 98
(br 112 (k 7 15 0x10a90c94bba6e07b4bcb19aa152a96c6c97a4653d2f1414bd8332cc6a19270f90adc14f21659215550f5bc64c12368f98214ec1486332b090a164a9792d22c6693ac994d730913da829328258c8d6e16297cb44699a97c9583170b730636e3) (br 113 (k 7 15 0x12f2b2cb379ca8cb73045744b90b8347d464ed2b49d5747e5e47e4325146658a31462ac944997a8badc8fb2ca4af292c6d9246c1e592a3256cb2c92f46d1712ecd97ea5cacce32d2f23ca3494a6a4ac9aa88f25692a8c8fa6697b2d071522ea6a3622e5157d92a34bc8cb61a2f4d0af92a7657191158da2ed31828da2ad1) (br 104 (k 6 12 0x96a8c64a6e11e9dc565e96a9a9ccc4968a728c9fd5d278f93d9ba2b1b10f4e547192628c9312951987b0446869325465e93a52952a6a32e9) (br 116 (k 4 7 0x494b12f51546529152d3) (br 105 (k 6 17 0xa4af65e4b6520c963d375ed14631b555455578b952a32925fa5eb098e3b9529eb051b1291932f95a924a53d63c942c52d958ee63a2f19) (br 143 (k 6 9 0x12b51c6c58eba486d6a0b2c2d66a95b045faba518c7d8d4719b6b6249ea366b251154a5969c98210b6526aa0aa64b23) (k 8 19 0x13109b92e955a93745a8263d4e26e53a4c45df587290bd2c4c997c546193d52cb129c9db0e52a0cd49492f2c6a7cb8ee456ce16329abc8c28d9217330d0a51afca74dc97946cb9494a2a6c78935ccc328d5363d532929497946c9197419593d2fca4cbc5f828b2c9d3247128ca53065ea99a8a9ca4752940a952d9660947772ef9b4bc42d4e532b10a9589ea35965f8cb14ab92a4c92574997cd52a2bd49594468a364b2e4227b431464b92953aa4b2a5e18735505295483baae53aa67ecb0c34bf2e4389fb2ece26a97a56af2b9186320c50a8cc1129296b6a71535cc50a8d364189320cef3725e4a99a254c9284a9518c1a8c7733636254cd60cae2f2512a4a4b12954660a7615e6593a28ccb94a566a09330d2f28e5258b2cc1548cb30e425cd8354c516523a94a58a6aa31466713653ade2f19)))))))
(br 102
(br 113 (k 0 0 0x0) (br 116 (k 6 10 0x4dd3c831374313e639425194a26aa52f5872b17226d3e508a1518b928d925289f5dc7c47d7a26e362f6564fafc2fcbb2549f9087d26288a657b0f) (br 109 (k 6 10 0xa68fb23504a0c9446c61a7aba3e86cc752992a840e323464938d9195184752142a5a2e4a55ec8cd95b891a6e5eade52a7) (k 8 16 0x26a399631725e4e445e6a96a4b2b45895a0c58a7a2d93b3334aa693a9324a9ea3e95c8d3e0bb92a5a32a8a3cd44b14f58e1d53d24a9d4ac444da4e4d4bd49e3a2f5211435057a9093f3d19213638a56922544ca5ebd27d733512b4d67b1d064a3b3328c3263a959a89f22c9b4cd4390c96224742663a50ca387a36116831166323b3307146c9d4aa8c5aa6ac3958991648d8bbc953547d6795a4f3328d3f1148632bf02666b258e8ab90f3550e5e12b1126a44a525aadc2ef35545454f62246962b98cb646097e51d4e13652afc445334f5515b94a13652956318e7110c244a157e2d54f354a8294b59a94295409252251916e8f8b72957e9529e422dc3baecb11765a962a11235ba3e50a541ed865a96e39891b04b54a8b744516a78b9b2e1))))
(br 94
(br 116 (k 7 17 0x21499a4661d155515da88b59769fa431f46c53c9d2ba08a0c7d2723e9dd3d2b4f53e49d873513599a3650d514d65693cb499a569e92b4fe3e93c7414e8d1fd2b2fca98d83ba8e9ba422954f358fa3adb0bf26d3232c9b4594ea094198846d763e4441fd555964288d05312aaa2d767b0f192408a32ed219aa9a2ec9927290a963ad1) (br 113 (k 7 13 0x1274dd2f28e571522a96c8417249d2b1128ca193654b2e2a96c7c9392788a7b1d13723e9bd249ba5eb913795d862a8ec6d3105b95337aa896cdd724de928fa62048add6d5091b3747c9ca5f318ec5c60a2a9e992d1) (br 101 (k 8 15 0x4ac95c55210aba371f4c498b0d419eca498a4227a2ca635d5ae53350d5c5521b3aee48cc3aba6f2f1359ec7448ab2a2a3a0fa4ca7294d7451ac696d3e565753f0916c55daa8b54cd892a63b2b2b29ccb54212f95a422652713f255332b3263b5553451eaa8acb6f225690a8355147aacb423b2baad0d4516335b68b1254751513f8e24d95293c540f258b0da349d4f506aaa1cd493a56071458fa6715215872b688e4da5d279a935a2c7d7237acaa8ab6cd4b6abaaaa8ab913ea128e93b52ca895ac972554b99acae9213e28586a0a5ca0a8677142a72865a88dddd0e3b94f3f2ce25d1661a832f152b691ba1a6b470a71f5520a290a5ca74d8c99a85323b4510e2bcbce20c7434d49b4a84da5ca18dea0d1d731f2de7b11) (k 8 17 0x11d11d3ca8a9aa729499228d320a3a193a7114e9b193350e253946a99e9ad5d452cd56d5555d2bb4514699cf6922731d23aa31468e98c26e7b3350829e6b7318c1ed2f9a92a52d0c4e66b3315345083458de53a671502aa0e6aa2a664da6573112528eb4c8eb644a63e8da7a698d346d2f2de3a4acd92429ece494a5a152accde3b1b23a45454a628b06ea3919b2b75390f2571534c8aa1e6994e6cadc8fa562654f1b5c8d934d1521e69adc22c6f399a6b1c6d7edb0bf50ca74e422e951945f29e5a9a853ce63b1f5182c34352c9acbd4d4e662a39b8a31b31d3889ea5e90a631b4dd4d2624de3697cb48b90e5389f8dc550a47ca755d1b53c55e5a98d0c97aae9ca37371299aa734d0a54d4d99ca9a8dc7432535978a78dc55321494a66b315345da632d2729a94a94c75824bc4da3ec146d3d475b6d1))))
(br 90
(br 109 (k 0 0 0x0) (br 104 (k 6 10 0x2fe36979833125e5794660c6460b8c284692bd824dca73063e8dc748c9466088c91294b054d1833946e3b3d26226f3138e3715) (br 113 (k 6 11 0x26a9bc654549c8cc7c565354bc5354297a772713750d8265a5f1f386331d0c116e9bcbe329882752b7524e8fcbe4b170c69a8a1254b95484aae51a4bc4cc7d278c91d5b9c315) (br 112 (k 7 18 0xa693b2f10a4ca548ca3e53622bf222a709588a368b829cb95492a4fa6b110bb1946c97c5eba4bc872fcda4a53b48d1f46d17b691a2fd4b4be9b250a92549f888a98f854c466a4d49d539358c9b33d1354a94e29d3e4451b5491b4dd4209d50a54b14be2f1d) (br 101 (br 108 (k 6 10 0x11f4a5110892867a4ae631d22210e5094e58cfc9cc7c54c9e3b1908711e7731ada22ca325ca754897c752343c592856e32ea4cfd4f8ca4f25) (br 138 (k 6 12 0x1439785ca346391cac5552a9e9724f66a4ae4e9296f1112795a6292a33490a128f3d2e65647d27536921928b92825f97445554a5172b1169e8db4987aa553) (k 8 19 0x27b1f12b3127aabcbc46a4e11a95a46324995265f354ac940f6b94e88796f25ae844a522a897325731f9e93d12b491774bd2ab92928121e2550f31aa32509592b1a40a9b2795c4494895534234b14aca66a2bb35635455362216246a6f0f48e7b1909fb249950464d244aa962c6649f531244b91553f97a37359284f67e4f6929ac96524fd2b48e3e14ea3cf54911eb912b87965504c39fa9e9d89fa576316e5e2fd4b4f6663254d12b2b9194d93c949282452e53cd67b1f88894cd53b26a4d67b118caa4928548c917499192a993c966a9e84a696978c909b9d48d44ac2d4992a94e66b2528492ab2192b39299fc95533d26a9c852d2f9faa64b3187850d3727531555874eeca8f93f54c3d2748e32324995757912aa124e9ac942564e97c64a3af2accf44aa6a8c9dc5093f4bd479e9612848992a32a995aa71d))) (k 8 16 0x2765f115649505d888d246cf5151358f8596870f13d273335c9464ce32224b92652a5742450e51cf5531f0998fa4e4cca349d194f850e3f5d23f3d535532504fc95552544be6b5d8c951a6838ae4a94a67b2b8884cca34ac644952b2723293a7c1194955b29e873f8fa4e8daa424aa966453cf4990994ac65398fcd427e4293251c7d1b5493ea9c3e3a08eaa45ca92b49333588c7e2abf04d63b2528d2f1354762223a88a2d6e51c657ed9))))))
(br 138 (br 112 (k 0 0 0x0) (br 104 (k 5 12 0x23d9d4b9b90e53a9e4f6362755d4f65f311c64d54d38d468dc64979469ba1ea5) (k 8 21 0x12b4a64acb132928a94cc9927cbb2dc2c89d54a923ac95971104ca744a9527d888792541f4994a9521162a47f3eaf29393229f776252751e6695958991bd2b5353d9089d12a2789597cac49d435b4bf2653a36c864b1165ae49ac6426c8da2eb727ca924abf4a8ab2c8e24694f5947327c95a66b3aae3ba6e97a36cb08a852dc9909f2dd2a9d5cb8c2e59254a6a8e94edb020d2a97caca90994ec86222925c9322e4a110e2748711e8e53a4e49e669595c4449d2a24f118f90b2127a069889f49929d2a42a7c25622a96591a17f2f8c92f6dac4d305dae8fa96a3a1732b29eb125645b253a47d2f6d88e972204952fd93212c61e69ba42751d889a68c847a364c89b2fd6eb92c45ca9db62e461a3aa92549f186b2a3a64cd461a3b211065f94f0f34c53b6dd2a5))) (br 142 (k 8 17 0x4953d12b5fc6447e33352324aaa70f22243c9f0cb88a563211699cad42b11334a8286bf8fcd4a9176579532b928cb09ab2d5392a544c5964aa7d2187b25170608fa75255358c82c4ab8f94e61c467a47d1b45e4a98992e30a930662b0a7a8c94e2c5214659645d4271b840b247adc7d08e478fabf174a128e4a0a15f94697c9662135929254f6864965ebf2c63e18659c8f928a33eafc58a84a78cb644d49560a9a4de36d115548408d929336556e7f0f46d5354a568c98247c992fcc168ba4d30899a9621832529d3e9594213e87b0632698509b32529db60c78f97e47cd943e87394dc8f89ac7e862bd1f28cc39bb04db46da21252dd5b9fa4ea91252dd5b4dd2154c3cc114e3b95255ca749d86d10b792982db34dd2a5) (k 7 17 0x12d9792b11047a74bb2a51f2552d88a3646582bf34c4849588a36c9364b88624a91f4851b5348fcd436aea9a977415c89b548c14b57e47d2146d4e2fd926cb6c23d3e5490e12e548ba46ae4a79086d1727d2352a27c952ba88aa4d35fb8447d529489513a4f986a988a328d9922347d535b627da6e9)))))))))
(br 116
(br 114
(br 104
(k 4 7 0x1934130c89c650f534d5)
(br 106 (k 5 11 0xbf2ec1363eaf4a5abca52c5428797f1d0835795a589768797f15) (br 137 (br 97 (k 6 18 0x46cc724258ca49c97d18e8d195bf64c7559d5118e33c38c7b9abe4a4c737c644f8f61ed1a37d2c166bd444cb8ccdc3043dabcc78ca6e832a69489b1de36a58cb28e6e97) (br 146 (k 6 11 0x948c74a6468d040c8d626695e830a4ac49328cbd2a6469709d31e468da842358e25d0fa2a372d08d25d7a1f54254a5319) (br 167 (k 7 13 0x2a2409622a4b10de308fb111631550cb4af91d54e6e0faa1238a2595531429cc74b647553298c24757732981545292651a595294745e99657d4c9aa3a94a34df1909db297357d374a6a6468bb2f4c5378a611a6297a99309113e962c9) (br 174 (k 7 13 0x137509072d0c14c51a4448123532a88c727499508a52ccc511d57942c1115071923298a530f2d251a8a87a5c51e32b492dafa6eaa9298794c2229aab450b04c58caaa4666e0b77b2530f969849395349d478c92db492daf8c74b696aa862c75299b91d4653115a66ca61e6f) (k 8 17 0x8343ca1246a3a34c914251d1a5c545648dc5793a5194a13cc75d98a475526f17a6498e5d98a5496253047a8497b28af28cb3a989719479284d225d3e2da2a8d248c85155c5354a51a285636b21e475114a4facdb0a5b6861a51d4995257e5a4b5192fac2aeb29153a1c548caa7351533c92e64d16d7bf12e50a6e48529879116492d47632285535dc96a32328f2509a49f24294a3488ac6d7b112e50a4625ca18c92d44529648b14a61e4d48ccb45e99252c844faef114a488ac6d7a325a58a22294b1949535163a909354b45994a38ca4bbc445e94b21142b1b5e54508ae32ea6bb894c3ca125cd24b5154a51a28c9b589294448cc752118e59cb6f387))))) (br 135 (k 8 13 0x32ca9494a2a3694a6cae8aeaa7194dd294f6664a51b4dc7d1bc8892665cce62a528259a52638c094a62982cb26cb3a2abc5ac8357541a1898b2ee6ad8914cd7e9bcec495454f63699a769f8a493a9ea652509bada9657d0566515296588d315199b85493a5097a609f49129462982928a99994d7f1d13388a4a283311372524a4cc76b61f56b2368ea533328a8da53255f8a93166e4dd2d4a44da3694c9566cd) (k 8 17 0x8f13195b1d2914f9589493aaf49eba4ad3249ca5abf4f61e5ec92fc3364a93c8c4c52152429d158b4a57e508c925c2fc8325e4a4d65a94b34a519652d454fc54947254cc4ed6d9acb52915b215fb0e6e5842b52f371432d0a565a92a1a6e4dd064dc9959b264e26466936a2d05331274dcc7a0cc42cc832fc696259b2591c444ae5aafa5e9193726f230c5a76c50a561a4aa0cd55f9b9374c53391afc2973557e6e4dd2393a5e231d26292a561f4a4b0d255f92e132b32fd925ce462cc98931adaaa506e6bf17e969934f152938bf629412fc5fb0e6a90cde231b19652e561f43ecae628d91b6185994a57b2430597294864e919592748f1932910e648bfa5d14c715fb9b2eb39454a686284c9a7c9c55e3aa8a4a30c4bc75319a84fb0d27b3cdc5957727d4a2fc976193793c6c52e3a98c8e2319)))))
(br 105
(br 109 (k 3 4 0x4ad5711d4969f1b) (br 99 (k 7 15 0x1371ad2d59d5b20c2b71daaa7aa29794cd3d2ab2d9acac4d6768da9c5495a091959263daa4af2b4ee2f8b12b4b91334f64ea3a5f2b0939bd6d06184914441352d24d3288aa4a3132b947841ced730ed9b1ac9bc6d7b15d9db36bdd9c35d6d4ec512b568ad46847ab4be08f2be9ead3b816e4ebda8ead4197322c6b46d4f1515a5796253916d5) (br 144 (k 7 14 0x4f9255f89ecd5419ba56cd4b4399376692b49d37548ee23c9b29d171d03bcdc9b4c66a505359689ba935b4f63aad0bb499796355e1d52b2a65a13254cb49e2b698a6f2d4cc752c92d2e4a714eaf09196a921cde58d1d4c636aa21737963475544eeb2916d5) (br 149 (k 8 15 0x3598a4d91166ae42e59a62cdc628cd5ba3cd50972fcca15b374bd452b8489ad722985714ab94d9154752d2e4b714a51b34ad1468d478af6aaa4478bf6698a26475568936a888ae4cd0cd5ba3cc5355166d2a23166e444b12368e8a937569aa7712f54a7a2a4852362a969454555a6aa04a2a36294c32b51e1c49115256a3c83051d262a38a064e12ebf2a4c12c430c2b41ab41865721d068d88ec51dc17e5b51491b7a3e6e9f) (k 8 18 0xa7515534ec19b3b22cbb91cdc076adb1525146cd9bc6c2de53aae51ab460cf66e4da9f2728e4b893aeea396e8fa794f3591b3b84b96ebbab6afccd5712553e8f1b18b0f13f2f5f91b53ca7a36ad23a92d6c8d53888cd52d26a3ba671d235250779ab345fa9452a9a66a4b719b8af4b42c6468aa4f496a8bf4dc9b2b44d51556b14525255cac29bb34a4b56ce17751d57a78d65f94f2f28e3bace53c3d2728ea2aa29acdcd5ae94725c2ed6b93a374f11ba7a1e6b1dd3705d2bcb162a2a46a9ca4b56a6a9)))))
(br 102
(br 113
(k 0 0 0x0)
(br 106
(k 7 16 0x24f214a53313590a5231caf09a2f92a8b18e994cd4245529484ca2b452e92b304d9fc532555b50cd4bd484de5242673550a8f29149508be95c54f211a4db0c994cd072d176938fa1065dc8666a7c8cbf0bb31cbd2a532999670f)
(br 135 (br 89 (k 8 17 0x5bd6529262a6f2930a5fa53454f4136b749e265fa7aa1cb49fcc496937a2c449ba92655a5614c0d5545ada7a94c748ea8e9ea7298a52446ca4752d42893c4d37a28814458a1b252a1a729ba8a44cbf5854396a628887f30aaad6d454a63a29262948a1996ca2272d5551d429132fd37a2911628dc2756e91a7a4fd375253d8884da55653154594914948aab0ab2a5b5b62e929e863a7b1d27b21a18b1cecbb46e6e530ee2fc236daaf98b9328c638f76315e8996c2e50e16d6e9bad93d26c43c5862d45a19dc8731d371fc54cee63d7c4d9129ec9d761dd3749d3d0a4bf292a98c25f8dc49e7ab99453b8c7449be962fca928e9b28f5f252a0b163725) (br 99 (k 7 13 0x15e569ec9d8a68d8b63d97609d4b44b4c8de3ecec7b418bf3724a495061f525ad9ac49cc5516529895b4a65a30a56ac35b8e92d16e5498b1d4553211a62ca4fa45435a365da2435907731062da365d9de4b13) (br 144 (k 8 13 0x44d29a6d5565106b3ab6aaa6e2dd555fd140e695216ca476aa5288325c5496ea1afe8a28a3ade49f2cb419e9114a49da3ea1dae2a990ad4a9524088ea9b854f4a1a6e9ed549bd948face626b6aaa6f45a0869234b2aaa26d85a2d06d644dbd29b8719cb2b0aaacb451eb689a6f1bae9bc898a1acf6d17769d8751f531323f27a9947454a3d6c649071f0892559252a238515252d6ea1afcb8cf68a27a4ed04992829eaf4c93037123e5fc45720f6a5976bf65d3d49e6e2944de836d18f4fe8ea9d7e3725) (k 8 16 0x102c5564a1c441dd36136836291a9909bb155f889314de534111a3f8519ac836293725111b589ba373f929112b68d888c6e6f3f9988ea4a3b9254b51d8fa269bcfe8227f2522a7d17f33c28a0a671d456f61498d97e9bc949bad692c4489c56e22ca4fa824ce3a528bf4ca6c4daf67b52ece1715849d4ca8299c7446eca4ec46ba283254e4a0a3b2d24b15a9aa44de66308baa8b5926ea2add23a0982324516445fa6f6956549093a753f19ea626d729ba36a117244e369be048da6e27e8dc7d3da993d46d65a4d064a15da2b16b2a6e8da9325988c15248da8b4127e286adb0a50d7e9ed0591a9c965a2e44da747728a4953abf09ba29771f27a3ba3f1b4de22bd)))) (br 138 (k 8 16 0x9746d1f152b4ccc8f8b2cfd1f9292b31cbfa7a662fd33c494f8ec8c2e43da2e561694aa43659a8830d2938f6c4a3d8e2ca8b4952724e8d8f78959b2412b6f29e93d851b95850a4664cacb32574f63840a372b9acb431c46e4e63cd51d4a58625327b5830f615466a94c9c292b0cd4a4ca4948d31d50932c0aa2c72de9e9289aa5e28532276359368d474df4f496462e248d4d3f4d463a6a95077908bb28cb72bd8e2e2a8d3da91224ae145ba4f2b59c941cca32bcbb2b58e90a659313) (br 141 (k 8 16 0xc3aee97a5d4f0812452f46a6ac72532704ae8e4ba8ca4a7e9aa4ec79289aca65a18dafaa34709b555a9a395a63cd52d9094a8ea8425e6a969353163b3726a12d93acc5164e9aaf4a7a4ec79286f2644daa2309334731d3790b2422cc39a91f23c506e6a91c68a9e8a4a564855d4acd54f1519acdd3d509472569aa4e62cdd4f96a460979aaf4b327cb6a6226ea78759894b655449da28a7943656849d8ea5aa9135408e63e90a2f8c3a390e2e52e9b039cdc32d2547a2a7a96851d052d4ce6a95966c55f859a5a9b149a2c9d3d0b3545794f495a093f4dd1fb2cd59311) (br 136 (k 8 15 0xc71ec5ad7b2ed8ea10c3264bb63a8a18697326deadcfc2de7e18b3f52ec22a4c553d8e56d4fabcac63d1c4b99230e7e29f5f54535316573714144c63a8b254f5299faf6a3c8c9fa6e28261cde3a1872d51ca389b92932b5b244ad86b5a8264cde2627a41cdcb2957a08d2c9176bf8f89ba7b4151e47211455ea6a638a7b1c284bfa7d865618b2b9b94351d2b32a8e94a9ea4a496c73726f1f90ccc3293549492ccd51959335697926a92984a7d449d0532b52b1754f9a91f1753353c9d8e82ecac6564495a7d4f92cdd424fca8cad6d4953150ca895b370723094f5ed3a26f254d6a2a394394a865a242a4d041f5064ca52a7a7ca14b49fa9ea4c7646485255752d29ebd945497367b089b1c8b2cf224b535516f62929a8fd912cd43a7a4741145c8945bd89b2b4b316634c94a52eddd9327) (k 8 15 0xc72654260d3c5092ebbabe8fd04142b0a833563b0c505795452f63a8a326df2505551a6296c649acbb6396e0b65da76c79ba5e8fca428aa9d056f2caa0c94c3968a993725a389d13551176b789b0ce96d067e6f27e26d764ad41639845316e469369914b929336b649474a56b91820cb649a56c758ca32ec52d2e5db0c52d8695cfd419b8a2d052d5745ec4ba6abb968bb64cfd3713225b2564a6f638fc8428aa8d24af639664d54d574c39089928461a7c2d8d64d4c95db1ca0986b39695331c27298d55795057ab9a9231cb3a88bd8fb24b9b1ea4d2ca6a5ea0cb64b27)))))))
(br 99
(br 106 (k 7 11 0xa0c85231232a5431d243191218cd153309aa86522848d90a332d14e13b29464a94b42d8f645c855e4b51d489193ec3ca8a6230d494ac6914e5695291508aecec53c9d1d14b2bd4f1311a7d1433387853e7644e96af27645a42c32ee3315) (br 98 (k 8 16 0x1354b6371312d25b114f6328e92550d2b25e96a7f138a9c66da0c2528caf6958818dcb45794f4be76133294d51d4fd2f96c5416d2b8ac8e268d0b92c516498445724889f57a2d4b1ac52d3f8e90e5ccdd065156b2d73716ece304912e4afad91d08b46c8d4c8c2912bc50d1b22d5e5cd04a5ab68dc956649d1d1f4b92869bab635a0c48e3a8c9e45988cd6d73258d66f23a45a3753282b28b9244af2347945ab7675382dc752d05b418a67d12c46682c59ac8ea834b056d76536b23a96a2a25a6447519358a6a70a596c6b8cc948ea4b1b899c70f) (br 94 (k 8 20 0x49535484a912b909521432796a32c31194ad871b236af13728e9bcd6322bcb94fe4a5963a324a0986348b7cd5435caa33716f618c39fcb5252bc61a4a91d1e420b95493a485928cadf2512fa88af88a332d93c4c5153d4664a8e88b52c27aaf1cd8b58ef6a5c7451d5f3b2ee8629c52d6b4ee86af939251119e93d92d0d72495432e6e624a1ed238e854992af2591d8da9cb9ad893906932dc568b749e7ab99b9212ba4668253c742e4b624e3617d772589c3c24ac32be3289b8c57a42db) (br 86 (k 8 21 0xaac848cd156546ca1a6299927958c39fa432d4f42dc738e9722ba9992746437a34f71d16d0615d3ec74d609535a369112d214f68dabc46ae54e49c4c90f1d245670f26e91899504a787a9e8d82051a64d3d370852365da5545526532728253ade2dd5d94a330f1325388cb0e6e9fc865b1338cdb0c388a462bad4a8a9fc4e4244e3a13756d2f96a8f138d91353d1d8c9c66dcd441a465392e29c53ae59229c48962609034f4fd2f14f29d2f9d92f9692741c641a5665d8a961a4e97869204b18c8c3298c21bd731778720c96a9f4b3e8a5d3ed62ec834ca8449d2f9694e970b31ccbba794f23021d66399bc53a794ec98982eebb13176b311a44cd611ab92bcf6a714e9d977338794917ca720c9714ec971923325b715) (k 8 21 0x16615959926af21d5229d82234b75cc3c4b97221c972e5531138c3269a8c8579761e6d84ba4426626c93044caa65a12389a849736c53a270f8e8498fe579064794ec925c28c8f24c832ccaf2a4b99293253c4c2a54e2a566264a789c3c44d928cb8d3a061a0d2ab1186489c6a111329e1e6d9c6b924e879c66d848a9c9d2662657b24da2c4910e34ea26c912aa91cc3253a8e942274e387ae43fb0cea0974a848d42879328ca55525c8832ec9558c4cdb38cfa12a919525c98271a844e97271a5c3b91332a7a71c3c899722bc7f4eb250a12aa712ab31462e506309325386f1847d46460d3cc31825c9932b25a4996260972649ac5897264c6d2b1315e5cb8d1b15)))))
(br 96
(k 8 17 0x26b2d4a42a49f8cb14a794ea0a531d0a1548a98ca462532d6182852b3527d4f1515ea093e4658629d414fe5a4e94a30e2a4dd238ec84234b129c162c5454a5a4c745263aa6a8b311498ecb5195482bd339691b8ed4d495e8b7aca94c7494a3b151298a9135edac5ea2b7909ea763a4f51d5ed06430f11d8c8939869525c8312a8d23a9d25e9993a4698b1924e5395a89b24bf8ab8c5f82b8a14ea371d2f4e387b441171d2fd8a48e2a90b6c619294b43d45855d2e5194f93848ae5b5a5ad68b252c39592b15d30d4f95a2e7e6d8a126ca70971dd863794e4093745cd49aa54db895578a5abc975ea3b5323a4dd3d4593561cfc5754f4dcb94585cabd1da094549c9b465872b27a8f9359bb4445b6e36d7)
(br 107
(k 0 0 0x0)
(br 113 (k 0 0 0x0) (br 135 (br 84 (k 8 19 0x1218e88894290c74ea409624c9669d0fa1363ec75533788acfe66475322228c9f4995fad60ef5322248c745a51155519438ee4fd219bafe4aa51335763a3e8ba408269bcbf4c85fa662aad1965295a49c471dd474d88da6f2550af4d523a88962469724754111d99a8232d320ba4696250a825ba231d92cfc445412663b214e84c9029b44c909115263a4b91aa72cc9990246932898992055325c8d53967155688932cb3242a4aa62353a409671552813ab0c75532e90254d4a6f628972dc234852951247d72629dc2051b4487b12d3a3192646cb92051608b928941de4a354b89322d1aa7022d4d65928aa1158a514b946e3a1025c8fa274894bcb13282b254742e64ab28d4554ba6d7a1475e5413d97645c84bd6aabc2763ad1) (br 104 (k 3 5 0x9cc74444bd2563b25) (br 94 (br 81 (k 5 9 0x10a2553a9b2cc428a710a9b39858a732d4f50229c20d4e5ba6d3a2cc9b47d138dabcd5) (br 78 (k 8 18 0x8e94237ad69e86949c4165454e275912e3789793d15314764a46d5399a6c444814d8e20ee6f1e512494991e566a535446ca19df4644f1e445664f8ac8cea0903254f48ccb4b1476a608d5064a712052d4c51d2c70a446f622693c95312a68dad6c7d1446ce2a09631d446e22a29cabb254f531444a9c76ce444a89662de8633a5b252b6b3a8733166999f852d1f4468633c941672526576aecb49ec7642485aaaf) (k 8 14 0x14a37c951d10a499932d06f89a621169b93a3a4956b52c848da6e90a841f626529e4d523a193254f4831e46490646ce42bb25a2a7b311412c68a8dc750a236a9d7541119899515e5194f68a0c29b4f5728dc945ca371d9092522721474888b1a9a924f51990d14abaeea3c6e5a1768ca4f2124293cb5aaaf07d89996081458ab4546d361363191b2547450d368c9319e91b8ec8446d4e41a267915ba2879399138dcb55e97))) (k 8 15 0x116a52743163ead897659678984ca82ad4dabc24eb94e9251bc994754a5055a14ea0925504938ea22c5284a508dc954129d8ac92364093aa0ab55e455aab3125528ad2955e13d4b6528ea2246d3d92a82c529429b254754abb11b20576a0ab567491324597e494af28cb352892933155052a968992ec4a91d265769d4944464aa55c8a2abc5dc4d31143a08b31dd771d4f4599764e92f1528c9493a8d8952151540a9d5a5948ea2c4596ca59ec4ad6c0e2b34c95a5c97e45aedab21)))) (k 7 14 0x4d427c9d5fc7490cb44be324645e966c9928a351521968a125d5a25e3b1313a569524ba4215a9293aa91329f2cd7e2b5359684aa4f2153c2994ab36489d12f9aa431924b2325cc989c54324bf8ab6cd117ed5)))))))))
(br 114
(br 109
(k 8 21 0x95a87450932de56ab48c59541518a3b5921a19bf3715b290d94865a8b94d2353da08445234d66e63a8a94c9446d052b53c4a646a0c5d366f89b9226fc454118329364fa29ea0a529b37d0f311824dd1b9d8991f48b3048da42146ab285438bced9646d174669e21e45a5acb98822529878d98ca471716e8c8e24da655a6f8df59a9415d2e4688ca574314d2328d4225c9ba3287a2e9190263956a14d850a8ca5a7695d8c50d0d964c529599b2af047aad024da226093e1bd175895222e8f26e4652d4dd234789b429373dc4491a6e95c6c52b054214f4d854c966f1153426e4a8bac4a556854a222994258d04559432559b348d91e6592a5192352982d7)
(br 107
(k 8 22 0x12b292b55040935e85b4bd372956657a2ca19bc2ce56a1ad5962d55a518cb2ac659455dd0c1c95a6594ab3116a38da47193542d48b659662b576918cba0cc413743465866a9374c5235089ca85350575d46d48c648ca6b4926ea4d0e37112a6399266a90628629caca31aa51c6e829194b46c28d972b48cd55a9112236d137a19379186595c7710637190cb24e333d254888ae398cb3161b04504d58d9065d9462ad6a354ab9196634660a5e51cc4516924d51198d0d4b46d86b109ba7b435355a142c5b02a7d245a94a50c663626c8530d8248d434bcb322e562edaad11494f636918c15fc88db48327247d244f58549d435a8a559986cb8c9a2d9)
(br 104
(br 97 (k 7 16 0x99c96b33714389ca52758c166a4d65132360b3ac902aaa87519bcb64a8d364888c7234ee3584ea647525a38a35664dd9611ab31accb28846acccbbb852eb33711ac7b68a7a6c6b32cb604c8ba774b47146acc6b13546b2cca32cde444889829cb1c8d4a62632c658bb304cbaca27372968a97689ca50719092b2c65dcc63a36b0d0ca1cf46586595e88ace4b37aca770f) (k 8 19 0x18e8da854b12550cdd0f37c9ca52908834ccb5929152d428d022e8ea6493215a9ca22b35cd339b8814bd11324b59488aad343575334e6a71937c4e8ea9b850511409629d5094b37d6b25a79236aabc4ac9d4dc4eace325a881509219d9aaa536412290a666ca84b5929be6ac9c29622928a5acca36392132ea644492a229fb1d5324228cb3d0e52252a4d0cc14e6a683919111629c84e55a40ae72d5253588a866e4945699692cb44093aa152d374680e6af51cd44093acb3044e88163ce4122a14b4af63c942848d5994660996a513fb78a5cb5359b8b328c651bd8f1124a60a224b51b298c84b4fa4dcc759c44445672513a9bb2cc1152a35a89e91a968ca40a6e4ea5227642a312da195e3eaed6109d1f55e5a9764dd66cb13b1164864a975348cb5275be0839196abb31dab13))
(br 106
(k 7 14 0x1a48516a0d33192b0515095286469ac841fc9f1ed4252d2d9989f9296a12295292bca84a0cc52544d562c5771124a48cbb4be425485a927898915baac4cc7d55a6cbb88ab48a9515bd1550831916a12b6b224d6316b134ce920c645a84953c8ab26c3f91631a851226735267119091d4bd3226689a84792ac48ad552cb2229194a20c22d42bf8eb64df)
(br 101
(br 137
(br 136
(br 97 (k 8 18 0x14a95315311dd3f09d46d37c9afa6f9514bc641226faa4a54b9b32d03fa44a35698a4cc249234b13a8ec652d549254c4ad13156a3b196089d4746d6caac4b9665194a409262b5855e5254c4c526a559529b92f690d2a498b554b42b59d92892a8a5a52a3a5ec64df488bd2946925ca94494910ec515a2cd3a5ea3b1918a9394b2d23262cdd324d5271567f4dc8ec64df609556cad49392e5244dd299d8be92cc451e2c4ea6e969f499d0d52555b2bf) (br 142 (k 7 16 0x33b7b63cb359cb55e4990595dd533357455a964fd7e324bb52d352a56a4e6bb4906f28497a789ca96ab998a95e56ac517b68c59a653f3669e4b6ba584a3abeab28f3799945585375ac64b0a36296decdcbdd851b4e4d9998d9bc91b586bb3113b9b8e64ea8a64b7ca38c526efab0a8a5f86cdf54728f455863325) (br 178 (k 8 17 0x9898aa4d156f4a459cdcab1524c519516929c8f246537348df648694c9b3832326284f09e6fc6579314d3990a3998f229a3ea5b33549b23662e2848f232694c9bf6d0fea284d1746d142ad8c9b215a628da6f45c5693ab5264d26f8969bd170812ad5a4ea5ab51f4df10a44549b21f47323c873644613a55a845a92ea9324d937c9e13a55ab4568925593aa10e6c51f4df488cc5f931649b22cc6345cd91185fa84c52a4c9364df2795c3b9666c8c523296a848cb2464afcd9998c5366f20e26290255ab4770bcc9d334ea5a6cc64bf5a8ad3145593aa909d8ca64d98b94959d794c4d9ae9be7b) (k 8 18 0x684c5a2a4a3ea376d28ace919be855a4583aa852aaedaad30660eaa8cadb5d37c5f9926c96136502284a92cc9b4783f936ad304a12a4c936556304b52a454d74bd2faaec652d366520c52a4d9a5aac989e496a848b899558de26c7392c64568a9378fabf3242f4a1afa5a4c98a314fa1fcc54652757ad425cb08ded8b0e911a47d5acdc64b7f362de8f22e9fa76ab2aa55a322a65a6cca44fd3b5589b4e87f466c24c496d0d3924b3b948a6ad4df9be6f7e1b296aaca14dc50a4b1937c5091937c891dd223e9b2b516a6fb242bafc4d97e2fcc93668a036b6a3c81b0856d2cbf4652d325562d4bd4652d94e275a7b2325a9b245c26cbf9f8c68b9ec3dd851e37cc925c488faa10fab52fd3a14a5e9b2bf3245f4978c82055a44a447d5a97b18d7e649ee5225cdf8d8509555bd6a64a74649bf1b24aaa95d8cca4d377))))
(br 139 (k 8 19 0x3152d161535933125b293646bd354a5854692b4ceee26591604a2d46ca4a6a64d4750c998aaabcd4454f16366f2aadf44ca3a488ab5299757a86c24cd4b2cabb98b5e63a61d87265bd8b08d32582c0d1495d4d2918250953649b361c492d2a32b4cd5328e5569ea99319fa666cd86fe53d354c53f54c99a5653e6b6bba8392f4b0dad3f155314a15ed4c9aacb2b1555455652d77b0ccc60857937a130542b0a63451559aa3a60da4b6b063d986d99c8ad26aacd157d2b298d4cbc9b329131a98bd94e9425d32509b29d13a5ea6a9eb268719030e8a4ed657128b1d16f27697358c854ad49aa86bf122d0ac260a8aa8c6652989595c65a4d51d4a5b3250a52f542554c5648286caa52c2a9961b2af44694f4ceca61cd49ab0446aa6b0b263211d54ec2a13254d4965b2111964a42df) (br 154 (k 7 16 0x234469224e95abf2d446e244692e2349d5a97ec329660af46096a99364528c094aa9324d940959294c9366c215a96a64b52742b56b6513a6cb0c8d4885e95a6cb0c8d6085fa9a63191822655d304c38ca631548428515b098a152b530e6216ac953cc3a4933515538c9b226661c652d9c862d4755ac31946d31236d9929bf1d) (br 157 (k 6 10 0x51c53662629bec954437d9296ce4a69929c9bf212622f6b0cc5398e82d5524dd2c0fe4fc7a56bf50e4a909554c59329) (br 142 (k 8 15 0xafa85513068a306fa0d77962c5aacc5e96a4c8ab52a8450b16c1b08a1314b494a51a66a9306726fc642b2aeaa6c25a9be23733156c32d52537d83310c19e95f5ed519895f1478792e4c56a5faa64a545710992d49d5484ca454a5ed84c18cca45ecc59ba1e969bf21122464549935de33615346294e9e314b0c64c24e4fa0dba96a998a4252e336146ca8ce6664842634b25cbb8c919295536146d6a465bec9232afa4ad9) (k 8 16 0x609f4c3244994c4c912d51533afa8ea4af66a551a99b2352bea449eafac16042ccd956945555332d57ac6949aea5b512ab0fb589932461a669117a64e0531186c10c9d4d4cd98d827a6463d4927af51530aa4af66ccb498d75a115d4c9926ca74a8d4ec31915a5e895c648cb126190f464bf46a4487dc42d7136110f59d442891a4b96a5fcc5525543e86a98aab5f2fc2452b46ad453cd647c6543608b52fd8930c996cc944f59321))))))
(br 149
(k 8 15 0xaf1829d993290fa11719326533149c5753164864cc65290c7415f3164a9609d4f49564d8464b154d11b54e822ad1b96cc63a2631d948a1d05299284e45091625d16ee50d5325b31a7a94a09925e89ca0c6324d4b2728aa598354e9e348962859d5e53167cbe11e62d864f1d2864e9294d541988b5ccca2d0e4e60cb0cce3a9b0195065f53c53a986f2524ea0c43a18832b45f998832ad46af8cc5c141bb95e4dc6521989214a5179dc3c0faa6d0492ca4a58ea32d9)
(br 140
(br 142
(k 8 19 0x5ccc397a8f615145ce9e61b0e92cdca2a6e047284b759aad4508b37528a3a5e7763cb0a8a0d8f68b156b328f37478a7a8eafaacc5e9c8f515379fccc9489fb0c52acf1651498aff294fe6628e9fcce6e58537514186b33053194a8a60e6f4bb9c3c4794226caf62c7309b1cd1f29b989b1cd4531706314c1618ab0ab98942a51cc49d77626c2399368f1471cd8926d1f7d4fd452f298ca4a2a529faafa3061d7593ab8e6978a53168f516737f99c5c4cd5212257ccd92df25e4bd47b0a8a2d4c3495879b857acd935ce1e62d4530e2e166ab5f5452faa2cfcb0a8a55a3c63e233799d6c244c3c5b46ad8b092250e2c2fa4e62d4539a3cc5a5d4c5088f14f99a4e3998632e2ca1558a52868a55ea630ca549652d9)
(br 151 (k 8 19 0x2cc4b51594d0d5b54d330bd53e96274c24b8ad234456b2c2a5abbaccc51774fd3a94a6f432975b29f532baa7a733318a8aa1f1b4c94b56d5346d330ab1e50f445669bd65522b4bd5751b4cd436082ad1b8894b8aacca9d56dac317bb09555765261892a748f5bca7acaaaca6865cda330e362d652a748f2bb292ad259985955db08aaa7a9194d0d5309623d6d4f5233305f53e8699abc2bd21a1a66c38b97330c4853a94d0c574c3a1d4c4fd22504c3bdd2e2b2714a29e8b489115a94f57d864d5152b49b9875d4f6862871145eb645ea630caec3ca0abab6c4461ab69731) (br 139 (br 108 (k 5 9 0x4f423553c59a3cfaeea7a9492a7a5dda352c9c98af2c3) (br 165 (k 7 13 0x18b50d5314337e522867b15d41b0943a296129499aaca1b1f4539aa727252b08a0a968b4f14247a66a193a554d7aee9f9bf4368d5b53cb09bf7393a6c1afa2d0d535ccbe09d3268ab0d0d73cb838993433b894ac256ad743a7abc265412744cb16a7a0489b097909935d3c9e9bf43554aac9e523156150412262aaa9dc59bf11a2aa649c4e9bea7a4f2954d525156154c5915994a8a6fd0d82c3) (k 8 17 0x129554506c2576522caa544673311292836130ee65fb0ed1961bbc9c37e8ebbd149ca8a6fdfc9484cd35486b248a7499aa26fca5861225293394d554f2e6bb89d324df94d65515742aa6494a9d2f55d37d87bdd864e63461a8264d742dd52609929aaa329989354a4b2ab29aa537915e5092748a74acc84bbb1248b24dfa2d0c33f8966c5fddd85a19275dc5e49d49eca3491b4352887a9e93d0d5f6b12537e8ab08c92644b986655864e5153d989274c426250a74c9939bf4599d6ca193950c7398945a78a2abb43938585063792f435795b10653d2e5fd0d8753))) (br 154 (k 6 12 0x52d335148da6f310adb2a8218b33177a194b25d2260d158629f3343d5e53ca5a9f9d6356d5755b2da56c6e631129f15186d9) (br 160 (k 6 12 0x364314d9b28d9526da50d0f4fd39aaa4a9d2866cdf4a19b23654393a735d1434ce4e21c5361af4326669bb7c54d6b50e4e9b95d989b2879bf29) (br 163 (k 7 15 0xa1a97274fd374c4a2a369b9574de630f37caeb64b998627e6fd1529166bf98a98b0cb0d9461a4e7b999452bd318782736552cdf98a9ea2ccd9b9bab6346b0a532730d3143d37a185b64f652aa2cc59315162f943879bec38d9b311) (k 8 17 0x2d627eccaf76ba1c9cc7c6c9ba8a30d339893130e370f26264a6edf1775996b5dee631f4556d862cb715266e045b0b6b4955e61d15310c3c28b2a4b71614c39877bbbc9e8630ca1aba6f85dd9b5ad0cf6252a2d0d6b63d86adc9e7e4c49ba5298a5ac387893dad8314a9897b4e55d4fda337e8a2db45574df5f529c49a45b491988ae95aa526c5253a569be919396b57d942d74537d5e4c536083bbacc5fa2d3757d8f939ec2ccc5bbb1e6082f9167926293aacbf1b8558ca41acc6fb14bbb1f31304a2296939be91c4b0e664c41bd4b529a54f13150d334e4d37721c4ccdf98a6c4cd4f5295c459be122b6d94a5a7377599655dd26a1c9cb893949d3352d43bb943525394cd5b4df06c38dc44928a65a94aa7986287655b4ad1332d54a489872998b648d94352e4e50db353)))))))
(br 108 (k 6 10 0x5f9425a87d132a1a0c74870ab1bd52afa6a4b894aa55f4d57ec305fa9b114756b46d43a0c9c30e2355) (br 111 (k 0 0 0x0) (br 136 (k 8 20 0x43c49d45a58aba097e96a5e5161e4d52751d6717db3a7f4b9b82d62ea2d2d3726a4dc3f16c322ec5a6ea316a54942516ce87a6eb314bc593511d9ad2e6e62e2e30d3787e0c8e95d4fe5e9b93751547939278b8c52dc4e98fa289d55c9c43cbd29129b3cde7773135618b54dd4593897dcd8328caf16749c8b9ba829696a5fb0e776b14193894d9e6e4fc9f9475dcaf47545b3ae70f4ec51d7db38c366e7f370acd857d5aa6f27a5d8c8b9639395f2a53549e6e2a5414b4bf284564994e91e55ade13ac38ba6eb515d4fe5e8bda48ba6f45083b1ae659c3e975b0892656a5fa1e22f4b0c161c3d2d186bfa2935302b5d9c50acc93cfe6e4dcbf26d1e4dcbf94d0c4a4a1dac8f20c47a8461afe96253315149fc761e5165a0af28aa54b9b821c9b2fd1eb5d2c2d4832fd86afcde4f33) (k 7 17 0xa2a3699c7449c2a64f3b50e822fe73170a8b0c5bc7545a5ad6a194b2ce3196763089526a2d894bb0ae2a09831d514c59662a55f99a6e12227aa44898227936abd2cb757ee73115f65e3aa29871b87a7729282a4a6246d3b3129da3660a873194c5449cc3a0a5a87a2b21)))))))
(br 98
(br 137 (br 136 (br 97 (k 7 11 0x28cdf2c44ba644ec912c57e41939464892a4994bcdc4887b27699a97439ba040b7192d5064d97e26eb548c5aa5d3254a744f8a626ca327cb15f92f1b06b26c51a428520c7f4c8a32b43f92e99448ad13642a65023222c95e7b21496a8d52ab) (br 89 (k 6 15 0x26e6e3293a8d952588549471b64ccc10e58a44c999a0c99992ab0898da8a214c72a55618e55a46ad41a648c9565fc944c95e4dd4531d1b48977938ab54ad4df) (br 85 (k 8 19 0xa9af9128ca5a530c78d8a647a6c5090258952cd0ce518f631ccd0e73323269298cd238d647856d644298e3f91f2d2a5369919a19c7b0f6a323e6611f334d9bc26c531bcf62725351abc668630ed6731e662255f870fe27d350f7652c71d999f425a5323d3e2785323ece638b118cc7378668852a47f1ed3647a7cb28ae0ba56a6d3e4f31d3209b23d3e993edaca4912549323e89b3344f9f736334a9c484f5b54b26cbcc64bf8e8b3ada90cb4bf58c941bd2531d62b28c1b1e3a19426d6239b383391f839fd3cb693364ca319c548ce51a3d3e26ccd588a913eca4b55528b4b3dc5c32481304fab5) (k 7 14 0x277370d6ad9cc9d8f69d23cc716a63c6c9b829b1d4546c429465ce66a7cdd4237c31e4a309458b932a18c8a298e4ec5c7d18e4ec9646285230a348d429d07b50c9950cdcde4fc270bdd7d4f8da6ea28a337ccc29982919f4489469094d4868a4ec94a2c5d7e9b091b1e763d9432647b28d370a651b1c9d37d3683)))) (k 8 15 0x142bd4e5312725ac8458b04c937c8ca426482ec857d1329996ac98d9236082ad4257983192c5319289b6fc7437d3914992a426fc8d622d51d37cab649314848560d340c35ec64b15353192a86192a598339099156a12bc55b063258a632524260c6e3b470b590a4a8e9be54939484df2471d6091d37d933b13930642a4992988c18c919929394c519272c10bd8c9592a4b12fe63258ecd48e8a298eb12a53547662272a1c8cc14b6424d573594265431d04ea84a94d92261af4af0c74d98657d0c8eb06326f855a8d9317)) (br 149 (k 5 8 0x24693c651b474146af55848ca3a0a32ab92a3717) (br 97 (k 8 18 0x2871745426d171695fa1e4e96a9134828ab337274aa8bd9696ab144891a480e269204355f96a4bcdc2fc9b99937918ce51aac038da66e4dafa3d1457e26d564ba755227f3727ea1b02b31569b266a1a1e4d8dd33114e4df08952499889be87a2e99a37210a90ca3993aa2d0d1b8884e93620caf2cc9b1373348d1b48c445f8f2bd2355a137475795faa5466f91108b13ab543e226facc889be9b03b9373fa1a466fa0d3319) (k 8 17 0x274889bf3723c4463abf15e56cdf8ec6426c2854b273234db062e2629b87a42066d054f4cc994dc452f8c9bf1b0c6998e690888cc54518226e231d2233791a4e136444e623a56c44a193c8e322229b8a95fc8c88a6aa984c97e54c44a191c659a464b74dd5eab0a295e66c451b456469ca421525a9564c9920955264e9126c48b36371143e3212d2a4b15f956264a92ad6b1146d3900b67b47a7e45a0c652d45aaa49395ec913f8ea6623194866622254c65beb3))))
(br 151
(k 0 0 0x0)
(br 86
(br 95 (br 146 (k 6 14 0xa18ab2874b9991b54b0c4ccd92ee23270e22a92b2ed3b177112f5529c8b350c8f2225ea5aa98ca42252a6ced4928a5593f116082a4f6bb93f11234bd508b32ec3f8e24693ac3588bd2c5b313) (k 8 20 0x2758659976b13043e9025088b96a7b5dc2aea3652c4c3364fe1ec489434b1664fc6cd916abba18a12ca589867f0ac619824f962393666a11b3fa44a1304d99383e96a61a245a66a38a86939e493aa35914298ce4d92a87b276ada36a352cd90b530cf6b32ed5311054ca5871522e1262a9574b1cc97023518774d48d59aa412240d95895dc9f889119a91a91a8488b0626222549f4912d42ae233348d17234bd9393345c89b0491a668ba854a09f55a366243d92650ddc9f599771106927e2291a2ea56691710f5469652d0f46c73c087120c7f14a35cd4999072d66840d0d1b4ce4e1a47f28c9527c4fa668127553116188baa713234bd4d5b3191231a4bd142a549ccd8ca432b)) (k 8 16 0x524bd2925e8792d496a0e862f6372914348d22b0a4a9ca43350b5a8749157614cc2151a55c96524ce626fac4294bd8ca4a5aa42a11254b424e36a6a7243e4a8d1e65250aa417b258c96a58b64938d2558f25a87b2acb5308ab1dc93669255dd8927c16ad43298e452f54215e5aab2c321c7d2a293a444898f7727d326c81a51b618fa52aac3e9e45ea4aa1122b5246b1364fe19a790f2893641ec614953a9ba84419432306927d3a26491364ca63ad4e20993d91e910bb4c9e44cac40c33353cd25e9622acc792932a14d88d91eb52855311))
(br 137 (br 80 (k 8 19 0x1394c52d324c1023546388f71924d7a58c943253323d176096a4cc7d2d636091479571946d312c64b1d0bd304b192c8c1254cd1e48cfc4093c9f28717214c14d82998247a6cc645c7d24413c7f9994592a2e9b3d83db343d9626f0a599d751d4949d10a3d93e7d0fa4ec5d565a54f4951711e3dd15212d5762f4c110a2f49d9fa2e7d24547110fad91325196a464933664a2ac4da364dc54c6cab03f1f66e9d26e8d93a453dccc9999c224529f49b1154999a14a307d389474f03da3a51c64b14ea5a2a4b15598f250439227b8d88c9123b9ec465433da3693a44af4e834c6c9d294ce2a4bd2ed4663ad4328578d89b6395699888bfa869928c88ad431e2258a7298c9646b3) (br 89 (br 111 (k 4 8 0x4e91e4c8915ec44a523246aa4b1) (br 136 (k 8 18 0x6cb0cc92d430d7e55992325320bd44a3a912a56a53c7f0755faa49926c64932893ed248e9461274898e51b249d2f43e93547483388f2cd13655a36a90fad99983287b55aa6ba4b49511d46ce247a4e911e44ea3a8957434a5a8eaa45ea3ad95a95d1649b1924196b771a41443753e8e2a4bdae8d71d1461e4832d6b36509146cbb28d336493a419565a9369f4c8a90e29d0911fcf62ea54b5294892365aaf45f956d911d4b56a2d5522d57a9961c64364b120c58aac96a3ac9998278caa912d93b0254b0e913656a1ac9b46c2559a7b214892c4d961cc48c94b4b48cac294aa458b34d9559194d4639c418f192bf6153e9693a4455b641f652a95a83889abd0cab48e296ac42457a4ea243dad41ecb19493a55aa455b657f25) (k 7 21 0x2f6331d0164a52d46548a64714c63290a3a47496c6547549626cc6c253394c96aa30714c45aa8cd98ca429cd0c90a729e91b98d34474b523652a695e16b19091468a2bd4e53206130c4b5fa1f2958a5a908bf554b5465b32504b4bd36637199486cc6e62a6a72464cd2f5312525ea72b14848cb664b35057a73194c96a16794a725ea5ab117a54c664b23))) (br 136 (k 8 15 0x45cd9286af9b33b16ba916b930fe4ddf42465ab6abb5114b4de661c447555865a8a92f4cd2eec1324fb490c34f88f5594628cab23d4a5a8479333da6cab2ec11a8d520e24eaa5022a4b52f5122acbb28cbbc5d9246cab6c87d0fa4ac5ccd2d57727c3e96b1d60c6463d77366664b62e4ccd95e4b530ca1c5f7e5b57b57d350fc5194c67186999b31b22f439d8b54648bd345553a8ce34549926ccb499a6a61c77521573345c42b0d9b310a35e9291ec8f5a8cd1f51d60896a3a4e865269a4712862ea3a5ea245597729588bb2d4a3062662a1ccd365197729274ab25aaaa93615494b2adb325) (k 7 13 0x17a96c6448b24d908f2633b0fb498ea2a476326cb0498a864ae763b91e0fa9b30d7a4c5432ec8f5884a56151986bd1dd2d8ca422aaafca43ea8698a433b2529a8ea589318ed2582187294d4b1475b3250ee4997a958bd4ad626c8c9304d98c854a325e9632530e2a524c14f4c99092553d332d45ab1624b5f43cbd4b5532948498a4a47ac4c93663b1b)))) (k 8 19 0x24a51c5d1503e92a38b34a52d455a8450a246689193a3a52b241f4f64daa62295a2ab30458d64dd144fca4459373724e4d91d6092726d6eab888a526c4dc75468ac8c247574745b2854960917518a549c9bc7460b3622bb24e17b275b6469aa62504b52825aa954f2b6a7b0649a87272ba2cc284a93da6e6626d3750d27a0a9ecd88826e66a0b3529266a1cc61f1b08eaa4bd12acd054a766639a462872355e8a13aa92f6361a4a52f6520a95e8d2911751d44927409c62211d88aa546c314346d3a46a7a2564b53ca5a569497c92a2e9c9ce3a2568da464e08b52d3a1c52740a5255c4488a8abea5255c94a7c6d86d9))))))))))
(br 113
(br 107
(k 0 0 0x0)
(br 111
(k 7 15 0x186794a9553a8ca41865b2a2b192329292a2553149465618475133b20d5eb527697a6e1624aa5f371562ad3558a632d2a23094b4b6e2b0a6297ad63a2ae222d45de77555fcaa92a5ad1c266972352ab29475ac744b1552d696b5a0e32b90a396ac313eaf20d454c4b98c9199494f90a4e69b542b4d5938912bd4155a9e45448c9cd512a8aae56ad1)
(br 105
(k 8 19 0xb927a2733d1732b608b9ab9451373d88b1492a92509125c9252da988932bd3b929f492a625165664aaab6a349c8afafb475a55532539928aaa7325a4a635d0c14864aa48509464c90a9f183473252b9b93993cd58a0e28ba4e49eb61825f8d25aa84509555897e59c44aacec51abe6ec51219b96ab91171624997eaca97376297349014f22d8ac46108549d6381146c162c963a0bba76b5aab4b4e52b9bb14c92e5258ac6c1f46755ba3947a292bafa9e93c6c9cb044dd9da289ba56909b52745eda28e7d45eab11629492bc959214ce6e4dd7761ebe5f4b926e2f119e93b524af13d5f54b5ce8ec391163b145798e88c9e4a49464a7292b15278ac4c2fc594864ae1166448e23e8839892152c11b794c642a58fa830b2988fa911494468eb1c4d723c8b69d58ad5)
(br 99
(br 112 (k 0 0 0x0) (br 104 (k 6 11 0x1271925a85a9922d6733716b3193cb53d12d469135aa332524e8cb144dd49568ad9389d2e59249d2f3262662a320a7569825bc4d6b15) (br 141 (br 98 (k 7 11 0x8ea1d1315a9b2224fae44ea6626cc12153247442a7c6745890963378ba8447536a091d899e42648b509371a45f1f62e8d15e5c93b47c468c1204894993eaf0938e8d62652e4fae626242b949e2eb516a54a269d95e25d3f19) (k 8 15 0x8b9b72d1e492a226da26c92853509d9ba4a6d913226a136d7244d1a17256cdd315d5554949994e92c4cb0a6229c9b56c44db64c7412530e96ba94697cb4db5689c9378e92f44d5ac150a3211da4a26a12a4a749447d194950e89ae4899b699a4a8b94e4dab5931522a30e2644ca75791345cfa92a324745b8f6890ad1b533476267d6483249f13e57ab47b8a9ad172332110a4c95a554c98a9358ec4d726dad42e62a45d1304d9538949e272512f44d72244b992c55923c93757d5552c5c9494e5278bcb5130c3a494e9ba5e26f7b49e262dc995c91349ec3155092530c2dd2729e4a50c4c3ea5f155a9452d45a93e64a6e3264f2506716c6f2d6e2aa89b29cb964c5632bd)) (br 137 (k 8 17 0xbd232c516a9bc7452e9ab717a5054b56ca0ced6a15ebd2749d97ac545e3325056a3ac52f66e475931136c11fa6cfd4fa59555051f53e7614e6e17b37464c947d464dc9bad4c929b4fb58a692d4947d4f5ac8c9929b5b8a9acaa0828eaab8c6676649373f53e4a61c506e62d70eb7cec4670eb7e2c6496ab7dae5e6dc5418b1536e6e5057a52d5b4ec47d2fb59352a5414be771536d6a2a53516a92c5593392d61fa5e51986242a0a3f4b4dca8b251925ab60c58acdc8ab248aa23194dccc16c471468325e82494c58c93d4d5159b86295a325474d1823f891304af326332518b11a5812d6b4b0c99298b19ad9b727) (k 8 16 0x3251919250a5a8c8a6cb537496622672d23250af57261892ae56a277370c92d57ab2d552d8e8aaa62a1282b546416b2f4e66f1d62c5c0a764ab496af4c54d897ab26b2669dc8572284b561835ad45053f2bcc550a326496b3b15a6482367687486aa32519c58871ad21c084f1ac87b692d2d443b269eb917a8c96ac3276524b9968bd2e4ad6492f5ac763f150c59b97a2f5924b4b527a5aa5b1d27a929725696ac98a864a3ab515d2d63ac5193158c82f64aa2a3a2e62ac9282b524a9e8ce96a59c96772d0c9929258e8c92dd6a2e58b198bc9cdb)))))
(br 138
(br 112
(k 0 0 0x0)
(br 87
(br 104 (k 5 9 0x56cdd2d214c5464ab25e6582de97374ae9e9393729d275193729c97c9e26b5) (k 8 17 0x15fbbaaf4b28ca5cbc60cb48e8a495a62b045aae4bda58a118a5e9729dad65f3714f4dca35ac946093e5549f9d8c561a6ea2c64db0cb28d162b51d3c90246d2532c99315195c861cdca79868ecb4ab14f469025b54b4b54157d51ac89749a6a4756eb52761f5864ad8b196088cad57b1f0b0a8c48a3ab72437555d8225b632b53b92a2206098a5cd2ca59e4a35acac15995ac74b28d6b252c7410972e28ea6a9dad6973703cad49928e56baa5f198d9b72708d4ca4a658234ba5b90249cdc3f87d4951a1ad1b1f5255b92b93ad4ab1065348d08d5aa54cb95c6582465526d80fa9746a6e53a4e4dcfe5bad418d6aa136d5a4e9372851925ec78c12056e11ac1284814b8508f54163e6e46c8dcae4eb56292b1372352a9296e20e4e53ad57b13))
(br 84
(k 7 14 0xfa952e493a8a9da2e4ee2625cab61cac89a4e61a2e670c55f9569b8ab619373917224e262e41f4a72d997135f82fe267d26d1750986ad1174d96d8f823942a717a6189b24db12a25d3749d8a11ac98c8fab097a5092d23493af4ad4889f142ad2f58612a2550b1b14e4b926ad0ea488c5a4d5acb5c9b6b5)
(br 81 (k 8 19 0x9bc7c9ba7aa4a4aa198b17344539a25b83a922aea649fd0456a9c5ba329fcccd19b94129cd15d5335ad39b385692a68a849baf6be4ed1b0773397892ab450a54bd24a4f8fc4c32c9326e97af6265062e459a34510e22c7d494d14648d14295489633a9134953329c4dc5cd15689fc945692a99a4b1f45c92c4d9217b2545cd126668a4b1395c9cdb15a9697a2f52725f1b9989d2f4bf25532575165389d8e64d96f373252d8b9b71d05562ec56095a2f5420b23689e4fb15250fead0bd649064fc64d10592f5825090249da27d1a21f52f5b94e338d115a7d9392c6095a628a1304813e9a26924e3396e49c9e4f893b04fa5f899b6b5) (br 90 (br 109 (k 0 0 0x0) (br 104 (k 3 3 0x13e4be4f13) (br 137 (k 8 15 0x27ccb4ec0ec6b2accb9f865a733f4be6e4fd2f338bd314735b9fc09cddca13bcfcb727f373fd2c5ba9e5852547e964e561536ceb194bb78b7496be4e4cb2d6658735bd2e6e69c8cdfcbea6464a3cbec94b71195f4c94d4b7a692154712314b7bfb2c5b8409cc7d62a6b39232a08cb4e5199a96eafd867e970ce2851e6193eafa3e0c54670ed399d26b734ed65bbcfccbb0f5f0c94698ac3c7d2e1227f17c9fb1e731dc9a9928c98a970ee4bb0c3fa3262afc1ba324b8fe9f9b8958ce4893e648569bc642fc675c97a8d538932f4c52b4670c148a5c318ee5e9cd6f1b2c2c6963929638d862973495948daf65604ba59ccb91231b64a5f27) (br 141 (k 8 16 0x9ca842dc8daab04ad3145052a3e9429289517f2546582b189556a5e28425692c10c64aab63a149105794652a97c9d9291039324814b863234659fc48a2cb3378aba4e9fa5cb3af893a6f3f0ad2652e339972b2ae8f9dc6089360c6365a2c9f26eb3a58932cc569169f9794e077a18736851d46a4c81286a8d649ba568fcd48ea57274657eb911d2b58a4657a45c8ba6e7f4d452e56b1a3a56c9c56656aa93f192568eb152a12a7f0671dccb264feb94d519077408ad50b157ec3) (k 7 15 0x1439f9434acc662ae4286aa628cb4bd215ca77330734b94fa585651a972b34bb1897d8e6652c5c8e6bfa7253e9697122508635ccce3a26618a9aa32976595a92a8697ae44952f50d72919dc7c32d252b58a24a6595ac59f8c557e669aa324fc90a6ec54ce2ec3090ae4c508e62a32c1172abd845663a959591cd5a64d0e3e2fd2114bb1ae264c7e4a23e12b1f6497a915b892ac3414b65f27))))) (br 104 (k 3 4 0xab1432746d19) (k 8 19 0x1335692b244ad5c855a5b338e84ec64ab61a5c95855cce3a61a2c3b84da449d25a8c97e46cacc507d29d7ead36d721925fd3ca7296c1cdc62a572f4ccdb8e84aa840f35995c65871b0950c6a630e5652d9358d7b9f82dd574ba547623a5ca548d3148a25b2b2b44a95ac9408c3279191f57a0fa6193662a84b92ad16464e629645986538fa5ca4a1fd432d50492c644a94e56a4ac927e2e4c529d16a2a76bf4be366dc9c648b72acbf1b71927e9bd2cfe2826492b326326dcfc4ecb79fd7ca483f6aee665a726d8c32de973724248c7c64a822dd5f9ba33334b89acdcb729c62899cdd5a972345696e53afc4be571924a56b24db8d96326ead25e8db248c91957e923397b2b36e4f1317b999554dcab16f2d097568aaa6f438d96ebf5c85fc6c9eccc9eb252d8e8a12ad86585254f4c924a2af2b9ecb64f17)))))))
(br 147 (k 7 15 0x314bda0c9462c64888c95ec4d1f2333d08fafb3989cd51d10aa18bccacc95aa2e688bf16a64c4c45a7e2bda595993193464a465173442d4c98ca2e68c957a257192e4d10915c4c95aa9e9c9a325a282b34995ad5113466a2569cc4cd126f2546545628ad2e4c545e3b1b13d90b54db) (br 150 (k 7 13 0x125618ad5cc5c5693a8cb851d444509635c963618a5a5eafa2b54db1c263d2b293174948eb6cd11a2c312e45e4ae1568b928e95b0d3b3245c95ae145cd136d6a186a28c3959931945cd15e945495192335929e9dd2dab1b) (br 141 (k 8 21 0x8fa8eb192f95a7223e9751ca756993133440fe319f6264858670972369a26d8d136cbf09745e425f962e13255a44c58a42e1344db3250a2e4d122e68ab4c936d1a485393246d2345a89370a2e68ab4db4a847e268b9a2b54ec944ac8ca8725384ea9c91945ce148992689b74512564a6e2846312a56a3497a6e7f2dd6a1938b4dcd7a853a142a496a56cdc2e495606864d96f554962e2e45fab62208fa4ac2b51f52515ead709b71d095a5cb7899a24ee3224258ab5c221d7e26e26f7b15f3faaac65b93fa3a725652f95c4c56a6c8991ab68eab99a93313f4ad2e5b83d63e6eb52fc4d97f1717f112ca97a9257b863a3845a89721e265c9c27522270c74d1a2b1456a9245d421f56a2328b9a2b50eab2b264abd1558c9c238522d5) (k 7 15 0x5fb14c32f51928e26b4726b3b4dc2e5339ac7d6a26a4fe8a5cad443afc65c6537628c926662a73374fe3a464af233254757b13226619434664a097575063aa66b96289fcdcb2d563b171254f62e8eb840919ba8246abd42559138cb54db)))))))))
(br 111
(br 112
(br 104 (k 6 12 0x2869fae561575532a68136c22d3a4087350c634797223cae22cce55ddc47d2f55856ae48143888a74813bd9c90a7a979b610353247610b525502b936d0e54d6124697a74813bd5cd5) (br 109 (k 7 21 0x2aec5a929d92658f06a9a5b3752c9b9974f2774717b4b56352e6f43286539672f25a398ca4b51d4792d4c5031328697aeaa2ca4ab929979632be6f250ad334a95b92f4a4a92ad9226d135892a44d970f0b34a93232d9311364d3) (br 108 (k 6 11 0x2c459cbc65962648b12b56620d395cc8c988ad2e63f2925e9da822b6530f1539aa8297c4c43d3927d7264c44d5) (br 144 (k 7 16 0xb94b457eee5393da796eb39725b583245653266f3b5345caa696c8c9bd044ed1e2b66e558ab23d1225a65aa22b6cb55614abaca65de57255d2d29f5163465de4d4a9f33988af4b551594b5a496d2d489526531d27627f35a9a9b1f11d5552a13e9ca54a51794a69eb55ca7b1126e4791640a52d3) (br 159 (k 7 15 0x2cd3d27a66ccc5253d326225853d9aa8227311133bbced4198c4c4f66626a59ae55389cbc5c92f5044cec2adcd453a6eb389cb459ca45c97161d672e6764eea697a832515259a232309512aadd4e6aa68931ce462e5534dd235985caa49cacab388c7cd3) (br 154 (br 74 (k 6 13 0x14928ebca5e9ba671d1729bc9523155526a63d962545395263b1f0a4d455ba9856afb1f4eccb5c8a8a931f9bc4cc29795449da4a624beab114f4d5) (k 8 22 0x2c47921e874bd494c53d4a52515a9284e8fe3cb2d731304be266510e5294c9b5cc44d33543c99a4f5374c55d2b6264f4cd889a66aacc9ba5ea4a62948b992a7a32c9b2ecb98989b889a644cb919b1134d666a93c97a6694a7a2e4a74dc8f4f6262e53d1d4a72bc85889a64dcb94452934d666a96496a52928ad26e1e1373e94ab9889a66a8792ba56c4d1134cd55998c89a222e5666a8aca7c853569269a7a14a655064a6d1a623a6aacccb98896a528e9a69f569374a64a7719a3c9134bd494c44395f254a479173114f9aa69a04879a66a8d3355668b0b98ea5ea4a629490f928b98fa469e84cd1f56ca74e91f614c5494f49ea9298cdc2d90a65ae5258984ea52b9889aaa9)) (k 8 17 0x33487143a39932f1126692a6592f52d730f23a49a671f23e9b89599927110ce2e4954e94196c4cd514b9b9635b8a5a26b7abe97adc5b8ef5716e49a47378e9a627daa0bb88cbd414b42ee22a9a771f4a52519a9ba2697866aa355494b598ae71d34cd5a48498ce5bc7497a664763ea0a5289d24d3246d5bd9334b49eac31f4945bc4cd307716d6e48eae69d4cd5b88a0c4c5bc7497a52255374be3a53c9d898894b529495024cd2db99a749356ce12fa4c75254a52322711292d3356bab3)))))))
(br 104
(br 109 (k 2 2 0x2bd0f) (br 106 (k 4 5 0x8d2d42be4617641ae65aab) (br 137 (k 8 15 0x2b49f244a716e4094e63b242389f28d9211aaf9dc6f91aec4f96e2e49d31cee2dca751ad439a465a9ac648bb5a87721d4b325727b1922bc5ba2e328aea3a9ade28651b242448e2c90e8d48ca74e88d444c948d728309d2e447d2745d764f94e8d96853a04b90a7c38662bca7b9a759229e46cb2a64e88101f16c831ed154295a48ae453a759229c29c4fc392529d6db9a2ac96384eb243254eb6b1e9618abca87530d6bca3459cc564a629d054d9d4364b1e829b) (br 152 (k 7 13 0x1274bca72dc1377d1453a2d8ca50ccb378cbb78a750cbb47cd913e5d8decb5c91f56d7348d433646f63c3c26acb47e4e1371f20d6e2229b6389d244b953aac5390647a8657893a3cab29d962ce63a4e8f0a71f17293b2d7649d46b5) (k 8 19 0xb92b65c9569b2bc5593328d4f3b47499a46579732829aa6690d9d8b9392113a57d052d9db2c32d4948ec2a5a7ea9b1654d2f52c879cc9aaa69fa9697c8cd95c94b13f54d4b8ec8c9cc3d0e43cc92b32352d3f4bd2211d9693564a1e631564d539879cca34d8b524251b2428cb155a5f23578a4cb4a4a730f52c55672a5dcc4755987a9690d4e4e1872ad4b6496a54e1ea311d2e739879ce771f17249d1d2a635abc1ccd6b9649538f8a99b32549e474f2962c445956659b3595c8879b31d438a745c2d63a8762c4b1577710f48b32c5d8e3e21f1d47d6923eb7d2cab5052d4d91d1931f2ad414b497a3f2357851a5ec915eb52829ccb4aac7cc3c3cd99d8b9abea0a972523f23a7d0ca589ca93594d5722ad4b21e64a42a585a992aad4d4348eb2b98f89dc7d5e56ccb0c762d4639ae71f93848d929aa3ea5ae69f3d)))))
(br 106
(k 7 18 0x8b95319484b1232d3246d921e4d4a92f51723a59c851991827a5d9189f2121cb15d891a5aa8a32489e53121cada3291c85862468ec8549466264d51748cab2ed6356c55d2c8bc4da64a51d48db2b90bd8c912103172f48ec842f6468ca1e20c57aae6b315c846572ab589236ca5411d599e4838c82153e8eacd5645d132cda69b0b924ca912155ac6464d88326e2669a9c2cc89c5da6c5)
(br 109
(br 108 (k 5 8 0x50c648c96396e40a9c334a553aac8f19298a1e4c556cb) (br 135 (k 7 18 0x830ad44506cd049946b992f3b0853cb344eec6b9cc58a69a6c1e473515364194a2824eec6a5ac2a9956949e410337b1a52552a69d99c515299daa6339578712688957756691769acc465315994d2c49baa74162a6b132764a66289b2c6287d5e44de76c54d9a64bd3b62d6726ec58993b44d96c9) (k 8 17 0x97136ab28a948792528ea4c5b44556b30b12de6e4798e2c458c655a4188f469671334c4987d12657d0d364ec9b4dd1e41857a5a888cb371528f2044fe6a88b1c968a7a3d3750e4209f1c94e27cb5219a9354dd19a088f1ccc754ca193b3e91f37047cb53bb3a874f8e96750c8f8bab440840a2f4326e8ba3d5a9b8983ecec50e8a94abc5591ea5a531d1532c4e629c7925d1e2832d40c4d96c9136359062b519234a190650d5e4b98e4dca4a5a88b1c81538c7204ad4db26260b649aac8359cbc26e769493b8e8cb4b90653cad26c2d8e6c9cb41d481505524c8cb4f95a5b82dcfd2d5891d0a949a5b3731cf3191118c8a54765a8389851cec9da944084da5d174851e9b84ba3d2f4dcf225ead2c4e621c9b2649726e9f2c50b13649a6c5)))
(br 98
(br 137 (br 105 (k 4 6 0x17b2f27d231664f8bd328bd325731726f21) (br 100 (k 8 22 0x475595354113f3b4bc12ecb52d3e32d4b8eab25169a516822e5872de7632d7b4ec7391a5f3f04fc467e97dc45e84fcfe236717a32c7391a5f5327e1969d8e73f91a04479024e865cfe6eb3aa6a91199b8815caa614ca98ec844f85f1bc8f4989f24d5b29865a3c9727caf11f452d81c4a92153e408de4989f57b2cc61944996eada048f13e4bae4d7170d63da424fa0c1cd7a2f4ad4e93b48d1e2473f9b91d4bea6195530315e912328f22b49752a3c9d13e4eabe2e13e8f17a8ccde4224c7926e9121d52a314e5790a45c2462ea2a228f27a97cdc88a75522a69baa42444f19541b8c5d029b) (br 135 (k 4 6 0x51432e3ab90bd47692aec645ca8aa9a8323) (k 8 15 0x31c8115f370554ea26e3a4fcdcc75484dcfd512bd231112d8888ec85174d986b112d8894a4b63a474914d91d27d86b90974c854a44af5e9721727931d622764db1cbd15eb330ccb13731e6248a4e3a2728ecfc4dad66309d4d9465ed9c5ca8a9bace9f172a2a6f1731e222e4c709b9ccde5f190cb4ee6e4e8c35c98e8e8589528f27ea71175e8fa399ac35a4cc311113eb99fa422a4b98baa6cb4bc8c9b98e31ccb8e91d274c78c827cb34883499b3f4b553371668bdf44fa7416366a4d52c78892f13e27d6614e8ba42b348c44598d31d11128a7234902cb5c8a911f1728cc331d62b511d254c74991d5ea5a9793f9189bacc204898ca5a91af44089b4e91f1731e2248c9b98f1154e4207b8893e1bd87194dc2324a94e7b27c4fb0e22b50c3a58c335c8c2cd6a91a332f11948d671d063c451d8ca6d7283)))) (br 143 (k 8 15 0x11d4bc8ea5eb523a88a0d0f14b2c61ea98912322baa4b92c63a4a8b159a4225258ae4a51734b0b16496b3b1524a9631d8b8519633314658af4254a35aa1eb316b172672188b2c588834ce2245ca5c752f2522c55b5de2e2a4b18eb2c4e6228ea5f331299f96a599452e4b58bcec5cc863250c8ecce5a525674a4b354e1ec30976591d2c52f5e83ba7ebd618619065acfd662c422c6f2cc9758ae4cd2525c8754b96a4a51941b0e2e4651725cb520c93638cb19731326a72325e918914c4b128e97a465de77535e897af511a485c8ee58d674b0b35cac69b07726cb39b8598da9b5cced238b8a3ca52f25f5b25297d4e42d3) (k 8 15 0x4eccd516921728ea6e7923ab520e2f191498c851b24b14a521035a8d933b0a35496226c793245aac64e244952c63a23a951e53d484999663cac5722cd4549d1d16651ced5f198bb2c2bc20d458cacc2c5729d8b1163270954f8c91bd62b98cb2e2f230cb5e89dc6566a98b94844c91e9492251d234a56217a914757226c3aa3acb4b8cb59cb3878b14749d2228eae48eca56a28abd24711474516962c9369941c662ec302bcdcb948e2ed325297a4669a76a498f31)))
(br 101 (br 108 (k 6 13 0x246ab13191a5d55058ae54f4c4c3476464d6ab1f0aaae6b28f929446628ec3c92858c755ac928a445295c8b92b52998856972872c63b1923a45d1164a1f13) (br 100 (br 137 (k 8 16 0xa0a32bd27a8caa48caa656973212a228a5a94aad14a5aae67229691152b12935192925525519e84f9629eae45c971556a21289a9e962ad0d247b0e89908a9c954926f3da08af28a5cd545e96a2d4974ea3ca5971a8a7b431625497b798cc5c504bca7a8fa4693a66538b921d98b927452e2f6f5f6e21ea8b3506d8cb0a28a8fc5d41a481ea8a9f9a8891c4ad097308e248ae4b2c657a2e439ab6422b51954c7413d3ed14650cb492953e172514974ea7e6a90848c64514912252e52ae57a23c9d4655311) (k 7 14 0x8ea47252f45c8d628c471646b484aa15ea328b3d484ca0ba9b2bcea2e56a094a32b12a721a1ae450e428a95b9ec9c94aa71d1625e921a991556d3da192626ca5474af51cec11655ae4a32f858ae4a357939506772392c5c1624eaee4dae4bb172af0b15ca0448d7754d722e5033b4762e1298ba227d475192b552222a5087308e256a3288c749112e90a3256ae57b1f)) (k 8 15 0x98ad49bc7c89c5d2343caea7e918c38bb065549d516271911922d1e408ad232889949d6192552aa413b47643374a62e9391f4dd2191a224b66216637a3e5492e194f34b09d8ba4e91a54871278bc8632454ad2424855a48a3a9883ca5a9f474918895523b3913f114c64645d11476329723a26e8ba4f399189f22ead476328d8991f12b192471387ae412245a87175ca3e2466ea0a5251c5c89d89c8d29246b2a2a949e44891d23cad5c92a1d4f3174863244c8d253191729385f618f31787811e408f63fa7632928ee4ab0c22e8f8c8fe22e8f44a4444a4a949232751d4a5218ca1d6ab1))) (br 92 (br 143 (k 7 14 0x9b34c9192e8791769af4bb1392a2b0a3ac722e9ac453645d234082c53641c5e423d97a14b1769b24d90b345e46a4a422ed21649864752f4a44895a87ced1523a888b345677330d69fa2e4757145d67235e94569858c75b319) (k 8 19 0x52d071753c879334ecad837a6ead9ec4b99c5d7ab30838baecd3121618bd5997669c8c272b588a3a589234691d444b18ca1e4442de3a88c6442c3d3645da64bd23444112469ac534f91f172041ad114f9321ac8147b1c9695e4094b210851546b23d2211c5910a469ac38a428899488a9d156388d334a54453e4b5394644890a5d91f1740a6c222c74d8d64093e830ddcbd2126d3e7b0775de2e97b4d926189f22297a3a8ac648ca342333f57d1716e9645d27359179dc8c2dca7358b64548ba4697a0d1d23a651be322734b56d3b524a5a768b93e8ec648c8b27b46acc2995a4ec9193b48d133159a330f3244870e8796e9b95b4ec5bace5e88852ce4c92b62ed35ec4c2349729e83222ab538b12ad66167294768624b1d11d5992e41c3e26d9)) (k 7 15 0xaf30c915ec6417a63a2a3aaca969e632908ad494cd0792757ab2a5b1946ac41451d632bd275225295258c445145851f56a628ccdc8f5e8bd58b4c21a3a8c88131e2212257cdc9b8892551948c45255ead431c838e89daceb1a3ea1b1d2f20c815861ed9))))))))
(br 112
(br 108
(k 8 16 0x4ac44556269e93e97838a743b46e42ad12f56a3625e49a2e9d13e97ab622b911756a7a5d5214f623292845c95d6354d4f62254c9327d651434b94ea38ec4fa7f1756c64d336c5354f5451f45c29d565dcbd5a4bd660bb8bab54d15a95cf5498d89e9f45992b2d67a9510f45cf6c489dbb93d349454f65ead888a0947a9cd5450ab5148fba94721c4929e7e255554d53b4d16a528ab30d2a479454d55b1126a8f93547eee16335444afa9aa2ab68f1b8c8254a521556a2ab5b6cd13a4f9925c89d284b927d8627c952e4a53251611ea1295762e53d4651322e9ca9f1b14f231728cc85962724aa7b2b2365cc8cb6aab21608b988b5c2573d515664f491d555a5c89eccd4d46c2ccc12d6aa56c8e322b4b92aa58a7b19949a6d5)
(br 105
(br 109 (k 0 0 0x0) (br 106 (k 5 9 0x93539325891e4dc943b95a4ae3e88acc449664bd5aa9) (br 102 (k 7 15 0x4948928426f2546d1e51d5a0f254a3c8746d6e49622b39534dc92c6ebab30929431b54a9e136a94652f53d134ed1e2b75715a50ad50f15a4487b50ace6f3511b568892b51e29d6e1944bcbf9294a5aa3d532b14946d661533d888889529dcf555958a4c6d539aa0446e5ea79521133d25e9ac95555266e2b54955503211474851f26a2d55290cbc18d4f9591d325536f47911485028b) (k 8 15 0xa08bf1629f17e97a36a992caca2a32446aa27aadcdd5716f2f1374f93d645452255247c451b92c849690e3c82c8595988f46d532595895cbd11a493d0b32c48f9ba5e1673788c947146642b52a64f93759a5e2365ba9e97cf44fa434d27b1911e5b9f44bd52599474854f4dd2f2bd3ead5a8a293994929c2ab4a2c65499688d9f52d554899625552b96902ad42cd48c84de6a9f5087d11e94a855223c50c4566908b127a63d419592b9797ea9222a6a5e4dc88db55554c845b9355897e4be42b356c743e966388b3508478bf4fcac4fc842dd0e2532f14747a7c8d5f962b304b9957e25d36a9928b14851317e4dd2947ca146d62b32055aa5))))
(br 135
(br 109
(k 6 13 0x1514e458d2f4ed3756cb4282b9d15755453910e9bcb49156a4c98a329687314c671c4ab4de4a8b856d4d139783992640ab4af45cf612e49ab4c52bcab888409564da0c6344d6ecd)
(br 142
(br 104 (k 4 7 0x223551d48d15a88932953142e4ab4de22b5) (br 144 (k 8 18 0x54af28930a65d2412b3160a6c651827109526d82b912a94aa2b285c95694a4cb4c46aa24cb2b26622a75509ac0a8a0a99bde4995a4b9516aa556a75b145aad452957ab426d724a46a5694a6aa556f25553598aa46d56aec116b7445124f8a8d0d533b9434449f4d95a093449365fa54a494352eaa8b0b926c8549a7d82c516d315312ca62aaabca53c12264a6aa62955a75692911b49a6a888eda71557eb5292628990c689cc549099a1a9a97983554a895369651822b4c15bd2da1d544ad2552cd) (br 139 (k 8 14 0x254b1253394b45b9e42452a978ba96ab44a84992b1b15c97ae58ac111b4bccb2dd2a588953693e50d1b5d52f2c5829d01ae96ad578f22de5e5897ea911b3295a8c8ad1dc94c652a26e94a56ce52d673c9512dcc9978b75886310a569ccc324d7eb516e2c4794e8b12fd5abb065498a6399432369315a5a95e7330d2a1ccc32c89ca5e9d1cc9c8a12ee931b31895284ad464da16555662a4a746515a4c9cd52cd) (k 8 19 0x44543b19113caeaab5143ccdca1a72979420f3193154988a7456a6299c6cd51263992e53986264ee54531568a8ae57e54c4ed14b98cad4a284d554791d84d1e555a9943614eeaf24ac0b2eaa8f2a5a5e5891121cb726489a8aa5a5e5fab57605fd85798992a4e64a98c6d37514a88c23a9762b526b92ad6a09db0ab55549456a3692a2492956a1668cd6a860a52952ec555824cc4c31ab72f2c4265113052a44942cd0ce8d91b2ee2246cbb2ad6e4cad692a90b946d315a93a6a88d9511d6225b932b5355528b16a65858a7448d54792ce97a965f90a25ec944d392e5555689cc4c794c8bf1e6366aad42e449ab4995a93a6aaa66a2a458b2c5490ab55d9829f))))
(br 144
(br 102 (br 84 (k 6 10 0x735fa5492a3e889329b1256096e890a096b7928288e4531a2aaa44cd4aab1f4c66a226a9d958d2264aad) (k 8 21 0x25a26ecb5360d6350c2af424e95a989855a58a28aa4b2a9d0b2c5b69194c72e214932bd6dc6919c191b5052fbc94d5ac62856e0c46636a6d4cc33168b414463e27264911a4d141cd32c28b2c54c6ca29b876f56346d11ae92f2de97d3517aa96518abcade13264c6d6f4decb4111262acb4d4bca2993119288da4b531193163692a734115a4ca22c308dacf972fd324dd452b31b449316493b659aa5413475388b2262227255544ac6af2268933aa648521ca52f2910ea428d264a755a0ce4ea6469418ad44897ab54d47d1129298cec6189932489b2cd52a20d1311ac89c4652ca95159b2d54aaa5b49064cd511b2c945b95e891129da222266b790c39aa2246c7d36265392caadb06a1cbc9307320d134d95c5688325c9d26cab4c912c32358a81)) (br 98 (k 8 15 0x853f4944ed359691a9905fcd50a7129aaea5a49adc96c44889924991121502368ee30e2ead3441dc8196a9a9a89b2252b929832b74330d19658894ace224a6d4b62226b5358c41d354324c49a872d5b89721c4ee3294a0424d031710e77569a2af15a5ba22969a230c65d747312a224493253e40a1495876228da32d3f4b287394b4d157a74b6a5e88911a695a214a590a9cd349717420d024a517498de52a3450f0a8ca56a59539c90a9d09f4b90a9cab68a54c14d4dd1577a9a765c6c6a1dbd1312689edc8b8932151340e4c24cab4453e1e50224da545a5e5ac1) (br 146 (k 8 17 0x2c6868fb2cd7a5a438a99cc6515147cc2b935e2ec6c544ba554a87346cee07b3990649985021dd2d4295122522ad0854b49a3a9621a4892e48895754e2e97dbc53a6e8b93e89d2c4aa5c8bce55ac10ca5c86d1049357d13568a9b4665b061ec9ba194147d6554d35445264d4815151b61ab55ea9113264832dcca3891224d13658892c51f5c89b2e4ba1cc932a634b1265aca61857d4d4330e5e54e9a8f96547e6a30e2281282a887a9698230d358d89344cca5faa55a32cb922445c931752f54a9a30cb2c5d4d40ab51abb15a5fb2e4b7061595697eced5d2d526a216ead464bfb296212d5697f5350c569565cb0e5e54e9a1794c99254ab495af2b92fe225359d575110a9987791d55aa8a9a58c7c46cab193534655a5fd966ab5) (k 8 17 0x129aab0689825385a6965a91c63e4e555bcaa2a1ab447d5550d5abf0a6d64c92a55a5fcc44a4499531f568ad1b57eb90934ecaf5694e17f1b2de3f19060a22bf4ad195c9a20c14f95562552409644a4b2248d2b4953a90c14093e54a24d49139d09496469225024f93525355549892a56a225839113e08329408922c9124a5696a4a2d55538516a6094a2bcb530502304b527cda286af54ae42be761655daba812a6a1abe6a5be2f1927e9da9b3116a52b455b2d))))
(br 146 (k 8 21 0x9692f95b0420582aeab4d52521832995ad42bc6d5349ccacd560846ebaa2a9a9ccad6a95056afcb16097615a713256b170ab95728517569175bd744c96555ca156a2f755a977350a12bcd59a96f8bb34464bf20c4d08194952b7a85452aca88ea5490a2eae6ba10f5d36895a1cbf96895d2cbf13f35a689797eb525cc112943a5e1834b2b72f9f97ea916a548a9244b525f5d57a5a6097f170a597e20b229f5a9764bcbf17e97d75533556826e64a533514b5ccad17568face895a6a8b92b45cd32915994c64c95bc9596fa884a54652b9ae855992369735dbaad45456aa4d142bb295456aa91511732b45d5ac14a8b53045faa4955288ba9a56ad54517f2d17e4aa928bb058a305aa5bcd5514648a3e34c5a2c5c508ab4deca6aaa59b11) (br 106 (k 4 5 0xa9334c1296444772859b19) (br 102 (k 8 14 0x11b4dc4e4c95263630d77be8794e86495b31315499bcd432662c2a7262a93451491e6369ba8e2b465254a12caa3a6cbf614c51a53257f49a2c5c4e9568da22b7aba99973132c32365bd4c97aa625c5fade373323e9da2246d3254d2f5bd1e6a13a39a2261a87458bc6456942629458ccb40f661a5f3f6157157662644591696a6ca8fcc66a516c228aaea569227eb3a2e9a8727b508b09614e8b55752b98ab44ea865aa9) (k 8 17 0x5754d5b89cc7c26d955a2b54d4ca542bc41a849cc7d5a272ad5349d4ca7c5b973172ba2baa8ddc4ab0c50d944a9e6ce4c4a297319a583a8c327ea2b95151b5957e514a8ab45dec28da62a2d765f110ad2cb5d8d9814e54523225519aaa629ba934b644a5dd46192699afe232912b556b29797e2fcb9989314acbb16a54afc5dcd5172c29a97356e2f2f5684fad5a217268ad54a345311173465ead4e8c11328894e3029ccd55a608b14ee56b51822a6619629d5ac5c5ab46332d0952b45694d2652ab59a89d01c4fa1e8da9f4bcad5a89522d3b3588897adcad16a4ec46564bcad2d42d4d62d52a5fc462e688b532d170852bd0e35a2e5fc4458cacd19692b4bc88cb42c56396c5d82c5)))))))
(br 104
(k 0 0 0x0)
(br 102
(br 141
(br 140 (k 8 14 0x30cb72a661d1c7527e8f9873916e5ab2488a3e49ab4af35429ea3d1525a08b72ee5898747162a3987579aa5f2b13d536aea48a9987454f499aa658987358f8c55169e23eabcd52d97a4721222af84acf65e8f857a552525a92dc456d2556a22bb0e22f8671cd2aada4ac94aeae494ad25eabade8f99c88aa7b72239b25e9ab248f92ab7a4b2bbb8c34bc9ca3e9689347d2d4446e55d2547cabd2553c4ade8f1428992a4be228fa5aada38774b51127a9aa231f07744ccf2f0873390c4593c2c4ad9a9755143bb69474d6b62952d4d545a4a4a5b5b9491d5aab3) (br 136 (br 98 (k 5 9 0x1174b5211434923a45d424d54d4756a2d65b3922e4e566490b3a4a7e8b9a48b8a5458b52852a99) (br 86 (k 7 12 0x28aa9142a6a5b3925aaed6490a2e595452d4a14b6724d55d4852b45c9fa2e4dd5751d1739a55920b2b30f62bd86a9accf44c8d29c93764b224d54db6de44b5458ba7e9acc44ad9225a1d732648d7354ad5361) (br 80 (k 7 10 0x4bd770bf4592e57ada98a54a893abc8691ec9312a9ab0d239ea5b1713a1ed5d4ad359e959b68c9566c22ec618dd1d0d23da3bbd192a8a7a8ee2692b316a11d44e7ab527b350ce95272a2a3a64d944aa74f6a9) (k 8 19 0x23d4a4993ab322e17e752d42fe7a47cd5522d4a92743aa9a5aa6b49599f4baaa222ec951c91c4951576b29c89125e8eee490a573928e8ba438925759389895448225632a3b7d27e3194a4dd173985f9cc9e545655ccbf33b249594d5fad69223a2af3f45eeb3d1759edf49ed9464a42a8932a4cd54d27a908a4b266ba513d59ad7521925ad255d2932b45f3a15726e7b9e97e4db244855d9ea6b2b2931dc8865324796444112f475515959349122b513d5959295a3a0b33d185223a886298871449e2ae5a9273d4ac651179eaa27b3395e24259105495bacf0a0b1d5cb5485332bd66484b525d335fcf4a4c7495a929ad36f26255912bbece432d26da3244e566b54cc64d166295)))) (br 146 (k 7 16 0x27f775bd5f55c5dadc61ac6a198a2bd67372e20ee9b2cd76194b52b3651532d56949506722bd931723f4d141b881255b41c68ad5e4a915e54d06c65d9179c91f2bd93352ca4acb32a4b5a49390c549942a495eb50b55099fa4a45458b9352cd2b292cca8abaabab285b9934161ef25bd65b893d4d4549934166ea223cbb6b66317ab8a92cca1aae99caebe45d2b9b850d25312d5ab1d) (br 150 (k 6 8 0x52459cd52b0b3a4a72b0a628b1379aa9e95a62a4aa42969214b4959a7a1671d4ad8a4c5132a42ca63594f55b21) (k 8 15 0xc9099bcab264ab4c54e447d529c93962d044c965388a55698a5953932464d25578bcf43254154e7b5d0c556d39a4b0227f499ec8c3252a52512568ad62cbc5aa92177a546992314c94f4ab98b49a089fa7b4991d342cb79564a2ab854ab56a47caf6489c96a2a68263722adb68a915ea6b267a2d4353872dd418fa2f3962cd42a52624e6214733a4c0ceb3499a52a2550a254b357898c5c6aaa55d4d498a6f2b509512f22bd93214e444d524c89564a7331568b54d4d5065a290a9a9aa890d55592e549365a94d355662cd5e95095594b58ba6a44d664e552605aaa1a4864a7224caf16aa154cd42dd674914954caca4a569aa7a98a2ec22a29c98118e931711753d47a4a6f2b1399a9795265690a540b689d256e4e51356acd8b1d)))))
(br 106 (k 0 0 0x0) (br 153 (k 7 15 0x4bd5aa91452cb312d52556a8e275379584dd52acab52b574b75982a55b61514c59ac448f83da5eab88a3a27ea4c451dbe864b4a324b32a56a5954a265795664aa493d6293d3165a4b63b119baa721097a2692ab4b7598ab125a98ae3296e8b24a96dbd7d2cc9aa764319) (br 144 (br 137 (k 6 9 0x92925a9c5c88cdc27317a9911b793954e6e45c6359d43a7856ce4c150ca9adf25273119fa5c9284ca72ad22502204da22f532ad7e44566bb) (br 140 (k 7 14 0x4ea5caf0934b51f5696dbd97ebb3076f041aecb73b8b61955e54e3e0a1dbe5e49a3f4b4fcaf53873274ab1ed2f494b7628ab5fa2c2aea6a6b3d1a67e4e52f8f8774b88fade20cce38932730694bd4d2253556a74ab57a548f9768b88f2ae5e1173f2ecaf9296eb3) (br 142 (k 6 11 0x18a9718a10a92af2eca4a7a62b222fa49a6a26c935bd5c5698b394bd2e15b433052f4e55e272ad2cd7717) (k 8 17 0x2ae96a444a99c49ab4495822b5354ece4a1839d157dab9876328a9eaa6514d0ad7534dca4b264a30c56accc9979494f6865251f26f254d6733f27e52e4a5565e49545316724f49fadf256492f18b394ba2c1cc81608a2c956b4dcb72742d56661cbc55e8a9baa7435693d15a62d149ecdc51535555415693246a767222420526ad126b364abc389322da9ba4b3956437a655a16e34a05122b51e1532d6724cab4892c838c94b72242bab4c62241964aad36897a2439a87254582053652933252b57e136349272506992ab456ce566bb09d9e8834b841cf55e16aa7ce4c906b64d167e2ac9d5169a9a92b09eb233fa2a6e57b264a186b1cf57948c92a5a5ac372967a1c68a1c5794eabc5aad2aca4a4c88f2754554a5d5a0b54b5024a916994e58a1322ca4a59ab57711)))) (k 7 13 0x315554c4a12b5394bc549172a55d27252cae7a45d2b9884c934a727a988b3372cc4ba3a4dca75143994f3557aa55a26f17272b362c441314c942a92ce7e4f5312cd1d5dc4c26f174c8992bd532527ec1a3e2747344cc3052ab32f2dd25d29552953b530b7494c3a4a6b458b8b751447c9511111479134d55b3f11356a8a92a22bb14556abd6719044d529ca32ad2dd2e459111522a68a9ca32ad2dd5edb)))))
(br 109
(k 0 0 0x0)
(br 96 (br 144 (br 107 (k 7 16 0x12d2aa8ca249f92e39a6e8db14aba5a9d2c4319065f4c915aaea5b59a992b4dd2661d944be86619555b6c691e84a9986495118ba8630e5e2326350cc38da47971314965a8891757d4f46d2fb2e344bd964dd4fab94d88849abcbb25d1bb2e0c2bc97102bb569191b6ba24c49d953b791234b9574585cdb4c54963622d775b13f2eeb26491d4b662aa8795558a325791a64b51) (br 142 (k 7 14 0x14397a46b1a5caa9563cabcbb4cc459524faa6978c9a66a9d3eeeaf845b6ebda5c775dc64cbca9ab825477a7b1498ad4a95bc6c3a93e3b8aaa547957a660ea5be5c7923c9f8d97613a5cab45157256c6d5337137998952d4c58d977130934e8891c44bae4b54f6962e4b58d95e2aa6f24d31324253659e9731b568af4bc2bd73572a6a1ac71b62898ab57717) (br 146 (k 8 19 0x2b22bd332ec975c9922bcbb25cbf4cd52ad0a9224c94cd5a9525a9ea949e95ac514a9e8a52e489968772452d286a990649a5c398ae4aa6e32812204650b8c9128666bd724b482af568af22c972fc57a7a9fcdc96ae58a194b9172bf2c42866f24d112fd521d4bf40ab57717097155a9986af2df3f02fc9b454b5652c55abb8ba562feb2b174b5253f27e4bced7956c32e965de0d4330e5e15a4a9025ccbe671914154e2e25a65c5c2b67e9eced114babe8f8ad47d4d445764fe67131779fabe4feae55d652caac94b6d6753d3166e5b92d2e458d515bd3dab9961deca5665aad2d49c8ad26ec6c58ba9b1b) (k 8 19 0x11b13ea74ac27e9e27d7e4ee3295ae4224bb4cc4a55e99aa457a669f2b2b2cfe224467a98a3e0af2ed3f88afebaa5eabd54516af318b9594a4892e41731757a9a99cc6361032f1024fa5f178cab411b17c688da7f8d48d2b8ca2246c834444a55350d138babe91a233927288dc488cae7a139295119ea7c8ca72b290a815693d48d574bd1144eda55d4b58c9baae97c6d3322e95a5f1944eba157ae93f4e95a50d579ec5c4e5a9515299ec45134ceaa16eaba471b28b1113b4b96f134be9a12f4fa5c4fabd3312f9bc6d1f26e8fa7e8dc4c5fd459da571909eaab3f88a5eab8aba0c9348d6357a371727ec9963ab8b92ab29888a7cbd454ed2b8c88ba7d2b8da2e5ac5)))) (k 7 17 0x9ec5d2b1175698b2d28a6a97e18a4a8ee1bd1d2f55c4a9533725e54adcd5958ad314d504bab4b72bd2a5a9aa62cf47933ec5a9eb18935a98a6aafc629aa378bf5bac52f8bc7450d5e89986888ad1c4952e491b145a92296997258b9aa2bc4d97663222579774330e56d724a28f254f9ae969ab19)) (br 107 (k 5 9 0x2949d142329125b55a2d5795264a5cc5c4bea65b9538b8539086613650a14cb318e68b) (br 142 (k 8 14 0x545391172a59659a25311c41e47d3a890953652c3351c4ca4bc795d521a29210af438cea945d0ab916242a5e2c5164d52f4cc7944d5259a843ea4a1379aa7c1dd8649c5c5b91ea950897cac53d2e4fc853745c69c65495734294288aa572142991263ba3d66b50adb0a92d1e269eaae5f953978abacb3d2fc5ba6ab14be2e27a5fa5ea9959291652b6b2af335b69655149bcd67a1127521535989315aaa6422724e92d59489909d40a26d2447f485524ca73350e29ba26b512b4867b4528a9c9735ac9566ad) (k 8 16 0x4bc5fc5cb317e5c9872b0ea52a8a4d57526a52da599152e08595475214d6489ca436ab2b4a66da2a2a95c8546b24c93a549731753663210ad2fcb98b897a26a14f4bf2e454966ad9a88faae88931164992624cd652996af24d67aad5242ca94db5631959722e4fafcad4ad3196ae642b524295a221424ba7d2110eabace6a5b8b356c642d5664fa5a2dd370939b859aa757234bf54ab42a55b3f196389325b9515bd3d1525ca7b2d12eaf15ecb25b6556c5d4d09966539beb220bf4e5665b57d2fc8954956ad4f6828c9933523e2b4b92fe2ea6ad64325))))))))))
(k 0 0 0x0)))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 103 := by omega
  subst hpeq
  have hs : Sym 104 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(103,true),(134,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2.result

end

section

/- Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3` (p = 104).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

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
    (hk : rejectFast e [3, 2, 2, 2, 2, 2, 2, 2] g h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hs : Sym 105 238 c)
    (hcl : ClosedState 105 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 105 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns hs
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem closedRoot : ClosedState 105 238 (0x100000000000000000000000000, 0x2080004000000000000000000000000000) :=
(br 116
(br 113
(k 5 15 0x96a3a62c5cbb02de3291a456a56a3a88a2e4d50d2264f95a86a629147636619c2c7354d7)
(br 108
(br 115 (k 0 0 0x0) (br 118 (k 4 7 0xa116f0f0b16394e5ec8c5296248a9e63976ab) (br 114 (k 5 8 0x2dc8da572753c4653f5bcc53b22250a4a4c91998b2c4a632c3) (k 8 16 0xb726e97ced272ecc33ac122b349ceb878c38fa2e69937252a9cc52714b4528a9130d6e34d8ec50315564b942c32d4eb16a699d72753850b0ceb8f8a52f5272eceb87845e3250a468795669a941a54a751450cd4a939a6b50989a5651154abd5b98f2526288a425063e294895a8f214ab5485274188faad11468a2a4f3757d171664da573f47e4614a3a90288a825eaccbb27e2929fd4d3148d414a64a50d372ce2249642b71255b9d65da1e1e2224ca52ab2468d1329091aa112992c3d8ecd11a4fc9748d6211aa31b48525c4b8ca94b0d4a294b153923246a7638a308d8da52a560891a52479a68d5b8a557430d4b3d5356648c9714e4da5247adc26c7d236364488d47a956a465234944591995a973724e9fd4c8ca3c16d2320d364dd4e2649b59c6d7ad7))))
(br 114
(br 117 (k 0 0 0x0) (br 106 (k 3 5 0x11321cbb49d0d) (br 134 (k 8 15 0x95a1e9ba42cb23693534a6c7c9ba67114bc659764ad1b43d9e3d91216ab72eeb620582a6846ebea5a6e54afc9b94264b3c87a96b752854a94b731d233b0cfac8cb44458a5248cb51a26e9fa2ecb4451f048df565ac91b2d4b88ca945291246a5c9f28c3fa6651aa494a457e27665d7c5897659d0c59c644b966b764b0c5b5512a4b52866e11a5488db68cbafc445496b592872996959295298792d5351725296a9687d0c46d7d93130b4aaaa55f888a52979683490311264a5508992cca54a61ecd) (br 136 (br 97 (k 7 15 0x811cc9bc6d2926ac712740a5239a2e8d935235275b4a99b854cb6aa4dd45a59792a4b159682970b2ab662679660fb3746d524c85693653946548f7312cca54685ba7c5f1bca52cc7b33d062a4a52352f1914e5189f2cc7b25d9a214973354a5883d9969dcdc4498a58c6d52bf1460ca8d5f9765b88d539662cd322366d2148d4b91b528fac9) (k 8 18 0x4a51b21e9692e13abf2ecb38d88d94cc42c52e2fd76ae8b52ed5d9dd145985dacc839ba768f9412748d658b54b459c64a1c8d361762da7641cdd1f32ca296a48d2d948cf8da6cd22ece626ccb2ee4fb3cfb270c92856209b5953a54ca94dd29468faa6cc453663590a798a6eb6d3c4e89daea9b455f846a7447ad49896aa96584668a732628f092815b81366256cdd2914f4de62a3a6b1b14b49d3a3695b4559a9413b234d9426299212f1b4a49d20494902238ee8718a43a52409a4509cc4b52e5aa329b5d94e2d4a96589d2528726d664dd23315190cf568c55894e7363c4c48d063f89d2856654976658969429f274a95f8b312e0ea8525c9d59842acd8a3f98e9f196a94689b1234b6528d31450cb3525064bab4a95b8b732ca112ebb2a53209db4afc91adcb32528d2854acd)) (k 8 22 0x31cc35f4a089599692afcad66885324a0b2d8693a5b29058b1d4591863d365a524cb0ad26d9e36912669626594e33c611fd6633cb34bcb453e962c65ab50de67b2426cbb4f85a9769f6389aa9aa2d25654ed2d67c8e53131639483257665ca6271f13526e6230d239382953559846ab4b3639772314aa12d430c972ecb59485dca5332d0c629cc34694d93b26272125a12594afd9a938a7cb58625292cb494b253789c6c5954aaca5aa0a526393629ecb5ed4b1952931d8632d2d30e4e12e5089794a6475252812ba96a4a8d2ae50996b685a8de4ba7473b2a942358e9495b31c549425db3cb39694b4e5454b597350b3a78de25ab3274c52959ec989c6494929494469629b988599963059f29166c9059d44a731e52b1899454f53746513060c642ceba56d44b794cc41cc8fb2a532152859932568832cccb5bca59b0f)))))
(br 117
(br 105 (k 1 1 0xc5) (br 106 (k 7 16 0x122a7cb4b51925284fa4d6612d37ab29a926c718eab2d54e13ea761ca40aab3326529d03fafea7b1cbd5388f4fd2f61ccc4788b43c8f2a55622ca9244515382a245abb2d55d1a49a9cab2b4a963986c52869a9524d632485499492d898bd87aec4b5355d8ab294ad6496a5e8bb4b83e93abb2f5274f84baecb54d54f1f) (br 137 (k 7 17 0x5452e43aec559465d8892be3f952bb32d3f1f3149498a21495514b5314a549529252a0a62968a59cc763e2829cc35314a452c968e435294752d9ba9d4d21f270a98f862acd254351d5391f4fc5c2d576648a1a4ecd4b51d9492d51cb78a997a4d8ac7) (br 139 (k 5 11 0x474c52f421f6515b2d55c31cfeb7ace47ccd4e4cc8723d3a4f89ca5aa723c9f4963f0d) (br 135 (k 8 14 0x2ac755948d1562757e67b25552951902fe5e4fd9c97cfc5b6caaaa8b219eaf409f4e976bd2367a9498acd19e3a846b15024c94914ec525291c7c5fb3d4a47cb5524cb64c945597a2ec8f0ad5da9c28aa727d7acb077a1936ca9468cafe3e2ca206ea7517b454967a14a9b1563054b1949e521364caeca329caa932a28974dd273789651646bd05dac97a3eafc8fa6e47c9b5f8775484ed0d375ea959f1d196ab88e8a727e46bd9e8514a55393ebd304b54949ba4abf045a9cbf27d7a4cb2e3e3048123460952aca941c686475234d91b3f890a3b6546af59e2464f9564653240a747d2b425e86b6aa2bd2d5770d) (k 8 17 0x2153b52ccc1a51d26e7f2754a5587f5e842a8abd2a5352d5971f11f4c96abb07f2a66628a52a6abd26a23682b517a5a94abf11d4d57a4391a4cb2c4d57a5696abb8fa9c16a7105f4bd6d2529c5eb2ca524abf8fa7c1dc8326d4a5095723f4725d434dc4dd2e4f9dc9ba869fa0c4ba6d7a182544e24746946852a3a9ac7d36bd5384ba6a4d93ebd09ac7c9a91b375ea9d96234a554899a56508b2cde3ea50a327e6a28cfe4daf57e10a9da56a509795af51b618992044daf576cf08d2d54e9f97667a56c7))))))
(br 105
(br 93 (k 5 9 0x6695a27c7b8e9630f3849723a9a9c293adc708b127d353856a27d8abf) (br 98 (k 7 14 0x7bada6291860a469f29d1a10e931a5115293d4952d575715883dd6cc148d338ecdc2ca9f2a4b12246d2cf2388854c454a14ea548e3b0f08f46d4f27052a9d2b558ca4763622258a3b1b5fc5c56d234c571589651573546829cbf4f53e55b05238e895c8ca3acb314f622c7) (br 88 (k 7 13 0x1c2551948507b48e8e9ead4a6b2aadaca950c7ada9a19695cde4610f9b9cc9ed1493c6d4a234a54ac9443d7d91aa68b9234ed25a69454e4975366625ea5b28c295d516caa522e97d367a59456b1eb70d15a4a98528a86a373d2ef932674d2a5655297b918bfadc748d8bf52e469391b49ea2d7) (k 8 18 0xc74d51ab54b49aa22e72b4d714ab8ab28ea2223511474ae4d4a50a752c7511268a55c5594751114a8ea224d3591731d0f39c43e1a7398e4db2842c34cd39cc21cf4d17e9390d2b54e73a96a229c5bcdcc718f2f25f1739d0f3a8a72de53c5d2f31d0f39cfe23495334e719a73d95715648114ea524a96ada73c4512709af330a58ba5e5a95656a4e49d6e639ce6b8c11350d01257e5a9572f8692f9292f2ad0d61a94496b29aa9ae72b44d54d529ce96a0439d4a23cc7b2a34929ce9695b1111b4bd0f49c5091b4919645ab68d9353b24d115295b1d35d4f3d))))
(br 102
(br 112
(k 6 11 0x2368fa4297a3a46c7f47d218bafd27242a3a2293a2eb71315d8bb4e98a12e98aed330974c57699a74c58e825c894c65a8daec222975da76430f23a87a4214b0f44d6e45d7e65986ed)
(br 134
(k 8 16 0xa139c2fd7a73cb4739365b8b739c81174992765b2912f45ce74d496982b74e49b94a4c25ce761a465f8b709aa5c91ad56f2d196bfab85b97f41274e7055cd4ae4d6ea4d53239c61bd952a193b2d9fc7c9695113597a3e9ba232d5f82b6a8c4d332d63813e61a5e3f2d48c96ad56ebb16a9685594a9d13796aec935f92925abb9782dd87a0cb63e4a51d1519aa5224d2388cb58e1264edb62f3311e7391da18bd3894a0a14bb2cbf294e74d84f8971b4c13fb2c4fc9f4b98252adce709b5b9ce898f84b932609522f48f52a7459499296da54afc44adcc7998a09365ba64a09d42869b4b8e225d1e25d233056ebd0974dc872fcc7a1855cfc793056f1d5d8b713b52c9b5ba245f93e608c15baec9d94c3c126bf30e662fe3e4d45fd45771b)
(br 135
(br 118 (k 7 13 0x9b26446a8c918f64da7c8ea429493aa513616d4b26d2e0e73b26d4ab714a5baa452b14214a14ee52968a352d374ec9b5bb049293b45d235faf49fa4e1d52e0f24ead297097244799693a50a42c14f8c12649525a2da5d6e4fcc1226a0a5c9fa8f255eaec2372d4ec4d5489d4ed7625d6ec7) (br 98 (br 115 (k 2 2 0x182ab) (br 136 (k 7 16 0x13f0d74f50d1f08bcde6224ab4971a2cc57e4fd535d93753c6b2fd8e5108d23a10a46d6d294f6629f131cc802c09254b6d2995f88b90ebf47e462d51e27f372636753c8f48d8e5f13a3483f8ea2ea14ad2049d4f83fa3a92a7c55e056946851a34675bacc4a95aa29b494a3a4744190f6527cb75d4ca9e88de051a4dcab2cc4fd16d2a5) (k 8 15 0x1dd3b13e8547c5f9495b86550502205565f49150533454e4235655067b5d1659ed54236524c899428ab1434a682bb8fc9494813ec148cb35b8c155ca51a4c846933292289f0b642a3444a66fa0c15ba460aa894cca6cb2d145a4a7617f458f8b4c7e4aa517e5b8d64dd76122b313e5bb045195659a949ec8c4f4fe2b976bca5277a48751145112a4f8b322702810c14fd6e5fa34992944c94a4d1129f941a293252b7accaba699d8ada044c4136b6c14cd02ab48c511665fa341035b595291a5825052904d26eb68159912b71339896e44a4699968102c12256e9b28c5953152a463056eab0b71fd3651cec4388f55932938c15baee3f1d))) (br 93 (k 8 15 0x28ebd47d3d04ed157aaa9d42dcb55eb0aaee244d92d3056f6505582a5bd0469ca88a504ba506e2b284b8ee9b1c537167270f27f13691a7c968f2b75ec940fe23a7e860ae9726443a7d36262c3aeb454944bcb56e5152d93c442f44b9fe86388a9a8a47a369727c872653628232cfcab09ba19e42044d4b87944cb440956c15b892cf43ca5a60c7e4f1d10e1dc874f92e12e9fa472d1364ab056e10243cb4c12cd234c49d2664f29) (br 143 (k 7 15 0x13a4faf4a52a4b511a4c93b32c9fcde8626c3fc952dbdafca313e13e973fa8e9b8ae47852a47435ed7eab28a9087916344d965186921d1335cfc634b84f67e31b2cda27e339ac5b1299faad4a2ad824748ecdd6154d292a77b27a92c85121cd2111e25c6d658c64754539a427f3aadc4c556e7) (k 8 18 0xa2a6ebd294a90a950e4a22ebd969438eafca322e9b93707752a46bf9290eab07b549464751153c7123b3750d56c714349c65a6d7a4c90e1668d137599fd27166a54f94623aa521ca34b58256888a8a0f2cb9294a9ba5c875588d445394c52d14a4cc851d133b38ee43911ab9114962f435f84455659a347149d8f3d156509466395260b9c283215e95217a4ca83255554517b2d4857e518a55042957f114848755921444bf2956611a54aad21638ab284a9304c773d1c27cab2953aaeaaa0c248b2d654464a0ce8da5abf304b308d5f84b8aecb444a1558de3b90e5696647a75362ac4cb2cfe13e4392eb331c9993890a8a9fcec9b139246e2246c69093d515259fb2c8989fb2d279bcb56f29)))))
(br 170 (k 0 0 0x0) (br 115 (k 6 12 0x15b24f4d14f5bc8c9395661a371f2748db144ea4631c5a98655b145592e9d8d822d26b7284a331ca94ccc52764f11) (br 139 (k 7 16 0x1354744b9865b85aa252363cb49d27e27eab26d4661c7c2cd46166ab6396ac514b2973594c9c26e5a3a94a26f2d25a52a766613a5acf5358da4e26e9ecb652246a096b3d055966a35b96a618bdcfcb516d575f8bf2d48d639318dcb44dd2b96ccc91c9d8a8fc44ed) (br 136 (k 8 17 0x9eb1d3162cad2318691852a629198ec52ee6f1b13d30cbb9b9314dd2396ccc2569bcb666971432f666a3a361fc9b5da5208326e36bf2b4bb2349588d2ce2648d7e2fe3647aac8db0ca562cfc9993363a525d92917e4daee7f21026aafd6e6ec54a6364b862c6c974a52612f1b18d76113b2b152324cbb4a51b63a429f26627e9b97d2b11a5facc226c79fc8d8a2272d1478991eab13748e5b335dadc31cb35aa46508b557545097284b35dcb5239493a48cc34a58a2be4793a974c4a548e672727ec393a1499fade6e252b72845dad64e4dc5a94327af8ab998bb8d85153b9ba7b1b5fa471f) (k 7 17 0x47431e435146c2ec4d69ac796ca494cbc26ea5d35774c45dc8c24e5a5a8b53f8de4b46f5d8b5c7a9eb79493a92c9c63a7eafa4e8dd1c253374be5a0b746ca494ad64ec51452767ec3860aaca1aba6e2eccb1569f976b71962ac6f5d8bb22c632ae20577531777b2ba92cfd6e979682ee9796ca5252842de52b593a371f14b26d2e45a5209a90a4a81e3fa7d6511d2e5bcb57661a46ed))))))))
(br 99
(br 112 (k 0 0 0x0) (br 135 (br 115 (k 5 8 0x4e959969525aac447ccc8e91a58a22c508d49cc559982cf) (br 137 (k 7 13 0xa9d64c94848c8a74696f2912fa08b196a522c446ca50a4a6eaa2c340695b9235891abcca65a13e5393a58cb68ab53022465a658e64b4a132c915ac941215159f651827529cb156854b3d3a24b1994c742333b94a820b7a98b3aea4729968609532d25a7324459529968c2609a63a4b4914764ac525a4a63ad5) (k 8 18 0xc5354c92222cc4de524ca4494a22c5968912d64a1525894687769aa65c9c768ed9d83bcdc8f2fc48d2aa298aed968955089d659aa1dac51da9e9dc2665b6525b491aaa132d2209748dda6acb43b65b6518b490ee6a96c6a96ea132d1125876a433b17e76cb4a1354cb11a354eea48d550996912a84b51a9d1f48caaa3aab49519f27354968b688b140eeab132bb3565a88bb4be1e4314f28c9da6a84fa4e67b148d354ed96996911846ac8486b04d21da568db2d284cb095314d5968cf2548d354ee316925099691398418be51cec7b1acb324254aecb112260846523456355d348ab28d2719e4fa4455304a996a22c50916297635a9e47a5431a4e20e86b38a1cb4a1ada9e3592747854a32bb2ad7e9d19e589764ec349d923b785590c6bc1a6616e51cb469adbb50f1d))) (br 141 (k 7 19 0x33d3d059977aba9f292c4cf56e5a08d20cab94cb58a928cf51e1a8ec4c234b15651932446a6a8c9933b26aac976589932d86b0c589693062699b9c4b58673c5c4b5212a55a4aa3a4f5292fd1373c44215664b896cf49ed4582216b6234aba388c95693ad491a4f2d58b5ced) (k 8 18 0x42c35454d525254ed13a30dda2da5bd9456987555161b1d09f97f3333e22e746473c5d31192a8935a38b52746096691a6b3747486a8b479484a66ea094552cbb4ac4d5432693b3f96ab4a290a4e9870d4954767859982cf73c4c6789ab3d29899298e95198a66d5056ca65a67a669284ead48d629333163a2a4b17692d484ed61891ca416e6b16c8b2c4bb091a696691982b51425aa76522d45aa8a4e99729a8cb48ca9211a4cd445a94b46ca65a2d66a23622c52a2a389fac53532439d1c96dbc915a9872589859b3c9d28eb14a4276666299e94c452125299c5d1d4f5ce12351652914c42ed232d3b51925276c7422c64aee53136a851b04d50c14b67aa8a8ea71295449dd4d2b9692b20d6ab13b5af27))))
(br 96
(br 135 (br 118 (k 4 8 0x3151f5ba431313e90c9ca514abf) (br 115 (k 5 7 0x14546cb2a832123e2ad8a679394853a8dc745f559408d32d) (br 134 (k 7 15 0x4b45116e8a429425aaf48d4a43f96e275554f54b215810ca4bed207f1450b898cd16cabe94b16f3994a9ea514a9109b5e88d2f56a09ba0af68a19e65ca54b1317ac08692dc4daf68a12e90a3e9ca52a727290a749cb3d4b1d) (k 8 18 0x29490cc5271274e652695195f4511d68ab2945aa8a2a3f2952b140cf1bcfa19e9dc64a1439d4814e81d50e40a76aa1229d4f91a13acf32c8d4a96e2ec8932ccf0a09568a1769d46d2a9b5e850a9d1b14b25d4eab2329394255b2c1199ea4e6b56ca765a763228c94ecb9997a8fa74053554648d4ea36cf528a0a8b3d27a46d5358545ada534928a4ed942ecb7295562fd61155022968b1f0812968a1e93b3b1299da9226d2328c55adcbb33e3f3962c74234938ab89b1410646c9d135958a69948951a48d06f20d3e5f91a09a3e97e41a04ab13340a6e94a4e8d5b99ec58e82de5265c9d6a48413a8da6d2a34c757b2d)))) (k 8 17 0x47c32c51afcb56554a61cec2336552986a0d142dc91b3d4a13352afcbb97a8b1d1352ad4f5291f45d8611a8bb0e8228a9aa7abf45e3b1b28a30e372d176a384769737434bb6788ea5acf9f84de6abd03e927415ea53452d54d13f5156ba089faf4ad9aa532d8f91f27496ca51d8b92d28b4148dda4b4bb08ecdd2e8c88ecd542cf097234c596956ed2ce364d4ed16a7693b2193c4c47cc59aa3a19f355051d90b9c0ea59a7cad2044b66ebd294e751c5690252ca54e2346d081295165192e73a9c619ce368ae7f8f83d154854b445942539465717e25536539b429d16285574b9478b4759ed7))
(br 107 (k 0 0 0x0) (br 135 (br 93 (br 112 (k 6 11 0x12f90a22bd13e9d252c2a9290a2221c6925cb12f49f9fad444a32c505dcca974e89d9895a62c7494a422146517aa4d15655552eed) (br 137 (k 8 16 0x6f679625596e4bca52119248d3f5b93e48d3f58ad494992c50add4cbe95326d6e2dd929189da0c865abd1929484eac48d93ac95a81d4b14b94e9d2042ad6e4f99e7303aa5d271dca74e93e3997c54d6f39a3640956695ec945389b2f4ad2d686c485d5929b27290af5292d6da12ebd4a4b1a88bd244b53f832d924f962b528a3aa4a5a936bd5b8b154c341223ccb45bc84a9568810fa7114ea926d3a1e436c8429d369d5e855a9cb762c7494a3ad514ebbace3e896a8a7d2452e16e4bcb51b16f212eeb396e4bc967eed) (br 142 (k 8 21 0xed314314ed9b96f3b11e8f8d66597e7696f4f24727354293215d4ea538659027529d3a4844ed157a929da0f29d2a52a62a6c18c6f1147b17481264ab29d3a18465c454ea6d7a48cb36287d769aa4b03a9025f8972fd6276a6d3a3145ea54ed26cf22b4c53b5526a9543e8c53b65a6a87725d27354c51428cbb44b52e538f25f9da67a6d3a26d27136ed356425f0753e8a75692a26c9d2a58a769aa730613e98a7687d194953b6426a9a49095233c92ada5398c3aaa52726d3a2329d8692a1132d2a42e9329d6285d564816aa1c464559c49b4e8464d240d14955687512d4c64699112b7628ab1ec49e6e9ea4a977692d4ec771e5aa91) (k 7 12 0x94a4a96b14d509d90a324a5394658a18b29287214653f968cb246a78685152d88b144eca52125a4f96e36c9490896962974e8b646c4950244a745564af6629b3b416b294458a2d459abac52f45a98b499691111654d4596a4225ccf2cd314eaf4598e6b5928264c5949932d495224b5aa2c494a45db27)))) (k 8 17 0x3554ea549c91047a4ea752cf49b1114ed0d4a54a489aa9d19288b141ccc62790d4e6469f81a4bd47d3f9dc348fa1a5ec954a12d5152594a244b450a5b2986a322852d92ac4a73162644c1953792a52a548e4eb714e5b9aa1ab2d2f44fd125398ab789aac4844b9525bc944bd4e11aa79d8de5b92f0d528529229bc94b348d2d9389d1667f2c491a5a59a9e26cb04f27ca391a7e5992116299a3ebea530d1296589d5ea228fc94d552afc294b165a26478cb9989ca963e4f94615647a2447a1ab15b9254ed2144492a768fa72998c92365a88d6cb696e54c8d4e294a75998ae725a6a93ae1)) (k 7 13 0x11f4745e98a12f1f4fe4a8ec4c485195e93a9e8c91ce4a44e3acf1426293613550b3d314fcc914eab04c926912ac8e4d92d465414fa5e26ed2fc4da329d89b99239c4d1d30d9e25d4e5fc349093a9696a629115dd3f0baa1455195355152f5b163317692d4757ee1)))))))))))
(br 118
(br 114
(br 108 (k 3 4 0x2fd3751d23) (br 112 (k 6 12 0x9d4a52d2532f16e948b997c645b93e979871f43d4d172569328cc4c8cac2d713e143bb854a0ca3a79372d25a9892e9312699ac71f25a9aa62a1a8aa15ba471b) (br 101 (k 7 12 0x267294845c8b99d8b999cb44ba4a50d2c4895e90b2497aa625ea9cdd4230e5a187375f8a530e871114a5199225c451a5726095a4b53788c6c63a3649d4b12998cce2f190a196a6e24c7b21c95a3e54e36b751ccf8c8931ed4733cb75f85c96e51afd871515a2fcc957972d5) (br 97 (k 8 18 0x2a50e3049b274a52a6761b65229645ab4c127c9b29443ac4a941c8c28c8127488982121a188cc556a0cb991c4c5754624f3b2aea2a5ab4c4d2313b5493689a467b12926e46a38896ebf12712d94aa71388c641164da0e460add0c9b89a8d7e5bc5426729485829189dc852da1929504a0a53239285163ea7ada9ba42968a2d26473b12db88a5305239dd0e230f3245d86794b435689127e4631c731950a214732ed46d7) (k 8 13 0x2e42bca588a333128a4bd8e67972d702856f1948e6231d0f5c850515968834cca32e61e4c4b98cadd3622a88cc48c9234dc8d6098e9b67c6cd51114ac9db557e09d88a9a92afd1b4d83557e9313b4990e8b5384687b4ad261ec8b4fafcd551828e22929aabf2b491a96c13259f132528aa4249cb94dcc98d85b93e8bb35272e4af8c88bcc49bcec4996eaf8892519f1111a9da2ec1172515298889f28acf8da4b2d11111ac15fd2c9295333e37192765cb262622b2f33d534edaebb)))))
(br 108
(br 115
(k 0 0 0x0)
(br 135 (k 6 11 0x4449b294305724749b63aac4da4a55a1c3049955a2aa9afc29642999435551f4f5258e91d295155c88a91f50e4aab1211c6ae92ca494ae62624a9b2ed9ab70a54d8c1494735f916475272fd5723) (br 95 (k 8 15 0x24610a22b0662a2c449894325091cad399d9772115695a5f151564450e4856391c9c8aa4e4ae4a9088d5db342769ecad150af31889452551594937939114e44ae232f0ea8ab04a391ae41f4a14c54b958cf2ad77131253c945469454554210e5b956cb2a2cca2b652228aa62acd3eaa28a92b3caad6c3e9626694315c8925454518ce4c9964396e5599f55c395b1d467d1525286a7ab7150b7454e25187d21c9b4c9314562292d56fa0de2cb3d5b45432cbb4ad9e5594953e7eada2b55b99312649fa76a2a7a98c44a28ea8aa7b392223994666c96462eb43175394945b8bb1119e55a8e831d) (br 145 (k 7 17 0x2968a939951b2744d946274652050e3bac45294693b0412a8b438a54bae4182cb4ed0e3051b4ecf63b8e62e4a32c52e10c8d498ad0c146a1c5b2a49924d3611ab92c4f210e4bac4a33043eab506c70a3468cd1cc9141a9c444f660849cc44747d4624e361ac5751d1f11d52a4e5c94424662939723bdbd96ab2f45e848a4ac12acbd9891b9d9114bd212464e2ac97b1e3a11d4bb2c932ad72cf) (br 155 (k 6 12 0x12241a764992947d72b72ec98972a9a4ecb1675653d4868253d27c49254ed27486ca456a658aac5597690a5e99a5694a4e24eab8fa368d049b3527245765592124a8da43314ed6ea1) (br 85 (br 170 (k 5 8 0x43d9c21d4dc1aeaa323b5923b3d0915dc8d98a9e51d72494a9c46774b) (br 175 (k 5 9 0x54c5165288a34b127628e95adcbb899115c892b3d3f23ea4c5446f32a58ea9b41) (k 8 19 0xa6a76a99e44e65288a342257b2356e65962a116e1965bcad7151c468829e9464aab428d6e65c754a9c858e268fc9539163928ba9cc742b62651a3b154889fcad310a352a8b1d2731528ad2a73295c88f9eca327ec194344539a396f9dadc49d82a896e3cb2d0e2b42b48d3c90eb728ecb4dd049d911456264557247c9299688a94494ad4754a4e5225cb3c8da728f8a590b0489a8a8ec542b54b4da0e4454cb12366233e26a794928e8726ca3891679625dc4c94ae4609965dc9c21e4a2953f33c47ba9218ac7683871294455a5c8b99c922a391324289a3e88a52ad5c498d1c496268aaed392e49f9754954a446628ac76837d0a5a2a9e899651776b27e8ad1cc794abcd4cbc8b6b1b3d4da0dcc4e64a15a58d0529899311295bc4e2a24f635fd7126293d1d3988889c95154457769))) (k 6 12 0x51a765691e93129494879892521d214a62627f254c63a1cd4ab710ea99214756ecb0948ae9121c8f2956e549136088da448f5d902cf)))))))
(br 102
(br 113
(k 0 0 0x0)
(br 107 (k 6 12 0x45d0f24e95cbca322e87a2ab7097cb53f51a4a28cbb4a56e1729494b2f27c519760be52b78aa1f1312149d2d314b915e5cd0d46929372322e87b6ce7) (br 115 (k 7 15 0x6089f245472316f2b08351899a0d4b5884ba4f234f8a4ac6565bb2c4ca5e619262c69f20d4699855d6f29908c193c4c534cb2aa92d4e7298849546b731caa95ec885253942bd03ed557acb94937918456537158c94cad2189ab31b05ea45969589f4ae271711e284a929290a7481609155b890a4a9cc8d5b519234ed360bda0ab690a8c9b8992345d3b44e370f) (br 112 (k 7 17 0x97cb498a473928b27095cb5395b92d45d5e2649ccb5771b236a3c4c0cb2d4d56e25d3f9c92d2ee370f14923739ad93946c8632d1b21f392f8bca42cca65494e46a584a91e7422894559465254da2a4792670a4bccb17d1e52d5b99611e9728ccba0c6d124b5559891b91c742f4bb2fca3b796e978af535392dd0fa982969a9aadc2956e51996631bc5b9ec2dd763da572f48e37191394fe1edb) (br 135 (br 109 (k 7 14 0x11748c44a7e28d394cd2e25d4ab713d9da8e9492951485315659c929c492145d29bf9294ad17baad630d6325c6328eaec12564fe8e20c6f94a2e4a647252828b81c4854bced17bb95327d296093b9f8af27e471b) (br 97 (k 8 17 0xbf8ad25354752125689564a926e18cabca48735af64a4871d9235dca5c54b648d334d93f4d523456565d9233884da5667252a71428731c4a5422ca86853d87b2ec9b4ac4ad0e5ea532347c942152d91a7e8a8bd234919bd47392764d93950e7e2bcf652521474a1a67254670a4ed4b1b52544eee4ad3b2bc9fd0d4a4e51f10689976af8aadc89a6e9e88f4de821532591a76524b093aaca6f259a895a47259c827537a1a4b496645c475a48b36128295de4a0aa4a08bda2adb398a8692148a91a9a90a528874de4aaba8435aaa5091e5264a9ca0ca59399d9be521429cca40d6871f47b50a7450a3c50d399da9653d43919bc4293a94a3642c1) (br 93 (k 7 15 0x28c8312d94c4c608c14794692aae89a8625c4eb06360c63a97b412f22da6f294756f530949368eade66a5a862aeb78ddac29d822f913102a34b88da664a6269713394b04a18f3155b860a7f1b37d7c5ba7e494b789d1c4a6262a73f0b7418c6974ce72a19214e4aaa6689cfe36287392ae8da9e9cca49ca8689c85833b11b4ed334a5216097756c26d471b4ed334b9494e5834cd434862b17) (k 8 16 0x265293043d9368317751e4a23672a193950e2e2f53ebf136958f637a86c72462c52e5182352e3d94a7322e6094b3327e2f2aa98b2d0e611936b1c7cbd4b88547d1aa35b8c2a7e5e936b74ed23418bba4641cb51f4ed8f1b1464b84a63e4a50a5ea5c328e68d094c7d2e2c85ca371f1acde3c825e528cc6c733ea6c8daeea9936835b8948c65e87d4da86b73d85c9254dade8e09b3156f57495435f8c116e5394b1b9d85fc945fd0e4713)))) (k 7 15 0x2c649854860deca39ca5e5b1b47d17058d7a9d95e4fded9f24453a2ea323637230b997a3e2e4af32c5897257976659b452a4432d2e46a3ea38dc648ca468b83164696c6c616371945d2f330a2a3b2910649a673729a9bd2d2e11aa1a956510a46b1646295374963321))))))
(br 99
(br 112
(k 0 0 0x0)
(br 107 (k 6 13 0x2b6a59ed312958656d2f52d76157112972f91c8455a5691a444ee4e8fa4697cb491891cb5212ed2b88c3c9197655949165292e62315) (br 113 (k 4 6 0x48d394b4296a211f2519f1b96c6491a3315) (br 106 (k 6 12 0x25460afcb10931265b9ac955792252c6c529232b0a54e9234cd2249d2f96a2acb10a43d529fa6649d674c65a5455d4fcc15152b4cc35ac6ada6299cb6b297a2ac3) (br 135 (br 93 (k 5 8 0x20ca9a66a1c74489727b45446e3a88aac888ab1d55f22296c568699896a4242a8b112de76c3) (br 141 (k 7 11 0x7959d3d1539da3a5298c5326653a0caaacea592a92c8ce723a4892d5293b2d91d296221065b8c66b48c91d6d5e50e3e50c8373aac2bcb94756e4746348cf6246b9474de32ec1a3eaf2231d558632adcea3) (br 97 (k 8 17 0x1234cce725627b294b49ec848f9d9214b515919392732139d15b5b0490a2a47c919833b0c19d96c91a2aaf9cab496a2a909ce28e8fade60cec8acce72b7052ced8291a9213b51d0aa2b0457d1a55a94a3c8e429ca7e14b60a7e91c85499a8c128ca54fdce27247cfcad23e47c8e3a2bd494b46f0af5195aab8ad0c9f91f2955f456828e8ab4568e59d3d9185156b50e3f23a5891ad6a5abd4947d2d14b57a5a8fd7d299989aa52859596f51d334552b73c942ac4e2af5e2d96b60e966bd1660cab36890a5b693d860aad4bc997b5c4abc294b1ece7182ab52855e0ca79f9831572152e2a3051539c9f9ce1ac575beee5ace78aa1c8a89be0d6353e7eab2b3299582cb5647a3e87059c9b4eb59470bca7a194627b4558e3eab29ea2ca6462469fd157513d51582918cb5506b4185e9194347d12952429e9624a8ca55a967711) (k 7 19 0xb5ab6bbc9ce71824c946b594e2da96ad851982ab3249596b50d2528cad55916a514a91a2911b18912b447caf9c8af47c3b95e9eade8fce4ad55857b168fa9f43b5a8c21ca32b4991ccaf55c442be72a8c963a29488ac57206f66d1743286578a1a8e5aab52d6b0a38ae53d0c732bd571193c8c17ea5ce4c111d52a4e57c46473b1ce4188f28ab1c7c4963aa7a4eab91888c8e769b1299ca4b33)))) (k 6 12 0xa5c9c0a560c85572b090a9658aae5651c5533098ca51d51a969796208324ec69395eab095498c641a6ca388c6c8fa5622a9ccad1f88b0d3b))))))
(br 96
(br 135
(br 113
(k 0 0 0x0)
(br 109 (k 6 11 0x13354c949534b5295ad5735676a51469dabc19535294d551ac699a46b922258d2b0cebb90f4b48cde0a339445253c8b923c9d469aac3) (br 97 (br 106 (k 4 7 0x13396a6a92a535925a9592d94a7713) (br 115 (k 6 12 0xb0d0d334acb9286b1916a5a6695cd495d4ca1a67472728f95395c4495b2a28ee25ec8c2ad454f6433b) (br 136 (k 7 12 0x51493a43592ce9ba725663e5be4f6b26f472b2b3a7b5324e45525296ea49e962ad2990a7a0b94397a94ddeb32b24e5dca1c9d47a58a595f7169cbd4a4ab51a7a14aab4a643231434dd6d4f68a252ba90247a170a3269f9554b4f6aa0a7aaadb4b21585328b6a7abaa8a91c854b3b) (k 8 15 0x13d5654927689d5d752f25c8a5a096744e934312b49e6a91a76ac90a9ece44deb2566922269fa6749a39476f53f5dd2b9c8a490a8f2859d5553f156a9a6f430a92ed275590313a097729749156a94e6472502ac8f4de8343bcac21f4a54dc9d28d5223eabd05724ac285532dec292aaea38b9a0c4ca0d2e92141a2d2e731516949d3d9d96128f434b496cd56328f4b28ab2a6a52ced2b25b235595f51c44a733b4ac9cc8d1e2469da6aa113b54912854ec84a5ada2ef55ac94690a7a25a8fc4c2434989db444d5348e5b4f1394f66a52aab3bb093348c852bd3d0a719cb750c4c6b226acd24234ab89a731f9294553c5b84f124652754255c4c9e94f89ceeaf29)))) (br 93 (k 7 12 0x2dd211364fa669d957270ab41aa625b3d52c22d5641afd3517f292864cc86764f4bf99abca1943959434b5454d5299d89fb989f5193b99ae429e3654eae2e546a191548457c94629423eca55650c90a5357a39294949f252aba4b473d95351d29122ab1298d9f494a6d6e4d54351494a8ab72824693aa2c849a98aa2aae7713) (br 85 (k 8 19 0x9da948fae527286a9b9ca18b24a5351475350925c0a5a356764949aa4b47336a7ca422d6349c97a0e0c93a7a9a95794e24455354a4ea5ea7c4f94161d0e2b9574b897dfb36c4d7c49c97a59464d52db195761cb7532a73b25ad55786294b26e8b2916194a7e8fa57154d4a9ac32d2429da5aa9d0c3725ea2497454a9a08f646aa69aa53253556e4ed41282baa3f2d054c8676a0d8535454a4c94d573c4c29f5325b4348435a0c8b9aaa35794a0a33555f295c92914ba0ad6a9a775759cd518aa99aa9a9419294b25e52b78989764d8127aa2a4b4b2a451ce51173c6c5c90e5293649d132789293d2bddd1325cbba6b2729e4e6eeb19779d917c3ace93a275b22292a724ee87472eeb39434468e4ba4f8314789a7a9ca962bace4baeeb1a771f3555f23) (k 7 16 0x27cb91423eafc516ae8aa4a5cadc4397a27c4c91e5c9e4a128ab091e5cb9d5e0f646c8c1ed4a89a7d7e0cab0a4b2926a73ae56e172b748d27959aaa3146175211114a4c29ca8d5e13529546b75c81e50699ade7604b90650ca5352b972b7121153295ba8c28e5245b067b1295bd4c4856f3b898af739ab1b))))))
(k 8 18 0x27c9151c8c9c952a4a63334ac91a6657946c311fa5946ab1324f81e622ab2469623eab9ea5e1325593f11245471b0794be362454717292444752452b8dc4c9a892c5e5a9ba4624e21d6749e4648d2e2af2747d574b17493986790aba6727a5dd42a6ab4b48745e4ea34bc4894aa28fa53d5691c4e2ae325a958a3a57134dd864b88a9ce7938c4a52b559cf138db544ec6520cab96a6e9193b52cab12f235792d48cd55cb6c4454a22d332bd86519568f8ab28e3628248a7628b27a391b95aacc3898ab20d231ed3b46ccb4ce2e2ee97aca2acbfa2a9427d569197eaf11a94b0db721))
(br 135
(br 113
(k 0 0 0x0)
(br 93
(br 138 (k 7 15 0x2ae53a8d435148ba6b272dcd71834b69ea2abe9a94729cb74dd6d51527a1896c45436b9432dd75286b1a992735ca7a4f43a5b0c2bc5eb0d1d9ca4a6bccc55b066babe5e90a4f93212ed7ca52b48494de4a135ca9a8b435b97d5854528b4104f956a92fd42b396f2992c4ce1) (br 75 (k 8 22 0xb746d4b385734ec8b9af33236a9c4c2ae8dced45246a6b992d496669394628d7254c834cdc26b8a31ecad2dcd72366bcee27691ae56ca344d6e384a344d564cd134f9273855b28d338bebc465212a689d6e366b92d28c8388a4ba12b68da56709362dd259989dabc9b31ae616eaf385065193b496266be4c44c2de26998a9adc81418a61a762e77133d91f698d889c6d4646c9d56a4a6b8a338623851726b8a38d8d746d565b93952cbf35e76708b73853bb9862ca45053596a3a4ea422f5560fa4dadc5b93a5c91e771b1226bc96264453911b579224d9c2958909c31b89adc237135b9c2570f670c5d077722699913558de122834ad3328c53d458dc4d6f3f1aedb) (br 54 (k 7 13 0x8dc7424239ade8688cecdb07388a86999468dae4243435b9328dc4c6db5c8891e44caeb3a8e9b94e6b88eaaa8cc6d1135e7607357c6d2b2a699ceca2925a9ac2a1a3713276d75b870c44a34dc94adcd7619b73f) (k 8 22 0x113222c3146774dc4735cdb15355986a39799d9b6254899234522685ad93f6b89d090ced3f53e86999b6af16ea393fa1a4b1314550e222ac7525552b90aea3a6e4a56ec310ad71a8b9890ced3fa1a666dabc4e8a354ae49d96ea3c4ca1a6e23d6ec335ca22562ba6e6bb0c6badc4756e6bdac9ca2244eae6bcecdb13336d5e36d755c85b9333b899116bd6f7a46d2b36c99cecb5a7699c748dc4c899579da8e6dcfcd7d79132e53716e2bb0cd71af6b236889af3b36c1ae969333b4ce868894f2e5138dd6f422666dabc8e9b6911b651a66a1a36b944cd71435ad86899a755e76a39b6485af3fc99134cd37266c323699dad472ae88cecdb35c44d2da1946999178d9b62e6226bd6f0a35cb94ed5344c899729dc6cdb2768e9ae518d746e275bbb95b2664ceb73b36c9fa8ea1a4b1314ea3a6e5bb0ca1ae490b5ed27b))))
(br 106 (k 6 11 0x129b5ccc99a2c3c8912a479ac92d24e9d5fcec5fc8c2a676218bf2c54b918feab39c9192a58c6c45af62bb299d9154b44892a3eae4c925aa3a8a9aca5564b496ca6b2266459274a557154b63313) (br 112 (k 6 12 0x11fa9b06908a5a6f8365c7f419464b496cfd871116755ea69babe28d6e8ba7f1b11b485274b6b64b54a9fa67432764b93b36e7f39) (br 109 (k 5 10 0x4ec3dd6d3f48c4452546ec646d2599a469724651aacd7222bf) (br 97 (k 8 16 0x4851552c8b1ceab0e78a93a9495639a4e39c454a5898e791dac91a66a18974b2529ba4e73a2d0b2516b5ee4a5591550e975704e3db2615673a8e7e24e73a8cab91873a8d1599ce44fd1548e4a495391ee668f4ec919239caae1213da9645c8e86117434e48fa72aba874b8a94aad13f476866047352e4a4ed339caee1cc83194e7529374a55344ca2a6e949cf4b8aadc55a8e7388ccfe7628a39e7f4364ed64ecab17ec627f3ba98e74ee964fc854b4a917c4fe767b25b53c28a2cfeee0f73b22c6513b90a5aa12ace7528872f4bf10e47946ab52e2a49c23d2728d5651676a5d1c2f4aba3efce710ea5a525ea76a72ce55c7e4711) (br 85 (k 8 19 0x51d675151749cd70eeb390e8ba3e6b8a7d1cb95b4571625cc5c9759c5f8aeb392f1d4ecd73dc4459cd7087834f51f88a3c2e6229911747c9751e8a9da4e12f1d49d3210f1d50d1f69c8ed1d6745cadc9d473925a5194728e8ba8c8fa2a3a6bc94519ce16e3d92a731325bd0c8b8775b9cea320d121077715c41add674de7e1ac9528d4a2654b2544c91e6306b5b8f64a9cd2e53d2529eb1a77170bc5769c47a5d672cf8391c6c43a4e739ae4b490a5a35d52491438aa7e5d316475538f9ae2421aa9490c553fa1d856e39cd723a73add3224e739aea31ec52862a9f694ba7e54ce74a62ab79289769c2bb2e3d91f52b269f95f54eb6b759ca339e3713) (k 8 20 0x833d93320d6e4f9cf690b1318f64f9cf5b1ce53a672322a908e7a184f9cf5b47cb627ce73585ed15292e51d39cd73d8b923d2939d164d8e7486fe60d5b5544e98352cd7a2a434347ed64552123c9d39c992e4c52fec25683393ea1a2f4549cbf39e721ec23c9d2f4c5a29e44ca84bf39d1d35e4a1174a56e409328923f3f27ca522e53c8c2253f4756e91a849191252b9e3617e73ce48b9cf1b35e66a324673929494b95b8cb8975ad53adadc9f39e3639c8a9ce6ba424b4e7486b618c7b35a9645d0cad0b7358bf2dce735cf6459372513f2956eb394e73c6d4713))))))))
(k 8 18 0x25b195ac7b4bd3b2624b63a9389528ce65cc5c50e5225e8298a3288a9a464a996841a66a9a5c4e91a56b3d3f26294a5a8527a5695494a728ea5a98ac265a2844642b98f212f1135d14ea1b48d2f4ad07922e47a8cb14b92d4a51167a7e850ada2954bb92167a7e75ba91754c96a3a94ddc90a9697a7a89b3c9792f67d3494cfc1335732e42a2cc66a4b5394845b95a4c90a124992ad464b52f2351d3ca5d3f62b84969c638c9d9c7192ad5e2ad72db122a28c39692744d17559254bd2730e324a416f37516928ca521e4915ccac28d864ad9ea3a5f2745c5c9292e65693a2f4b1472b6869790a4a56f136b95270c54bf)))))))
(br 117
(br 115
(br 106 (k 5 8 0x2f487b144998a8facc5995264a7c4d5825e95962a9c485314b58a53abc4cd7acb) (br 109 (k 6 9 0x11f48c5f88d50ca94c8bf4f50b2f34c908b93263e69a464cc94b7a725393e2cca72acb91a6bd14b398f8625515e8bd40c7e5ea3) (br 105 (k 5 9 0x1378da9e65c54b3246a71126094f130b364a5212f4ec9f519fcc15ea1b1f) (br 134 (k 7 12 0xcf05ac9d0f45d9e4994e2ccbf33c910a524e3aaca822266b398fa2aa31695e93548c5f99a42933475394d4d53d23d5b2158a14e5fcd45fcee3e2f4818ac6c5d5728e9522a53526b3d59487d6c5a93a54d454e475352864da6b230975e93a5c96b271725acad9e1475e52393936bd5062acb) (br 138 (k 8 16 0x7f0bf64b1491a6d2713aa91922f4c930c924bc8fa6ac223d6d2fd27192c52acc32e8bf2acc3338bd474c938c6c5485496a61b2481296368509f5ed7e61844c635797e559875f192a91215f99f2797a644dd274f63aa983fafcc39da46948879fc6317e5455e5a93a44a6ca7a27272a65e46d2744c9f24ccf29e9aa314e13a59af4c713ab516a64afe4e1363fb26da25444ad49da88619d49f1315f96629cb33792691a649e86d3fa3ac954b2c948a6b25494a6a2277120a51e69a94a6eda27b4153459b264f25) (br 139 (k 4 7 0x256cf23e539823066662a4313) (br 137 (k 8 18 0x4748d2f459d2b8ea42928548facb2acb349ccc4e885ad92532e8e998a919659a74865e4548af5ed4954d3b4313ab32689d1f59d2ccae15e893084eaccbd1364eabcc7358ab17a9d3a8a332d25224fe1f45798e6b28492acd27292a22e51a474af89cab31da8d1ece546f24d952234a9508cb1529928cc159a9c51a8a9ea721531d60a369288ea4f3948d47273292152f1454b686a892d93c94929931b0a98ea4a93b06e20acc752d60a375157ca9b391b496431f0205bf4297aaf2fd492ae5290982c5) (k 8 16 0x236bd097ae4a32acb34699d3057a40cd446c942a6b244af31d055c6d255866a2a55f4d63aa09351c47f236a9a3ab654d4151ea2a7146156c1264a30bd0ed464c94a5c9569b1de86135485464eaf426546c30954d93eb9071519224e8ee3d8714bad59632c99304173679aa6250c955b5385396acb1439aa7292b057956c9995b3c51966919352a4b348d820ee67a8cadace8616660c74c951d3548e4a4d547326371f2568d93529582c5))))))))
(br 113
(br 111 (k 7 15 0x92c7425e9167aca9a89321c5e98f2f12e4c9464d9834ed5e63b3c93aae3b1f19e558ea5d91d93c64a399e51e3e99c349f17658531495378e8998f85e92655932871e61a8a892a6f1d4665e18e9f51d399ec8c19d4729d3e43852d2fa3c7437aa70d48d7b2b) (br 103 (k 7 17 0xa6a4ac12bc8e93595a3eb512595b142d59619692c7d462bccb324ab31cbd2d4c50ce238c5438819bcae5e4952f93c553922a08ea2d2b9b8ce3ba4f1597ab31b51c6091b535392a293cbe3a18297af65a25693cbe2a13a9690a8fa8c6b24e96cbe4b17060a34c52a24ad8a4da331712e5655f25e56305068ea73270e265a4b1f5192519692c7d330bd51ab3274391f32e7b0d) (br 99 (k 6 13 0x1252ccc124a899134d65ea511d4cc5432d2548d3e4c9869392f21c9927c97a872349e2a4744de2a93cbd258b89b14a8ad452789ab44665e89ad44355ac5) (k 8 20 0x6490a47ce4c326419d1f51a27251463c9664c9871b27626acb86a4a32d158d8cb4551b496268c8b50a3274fe46936ad4542be9d9fc8d5192a4d9a71b4962e0a55e9269d85ad463e96c5d2508755d17a8937151971922a52cd65e9f2464f58610d43b051b4948ca4a950989bd7a4991ea324b138b895365134f69e24a8d0a32553d36513378c3a7c9cd3a38aba4e65c4d672553d4d4d39f82f62e91a6b5944d3d30e6ea71368c8992f49ca1ebe558cb4951546d199d8314cb438cf154948cc8c5053b52d358ac7c545358f93595a331d2331b18a27b5131519438ee466af13978979971526b574349729e9ea387744d574354729e7e14a18f48ea24d98b2f5ec55199b9a66c986af))))
(br 109
(br 111 (k 5 9 0xc94353515e96c754112f5793e5492f5d94e5f96713) (br 103 (k 7 15 0x18264a354d2bd2d0c4a331f1a5594a49ba4b2b60a362bd471d08fa953247d1e2bcbb5184c8f6af2ecfa25a3eadaa542c54d9176529235358228c13351227124ae72c19aa3b0d21ea6a1a6c895294539369ba3e6cd0d4626c41936a39782366b1f4351d608a72347f2fe36bd) (br 95 (k 6 13 0x97d5d734ec3c99a5e96c7c8fa9a929b28dc74152994d53a9e9418da3a44e9a23f2f2564b1504ec7d3914ac19aa3b0d34c5453526e5e54636699b2bd) (br 135 (k 6 15 0x15126eaeb9a3e6ca748d182919364948f90a9d8fe57ae5594e66b0d2544ad2f92ab494a32cd25e668c15ad2f9aaf42ae9d4f4ad5953b2f65f15) (br 151 (k 7 16 0x9328cab44c4da6a7713654d5d4711550d192a447898c3a266750c54a6acdd1cd625a92c7c595554911d4563e4554589d0d190a38fcd4ee1471f56c26a92a3b1f91d5c5e93a50d5b374dabc22695d9c89956cda9747579fc33923118933b9462948ea744d952ad57a3c5e93619a868992661a5cd9) (k 8 22 0xc127cab28c27c8d34d3655c7b46c46eae9f34cd6b395c9a9528d97c94a823063a2be69d5d3946d3e23a0fa6eee55d255051d46ece6722624d665dd5f4dcdc236bd2755e6f03193a44a8ca0a3aad24694a66864a6722b4aa608a3494c11ac559a86f66c4eab28ea83774da3269869c9469d5d394f8d34a636770d344e8e0573b936a31ec99306869c9298d892cd541476ce7f23a9d9329aa52928ad9c8a3176630c651cd5190de494a61ecc6499ad132cd5e8721a6693526ca934e4a569299ca3614b1d43492a369d2b2a09192a63aad34d5e8f3642f4cd24a322cc9aae4cd9285ecd5299c9592e4cd2f53956a36a7))))))
(br 106
(br 139
(k 8 19 0x58d768354c5593e6f95e266bb2a24ce6aaf9bf151251c495578be47afeaf9bec51574ad3b59ac66f97399c7d0f671763d91e4f9be638a712d4672a871044b5354650e5d1e566654e6454bb418969be9ab25612a2628f2a29bf792d652a6b1930859ac65eaed1f166c546947166b9ac715b4a665047f27d5f4fd3b4dd33464dfa9d2c192b9a36b354cfe14d988aa52a74a2ab48d549696a4a94a5553266a1bc5dca42455e42a3ec929a56aa58a0de9ab14bb8c8bb6fc846297622aaf224a8a329aaed06558ada92bfaeca8a32ab9988727cab4cea626a35d6d3b4acadacac51529ac548accd2961cbc3e8bb29c48913656282f9432d49452977459495f5b4c52db2915262c968e177192a6664cdbf13)
(br 148 (br 137 (k 6 10 0x1528ca4e87a7c4f9925da1eab1761929f55d7ca6a5a32ec557ebb2f08d55d731fd49b68a2a347f216be2158a55e8747) (br 151 (k 7 13 0x5552b25715125554c3a8255b471fa893b5951f62abf5d13b47d1992a346093e255563147f20d1950d5e6591f5dcb432cbb4388318c9331c9f30eafb0ccb2ecd650c9f4d0fe126af2ac972858a25cc32ee8630ccb43e4ebd) (br 144 (k 7 15 0xc71fcaf4fc32c93578935d8931266951567470a159829545a3a7e9320cb34cd539a95231e4e9f13362af653d5b4ce6a938a4d1e863249318cb350ebe17ab9acb555e4a698f49a9aacaaacaae95d9a91a14750a4469564a517e9a17e5a5352d1a4a1e749ad14ab4389a90f9d5544d26ec51288d27e7749c87a1c664cc96a934749d0f358b2a5aa720d4932c9ec3) (k 8 17 0xbb5555327c32d924fc9d4728aaaa5b1f0a9a766aaea8b0f15e318de4cd3e17a3ea7c5798e8faac6617aab27ca717a96aca4fabccb4394715f3b28649aaf764d5472e631ac6a1d7c316b353d68bb2bcc708f2bc879a98eab27d772e6b1a875f51f3e12e8da4a8d2b248a4a9d2b2b6a8abd28f2dc885d99657b9ad6a74c6b5abd1759aaa36d26b652ab5d2bea3cb525c1a54618bb294939d91f5368e18e5d95f3b15f474a93c2f66ab2aba2ee5a2f493a8eb1a668dd555d28e5dcb6b25d24e87a8e8f89318e27d7657ced5315e5dd1d2a6b)))) (br 157 (k 7 13 0x11f18e6595e6f93e2a6b5aba6fc549f9bf330df8aa5b472628c9bf1f43d9c62846ccd5b43d76465278fd645a62aa8a665a52537d2da3d2c31632988c5928a9aba95a4c53197630976290f8ca4ec31674c6328321eb1a57438a896a2b19233275466654541465314963f2f) (br 160 (k 7 15 0x1674ad25a393eaf986496a622a8faad713070647eea8725a929be791bf591691f71abe854ea46fd66aa51d7d92c844566a1635797a96c568650e4e26aaec552da89495752d50d51a3927546662274f59489214bca4aaccb4bd6293350e3f2f) (br 163 (k 7 14 0xa98aa5687a3f510af4995699a2643d2561b148aa924565a98d0c469be25aa69dc4b7528d22a46d4cdf648439bf6729a6f9154c9532124a90d2f1207d5365e4eaeaa5aa31537c73d3fc0a632146ed22669692a8da3f674be9335) (k 8 16 0x149598c649c7d1516643e860c29391b6723e8d93393ad35952c6496949eab2143ed6ab1929590f4862a2ad8b5310e496668a89fa86bb18a64977334550f90b0c9aac6193512b73592a8652c594d632233512f4cb87a262f4a12d493a869aa64891e454d4332cfe938e296b241c6a2a1de44e9214955aa693596c642e95a4997d5349d65aa62a1964391e6389755a4c5e9967f24e891422d90e4b9565e8bd65a7496996a497abb998ad2a41ae261f52d0d6873190f25d3756d86175654b526af04bb0d1324d5e96aec48a5656976c711311a2aab099c845944d31acad234af58a11a3ba4c9f08d4b526c7126cb0614d55e65e8cab14949e0c558932ad8e65ccc5c55637d0e3f2f))))))
(br 100
(br 105 (k 7 14 0x16f60d4724c56a5a3e97b1f0919e94aa6a5a8a8a9cbd7b290bd8fc741971d8f83ba8e94c7d269f096b165e9aa3a49889b1444d8b1f5551d5689753d374c62a43a9a47d134f9155351d1669f8dc5c8aa7a1178a9d55ac7) (br 111 (k 8 16 0xb5a86999731f065dc49f535535067a26ab8c7c8323e4fcae5e90c8c9785466b5926e92cbca8d2cbf2b25fcfc9da5e49557678f8a32fd2f4844bea2bcc553310e91a5f1f95c74499563072f565213024769652ee655887b392d4ba8c25cab52d4652d9bb1ae65311abb8ae495598e98c5d91d5fcb923d5635ccd238f88aa8f3b4b4b3a969089b97c7e6e17a2be2a2734154d8a8fa8c99e4462dd45da3e62d2c62a3ea9cbe57170a1aec5c6f2a1c5421d3757976c515e63892a4c9d31515b8c7e46455334f849abd1f2a695aecc727c2ec9d49493a8a668fc765e2aea4a5aadd9d8b5e4a89364b95357b14a28c55de5a909258ec7c5492e4293a3a96a62cce2f13) (br 139 (k 6 9 0x15b154d656475539b9872f23b1b10a2af2b4dd3a8e88aabc851674756859d3a94a3aaf33ee65f5471534bd3695a769325) (br 142 (k 7 16 0x269323fa55354f414644b2d9eb508d26d616245d6593d47a364ca748dca45d41aa659627ca92ad2a30e5e32d2f5e9895ac5432e2aad2525d99e3482a52712e8db3a7ecf07b67a7a9d4a4ad65c9491a6a5153f4d445b0a9fa948f2d6721fc48cab51a74952345d99eb523e4a08b26caf6798c5317a4ea8c51a7cb30975a95e5ec8d962767f4fd5b1f2524fe3e196979369d8a8bf2bc37b2d7713) (k 8 18 0x4d8caa35ea8a28d8b3112b4dd464cc548ad4c4295ea48b514d972511f11e65aec2a59695b3c2751e4b99e468e28d8c342b146298667ada46a944bcab30d8aad92856cf57a28d2b47cbb12550e3e9d29492a36c50cb6798a8f9328daf66a19e5d98b3590943056e24992eccba1c4d3d4ac95a7b2f0a5654b94eadac684bd5e559867514a55986c5568bdadb719ec962b2324e9ca5e8d88f96698aeabd0b38f95330e571b322b6ce66a23f354be8a52889a6e515519ca8d351134c67aa3c6d8a11f52a744bd968d1233d25e51a3e468988aa9d2350ac592893a8e61cc5132272f2625988562c962b29)))))
(br 103
(br 108 (k 6 12 0x5657e3a956232cb2fa49a47251a445952a35a865946b546c7428c855a972a512b4be3abd0cb14365ad45ace5258e97b0d) (br 111 (k 8 19 0xa327cbb2b2a1a1c3aa2a5d98b21282968a92e66b3d869378e93b514991469bc7633231195c5350549d5392f4694d4bca6a3aaa2994a8952e92350d4735d645655e539525598e7914e65951ae8b52acbd9fd2c15e4fbd8c645a8c52cc639a67678ec7c8aa32a78b90d24d56717f2231f464e5679ba4b1d23b198fa4f2f26e04e57a57a0cbb23d47371ae1a2144bd76495499caaaa3cd424d471aca3b1ae6a5a671d126578be51af63f17) (br 134 (br 139 (k 7 15 0x469724ad7b1b0d1a0e564da3e2d4c553a6e47527514992ea60aa48faeb6992852d444d14a895e452b16722fea753d3723c9b8d83395e96c951b24a9ca0c419769b083b3a9ea713653c7f3e194a52d4c5494bc98b3946f2226ca72d24c9532511e4d94eb1af2a3a3f391371bc18a74dc8f26c6294a4cce6b2a3) (br 142 (k 8 16 0x4cd1d5911965a36650992251b1e4a3c48cb46eb24ce3335132265462c953251394f4a95666a14e9ecd465a37591e5212a861a8ca72a52146cc7328bb29ca316469146a91473992a340a92654d5f94d43a75969c8a921c894e64a7527a228aa328ea17e3c946994e9f427492aa4a35f8a35798e146a6c64692a451ce45494d8ca72bf60a9446449144891a582658cb14765ce4c19e843b2eb20be592a48911a4f5528c8c2449a441a95460de4f90ea9464890a92849d6591e75146a55fad43c811275321e4999c93913a998d9594d4519615f9429c9643e942491a42766aa284d2ec9d2a92322a65965444d275394f582bd) (k 8 19 0x56467099878cea72dabf9c4a091ab2a4e8319141a3e2654f472ed370534c8d20bba2af45957257953350972649b5e9425c95e54a14b2a6a3cae28ca76b25a887a5a8517b351595ed1515152b5519414d4b1ae293a8f4d14d2a6868cdfc4f9776b0d254d867a2154545446d044da4ea1a2abd90b2c28e9a409322d48d13a992a4b94666a0d254972252642a547ada08995e57a2f4f25048ccd4bd9eb0465a9e9b93e565214f57f5ce1f1b1410a551cd51228ca51d5525c84ea8d32264a94d72325))) (br 142 (k 8 18 0x1196593560a365d0c1548a131260a6acb8c8f275131658ee57a645f8b3a7e94d1c112bf264a3c4a333548d96465292655e4a51950c942fd9660c7c8f8ac8722291b19225296088fd65792a6c2236721a450a8e4a2fe5e50d2328c1a51a9a95331263371529ba724ea5325143ac9439aae651c659614698b2cbf4de36b50658e29554a5247c9acdd324d65e4bd295ac544392a4ed7e9c89b9784a582a11c4af92a365184ca53254e4b51169fa4622d46c18fa944e52f50e8e46c964e4991fcde2726f4d8999184aa64799a82d53529547392864ca529ca46cb3063ebd) (k 8 20 0x46c8d1711f46a332911a2366210a8d978af8ca2e122a2c7c7d4c45663e8d948495196598242cbd173acd410a2148e57a868fa748f9428d26a8da535d92a942364a9ea4248d2f9a84e8ba46c95394be5252830d4794a473d5755511a8fcd4a58d850a768fa7a8d27ab69753515e8fa9546c50b2a4f2351d414eca1a36524a4a7465b2e95a6f5160c50d37acad2a4d95474f65f350b1b2d2b4de6b5523697c5e6257d272aa32d1b98a7a4c66f359482e66b3127b29a2846e6aa30cb9a9358dd8c9ec8d438f89ea6ea2ca52f2528da733162af4958294995ea469acac5ca57432ba95cdd3d137948af9aa7b1997850f3aaea7a5acd42eaf44de6b2b46495c8ca5a6eb5a5e8cca59645cae97ec6afa42ada65ca5414f64b15)))))
(br 139 (br 94 (k 8 20 0x9ccad1b4de52a3cd49795ac54749bc548faa25d9416251f1258a134bb4cc0d4659a94b514c9154cca8aec51d51ac892c52f23aa4e556a22ab51515761fd452aca0c7cbaa62528935162a6739568a709b3354e991355d9e44cd4e8f9773943c534fe2aa6a4d91326d76af6083893715097acb1533266cd8dc3447d2b5450d4d58aa393594a2a1ac7749886a5f1f4b51d4555a21b1f51c9321a8eab6aea68a3b1493438b34dd4d4750d8d9824548fa4d3ed3034972ab1dc4ba8c49a46bb242a58bb46a3ab38f90652cbb16751976475671f9b834a929c8a6bb1471f25caf22a99a7c51a665f18aa593eb3ace562bc2c8d2a4932adaec9d13a4f8554b49d5dccc3c8bb249392c8d2c589b7cd9) (k 7 16 0x8dd25572859b2954428e5251d652853b66a74bb0a94294257946979298db144952ba0ab2ad092a9e8e94c742b64b152e69d8bb283153164a4ce7214f674385da2a62c9456d84c14e5464e6b231453ce59a25aa7276cd8dc3421e6e97b4c43c8725e4a8ea5ed9)) (br 97 (k 8 18 0x1828da7d4719a9084fa7ecba38bd9ec744f63a96cd429d2530646c72bc49d196591e9fa360cba39472753851a74bd9eafc293414d43159b2992a2a4957386829cbb5ecf49ed4486d1d152829ac968617ac50cd92ca5159585ecf49ac948924b2945596555352728d8a94e5970d4dc274a5578bf28d972513a568ad19a56a5f194e48965a760ad8ca4a9d2247d578795ecf4276322764a32d374ed1a5297b290bd538a79b8af47aec908bd9a95256c563b0f065c3e3a9789928c92c3d394bc7d2f57ed9035a67239797ed3) (k 8 19 0x2b45dce426d763fa649d2bb2907f0e33529d462cd3b48d8256855a9e8607f2754659a7d2365c7c265299daa697cdc2db434dd1b32e8ead9399e8794e84ca7655ce454672ad15a4b8669469f4c89aa7d3b9ca1ecb05ad444d4f672c18f8cb0cb4fa46a72ac658ea4ec3e4e15651a9c0fe99658f2519569d5fc34132cb305398f83faf6afc7c29eb291cf429d5a609967504c6a2b6d1e73891977928e91a6455ca52f15691936af9962f24cc8caba197797aec2c9823c9329d87c4c4c49893aaacbd3294c5450c9c947ac8d2ab0951e4a3aca972309759f22da93959e6f2f2733b8f8aeace28b7115f3f91c7d33099bcb5234b13158992f25e514b591de46995b7c9797ed92520be55d969f8f97ed3)))))))))
(br 115
(br 114
(br 112
(k 6 12 0x9792ea32644991645d293d9635cc41d4d432629307b5fa5f235b891a2e94afd2f5193a12e852dcbf12eb92744caa437a5ea361c6c2cd462fd472663713)
(br 137
(br 96 (k 4 9 0x5267a3e99b3556481264a18cd9aa4e5498b11) (br 101 (k 7 22 0x99444514d4de1fda59f63d7f57c4b9fd0f2fc4b94e5f97c6d21e5f9ec368fec789e3d935446be2fa9e2d4a71b57f4d25a9a927566225a43d255279094f2fe72a52522a5276494b1515d21539245155184450232a5c9d2948714abf28d6a22aa361b3c92aa69ca4ea6a22274a59a90d54b3e44535bf94f63c9eb7894a8e8d16a429224e98c5567a1eb3) (br 141 (k 6 16 0x26a1fd7b55d3343d524553a5884cc454a5cb0c152c32c4b52f8fe37a1e9b27c2531f1bd0f61915295625c96aa30519374d3d8a34e52152a2abf22a45546c7) (k 8 17 0x4a46193e67cec4b5179da9212f35908c9b4ab79537b6ad8b1223d92eab9533b94886b254d19252cd44b50d9dca672a30b0ce5499aa9a2cc9b27645a8e52485394a5353885996b29585453d84d91b595345f46523686afca5274cc9429cb61d83694b5719c990e4a74d8c329cb53589960ca7398af33c2749925d5e5f94e52b0cf619e7b10a338f656eae6394e9b41894a1aa9294298ce4ca6d1624e4d9522a5336b099a59374319c649864694a5396a549ed262bca926c8b09ead863d2d5b22cca53a157f287570d645a6a628fc4297454836dc55b4299c469321329d22cb5a2ac227652869ed6614d5754525ef6549ec4e93940a1b5b12ea296d9c94eaba6c54a2d4711))))
(br 89 (k 8 15 0x4bd96a5937435cd6356d5325a8fa6292ccc928cf9acac9a982287415b4b723535928c190a632324a98ab6a98258a2a74c74a58743978a1d152954e4e8f95d2a51f28698a3e2353549e4a53d2c93a6292ace8fa2c92dacaf897d2d3949d1a27552cb12733d5f4ed6e661f462952264a3a2a74a28be41a3c47cbe41ab7530a5a349d5369241a4b2991c4416e54d349d948a4ada54a4eadd4c9d24a93ca6462752961836c9cc74ad0f65c544a55193827a7e67c9e868785498aa1cbc536821a4a714e5229b4f97adc5490f4bd6e93b2e5615b32e8654cbd3947d870d) (br 101 (br 138 (k 6 13 0x87aa4b749c949933b13a63d6c548fe5ba2e93d4c29511549294bd314455b127675bada274a593c6c648144c954932b794936538b75298e6093b2b) (k 8 17 0x12909fa5b4354d3b4c4cf94cbc49ac6bda8667d770a73fd8c87bf8a54794321e5e67cac9caa24c4cf94c9c5365aa0a6a29425b5157d4b5920454a4ec9505359889330c5fa8a6396a5cd0ca1d4ca199eb3a633325e67cae53170a8a4f43a09434d52b94a63251294d686b5aa664d279993f504cf4c4a586c849da9a4bd4d98a4223c5f57d2f2fc516bea1a4e5566b314862ea4c6c2bb314b52124299ac89b29cb72e4539825ba647512b9095196a62a5a0860a9446aa2a931c54ade6a2a48d161a8a92a0cb5352630d64c3c4bd264bd862ba9ca8ccd2fd2714ac1117b494687aa490a1e97a6e5064eb52de862972f48498a430f29727b1887a5e93d0eb64dc93a6ea0d0ea63055d29ca52d5271295371629b294dc9d1c93156d3729aa6661525196a9714e890a928cb5c19355389f31155236da2dd272794ea516a52b063711)) (br 97 (k 8 14 0x13b26cada969dc9492a6451cbc53b048fa6e2bd8a4a5521ad370f64e94a67afc294b73d8d6830bf8b8c70e5418fa6e860c5359163dafc62c7c28caf3d917370a99b8874e87b55e529b91c444c52153ade15251cc5215f8bf5fe869794329d3718a1f66aa1c7ca19bd8f14e4863f6f0c51469a8b93194afc9bcbe231b25e9296e6084dd6c3ea63372231f8d862a4abf18b3747e4715051cdd1f97853c7d6e252a345c41cbcadad611b1f4dc4420e5eb7a185bd0e9627697a9b3917e98a5f11486370d23646e3e4da9e13a5894a549729b2be8613635860cd44cc463665cb911e76a7d0ca722d070f) (k 8 19 0x98a528564d6f304972a433c87294b12d53638ada469524a4735bc44478ee8fc3c5bc545b8b729cc613f0f4548bafe4616a4897260a9c1bd3653adc86a22bf518bf1af5fa8c23e8a94e634dadce62fcb718c5b9cc4450d45c6b5f89b12c7353a8c51888a2ea35fc8cf631cad89da43174450d4dafc8f32e2391e07b8ba6d7e63d0c63947374184ca0c0eb111b57e4ca1f2309126d4e6397ea345c6c2fc2531143493a97175f9324556e4d51753a6e36931118d91b64e2f334ad51))))))
(br 112
(k 0 0 0x0)
(br 105
(br 109
(k 5 11 0x57a194f23454287354a489ce64696a428a8bd8fadca3a9e32451af5298f91f50e6725)
(br 138
(k 8 17 0x10d4e44f5398f8b8c6d539ba4a9993920e5e4e49f91892b364f111712cd4abda921fca724d232ce9ec453e044926675a8ca96942a5176724bc86c4cb349c9ec45064f4cd28e4f94232afa9c887aaa94eb4d1111d59a254babe889d9e9a96a1b290894f8b54cc759c88326cb33043aa4aa49334a9068fa3841a274723f392b85b4cc6d28cc24e4bead2b89d4833581e68e51a5f372369796e27cf651c4ccb07519e8e26d334fc7cfebd10e44d1f46d2a236b54094223ccb5288f2dd11102429523c9474bd714a52a516971b12a1b4bd6dcaf4ce5f2327b271675ec5da697a9e8cb86c4cea444554daa792f8fa4e0da951e47b4d5f44bcdb6d12f2a34d8da4f3d4b42949cad65e94c352651d1120c2853635d6c5bab651a9c5b9469c8b398663d7c51edda1104574ce5e46d394bd53a3a231f10acb21cfec9)
(br 83 (k 8 18 0x12212ea5a22b799657acd924fca459e724f8cb64ccc9796f47046cd4a5aa9924d5592ac9cd3454d7f27d92aacec64cbe7a4d52f6b8a111e60e2d5529ab69822bd7712f4625d935df165dcd64dd9c60dfc1d4c9b38ee4fc4c60d6c6092ed7a386492367226ad9ae890d7b38ee971924193f3194c6cadad298a8e999312633d1024694a59a5e9ccce6a4d5476495b32d6315733889af0f3069d937a68468964fd344d93e25a1f1116e53d3747b268e4e4246ce9ba3c5f23651abc65d3c99a7e532313d635825555f0a93aabb4714a3aa673927e9a14a40a7eb22361fd6f4725e51d8d554e49f948304715591a6696e599d4335823891e5996e9f8882d8d69c8a525e3688a3c59911574da4b92aa30b7abe1b8ff4d3690f91966b7648ab56c4bc6daf1f) (br 73 (k 7 14 0x46c15e7b4c6369b2628f2be93b2c65916ada974f2b68dcbca6cdc48622a384fb2e6a59c64cdccb8d91b97cccd73061929ca3c9f26eaf19657d3e522429bab6a7ca68f23054d21a3a34ce2dcc14f890947294884a52fa6a464badcc13a9394bd1b408a688e4dd1d23528a9ae21726b26cea258b3472babaa67392b64da7e221725096a5b9ac8f06d4a97c4a8ae9b649af1f) (br 164 (k 0 0 0x0) (br 143 (br 58 (k 6 12 0xbd254a12dc9f16e4fa5c1926d215112ea4225e8f1c4852792aa5222a6911b4aaa50b04d717a57e9a429825353d889ae2dc549ecc13342a2450f35f42534853045bc44d7c59113048536a6689) (br 53 (k 6 12 0x105339c99d551534daee6193129497c588299b24911930f35c535292f4ceaa8bd295222e31148e1e255ae89) (br 48 (k 5 10 0xeeb72e4518ce238ee2f96ebd222c135c9988d2f533338cd304bd2cd334f8bd4461e489ae89) (k 8 20 0x1391cccd35c8898246d25306d213e9cabf6719d53a689557521989af3d14b8da869c88d266c99794d5a531a39af510c92449f35d2e1b553a69536157198ca423481294bd554ce2accd2ccc12f53e5657d59511878bd295226ba4617a9f43c5ea44d7d089f57c305477158cb8ac65943c9135f1626c60a230f35c913692f4454d484d799a24234f6988648ce48a3cb728d4a444d76088d204afa9460af45ac444453e878a548e844fa1e48e2c4461e489b45ea22a6cccd7448e44fa52489ae4a4c935c8243cc935cda484d7998a33046d35d334490c388971b4ee238be294a3146bd1b5366b88d2045ac44a52f4304c74f9228788e4de2cd74cc6d44934ad98252a6291a6623cb333844975211047928d2213ca348c9e99b111565b94a4d946bd87879648b32adae57)))) (k 6 12 0xa1a729dadc5bb2d1105e23ace2f8ee479966bc6c98a7aa6a1a90a372f0972051b4f92210a88d6c9ba5b4d11a5eace722151124a8890b352d3714868f1314fa3ac6488af9c93f23)))))))
(br 109
(k 0 0 0x0)
(br 102
(br 107
(k 5 10 0x12729a50e7e27ec556ca73d92e25d571b24c539514a562a3)
(br 137
(br 135 (k 7 17 0x89112112b74b57b49d33154cc4ce86939369d23ea713255982c522a5398a6903ea662a1f543909d48fa66265398a91548e42a4af490a346294917a50a9d3d3145e9871f608c132c3da36d247e47350b952646494cbb48a32aeb625a92a932321b5b32c4957263da51232ca4c952f8a8971969dc5465c8e42b1) (br 138 (k 8 16 0x16928491cb54958423697a4d6e61a4a2452b27d9627d464e4a332d2513e0aab73156d9ccb5a525b7d24ea14c82ae4e6456954b2c1f50d5a5523587d4aadc993aca427d4d5b9969286096e62a4499a0c93a669f14b2bd6e62ce5322449d16e4d855add5e998578046b47e4e993ad04314499c8d23c925a484896a4aadc4f922a394894a929cadeca18b392857d0c1ab94797a4a2c63badcc54ce73414ca0491abe32cc128ea228e4e24e3e97f412d4224b59c8d24c9456ebd24e58d4b2ae9b2aec323f255b9514ae5e0c55bca45bd263624f6f4bd4f21a9f2a2a4cad9621a8fa7d46b1) (br 144 (k 8 17 0x19651d5c659464cd0c3a91a9ace52511f53d6e4f8936391f57c63abe8db3f2b619564e5462dca3c4448b2c51d3388cad2516eb5a8e9da829a9114d55f39b489f244b297a9da6aa0ce494a772bde8a330c4953512cb7559865199769d7855d6e9932d1b16946e8e4a53d95c4525d0963237472feb7a3eb4ce4bfa9f2bc9a5c5a5399a93224b474e6822af6988911369113de1409362a8f115797e2be862bd4355c45c9d6e61858c9d962244fa4ca72c547232669e82d1145d888b49443d194c33a92b2dd47546fa0a2d2afaa0986759a8a747d7ac1) (br 141 (k 8 20 0x2de9f47c88a575f1392d55e278de51e3e28d3e2ff291bcbf57cafa5a9ccbc94d1c4e652a3dc497a8f352f4f647c9f17e7b218baa5b290f6b8a6a5ece4a22dc3e8f24da1488a64a3ae24cc919a9ecbf5b272a48afd6e22be932b897b8507557eb61463dd6e524c95bb897a6d2b65e9514d448cb6524d6921751d652b8d6c992f672272b6a93355c70a8915e4f92b2449f15e4ad1ebe9793944599255358f85b95e5fca4508d6a70754f6529ca5a4693216e9f2bcbf88b14f64a456e53470afcae5296cbc63652c8a7ac089996d8c50d2a97d24a5a6e96ce5714491f15f2becea4a5651d3350ca495ad52536d348f93a6283287abe893a4cf265c457158447cc53cd44cab72a6ae21e8cb393a8654b57d5c502445254c97ac1) (k 8 15 0x111304a32ac252cb4ba4660a7c4a5354951148d3f8d2828889aa8b11545416289f56c32d3f2394dc426ccb4b886adc9926a92b2d1213a5fc44a2ca4cb91888b153d494cb60d1c24c3a97a51a249d94845adcc162a44868c588cac1964c93b26ccb5ba7e522eb293054da492755c5465363a089f31458e82a891b3d09932d755853f29b8865a5ea6897b191329252a0c7d222dccb3153d95cb426a8932d239483d8b74b99691ca54d468578b74b96747e47295353205b94689ad95665a9a32d3591ca4c10a0adcaf2a4ea13625d16b7949326089930556c521a9ac7e4f390cb4b9120cb5366b3949582445355268e958cb132c14ae5b33)))))
(br 135
(br 101 (k 8 19 0xc358d3b56d1b48c11ab9254491e57a8884fc45322aca3408a94d5112343d27d4e30846ae4a7359112f5352464b93f39a9cea2ac8f136b989b4448156d2e609359fa74fe091ab29cd0c8f5e93240a75133d09ea5cc148ca78897a26a9da093548e722acb949ca74d4bd92a5a1359ca74994b54144a633326a4d5472b68d97c2a5272fcce620b74ca924313a5c944938bf2d26a93ccd479191b4b53528e998a9639024d4a94ce3731123a3acb2144ac49d93ba4a6225e98aa56d267272dd234ae222dd234cc99c9e8249c9fadd7b15) (k 8 17 0x15b088963234c6ce1ad0d4c6b6a717a889629d132c52631f31c4d55f2345326e36629731ae662a49aa22a72228db1498a7e91ac492ccc8897b159589cced334ae9e48d3f26c6b0d6929314968eb11493593b46e8ec50c14fd3a3596333a18306ff4349460a631b13253c463ec3053a2b6756d1f9188fb0e8629cb3a768fa86c3998b14d55f50c5badaafa875b2231f8da8cb393611f2551e4ea5c7b3068626a99b049726ca9a66a72871f193293312fab6da55b25e225dd319ab14b1029f16bc98b494c53d4e4c75f6229d97b1595853b049997b5b47d31262609319ab14988a3adac636ab))
(br 136
(br 97 (k 6 10 0x22b2318a8a8f31b11f2de2a9188f26ccb29e372b22a9c95b22a25d6262d1c62ce6368b99c27e43c852e57a661524d66ea11e436a342666f91252a68a7b8c8c31da348656b8df63683) (br 81 (k 6 9 0x47d1532c7f22a3f96499a722c4a753539918b18da0c58e468ba3e2c6369f097305154f9159c89d4e64f71) (br 101 (k 7 15 0x48553334fc6085f96a8d13aa94d66625c9996b234c6522667527d4e4cd3f28f235882c8b12651e3ea62a92d45a932b78ac6c3a93e609161fc959529748d3a246656642dcb991db6520419e5414caac9d31cc1132b7262a92d62a4cc4ae62c5c544a54da3c8d63270b64b98e4548accd279589f49ee317) (br 145 (k 5 8 0x57a6f4750c4ece48aa7c5aafca3a72be8f25a93ea7) (br 153 (k 6 13 0x11f4dd5b11e53cac8350c73b18754ad470e69f26aa3a5637cf82facea3cac8f4dc41afabf57c6c8aa626088f579724b98e22b4956d395054d9bc9c22a939724fa3ca747e5717) (k 8 18 0xaf5ecc747c25cc151d8a0c73586e4fd2547494adcc62a12a5cd4d638fc9c47e4eabce44564f21272b888faae562b68fcac4ac775589b579cc26d214f8eaa70ab8fab60e69f5394ec612b39a8f63c188aa6c49d56538a75798e454c1399172b13b7119795a3f6315b3058a4ea528a929576bf3951ea619c8a98236c9cc71cc628d64e962af0a117e8d6293a5894e9b418511e48d14e47cac1ae3e9b8ee4799c3a8cf4718e8318e0f26d4683daa6670b928a528baa69f5a94214315d289bc553f2be3c91a41e0d53c889f22ac713e73b981c8f254a7efa9b49c6c4346749aa623f1512131ec6306a631c2a58ab5485271b0264b98f8fe4553147aad264551f31c9e560c5276c653aa647cb6a6b2b0f21e8ca469d5271b9cd2c47e4e262a6ca462d6d471569d2c460c7e3743))))))
(br 139 (k 7 14 0xcb094b2e4f2330ca898b1b0994c4bd0995f946478a353ca63626424d6b2c64e2c521b6952a8d545899c91ad6534c126552a89369f6585ec6c4a63699293253052312e93a6691b2e5649495a6c94962a93158715) (br 141 (k 8 16 0x6d4b68e51e42a8a629da475926244931545628faf44ba724e4a3449399fa46256b1316633505a9433916b493129287157d534ed7549692b09615252598ac44b6929ca66e22e2b70a3aa8f3496255f49caaa8e50a5a554a3cb692991273155f30b329dac451d624ca5b61272bcd469a5e567314316b665acf2d2d44d9526294716e91a8f5329371ad85fdef16136a895262afee6146a2a65615e451e465bd257b267536589923c53afca316e518a4bdada68d6e5aaa299b2ecf55171adae64794e1d6ce16e49a67552d5973116f2515258d5311e57a7ec35b93216f535596d544b765cae5315) (k 7 15 0x25e8625d3a58b2c4a5412c526b5833a4d53a38b751e76264b11d49f0bf4bf16a7d1d6b998cb2f52518b32e8f4d95c542869acfd964a5461a32c2932c597293164e15e4badc5bb149fa6c29e72488832449f5b92f938b154a8c5192e2c458a1a9f25c27d62a304ca7546bf304b59392909f93a7e99946b15489119c86c9d3f06b94a1a479125ea5d6ecb8ac8c8a91595a471f)))))))
(br 99
(br 135
(br 101 (k 7 13 0x11b35a8eb7ddc5263aa0d6caca836914335ab6a3cfc13d52e5ca0a5e88e0c4ed94d6505775a4894c492a62bbcf6de146c2a2451116a52b93b25b175945bd06b656d3f4ec98a23835068eb10ac903514e66a2054996854ce63a57d172ae2225a71a085493e45a9455acc14aaeaa62293a8331588712263c9468d2a44296ab144ccc13aa91c49b5293e4756e26cb7a09492dc86961b8aa5624ce2315) (br 141 (k 6 13 0x51c4c8f26c89936a8cac8ed6c4e490a736964cc14fd319a93b4c59213561dfcb91d6231f14741a2644d4655ac430444c77609371d235565291f88962c5) (br 137 (k 7 15 0x256b320c8b19e44a5648a3e8aa6c438a555a4a2932d515250912acc34694a5050b3923a92c859e47440acc2ac4733ce24da941bd6655a353a5456113739495272a62a08596a425293b414552558a8c9aa3a928a0a3b39585258a89cc7455cd52f6293b146a4cbd2558adc3167a4e851b3d1513ec52929ca75024d4b7ac854a75150c6cf149a18509d67254b163a22a5b98a54aac8b08e67a8d4ac1) (k 8 16 0x23e67ce52f27e14a9b14a6b30492acd3f242758f826d3a5290b1102ba74a129536a30ab41b059e16e51ced4b2ad63431828888d479060a9889ec8f22ca5ce52f56d3b15243b05662d69d33d1f2cc61a3f4b56e8650ccf023b3d153d93a588d645a76b35185f09d60962b355ccc3588d25eb147d154786b5b85ca931111e33c94c108a9ad1f4badd662cc8a98b1126725398b347d1533cf649461c44444a945586c12dd0623eb71825bacd1656d1523e629394559e38c448f98a8f2dd36454cf23e67a2a7111f9aab22a62252b048aadd572b))))
(br 138 (br 137 (k 8 18 0x2bc8364a529b1fd270d6a59064b9162562b10d5b52c8b5788b1acfe8f9272bcbda2c93cad9f0d6579163fe1c494fe27a9e1ac4709d5f4b4993b5346f0de9da572f22ca5a7645a4f1f5992723a2850d2d592af23a64c7c584a55045ab25392a3931798749d5f2f4d84999d2d1548b12594a9a52a3aaf272a694b8f1fcc991693cbc9ca3b1f55adc2d34716f395869a535472ce5f65e968c7514ed922a5395863a2a293a4c5792d978af49adc2dd266709bb398a7124e97aacc3948afa4c6c2dca94f8b8971bea6f2f59cb393693896a14935bd04a68ba36ca50d5259221a4da94448fa52adca99c93946c2252a52adca98ea8c979490eb398e94912d52ce69a14ab749e8212a692745596e5995275949492932b21a9f58b2ca08b716f4d1d6724e51248462a421d4a55bce44f46133d8b498e896c7552c1) (k 8 16 0x11f24a60c9c2dd56445822de3a0f6275671108f49d672516652b062e3055b2dc4e4beb38fcac2dc95b05664dcec3264e9ca8c444c12a65627e60aa2b718764cbd3949490a7288a7f2b8f854c7e66c30a51a54d2c529445523192b4d8b328c56d66a39294889151ee656cb151d2c51e97531295368ec6a3b332768ba9a2c52188a3b2b93b2c27a856491e55962137112fc5fa52814743a97e4ab24b14181f706b14451d16e20d274ed6252d4d96162558b9ac51d4453ecb47c9b318952c4939ac772fd1f5dc9497311c8f0e32f47cd6474c99e83d91c4f8ee6b14a7d1931f4a827623394a51d14a5092ac95fa6c62c9654d73938952fd36cb49895abd3b32e664dd3347ccb24e319525ba4c939369d1068f992b151851adc2c4a364d44a91928892a4bc8f51a6c479295d54b4f53f4bd6e2c552255372b15164a7288c7d871b)) (br 136 (br 141 (k 8 19 0x13e57ddd3f1125292e988b5bcac41d68e15f472fe9a53531048535b4abc9f4be263b94d2265f52c779b94d1ed7e20e57470a5d1c678997f79558b50933da625291ebf1ad134db1432c8b3a82a6d260abcbf4bd3155a2ea68a332ebe51d2b325622bd2f0af2fd2f8992eab62ccc254712e526a18c6294b926e2616e958cf691523cd35312269b93e95b0458cbe4d9ed562e49f325464ac54b25871f2ea5aa8ace969be84eda47bb68ba2d2a2db4da5fe7a2d36d6745d5f70a635355f49ca969acf67e5d4c51b4c9943a5a4eb516a8516b9917f8d18a4296b395169a13665ad66329) (k 8 17 0x1822e4b7315672b28c95a6ac305baacc112b62a3b83a390e5a49711d62b04b315fa715f83998438c6c1dde7a13eab69c8760e3e2869aafa25685b693b696148f97e57ace5218a388fe4deda305694a5394766a51aac8ea8f4b26d2b67c4cb1aab1711651e965584cc608e2cf4a45b41937635c45191f4a516dd92947d3623ec128d5605f47d825baaca35ec9bcdce4b49695af36c596b6ae834716a54b2464d2e264e48309d41b051f2dc5b962b30b7315569b19e33d825bc4e5658c8b14355966bb937afa2e9d13a5aac4276da5aca59727)) (br 139 (k 6 8 0x13158a52cb1739aa3a15665d456214a8ea6d8b1b0a0d0d255192b4cd965352d60860c74cb4944dd8e4313) (br 141 (k 8 16 0x9fc753b4d42aea217f513267697a8e90ac430cb1a38c39a84994661d34619d4afa7661946c91465fcd6724fe431f16e2dd1a234b78e94a234a52dd56c50c94f8b128cc957a3e1868912752e5293122c52c4629624a44ae526d2525149a14cb23e58a8e9a63d7f1b6ee06b449563bad4912a44d93e5f12662830e52750c394a7a99b24b144a14226524d5298f93a58a8eb629a9dccc90ac432922c1a431f3154a062add73ad93d4345898b2d5ce9b2f27c4d9624596e27cb151c7d2e25e5fa9b351028ea745254d085210e4ea1d4a2349395650225e5faad4ac50752466a40ab21233590c7d8313) (k 8 17 0x4e44ba8625d3152d272916652a6290a52b165c9c2a2c11832532e6a978ae9932f32c95a8ea499325a09358685a952b74bc4fb2e5216f4f59e94c74b1a3a113292c51dab94a55d66b71475866aa0852d3ba19599ab3d6b10659a7ac58e88eb16aec114a59982cb26aaca8295c964211f4694aa31292534151c9d2f3142bd5b2ae522cca54f51f2be42b7095a835d5b54d9a87533d1d5049ac7d3d90b0494b2e722d64e4c952d462cd973527264cbc978ab65d052924e5488eac3355055760852aac8e91daca8e282beaae6ac12148ed2e864a4932c56f1fc52afd964d5474ae4b21998c918a28d9e8f9973512b5898a494c1678c94e63f410c94d49b52ea2458b317944a8a62a6c6b2ad4b5b997291292de3a959964758292c865b13))))))
(br 96
(br 138
(br 84 (k 7 12 0x1869d11b3a93a5c439292991a65a14855a36752547d3c8aad25392887550c743e8ea295552852d9c92d554a18eac2296a34d12a3cafa0f275214a59e85599675314a58e86528479224c53e8a54f459afc619448725459a853b11) (br 98 (k 7 12 0x4e561544a4a72486571d0995fa3e242994e54995850afb2b99c454111215733e3aaba485c5571d9c889524d2282a4a72ab4bd1b4c941528a529299a6c4c89a662754597a9226549b0a724e5995f42648791d863a1395591ea2a669a29b535f54516abecae22b3) (br 147 (k 8 16 0x196bd485312bab693b1131217e4aa6f2318945c4c8991391d2d3b18989a76ab0b7cf5134df1223b552cc7251cfecba0a628d941286229907d2762232d7a17154e269d86b5cc971fd9643d5555d052b4c51b0ba555414e8fb114c8bfa5b41534a68fa87c44f3791319ba7699ab652e9e5d53d4848e8eaa097a52d2c5e834a3c9952d85964ac88a4b4b2631b21ea5a37615594b1bc2764699d856605a87af34129b4716152e82a6ace2749) (k 8 14 0x9caf228d26a49871b43c45d1f55afa9ba372b09327d475e6824494ba4c4c5a97a44c4a96b1d5c4fe2c31d9c8cbb2939a689cc4ccba08beaf54dbc868db90b54b8d92d4e6c31d596920e2b0c75652564b4655554138ce54b512468da9a8891346d7a15743e2643c8e8fb8991d04a085a8e97b21445325344f54d4b4bda0a62994451bbc88f2cc28d7f1b4ad0f05a50696bc857c754727ece2f54559c4e9244d2b30c7524c1f42d1351ba68a16967a968a14b63a5ea644acc33f9262926eb7a3651a2672b7))))
(br 135
(br 98 (k 7 15 0x51c97a864fcd49790f1135426aab2067a968b34e9114ed41cc9114d49d4b6faa29ab2b13223e2214e41a3d7d8e899174814e9ab232868fa22107438e9ab1b13955a8a236c4a72812966a266421719ca42a4b32a0aaca4a837d2faa4c6e3a6ac4cd7) (br 103 (k 8 17 0x26b13409ad1f29c53a4e9d35c091409329d1a5465a84e9c54a0aab08be52a753e1023e8d2889324ea8c9f2d68a2754e0ff270fe2aa5d72cb07f49d968b35452d39a192f474d513a32a5a1d63a3e94a6acd41f66a6a98c9ca964b9aa7f899431aa7f9d818d2ea4c4e664d4711fc31a5e5617c2fc4d1f93aac2f51d9c85d476b2b497228c44a9ca119653a744e8da3eaacc64842053a228ba1954a3ecd44e8c24d5459ca42bd1394e9731d38823a0c2fc4c5197225d56cb3f9aec3) (br 143 (k 7 17 0x2a6a1952ab1394ec4e561a8b0b1d23a29aa74307f4b91d5a6733512da0a6b2723a448a6a955c4c4d5414b51d89add2b48cd7132528ea59d3f8e91d2643d96828c95478be7f5e87b46c4aa3c214fe6b4e91d17a3a9c4a9a575f0ea7f2a4b7539aec316e2dd4e939524d4d52a53ab3) (br 153 (k 7 17 0x1272a66a2a6cf130d689cacd51563f916238fa2647f358ba4ab2c9c88bb2d139391e309aaa30c21e90a4d48f4b8973893d25c853f91354b0c4d672db89ace72626b39b78c24292e4751193952b310a4752d356a21455e8b94ea5a6aa5c9694b356a23d1666aa226107928429274895ea22528ba8e9ab3913a96a166a4449f2229928cd554a9cd7) (k 8 19 0x152b7a729da9635d0c35cac4d5393a9322e9021729c9c490aa54a5a8975eb2c2a4bd2858713172529529f09965a8c2869726b274e4a98986b61852d0c7d2a59632c939ad5b95aac2aa72618bd939699a91126552b327a4289d2731d4b4d52925cad28ea433d9a8519569ca973d5b8262c32ccb98e9d465c4459a64d528cd7548851aaa935c8897a6a956519aeb7c188525a6a8812167b3514b4e67ab71aa6baa6f20d58da768ea5a5a67b351324f90e6b9aaa92dede25655adc8e9aea9b2851adccb2a6b60549d4952167a228a5ab33d4e4ba1d45d34a5b350c351e3628e54e86271d1354ba969c913a3af44ed2b2dd868991665a94d7356a2a7)))))
(br 106 (k 5 9 0x15333267131214c58a484bf99a3e526271b48c5396e62a3eb3) (br 107 (k 3 4 0xa711f8db0cb3) (br 139 (k 5 8 0x286abd8c1529d9994e133a5a7b436798b1d13e13a53cf4c58da4f11) (br 141 (br 98 (k 8 16 0x11d27c27d4e95a3e7314e958dc8312c4f6424854597d8c4797eaf23e97c9c475569583b2455e0755797e932994e4f84fa56932d8a74b83faac5b2dc40abcc60eaaf27c5793e5b0b22bd2f3a92b8e93eab3588e94488a3a7518c990892644e2229ace49e17cc6267672fe3a15e6b29e564faace62228e94427a564f876752643aa564f8bf4445fa5f3d8eaacf62dc2490242abc27311c6a3a13c7f9aaeeab418751123e8d20f2893a902444691d63a1063aabd2f47d4aab08355a651713) (k 8 13 0x2fa40943352651d2f42be1fca9b795e97d9e8e0899ad1ef22dc559fca950a9c509555f4a154a6a27c51adc2ea9b3529642d7d4f112fa2e5398e9325e895abf35534a8a9a9cc7454a652613e2f95e5fa5f3526b5f2be712a54e10a95abc9d30c274b2429fc428bf30c954e912a9256275564f69b351522ad4d9aa9e233313d275399aa5a4c9352657a4d53951eb209d3a9229ccd4bd2664226aa189d2fd522fe4eab09f89adc55a9ca316e9ab0e231f)) (k 8 19 0x14b27447666b7a8ecb26ab2a96a32a6b3256c509f95f3d28cc1932b6ccd5251cb39396e62c8cc5947beade566c2445479b82cd3e2ac9f20c9330cfe4ed7f3326a8b1333f8e22f66aa312b4e67b272662d3339a933a1a4f4714a3a97b514e8a309d2e6673516751e6a712a4b714a5ea3b511673d538752f44b95e2f5466319619629d9c6595659d37a5d0ca19996352d46579fc11d99b1ab94f54a348ea5e8d6710a14ea7a1ad399a97b276788892752e862af1d27aa5c448894e96cd6de5d51d50732ab29651d1d99a86ab93593cdc57a4f535144cd3288a3ab362c4c959466182de829a8a2d05355864f390cf9aabe5eab2a9a976313d2f55659916a5d1e271f)))))))
(br 135 (br 84 (k 7 14 0x2acb30a5888d28ec54c908f0f6a32dd176493e438b32151a4ac9b32d1b88a9c58496c8d152231b08b2fd14546b30d65a26222cb4d8cb28d1155ac4c52722663613289ac4d52e4b7559111ec8da9d1311153a64b76184cd3a3254e9913a62c44d559abcd7) (br 81 (k 8 19 0x49d5b04f6832514a64cb52167852d04bd09b49d4b4359ec98a82165ecf224a558864cb53953925998cf4cd158e8a1b3d334f66b131326497a939334f66a56c4f56b4d97fad9671ae96cfa196f2306b22e2653b0cd71362f513539ae58c6c49e22274cfa194b4fca7112b12a2bb82b94e8d57c7f9da4ecf14a93936b6c5433cbd11ea75b51a33c97a221d8eeab27f3b3f93b2acadc5e4f3327e444319669fe2c8ea2297d8c59a2f274ed9e33c4b5568958d0d961129ca925cd04c924b6527a96a664f64b5928656e4a49d3d9cd4c58945274ab54d9e9ea72869398acbc1669d999678f90d2ad9e2ac9b2762b1d8993948467c9c2f53a539629b47c5891252d3b24e9db2d9e33e3f4314e5eade466b89fd44b735c2f68625ca535ea2b11234fe7a9d2a2af8afa9c77ada26a19af33262cba86889af1f8dad4d5) (br 90 (k 8 19 0x11154c7350c2b69723e42cc4c64fce61569d29cf71b0e6a988daa72b4ec7355a2c1ed4323e2223e366bccc444b75398b2315956cc98f89cc354546cbd14e62aad6e3250b1324658c8b48e7e2244f2364c5a19e9cd131372353808955c7511144e25e91a971fc8f22c25d1a3fa9e6626c9d2953f14321ccc234a252855cc51250e7e7315198a866344c4ed6ea1a672358927277634ac4357a589928ec4c9390d5bc8d338a8a1a54a522438a448e9227f1174ece61ea728d49c528de9199240a222546b44cfe226919ac928e29546a4e972a23fa4e8b21a9991aa767b2c5393347d1529cc5479ae514b909f4e98a53a3ca19367b888550814e91e6329c4e8de479564494e4ba3596b3) (k 8 19 0x33c9eb2423b394bd9e44a2a58a648694562962b715b88a729591e23c4be46928f688b3c9d4d84dc96a29a833e4a88cf55156c67ab63dd1c8fa188f6289d223352869791f27314d7998a50a1a5ecf2253699316265454729cc56aacc2148f6293a275631b08ea5f132731135cd5678d5628d55891145d138a88aa731144c17335315254c51195b54d799921274918daaca29922668a864c54714d65f2b2cd4f48c58a6662a734347863214629319aa5f2b31695a667b25e831239e98a51d2358d0d138d84e9624a98c31a146794e711064794e7f08590b15158889ccad1b44c2672b214633589d4c51e59d0d3209942ac495c556ec3)))) (br 101 (k 8 18 0x11e2fa5e5fc6d4b4ad131130be47e252626294b25112454e0fb1b44c96cacc943562a92262c513549fc44962236a6a3d3615644962a949652476c2908a932464c75299c8ff6d17ea78bd3252e1acb3435461523f8aec929a94a3a5d25e8ea526923a948ba932ac64a56b117a168bf9d95654a96361927306d64a3a958ce9325cb30ae8e91b4eeaaa38bd44476969f96f4bcbf17e97b0693049dbd5b4bd3f648ce95d4c9fc8e3646e26b70948d23c91254e2c99d5531316d0c3562888cf528b35e83491233c932251eaa967495e4591263faa452d334996f298e94b5954d24311476564a45905d8e89a869a45fa5e8996627646b596ebd2924496e54a952246d5b4953113136882446922ce3a99d2c52c5d4788e59e44555318da6ea2cf447ada96a629e93d1eac5134359327) (br 89 (k 5 8 0x49c4d88954a8c54a561532349e922a6662a49f53c444e92628e4e49c7b44ea325) (br 85 (k 7 13 0x1254cd392daa4a4a4a8a5538934ce6e2a5398fc6c19c49a4e8f95833c6e7214f1b47c718e89ec6c8f4f91747c27d1e3baa49bc9e671123688853c44e62a6667b06b256369dadc47a3ea323a5ea522444094a672369795e8fc756e0fe5b9531d27d4713) (k 8 19 0x739392f4b8735795f102c3abc3269a92c9d26b718a54894b24526531d5b894adc63338c90da3eca50a0793992e324bd579ec44d925394a850398c72b11286b25625ea3c1f5622e8d62c42ea3a5896c430ba5899d2614e8f9ac64ac4e629d2f2c4954de4612f5f1bcaf4bd1f89adc3d8e28896e2a54a1ecb75e88f2dd62bf4dc6c4dd1f8e865435414765e9285397e9b92989adca50f2bd094a5f5157c98a1aa953897a9d6e45d1d4466e24ca74792f436268fb263614a5e93a9b23c3f926bf192a70a54d8bd5b9531347e720b749cd7131dc5b952bf23d3e3249f23e5f8b72268f92598a52c94e54f1b9d8bf44c5faa5279991f1bcaf2fc2bd0d47d924dd1b8e93eb7086b254e5faa44da2664c9e46a3))))))))))))
(br 114
(br 112
(br 111 (k 5 13 0x7b598b34992e518b95fc8c9f162649733b24695a3e41b54d72dd2f) (br 107 (k 5 10 0x13b0b956c8c56cac4dcc32e6472f49c97c656106f2fe463d8b94f8ad292852478155d871b236d5) (br 106 (k 0 0 0x0) (br 148 (k 7 13 0x4bd430955fcb98f90a322bfa834f2d7454f55996897ab22dcbbb1d353d48d45a4c6c30c9f56949a185fd4ca7ab2af94da4b0e371316e5797e9fc3ca2a7a26731296caa493f9689ea6b1f1453890b2d175c2a47498d84b51f52adc4bda5314fcb32629faee5f19) (br 140 (k 8 17 0x2648d9724ea8c3da46ad0da91a8a48d46ab86d25d5a23ca310a8fa5ab997847c8e36bb15a978ad15b4528d86af0ad4990e28d3e21e5e2652f2b586b3272b9b4e56d6b50eb245d3548ca9d0c50d232ccc23a8af54e7b2f15351d41b2af2c68eb991532ce5e91a738b27a9cdf51e19aaec8d3951c9cc5d41624a0dd49cdac2956b568da96a042a6af5248f918ad194cd8bd0e8a18a26cb4a4a3f3d29255d5f47eb6264ad285664b54a98cd4598da52d1c4b89347c99314a15994a98d04af91e3153d97c8e360a32ce5ea0d95a163572b7139a29722aea1a3caea5ab95b82cd319ab0d5f2b6c2a6242a725a5319ad4d4705d4d5392169257545abc8e36bf) (k 7 15 0x9d2e586a195ea3146a19872f14351497cb51e14a97cb572b72fc25c9d5893e56856a5c378a6ada2e97a3c9f5d9234bc97d257322d575192f12ec35989aa4cb4b524c6b25ccb4a7abe91a5f492823e95a9ea6b1f5b851966c312e42a72b70b1a68fb5f2ae55e5aa2a7b2345d355fc6c5c9764dc732e5468d96646d7f13236568975a5312956e12eb7578b746d7f0f))))))
(br 106
(k 8 18 0x92852d2c8b8884b6baa5c45159dafca717eaf0bf8892b90c8c4ee5a91b1c91a76df0e6958869bf3b26292a42ac89d2c9be4952d37d5264c8c485119190d48592971254ee4648d8f88a8e3dafd5e8d8cf53547054cb52588a2a6fcec25b433891a5488d909be92c8e26324a1a4e6f95292c8d721434356250c8b25c995789799f43a898c8d37daebb21ea6a8220c934ad3392933968bf13ac943d4112699a27254b66a19f1356cb74cd2f9085b952afcc5274861a22cbb2b4a9ad53313a448b564952a50a4992b72a50649ca9a9852add272a666af19226f3557ca99d8ad5756d2a68e67c4e22cb)
(br 107
(br 111 (k 0 0 0x0) (br 97 (k 8 19 0x4c4468e24dd3426e6e8f93f4dd315163293c446395b9b9732f0b9a68f64c94d51ad61833743d3dab84da53374351f26ea4aae98cd4b5c9e2223e86a352797cec49c98c8e5e21a5cced834b23228c79304ad15b49565191769908b88aa2a0932aca3265232a48b42bab28ca923b14a6095a4c911a4a32499b85d8711fccaad13b56a5e5193288a352d4f6524dc5ae6e5dd458fa1e7b146bb2d287d2c8b39845a325da8ca6b04388fead5cd0ca4ab2a09412f2d0b07492249918f594d84895a4cd266a5244d6de3fa1f3b4b686099bcab3119389da529bc45b3276bbaa77d1124ca825352da494994cd488a53278f93b0ada4cd52d49c93a931f9e846933492ee8aa46456928527a56afb1f14a5255a4cc46322b24491147d329b49c88c661b1b11f8da3249d6d46622d9) (k 8 18 0x12f50c9330425e93ac55aa1a226088545497222a195b9885cd0e56b12646b5191952d064c446a332b52d26264b10f6575814dd292b56243932a330537231318897ba1cec49d5a234a4cd5279793726d3549d1f4344de468fd0e22bb2225997258a86d905dca5519171f11f4dc34bb26a8c9772f364f614659c64d92c6471b11960a5ea1842cac40a6e9488d47aec88a526b146730a35da0c1cc8f4a5769318312e6e464791d68a30529468a358a6e464ac95d0d115989b22ca1a529aa8ca4acc5891aa08a2d0d352869ad052fa4941accdc5b537508e22b69215aa32ce231922296c363649c8d96719435116cb3c4d6b6359439d93b33c6b56ce246a3221456a1ab108cc8d4a9b23286982569624351951b3e36459262b49913694c44c14bc50d35a38995264697a32868a58fc6d669f)))
(br 103
(br 136
(br 137
(br 61 (k 8 20 0x314a99da72a1c35454a437e76adc6c5147759c4f27e7632cbb198eb370b4cfd434e61a8da8a097579622ca6ca930454acccb2ee6ea11be2728d9532d50d2cd91b2364fa364714d4c52a4dfa58949539b594b19b84ed2d373650eb518a5a89b9689524c3ca6c4a96b2d2e8a931421542b4a5a9b8692959459d1422539a2db50d21b371022ecb4fa314b12cc96aa54b61afc28ccb318e25352d4ccb324cb528d52264a928a8d93aa36289d6fb242d66a92852cc39aa8e9f861d2c9b1ccd999a7292a7432cc92ecc34edb4a1a7e6ca669c89d5094b51cbe92ab43992e5da7e9c9b52d37e8a4d52d28b391426497f33be8a2a669ca965b68f652d6c194ba1ab2a3eb4a2a729fa96a3e6cb5a8ec39b8b3a4a98d2ca5d244ea4abe9b23268a5165b434dca2d1e5215a609f439acc4faeca313e9b17e4bb0cd937e3719) (br 50 (k 6 11 0x8d87d21e52639a43e966358b6578973982d8d66fa8d062bd269f13e3586b16d3b418de2043faa4955f8629533b4bb0c438976185f3983147f518c3a1ced06a5a362fcc921ca1599b2b1) (br 182 (k 8 18 0x30d6527c2cd96519762ed620fa9b2ed3ea10cb9da66a193b57d439bac232c923989f14aa18d98e18769a2cb431c9d50d2cb48de28a5a3c858da57d1e53a508bb5aca14ee6e142968b63ca6cc563c8cd90791bc9712e4fa768a2ee9db794227cc39b9771424ba7c25efad4b0cd98d8ad304952649d2958f1909f8d8e627cc326c8ca94b14e879a69372c51b96854a72a10ea589e49bdf5691972d86afc31e76359372750d31d764dd66434c71a5260a94ea1b651a596c9) (br 193 (k 7 16 0x4346492e5a97e8cddc2b523174bf1c5366cac46f8974dc43926331a5961becb20cb658ed6add945f93746cc78cb0c3261a6f88325cb521a4eafd19bb8389334314cdf0dfa2abaaca9a8b9331ce869f8d2cb1368c9526faec86d6cd9b284192f192fd864f) (br 39 (k 8 17 0xbfa84bf32496a726f9b2264dfa285f284d95286fc084d9769d37c5d9b2811930d31f5e17ecb56c831bebb05665a6cd92b8df097258c649b2c6cd6c658a64c9be9be28b31ccd924cbb12e9b37c421764d9be9d1770d1ccc7196419764d95c676508c9f6ba48d5a928bf869be52cd956c4b84c8ac49508a69b2ec948e69ba1acb37c5d95f3251965ab7c5b28bf715233243f936548b59398a6fd975a575251930d37c25ca14d8e66c94b499761f8ce52cc9465966fd97362d4974351b31c63f14dfbb9a416d1b37d663994b4ed061c4c12a53537d7621aa116cbf1e44dd42214715fc6cdf4da7c5491b31c9720e323264192f19a5890a8a63a0c9791852a747d5348532d7ec3) (k 6 10 0x46456a4a98a1a6f925434dfbb9a43990e4188d90d6131d462b4a1264df598bf4da7c56a365d871264a12fd36599b2b125a4b6465f8c12b5254b632c3))))))
(br 146 (k 8 16 0xa2a750d4a537a19274dec6af14314d63658e6499374b465afd373b2768795ea312765a1c2d55eb312d464a2c3d3724d5e5197e4c5270f6cb4dccc59a6e09d5893ea0a6e624382852d2fd62276824fa6c879dc8c4bb6418f434d98a48c2b34ba1a6a9b93665a0e1e2522ea5a628c55153a838c93b2ec3147f4d66e54a327752c8c953230da94a1a4ea6c51b2d2e6c89d1595842d1b3314ea6e5d26ea2cb49ba4e999966cc357ec3) (br 134 (k 8 14 0x26e5fa6caf26294a762bca55053b9ba5e2cf432869b9a4a1cbd6593b2c93acc1174349ca99b936658a298e838c8a2cdc5166f3b49d7ec3272272cb1375f8bf65a6e6216c8b28acb26d5e26e9e2a4bf26e76197192fd372329b9394f0f69d996bf61ccc32d375084fb1f3732d7e4b85aaccbf24cbba8297b2c5f92e9b26ebfadb4f528a19964b8e22849f9ba6e7624d832ee4fa6cb59397d0a99bceccb28eaaa9ea1afe65afd866fc6cd9) (br 155 (k 8 22 0x4b42ed7d2968a2969c9774556a6a50e5a59d79b6b0c297459994591abc8dd3c32eca4f965b68cb30d5a96c9cdf11b4eccb9a949a292331555b2848eca4f92358a6c99a465dabc2cc6520e1e91b0c94a32a556935246cca934524765123b293e97a4e4658652ab4fa15ea0a4e4dd0ca2997334ec51a772324f1b0b14d93b48d5ebb13ab294a1c8d258b0c27535295865d9464bd6530d9660834b2a829da662ee468d93548d1961874594692c536247654bcb152869294b1618b44bd416588ab0ccb9d8c38d9459194b998f43054a14a34c3d23465864d123b2a5e43d1961899a6cc35891952ab6da196af196a512eaaa6c27691d55415f92ec3a6826d5b32d4b51d4d61976afd0c50d86152c365cecad8c359e9665ccc6854d4ccc55653b61c6e5a26dbf31) (br 152 (k 8 18 0x5eecea7abca517ea4a6c4bd1749d3a4792fa2a5249d5d37c93a726fd148cac287e2c278f72999b2c21ecb9990f32d554dd8c37e8a479272c2a08f73365adf5b065a94c70f642996af1969b99a7e1293da82cb8784eada56a9494abe5f4b06fd053a978c994cec11e9bad97e26caf37cc74a5672314150e4e8b828d3a47a5263a6caf918c79daec5f9352aea0d6c50db56609eb6a2b774bd416583ab46a143d4909d2b52d5095d16e1f5b10fada32141aea8b0fa492b4314950d3c878fe51a9e97149a19bc4a962c4a5a3e93abf09d5352da0b12cb4d9bf1b09752a465fb644d9666288b0beb398e45a0e3228a830af41b2c41a3665ace1e26d4f1dccb4b8952045188ca82cb529623148356d492550a9d1b23ca8232d342153a256363ea9a5d15b53d4332e36a2cb57ec3) (k 8 19 0x3640571a49f5054ab316652a8cdf998aea7252cce869f9334b4df8b82cd5f5b5fc59d0cbf9189d27d418d9766cd1432eb2b692d12f4f8d93315a555474e94b5994841ab34313a52acc6f63859c6d3f09ca768696c5c1069d295664d9969c97f331665fc8cd9a2b0c6193330d962ee861875b2fd4337e466c8a093e9b364c337e36555494bcdf11b366ee60d4348cbb366ca2ed3f45c591b366de32e5fa86b393c619965327))))))
(br 151
(k 8 20 0x1252631515e52e2e4554b93c6450e623e890cc54b0f094abe6293c3413a94a6a40b2d4f24d5e12e43cc487ad6b321e8b22e935290d45e8b2b0af95812f1543d973152a8aa30c92d5554b53721c90c9e1a505554b54b8b894c35212461f3b09cced4353d2786886c9e333321e93a2b230102a51f59650a92a354c5348c9304297e1aa7886b262ab337e620b786a6ecb9d91537d0d93c6c05090e4593249adca986a4e90b24df45d1948d5ebb36448e324b9372328da5e1a8b8a4a5b434ee1e0a94a61a4ce4b0f4b44ce52a9a6e8d9434ce1b196591b046d0d9649529a5a370f48c91c544563279599b2c3)
(br 139
(br 108 (k 4 6 0x11e4e94355e5292a8319) (br 137 (k 7 14 0xcb13b28e722b68660c8c989972d09ace54d54529919615f9612c65b2509d28eca0c9a297d54652a9d0d9632d8253c147652bccb9ad149ab1d53326724d4a8ca64b1912918eb4ce52596c3496a965aa4690a32df) (br 97 (k 7 11 0x4950d46420e4a8a829506931763da4aaf8c93b87d0c24caf8cd3c4690f86825e87295149cc34a1d6d532b293955a2aa74b8cb2c65a2a94854ac3352c4ab997299291b02489d295146952952cb8681748d43686a5b2d3949632bf) (k 8 17 0x17f50d5b0bf50e629122a92cac284971430f2672d9892d938a0a1f4353e769b21a92a42286a9b1641276834cc304a9a0a6a50d33948ea9b98886a529b3e9be2871937ca09329ac945f9298ca5a9b1f64e4e51937c4653a46489a2cd4274a35a9194ba5a87ca450a644b52949d33868a9d0d338c851c351595b255e2a52d5e4c9152969933128260ce52926257d644c9929cd15270a350d33a293350d399889ed0d755053993c6425b1b98a57152ca8cc854acb04dc953950d2b989254c6765789d98b1ceb7258dc8c4b51932656918ee297531928ca964bd0d9624d4356d6346c9da4e98cac2c67693afc92a526fd2c21b3b4ad4649cb4286adacf259da529095b59d434a52b98a4f23262518af2652791c6536bb))))
(br 154 (k 8 16 0x4cc5fc8d2b0c79caa25f55fa492326259cb34c59657c3e53131434e561675794f415a4cced2da196d5e4a39c93b60c8e2692c842864a9693d10f89c952b94c6c133acb2d674dd8632caf989655245095ea4a7f3928cc14941974b5152da1846986a9b2c93153a1af32d8d8cb5264b2989c64294812c54b14a58afc65c3c4eb2626237138c865c64c9988a4a52908c716d7f484a34fe72a6983131434e4c189ced2746e471526edf) (br 157 (k 7 17 0x9bd0ca2a87393044e6b2a6a632527256a923258e18290c4e6ea089bd054992c551b2370f126df3649696a5f99260a7226d3162c65937274acc3065d452149c98aee86296af37286ae97e64a5ab09829cc4e1a4f539918a1c4e4a50d25165294b195969144652a6272326eabcb46596e9ca4a58afcc98a85fa424865a64c4e361372a361136b5dd61a544c98ab2c28cc365a47572dd1b879b329) (br 160 (k 5 9 0x9d98a8b2513d92a432924698c5491b64df061cc6668794d95a9f0d) (br 148 (br 108 (k 4 9 0xb38998650d1b9891b93c650d22652ad523) (br 134 (k 6 12 0x4c42bcb548597270cb5ecaf26cc32166213c652bc9b30e4e55e9f332ca11acb5957e5a8cb28d925653d4dd53878a8d0d6124f3996c4c1971943e62326272b) (k 8 17 0x59d47a495fb9c8c4c6926588d534cba1afc595492caa4c8c2b52e9c9972d2fcc98985f993139595d2b4c998c5416b2ee5b4326e50d5396b2ca49969bb053989c84324ad98a4a91a5a2872d324295924bc545fc96271b14348d1b938659672b30d4346e6216a5f92459d4414534d255a3b852ab55e2bd329e8ad96877544b30b3bbded5365d0cc11154f59630d4354e9228cc72a42a5924ba64ad96c6c28c995994bb3a860914ad1ab3658b527cc32655e31e4ed9ee72589c645f8aca36cb2fe4a9b8cb28c52d5f65a571b4cc658a8abecb6194b2be468dc943259715988658b38dc64166c36595f2515e92aa32ba2851e2a8cb2c5253d54e32a2ae642a5b1b0b29894712b51d1acb48d6630cb157c96270f))) (k 7 14 0x13129a2b299639024e850eb2a6d145da56c758c4c0994d98a18b2b51ce4a6a5b43306272146c9294a4e4a3b293964c644e4968f24097f4d0c59ca8692ac49cb2626524c14651b93c54d90a1966bb1ad4b2c62692a62df))))))))
(br 100
(br 136
(br 137
(br 111 (k 5 8 0x5153339a6e4ecec5793e4188925d3f51977171453994d4ea6f23) (br 99 (k 6 13 0x8d08d6267645a365daf6a306946a145190a552460b4411546924659abca5a19c49b89952d7d4dd1a2953a6d56d96cd49193f2ce9648cb35da3719) (br 101 (k 6 10 0xaf17e2fea6348a52ccb51dcfa15d0e930f61dcfa25cd218ca96255e43cec466a654f125b4a71951a434d3170ca4e49722f4ba18652349d9a8af4dd734b64e14d3328d524fe32c3) (k 8 16 0x4651b2347b14a8f95e3e9c412362a52235124e94f3b398469cc9dad99929c3d93aa58d90d2755e45a8c10f372b9311054518a42a4e549f53a18a3895293a1e1a1329f8d8d224c6f21c28e469f13c91e645085b28d7e439ec4fa9ce609d6292d8c94d4b5527b0b1368fa62952449c436a428557aec25d3e1ec7318a93a32468a1a3a7d764a45dcde46b30ca18a54a327b174a321428d9d9add53a0c5464f65189928f3a9db289d4644e9af214fb3513a94d96fa28a7111c988d2a92344cd1b98898cdcd24c68ac52d29bcd45da9691c9e9a1f46d29a3ea8a651334850a14a35a14bb518af3da76da5acbb03929f0ab095246a6a93965516332918354d294ed7e55d3e53c6e5a1328d0972ec8ba19c41c52e5793e4493a4cb1496c9c99aa4235764b92d54a8e1ac3))))
(br 97 (br 134 (k 8 15 0x9d235692dca9193b1894a9b3129b459b8bb14ecb2de4e112992c529978bb29e57a3f4b2fc94b2e2f430b7a5aba6bd4b196bf27d3f9895b252c1a6f4ba7939576c61534b4de4f3317b49c46952b732e9a23246a4e9d224b7b88cb8b889315331b054975aaa9d2e5059653d434197e2a5274a4a2d07362daa0a9489534939068ba835b4c70ebe91fb98bf32d431977b1965fc9e5a32ca753d1fa58a928a93d6c93d34a5cc66f3b) (br 140 (k 6 11 0x25b4513abe9274c65a516bb4312d236629f9455989d22e4cdb54b3321e6341748d4d66252a76e25dc5490a52acd319483ea5cb3295331b2ba293296368a4dcbf4eadb23) (br 155 (k 7 13 0x5344693aa6d14a914556d2145677352862366b631335169a3e93b271296069a8a8bdd358a3e91a5353951515a18aba2aa5ceccb18f9dae31b10a7d1758da96a2d366a32d239384598d4d21cbb177232ae8aa1f3b0eea3276a5a662a4922bb2eda0c6a3aa6a6a77432868db145c686a5aa69d98f6d49e5b31) (k 8 22 0x8d1f43e8a952a743e94a9aca42cd6e9ab1c8aa9a1f4a54e89d328a4d0d356394394cec4ea52b9a9690a67270c74688dae9691fc8d315274e8a0a479fa688d5358911aa6b12c5c2d146381fd2fd6962b68f2835243fd6c951ae863b82fada94a92336157e56c956163e17e53a3f8516756d4e59a3e4d3d82154a5496653c6c17c668f92a268f69d2e8a6acd4f0a231a52bf21ea7338b12528daa49547c4a51a96afca75b894a3462a869d4b56d2544a67645d45ad95d5352d8da66a71dca6aba9ac7d4604d19d3b5307f49d354e9136121eb795c33b0b450b73192d9d92d8b889a6c6c2a4fa4491aa6ca59731)))) (k 8 17 0x5056a22666cb37c86a3e6fa6ebb23e6fa6f3b26e6f96f2316e54e5e8b90f22a44c5c7b12721cbe8625c8953465cc421b571cc6d0f634a8297b2e633713a13a6fd4c3310d96274cba190d2ecc745c7e7616f31226664986f51852d965da1c9327d664c44c576639bf371455da6e98c7caea9a2ea5a93ace46af12621d1753d3b49c9788ad0e2e99a7693aa449a9c4648d28c97499332b8de3dafd961528c9ec872628fa331757854cc51991846c9398a4f2327c2350e3188b2a526cb5991946c4990e91acd8ea5)))
(br 145 (k 7 17 0x50d3930c17f1b23e632111f5ca6e11fa1ae57623eb92ed295ba3616e27ab9275399dc7d864be4f150a326515a1a5e8d9868fc3c598da2be426385ed4759ea29fd352d2749dcf5352da528aa5cce467495a193b2918a9a8bf2bcb3276c70d25caee87215188d28a5c53ad69659ece5578cc4c49e324663e10e4f91f5dd473928a5ccb4a8a6e9ecd451d645ca8b1926e5cc86260b1a2aa71347d26df) (br 151 (k 8 19 0x659769d14628e5a18ba5b0c5648ba1ddc6c54153687310b5a5c9d9657d2724f4313f4553165dcd4f2ea4c98f372ee7649c619464796f4f4ee670d26232c59adc98a9e9dd0e1b2b08d276b749e1b2112ba7a771f12d8a90d21a5d51a96aba5ab2e9632d7653c86cc65653d3f99c6498a571b19646e322768db2e629b9454ee570f0b94c52715e948a9236625ca4f0d16e46a4f2113393a9e26b4398c659663850d961990649abc38a428cae57615b49d96a9a66a18cb2ee530d4845294b4bc64484359263bb5651d0d968fcc443529485971b61c5cdf) (br 139 (br 111 (k 5 11 0x28aa58872be2693b2c89cec4b93944cac2962dafc9f2a4b189a7657a4cada7a86a5644e9abb) (br 141 (k 6 13 0x5bb2c5f94e65b0cbb2e41965d987895c5359e9753129ada5735571a5065b154a4529314e53b2e5276597625a49a9c96afc5fade4c61ecb61c3449d964c62a5da532b) (k 8 18 0x232b9256af12b57adc98a560b919add5f1c4266af1994aa915f27869414a4938b5282915bc348a2e52728a38a4f0d4ccae2e5274c498a4f0d4d4d224f434e4145a1a669395eee51527a090d34a9452e1429686a0a673f26628294aeb3d514bac36869ccc63254d195064249c8928a1747186a42a546b2c4ed6e65aae9cac64e53b2dc9db2d339085da2a42d0d4d4e48ab2d339885ba3f2196a5250c5ba873b11f9d976a326696ab293854d8575235395366294b2e1a08693acb28a87d2cbb4b829d3a268ba46a1acb07119caf658eea352d0c32d4ba196e9ccce32c30bb9daa29485dad7694854b9c9398c9194294349c46a4e96cc450d2d49d31b88a72914546a4eb9a5b21143bb9439f8aba733d5b48d4b53598c659713))) (k 8 17 0x2dd3b0a34eb1a36cc4a6aea28d1b32cb3234ced35451455a65a55a19452874da889e94d9d5166a938a1ae6afa4e632a4af9434e51b57ca9c2a932d634c2a429adf413f4349d72529794ad362b1323695845afcaf2ccc72ec5257e5d92d525865268f1b8986b0af61a8f432cc2ea7b3122614a5ca149951d3a2ec55965bc644ed2761a565993b49d76af88f9154c6769997695967435191e276535c4959fc27299b0d5923f3b4c6e230c61cc53b3fd0c456e24cca650cfe30e8e4fe7727171938fe872626c59d5d5594c587196584696a52ccb25b152ee87274ec6594653d2d59ccc2bca32ee629dcad6f0d04553fb5ac69da66436c2c321a98a2a59a5699add964d4b74ac0fab361859b0d6e98c66370f)))))
(br 97
(br 145
(br 140 (k 8 18 0x2bd3f5b42ca46ab6523a93260d0c57d7f2bcbf5ce529ac953925e8f8b6d4c99a4ec6adb37524a1a3ebc91f63afa8dd7498a4f5526f25b88875b462c9497dc84399ac75151bca8a295e8fa74cad9492b15324fcbba631f0a92cebabe87128d3a66afca1a6e214b71ed7e9fa0c23f45cc8f651a5e53110639729b4f9575ce7e28688a0d5e1363dc444da8c88add7e2fca0ce4bf972ada6b43169a2c44adddc9ccc63f1717e8988d97f6344e6a9384dd735997f63a0860a4a4bc4cbf49e53151254457eafa3ed9) (br 144 (k 6 10 0x2869f2bc8d9469aafc9ac3c2fc9c92e8d5192726cc561c8d43d5a0f4511e48d6082969aa2a744b97e46a4f2931e2313) (br 138 (k 6 13 0x59afc525412a572a998f1f29a8fd0c4c94a9acf450cbf316762233b2fe3e20f0337222a8db420c972fc794d85fca49d2e55262c4d27) (br 146 (br 108 (k 4 7 0x14d4f49d0a912254ade525349d58a22bf) (br 135 (k 7 14 0x9731c9498eaf1494b4af44662446b2a28b935d0c58a52b5dcc4452da1a6ca4a5a57a229a84c5598d972a2d25732bcea525675cc5ba8b112be52bf048b338b4db564a541a5911b5c7c524a8c7caf949492be6b13) (k 8 17 0x18f51564af15eb118e4bcd49da921224baa57d5788528cdf291574ed499493a63a7e8d1294d54662966bf046ca6fe44d379f8c52a71e1369fb79431374faa4b732899aa4b757862a8b37978c54a4a912927f4d4ed074326c20d52949369fcdcde44cb34dcf228745252b326c5649ba2cdc4d9669ba526d136a34b87128d3329b452b24da773704a8d28d274cd5496f295fc44588c74694dbe89b2a455ebea19528d94a6a3c8b15f84f8de6397f4305dca4b146adc46b1433343625413168a51a5e231f0974fa7e2e73f57e862ce2fa0c77578912a2a0a7345176c596f55d6732763a5ca43d8be89b1cb92969d9763b8d66512e5068a63972798f851a725bd14b90cd4e536a5ca57f1732eada871b))) (k 8 16 0x872b626efe57a5e4ee1f4308dd5c8d9024ea92a336545a6856d43a6c6c9d5162e46e7611b4d5e47d275b594afca693a2fd4da998e4383dafc5bc3caf94acc6e569a6aca2874d26d5dbe8bf15432a5b2726c3797e9fa368a49c4baa44fa7e8d09d45a2e3dafea65144b97e4eb14abb5e8d1572668a9b28b274089f25c9b136bf17e8d13150d49ab946a917f279489f4fcaf26d8f130c52ce9a2ed439c97b9fa4e4e569565492933ba296f17d7f066afc975498a27da74bd1a510b7d363663d2fad8fc5498a939368734ab4aab291b2b1cee633702ed3b3daaf2919452cbb56c87530a4a6cb346b1c9498fa55b94d14d45ccd2dd1a5257f455dd0f2ba87a9b3ba194d4ed170bba2a6e215024c53a8d155b494926489a29469743d8b1f)))))
(br 136
(br 135
(br 146 (k 7 13 0x539124eca4992cf172529aa5e14eb6da599252a93051a13ab34c53f304b62cc4a4d628b2d3726ab6d9d3147cca13a44dc487264f24dd45262b5ca57f332dea28c1ad6a3a74c5b888925d932ccc1454ace0d474c84da2ac751e2f43) (br 140 (k 7 14 0x5ed474e95a66ca5370bf59c59982a3d3ca3a9f634c6522cca747d8e5966e4a58318c8745c43ad6a3d768b3329645d4cb59166593714ac754ee229ea2a74c54c8c7515538bd0c8f99625eaaa6a9d5e58db898a19653b0aa51eca499653acc9ab04a7a5f319485153a62acca5305331b) (k 8 17 0x9d5145496e9aca4a298e5754594ccc4cd96b397b624c5a7c6c5ed894d69e2bb292524ee2d4f65cec2de96b5aa699915131ae860ad349a2a2ab79d8a7aaaa28ad5f4cd456933b1499dd4c5497f339a8516924acec4cc6d8b1f145c1ad6b189aa8ba322a60d24cb9d997152ac857b2c5329c4ea8abf2ccc78351cb1aaecba9eb7ac263b0a2c76f584c7b6a828a97931ca996cec2db619aacaa2c5e634314311a4e95a66982529498acd676a28a1a5a6358c25a63c1c6cacacaa2ccc5ed71b48ca982b8da4a4ee66aa0969524a4ae36d566aa2d2a95b579314b0a8f435665b3b054cd497dee76870b4ab48d3367699ca66337)))
(br 95
(br 140 (k 7 18 0x5553a6cd756d5f45557d366bac6a0450d554e89a6cc6d374945298b0d153262cfa9e92cdd0d516668f9375164e49d9654c9acdd458991f2a6a2c4f4e17c976c98ca2a379507d23471549024fd314a851cc4972cd3a44ccb23689a8a7b0b5cfe663fa8a4f266a2a9c4e9b52559b5752ca450d3628b436588fb2ea6ad84eb26ada94974fe9627529899b317) (br 160 (k 6 17 0x14517929cec14d274cda555e369d899aa69a46db3312626cd549d9b34f131a684ea4f1f9dd2414e76a7aae49d3398d0c4cd4d9891547e773705355e76a19b32513b298a94e74b0d) (br 150 (k 7 16 0x205275bd13053ccb54ef693d3465a26a7cee631b515291392a49dc6c448cd529672989d0c6294349d7b63e62a387d2cc89a9665cc4c62da62a87319d8b394cdc18d1744ad228d699ca524dcb354c3462ada316b229699cdd1754c94d9) (br 170 (k 7 14 0x28d69516771f1459dc5c9da4ea294d2a7292daa6c5c2754d54ece8fa9f3b98c6c8d9969da4e5748da2d0ca284a6ae8acec9dc6e63371872367f515a55c54a63521515621fca354c3428b174a536459454a50d9d91565ad6516b621a5b55d45a5c949da529fa4e4c52949e6e2764ad9) (br 180 (k 7 14 0x2363d87e55d71248a646cba46d29339971328662a8a45e9e9dc7c468f65bcc43d96f0d364364a6ab97d3350d4d6e22d71b4d5254549aaa71fa685f626988e3434d6521351793f1f4953119a38b14d95ec98a4292db67737) (br 185 (k 6 14 0x98afa4c6522e28532e1b3322e5347145d254a6268fd5cc8afb4526689a2e25b64ab96d3350db895b32c7e5c72a18355d16ad93665cc4ac9b3254551fa6898a2b4349e525f67737) (br 190 (k 6 10 0x2ae99a8a65c4d1f434d928a3147e2343f0d93e3148faa4a223f4d2cd1531aa6948a5aaea29b34d4567737) (k 8 16 0x13347cd929ab6a6b3726f251b22f78f2874727ca21ed5b46d6b1f85f22d253195749d21514d99d8d94ee5214a8519cb712553e52a9a1b335145bb66968d2c28d9453651baf1b25b4cd1f5159ba3e4de4a21aa9ccd45364a68510b6d6365796e46fc1a8e28d21365459d957318d95c55794cdd1b9b26289933514d928a4c5b93652747e9a55d21365459d88b3193b94cdd1b871529c9b24552524ab2d653913147d273169a8ad24d92886cb2c8b0d9a6a2a9ac6d6b1f886a2cd926ccb08ba696692dacc626293d0d6b54c4599b133665247c4da37131526693a63ca6d4c94aa77745c6e5dd4d45cf3333029c8f22896c2de62a6b6697a522e9494592a3e29b33514d98688d1954712753e9a53525ac94d45672535155147da49b25105b22ca332ca29ed53a694aada2a3f16692a3e3e8a58698c89ab2a7ca66f91))))))))
(br 140
(br 75 (k 7 14 0x93a75374a45767e9692d5a5635753fbdd0c44e7e93e34bfad63d857a3e4fa652913717a189921c53555974507b21eb650d964d9fc96a26a32d2c69292649fa284c97cb73f89f4bd471b28654d3789a364dd1bc691722e9babc9f47e8b4b13a868ae4358ad9) (br 60 (k 7 17 0x7b304b30b682ea76bac2aaa96b1a5198892a767e10a469266585a9d2b4a959dc4b28a931e5444c5e6628f9355a468575485f2aa8f9ed3a871354b5651c83588e8f9ec8f93eb34ea6466d7352e7e31d439894531d8317166d9) (br 55 (k 5 10 0x5242b4b732e623d94a4bd2746d1312fa1cfe528314a60d2f17d06609b2631b287) (br 50 (k 7 13 0x5391b8f8a74fca389cc44e8cd274a99498a4dd4b16f063190e2a532b304971f379f9379787d4c63e7b1293589a16f2921cc26cb040a28b90ead2bca72de623145b8ae4f8d3290cb4e93e6325e4fa648759835a345d265820fc5f31c498d240abcf683) (br 45 (k 7 17 0x610640f66198b0a9f98213c66977571eca70cca48f88131c9d9787e3fe0c898a3336664e98b1718c99a2644cf660a1c4e93f29652628bb3190e590be598632af29529a43d885599829914e3b96e3fb6426d4a1fc5f16e8b93aa50fe9bace9e14a599ff1e45d3710263c4ccb4ce7e2dcc145c5f22e4ea94b363d3e5dd1757865a3729286aba6765127a1a668da765e83) (k 8 16 0x9b22d5b2eccb44cd909d54e6613b1f27e8a16f3114f4bd1f99913bab16a51ecc1136b3639b34b17614465acc7b13aa54fee213b3344d0e1ecb33053229f3344e526ccdc8fa5e8b8abca4996092f3d8a747c5ba8e5f0fd2f1fdb918d1752863cbc7f5991c31f7118cb8a1c57b1fa714e3dca432c9ba789bb2e7f830afad9971710d274c75994f2f998599834f27caf2b665cfc5e582528f71729e9fa8aa9c9c26cfe5793f37094a830d204c5276669b8fe2ccc163cbe8627e57cc4c109f2be52a52cc9f9ee262fe5993294a7c4e98a94cbc4a6b22ad3e3683))))))
(br 150 (br 108 (k 0 0 0x0) (br 65 (k 7 15 0x29f1b2f73b4cc2cc6d224ca1d98e408f614c90a14671ed2f13277552524855b9d89f4fcaf89d0c1fd2e4f94f9d9a763c6f21c9f25d2f4ee1b370d24487f549692a47f5152f310b1264c5236d231533ac88d1255325) (k 8 17 0x434c71cd2913531cfeb7a7e1ccc74f90d97cdc31cfe495372fade2cd379791cada621ccc74f90d31e5e9fd2c1fd1b0952128cacd143d967292b86d27c7f28d020573fded6913244a5321132b49134513665a823d94ea3869694e4a99884cda489a1a89297592a64a9717b49e1a1971b4ec86a364f87640c4d2eaa899124894e5292b73b27e27d3f4bc4e864fc9dc348d4be6e23489332b49a4499888ada4490a74ba2a99a25599296c59a669d99628d7361d4b11c146996288b9aa4e1fcb354a5e26aa92932c4f93b22d2e2bd3fa5c4e864cd3b32ca7ade4f86d5155e9fc4e6e2a4349124cd528d988892d2b14564a6526e4da36658c515e54b4262a5e2644c9bcec9fd0cb7a9f1b49e622a64a6f1315558e408e615c811cd2e28b330da97266861f4b32344696fb6a8693cc66e0c72051b6913358d664a79))) (k 8 15 0x22cbb69c8f976458634d9bc9f0bb4c68a60d2990cbc4dd1c2764a2875b305298695519b3114da1a6b1f8a88fda5595268a286b5c7d0d264c193cec8f8dea3a5e262770ec8b9db2c9fa3e47d0d49e7753276a1a8a4ee9a9399a25ea3a654d4ee1a23ea7ced2f98c6c628b5d0ca94d6d224f43bd82db6921e5e93a770d24f1f4c68b4b23eacad647c4ed6b51dbca6a8b4f8da525b6725ed45a597b27d451fd53938572764260d4b9fc4c97a7ed9)))))
(br 135 (k 6 10 0xbf32d2916246d2d4be82a8a530d0a198ea7cee6ab2c84263654d4afa18accbca2a6b43145a1ccd9696c642fd5e4354159c9ad0d7365a5a2525f96ecb4b63725) (br 140 (k 8 18 0x2fc6093f5ed063d8c13c97e4ba6c55c7b9494ab293f4bcb9496b25166b4b03b87f3f27eae5793f8faecaa93f3597286a3e2be928bfab959a5aa293ca455e52486b22b4cd9ad144ea4256ae425d474eb4b0da1894d5c5f67e4349757d0ee6cb21a21acb24f6555d1f50452ccda298f35a1d6caca4ea2a3e9c89484bafcaf42a825f6ee8fb2cb2a828fd6cbba1d4c4fcafa1a3e2bd1f6594324e66b2d1f9794152d359c87b3051f4c4ca4fd3128b353c866a3ecb56d4b1591554a3dd0c64ca9a1a8c52ce57f332629f91a3c8af26abe8ba668ca3c91acb1654f4cb52ab68614a468f3574d5822862cb053f4d64a14b659cc4cd9) (k 8 16 0x11b5351b212b62a52923596a79614cd370d2ca90a8294cf429eb112f4d263418d91ba599725272908992c64b131251e4c54d62699c7cd913b5b93565840d04b14d5299884db03434e51f0aadb4b9a6a873b4b4272ce89d451a54a4e51a4ce52cb2869c9964c52d9da8c536aaa594fa09625065b1b8693b4e498a6a94b2c528ea0cc9b275629ac6e4225a90b2d3952e265443c93aaca7228c7132d72634c51e5392a51a6cd042de965653151596899154c6366cca455d3b8dac247e533509d2e50d4a4d942939584b9435292a4d95bac64abf)))))
(br 91
(br 145
(k 8 15 0x2bd1f35926b92b695cc48f8b992a62909bf3b2525144bc7d5e2429b9d847e8a63a532515f1966a4ebb0948a1a1c955b455365dc6cd900ec2998a3d495f57657d0f8d9b217f56e629b145ad8a2d6efe9488fb3a32cd13e97a3287942a55985191b4a5364a8fa6fcc5492373b0a0d34a2a52b398b357e15d4dc9caf0b3a2b349687349c2698e94a6d6613e47a6d762fd2951841acc31cbfb692aa35294d28d5f31a182349b66858b368abe98eb3094b3686bb3645fcecad9b29da1c949466cabe4a1ccc54a4c729a516b6a52bcdf28213647945a0a34974559a4a48ab1c5f9d9be454a157aec6380b234b157b4695b4531d29668a152ace3f11)
(br 136 (br 108 (k 5 8 0x4357ea5a8223cbf506629b15f51537190ad5b632a5) (br 141 (k 8 17 0x4a539265612724cc34d08cb94c6443d2e5a98e5391943ca12b6bf31d66459154a4b15184091552a6a4b50db8b06a698c36a1a1ef1e2ff06a69d45dd1a369192d55aa6ca4bc93396a9a536b294a73174dcc447d962d4a7c3d2d0b14a475468fabf0a78794228d7f1f4d8162bf4b67234931536b24ca6e1b3b16a5491922ca918d662632d2fd1f147a2c6449ad537272f29c98a548752644793e97a0c17ebe8fa8e9791c27d668f9965108d2b5664d96c1264fa34ad2a566651bcc6af24c9e6320bba2c652e2348ca3e869335668eb3266a2b2d7e5252946453ebe94acc59a86cb1671f87b34df) (br 93 (k 4 5 0x9b232af0998cb344ba6247d0d5096b3b) (br 81 (k 2 2 0x262a5) (br 157 (k 5 8 0x549d5794544a5365794ab519a2854abf1792a52986a4b2d2664a6630f) (br 77 (k 7 15 0x131535215e5294562e43d614a50d49e8e22a4bc9eef43117a19278324e87dcc51d7787a4f63143a28ae15d1e86d6c96a821398b90e94cc4234ad66cfc4365243a97121068797ecd21f4722caf1ba4247c8c87c46abe472523196d0f11a5894abf2856733) (k 8 17 0x8f4a54531c8b2328782fe3f5323d0dad91943cbf13696cd033d2d5b8ca8250c9c282b518e9624c8797ea6ccc8c95ab30ad598da4ba6292a1b730b3a2ade86d6c8ca82a5d8d9a2cc98a4eb38b5a28a12d58eb086248dc194f3112e9f3325e938c75854f99d8cb7d6c999671f0a9335279996630733b9850cceb70d52893a3f6311f528a124eb598a9b33578a125c5295eb5052cc52799afd5b5554f5245fc7c5799a52e8e4cd2796c66a60948eaa58ca1a92d145f95e8b8af879292ce5f312328f94b4554157c9c93a62869f45e6322a57e2a5194951f87b3686cb))))))) (k 8 22 0x17e87cec932855b29b2b172ac94aa6cc5354e460d0649a672d049b357e4b96b2914296c542c53598c8428a93b0b658c8b95148127ec4ac30da094146672086d968697c6486b12b0aeb419887320c98d051a2724ce32a59689fc644b90653a94296570f14a4b9272d4c8a92d499a68af4c66a4c496c9c55e8a9f93fa7a4e55d4398c6652097d65392e66253a9452a6b19265299084c682979315351a94dcc4ca6a5369625e3695a4c948b5a6a434392886a5aa112952afc52a6a94c3e2acb0bf43c9690a8aa7294cc53643cbf5c85050f86a433b4b52b52a8cdf049abccd4849b4bb26518c14c41be81a09414c962af508cd49d311292655e66a4f2b8c846e629da6c7b5aaec5a8a2a94b949e32d9)))
(k 8 18 0xaf25a316465ac4c47d3131646498a543a26b308fa6ea125d9a9384fcdc4294239906af21c4ba6c50c7e7624e4693628b2da5a5c968f6a1898af11e23ca34852e1bcaf41a6c9d9432ce268f9c41064dd0d5b4dd1f66a760f66f89a3426d3a9694646aa4a2a27279189da269b49d6abb11b4cd1e24d0d47cf623e1cc5aa5c7f3da6c0e64ed145f1a4e29307b4d99c3fa465da16262269f49c93598852842a4f63391e9b09347e464facd4a07b4d9164289b1c527134cc5d93b2357afc09898b6923559a2cb49d2fd378985dc4ca31465d91e879189b59b7cd9))))))))
(br 113
(br 111
(br 108 (k 4 10 0x2de3aa2a7688d2d151259891b37284d7) (br 106 (k 4 7 0x11f4a90eaf246b91763cc9cd7) (br 147 (k 7 15 0x276a3c75112841274d5a5654f5599d91d1d59e5968f190244a636aacb78e95a1571d9ccdc5b9265591967cb417a4c95e55a1d764f5225944bd5e6396f470832ad0e5c95ebb8ca7204cd1485439624aa9e5ca62bb4e62212aa5945596b3435854f4de3a4653d4762b23) (br 149 (k 7 15 0x5b92d52ea62d68e52d1597c7459c878e8b3b071d96aaec392f60e97632974f28f3b0a3aca9a96b514fd458e93988a62444a8a729acc4454a7579734528a9fa3e88c765e14525d0ea396f1da590d9ec8caba6e57cb729f5751e96d3) (br 151 (k 7 17 0xb755d3b0b3b46a3d5525524b98ead286ad42ba9ca971d23a4dcc488ced562bb1d46cdc2934b575338e97759d3731cbb9da63190ab4d457ad63a2931da7cb4a10af5e8475596ed728e8ca3e2ac22d565384aa4a53a34835d96e63a1c2dd375ea3e918e88b16d5b1068faec21e3aab5789bc451f2631945427d0e4891d57976ab2d57323) (br 145 (k 8 19 0x7b13cbd8fabe2569e4e66e92c751926e92b4caa976a28b1255729885a8f257aa2bd4b498a8665aa296d7d4f4fc5e956594f3378e8b889113d562ac92a34b55ec763e47d4f28a9dcdd312e6224c53f5161a16255967431624acdd0d69d642acb55892a50d3b12d588f241d3d1947d0e44488ac55e08d3c92b1d4ed2223ab113b8ca1d354b51f445155c95511c592cc5ec9f589765c96743147475395892b37435a7831565b9312625bd3c4b98e5bc7d4743853d0e2d4792cd2ea396f1d435224b53b4c4a3aae9fc642563a5ac7c96c45721765cd7cb755d4769d2c32ca120cab2631947ca2c3420c932de9e4dcb7a2c555e554a8a8abbada9da6319455733d) (k 8 15 0x5b90f1d4c53b55d0d04add4b7d9c4dac5591224d9734b8ea1ab55a4a10b552d6b51d3b2dca58af5187549495368912bd3b29aae3a0a355c745aae53d8acdc28e5ba45725d89ba8e5dced5e18f4b276b5a8e5596f3f12b372ee2ded69dcce3a4de63190bd25c8717a26d0ea3adc58d33658972d696cf0ae4b90e5b99eab8ea1b2d09da4caf5e976438912929292abb1224b8979dacd56166378ee4de976b51d6ed7)))))))
(br 108
(k 7 17 0x137454c5474315564f542a6aaaa0893a265698aab928899b7255a82731f4fe82948db97c4e2a2275f5ac8a98a5688e9c9972f4fc26c7d97a264be8e6d8495363ecbd1336e7eb545d278eadc4556ed31134fc9ca871720d3725e4a8aa3a476aa69a9c25d259b8a58aa3a69b1c4fd1f4dcd31a68fa6f575baa68ba762564ae3ab734e9a24c4fd7a5898a52adc3167f1734e4ad7)
(br 105
(k 8 17 0x59d15296534a6cd5255aa3a4688ea54a352c6c6041f52acb524a58ac4c9296a315252dd151e4b59b84dd254b56752a1a8723a9aa4a4698a86ac6463145ad1e26c738416a9ac352545431a952960d475ba7622b434c460c364604f5b95e62d7d4748e2621ab74edc32729e378fe6393e609275182c56eb53044fb2c4fa8c5199660e0c8d95f5ce877514627d3965cf63a06942b2aa2add1b14655b0427c9694289ce56ea185b96263d7c9f658659068744ca360a36a50b72156235a266598227d46b586865a864f93d8896e870cb9e9ac4fa8c25ca128d6e17ca35583528d672854e16e7d4fa54659828d9470d0b7296ce4f98eb58a83b9269f18f1b0da1bcbeaaa9f9e98e13f3d31e2b1114ac162c5c2bd6e4ad3106d5b98a4b48d42c94abd0e468b9c2d7)
(br 138
(br 112
(k 0 0 0x0)
(br 99
(br 107 (k 3 4 0x9156cbc8f) (br 90 (k 7 13 0x6796f1f0cb8fc75454cc5ba7649a6a52c9c8ea4e50d0d4de2e2e52753d1d8d89dae51d8f8529926789ba7c6d1f48c9ba3f1d49cbb2f272649761934bd459f95f4d4a4cf5b89ba3b2f2762d67f61e96cf48c2b74ba689b9ba46b73255a4752326e91a3ab72b58229a94adc7524d9713) (br 100 (k 7 15 0x438d68f11b48e5e23f119e9ec49d175c90e4d94e49c499671b45d1352a8cb7067a4b132228710ea35c8b946d136182753f9da2e45e3691ae57749c59d14c32371352a1446d274748fae65e0558e91d605869dc7c4365e4ec8b8fc9d174393b4741fd2f5c8d252b02618694be3b1f23b1b3585cc5d1f4754614d47e5f355b48fd4491c9c408a142ade26ad) (br 65 (k 6 11 0x13d5090e97c5c978a3274978da4f3712f4d52756849c42add42ad9bc4c475274bc852e8b7898991369d43c8cb89771904dd6e6793e49a86268b93d52c8ecbd1313e4644cbb49e32c5) (k 8 17 0x4ecc315a9ac4d451135697653c9ca4a26c5226ad94e49a745449d9db024bc9d13b3b16ea3605426184bab452a6c3053f56a3b3554450a749ca5e5bb16262b4508cb1d4f456aaf13938a10a159cc35696e6293b2dd4b1316e2dca3afa6b2f8d89da8456942a34be2e13b2f02155ab72754262c4d27276314a3509731737cdc2dd462dd3549e5e1511be7693cf52f8b8a49464ec742763a9730c46ee2bfa3a5dc9e3f2d24e4f94f49ece47e9647d6f1bc92d3d274fe2653d272724feda56ca7a1a6a93cf4938cb4ee3f4b28a50d352de3a93cbc4e66abd96e93c4c2be5e15ac12bd0e24e26c52269d50c8c50832c9950a96e262b1a14b3baa97719)))))
(br 96
(br 139 (k 6 13 0x30d451276796e24e86d9c7928d3d4bcb419e33c87c1c7456ae53b51899c754f4ee7a97cdc4ccbb49d0e2ee5e25ccf5188713ca34be6eab0cf2dc9b294b9518913c89b314b749e5eb524e49e7b23) (br 103 (k 8 14 0x296a3245338ea7693cdc2556f2d0a35693aab07d4d63a9396e48972b524f190cabe8a2cd4b719395c9d426d89d36d560ab5bcdc62dcca5ae692a5f2716393a4a97d7cdb5a83e926338ea495236326e284b556dfc49d265bdc49fa6739a094d495274bcdb8cc4c4ae5e8984ad355ac9d5711d5aade962dcb515e4756aa2a76a31352dd495098a4aef3132ae2dd6a328f32f9b8ab8ee5bd2c9ba3f2f9685bad4c52222895a5b9023aa54790959f63a48a8c49d264096e126ada0c4d2e0b5d362694a5f2b8c9b71b) (br 143 (k 7 14 0x5297aab14118948af48ea9556b75544d4c5558509225292b1d5bcdc186ab579728e89b956b793cb42669a93662aad5f230bb939729dc6497a461dc6b2449b5594a1571d4aca52456eb50a51f4c5559425a85596b1d30c55c9d6e8f0ab1bc8744d4a4c9864a96a0a11e92a5296b1d27a5195643932912ed6e97) (k 8 16 0x29452c9d2b4648126414ab520d5e50a4c7b30cdb0935598626ab8976ab1392ed371771955cbc55b0cdb57c4c97a7a899192d44d8f249a32bd2649baac2ad220bb48a0ca12aeae9996b2736d5f2315ea58bb36e3218a8c89136e4eaf91a1c3149b474db466462e25dc8d1d4ae4e8f0c3abafe44543919468d9b69729e0b5a2cdc5acad19979b61452ed114b55f2f36e462d6af8912d65f3736c8d9b64ccb597c8e3a48d72618910a29234b28e9a88cacbb4752f23abf9434650d19485315772336e4e4dc918ab52c9b46e6e6dabc2bcdb3166e5f14bb1919959762a29eaaea497b2b4766e6dd7c5da46958bd2565ede4c59bd3c9aa8291855cfa49a0c9119e6e6dcfcb1a725d8b52aca155e32464dbaf91b9b8bb91cbe26b7))))
(br 87
(br 90 (br 109 (k 0 0 0x0) (br 137 (k 7 17 0x25e91a7c8da5ecf24a2a6c1abf274fc408ab4ba373748c8dcbe5626cab056434762992655cad2225ea9cdd4b48e7215f2f636a5937374fd230d64dcbd3e4bc97d7d238eadc4e5564da362dc629433726c2ad3e95c665e4e4b719ca7678b74e51d8f92b93a8c1171f9b92e25d3729d9e49d574fca5c7d2f136616373748d6ead056943375ba76534ab8f8ea505196794acb) (k 8 18 0x9cd354b17158d399baaa14d1d66f8f55cbd6755595cbc17ab74d4c557e6ea4c7497a3b3f19b52cc557c2f56e65cdd0d97a7f4f08553d0d2b53e52cec3f98a65a324bcaaa5f1d5b93b4770607d4fcdca75145b94f1d51b3c5b94b4dcb997a724d59614d6c63692a3a569973725e76282b73153516ec1d7d4ba7c7c4895a2c62974d57e568e8f2c18a6cad1d51adca5095a338f68535a5b3e360a0b3da1a5abe9dc6e4a11e9153cad4765f270cb2b4a7adcc52e43b94e9bc75199792f4764f23))) (k 7 13 0x1194ed2f27a53cb91424c9568cc9c95a5b1d97c8cdb2368ca462af239784a9225eadd566dc4c48f62969b73f0955b93e48828a5c67919272f65a0914aa1ab72648eb149d559278cc7c337135ba769188f559b6d7))
(br 90 (br 109 (k 0 0 0x0) (br 139 (k 6 11 0x1771d49cb916e294b78ea76628a5938a51bc7b2dc8f29d3623a939fca726d72a30a34d9227915550d1f4b448cde3a28d4a27ccf5c92d33d4150e4f2f) (br 103 (k 7 15 0x1374bc2f99631a4f1f12f8d96e324b71e52f93ace9104890a5bd2e4e32d467313749eda10ac927d39a28b78e9374bd4157c46c799ba82b718c56a3e428ce5bb1497c9d193e8a3214ad2dc671dca749cbe31527505192a23cac6338ea4193e8e9ccd213f4b91f8dadc8dd451923692a5f2748c4c4be3626e7f89a32237134be4eb9) (k 8 17 0x51cdc3154656c4d4f13751c741bd2f55e4e4bc52c431fe6e51a5f1d8d828d273ec763e47d2748ce624f2f47d1b13725f2747e36952374548847e4ea3528a6a5e27c9c33c6c8fa8c2ae7e5195732e368fa4e27893a5ea0a334d4a4ab339f44a49499e365da4453e3651a4693855e3727af95f9f83fcdd4b57d238f9cc46cfaa589adc14b274751f093c6cad51522955ba3c2acc54654630e47e3657e7f1323e8d93f89a5457d3f89a8d455b823ca1488fa952944f2a292b0e5356148d5f9fa3713236a393a5c8e897c8e4e518295429fa4e86ade26a7)))) (k 8 18 0x5e90a8c94265c4c97a765c986232afa7eb72865ca332f16e4b4b997cf6462ad190a14356ec948c91a5e266dc9c9f0f25087326c91898968f2871dca125e3a44c8f618b3d4c95604732457719250895558e648c4c6052a56b0c5eafa55abe918cb9692d568aab252362c756e274755cc7c49cc32e4659428fa92afc741254d2375f29e3abd1d44f97a854344d8c64b93e9d24e2763a61b159227b411465bc74c32e5560a14356e5e92f55c9c4be3f1d2e45691f2b56ec39689da7ea7cf52712ab991c5c8f891cfc7f16e8e9731fa188fadd132acdba691e23eb744cad36d4627ea5a46b711323d1291aae5ed7))))))
(br 107 (k 0 0 0x0) (br 99 (br 112 (k 0 0 0x0) (br 150 (k 7 13 0x4295b2f3045d9934328a2b54b11474274b192aca428fa305394454d27b6516261993255684be7a8ccec9285babd6d4a8e84d8d69d9772f14ab15ac5c50ccf86c7c8b850abc38b0c912623e9628d0a348a7227c914b8a364a961a2755114a67ac44c54608d98a9562979399ba4b17042a95624ec455a555855d54f5146093aa54c5178e84fa5e678cf24f2f8c9ad171762ee2e7911d5291957ac56b1b) (br 141 (k 8 18 0x1e42eac42e4ca538655056e659831316a4ee32106b733c9f4d85b8b74193f1348c15742d14b52853f19578752349d52b1413e5b99eb589a46ad10664819652936b55bd2c5b94a67c64c9358c92e8266764ee969b19327132af3c84894b193254616e8caaab52ab231922353aa55888ca4638aa29d4e5864ec4e8cf2ed6b411225ab26270d14b2c56a51e46162b5316322c4a38b9472dc5cb3cc918b1989c942971360922246ba2b525296721825bd2ccb45d3728e5754b4e66f135a8afa969d24449ad5926055932d2f1623cc46471d) (k 7 13 0x2a2baa9491b1491ad5450c9388b694eadd0c2b4c9c0ae64d545ab9772f91c352523250a8246582506722b4c516da2ad260c36471113a4d64654d2322d4b9ba322dc97983355a867ad462c664a2dc5ab24324bb9794588c8e1b1309ccf646314c129632515924356a32460c664a16a60c663b17)))) (br 90 (k 8 22 0x1134b48e97a96b8407f23d4658a5f314d865a76a4d5495cb63a5c92d475c31710d25e8ea1a9144c4892e47b856e12a51adcbd44cb953c9c98a2644d7270c7c89972d517a51a462bd3597a3e2e53b18b276784ae5a92c9d6e28cbca5e51add1f0b7a5a5ca733e1a28e24c7f93851e7e9589c3918c6924e9ba32932052e49c975194ecf2944895b1f0971fca329d9e7b135496564de72489378eade2624e51adcb92948e972cf146978b8b733d136ab04db) (k 8 17 0x38461892af4952b448ce142b156e6dc9c91a4a13a56963319690d48e4e2449d4b63a325232c5865c87517b45315c31725a70c7c1069536d869897289b5425aa55186d98689c34a112352c749510d4954a8ea26bd097a0c3d1654a27337899238eb156e14a9aa1a89a8486c64975384daaec515a8ba1a6dcb42b4c58ea6a30d1796a1aa121b196785da547944cdb6ab048c90d464a2ac495919234b51997a3e30cb70369e68a96c644aa0d136a9b625f0d494d513733e4a9aa1a629aa354bd288914acb649535434d537c64db1aa49cd55295a4a8c54950d899b69721a2dd232523aa76a5628756aa858213f2f2c53f47dc2af))))))))
(br 96
(k 0 0 0x0)
(br 111
(br 112
(br 109
(k 7 14 0x13a9984c912b733cbf2bc4cccfa2a6ab397c44889669fcac20e5e9a92d99a570f13a40a1a524a9275754d65a4d4954dc8199c4cd313a47b12bc8b72fe92699374d52d4bd13679492a4d3599655169b1d)
(br 103
(br 106 (k 3 5 0x58c750f48d0d) (br 134 (k 6 11 0x13d4ccac89eccd732ce232f25e65c3c176854d65e9ec8c5053d565535352fb28b32dcb9126ad9a8bb2e4b742c4c0afb2ab52f48d113a8bb1d49f2b50b21) (br 137 (k 8 16 0xbb1ecb3095988a9164993255a4b994329499a96a491353bace4b85a9fc58a566e73262a4a5a9caca25a9cd447522438d95339b911b7ac2810a6ad92a978a0cc4ad0e2819b92f43c9fcdf2ec385356d2f0fe97cdc2e238b32b8b3338b320cbb26c4091c40cdece1524cab5312050e2d52e9d065d9c734f9373d9062748d2d56621536214889964aa7c4aa6d0e19439103352721be3a54e1e7b2148326d2e2cd6eb9) (k 8 15 0x4f44f54599a6f312ba2c8a5d2455d6d3d99ae6515672f1435544e69eaaa6295998aaa8b3350e961969d23cab12ab9589392ce9aa969528e9aac66e4cd35272c951c99c465f1d059979352d488cbe3b230979b9725592a12ab2a6a5456ab9097ab9495baac9da3c5788d4ed653ca5b378ec844be72a38b224d236492f5d9394cc4dd3b54d33b3a545c64659aa69ba932f2a6999674b2722552d5cac63b1f296ac832ece952774b2c63a26a9ba776364d832b29aa773305ca54872c66a5654999a8a9dd4e3e0ad2a4b5b3a1c9a90a5aac65a0ab10e9333149a99566320c4e6a75b13ba9aef374c49dd0e5f0f))))
(br 93 (k 8 16 0x102a399430962854f4d727a47e8e888a29a6652169a6ba246b843a6e5b9572f24289d0489b5d135b29e9b9ae474d7a393724e87d1cd7bb8baa7a6bd1ed637abe0af371ae814356e13a5ea8335514652d4d75595328c8ed0c45aa71397851ab258a5f475453d4fcc45165e4ad465fa424bd6f4dd534ad6d9ea664bcbe97a42d5490a5e650af2765eb89d5a52b79527a49d7e51a5f45266a8cd61a4f52b8f82d572b6a6f2f12ba3a8c5aafca8a6f218e95147cafa6e9ea3f351065bad6272323e21b3749d450815150d3b8ce93cbcde47437c46d6af91120ea623a589dc5a95c6749d26699374bc7749d3eb3) (br 107 (k 0 0 0x0) (br 143 (k 8 18 0x4fd4b16e32cb323444af4b5274a9aa9d4919262cce458c93ad94754e9a9fa46c9085255123a93b2b29258d332e75324cb1a68584ca4ad34a6d2585448b9524cb26acd52d754be6216ecd2ac4e9565b865515123acbc2a8eab1093a4afd663225c912bf03ad84b551d375892a95a23833342c572c8a6f2f91c7454d264d5539793591896d4c752244b5264bd664dcdcb95b84de6b234ed96474b95fc4c116b732c2c6eeab4b8b72acb9d1e6251eb70f0b19d8dea3a5e2ab37514955bb4c515495653155966d5) (br 88 (k 6 13 0xb1a733756d3313e56a744fae43aa6a255354c8a8a55122d53561672548955caca224992e539614aa96b235368f1d12d4e51d4b94798931999414c6b70f24e5463ad525a95a5e8ea8ed3) (br 105 (k 0 0 0x0) (br 153 (br 68 (k 5 8 0x48c64c44a292b1d44c4768a26d2a42aaa91a74d5) (k 8 21 0x13f4b4a9a2686d44d525e2cd4d8ea6251e569394b28d2f868bba5d318784a9ecb312e4d9672f24c4f92e23aaf3b89a466aa746489d89a5693a4690a1b3d1318ea5a91a4e9095689a1a4bd394c4c916698c752b49d2329691a7a97c349da5f1343d3a6a8e44f622595518ea266a859a631d4ad2748c97c350f44cd54e90c1ed239a935229352a90a4a9114ad274768a2cd314ad2748d215aa1e6a934bcaeaa2aca9e8994e4c98ea1a899aa21ea321a93a3a87cbc9ccf5133553a5725a4b63a89a1a6a91d4c52d2232b48d2727697c4c54aa298c34ada630f3553a6123a91a4e90885868b74ee2653497a273f4c49727eb3ced272629fd1d234e9aa6b19a275755953588a5e95a4e505354ee422a5398e8b713a5bced2f89a1e6a9d44e89da4d664dd472752ead9472744ed4d3b989aa7f)) (k 4 7 0x25e96c4488cac968b588c8d271924a96b13)))))))))
(br 106
(k 8 19 0x51517505274c498864ac64996ab12554b8e89996ab12556352e2f3b126b196ad72768ca42324318f68bafc5449d1e4b11aeb22a7313251d5fb062c4bb33c20d9f1d90aad5e2ed1d9385fc7527434accc467862abd515dc8522484bf23a64a1eb129c45d7e5892d2be42bb0631dd175da0c4aa9643d624494e15e42afcb15da2d732328e49c2f4afa38bd58aa68a8bad0d8352d538fc75562a6ab11da8a938359e761771d524b915155acea4cee2e2ed695042c6a39115147e3b8352c2e562b2ab62bd6556d7662c86472b04b8bd55ac5215c88b0bf9199ebb4ad3b579aeb30c99aa3a6b93b33c4e95b64c5d1948d0f22e878ea9da468d22e8aa3abf35d760813262e49931919aebb41848d766bd6d154589a8758ea1e43ecacf19e49c5452d2b8b9269dcccd759c4c589668c8b32fca7898bf13aab43922db)
(br 108
(k 8 16 0x495134ac5664a89a574b4e454cb9a5cc492a27411155c8b3456dea9c3c495562ce8a2cd3149573191194552524b595e887a8ebd6691950d379d8bf50cb732c8c9971f8e87b2325faf4b189c5c9c8b3b9a9e514b95c579464a2ce63e2e4c59888cb349d2e2bcae5414c6561318fafea617acd4ee2f230851f44da357221c4690ecd548a329d8a232b9232cd4745c99b2b23b13588b14985fb351d44d320ea86a64a92348a826b34873a93a4aac55651cbaa2b2b1670f2b65fa9e9ba1a4e656b923286a562630f4352b669cc5ca9e2e4c595c7453a1a8726f135ec442b487232a2aa687af44652343a348c9f63a1970f2cc831068d222494b18ec644aa22ab5c9415c4a593a6397265c75110cb8ec3e26cf14143d192b626668b718abf24b198eb6c26f3b47d4e136a593b52c8d8ba3f3727e39a6f254756ed7)
(br 139
(br 109
(br 105 (k 3 5 0x95a04652ad0d) (br 102 (k 6 10 0x9daca3ccdc292979bc749bc444ed628e8811fd1128a8aac5574109316c3cb2c6955a349b9375891a2c48da2857a5ca1cfc92acd57190ee428d2659372ad624dcab516230f) (k 8 16 0x1499babec912f64d549b92b4112f1913aab099a5cb3ada564aafc479370fa34d84f212eb32dea29f8599630f2829f9466295244b244499664a353a1fc65a75562cc9326e4dd624dd334acada0a5ec928b191366593aab5789b43cec3ca7e2a93a464bf57a4450596578cb2beaa12e931dd3b0cf4babe6e1967d1ccaf08a2aa2a62a6c26d5f374ad9229657a6737267672929d95f434ac56b2e32156a2a329bccc3bd2d7f1d15e5d90d486d226c5795a629625b8736ac935994599a5e6e4cc2b59d26d794368a4fe6a62b26825144eacd373142bd66b4c357e0912b68a4292a731a32168a652ca2ecad2bcb1a2891cc89fcdd2b4bd39c5afa18b37b7a063313)))
(br 107
(k 6 11 0xc51378fa7ab727c2be3ebd17ab30b34566e535691467b286b4c55568ca4a26a49d4440d6e262c74d56c52e6eadc4c51ad3155baec50e3e8998ad3)
(br 103
(br 137 (br 90 (k 8 19 0x832ecad0834cd49ada322d0ea26eb0a1a7b4be221ed1a649627d1373993a20d8f1d276a587d2b57625519658d641232ad8fe0fe450cc828e84fc44c913a65c74fa4b13e569463591f2f566659542d896318e6358f64196e638ad475666597c2868fb2c831ace632e1a0fa5da4c5f639a4418ee5992e28c9f1dcb356d1d3d8b31de76434d62544e92a9aab51d65abc20c7b27264b2cbb408673993b1ec8315abb32d3a9111a3d888a54912a49d27d762351120566b9) (br 100 (k 8 15 0xaf244a92d97c770e6515028698e6b52c358a61ad3e5b926bb10d275375785ca649315e488fa40a7576830734e8ad0724eae491085a9a828eabca94b8532bc3d2440cc6bb0a6aa58a958d1448a15254f8911ac6f1cd7609d39ab4bb2a526cb0ca4e90228a639ac92a7743434e60e6869ad374eccb57a8c9298a2349d11a5691d4ecd44e91a550c7b99062da969ba15253149e59d431ac99a7b0d13ac5a08428ea5b98a811cca92e5229b) (k 8 17 0x91ad9726b09d489734b1269695e56565244695ea22bb054a44ad5196e4f9064984c9263b9075119c489029d5d98b6584aa24ad264790ad205255d996b90ad4c899475123c9962a2bb32d215c9545f172499a45696e2eef2868c74349da08f69b08a2a89b32d2a2ec612a4f6329f65a8d05ca74c7a58551d4959ba465bc9f18a4acdc4d8ae39d14b9126c74193916e91c9463a54751725d96652cbb5ea0c8e2e4c751420eb36f5ad6959d4952ca2d6ca211b45494c531cb6235412f51116f1d3285726e63d047b0c7546971d07d244e623b45328b1408cb2cd7224d8e24d3a8d3783f204ad0c52555a316725663b3718a4ab1c32ae4f31912d4654b434c7358ee23a9f27248a3aaf2a41d66a4b63aad0791cd5a474d24893abd658af4193b1ac4720ccb1f440a454611d368f69eae27523a5ca0c2c682ad2453697))) (br 145 (k 7 13 0x23ea34f48f8ab28cbe9b8ee4bac447d112c4af48556a58419564797c58a42af6599f2bd76b915659852d562594b5dc7d729ba1b630cb8f8ee598a5b2c55c7c7323ebb2cc90cdd721968f966af92cec0b15ca1acb2be3327) (k 8 15 0xab4dcaf1ac9ba963173750e3287a6c09346a6cb98c95eb31928ca6e5c953287194d95f1f04e91155a6caf49c5aae54559945a194b2aca5ace3e2e452e325da8290c766e86ccc0de9b92e55ced36286359673b5155e26e87d0d535c9415463a28e90c9d512a31d13a96aa2b9a582ae862ad1e579673b13d2c545a1ae451d5bc5b4ea2c9c4dd462e5631d1722e48f244592bcb39d89ba8cb18e98b5164f33172a284dd66b99d945316b99388f5e5434dd2e321ec998e6a98c659ae432572911194de76af13354cb35c8a9a66c925d5f450b1163334e6324e5499ba5a325674de76a985cced8b26e971d8f8a2ae61acb)))
(br 100
(br 105 (k 5 10 0x25c4b94daac7d472ecc5023572558eab18f97662a8f23) (br 137 (br 93 (k 7 13 0x2b2a4c958948432aaf1f2833d16e5884e9368728cb7258a0a06a613a408c5969be7649d6ca8a3e1d46d40881147122968911d5f06f11d2d4486d31e973b0ccd69ad3435b122c657e24810754953b439454356e6b2feb633ae0a6aa128a328ea9ade49296b433144d542a198a1909c5791262a6a35a888724e3f23) (k 8 14 0xc547d3318a1dc5197d2699cec99a3e47c9ea3e3ba4d339d98c0be4fa4d028698e5b0a32e5622bc91162a38f88924d774fc5baea3a9b6661124f8fa43a748115f0d629ac59d6225d8a99cac06b50a86b12b82d4d63bac4bf498970d69da6e5fa4e667315b62862d2c5b4989399a0c62a3e589574f4ba98aa29334d1065f8b71bee6a5d6c8f96369448a5a6e895a444d352b288b14cc86b1452eaf1f4ba6c2f8b54489aa4a5aa32a2a767a4345e8655aa24a9aee8ea74abac63e09d9a96aa289d3aa5d1f0ad2a4b52fd264fa3f3f2c45aa2666cb)) (br 145 (k 8 18 0x11ecfa3e5f9032b5ad3713a2fe2a10aa322a8727d62cb1cc832b69ba4c5057e54d115884524e7abb16220c41d645893f3d4e97aab256235778f93d4462a15e5188d4393ecb4ad6239846a75062c5155588ca748fd452d2227324a9eab2af5dae42ee3e2ee569b88f9ac5663eadaed374ac83162ab5cd8c8c919a1a6e2bc49ac48766c9a8d2c1ddc912363e28ccb2ac2bea2a0cf6573b05d9625ab2c5d962bf3163327) (k 8 17 0x45444a8e99a3e4b8a4d162aaf22a58ae45262b271494de2b1d13b2e52e514da1558e90a5c92f194ae6628a42a669d44831a3444a67772a73b27f1d1d452d4d8ea4e3e24d5347d3d11d49d6a42a2447c939fa9a4ed2721c93428ea6d588a0a72a49733b15ea49539dcac52657272a29bc74b4a6e489534cd728ec7ca0a4f0d8ab2c2432547e762ad729389d2eb79214578d2489d49db145053944656a4a869ea6e86a269a089a2abd6d58c44cec914772611f4668b334ed1dc293b25b1f436ee2242a6a1abd132b09d4b4af44a4b3b15b95a4b27b489ba932b2bf33445411969b8a32c44dcbe562ac90cdc918fcec2c851ced3311288cad25428992752132949484da4956ab914995a1b2726e9ca42a0c762abb))))
(br 91 (br 105 (k 5 9 0x4aa243ad35114748f92bb7aa616d2b9ba7a2fe8eb114d48cbf1ac958fa4c89a561ae46bb) (br 93 (k 7 14 0x13b47c1ad065aabea594b57d371032d2b69ea6f19a6c4c57d4b89a4e2bd1315e812323f15f8951e9a5048995f4d64ca32b15e4ae4e25a8957d4b4dc3485a3ead51989da41228154d0d4dc738984095e438e713b49ec93a3a2ae3f150a115b50d953d18f792a21dd3757c343da6ec547c4343f4191c3e95e157adabf453994b869ae262be7626b5b4f64f23) (k 8 13 0x1331152f51f95b35592571d23e8aae43151547e573b04ba1e46accbf24d9a10f27d665fac51520d7293c8c408e64e61a52e6e142b326c63a4cbf28ac5a6e5cccc2e55331e575b58939139a297224e6e63ac67a21a4094b56d8e6b18e56ea69bcec63a472b15b409ec9b98e8690d48acc60c9356d8e2066e86a6d8a4ec9b146b52c68eafc2cc9b8e95b2d0f63595a51c8e3f131721365f20d1f435264481225995b1f2fd9a93a4e460b991c7d258a91d4ed231239d949a2a4e8ec5656ab))) (br 85 (k 8 16 0x17f232ccbb22a5aa6a27b5b2ecabd1e772b13e959665da2b2734c6685164699abc8ab34ea9589e9d5a62e4d35dc7c4754b4659a9da4e33489869155c8b10ea48a3c832fd2108d54e3e2723ac7d628ab3423ead27d0f58a2ab9232a1a2b279190d4cd192329288958a2b1d07519d154752619c9f23b1f0ea8ea1e4fc6562cd23e28d6286ae5960aeafaeb5114647a865fabd2747425d2366922579129da3b1f11d2cd63330752c59a544af58549a2a4e8ec542874549d5e8ea76562b69ba43232eab3a5f2b20d1d22a91c9d7611232cea2252b1f0958fa4d472eda6bd) (br 94 (br 105 (k 5 10 0x8cd153754c5195a958cb1ed624ad131f11d8fa4c47cf62891227d66bb17e41d1c26f0d91966c5) (br 93 (k 7 14 0x894552308740919232871695b0ef2310c8710e83a286f21c8217d56632b321c11cde12a36a0cad2d50e4fc8caa2253748cd3130b543a328aa1f1d2320895a942da9029d246369562648d0d4664e9103bc4c9548646af) (k 8 15 0xbf24cb14ec43d62b9162cd49c27cad48c56d6d622668e9ed4b142a1ced2356d260f24b90ea312eaf2fd8a16a96a3a56a8c49ab68eafe3e21a9b8874e8aec51fc5793e9341c4c17e9d17ec52471f06f1ec56d6d628f9ce260a5c653b99a3e8aa56918e93b13948e56ada76c5099afd8a89276932b69da571f17ea0a47155793b119a8ac435a571f1395e5494465691c559a48c234b13d84e2592d464af3325a24646274b18cc7c87c5572b312e508284a38fb352713e56c4d261198fa1c52cbf8ca1a10e51afe3eb92332711f2e63a3a9221e4914fa57134e85693f1310e449671d1464dd19475264fb344697eb95888fa5686b35272565aa1ea0c762acb))) (k 7 13 0xa5a66adb2c4daecb30a3578bb2fd7266c7c8c91f9d9195791f66cf49da66918a2a764fb2cbb5792366cdc599968c8cb26c5c95ebb2ce7648cbbb18b34564f2b1633aa8e5c97695b4c6288fb2cc72ccd33393347c57a7e40a6c3ca7eb334cea4cd2bb1859a669aa3f3b1d4428aa4aa6aa113a96afc44a46b534d761369cb1a959a73d2ec4b89b5accd3f13))))))))
(br 143
(br 107
(k 7 14 0x49a0449cdc17caf1bd53318872bd2617c4f21d4645686ab0ab51adc66d8b4fd5b52c408cb3b4993b5dd764384c51549977372065e2bb7b4fc44932b4a044fe6e6516b2ee6e7313f9d8e7455b8544caacad6a48894098e9326e63a232f2dd931325e262bb2bccd2cd566496ed3)
(br 136
(br 103 (k 7 15 0x9328c25cab43d4628e9626d26cb196b3137bd90f52ece1595363a98ad7379f94b43c9b2bd6643cab5dccc4aafe65a6e22c2ad2aad9777b1dcb34dd5e4744aab29ed153b9f8cb4389796219d0f4aaaccb2ae8aaed721474553e1b2314623abfa6ccb28e6e2e4599d467246bb5a94b26eaf1767d2e49ba9653a6d9313) (br 100 (k 8 13 0x4bca34f5214cc9dab74b16956ea60a95a93aab51a672b10ea59474dd4ba984eadec2a1d464ec8799899a3a8723a9b49b2c56cbb2accba28a75fd3710ecb1a63a2bb1d1a54b4f67628acb24d1d4ec194b58ea76ab3e85521487454b52de4390a4ed6a5e97ea329658a6e5192ecb16a5eaad732309d4dcb931e764ed0e31ca2cdd4b5b8a2aaf699789b99745584a294565cfd4b4ec2cb459faf2b0c742eccb4ee8aa5cf4514c72e6e33991c4c3291e535235c956d3) (br 91 (k 7 15 0x10f23ac1cdd3926f634fc8797e1124594e9fd2caab32bf4ed192770f55cac2ca1e2fc4de3a989725fa1e8908b66972a75581cc874ee7e33aac55abd2626ecd11258ae5672326648c8b8e88a9546722d36254ab57aec4758b22d4b4ee6e52d715f88e8f246ac68b0b58ea8e4612357a84b55dc4c2a97a668bb428a2cdca744cead3) (br 85 (k 8 15 0x718c8f31d26695a462d5458cb344dc9bc747b54e46af13748e2a4a887d554525512b934c499465991d28ca9966a39474b166bf28e9794659c650f9589592e632329b9cd7328c932ce764748c91a51ae4af5d85dcdd7327f1952d3b4be661974755cbb4dcbfa6e58eae254cb29d0e16a8ca559132d3757c74b1a6e4388725d3757cec57cc42733d1f5692a7453a90f4ed1d5aa2acd0fa66aca1f62a125154aae6464f555515a6b1) (k 8 16 0x162cb4acbb25d1334c899a68d31c899a634ccd44cbb5ecbc699974729a899a65c8d337898b2cb32ecd312ea3aae69cad855ed53318a344cb32ec6f34d3f4ae7614689976af34c2c546898a325d9669ae45895e53a26519a6cd5ec8c162a3cad4ead9722465cad411e9558a4e5ca34bf5d8bf4d94b4cd532fc4e63a5c92b16b1d334b958c8d961462f4c52bc515dc8e268713b8e90eaa9533393ba38875d9a617643c4c598bf89976af1234663aa38cecd15ed35ea4c2c63a878b11787a11ab12bcbf28576499362e4932bc9b598a123aa58ce3aa5c5eafe2699)))))
(br 103 (br 145 (k 8 18 0xc92ad61a2c545ea6aa5c3ca5a7a2c53d8acec5d9532eccb4fd9215ed3cd53f9c8b7196a7176c72b6a599697b88cb1acb91cca32cd0f2ec53a2b39b48c943cbb26ab2ce6c31315d5c68a4de86a39715e69a31d3744eca4dd47978cbaba962ac5daa6cdaf6c5cbccb1969dc4d4ba894b13b32cb3c1a26a5ce6c31d166659256158d3145d9975d5ec65cd4c2cfcb984699296d14b5bcd463aa79359d8c8a6e92aa2ab32cb32ed5e30e9bced4b1ac1ad1a5aacc9b98ebb2a6cb899132be1b590b35657261caf4fd0da2a760cb4cd87aee0caed6455b172f52cc18b8b2eb2a5cfe3b19092ae51358b12494c555462ee2beaf74b1772f137aec4e3a29e9dc766a14697aacbb32d4b44ea731) (k 8 17 0x1773b2e53104ba6ca32ec9ccdd733369ca6f49648b91762da77375a856d0d64ac69ca6c54e6eb9aee5b130a38793b5a92f2c55628cb31929693b879569bccc9b99296d8c9da9298d4ca996649d3799d2ca9a93435d93759c43d194deb2a892d439354fd515889f92ecfabb19586eb432cc87a6e96d8ca3a4e9b896d14ab4dd26274ab518c3a4f8fa19674b13f2ce329ba1e46706a5a761730f52f1f3329652d2d9894b50d3ba8d4d96274a5a86bbb0661d779d93ba9c3c9daa64fd5954553a5ae6c93069794552caccfd6327697d769226ccb2969dad50f98cdcc7aea4c5764dd4554d962a353a5cb6271d)) (br 142 (br 91 (k 7 14 0x3589da4d163dc4d331729b4ac9b98e8aaec1f6462e4a752515958da56aacd308b5398a11253decbf2973f11253a2d5355844b1264a32a4aae5617e97aac7b22d532c693d2d3b25a5fcad6654c91a9696d1445a969dcdc8aae491a968797e96ace261234568a48ea655a1c912bd762eda6bd) (br 88 (k 7 15 0x5447915192a8a2ab518a951235134aae4599769925a2e5133c86457946c8cb552d2da8d6448d565fa96878669565cc8cbf4dd0f468ab24cc52cd3b44cf2334af5a8c596ce4559762acbb32c3da9a36d1497439375159a5cc64204ab2e4a9cde462e566a6b4c1978326a3e972ab1961f4b955d442e6ba32335a8a573b91891a27514ee7ea69232473f2464bad4c58c9a6614c55954d13baad462ac9) (br 85 (k 8 16 0x2a28cc8c449273f1123fd34a4c5449d964bd4e5f95e4da743c8e24089d17d223495e2457248ec252d2ba489d8c994464caaa95e8a9b4a6a7e43d3b1722fd9751466467d051b2e7e21c7d11943a76468aab4d30e6449724554d4fd3b59c25d46a1d2cb3a7f332cd536594b564cd13f22d0e4bca35799b3925e9b97e4388b3354eb90f244a725ccc4335712e54e2bd3b199194b50d15296a9c8d7664531246aade58925aa5b24a5d24c597248e8b19958932eda6bd) (br 76 (k 6 10 0x314468f2a71ae46a34ac2243ca9e4697926b309146aec525519da2a60ca9cbd4b2a35927e62c66461513154723959364ed2f2a6acc8e26c9) (k 8 18 0xb38f254d3fa595352d375844561f5189cec59e762a68795d1c545134ce9a95a2b2f0d251a5e2ee2644cbf4994554d961454e8fa5a98b51a697b5ad4b32f06296a3544bb44e7644d4b14da5a764d54d89d46c20cb9ae0d3f5454dac853a1cc532a9baec21caf51a4c5dcec5768a5aa6ecb8cc8caca5ea6b4c28e4604edee46a33d9872a7470a391c4e9660ccd13187a6e57c4e7629c9dabc9d05c97e4692666a9c771928c8de46a1e46a345864a32a7958a18b59da1c4de769325a9ba77532560874eafcad10ea3a2a26a9a6e349196684b88744d1a21cd6388f69d5cc8d960df2f0ee3394e4dd2e0794e94633ae42246b4652e51b34df2316a5fa468c85a9dd2719c972fc5748897334be4ed5e93598585535a8891a5494651a870552cc935a91a910da3d9232d46d489128ab24af5d851973235349dacda6bd))))) (k 8 18 0x51aa6bf4bd834f50d146589659ec64576b24296a9a8cbb1a1a4d46469a4c9565e95a9ed462a2744ed64b12ac2372ad3a9aacaee32b91325e8ada8cb98a84c89d22a8b5453f5196eb98c9262e45cc650f65d3c5c92215e62ac6a2173713072b8c9354561f3b2e22b771c2b222d6a5d4d3f9e8b897a49b568b56d4b4fe4a31cb996849a649babe6a22cc754c5b926af315761532750e9babdbf0fd772e2a995d961975baaea1b362de969dd14a2dbcc7162b90b94c95f350c74c8b75798abb08755d16dbaee9ab1ecb137498af65cfe7313146a5a5e11ab92ad620ae36a34af538af5d90d23d8ad3)))))
(br 145
(br 137
(br 103 (br 101 (k 7 17 0x1dd5365d7f4fc11ab9274814367e23b3fdb95f52ca35fea64757f15d3e312b2cfd5327ede3133f5051d16f5fcb651d4f4e970b9359513e91d57e8659d3d0f165408872caaf4e89f43e1aa723a12eaf275634f87d43424f565189f439f83b92e4993fab2a2a32ec4ad8ea62351959cdc6fcea43752c9a1e43e2b27) (k 8 15 0x14f49c51a5c97a1ea707d96926c71dc518e614643a7d0f8689327d0625e935bd451deb65c9aca287d638a317ca74e89d48891514d65cd2c5156fc39726389d10caf28e6e4dcb92d8c7242a2abb37399452e4d73b10f9398e245874bd3956ca297287c9c469dc86972b7358b916e91a590f12c1ce1ea7b1cb74de76b32869d94354ebe54e5e43553a78a9cb53b12d44493418934ed1a5ad3c96a969d88ed45194469f6f25a889672f6382a34f4bd8ea99f46b25f31153a7a5f0d5b96337e87a745bcb64e1315cd0d5ea775110ca292a8ca766e20c6b10649cdd27106b716e939bd5ebb)) (br 136 (k 7 17 0x4ac579425aaec5150ac693fbba96c92ccd316669ac4959a621ca72bcd35d84ed3a54b125195e5fa1c9714562a9c9334d92514616a6a29575dd274be1abb10d5da8a59a9cb95b855d5fa2b0a5aaed635b14e4994f57d375d85aa6e90aed8d0b99fce45a92a62cad620bb2c4fa756148521a3e972b51459b93a86b15933d) (br 100 (br 105 (k 4 5 0x4dd635129c284ad86a6ec5) (br 101 (k 6 14 0x9f24cb91025ca1d770ae579273703e8d653515194e86b5ca1b3d29c545213e979484d650a8686aec10e9d2f4a162d431a491a28a1a76a62be6e50c21d4d2f6a3795c89ad061b15) (br 93 (k 7 17 0x1429ba1a7711c6715e3b972a72569a8a095429a98a8a728ca84912327d40945206c2314454ab799b87d63a1ab710d31515ab8ce17eaf1de6e2e54e2847729c7d244215424c92262abd6e5714e4b18a274c7314fa8685451d959439ad14bca876118b6f17b4ae830d3586b1f4a2aa6c522b0d4090dc4a1c5e9432850d3b88ad5c86ddcb735a7c50e8ab0a428698e314a150d0d142869dd0293) (k 8 14 0x2d4852242b4af1ad3a930a7a18b9274d610e3485b5150840d0c7d1024e9aca149ac45193b52c9dcfca5cae8a5155b4094b4aea627b41868af24ca72f5574ed2b9b87b56d2b21b4b41810cb12152739d14a9a049d1214ed2737242adc3516c51352e5212830d56cd6315430a3a29726b9d818d4e9b98f6f144bf95850a4c6b2e50d3d87b1ac63cad063150d144ad93e35d0cbf21a545394668a25919484828e8be27f45475534355e232c51d4d25dc752753548a4d1715)))) (k 5 10 0x8c89345274b928a24ea69bb140ee2396f51a9951a2ac29baeca096a348f24c8994097315))))
(k 7 11 0x1978b50c8a97665cac53a8e62b4d0d505270bfaac43aecd35e8bd658b951e631d0ab32d72438b32ecab058ae5675b17248a6a9eb2e622e54186b3cad956ae8a721d9ebd9159589cb34514b55ccc67b11))
(br 137
(br 107
(k 6 9 0x4993b2d6931509339902c534c498439275125f5b5d89f584738aaf4314b5b36326f69dc548aa7a98aee6e169525128c993154f68ab7)
(br 109
(br 105 (k 2 2 0x5150d) (br 134 (k 6 14 0x5152d11564b129ccd44d53943e5f5907d64a6a11a64cbe6f4d21e9697e6491a1a589564c99ad0405bcb5593e91a5396699274c54b89d5f84eabcbb3159311) (br 78 (k 7 14 0x4d53d26b154ad2f0f23288a94d933708acbd9232623690e64d4a2c744dcbd93410870fa20a3a62d355b3d84298a5494ec910a62a64539925792a81136b14bcb44d90e8d2441cd2e8a8af2456662afc2da43cec91a0ab265865ace6b0f) (k 8 20 0x25d9e5469a3aa767d0ea2151a9129a46a7687b346688d1d4cd2c8834650f324d6264a9324264896492e96abc64ab4fa11c8aa6a7dd791d4458a4dcb4a6ec9a18c91d4990cd25485a2c4732504c90b31d444a08bf88a3b45c58cd0de2ca6b45be862a5c2be3a4ca231915e5390ec943cbfb7859192879ac64a5a879f58b50ec225d0f324bfa999496acea7aae9c95f3250f55e764b44e65b3b45521a98a2b25198e85921e6b07764a1e7d21e9f97eb310fb38b259df66a54ca9c44af9925fcd51db78c943cbfb08af20c8b2ecb71159da229a92a7d19a590bf2ee229db148ea229aace6e730b12655918a4e65b11474a28c52ce6f414b88553497d051515b1d6493f57c64896cee9a4ee82316224ee3b378c939564c90b39dd061e81))))
(br 136
(br 103 (k 8 14 0x2e53d4fa3a951d4514c72e672c6afe52e3a5da0c4f4438fa939c94b56c6bb18931673b8e9414bc6903a9f4eca593b1d518b91731d658c712a4fae41f6929d2830d5dad4266bd658e64192d52d370f653a96a0a5a9b32c9da8e7212d53d96419469f52ee20e663a4c6388751b073b0b93d94ea5a5aa0a6c9ba8ab2b2e3a970f6cfa763584293abb98e9bcece62745931c3dc3497438398c24ba24992a43a8b262a744e972548d662a144b93a2de1a7d4d90d1f44861a639ad26172589527d0554e9942e4a92c4fa32cd44653a4496275172b5172bd6581d59f4e96b0d10d2a9f4639ad76c9) (br 94 (k 6 12 0x1534ed2f2bc6695e2e4cd659464997626a9d2e5459d89da4c49a76a32ed6e56cb32ee5f3334c2be1a2673b4be8a3254117f27a9a6e4bd5bb789724cbb439a6c5) (k 8 14 0x4bcd3126c513926f2b97cf45dccc55d762ee669ecec54e5aa2a1aa592d52d0d5aa322f6a5ce45ac74a9cac5aa32bb0bba98b586d6d8a698ada96a9ce44fd464d8b9539a72b2329b9a6bb9e8a29729bc749ba97390c65f9665898b2b28a86a6e95aee66b70b52858a698a125cb534d622633d2cd7625cd32eede25ea12d4a2a1a5c95f9b976b799a7c52d2bafad6a993f979a61a47d2e4a332c97aa73f34cb8d367a31429cb14d9732f04cc347d5158a5c8b958adc9fa8a9daa64e94e58a4cd3ad853aae1ed0d49d539787b15d6e49d6c9d8d74d5d93f1434d1772ee1a2ee8a5cadc56d3f32ebf8f17695e0d6b27e9a85bcfd4da287d2ed733b21a9f8ca5c949a2cbe66c9)))
(br 105 (k 0 0 0x0) (br 100 (br 142 (k 8 17 0x13f13b4867e97ccc4ee7e2773f588b1c98a9cfd8b512ec5da8a515376292f99d341de7641965545965d93615357d3750d335dd9c2eecec1a66a8cec276ce2752e438b3d151999b2c5c98e287454bd3a4d6f22ea6c8e4ec5b1ec5967225ea2cb20c545392d5352aaec2468a4e98e9b3e8a34d4a0c94b21945712e4895e16a9f2657641936b914649b1cd617759cb79dd4d370a73996c6b20d4b0a64ea6e9b62b3c59ebeb68a298aa7acf3b5cd3f4ae920cfa2d0cc59b8bd32c2bd8aa1cde724dcc56764231c6cd879ba8a6393b7918e4ed268315) (k 7 17 0x5f21a5b25a10a3a93a47b3853d2e7712c534dc93a184f244fa10e8125c934dd8a5052d5949ba4e1a9b18e292c715e4890ab9435366b15e4889d2e4579270d4d9ec102af27cad2dcc72e457a5ab2c353635a0c1ad0226e6e26d3a13a2650a9b24d8e28257a6e1aa3137a0a322bc96a6a81232553e8650eeb913e51906c73583b90e33906810fc6ba18af2f61abb)) (br 103 (br 154 (k 7 15 0x4dc17b7b3dc3c13b498793958d715465a9b17a50539968b94e56abb1af5ce5a4babf5b276a58b98deafa6e5b9968d2934b4ec9d9e483969414ed4b1533731c6590659ae56a26cbb2eaa8cec9d9375daf4a1a772d28a9bb2e1f1d) (k 8 15 0x639731918b2d12d4dcdca0a72235498c8ca504bd2c56abb14d46abe5e9622f4b126d2e51519a0dc414141abebb5ad5b9692d12c9b9bd8c25e8aba8ea1e52a16ebb1023a92e4690d5ba6c91a08bb2e4b313a9b5883d96eb32ed7b0f13bb7945a8aca276932dd592725ccb4cb12d3796e9b1265ba66a8d2c4566f414b8578e6599965d8a94b6773752c4a8fe97a749687da5966c712d5da6e59ae56a1964da74732e5452964d89cc715e96b16a58c74de7665974be94ba298e4ee6e6f12e574a59973f9b897a294b4ed795958e932a24dd3f5e58e5cade3232d4b18f3b0cea8951276761753b969977d17a2d565968a2ccd4b4dd97592765265a5eade1f1d)) (k 7 12 0x2cc5990353515612e43094621f3b4bc81b78a8cb54b5050fa98a4d353f9bb1454d61516a2bb296959965db1e49a6a0f6a2a4cc51ad2b2ed6e5ad35585452e676464b95165f3313b3230f3c93b2dd0fa097e13a9528287e756b15)))))))
(k 8 18 0xab50d374c53b08798966bb26259a2acb34c16f315d956335372ed7a25eb5cc42dd3659cec2ce77273342c57245533938b11633366aac167155c8b16698a5daf656232b117a9f09f5ea7a9bccc9dcac8a9724e829e62a3ccd3d4dd3b4d49dcad62ab65855d6c58ab6a3cc5a7111272e6568e9a6c912759859af63a4dcb34d459cce7602c662b94dc9b99ace22058ccd7293cc4558b320d723ed2c9da964ccb94eca3d2e622969dcc66e50d350b94de874726e4dd9426d2ab8a6b3392c7596cf16e558ab18c65ccca34b96354d3328ca92acbe314da4487332cab678b72ee5baaebf9dc67cdd665244ba2b1151c9789baaeb3226c6c38b1235112aced9a4eda6db1565b9a6d7))))))))
(br 112
(br 105
(k 8 18 0x24cb121cbb15ac3127224974991d54d1b23a86ca56217a86a9a88a3a66a5d76b7162474cd2d5774728e4e44bc752b23694a1ab7588bd2b427abd2530d4752e2169a26690a5d9ab716ead91a9f2ccb55dcbc94a5e3f9625dafc4beea5296a4a8c3169464b55bcbca6cecbf2a6a6d959aaa8bba282dcad2d5764a6732f51e5a066adc9fa987ba4d345699a9717e6696e58ace3b1f06590a58a53353350d4490d10d46e52a3ac51f52c3c12b4295f1b58b5cdb)
(br 102
(br 109
(k 7 13 0x21a526668c90d2951957cbd474fc99a969fc7c2be728ca924bd415298a22e4de5e972948922246a82a9a5f3fa289c917add14c5152a528a9ccfeda4e425c7b9c9522829dce54b2db2862cb6ba4e51904ea8cc34ce5e2669fcbea6a3cb6aa4cd2b4b61b0f)
(br 95
(k 8 18 0x46d11555214ad2709693287891d144cc452d4d51d8d95c8da4e812270d8b89b05f2b91e9923a2662281379531dc96aa24b53d4463686c5c536229aa8296a3a86d1c8ba3290a1b27498990e711434cb4389fa46451555519556bb13913297aed2b43e365590f398599574b56e55833b0e4b9ecb797c6c2922ec7b4cc6c8da0553adaef1743e3a2ed2b47497ce49192b9fc6c8ec8456cbb4ae3690c5c2652e2894b0f8892f43cadb0ca38ee93a4c7b0fa5292a295325b91d4acf6ab21e48c9cafe95a8f2f43e36570a3a39ce32214af46d572dd112d28da6690897a651b2de1f6d24288c4e1ac512f8da764ee1e4e62e32c3f956b74bc51d2b4997697c6e3245d1949d0f8e85dc6d1d156619768ec3e231f)
(br 101 (k 8 16 0x2651e1f89e3790ebb1d41bd76930bb8ea24274892ee425163a88c7c23f1d1323dab4834e886a229d3a84752146e5e9fa75371d5279991d1d4835888fc7533448992c41670d5064e8ba1c918992c51f8da426f5dabc93a5a8d8be2731b22c8ca227f8f9174481ad2e43906990834ca2c48c8641a3c9303e9d52e9111f8d8ca4084652e91cbc7f86ab44c91eaf12f8da5a1964257a257624f1723b1b2428dc6455535918a2368f65994b0d58adc4751e45c7f2bc6314f20e8631ae689add7615e5495a971fd371274dc88a328ea5d3aab224bb2de661214451d55a5c9dabc31ade3f0f) (br 91 (br 93 (br 68 (k 7 10 0x9b95b8ba5f1b29298c3c2654da4cb4a2a6a1258a22f454dc912c4ca2146547c8444e5e8e8af8790f99897a8643a6f692ae9bd665a5050f0af1dcbd4b6b699cbe42313372b271484992b698de5a344e370d) (br 145 (k 6 14 0x99c351d52513464b3b6ea9a931b11b4c53545ace96a42bd8af2f52d86a27272268da4f3724249e1a8cc5d1f) (br 166 (k 5 9 0x25e9ac6d272371d0a3c6cab54e5e9e95b1c5498fc642935330d378da5b11) (k 8 22 0x1394851917a8ca225bc6b8e8999089916457926ad1f46b0bc531868f1a89ea6b5950521125391a4569625ec64a21f48f20c88cdc97a1f135266245d2f0ad1f476178d6478d4868bd8c9479608fd2539adc744f65b1115719093d6d511e6b245e330dde93d4bd2713988cb5190f28cc3424caf62aea5aa8a2d46b1d0ea485194296aa2cc75e5249a9178c89695f2f868b0d24ad4663a2647988d6f4221b5b088cb6b69cc5d13139adcdd1f22e8fc6d332f6d1853a9a2f0fc993d5445a8531a55a3e8d650cc34786322d075bc290f46424d3224a330d25b11b4913236aea7a3153d96c442f65e88c344dc8344d32a4c76ee97169978c54f6228ea3289a6218c3b2bd534dca8a6f318d92d19d3d4cd1346d514c64244488c6e3e9397ca2aba9793943c794c56988a324bc8dc5d118694515465594b52ca90cc63a6d)))) (k 6 11 0x2be3686a32c54e457a7a146c51d636435132f23686a332711b5466e47a2e97c84111428d3474b8f698c3c87a4e25f1b23e4243c4b9671b48e3243e231f)) (br 135 (k 7 13 0x4351d11951d2d8d95a8e84ea5d1d88c7c25b114750d51c8ec7d2e36912c50da2f8a344c998994188151a1c41d4c1f53289911568bd44546ab098a7f1117b0d4768e4451d8fb0c4c53fa3ab7174b8a4cfc9fd6c519064dd0d47586970992861a8e9b44451d618c355c7d1e21d2123c47a8c61c6d12bb) (k 8 15 0x8981e53b2d8891e265191a52f56a8647672bb162445354b4a2b1aabc351d23b492429ca6a96a1a8e9c5771b0c39791d8dc9c0de8f2052723a4f6231b0898da4f0d44d7646d0d62a8c23cad0c596c443887e319271b5dacc4e5118d9399088dc650d93aca22f1d436a20a362d6c90a247f5465e46d0d465622571b45c90c451d8f89c8c32ce5f2149c4caa236a660998ba7a8fd149ca5b35316431b24e8d956a98ab979394be2f190226b6999424da641572146eb68f9781e50a4cc6e2e2655b0d1453153d9684e68a42a6aa4af2b798b178d8ab9986f57cab4bd218fc4576af))))))
(br 93
(br 141 (br 107 (k 7 14 0xa152491a8ec0a22a0891d5db128eb22b485d4885a497222e67a5eb7a8e853154db4cb44891718cc32dd2f33c4de224de5b47428b956d1423c8d2c59e23d5633e2e33cb399e47a2f235bad4ad8a24b9722de9fb0d172dd0a2dd6a2dc99444af6299f21) (br 134 (k 8 16 0x10f4e9235d2d6a9ab2a3d4497a23211422bccb264a34e911274aa43caf2fcda484bf32832d3a38e744d2844853b113a96e1732f27b2128d5a1129119664a32879469d25f215ed149089d96a8e22f7754d4753523a892143c87d1ca3b3c518cf54d0f53643510b797acf33172bfa28adcbc97ccd4754496a62a8c5eea8516233d232cca3548b348899abca8a5aa2b3c5a4b9a8af299c3d3a2332d4cd3d2b3515ecd44fa224e89f4be5a146978784fa14ad5787f12f42d14b48f236a3291cb4979414761f215b8b49336d44d7ec5) (br 142 (k 8 17 0x5baa463d5eab8ee5089365a229d13a6452b4dd491d65e25e67a767a22f5b4a4bca961266594aa2ad4f488a82569d6422652d444713c946242358f2cf49c67c3d1a5fd1433c512cd52488a2a42cf25f57145ada7b370aba5aafd6d2f90922a29471749ca8a630f4ecd490a624e8f24bd27089ad9671743e8a223499aaf42928897b3197a8e2732f4b8a9cbe4624ca11ac9722c9b94249a3c4ad1f112269b972ad1574ae22716792393827d4647a5cb7172a48e2cf8b92d2f5494e4b91135b93e94a673133e1e13e88926389728f13e49a46a35fad44b497a9b212d44b4b597c8c12e794896b275b92f2ad7e0f24c8994488628d6c5695eb38b82245ab0a975b1114b8ee5f90c511326197e1ec5) (br 136 (k 7 12 0x51d1459cd460e5226b1a4e98d276ae54c9f9a9394b6564ae7ab51454eaba2dd175a94512eb532294adb219a8a3a7b1711298c3e5abd09e2429aa5a978b92b2472f45d1f5b89d2dd212146b1755e2425aa5c892432d878932ad7ec5) (k 8 15 0x69235a5564a92e424d232de524c972acd145b97249932519622e49967a9a59a47350b39aa8b1919e5989d8c9574b448872abc7c2b63f199a9355168e4b64619d6c4ada8cb5495162e25e878b333e332d24295c7c17e67c665b4d05197f2196d165225a8cdb491243574ae7ab516aa294d4c4b39684c50b756c4ad252b4b025a4ad98933b6a333526a87d742cd594655a465599ad149791f9aa7f4d1418f8b58bcf642bd25e43cbf4bd3d909212fe462f464a733d8b91f43c5ba2e8797f219a8994bd595a4b325f4d14d4490f4cadaaccd48bc8c5654d97967199690f47caf2fc5fa1e25d2f43d235b8bd2b45696f2d4f5358bc8652c5))))) (br 134 (k 7 13 0x2b74328ec320c6293a274ee25d4223d31092975e889cbcbfaba8c14723c4d4ecb65e30d5e5089716c892858a9909bcbcb99895e4bc85152a12bd574859e18d6b54c89a42cf45c3baad2ead242678af1d485252914b844aa28528aa8a45212434312f44d0a90cc57a25e89cb48ea532112eb0aaebba444a6426d62adc4c4974f89087725c7389a748d6794328e2e12e48ab56ecb) (br 142 (k 8 22 0x4b51126465a745b93a88996bd16a28a9cd452116a90cb465a747915a5eae699abc6a2e699a272f444cbbb88f16aad28ccb288912f51227251a22c511e65a74ad222b5de83cb14ad2225691e65a746295a9111796aeea893ab5d788b2bd2d14656a44629e456a74cbd08cb10e25a2657d6f262425cab4792f4569969dc2a5c16a97518ba4788f9c8444af4e922974c9965f2ea888651d53a48451d14755689cadca32b5115a9b42ba9d484ea2b4ca9a896942a3444ad252b75a9112b57b310b68f887486222c52144d960cb899434389ccd45d97a229d0ca4453a30c844bd0ea928a9aa455a2b51a0ba7747ca113a56c4443add6acf) (k 8 12 0x19e9d16e4da1456e5e9f996a1c84a2ab2be8ba516326d4c44bd574ad0a51a429ac449792f90867c666a27f1933d39586524c53f4ac4ad3e8b94f55c9b19994973774b8b727d75274bf9899f2d88ad48f865d46425053556531224b48854d53344c45499692f0b29f9131112188cd6524a5b112ead4c51125248663358caf41455bcbd3f50e5a2aea3a6f2d16a21d3a97039124594b9b446897a425fda65a898892d4e4b515344d1fb4969a8a8b21223292233f9a84cca3ad90628cbe9fa269716e569469f9b49fcd632c5))))
(br 90 (k 8 18 0x8d91e4dadd778e9aab111b458e651a7e36b142ba9cab44e52f50d5b212166a94890cd6362b43e8579ecab4e84b9ecb72ad5a2748a2429d4ad5d2149ca42ad4f89d2b65f35888ad2dc5b8b756c842e68616f5b2e537998e621d2f485064855711968af4d4c90b392e9b9ee662bc8b2185f22cbf3187b3587b398751ec2bcf69f4192f485571127696a3e8895e278ee8b83b4591b44cd62732941848c8499cbd1355adc419112227b4b92946d6e21c951ad5e20ce625f3b4451f55ab63a4c4a94a420e96b7b03196ab3cdb) (k 8 17 0x2b42b962bd12d2245f5467e2228ee0d2ec51392dcad62a5a8ec7c2de424e95a16919d2a2ea429d88921444106871ad598894330e42ad968a94e51b0c397a4213e3b9ed0f11152358ada525d908888f6970aca91cc88b0d0ead0465294e92283252c356a542456e56b163a2942a4d62b74390ab454cc390a5e99c6c3ca422b552b786b3c5891162a3a86afc252cf90a3299a3e5184ba4f2f4ec9792f90b3c4eca4989294854ab186894a668f895444c967855902954852e9d06b4bc30d524e9229567a6651a3ead8eb2c0a599946ad30e5a22ecb4be1adb)))))
(k 0 0 0x0))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro c p hlo hhi hp1 hp2 hsym h110 h127 hr hb
  have hpeq : p = 104 := by omega
  subst hpeq
  have hs : Sym 105 238 c := by
    refine ⟨rfl, ?_⟩
    intro x hx hy
    by_cases h : x ≤ 118
    · exact (hsym x (by omega) h).symm
    · have h' := hsym (237 - x) (by omega) (by omega)
      rwa [show 237 - (237 - x) = x by omega] at h'
  refine use [(104,true),(133,false),(110,false),(127,false)] hs closedRoot (by decide) (by decide) hr hb ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl)
  exacts [hp1, hp2, h110, h127]

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3

theorem omaChildProof2 : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3.result

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1.H1 :=
  OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
