import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x400090000000000000000000000000000, 0x15c764004000000000000000000000000) := by
  exact (br 95
(br 138
(br 140
(br 102 (k 7 13 0x4cd0b093224912dca5b8b0a4ccdb2b08928ca50754494ac14fcd48593342d17210a14689a284fa24caf25649a84e2308a353cdf23d221654a25689e1461484934cb1c14e5d4894126a4d388aa534da29caf3a8a6924590ea49a36993e99d6e55514e1d1354a1fd751329329d42d1) (br 70 (k 6 13 0x2ec24d5328e3646d27999964c49eaea9ccce1613f5d89b1c4e6668598689acc658f64a91e4c94a6a922579b24cc9960cac499fe4ccdf609326a94b21) (br 106 (br 96 (k 2 3 0x9cb1d4d) (k 6 15 0x4fd2b485610c72cd134af0a90a64d113284892269b2b0ab36d63437cbb3e90a1bf21345334d17430a68955326ccf4890399f45d638fe42946579bea1)) (k 7 13 0x12b2b484c718e4fa8490a642658e6fb444c851966c112295a852a2aadf68974688c13668e28cd94fcf4132c718e9f508a1688a157489345621624c94697b1cdf3652a6d0b3609426c89536826b046d9e9d416259a5e95639462657624295a55b228cdf689f405927cae9429149c6c24e7b394bcb11227f6384ca12133aea64a33eb1d212cd7631d214f4711b94a97582a5))))
(br 104 (br 132 (k 5 12 0x30d1b0b5224b19b906459568596661b5c535514ed354888fa771b32cd54f935a39af13) (br 68 (k 6 10 0x184a514a5393e50b3489a1444dbe95a444891b0fa489431366a8c4be6e479fe8daa485a362cdbeaf) (br 180 (k 5 9 0x670ea1b56249b1ca32bc3aa364192289b7c51975534a346d116395e20c911d50b29d9aa9) (br 188 (k 5 8 0x7545b34a319aaf23adf2566d0a329d9a8d95e46d8ea9) (br 84 (k 5 8 0x10b2cc9587f89a36858ff53b34af095b2d132ccea85962c7) (k 6 15 0x4ad6355d3f29d33669fc959b41d4936692a8b13e852448d98ea319a48abc9988ecc54f4f6168da26df)))))) (br 152 (k 7 13 0x22ca90b12a4a18ba16c7112bb060a8c47582af334b6a3a8b92adf8598645cdf4d59658c30d9a5accc66cfe570713f58d272ee564ad96618959865dc446696a6fc1e671f1be2d54137d8e273332f299b1e569ac4c85a26d7) (k 8 15 0x4f8d92bcbb95a9e85b5c4f966236d91b2af474cd95c1c6384ad343ecd6568ec7c4758e9c9399a8abb349cb1e571318e4a92b45c9f2ccdf12f30d3b4adb260a560e167332eccb2c2888d923ac14acae3e6b81b23ed0551426ba9cb1cb0a732b89d5463911224955498232cc34456118f1b0c123cc75e69a46f126a9795a489266c24fe232b8f8549324ab0cd5095a5586519334ed66d906f2651a54a6a32c992a4d94ab049ab7e0e0a32ee6f174ac425423091258946c34ed0b6b851d713a9064fa728eb1c4268e4f84ab65af351335a9521478da5b596389929cb54cd8231cc19ccae273d))))
(br 132
(br 137
(k 7 13 0xdf032d9e59cde666f94728e9c95acf2c636a9048c7d0b142b1a4848a4c32c734f922b152848ac50b13250922d959885a5582c70b1d24df2d4c7488ab334b531d3ebf854d252733451b1d5da39aed118e2d45ab1cdf588fe2c51227a4dd3f1b27a4fccc92c9c5ab44b367850a54b54b4cd6c94f350d993aae4f4d96f92d505396a8cf8ff3337e6e304b33658f17)
(br 125
(br 104 (k 5 7 0x2d55533448a3a2cca94fc7c6f9966ac2cb10cb23d52cf) (br 144 (k 6 9 0xa691a8ea544a9f4aaa3b6d08d609624a8fa5299b190a89fe91b8aaa1f49fa66546871b3fcb35d8cf42daf25) (br 154 (k 4 7 0x12749459bfc8f16256926364ad4f9531b29345) (k 6 15 0x2248d2d5aa51aec5be5e9db7caf1b25da16a1839b04d92ee66b18bb2b50b518c12d4cf3642ec9f28e4a8c95ad51ccc3233451b252aad660e65196a9f4acfc4f48925692aa95aa9))))
(br 107 (k 5 8 0x12127d1758d2715eb1b446c96a608b5232d9519175dc6c45cd18d946c3) (br 143 (br 141 (k 6 10 0x13307b4fca533e9219f6351d3f9eaa427ccd4991919525285761ed6930506c706d3547d29463b363251d2a2863eaeca1d1e4b210cd4f9865358d22522d1) (k 7 15 0xd5a49219bacca49cd2529c832437324e6388bad6d54bc56a3345152ff1aa88b1d760f6b5aecb74989795b494fcd12dd57330ab99b0c18f4918f172332134666cb0e645ca916654cfc3553b92a32a2c85764846fa67173459615290b7d2761d0c6593f2ec8b49c5356b9fa4e9ed8c8bdcd2649d063556622edf0a75dcfe870b)) (br 104 (k 6 13 0x2669bc2c7f4f4a713e6fac4cf052966af33499966c7286df8599661a5e28459d4327e9a44b0a51d4b0b2c4cf8d9ff25) (k 7 15 0x99a7c42d4a3d982c7176aa99f21139273331aab0d0d7618f3333d9661899a6e4e5aa47c5c294cd1f556255aa47c8435576b30a1364bb5192545d37499395993999b1e164eccf4ccc39784f42fcfd219daeccf30d33938b1364589b25d9332af439faceae8cda4a7c50c3eccd3e1470b365334a861d9d17211226c976244bb498bb335393066641b1e362ed212cccb50dff19))))))
(br 111
(br 133
(br 156 (k 6 10 0x20f254645860e9e83050353356268c9134653f45c5c56a6250a26a923222d7b305634cc60923275be26c7) (br 159 (br 153 (k 5 8 0x11953c51e4256a2e549470705dc85472b556a29aafb) (k 8 15 0xa5564459f74729cab2b4bb0ea5697641d1d15e3d9d4ad119a4aeec658f066314e4852d21abb2f85dcc52d47cfb43853abf0d254c74d95e4351f938a492b1f4f49ec6507436c64851d4b49b2bd2725b63d18aada58921a8da4e912b42faecd9a9a4c2d4a929e3a21a931ad22569f646c255269ec74ad55831c35171dc46d1d86a325f2928faa4a75dd0c1b29526296a9e1aad85dc86324642aeaa5dc85f615f212ae0ea3)) (k 8 15 0x98d4c9ec5c98c348988eced3d494d58b91f44d8e688d5234cd31a51ab47b286a495aa3a961b2d056977534ee2e63889125a395aa51ee1a24b5327a6dcc754e630d0bb98a829dc5e4f511691ee1a29f0d45e4e7da0e8cd14688a4aa4d18f828ea51ee5a9eda54d8693d4ee0e8cc6c46d1d68820555499aa51c1d1944e2e44d8f3312518252a0c294a9419944991651906a720f41266a18ab27a82671275261a92a3260a468e21aa6d04a0a8b272a3330a966adaa6cc6aa11325464a2a9aa09473566293c35760ab98b4498a4f0d22e8dc1e3b21)))
(br 93
(br 125 (k 5 10 0x4751b12599a8a8ca3a5146a927338f94593acc2ae4a8da32a2c8496a424964e2a489296370d) (br 134 (k 5 12 0xa9354ada68f6544752258d60d792a36f15263d1d3d5289324b531ce7f1b) (br 140 (k 5 11 0x15d1174d667454e5271b29c9aac72672132c3562e59d0c6395b1b) (k 6 15 0x484c712529e7ea29499089da0473514d524e9d8e66aacd3524b2113156942a2a6e55aa450a4ac79989aa2f334868607d40c848b31d9620cc70c192c86371f))))
(br 83 (k 5 9 0x8eccd0d48539099a4539476425492186bec96a7313) (br 108 (k 7 14 0x8ec7d2546455c348ba4e929634763e23eb355ccc54a428ca4a12a9b33426ec350e3aa3aa4b72861a434c72a454a0d478f88c92a54a45394951d14758d1da68f69fc35571b112284b52449559859ce51b838b560c4c54a6a2d5662c2b3434a911a66a1b5558cea2c50d2a458902b3488b32a672fb) (br 88 (k 6 13 0x2a4429528d1f424a9fd4e36a18ea999667dd1c4f4fa929428cce44aa4a1f63249539464da46a44608cb244c38b85591ea2a447db0566ad) (br 68 (k 6 15 0x122d12548dc5c60922b321a5466615250b0e7e294953549b2848b344a98d93f4351766899a4e89acd1746d824344fd528b91b86ab51d167479687dd554790c7c27e96aa488d448bb063f3d) (br 158 (k 4 5 0x304b54b4689475aa724d58293) (br 163 (k 5 11 0x11b18cfb0a51d4cb20cc12b636598b37d86598f1b1a259bee6693) (br 143 (k 7 15 0x46d2128a908832b532ac8c1549218cd94418992a5495688d436e2aa90d5253f8e8a12b44a21859952ad58d5519c3fa0d1d2bd44868c18ca5a306aa45c6096ab356a3a4d0d14352546522246aa435172a55a610b356aaa3ee3a6b19661856942994652675) (k 5 7 0x8cac6912322c8eb551668b98f3924a68c742ad66ad))))))))))
(br 108
(br 153
(br 140 (k 6 14 0x142589b4609731d0c75c922509628d162599f41356d175023690a46a422351d4f54214e7d4f56245d2b48572d52aa1253990a6db68ba93a8a2565d1b6ba5751a5567a951112de569aa2e9098ecd) (k 8 15 0x2226a982bb30c58d47b6a6afb08d8fa1666a3b5509c9ec998d9aa0953dc6c59b54b78fa168bd249ca4e2ccfb30c354fa354c15c942bb5551d8fcf48d987371aaa19165ba222ae36599116193955c4fe925cc6c969522567a59c45f72b04faab214d4c71aa50acd7661a3a1aaa9a36a4a732b4d436a5a3eaaa9c99b2115346e56aaa544e52b6a956b37dc940ff45d6cc133e565246d4ac88a56cf5489ea5ad51ab2b2ad35598b98b86092f4452ab363c4c0d5a4a8525458a14f52555546075142674588b24d3f2b28c4f5168da1688946a927292aab217d845a172b45e262a52145c9ca4aaaa8a8b618495552c4e695195371119ea9b45073459821e8a157b556707))
(br 141
(br 74 (k 8 15 0x23c9da5eaf99e7b22661c1c89226c111330ca38399e235821aa479b444cc38397c7b33cc13986d304368be3d99e609cc9f8114620d7230d930f632928abc08d2afb2536919495213e83dc1c588d45f1b44c9728913ecf28aa1aa29ada53f19e83ad29fe061a850d75c69aa391a1b4fa30492a334d9a836d347b33d07868d72bd3b1aec350c939fdbc1f661d3455cf6566393d1b66a3ee2e4647b17c1474d4ca24619473f33e1b270ff4c899a38ea10a838ea4cb0c8344e5652522a9) (br 90 (k 6 10 0x2a5534fd174b47da6e8f854d260e8989f45ec2a11424f93d8ba42712421c549485354f91323e7d4091727d432509b2eca34f89f8b8ee1ec8f41cfb44d52b9) (br 102 (k 6 11 0x11261d242a692fb0a145d2127e92b6c1c54a0e63c4c4f98f251425b936579255e48d4f89f9087b2358f192d661a6e8fa4292a5626ea324a9354cc39f8bb28c88aa59f0d) (br 106 (k 6 12 0xa32e2a488b2c8ee495193688b2648340a272b2a2509725a53f41d494c8535074c9435120ec08da96d664b0d24a42a826091a4cc8460942c717286a6e92a5641a0f17) (k 8 15 0x594d52131d252e4a905cd34f6264912e4a9448b9b489f0891953250a2cbc932a9838a12e489aa59f0d1515a61a1273f50cc14e54192c745089f28c774f582588732eca35485190abca8450aa4c1459072847122532172fb4dd0719e83c362e042cad17509328b11222542246b223e7b25a22a961a343896e32932588448ca992c61a31cb8c35425b4b72c4a1436320999e9073ed139ca84509624cc345098319469b48c8a92e430d42589525ccfc90a4a54c1d69868a8ad30d8e885264258b2b130471284b94651a7514d4461a30cb3bee7a23b75155425c9621ed072253243486a841074d41d694451d8691d4e642992e486aa50a7d)))))
(br 150
(br 102 (k 5 11 0x1f72547c27caf494a323cb72a5122173f3d99f0d) (br 90 (k 4 5 0x11f24e5dc944099e4f952b9) (br 62 (k 3 4 0x17ccf2c4b9) (br 106 (br 92 (k 3 3 0x67c345d9469f) (k 6 15 0x24d3f1061a9909986d844c89986d2486abb3d032916b3868da8123467a44591c43ec55c357630a4e518fe890811c55d4864ac1)) (k 2 2 0xb919f0d)))))
(br 144 (k 7 12 0x4cc9d1f24e8f96ab32323063e97888c7e56305fe8b92b45e86bb0d5116a0a2ec18ca4a6b9494ed7550c2ec892c56667c961a50d631673f2f68ba7ea383c2c50d254664e83a3e27e67c9d1f95b0c24e569c9ae54d632cd161ae66a733f55d4654451cfcb311ac1938cd0ce85cac5cce44ab5d5e264a32cc46b0576fb) (br 159 (k 6 13 0x8ba4afb4ac31cb38c8aec662e167198ec2c8f95b4ed1f6185aacc57d0c932dc49966ab15ec395859d84651765192a3fa3e8bb554513e54ae45c95192c35f6302b4aa30d475393061727) (br 162 (k 5 7 0x10b4451d22e9a9671931c42ea22228c9aab3578fb42d8327) (br 147 (k 7 15 0x282d5133394bcb70b1c34952a69a226a69a99e28c85a5492ad5666707b0892a6a64c96663aae265d863c951d45d414e6169d8a69670d45df7510da639522a5124347da54b559abc2ac8324d0b11abb0e28c96ab313d59a2685a56561ab3d4762e1665793e5ca3f2b2aca342d8e44e6ac1) (k 5 9 0x2a2b1c5d352cc3ecc38ba6a59952af22e534b35bd637d9febb1662c4c133626c7))))))))
(br 102
(br 141
(k 8 14 0x3ecd14647d9494ae268ca2468a428b98ea523292a8e5693e8ecfc4f95a8bb042b519a686154565296b61d49f2b67e60841a1a60aa4a127cad2c2409a28690d908c196cad131f15a9c91724ca1ace226b2d131e4a27e55a7c268c23ab44bcb1e3231d3f2b63e2a28ea4292c1c51eda9bcfe1b0b23e294c11123ea7ea4a6a63c7e4a0fb21284adc5df61d489286ada3e5c6672b113490894fcd46153e3b94aa6845a25793ec84536f2c6b1e321829320c5b5f71756863a64894645b5374953251d1fa491247e333f86aec4d9191163ea2449a272b1258ccfd3e27cc0c944fc66424ad371f693c962e25e894645ed45a4a32ad29244a32a1868a32ea88c3443546a1047aa713435468fa167dab552cf)
(br 150
(k 8 14 0x869a25919ea92928fa1a38a646792733e8e14692c3486a2ed54de162d290922bb4fe3e32d4d4bc68cdd256848bb54ff9994721a98ad2b0a430b22e8ea2668a4b33daa2438a3e3556d23cff4dca4c4d1f44889b091347d5a51d1f42e1a752c21aa9cc5d21989179298e2c292a870b2d2a4912bb47ccf868a1a4b0b29d1f68d4458551448f68e90d31f124fc308ad1c8933112b2b6621eab68933c90abac1ac885a3e67c342261aad346d214d8599e8fcc48f99f0d34552227312ba67c967365)
(br 153 (k 7 14 0x44d3731c89cc495a6b1f3ec2be5663c948b95663c644991285b447d8758f98e525373fd120932eec644b0e9fcc4fa0691951660aa244a44448fabb1129f31e4a1642c9224693eab11a92b553731c7d226322164994eab4dcc73fda321) (br 156 (k 5 6 0x12b0eb1318e8bc6445e26cf0cb4646a98f258599f21) (br 159 (k 5 10 0x1f6bb29ccf50c8fa8e93cac6090d1c4a7286a9c1d4d354c190c2cc3) (br 162 (k 5 7 0xa752467c3431e1667a3f193447d986a1863c650d5d90d8599f27) (br 147 (br 103 (k 3 3 0x4ac8cc4d0b) (br 133 (k 6 15 0x545410c3319295ab0a64692629b8ca8924a8ed6c484492b53244d34a68d244b54869aaa6da48bb041fc8965982a9) (k 6 10 0x869071350cb18892952660a872b256a1a26ab256fb21ac3119436762c75b5950d14165ab71f9588bd451f56df6bb))) (k 6 10 0x14341e1a559ab0b2567d94d8590da887fa246560919436c6bb13b5da8e95d5c434d54961646576af14d49616c7))))))))
(br 99
(br 144 (k 7 11 0x29499b055165852a7e60c7e364cd6693054a945f11a96b059659ac44fe3e988cb928bc962a5246320be3d9071b8690da8aec4a84324d4a12a7b17daa5988cb2d464658214a9896660a6460ae5199289fc650d47e3625719476730b) (br 150 (k 6 10 0x10d4ec58e164aea6cb12524a5cce6164ac7f1d49f20e7b13152899826aa4b1f1254ee1a8faec495134354a2970a162d152525a69831b) (br 153 (k 6 14 0x23e8ca4ac16584f91655946c1899664896a9315611ac12a59659ac489a4a68c2c5aaa2bb2268f849c4d1f4969a21d8b3fd1317eb647d193d919544b52a49dc7e7e0fe58c652544c6595654c7d831b) (k 8 15 0x1552f2bc47d7658c6d1115e47d6944e36b511b5d96b5d0b4d351d938a912b85c9e7a1278ca636958855c7d0bc6aea21719494b9aeb04305964f55b4c4b55dd5c65946598b120c7b304a38d87b4c4c12cccb4982b7254cad29132cc12a4929831b8589d9670d4c5255dd449597647d0d858132a52e50a5aa4c2ed3d3da0ca31418cb06374510d858429a28fd1448dccb53042a63e8cd4c489a254a4a60a8e373f1824f4b946e265353d4fe6242e5642e320aea831b8ca4a98a14a92d57739))))
(br 141
(br 97 (k 0 0 0x0) (br 90 (k 5 10 0x9567bec898b990c7c8b2c50b15a67a16a323e0a98fae4a128cad2428bc959e0e71722daebb) (br 87 (k 5 10 0x22490d34a50711ad2641871224b990a2e2c4a351c6bc2d2ac12a4d1) (br 84 (k 6 12 0xfb23e7da945354b0d090d0ca3868fb9eab69b9338f93395b3c4a94a28cbb42d5a2ec7dc7d0b5cb04d1) (br 81 (k 6 12 0x14335d399291615b434e46b9989cb3d4b3519e7dc5c4959f2124a8ba7e93c2c5c8a12e53d494bcac690bee2e17265d144fd4a3b9125cc852d33e1a11248a94c12e53ebb) (br 96 (k 8 15 0x22c93a4c1c632329727308caeccb10e662b4bb49a26419194f4b9398cf2c42055d428bb192353d14747c814ce324ce7241a26ad45cac24df60fe458e6cb126458932e4892c4e6fb95a5432c7f33d5a5d9725b8bb0bb56a2d5613ea0a9aaec6445d853d495622ed4a49439b2c8b4acd42c5329c94d1d4d52363227696899a7e3285205121cc4cdf68591b194a9252351d0a539a7c8ea5573210cb929762ec736b925264a5254ad2e5f717) (k 6 10 0x21a991a4b90ad45a6a4f5254f96933e1a5ccb427d1742ce4458ad1ce1a4f90d6aa444648952919428f60fa44a2ea54c94927f2533daa294751f440a157321)))))))
(br 142 (k 5 8 0x3ed4f4dd070af4fe1667a665dcc42e5373566755) (k 8 15 0xb4bec4a8894cc953923e8592a6a94b190a34aae44951249562a8832ce69c9533312a8b0a98591258abc44a8c3ed72265390eab992a32bbc6858beccb4ad0b1728513227d7244aeca9b6a345c96a159265132513342d1319176b946d7427c810b2853548d8c9794e4ca2ec559fe47a2d172a42f35d5b551534995664a8d448892668f99e85c64a94a8712545be664ce3e858895ddb499a165ddf44aa4a46539b28996a4d34d989b42347da3e7531ab293e4d5c87d94d4fe3e6bcc51223e891024fae64b2d)))))))))
(br 101
(br 99
(br 93
(br 134 (k 7 13 0x499464bd664b72a2ceba4ecb3458cd92a2f272769ba5e8f91f9595749d2b47cb385c84a5a8a152b34c50b96a42df2e6c194628e7624e934b51f1ce570f13a6a849d8ca34b84d8ee50b7c4f1bd1f43c87a8d4b1b) (br 140 (k 6 13 0x831dc4b9ac36a3a469aab30b11353325d316693a4c5be4ac9937c4ed762a29612a10da28499469626a826d4639a66a51ec974c515669644e89d90a36b9) (k 8 15 0xa99028bae29ad849b4cc8a9152cec32b26695d2495cdc296364be2a4b51522aa18f9ab3d22a4da669e92d48458c54b1aa4d513e4d91acd24e8aac6a195cc40fa9d1529ca429693aa524eb395a7a9b92b48662b912115d4b4fa9ec24184fab0882988752c9e54a0c296a9481429210ea7d335321215993698a65aa272a488b84a949ca4284acd315888512743d4a9892ecd13d52c254219d1b4f51d0fa42cb430c857325)))
(br 138
(br 140 (k 7 15 0x14153cdf4cc574daba93299a7c2c4cd9aa438d28ec6a42592368fa16998d1334952848d2953e2c899a7d6e59dc44ed334fd549da6623f471637f8da0c9ba7697a668d9fe1fe9d3366a90ce427d322746fa78b11fccd68a672b) (k 8 15 0xcd9a8b295a3b392650914b5051d4ed094ceba4bd394eea62a4549323fd64a195d54546aa556129ca573713284ae29a8a90eaa52c49d26695a847112a7daac7c265534cc27d3319ebb13aa906b89695668e52cd34cd138ea7204ad753224d84a12a44cd6497ce6573d12ab98a1256c24d86fce49fa9a6a0d24c83699b392cac43faa4c11611fda64598295116a19584752a3e9429914a5998235d64888fa50aa63f3110a5196627c834750f263551634f1ab3d237372a24f8d54c63a87c4c88a432b548cd2148312b22d9a6a90a2dd4a5096675152509567f25a1f4750d59a36ac5324cd3d5551d20e12d1))
(br 133
(br 89 (k 5 10 0xa11cc991d46b2329d0a93049d93a1290c7d6f07524c51a764e1a2849d5a68f2de6f) (br 96 (k 6 9 0x23f3d11f45d335ccac9e890ac2959588ecad3d5ccc4294d63f8ea46899424a32c52a234955cc944855da3ac6274b94c4599ca3a4865719) (br 88 (k 7 13 0x10d4b4cd2a4b5aea92a724ad3943e9a4ad19c99394b50f4270a21eee27a4acc4878ead1466d22569ca1e4e68f4d5aeb66d08f56e8e23cde5f1192850a4a842a7c6f43d264ad0f398ee37d1f0df2b1a69f43842a7c2f13e9c93c7737d0f518a31cd1944c54a551ea5) (br 92 (k 6 9 0x5150f46c87a373914a10d2a54a3d9d50b2d10a4a92e21a616d57952c841f49952a66a689f43d2e9d) (k 7 15 0x8793e9907b4cb449510da694932a7a3e8868e53d1852a23c9b11d1ca7a308a2951f6624c4ea434934baa425c869044ba55529d13a558850eaa99892ea107525d52a310d328a33e899cad0f4a9134e9392564ec3d56a5)))))
(br 88
(br 96 (k 6 11 0x2650913a5291b1924e6f91f8d88d2764224d324650f1c92543e1221e90cc552951211b5358ca7a4652a710da0db19556ba3aa5a59) (br 89 (k 6 10 0x24e54d744ed45451194946d939533912795a8e9ccb43a92546672df2569c8ce2492b2a93b2124a899194967309) (br 152 (br 158 (k 2 2 0x4b539) (k 7 15 0x2968cc9d2b43d1312587a568ca268bccc95a1e8992b4b4b3c3d1799e3487a728992b44d19486678313366a8a2333349672434853350f4ce4379276a5a262428bb454f466676f2768793989892c3d21464b4a5b1345e6626f33139391a92122ecd2197534cbf6525686a327fa2f5b06b23ca56886d4a9429cd4493a663368aa89522356d334ca9bea5908b5cad610fa35b44b996a4b1f)) (br 173 (k 6 13 0x11947d474ad3943c8d88d8de9f43d2b49a7627d394ad0f9988cccc8622c87699274652f1d50d45d0f51a948788b1dc49d1b69a1cb723d4a5f) (br 180 (k 5 9 0xd110968ade4aa9551256b38b9254d14254b3d1090e4a91e4b92554b1f23e2131f4f54b19) (br 187 (k 6 10 0x4b5334ac86c9c86c3c49d1b9cac6aaa564e54923719a390d1164394d45256a244d2745d0f29e87caca3a562cc6666a5) (k 7 15 0x12b43d1323254c7c9cd4449d2b466733d119a2a4296a1e89a725254f4dd2b9990fb7947b2889a669f25b2b43c37e326d10f20e12518f88343d39a8939273099e9472332b4e50f2669eaa2a3a7287a94bf4d)))))))
(br 78
(br 153 (k 6 9 0xb90b35ccac5ccdc5c8b395d244fa3a95cf495a8453d72a49421722a5093eda67b1f2728e88ec9d2b45eaa2dca58f88351d1d4ad662cd4319) (br 168 (k 4 8 0x292b0c7cc108da5b3d5489a66c348b916a1) (br 163 (k 5 9 0x14a59d744cb054515d59ca18dce52d21adf116969194c8a7d64553e8529831b4edbf1f) (k 7 15 0x50c6c2e475286722547d5553e8ec4c8dabaa2a5b0d0ff498fec1a372b1694b5528692a8c9424b4975587d45d72534d352ca2a9693a5b2b3d889c344ca2eb94654a20c96cad662568d92b191328bae5831f1454752d869274e65646d1737c93c3c86cb49dc263f5b))))
(br 158 (k 5 10 0x49d174ad1b1826f860aa63613554c9c52b7d1ba891ba28a9304d596893476131f) (br 73 (br 163 (k 5 11 0x242733fda2b092143d374b0a92ad4a49d2e60c6c96a42609672b44c4c61f33) (br 168 (k 5 9 0x12528531344548a95094a14a98c3c8325d56599831f) (br 173 (k 6 11 0x1274c52b45d0f09a434cd30955b28cd5a469aa4c121b2d4271a55496caf4e18266a124d182878e460a1261172869d4aa3064b1f) (k 8 15 0x47c95b064361e9ca944cc7d5c9ec97614234cd4351d9092b4368a9ccc4c12aa9288bc3d4f98a32484c1424cd10952931435525c9826109a43d0d4a9aa1359a418cd8e8e63f8d0df989664c525608a1294b92ccc18f9d4465be9591baf913a7895cc525878a5236a926252b35214245ca32c1266a9a268de9c98983594963f790a79d4a7a263aa7ca6d8d3929f0f99868a331f44ea606587c7cb3a5dbc4c50d5486d5094643c84c7d5623e6d2a6d25c8a12a4b94b823666b93d92d4e521425661b5192358365)))) (k 5 9 0xdacd2ac9528426e9ab4a5637d2d26e623daa496ae4c1))))))))
(br 96
(br 144
(br 92
(br 78 (k 5 7 0x2671941caac7c999768fa16fb12e4793e318ee9923299966c3) (br 82 (k 3 4 0x13e4092a4d) (k 6 15 0xbca044491ebcaa42657633a5a8e89914b5dccc4fb3c25c935d90645c994f88a409531f1530b4485571a24a7daeccfaea26f21f68ba7c992cc9a8d08d8599e12543d6d44a363e95)))
(br 146
(k 7 14 0x15d53485216cd204294da96885a94ab13eb117681668992c51a6511b3fc8f4f8ff15c7323c65458a34087fa369f23c9723ea5aac2ecb3a5b1aa309f5da163ba6437c64b14688d91e12d354b5567fa7c53a2d0a892ba2c6fa162a8a3c58c6cffa68a52c51a95)
(br 152
(k 6 14 0x53442b34810b146a5a8e8aa2e8da2059a529c455a5a2e88113287ade619f6ab4dcff46a3a1876d15685368a9a044fcdd9a892169987fa6e89264a946b3abe8d723cc4952a8d14ffa6a3a95)
(br 68
(k 6 13 0x13e43a756d5348d4742e98d217091164f9435e55940c7c32b0a50eab352153a214da20d5514f2b27d2a2daa6cec5897d1a28c2690a3da7c8598c6d2667745d9b19)
(br 140
(br 74
(k 5 8 0x4693b4722c5913a46d541b5624e96653cac9da2a4e91a9f)
(br 44 (k 5 12 0x42c45db54d529b45d16211e9f2948b4c8ba42cda3889f42d0acd2cc81) (br 38 (k 5 9 0x3294a4699a9f06727d62538391bc8aa94cf1fca732a2c81) (br 32 (k 4 5 0x32a2c4ea7c26a650753ab3) (br 26 (k 3 7 0x2c51b6d174a5574cd) (br 20 (br 102 (k 0 0 0x0) (k 6 15 0x810a91a9d0942d0f44513e3b95411ab327c8b4e902650e24f85a2493240df44593e4c91b4d13a5d0654e9b55d)) (br 14 (k 4 9 0x14e3894658a2c6192646932368f22eacc81) (k 6 15 0xa5334264b11e53e4584ca7566409941660f67145902390aa228ba40924994e84f90a40a754a46aba27d9b550b1468ba6694b6d04e9253e4096611))))))))
(k 4 9 0x20e29d4ab2bc8b2a926509))))))
(br 139
(br 92 (k 5 7 0x4cc5992b1f1255da1667a671b096cce564b64b0f) (br 140 (k 6 12 0x47d2f19e4e51d54d379993d33c97ccd464ed4315a9e93ad6a6b335d88fd15611cda70933447a6e42e8a2cc5893e5d94357d3d8ea73452736f4de66df09d9996247858a26df678ae9629d5167b27) (br 146 (k 5 10 0xbb33ef2acc6c8db4cdf4b48d91f0f2369b8bb4f4b129ccb39) (k 8 15 0x2744f9594451aa91742763696a4e84a0447a3f35266ab9026508f23636939be849b4b09d48dafe2753744c8f933acc552723f09aa91b49dae46d15959098e94b37d5723e89c251b49c89a8ec287a54d491b4dd125a4a9348a99c91f8492b2129bc4cfb04ab5b3d848848d28112535b4c7ec20892a6366fcf509c888fc2483b7d6143d1b4df0a3ed1f1398da4e47dbe2d299c7e133dbc899b4c89a3edf1338fc24a2ac30f1bf37aaab422459a990f47935a28df9b86fa6640cf51d4a92737c51d84516570f4dd5b31))))
(br 149
(br 89 (k 4 7 0x274ad495274e48fccc9889d23d2b15) (br 84 (k 6 11 0x159113410ff4dcd3a0de48788ea4f4554d3756d5423695acad2a0a725151b56cf44cd0f4a95a21e66ab502559ff3104b4c222cce1e8daba0bb99c3cd323cde4cc4799e6fa788fc3d86b9) (br 74 (k 6 12 0x11f23e4fccd2533d72528a1a3f1958c6c8f88f69c9c4e91f4ce9613345938ad1723cb3ca72c7030f0a74bce69b91e4fa364e96315) (k 8 15 0x125564492e49288956a325c9144f5123ca6292a724ce325ccd44ce329e9735d0851c4651d52d4753e2662ec65311c54a24c8722c6946489568ad1e4995c964859a633d3d8da2a4d61e632661bc99a2a5a13299abb194f4a1ace6b91f258d847c9c9291f1b669314961e6d2362871b99a4e4b4a72ec4c53ea7ccd9a2364e97333879318a9dc23f532ad4599a5a5c867a3ea1ccd5d267258d82c8d2ad224b92761e224994959a81))))
(br 84
(k 6 13 0x26693a544acc48fa26849a6ad2e48381137956511b6c7c99859aac4d5a51c8fab5072267a4566211f87a5a9eb0c8f8ad8da5a9e9bd73351f62c9735d)
(br 89
(k 7 14 0x84cd42266a21335614cb195c4b91be9392728d0b4cd355c61213aa596c4f54da9ccca38aa3a950de1031f4dd4f4bcff2265d9ff3584849d2599cd44b66b1f116b111245aedbead0956fa2a8d12f4950b4d6664cd45275359688fa169bab49544d254d6128ad9c26b154cd2a255194e9735d)
(br 69
(k 5 10 0x47c41e6667a3e8ac6452cf466c953109d44ad237d1b2b5558c915848f295)
(br 64 (br 74 (k 3 5 0xa8912ad4f48ca129d) (br 78 (k 2 3 0x9ec24df) (k 5 15 0x212499becf47c6f29cea44ab453cf55d0da854b4cd))) (br 59 (k 5 10 0xca5594e7fab52d13356b343891253a74b90e64e9258488adf53b496325c8f295) (br 54 (k 5 9 0x44512224bbaca129cc945da3e999be9ca13190de619be939334bd2784cf531) (br 49 (k 4 9 0x112a8a7a53ab44295acd2e49d15a2e53a95) (br 44 (k 5 10 0x2324497284ab46bd748ca625583f92e6690a75224b156a7d2d) (k 7 15 0x14343d1f35c37d5aaa8dfa39af5321243d723cd9c2125cb3d3329d1f21289273511be84a4f3d5683fe330908f8c92adf2e53a424425fe4793a8966a5a9f084b3ca747d3d3fd5a2330937d3a9699a2b49d5c856aab1927b092362b4892761eb91e52a4f))))))))))))
(br 111
(br 89
(br 86 (k 7 15 0x9acce32a4d14274b12ed320ffa4a2e6d448b32d051c4c7fa4e8bc64fb4ece430c4e9027fda437968b6276a2bd9461f6bb33e8a20f4525b372929d9989d33cbb9caa44f53a45d763ed9e2a4974dcab12640a763f09) (k 8 13 0x27a6887586aa51506f1dd76b108322d52a10e250a6a1e48996a8a2c49b9027f956869e642224a144cd18a8a2a428b2eca31e46d8491741d1320e89cf444cc441b443a9065dc3552a51153ca424744cd268354962952d283896aa4b19994610949d768ba3aaaaa51245c526671f3ec2aa97ccca39cc4d42293331b4a34a94945c9557411489cd67284a4e8a93949ee244d27ae939514bb28e2ea18c8790ca4aaa451a861a9d))
(br 97 (br 134 (k 5 10 0xa9284ad11d23f0f49d5224ea94e8234a356aa48396a422a48b1b48550b3c8da5b3d) (k 6 15 0x20cad15a43d63171dc99899ab5398da1e88a3a2b4498931fe365593c3b1066310f8da2c568eb5323a9bc5e3e2b48ba6b3727353139a4a7a8ec6e262ae62a921e4195643d3954a3b21)) (br 93 (k 8 15 0x9d05299ead4c4a140884b3c894c6324b64b17014e9d44c7e9247d4229267c7d5a4d48515cff9889b1be2ea90cf5690a529314464e0a94f54a67c6e8a8782b64e32aa4a1ba89eaa6ba0ad9390f8daa6a2234f20a18db3ca51ec9ac3d3a10a46a7a32aa54904d9b48b5291a990a54c89a9d0755453d12651b3c8d5493252ab65b0d23246809a6dc2a9b251fe9ba5f3111f979511dc655a6e30d5154a14a3d99f0d0fa44cc55321) (br 85 (br 134 (k 6 11 0x11b4b4a6ab64ba0e20d1d43d3a3590725c7b3fc7c41aaa49d2d569278e93f0b23621567a2a1e2b65a2a51934642cf21ea7) (k 8 15 0x22acd19e53ab4336329d2322c8f28aa129512a6694a8107fa156227d2a43d3952c84476924a942089a492b1b43ca14455583a62292989430f08927a0ca6c7422507538f87da544492b3190aa48fa163089f25d1d5392624d0241c831ed525891d23b0f20c9f4a91513141e1e4fac493254fa28e4990225d9d7b20f0f19c831075327d1a14ebdc3c3b5285906746cda51a0e5292e53b346794a14f534bc255ad1)) (br 84 (k 8 15 0x1271f09a89c49a2d178f89f4e9f623e53cb51d4d52f43e1a9712e8ba6e899452771f4cc9dc2e363450d87885d255529d359cc1c45d35408a1a2e93c2d0f869ff31050c6caca6b3789a627d8a4a4ca725e3e44d37b389ac4d1f49ea626e4ec4c4d92f1f8b84994e4b99447d264b9371b688a3cd51d28b374bca9926a1a2651cb451a270f1263f9472786b3c47e5a84a4e83899c5e6e0931fc8b8fa0f498d89f4e9f67fa2441e9aba9359e88f514ff98833d1c1f4ff42a7c7fc3da208f5169a4ca630f1d52ab1) (k 8 15 0x8ace50f0fa9ea5a66844a129cc947fc6642336924653a9f1218caa6a491220f2187887c84b22148f2753e3aa544e85e1e8a518c6d3a92a23d1b2753e87c5c4991e2c6a9c6d4b458cd18485266a2d1d093a83fe4a8aa0e98b352d4f4479f423c4942a94954f845c6c98a3e8f3fe1ed1067c65274ea5a2268cb3e1212f099e8679121f4a183a3e9d10a92c6c529124e82863289a759e26e3e818b93d06d16d458fc5d1623244a749ac252a564cf09342e369b8a540b35690d266d448d95119e61408daa4ad24ccb42963629e6e4089b28a8519c6d28d9e4f4a74bc24ff688692371926e1a499a2a1e93a744e94ecd0811c53a668cf1048f9b4cd1d4b221653a5ca54ccb61aad))))))
(br 105
(br 153
(br 149
(br 143 (k 6 10 0x5253d1a315484b1a96afaee29c7f22ccda9d34bb89611549e3cb32dd77b1c1cb1aef430abbb8971b) (br 167 (k 5 11 0x934550b2cc4994eab22a65204a4a744eae545131454b39ca4b53) (br 175 (k 5 9 0x55c5752d44966d51fc3b90e3f966b90b93e966aaa7468a4ab3a871b) (k 6 15 0x2772a514862c4675585e3bc9c85d1d671475dc336ac4ca3acea1c6c8aa8a8dc5c8defcbb913a3a2faf272272a94b5722e53a6a9674c57749d395368a8d8b4d8e870f))))
(br 146 (k 5 13 0x264a5224795591d43cab84b448b236b3a92a9a5455977212cc90b54b9) (br 137 (k 6 12 0x4b8b15594653aa48b0ab4495a98844aac4f5568dd35159aa7c2df4959d3aaeb164b5aa5cacc27c6b1fca341d628a90f27cad475562ad025cb445694a838b34c5076a8d55897317) (br 131 (k 5 9 0x68a434f17ca7921b1cbc909fc2a266d2521346c645c4994ea92c69d3355b1f08daa692455a30f) (br 140 (k 5 8 0x121121a1a5e88c7c90c6c4e4d1a7aaf0b18bb78bea193b8fa5e47e6317) (br 143 (k 7 15 0x13d12d4f255273453126a5dcb98b8cd2a53d688a6e2db3302b7ddd4fa4866c4662ad2622da66a7b1153543a493d9a8811d4b96893134643630d52e69a4865ea1d545353a6aa3645d359e88998849aa57222d4d4c5532a69a93ab345d5abb2aa2a48b2554fa49a30f22f1d) (k 2 2 0x2acb9)))))))
(br 138
(k 8 15 0x53abb2b16232c5c549633522e711359ea264f4b1959174d4b12149db0a5453c879523f9f44f94a599c458a5656294b12a48914f58a56421527d4f4cd2c4959a8d55162f3108b95893d353908958a2e424a836a945892a9d13ad559c6455936474ab4f9465294e254a7548a928c6d598a6892baa1e4c9b52d588a51b4a92c51d3a8a91523693284a94fa1fe9946c8f25c9b27c58a94a329c95a6289aa443c934749f4c95252aad9a46d4523e46cfa96ac50ad1)
(br 133
(br 132 (k 4 8 0x1174851925a93b4445e3f3d35c59a43251a313) (br 135 (k 5 11 0x4793e184b12754a2e4d5274a23355d48512274d536cac4c62ed71415865668c7c45e62ada9b25) (k 7 15 0x8fb5a9a51aaea957486b34368b6ab94d494ab4f90d3f8de478aba9a9f1bc59a3c44da2869fefe44d4945d47b79612834d18d368fe66c963f2d1578bad645e4f451662aea2cad2593ce40874f63d7f23c9f1fcbbc68ab2a4b92cd072c868c9d174ed4f0fd4721a4a93a55a7c4a93e9d9fd624ed1753cde29e68a834d29e68c9467e56a79ae41ac7078fc8492a0e5489dd0525868a52250768a2f1b)))
(br 143
(br 132 (k 6 11 0x5696244cb65a58d368ad4668ab30a51ec972cd5a16d451fd3e87a3ad112552aaa68a326a85d1f52b2102da04b1b48da90977a29ab17) (br 141 (k 7 12 0x43553525351125c99a7d2325cc845a553a487d5c92b869695467aa915290a8a484fa9512a2555348552990b79593e879723595a3a83395a932dc908f29f2ad0758836cb479484fed11853450790a5b25) (br 135 (k 6 13 0x869a2b0a7db75ec5265aa28a2d3cc7d04a2de69a56c9d3357b57d2158e0e88cad2515295890a24afcaed24d50d344f6434278672ba689f63eb74315268a1b13) (br 147 (k 6 11 0x12114595a1a90a228b19a969f42c32ba291913ab94c6429906d2259a58aa2968b615495ab698a4e8a1132b27cb190b4450d3b90a5b25) (br 162 (k 5 7 0x1614bd4d50c8893558c68cae0e3454fa695360d6325ea6d2e6321) (k 8 15 0x1590b3a0a9e45ec297a9b696c4b4ade89e7c45d3a5dd2b50d5b2867b2d82dd04d14956610d4f4d1a0d0d25564db7b2567f28292a5a98a7661497da507bd9474ed7b53e5629e4f19a5d99c53ed297276a7acd4da18b4d1cd72f6a7cac959af43c3c842c47f689430cda9a874f1539593ed190d8c2a49d58ef650d61536d23f8a6a62839a35358c869a33b90d4445d52ac8d127d0d3f8496b66dbd883a5e19f3e2e536b1a9f2b2745069a92a229f29a98a56bb1724eb5e434b))))))
(br 158 (k 6 12 0x2c24c9aa548a9265178da7422c9941d3b5113b452562a6373929c22562434bb24d525386bc5c5cc344fabe3fcad3b2d1135897709) (br 93 (k 6 11 0x13b2cd3992a4ea5bfc92c6d0f0b32a50d4ae4e4650d2a636262929732b14a98945a6c361f5b12145c8baccad9291b45d273fe1b51) (br 88 (br 173 (k 5 7 0x2a4a2953274e52d43c344b3929254b51b86a0f51) (k 8 15 0x13943d0d23646e1a83a4c98a1a7f22683a9c8d939899214e4898c949465399290f4ad13988afcad1b4e50f8382a676ff4bd2b49d2d59d1c89aaa92a1a4ad134949cc1c96ace8f97139928ff4e66286852a629f2424ea54a2a5ad1262a92ce8f8d23689a0e2aaa98690f44c8da73072a496ace8f8328e52cd78393b97a56a1a2e1fe97d1e4e0a983a27479c931535074ae1e14a92d1c8941e3684de493a1a8ca2ea5947a2a7283851662d145cd7494a4c350787925435078da136f11345e6283a1a4957722695cc452d1b90a570724e96ace8f65)) (k 2 3 0x9dc3d2d))))))))
(br 102
(br 93
(br 134 (k 6 15 0x12d13e8f9323ca32a4b261323cd6e5a8791990a94132a51fe5a8da1f7724e968994647952da4284ad2c8f24ca32bbad29709f4be4e96a1f31) (k 7 13 0x1ff25274276367fc653128a998fe25a895a492942a5455314f91b4c5151438c90f3fe4a98a7cda24a98a7cee2b4895a449d173140cac4c5194f9434ce5e4961e16d335146d8fa2b1725eb8aaa3ec8d9fe6ac9492d569a23f9d4ad4db4a2a26e899886aa2d1b10a24a748d9b47722a6545e3321))
(br 138
(br 140 (k 5 6 0x11653a672b044ac4c345c841c56230ca72c5424ad32d1) (br 104 (br 88 (k 5 11 0x7fc9ca346d0fcca642653e41a1f890991364392d3524d562aa73a291f4ad1e7fda509) (k 6 15 0x3fd1b2c649a2799243891214ad33791ff691327942495a364ca2453a94498b1aa23ca5a7f29c934cb1213f2b42c8324ed28494a0a333aea3caa296a127f54aac53956518fa46c8f448a742542c3)) (k 5 12 0x12b116448e22acd515647a8a6a912a922e569aa2f3108b1de5761)))
(br 133 (k 6 12 0x8fa3687b452b2750d1424ea7c8da1e49c51c6d0f6887f2752d4ce56264694652d86ab48693ea71a250a1a4e92b3451b41c8dc355aa911b8b883c6c83aada2236d15493141e1ab1) (br 143 (k 8 14 0x1455ec2c4ce4f92e61c842a6926886adad4395a3a27c4e9ab2b90ccc3458d476664ce2e90c2456a8e4fa827f8d127d413fe6a28a479aa55963310ff5851696a24a59589f345254c642072358c33a93a9786c9c4e84e956a2d24559ab7b59d5211252aa46d20656496420724f8ea971446d41ca511eb10c347a25a22950786c3c86a4283a9a52887adc95ab5121434cd2e44a1ead2ac56952a5499092a490a6687d3499a8a87d6c4fa1e33c1d631b) (br 153 (k 7 13 0x26e6aa3687ab446d5a32942a9152b721eab0fe2953141da29a89f90a2e22ed51cd160fad154ac424241f66b2a2eb18d89f53e6e4091341d2b45daa8928a9b84b52198942a96a89f55a9c2a51741ca4912a1cacfb5694227e329d) (br 88 (br 173 (k 5 10 0x4c61a8ca2e95c9d392c6bf95a9c89311ea3a3c6d0921b0f) (br 178 (k 4 7 0x14d43455d2b5064e4ee1f312964ad178da1f07) (k 7 15 0x4952151c89a1a4e68f271192a539a3c6d0f2336924a909194d4a946d4b515394b521a3a1f4d226a584f55c3eeaea088b4b657479396750c9cc4d3b87cc451e961fe5bd1c6f15719e8e9f8d93b46e1f0724e87a3243eeeb48a5a8a96a12d1484a9a68a189ea0c9d4b226a5a770f988a3c6c89c3e0f6f))) (k 4 7 0xf25493a5694396c3ca3)))))))
(br 93
(br 138
(k 7 15 0xa5a671708fb56b2b091b54d372c4528ff61162d53e89a152d54e56132cac549633522e2ab5911b2949d9ece44e93e59d8656a12568b859cad42d708fd4d6139a8a26422e56a9485aa7f943311169994e3b86d11a59575664cd2b2ce6a1b48d11ad52764319)
(br 132 (br 84 (k 6 13 0x1125999ead2222e95a4d8ca9d294569f63f490536674945d218fd5413b49215178fa84568cf6163ea68a35154b3d) (br 144 (k 3 5 0x14d529ab2513b19) (br 139 (k 6 10 0x13999a164ce5e4f8357169bccd9f191554653d9982756645ab49b4f519a2844a32a510259ab6d31f) (k 6 15 0x4f5194b49d09d464d52da7f8caad4092f232568ada284eab6d22cb6399c7d0b3fe922327fa4e51b1a9d233691e70a2748fa5e13b1fa49feadb89335151db3892b56ba3fe6ab3)))) (br 144 (br 141 (br 103 (k 5 10 0x1f6b90b1274b9a09f70d13952972469ab19030d6539464895290a5c9ab25) (k 6 15 0x9d2a40bcdc4d74644d92e168e4963e13254e1549a8a66a524a8c93a2e69a54a24494a6c654a6aa5c4ce3e7da325e4973ee1b69)) (k 4 7 0x9da8667c345ca172509ba1c7c2761645a3f2b)) (k 8 13 0x5cac2152ad284b927d3a1278350cbbcce5a2b531107731cc4c54da29ab3345cac54916286b0cb4a1d148b95c7c8baa2a4a6b25052a82995a5492e53a26a9da885299e9d287511268b5493b50dbb96c344ea5a42a4a15a5ccb48799e4f666a6ce4534cf8ca7a569734595899a5a9ca8b2ba484e8b927d0afb13a5095a428ad284da275132b15743e5b258b8a12e4a343c3ed4345eb6504fba68fb22c8567d145c8b92b68b6915d1e5592653b5110fbb83f94687d66b6294d5b4a92215721e5692e59f2d868b909d448b9b4d241f5434cd9e5a5132b06d4cd0f3e851a25f62c8fb5ca94a0aa64c8a999ead4f6662d2a2d0439cce571f132a0851c5c8b256a3949aca6b410fefb679455a49e8ee4da8d0f52c35531b))))
(br 125 (k 5 10 0x9f474955b44e49f47495a4a6b3d13a42a844f85bb547d8eb4429ccf9a8cf1354f59f1b3fda2ad) (br 155 (k 5 8 0x1a250a7c2ce7f28d9e59ab446e928bce48e949484fe4853d93a371f) (br 158 (k 5 7 0x8ba373925454d3a8dab44cd1da4a2e29b498da4f1f) (k 7 15 0x2930f4e490a3a27d552fe67a224cc3d1da4a2f1f2168aa3ea108dccd5142c535552ce6667867aa6a2aab334b93350d3b8d91b50d455fd1187c7e9223ea0a5acf534679feb3b684bc7e2e1855453b6f5b51b9aab412e45a1e93a367fab46a8fa56c763ed1))))))))))
(br 107
(br 93
(br 89
(k 7 12 0x1313fc50c64b9242969b284cbc4650d52891425425c8b9206848cea15ac442e4d91b27d4c836a651a84c9444a628c9192250d2e4b58191949612d5232448da4689b8be53c6423e9942e4281ae53ac113a98a4a54dfe8695b4964e13245a2e9d22e912629bad4c181840c7d253fc4dccf5a92293ace2462f0b286938ff9bc0e12ad1194353715b4c5379f93e0628e13c879bc0d6354dfea3)
(br 129
(br 69
(br 83 (k 4 7 0x1ecb5102438f6226aead16a4eadcc1) (br 65 (k 4 9 0x7dadc8d10d3ed4a853549d09d8cb053113aa1) (br 173 (k 5 11 0x11b9ca8a96982ad15a8907b216368893956a844e9aa6cc344fccf8d96efb21b31) (k 6 15 0x145356568ea6a90c64609ab3d554fb4c50d1b2508cf3663216a44a5a6ccae7a2ddf62b61a98d243e942868ad3549fa62b7a48ec8d91b57922609aa5a95a2b41ee7e5799f1b4445ab56925f))))
(br 54
(k 7 14 0x1453fcd54342baff514a293afb9eaf23661a3fd0d98d6c8da8a1f4ae464fb4ea1a575fe435aa2b49b2843e912509ab5d233173ecb50b87d1ad0d4c477284bc9864c5755aab477490b53e8ca2046546d42569121484e5438b9f65acfc9e26c8daf63b131509136f37917574fb5786a9829cd74a12b4b57fcdc2942caf2ad28532285f627586284974c56a5f14a489424e9aa274a3355f6285194c62e83)
(br 59
(br 135 (k 3 3 0x2e45ccc50d) (k 7 15 0x11d2623fd6c5a9424e97c98a1a9eb06b2a8ea89b34916ac18fe436ca6ca8eb910698884987192fa1b7f1bc9887b305313788929aa53fdbc2b51116ad5a48b545d7d51c60d9ca15c84951d671d49a2f91151d06cf1158c89facecf90f192f8b93f90b6785b97ccf1fe575f))
(br 44
(br 64 (k 5 10 0x2945d284b521415542429725a9aa8d1728c9327d1224c56a1ec8933e1260ab44895a6c9ab0d) (br 135 (k 2 2 0x3550d) (k 6 15 0xb1ae429cf6448b929c834ba2a7f0fe0f11220d2f8f0fe1f0bc25d6a6a97c6f1122189929cf6608894c67f6f2ba5393d8496aff05f20a922b906cf)))
(br 39 (k 6 10 0x7fa84b92c4c10fa5cb542487a2bd223fd82ad13f33d727f9aab5142608992347d4354a21ea14353a434b96a87d5a89d3049ba328ec2467ad55a81) (br 34 (k 7 14 0x95a331b3fd0a32a84428cab1146b93044cb54248cf225222e50a3ed1960ab44ad373fd5a5cad41ad4e4ac4fe573d435193d895a1a7bbb90936521449195dd2e173194852b4359e2329ea2295a84d5244b58a8b929c652567dab58281) (br 29 (k 6 10 0x3fcd5142b909733d425cd74568fa25d6b3507d5a9b3494845c95b0d11126e4ea8c99508d5264fa4747d2349acf5724c457b04a5568ad3561a81) (br 24 (k 6 10 0x28d0aa12c4429b2b93048d9fe5ca9286ab42b8d6538fa33cff44572b51175c95ad50b995a628c8ca13ab7264a350891274c1232609f667c2498ad55a3661a81) (br 19 (k 7 13 0x464a116a6c923490b93fd5a3e96b3516b21172245aa56c348ea422bcff64ccf27ac199e6cadf3f456322646f2bc9b3ecaba863ea9cb5958a5234ad2d6621ac8329c8494e5abfd6f106539366f9b842a94b9274ad3561a81) (br 14 (k 6 10 0x2b4b51fe5a9ab5d16a6cd245ac845c9aa56c3493a422e4a79592717253cae7a2b46f3fcaf9b8a52b47fb04a3cfc4ea4e3ea12cf14f158c8b92948d2b4b5988ad3561a81) (br 64 (k 7 15 0x9e9ec89294c142c9f91260c44ad95e9fc9d2115550913151425c95a284ad50c7d5381f4f63fa8467ab56b2b27a9ba6a55ca12b4b9938c149e568ea42fb07d2b6d215ec1c989acf5479f9174259e29e2b190c146841475492655a1a6ad5acc42154a5c93a569ab0d) (k 5 11 0xd5224b925a5d4af524ff2e55a3e8b95acd43e96b21051a15726a95b0d))))))))))))
(br 134
(br 108 (k 4 5 0x214a30da3e90299146b9) (br 105 (k 4 7 0x514b928aad25e8da7448a924e9625ccb521) (br 141 (br 69 (k 4 11 0x125428db214b49141a949d30c276921da4aad) (br 64 (k 4 6 0x15b450fb528fa6ac84568e69d) (br 49 (k 4 7 0x994650a46ac496ab4b9) (k 7 15 0x418fa46ac49d106a5146ad2ea26c9d0fe8fd8c6ad4d73418e643c7f518b9619dc3b8ca6a95a5c8c44293a3c89946479368ec464995892d56972451aa1e4c35c89d5693c2e68a19e5cb56420ee8319ea31ce5a59)))) (k 4 7 0x3552f47c96a4229a3e39cacc3))))
(br 139
(br 69 (k 5 10 0xc12b65e338f681223452747db5492a92ad8a14950661ac71b) (br 54 (k 5 10 0xca50ca3569131b34ca489b4ae4a44a630f0fa44b65150d9a4ab64186095b1b3564a77) (br 49 (k 6 13 0x2923064a41c6c73146b913651b548d9a685a562b4af20c56a449b24c5a8faa367a6221e84ab5822b4d9485123062a81) (br 44 (k 6 11 0x6095e4a20a9241c6c4996250946b91cc56962d5112294a12d67a215252e4d52d51a264fa43c69c255a81) (br 39 (k 5 9 0xc1354ad28c4893a13aa52d532275822449d6a931464fb518d34255a81) (br 34 (k 5 9 0x43c9d9f628cfc2164a889aa56946cf0a33bb044ad4315) (br 29 (k 4 8 0x3ea04a32b451b3d310ee5395ac126315) (k 8 15 0x35449460ce5b214641cdd2b14641c96361830b182adcac891823c96b3187850e373747cd38493d4c62a8111b5c906928a320c9321f4334d02304ad24c7da8cc309cd49887d92a33211826a95a2750f51860912d9146364b528e6e95a4b1b13b2123669c243655b95a630f14298c55021d0a33569220c9328e6a495314664206f2bcf653936284e74354c9d9f68da0c539065cb4c57a3e67a4c53abe8799ea34089c5090624ca328572284ca3988795ac12953a6a89e93a56a94699f73f0e641946cf243310d35694e418cac140a2a31))))))))
(k 7 13 0x1f42163688a844f5478d90b87ab47f8a9c3d1b56a621b2c324d435b11ba284ea856a96844c3da62dc44a65b3490c1a9860d4db219e96a1f1b364c1619a7250ab515a6c190f366a6a71022569fa042054a6a93248963193e8a73546d5b44c90b251f4132a5244fa8ea04ca205192d662236888fb0d511408eea50539f6811dd3a368eac12c531448fb494b52945a9f57321)))))
(br 96
(br 89
(br 86 (k 4 7 0x3fc6998625e169aa7f0908ccf53a589ff03) (br 78 (k 6 10 0x45490a0689b650924e849034b451c55129ccf442e4e4d65a8191f42e42b92169ba265393729cca29d5526a651491329d37209853229bc85351b4e247d3d42d7319) (k 6 15 0x38c65252e4365154245b9ea3a46891484a39b909486a622a84cf531a2909495fe365035ca5414d4764e5caf28cc2e4281a2ad5216539b202bcf502d911d40a9cff4a821d2a4bb651f10e4ba9d72b5)))
(br 129
(br 140 (k 7 15 0x5d204b68ca58a166d26e4dca79a9633d1c4b90b29355590b0a364b12ab474566a614da276a322ab74492124453a2c451dc6d3289aa0c9328c775ca7409a38b669ab2a3a368772053a5749d5894d2751d1121aadb5d2e616534812429d8aa1428f4d2756285a2a9eb544498545481389728d06d4d4a330d9e588a72c459302b4cd67a1b616ad) (br 92 (k 6 12 0x16a9527a31a9c8b840d957956d471cdf624c97274a761906cf2c225555485391dd3ab6a7a46a3ad9262959a70b) (k 8 15 0x11533c46b64991694865a36a3a4691d2652a2eb4d4b51d1628d44cc4519620cf89a6ea329d3a3a8b16a842ec26a8a330e3737089589134de1222d37b0c9c6cab2b488b84cd47da131d26a16cd9b0a8288cad2a0891066e7da3a46c81959aa952c8d50b63689729db295328795a49954c40aa68998cf426379a8a5a081b0b3ca9a369bc2c2c4da1b4812ccf5559c889124b154d392731b3fed2095205354ecf49eac446e26cf42e12ad)))
(br 144 (k 7 14 0x3bb64a70ee9d51d1f42ca6a3a96db43ecc31125da690b216a3ae5373563a55d433565b312864c4c39589513ad9545f7550699467da7c53a2c7da16814e93949d5d4dcdab687da12538a7458ee9d1b69a46c85becc3429ab1910753d2b4a94a12b4ab0d0a4ae964255912b47a36d92e519a68a529c366563ba0e952e6ba2e65b25) (br 139 (br 105 (k 5 11 0x1534c52a44a3247d5a8115a41d2abfd149e92a8ca744990253a168fae492a571b) (br 125 (k 5 7 0x186cf2c4205721379ec6d2a1279ea5485928af4fe32d9) (br 137 (k 4 5 0x365468cc245883da8db327) (br 133 (k 4 6 0x4252d455270b95792545c3d1b) (k 5 15 0x4ec0426e661a24539b972a39e8a313951cdcb156895264a32c64a45c6c930874be36879172b))))) (br 149 (k 7 11 0x9f1198a88aa561f0b46c8a88524b27455262dd1623c7314a4c95a9d2e4815396123f535153f4e51523256a4b1b4fb4c4592a8dbec47ccf8789d8aa36364d345425a3b1b3f8a73984aa7423c734a93ab52b516c3) (k 7 15 0x1194c49ec9c24a8cb64b123244a3acf4554645c6c8fa32929258d9fed309ec548faa70f1a69f8988b34e96a1892b4e7623e8ca4a9f0d941d2a449728ca12254d992a8c92a0c9295a8b8d91b23e4999eb913d4946d8db644489d5c9622aaa1a9e9d5b46d495b30f2624ec540ae418ff1b9ea2b0961cd50b))))))
(br 108
(br 91 (br 90 (k 4 7 0x8b27c28d3e4ad274751381cf426d1328e06a1) (br 82 (k 6 10 0x27c991254fb4c8b13e9b2ac27cb9699372b125245a68391651acc47d67131379e845d74a6a7a30d049ba56a78c8b326d4210a7d29d7303) (k 7 15 0x10d0db03053a268917d0786a6440ae406194f194ac9b4d4748eaba7d1b606a1073215128c8d326c9328d1b2b643d2736b0c458ee36c4e1a22c812ff072e6421dc8b21a8c9b4368eea1a248493227ac342499368a34f5174d8189ba0ea324ca7a824593253b4d3e2729bcad5b44c3ea768fa26a094e4cb4c4e5a62dd2c34e4e8394e849873f22ca32569389914f3f2f89916d094f96f37c0d669d))) (br 97 (br 89 (k 4 6 0x9722d0324c389724ac4507) (br 129 (k 5 12 0x26ea31324548f33d462574908b1cd424d92a519333d5a89d28d731b1722e56b11) (br 69 (k 6 10 0x894a91aab24c9b1469d10a4793251a844e48526437c1d114965656492cd5118b8214734e63655c9642b5) (k 7 15 0x3ea8491234992c493107496b249a2214f26e4a7d91b444718f87b4d1468891f3d08f9ec712163651a766a09929e5d9287357497a4aab4d0acc6e0e4ba2a7d292aaa764243c9d46c55cfc8ab4c7f95a54038c95599aa2ea4ad44ba849d2c52a16d0e2a4d355d5a9629527489909b4589722155641ca326c9929c4caac49932b14a89d10a4cac4db0d)))) (k 8 14 0x81514ab4344e60e20f3d194714ca748387d45c558fab31078d8b317d5647a564a23ca311e51a0e951665852a5912b259ead444d4614a42a8ca72bc29c933ea3b2140829d0a811f4752761a08925d0aab24a55a22932bc22636243077da26a34a89fc1c1acf71b2ac7d9568f0a644a0e20e754ec52a6b258d956a34f95b4fd3926e93a4295c4451a7e69c6e0625481a26a31a64b9469fc1d66b91564da065185392efb44c2853d8dc0c9ea0e89a06a30a392a7aab5a88692a4faac8324d035c820e92a1a95285464dc6c46e0e46d25444f6fb20f0b57889ad4a50a12251989a8d0b2568aa2651c1d66cf)))
(br 105
(br 138
(k 7 14 0x2624aa12b70a094eb72c54b191191c56e53956579624aa74c31565395e06d8da8a96a1562598851845190a892c4a72ac58abcb31654ad115d20495a7f4d175113c89a249072ca724466244451a3683a227914e090f21927a968a43912459425a2b5)
(br 133
(k 6 9 0x4950a216729093ab908f14aab2e64a4c55a8dad45aa1214c671ee722e50d92acc14ab32e459a744789d55ad64307)
(br 143
(k 7 12 0x5295aa1a234514a588b72e4c3a2c6c4c8a2a56c31f4998da744c8fe4e8b99394eb521a6885c93285a28b94e96b0f172a49494f4b9346862e48b9a299214b7978ab3fd0d5645aa2e59ae64a112d124b0d8dcb4265620c2b749cb125d4a1e52d5c8732e44f2c46129d275a85ac1c990b9a5add274ec845a94b56d1346d7b6885aacea690a2f09)
(br 158
(br 83 (k 3 4 0x40cb51e509) (br 73 (k 2 3 0x9d4b509) (br 68 (k 4 7 0x25a61972132b9546ba9d1e509) (br 132 (k 2 3 0xad28cb7) (k 6 15 0x4aad493927a284a966b92c549095a55172cd72408f25d266baa892b46e721ec6d25ca52cc9cd360616713194b94365a9d)))))
(br 88 (br 173 (k 4 7 0x345254c50d41c254b392a5698a0f47) (br 178 (k 5 10 0x11b29b2527307242a4a73314344bd4b92a3295a262b606484894fc978da0f47) (br 183 (k 5 9 0x1254651324a9f92b1b40d070d196a6a9c8b39294b98a0e5261b51) (k 7 15 0x13b2daaaa9ea193998a4a86eac4d9569329c84a3252e5e9585bc65218185b9a31927f258d8b54e48dc262629a4ec853983d1c8d9564ea1a49d2b44c5bc0c2be5681c6d07a3e5c4e662839394264a868b0c6c84c953113b19213132429cc1e8f8d125a6aba468ab5693a8692746d0744c8dc0e8f8311a5693a8688d92745274b340d3923292c244ec868f79)))) (k 3 5 0x9ba191195a2703))))))
(br 90
(br 138 (br 104 (k 6 11 0x89a8c9b22681b3c59a267529d0b0e646e1689966518a2cad3b485318194d4b53d0c85d1b5314b43ccf45233c752c493690b15192d8195659a2685a3f09) (k 7 15 0x4acd5081a555d4d6c2a8da42bb61b4e24490baa6a22519ab5918659a3e85a2709102c2ce412ac38d946839596a9644f50744c89cd6724e7320b32b47eb22dcc32cd0b44d1f8490921361b6a840db714d67a8e8d5388b7444595652b31)) (br 129 (k 7 13 0x14d4fc5f29450b5450966c31865bab45ba54b9222568fb27ab35c93d4256ea71461cd312956e6a87d61ac42e65a93a3a61893a8e3627a40a8a4e9aa9ca2c22c8d275aa56ace564f4d1254475359e881b2868cb521b79ec3d9cc9e95ac37d9112b662cf14a5989ca84ad264b995a630b) (br 132 (k 6 15 0x28da29aa42cf042a4e9cb3d47372744ec7c2ada226a9f1dd7b1a35359d9e33e2f1350c5893a9b19e53acc4e99e58b0c678cf68a42fb07b68a2e6792e15ead49c97265670b) (k 6 13 0x90aca95b3d514ec9d2c46793aa30126925cb3da23463e959171326c959214ea2e58b0c6894a459370b))))
(br 129 (br 78 (k 6 12 0x10d126539064654b51abc8b21a539392b445c650d51acc7d8772cc9b544a11664d9123ed424acf48c913849171529d46b7106598b31673d29d46b913d33cda8a96e2b4719c916c3) (br 75 (k 5 11 0x344a5519329cac4126b128495579f6d51aa57a16ad2cc85a7a2c546b9172c3) (br 72 (k 5 11 0x295164295b2b3ed5e59b3c5292a4652b8a94e56adcc3) (k 8 15 0xa715a8db3c1064a9b4cf6a9329cac44991e50884c552a5295ab72e45c84c499625393fcdab196856b44b32dc6ab3c95848a8a94cf908954854e344cf1315babcb31a2a52341b6325091ad58aa8c436364c88346d9e21a85a36cf4fc891ed7245509132931ed6e272399068db3cb77d9361214493116ec1926abb44c33fcda344b952ac4465315b850ac5aa26e98add5e2c5871515aaaa9ea195e86b3d4685020c9557a94a75b932509aa56a16295392ccd5679868b)))) (k 6 14 0x1b50b23c8528c56919585494f52522f7312192a7b5322e36cf15a68932b319efb0fb588b0a8d3d8aadc2cb254359e4ea5624a95b3c932e6170f)))))))
(br 125
(br 104
(br 129
(br 103 (br 111 (k 4 5 0x2448eabc57ab456ad4b1) (k 6 15 0x55ad6228d9ab2b5546aa5f1d10e5092a479721729323cb354ab42b52661a149792b4756a58a2c830755a966910ad4851d2456a5898641a5c2e55a4ae36af)) (k 5 11 0x2e488972af1be57adc445be5bacc5783352d5b9524b96683a393395852b355ab1))
(br 102 (k 7 14 0x107b1ae2832b4568974c56e26ead14a834755e2b491518b728cab15651ab52b58845add371ccdf16e933a8aa92646e566fac4a344ccc14d28d2b41e369b92d86add6215a838be95ac55612b58add134714944d1625d314992b47489ab456ac55649d871f286156ad2c456a3aaf6f9334de0f0b) (br 111 (br 88 (k 5 8 0x1213e9099e8852d65a9f0593e91b55096a7a6d28e12a890aad) (k 7 15 0x49d1956aaa8e84dd7f23566ad166a4c75550974d55ab78f845acc465673328c4c666b7a395516b1f9ea4c4a90a5294655891474ab8f95e89122969423c9522a5aa2a49112254a54855788d23c914648cabd5a27a3dc6d314bc4fcb44fc4425ec656c4d1d4856acf23a4751f4fd274856b0b)) (br 87 (k 4 7 0x12ab52cc26f1b5690acf2c50b) (br 81 (k 3 4 0x2d4b12ccc3) (k 6 15 0x474ad8f89ba5ad52148f4bc4f53f1111e55ab59e2ac9f50e1658ad44799e22c972c5aa97a22b3126588b11fc9354adcc3))))))
(br 96
(br 92
(br 129 (k 7 13 0x9793f1d44d1927e4fa5e57aed21326be888a368c9d43317cb62a4924c4ae92b1d5a91927298a33655e642cf0a7c85272bb1929f13a19194c62247442c667212b464be4baee4af16cf0832ad9e51d3d3faba5f33232b0831114b0a7ca0a553a466da2ec9f2551ad9) (br 108 (k 6 15 0x96857a4c732ec834693a9f05f4ecbb15e5d95641a7c6346811b4faecab29edb3324292abe5a29cba4ecac2ec5da7d1a2be5a4ec5c11a83579462749728d869512a254ba1d525224659689f24d3ab3) (br 144 (br 143 (k 4 7 0x119495552aa9d1763adb45d93f4d29f2d) (br 133 (k 5 9 0x27cbb20c75224b2d344e53b53d65536631d25644cb49d) (k 7 15 0xa521446a5a4749f4b48d679d42ad1a27c756790a89093998cf4688d6749593ecf5f48544de427cb3102cf4696d13ecf8e96d96d943593e1cd6651a3227d9e9d13a29502599334fa9c11b655492e08d499564c94f2b19454a2519998815293a19350d1b99a34bc93aa54f966bb))) (k 6 12 0x26ecf095579562559ea3cac95a74188b2bb27e4ac7c568cf51cb72ad1f2ed1d95a04505595e6da9caa4bc93b17))))
(br 86 (br 139 (k 5 8 0x12719e2a5194e8ca10649986cf4793d244b59bc0c56cada6f3d495761c4954959e295631b) (br 149 (k 5 10 0x25a8b11e57820cfeab19eaf4f92a5b461a55531b2cc96a724767a4de6703) (br 129 (k 7 15 0xcf275692253927299c4c55a6e669694e4a94de273111128d3150552b4a7211ea9b6ac32d16f4ce26272815c42767a5de1467d865b0913d584c34e9625dc9c186a72ed5633d1e424a95f5514e418912c4d853b1d1621770919e5dda4a915e418ca3dce67a424a9b6c6c224914e91e2ecaf29ca5245022048a2c867a6281cc89d46d2b19) (br 89 (k 6 15 0x23e97a4a88a173f58c4952f476134b27f455445897685ce48892f23edfa9ccc9c96d5853d8489ec270a4c5532d27aa8a3e85c9c1dc9f6f92e5d95f67) (k 5 10 0xab28c46d3367a16af29d2d49c46902274ff29d2645b7c25f09556226fa4e23f414f636a9))))) (br 74 (k 7 13 0xaf4bd3f0e6a5caccaa3a29b3347cd9aa9338c86d2364b21256bfa2e9792b928989fea2d351d4be432724a13a6c9d492a7c919f846a7c9147642df29aa39215b55d23511aa947565555748d9293f58e7a8ec242a48bb667a44666b69624f4589bf47445338ca630312140c90a072ba6881a7d714ae7a0a93aa126cd55474ac9f13e95cf53a26685c850940e3aa7) (br 68 (k 7 13 0xaed348ba429d474752428bb34d50a6cad551751d909522a48f669ab3112145d0a3aa3a4851766c9437d09206a94e8eb3d24e84a5a8e8a91642e8ab5d9eaaa4f6329890940d271fe3da4e81a573328c1472520d765892520d378fa168cc851a226452aa811b4654848e9769589f2ed2bae90254cf53ab3) (k 7 15 0x95a432d2133d11684b3440a9a369622ecb146acc19a2dd3a8b40c9f90902214818cb4d4f51d1453fe428ba06cd354b218d5151d9e8da81104b11628d2b68994e29e429d59c645986693a90c0ca32bcdf13a9091ab38ca3c6a96a19a8ea14d52d4a52054e3351d16a24cb146ace4a11a4eacd03478815c429e07319e855d094e88b40d9b2112b4ea3a328da228f258922468b23229d90ace3271)))))
(br 102
(br 83 (br 84 (k 6 11 0x2bd9e45d2e45ef2838d598ab49a8d598a245d45bb55134911d1b32b818a399ead4ae5a2dd1190c34a1) (br 69 (k 6 11 0x4451f266c18afab91e5bcb41d6aa4653120e7223cb795a3a5dc844ae5a90c3428d13968bb90c5c589568896a51d335b9762255b03) (k 6 15 0x1212322a663448912ecdf509351155a19e52aad371cc8f2cc0c4867e6f84bcdf448be9f94b47544d933c679144bd129899e4f28ea89b267966070d))) (br 86 (br 84 (k 5 8 0x3b0a48344c30c9f8fe6fcdd1367c341bf3744d9f6d) (k 7 15 0x11f42c9b2da92aecaf25a8c81fcff93d6c8ca0d370af93a7f515d8ab466166788ca5e57aec2b7354ae32cf8d93f46444a32cf6fc345d9466195e4584beb685aecaf9384beb69caec448d29cb3e37171128489b8a322c779fabe3fd6d7614ab71beab12f41ab69baee8e4e8988ca6d11459205352766608f2bd13690638916499a5ab0aab0909d23d475e66a8ea5699c659f03)) (k 8 15 0x2064b212371740ca90914ad476c8a3cfcd92bd762bcbb2944b5aab167883a4b2137e170d0a3908a3c6d2142d4986a2e1774781c642568e92293678ab28c83946a924c9d47d8626685cad1d5786a9332b5888b92e990998da4b0d0af33e37031034ca7299a1311103534da4ba8d76a129a8393a4b99e33cc32a4b56c8a98fa162568fb0cab2064e916bb0a326576b1509f42bd16988a32bcdf46e1a8195246d271bf0d0a333d7657c0ca950a0c1be9b6788b2568ba0645a6ca95784663643542990994dc94a321281b557609128e1a84a8428d4303146a96185da2c812751f5ba2424d423e883039a2c77679be81a6d62518cf16a519b51f6196e15250b655e8f)))
(br 108
(br 92
(br 79 (br 131 (k 5 8 0x13f13a974341c53a8691aaf0af26c7b8d84693a3d9ccaf99b3ca7) (k 7 15 0x9d2d45852d05f1d49367c6d3a3e94a21a998fa4ec44ab4a9ed2513f1fc8bc0d273e91749d1a8683385629aeaa1aec834cc9749e5a25a8921a96b3cab8db54888b78cecf8d892a72b32764e8f2366a89714429a32b32fa893e8a553c52a265a2ac95868892cd3aa3)) (k 8 15 0x59a8c46abc429aa51ccc57c6d2740c889aa92d54869524da06519334fd4b49c97c0d665389326cb30de1f89e47a8ceb47039a1a671fd564d81d4833fc6d276194e2555e21a42b631b4bcaac4453b555213a4a91eaf10d4b5aa5495e4ec9d660a54eb0eb1c453f1263598655c6c86b56072b11abe8fa9695d1f57d14e9d81a9a10e508d2b54b54d12e585a35a9f41ed46a52e228d3550a75662572d5757d11b2148f4ede44ed55533911740d4d0deb3529271362cc0d1703ed8519224b14b92d40d3619d26146812254eb325a565692e7495561a2251aa96a88921a5291a8121a46aa50abb))
(br 93 (br 89 (k 7 13 0x40a6f25102a1242a6a249fa5a40a4e90b7d45444a2a8c3288322cfa232df125260da3ec944fc9f37d2f96a4e81c35321347d2825be92499b5120894be5a81a4f0d54b5421325525aa8889b518df28d42b5) (k 7 15 0x2a50311633d3f2506d1f5325491a2148d6792f0d103435aa518a31954a48c648c86d33c7d8694d1f4acc364a2b66d174851f48d25c8b8fa81a95324f4559fe99cfd0942d1949c3688524c834659f0d2a5be51a8427d4a37ca35092254827d03a68ba3e9254d55129b1986a841f542a52a50a27d032a48d245aa891be235326a81690a891f451a34a15496a2645d37d4aa7)) (br 106 (k 6 12 0x51c9b28ea71bc4e4b1284792a49ccae6619e7e09fa4abaa9a748b2a50d6f886cad3344c9ca572f45e06b32560599e93d9c909a4accfa22e7d4ad4e22e6724a751664793653cac3ea7d42b5) (br 90 (k 6 10 0x37d03599f48392b1647527cf623cdf21d4f44d2659a8446d3e9290346e569511b0af8da4e8fcad429292ac3) (br 89 (br 81 (k 0 0 0x0) (br 103 (k 6 15 0x25690cccaf2661139ca749caad458c89d1b53d20c751f63e9691986a42df4944f4895e56128a9cc64486069695e6fc353b111be4acb14e4df81a3c9c91f4b511495216f89512adf40d1ea5) (k 4 7 0x4e9329acbc9f95f1149507))) (k 6 12 0x4fa84a9254a51063da9c13e46a6c954794e254a16f886a850ab11464996240d4214683a853a2140ba9d5b50d8d94642a8552142911d5251432b5552a2452b20d4ec3))))))
(br 97 (k 7 12 0x9d16944cb61aad2e42255a5c8b90765cab54967aa4284950aacfcca4fd3aad54a4211d4e99eaf59c245784ae9a6453f2255a11254ab6b62bcb559a767a09d56a573d5389d4f4a70daad1469fabe2f8fe53d6c4b89e2fadeafae5761731b4449c972ad27a4aa2244cb92547f2cca756aa44355a8dabc56cb956aed9f03) (br 111 (br 93 (k 7 13 0x6d11298a4a3289d4cd458cacc4e96aa9ab4ad9669895aa915259896a3aa9538892cc4cad26d569230d092a62b32a4fa2a48d2cc7d3549d86a320bea9122909212466e26afeada4ab344886a95064250b4451924a8cacc8fa62a928b0d509254651d43447d1d9baa55acf) (k 8 15 0x13a8f94eb32a458c0c4a94a4e56350854922a511d1d46d24552951128ea1a4aa329d0ea4e6662c94513b334193e47d1313a44c652548a8447561555128c9521b47922d2a20c7922c9f50b55660a781a1a46d524aa4c869ac465094be064b61a83109465394e91347d1d255525449d22522b35684893e4eacc9514aa713aa120659ab56208ecf566479f459a432513e4863a48a544fd3e5491b4cd2f44e061230351cd64bd074951f59a849a91b81952ad5ab3c2855225e96a228ccccb181a1ab7)) (br 132 (br 91 (k 2 2 0x2a4b3) (k 7 15 0x4fd612a54940c2b566214999064d5664651d46e0654ab55e4451d46d2511d81847cf51d54966a127ea99564bd1b474ab819034fd5240d66ad5ab3c244b52753523a96a6697907032a55a092589332d64a524cab329c1467d47451a75662cd63191022493aad08ea3693902c2d6c834dd5a2b5654653703059d2512a96aa42bb)) (br 103 (k 8 15 0x4ed2512b6a1a8ca4ad5145549175a88d09b86875b6aa50ab915e1dec62e443a1a66a10a65c8a1a67372f2b954937152b94961aad2229ca5e4e5aa224e62255623d3923496a2e8ea569cb55664e43a893312264aacd5a5892b2441c6569c87a14c8f4f923112224a942852564e67a498ab4ad731b11345d1d5091b4752b5cb5444c4edfca79c840d856d4c48daad7227f312cd52ad5a84e5425497253a74b52545ca1444952248ca1ac835ca562e52f8e8b92a5518683d9669d5a632ad0f64590a4749f5bd724a8712e4955455b1b5785f256b08ca44ae48304c78f3f59d5762d7758eb6434a91144f1646b205722729d2448541ab4475175ca7a86a32316bbac75b2e48356b557703) (k 6 9 0xad20c9713a21b6954886a7b2d274a956a2422552b91522754d9e8ad46666284ad15b332c56a5c859a245490a48c35190b559937448834bab4ada662a5662152e2155d44ae57703)))))))))
(br 104
(br 133
(br 131 (k 6 12 0x95da453aa45c8ab2bc55ad48f2e50d909338d8b52c62ad30699cc52aac812d62a146af34cab2d6424fca32acd38db34998a32ad9a2acaf27c479d5622668db34b15691d2436923690d2455aa56adf) (br 141 (k 7 12 0x86cb5494f53f1be5357756ccf92d0c334df33e868ac6428d734cd8e668a94b4cd868cd8c8be3b866a2aaf244a92e5073716a2acb52e5a609f56aad9a2d458a6dbe534d358c630d3a3ac64f8f6936384fad4b931d9f1f) (br 111 (k 7 13 0x1312943694b0d09928e628123e50c8f47d13a9ac232836ab5aa1b51515a53a4d56b104fa18d554d4e2accf1569b34e3e47e7a3543dade6ad45654f434d264a24e9f2b4d589ad498a4a8c95322c2968e48a3a938f89f2a4b128d1d22e26c721a137254650d21a6ba191e495194354eaf) (k 8 14 0x40d51152aca9281cb5091591a50927f1955b3425a9bad5194260625b314dd17465095188ea63039085bd6b3147e1e4dd2b146a7146ab6692143d33431491a4792e56a166ad2c49512743d1eb5162851532ad6aa384895a6659947211325ca932d2a655a6651c3c4d96644c9551c258e2b45c8da294ad28d345c97c7b2245a9735b11e3a88f5a95ab3266938852d65a49ca390cc5a628e8c951acd3431e124ca32a533224299d46b23ccc457a259b252423caa212792a3eb524aaf8484c54755ad4af262a38791d4849112154a2a429224b51d455215acac2be4242a2b19819134fd1f24a8ca6e8fa271d21281a2a909d48fa27630c29090b5527e2554955d25908a92c65a4c5614662b2b0f63a99e9fa2a9143d8ed5))))
(br 103
(br 129
(br 149 (br 99 (k 5 13 0x1634b4674990619d56d51ec41a14b19868f55cb1cbc23c47498d62f95e3d86aa4e6b1ed571b) (k 7 15 0x254852c4a14552d2942e51e05f4991a44916d51f4a51723e91a8f5994ea90af2cd5242ab4354ad29d5e5991e9105090246acc55c4c8aa4e8f6a850952d52e4ab0f50f8892d2bd5a24e9fa4c7b1fc17c8bcfb16938f68f11eab44e36b5)) (k 7 14 0x41d0cb353440ad72f4445c8b354ab44b49ec9daa16aab11d55a8d7b2147b979092e4a95685c952ad20e2227a98a3a6b1674b1edbe14661cbc488bf272872d8dc4c28697972b344ca75485cab65a2ce430d2128aa6246e4319))
(br 111 (br 141 (k 6 11 0x15e5ad0d0709b8fa1a83d4d331564896a732667b16a83886a6d5e9315e8b11d5a949569622d4e6474f713) (br 69 (k 0 0 0x0) (k 6 15 0x1acad2c4731ec8313ebfaaa13caf29c9f17c89876671bc8fa58b52668d3d91d35acc19c6f5991e434d74315a58a6c2b63e2a60eab))) (br 132 (k 6 11 0xadc95374f445c7d1726e2c4ad1628aad63f1b30c51c2b50f3594ea326aab5a89128d666192516654962d54458f13) (br 99 (k 6 15 0x7b4bd2502a4a647a5f276aa4a88acca322251b0c1725589554ac6b98a9244abad8a9244ab8fa6d264ac8fa9a6610a38a6c7723d8651c6ca89366191546d4638a4a2d2525695ac6d2d4550f6aa2313) (k 6 10 0x354a595aaca326c4953383a571b262889690fea9959464ad3747e3646d2f1518dc1cb323aa38991b1ec899aca723e9298f1ab792ea711466ad8e262349129e56ab22e1eb5)))))
(br 138
(br 140
(br 106 (k 5 12 0x29a6fa83473e9454c6da9eac457a64509d428d62578b350a7c0992169ab6a8ab12858f2b) (br 102 (k 6 13 0x256710db4d08dd168ea0a9a2067519eaa4f91b95a645b95613e95d34a6aaaa0a6471589f48393651a2655a366396249a9457986aa93e95a8427ca129526518d66190344ca53a94e91) (br 82 (k 5 8 0x11b5b95e558b1534a759b4c59c0c9593e4892b27c918da5ec7) (k 7 15 0x4c8d6b709a4cabca728424e3640d2b184aaa565d2456e5594e1268324586952c44193f3d02ac8fa62b133a568e46c26606af2ac2655e46d6255b4d2f95922599b4368991c67a751134ed3340ca36f87509f42ac4a36990322c9b25ed328d8e558c72aca3619667d))))
(br 132
(k 6 12 0x155889bed3153a3afeb18ea48c6c8db0c1f4a15b9a65988f942b729cab30cb32d522236b721435966a316e58966df152d54f93d585571614f51f5bc6ca6962853568f13)
(br 84
(br 137 (k 6 14 0x151354a8a5a36a9a6694d3ee448ea5b6d4f4c2a7ab6e248ea1e95de4334955b87d2554683951ba87d4b56d429ab7113da091b8f9666ada47f93d4765e4760e31dab31) (br 131 (k 5 10 0x16a5894ed31a68ea4d3b28cb326e55b0c8ea831b) (k 7 15 0x97b4c61c44d50d32dcab4dd3e48c6c428b72669a6a8a3aa76d5a565575212da90b3ab48c24494f4d5553d27a90e2424e9ab4adaae94e3ae66232b21e5390334d2b668999e9378e86a68e87aab0330c9f18f2b34e2228cc325711ab8b328dab31)))
(br 180
(br 68 (k 6 13 0x13d08d91eb75294e4a95661966d309129e2683966df11b958ea3692b4aa7a5360eaf20e40d1e585534090740dfecd) (br 60 (k 6 11 0x1131075781a9d4555887fac4933e902cd06f906619a67d58a142c4939594e2bc8f29cea5353d1f4cd4fad42c32b5a92b6aa445194e559315798695) (br 36 (k 5 10 0x751b45889f3aad41b56261a145a90a6a8ea9108323c429d46b146935b866adca3618755996299) (br 20 (k 6 12 0x7516a2a8ea369aa910ea952c425f2b1a6519870747cabc4d9a1d52222683db4356153d368879b52a2c5aa99) (k 7 15 0x4a9f4cd0519f46d5894e2c52d57a148123e5991b2bd074f89ea7cea157074bc55c6cd595ad43548f95aaa29cc389a3e59a444d94e598852da6d2441d4dad30a797b365634c9137ccd14798b1cc32ce260ea3349533906d337cb383829da661a26cd214958f8751f4d51b67a990b51b4d54890a5892a2c429cba388ab2aa8a7f902cd2da6d4f4bc9668faaa9ea94588da953553219)))))
(br 188 (br 68 (k 5 11 0x41c28d0f8995e43d5581a5623d1b69adc4ad2a3e94aab0a8a429966b0cb3) (k 7 15 0x19e3a9593e4dcb0a432b4442699a88a7d2643d2b27d4e4ad0f444eab508eaacb727c9593e88a4d6a7d2065584fad5664b9464ad5ed529a3ea144d92e81875699465395629d5e61a54256b727ca129ca514e61aac45aa28d88dadceac70a75ce56af6692a6a8cd354668ea66479988cd90cac3e9ab0f36831e564fd34486566d1f50a99)) (br 76 (k 8 15 0x11f4f481cdd1b13369a7661a37072c29eaa254e6313206585a690cac53a666196634d3346e0e19a96c0d1b9b853b4d1b2ce3e163aea1e96a3b6119a4ab0b511672cea36d18e81a4ea9cc6261a659aa761554a99ab312c298c9c66a4231d7d98c46579908ec4c8ecad2db09214b513546da9ef246aa3630a8ed056d4b53d899413360e47d554f6a244cb319a9ea3a42cbd5719981adc59a2e89c1cd59895549c69e265647d2b576422636d615815f5755752188ee49b86f95e2c58e5192b48d348fa3b5121f2db0b0a546aa227614dd4f55507a09034cd1341c6f9f46d4752d1134ad9b2f356624ad1f4c623a9) (k 5 9 0x354b189b7c4892eb330c2c52a3e8ab52966d31314a92b42abc89a068d91b6195ecd)))))))
(br 143
(br 105
(br 88
(k 7 13 0xcd2350d4f446d09668da46a7a22cab1be9b127072cd1333d1c58525a396417286d35611271b5b93221a5cc845599b1b83a5f2b19a51ca5468b72665a86c3c8698e7fac21094492a851124b9dc9b8d9095264a2253d2cd329f09726c931f48b1648dc64559fe996690d194495452d12eb942852c6cff2ac3fd1737a4a972ce12ad)
(br 68 (k 6 12 0x3353e1fecd548915388db35324ad1b19a8115290a0f0d1224fbfd4a484652052ab70a99689a86a7a4a8fa4693eab0912a54ab3242ba90a4ad0f2365ab9) (br 83 (k 6 14 0xb74945ab7ca6a5e2d5be90cc423c815ba1a22c73558979656a2d572a513f57e56ada86099668f261aacb5204b999861b348d536421cc4b22dbf0725a84a66475865ca5c4f88f4683aa454ab3) (br 58 (k 6 15 0x478eeb727c9b31cb530cb92126f8b71ec2a65b1c5218dac2929be5f9f8ad5292e16b1b2677958c7137d2183a4cb3) (br 53 (k 6 15 0x24d131194255a07f23d9aad4cadc9b2344ad6e4d92249a941133fb355a4692aab11e458a51bd361a57956479125ac8d25942526b51565bb1c4355a55b0c2691b4cd1d43d6a2153d9690f90ae4b3) (br 89 (k 0 0 0x0) (br 48 (k 7 14 0x1feb723420ecd569094649b5291aab31c3c8b2b508f569224b92a5bb0c5a89790ae490a226f8339224fc6c7b11b95adc66aaa5ba3adf2f85f474df1d8a54c48e2862cab47d262cd254ee28646ab4591726399d1e46d5125648c860e93) (br 43 (k 6 12 0x152ad44cb916e468cd2152d5696a5c85f2430723c9b49d94569025c90a2b4b54891a4c94a335364d0971252c91aa1a4c4714d5a46d4316a7f4d8619fd1f510a956aaa8ea573d) (k 8 15 0x2d47928a66aa449c2487a1b2106fa4e6224d2e2b4a9368b5838952a466a5a54ab49fa0eb52e47219a96ab4a92e4b50da4ae624b8c32e4b583894876516e618a4a26354956a2a4c34d909124a913325525135688d1fd2a09366a12ad2a4a52543fb0cc70a5a9b5693ad47216b2517c9b21292ab45a95b4944c87510f23f84fd523c92e98a4e8aa88a99694d5a4a584cf4424995b93e529360fecd4b5215584893e3cda4491654914b095a87717d8e0caad2ad8602fa4c7799a4e87a14551e52d485724d)))))))))
(br 97 (k 6 10 0x14d8d966ad256968ad8483f9b48925e4e157072871187855c3d2b2b636cd24296a36979223aa3a8792b43d62c7) (k 8 15 0x998e6b52a4b931cb19474d61e56ac46f86b2944b8bead669526390748a4c891aa588b8d342947b2c56aab8491b0ad2dd114bcfe58aad9a43d4e2944f94a98a3a93638ad5fd6331d1d6fc4c6f8b72d4a937cc78784996eb52c68793e4892f44b342447b28258d2287a256e5496a3f8ad1d50f58b7c29ab499d3f27d631ec9149a1ec78da6c2662b54346d2641d62ab6683dad21b53d9f94a930a549aacb163896b354f2b12d475be444568da3ca5adf9986fccd279da421be4594f3349d3b4856a9586f96e9151cb14ad8eb3)))
(br 88
(br 158
(k 5 9 0x5a69a44d1b6a8d586aa489a5692ad45359d29b134968e53449b18df226d356aab09)
(br 153 (k 7 14 0x10346c53c6437c8db4cab4f8a50d584aa292d3531a395b5a4a51ab31878cd5450956c4c2ad3e2ad1b37d5a46e8eaacdc699861ff430d71b5b91b4c8b5928ab40daa214b4b350356cac156d346d9aa291b54828d063a93ecd578b1b4d6a262cd2b61e15a87b4c7324ca344dbf07206234d540cdf54a121fed337d5ab3) (br 173 (k 7 12 0x10334c49e264dd2b8183ec654950e36cd25698a92a91498da6287a4e92ad446e92b4cb4939438d9668194d4950f2b485356269bc2469a1283892c6d3b2cc8db4d2d12d69c353e4c52541c96c361e3348516509093669be9956aab51) (br 178 (k 6 11 0x41c86a0f0f22655a0e59a7d55132ad24e8c866a9b2143d1950e0e59d2753d4950d372aea1c660634d2d26c8cc0cb3958d324acd2d498a4b0f24e9dc262747) (br 183 (k 6 11 0xab34cb323689d8d070995a59a42a12ad262bbad283c3d5521e53cb349ca1c3453967191199d9573781a0e495030972255659c9c2d5ab0989919434669be498cd2a5a70720f3729ab494a83c4e3747) (br 188 (k 7 15 0x10d4dd1b21f071094fa1f132424dd4d819034bd078ca4e4dc2929aa8d9a5a9be49856cd5a7078d8a68d58cc0d2714a44c6d0795846a1b215995d5442ad9b272baa8c3cb58990346c4bcaba6953429ab1316689cde1347) (br 193 (k 7 13 0xd3424496365596689aba4965a2acb334e1a9f24a89a0f0f055a65692959a42a12ad5542ad4b83a4e2334d5a50d2869dc1ca6a0f378d9664dd3143e0646cc72d45ac0d0f14d97a4e9baa292c262649cc71566394f0344c63ace5747) (br 198 (k 6 11 0x43d5524e8da4a96a6483a26a91032b6622b6276913f92a8aaac2495a0e4ad0744d5241d1b44ed24852d5c88da26cd37d0327e59d75690974c60659853a4acd69c863224b4329cb340c9ac4e1347) (k 8 15 0x44c8b26d3b2acb334c86a0e7f29c4c859c4e12ad22644d2686a0f630ad4b7562b54f0f2869dd5493a1e4850f52e0e2ae97a9b2149c5056d549730d4dc5ce4e5366f19818c724ed34b49b21a93a32225aa56c0cb3958a6c95195a490a92528be448d39fcac1130328d43a6cdc6696a6f9264d521495a7078d88dad2cd19b0343c87a4eb515a31d2e4494a49ed227d670989d1c1530d5761e21459167092066fa1e995687fc4cab41cb34f93b426aa43c90a4e86a6e8cc0d072072b10da6a6e8cace1a6d1a874d95ad234e0f1b19a63a1e819275a88d9aa9b98f4d29aa55a4b384c4e8f97)))))))))
(br 158
(k 6 13 0x89a368cda49ba4b515142232b45e0669a372d11349cffb1a3aaac2444d174648e96b451e551576062d479969be4951384a9c6994e8d8a76fa1289)
(br 153
(br 68 (k 6 15 0x262b4b34d52550949c4caf16f0316e53b4c4a94e3eaac40e6e8d956c311a6aa1269acc6995e8da1eb9) (br 63 (k 6 12 0x9b8ee2387b46cab30cbf13236831072b0b1a56b548491555a689c1c25a356270f48503424df559135194520e8996eab20eb96992b4951327e98cdcb92ad86a7) (br 58 (k 6 13 0x8b11d6fa12b326e5cb0c5cb4c4754e4752159a3252e6e24f095752137e4a1115798f033365640cdf26ecd426264958618e61c4d374fe364aca76983548151696b346c368a95691a3eb4e0e93) (br 53 (k 7 10 0xd340cc316a2d4df92a32b323a2cd3e2f9be7fc4c8d8c78193f69cac23689da5495a9870713240d7292a328490334c90a06b90e65cb0cc22d4af2dc39956c30ca6aacc519a6b9b28559fecd2268ead521426f243d0344d53514ff356a2a7) (br 48 (k 6 13 0x37cff17c470f627caf2ae624ba0c899134953f4de3620d56459dc4ac8369c1c11c59244838191625d135183c9230f22d2140d0925c8cb7d56156cd40d0961822e0e5292eab15290ae5a6a7) (k 8 13 0x4c44716a56acc7716a90c1c2b4cd989194b96d5355d484df3360e194d559a9c9896692a562d4cd4b5094c62646e0e35466ab45aa4266a123cde54e2551d16aad0a7aca12cd1523c8a76696a84de71a3928a368f29096a84856acc7720c6fc1c4699a3355a2c8ad3350a84a9eca57131295061eca54c6262bcdf42566119a2a154b5752137e0e2940d60e2e54b4310a5a56a9099b3116a84a845aa123294a6aacd4e37cc70f2a28a71e6d2b50f229ed2cd2c68ec8509bc9349b92740d175991b53cc72acff898df838ff45d3721f0725ea79fe9bc4d4e2068bacc63a9e7fc4d0723a9ba4a89a9c8641ca315a4a9dc98d4d271c8b324aa724b371567f93753c4c69a2eb8a1e37d2707268b31ff1341c7fa4a9b92145e0e89a9caf51))))))
(br 137 (k 4 6 0x2a2b52a444a1ecd1565ca96d316709) (br 149 (k 5 10 0x27e9795a579725996b032ee5792144606d32872d) (k 6 15 0x15b4fd3124287ab6a1c1c43d554754d48455cbd3bb3a9ead911a491d4bc2ccd6cdab655d214d95731a191142498c866e4c4a52e4972ce3303))))))))))
(br 131
(br 92
(br 135 (br 97 (k 6 15 0x11354cd5264e9833329cb10ab2d55260c7cd914e589b33f1821264493a6c94f335485aaa4c13663f2b14d2349d8fadf2102ddb255aa4978fadf0d) (k 7 15 0x6796218d8db3d6a60aac47e92988a90b549636a1c7cbca9292ccc819a8a487d5255298cccb107d23d535b1525a8a9609b31f1528f9b281958958eec6b06d933c952c429d52c09031f90851543a0a9e92c7c4bd494751f5492ba2d6cb13661ad3256256a9699aa4d5822a5b3130d353962a3)) (br 108 (k 8 15 0x10b2969da1652acc9f0b32a49fa59862cccf0fa4693a59b4e169dc5c2cda72b27213aa6ce51da58bcd254f46457d05258592529c476f286a4a434954971a5254d4968e8fb4d0b9588f92ad328d87212724847f95a764749f4ad39859434ad3b61cfc3da768589e93a46d254d57485aa4a5c86725254d4f4b3216adce6e22cd130a6acc97378be57a7f0b4ee8e29a4eacc24cb329d9e8f95ed316e57926739581e4fa9e9824e89d5790b4bacc45d1949566a32353f3303ed344e54145f3a32b0b1d11a5263b6d16a61acea9a7e8bcf5521872b51d2586869abcb727a86a8c9b40886d1c4799e3d906579254d88fa66732a5872b4a82750d5ba8ccf26d3f1b) (k 8 15 0x23a4ec2ca32ac4ecacc314b2824c96a61c7cb195847b0254cad4b858b52a48d29654d3495a86b1a975d1524aa9241a768e14ea5d1c53e62182a995c2e3a24cb11d458e16ada0c4f48d1f49d549454285594e59b3d1fa583e966cf1679f1fd3faecac149adc7d4b44d0b5488fda42dcaf54a97459594b3050b0af54a972b8bab666297470b553e3aa693b0b09ed2d2b0fb0b1de2e24ca72630b2755233cb109a9d59cce72d309f2a5568982b4b7354ad2145c976189d5182571f33d0b6092b256a2a92ad4e88fcac9d2b56a8e95d2751d90a541f4eeb3877a18cf40c5c4293f2c87d23d3a51d1d2b4351647d0bec9a3d9e23d67859331373f266a296a90cac4f683478faa428b1f4865628a8baa52556c35a71b)))
(br 86
(br 135
(k 7 15 0x14916960a246928a6a866917498d88b31e63e3e45c6d8634cc3356f611b61ccc899aacfb38266c3336931b44ea623698b4ca3236c39faa409b6793a58c6d1f2dccd9aa7e9f0c0a7266b4c22d824a96e699aa66aac305265393a559814ab0e66156c1354b7336b6588a9262c129260ad426da6618ab4fb363f2b11b66898b34995896e9d81d54f6fa8666a4a9dc7c49636cf618af336570d)
(br 111
(br 134 (k 5 8 0x85935495378db344fea246c9fd0e8a928a94dd2567856d536928d459eb0cb3) (br 89 (k 6 13 0x26c6b0ab67962d3304c34ec2bd375dcd53049b9ab134951fa58c13fcd59d92546557331256084dc7da64cd372ad873f) (br 79 (k 4 8 0x2d53324ca32ac8dc4c85a7e55b04d5) (br 139 (k 6 12 0x5ac2c24c834db3d3318b58d2616a9e99e6b20d5e47d3645b4c69a8c339064d916609aa69c4c11e4ac6d9e9f9628f8b692aa4c6c6b4ee66c3) (br 84 (br 142 (k 4 8 0x182669473f4ecc344ca4adb1b) (k 6 15 0x30d3b4cc30e6a429aa6095e1873d51ccd4e9360de9f93a3a912c38f84995ec30c33b8c6a9a6d9f1b4c4a342c126a9b3e3646d4b28d3b99a1713)) (k 3 5 0xc344d831923269))))))
(br 102 (k 6 14 0x2b24cad244c7d39103172268fa16a90a9224992b37186a9a8e86793285d664a26a95a4a999512cb3ca1ac667a8e99a564f916b12871fa485659f1742c0eaa927d9e4ed2672436331b) (k 8 15 0x8bb32890af61a1651aa454aa28bde49fce445c8f9cc9421543618ab4fc649296a8b94b2165619f3545d3f08f67cac24586679824c96b1f42d5227e95856ed251aa5459eb0cb110a548fab74961a232b4912a5b04b517b1867b52e3e988a3a4c57a8ecf2763685a26a928a25d825a889a329d2791f44d0b54acca594558d024654958d3a6a96f25e371711b54a962a54b608678ea4eaa48fd2e8b2b998859135bd6654a752b2968ca1695ab7452ac5992692bfc2750b54a4a8cc6e72d3))))
(br 80
(k 6 15 0x28c6799b0b2acb7057cadb24ad523bb0c2a59e2bc47d174ad3a4668a32a6f334542569d4de66c36c96e08b6cccd3f25c6cabdaa4e44d4f6a9957334344956b2ae669d84ea773389b0c99b55beb3)
(br 89
(br 111
(k 7 13 0x24a9cded8b0ce9caac48a3aa2a734b27e8edaca5d8c98947476429cd0c0954e9ec92d2cab699b228a4ad2c34e9ebb86e274e6ab6784696a4eaac4aa634b60ccc4651f45d833b13f4d9569c89caae661bd35475399db0c4193e526c6495314653b9c89ccd62b13)
(br 138
(br 90 (k 6 11 0x23a69da43067a36a3b3926429c9ccf4a9699b213134da4796a9867d23a4f92225688b3c9124d524c986609b295) (br 108 (k 5 10 0x25647b4cb7515370fa6198214545a6e9dcac9f9ea5414e89a95a65b98660c643ea32d5) (br 97 (k 4 6 0x12b4dd2a4eccc9591eaf) (k 7 15 0xfaa51b458a544e54d1f46d52c6444e324492a8ea74898a72249d4aa62a9029ccc9945d1d2a53d44899564a95844cf1254d751d14528c8fc494523eb33d4a8a2cf44fa72b1a7689a36324d4a9254555634e666859a7194eb0498a3213254a553146582b709ea3a896093a5495e30469a753f2bc9f8cb54274a93e8a94a8a53549d4e632cf))))
(br 108 (k 7 15 0x14917d3e8e226d550d494ea41a3ad30aea92b6a550d495a6b1925434a958d5e3067f2b30c6a89bd7553292aed557d5346adb4b8aaa97afa8fadaa6d15114a89da7c9ba8b2b227559e84b9b46aa82a28b1aaac69d2ab3d12a60d76323547d2939d5b54d4dca999e9fcad5592ccc8ba3a1029b9f4659287b30cb126c699629fc2d3b3063339) (br 97 (k 3 4 0x13b334acaf) (br 156 (k 4 6 0x5893ad31314cc9d69ad4274fa9284ecce32cf) (br 103 (k 5 8 0x274b525648aa4488d54e89d435625a8a4ada954c50d54c844852a86a3345) (k 7 15 0x5892685a357d5752b4744ce329d0b1a393a2c6ca2ab4b2faa6d1d6350c6720ca0cae3e2aaa512aa93048ca76160ab58bfc4a955419229d0832453a27563634ae66d31198594e2a47fccda6af1254cc75275a6b524a8c86090d5894f211338ca7a4cd0695a3a9d69886a62d313169ccd524645493ad35796ad5)))))))
(br 97 (k 6 12 0x1374f49d5146984eb4d375492b4752143d8213a4ad1f0f6ca5408eb64af4d5314be7695aa61f0d2429994677) (br 137 (k 5 11 0x669a73504aa7254b4d3155e2a998d933ccd3061f2b1b317) (br 133 (k 6 15 0xa928c9990651a7245abd15035642b0a8a52a2e8b58a1a4f952cd10d66aac19a8b45e624f95234e9234e4a34d154aad4113311599ea55198a93908b2a59b3111f45c964224b212a5bec1) (br 105 (br 134 (k 4 7 0x5bc7cd94f4af16255b3cdf) (br 84 (k 4 8 0x1828e91a4ea5499a733d4c47d) (br 139 (k 5 9 0x23b314949512b4e67a8e93ac113acd1aab116a3199aaf) (k 7 15 0x11543c304cd15c65276664f51da293122498a562a4c5259c93f514558ae4eccd393b8c112ab72bd032b0c12d56d4a869304791948d2948918295988ac9b24cb548f27295aae4a1534e5825596e8b8c88cb04af2dcc6304b52dd43157333b8c12bc98ad50321)))) (k 4 6 0x4951686b34cf26292a1ec1)))))))))
(br 134
(br 86
(br 102
(br 133 (k 6 14 0x12d49d0314a29712a0a629923646d13792624de5a538df4b5314c851cb56352d5155d3f23ea7a4edf50c8fc6d13592a2c0a8a8eaf246e8228b2d49c93b5662a913f55dbe4de3719) (br 143 (k 7 12 0x16396b4c8ea6aa2a5b2b24b3b24f132265d9869fa96156d34ecbb4acc3a192b44dab0f1271ac4967e87a6c8b25b4b698d35584da970f22d2789b7c4671a87af6116bb37c9f126b1a26ab0fa92b4d2e25c449b50fc28894654a5454143ca0953452826fa874923244932a49c5374967e1c53744d4911e4393655b7c0533f699766f1565ddac4b6827d28a44e1ec317987c959f1b) (k 8 14 0x13f2f91252c0d131314ca9244d3f40ca494a9fc6ea28cac423a77ada4a24a61d0c992371941881a5b5b9b887a5a8d94a992b25909ba563fd6e7e97a2f194d95b1124c8b30322d4e26c81a9ea2bb0525a654af2a3a6ca7878bb4de4e56d815153f4b5479582251941a9f430f635956a74ae06525251595865a2ca5e25f5b8c8e25257992a6c4fd3616cef3709b4dd11548c38ccae3628261a4b0f21edf29ea98a0a2487b6ecdac749292baaa6b6b2cb46fa229ba4b512d25452b54c9ca4c6e26cf)))
(br 106 (k 7 15 0x20cb326ca79becf4f4a7132349694488db7c4f6d242cda51b4c67a1688c0c8fc3d5210337c69265419eaa4251e8cf47cb92dc921a65dd249958cb4282a926453da5195d85da172d5d52746d035c9626116e579325257623e9b94ebb2dc819beb35488f94ebb2c4c3510a98f9510b26125abaa244ca5d4d5d853aa2bbb4881d256291) (br 103 (k 8 15 0x2bc88ae55922ea897245c7d30e365794e24e1dc8f8da17456f8b95461e30ca72e55181a74275665783b9669d5d89d28caf13abb0e4c25a4525255792461408225a64ed24bb5885193ac32bcbb4285195e5992b4dcb35da26b20da3195e59da41b4dea38819b4636196657d24d212b47d37ac91fa4aecb224ad343d03164af2049f5ccb489a3e858c345c50d174da56124bcd163ebb2be3622e61b4e4e2ec599766f16928d665d9f44bd66c318651a9e0614e3eb4d171434d94653a5e81b0caf036d6cc32e65634d4330e3e8baee1e43d2725a87c4d03136878fe1dc9b4395f1b42c46c534985f42d3646e6e59aedbea9) (br 111 (k 7 14 0x5592d2a636a5c7c448ea3593b130a58fa9c548465499f9494497c44a0ca54963e29292cfd31234a54d91f4bd0f53aec13655a763e1371f235524885493646a93451b52d244a55dacc4b4a28d69d2467e4fc9faa43f94f50ed29fcb5124b551244a8a8a48d0d661fc54859a7f2d36946a2a767a089a1a62830a4cfc892f88941a4b1f13f49d4ba2a5a98cdd76c3) (br 105 (br 150 (k 7 15 0x1661869b22d2b22297986a7494b3adaeca085eeeea5ade7fa1f412a34fa1ac218485564b9928a915944d0428289ace5497295258dc7cb4911aca921b4321e84ed04b145c9227449308b25c8c32ec8924d1f29ca354cf4929530b) (k 7 13 0x4464e818c345e3689292910dcaca88a764e9fa1f59164599a42ed6342d69488d2852565990f4452f07724586bac6e3e5384ea3f27057b0d3a5da2f1b9ea16a92569eaa2858c345e4e2ec2e69ab0c7e1e1071f5450b07b8faa258a7ac345e3745)) (k 6 15 0x1454ecf49bade97820cb9b4a8b1f1fca2cbcb4a8a5f1698fa5ea2d34514538f91f95cfc36aa296a6e36bb14d9ea36af02a34d549171f5d95f0f))))))
(br 92
(br 108
(br 146 (k 6 11 0x2bc9790a1e8da3ca308facc3fb3c9790b5443d21604aa2eaba9692b11e519555d4ad6449e5689889c9cc34ac44ba9758d8972cb3f90a2285) (br 139 (k 5 10 0x12b27cbb96a8a9fc444456996a32d526e23d9e9fc6d0f) (br 83 (k 4 8 0x22297c0c7d4b45bc3c88a344b63e87a26d5) (k 7 15 0x678f72b20ca32ed372429ba76176d54be5696acd130b328c8533c899bdaa48519979271264b90ad326ca32ad135b91340cab88d3c6aa3661020c9b5489b638ee3a8fa7b0833da54a690f4aeb28ca16362b290cac8343d6e5191305720d2d2face5bcac428fa51aee22c3))))
(br 105 (k 7 14 0x2dca306ad051795a3b1b23f0f11b4fcd543d274959e5396246cd549e7b5d0cf2c4bb4f488aa5862571b40e828b91128d4f450d52dd1195892a3f2b2c50b42888cad0b4e8b4aaea2a149d5d87b24a6ab3c46cc7a094ea79aa92c7e1f2d0b71aa95aab4110687a9c88b0d258fa3a1ab1f5d82a45553a4ad528c9d46e1721) (br 106 (k 5 7 0x23e25a8baa6361531b90aec9093212acf548fb03) (br 97 (k 6 12 0x33d1d8dd140cf42c6d11a2aeca3051aec95a26cf176515119596f1f8daa42ed2b8dcb48daa6a189fcac2149d8da224caee3f2111b678994467b0308da4ac70892de36a98fa070f) (br 99 (br 146 (k 3 5 0x95a165196721) (br 136 (k 2 3 0x8fa6517) (k 6 15 0x11f2262147d4ac4d90f1f44c8310abba090b3789b2ec838bc6c2953f25e36992365da16a30aea4341141a2a42998dd3459a7a2cd1b26e3eb7))) (k 4 7 0x11b11725b418da4292aec4ae3657a070f))))))
(br 108 (br 106 (k 7 14 0x1b4651be45a2e53aa43a8da710ca7910b47e42939f420b62bca04539be81a4e89095c951727e4e6f9772bad28da7d22cdf81a5496a268187595a3a4184955b4dd6993a4297cac9da931713f29b0f0b24e41a6ea4a3a90a5f035da644ad2f819554f55113f594664ea1) (br 93 (k 0 0 0x0) (br 105 (k 4 9 0x28644c8b29d1f88a2e9d2c525) (br 103 (k 5 15 0x12b121474df4be069ba3e8baa649d1d4b62612151d3f8195e968c39391f1195a169d28497a4ab1) (k 6 10 0x12b22e89952264a981c4493a7f2512d89b7c4c8de9a90319d1320c89c75be08b4ea442f9172b88a4ac311d81a868f8c71cc4bd870322ca79592d8993eb7))))) (k 8 15 0x2c469354a922297a4a9d92f445252c5a657a161a71118f2f4959e33d8611d63aa5ab2712d92a5e0a996b55a6bb24a16e88a4b1f69a1623b0b15253b4daa4ad4318e92a870b679114950b1aad35d987210b19ea225da16147589772f4458e14e45a8c9092b29cbb54c459e4449161851d5190aed3d0da1473790ac48d254a118e679625d8b12ee824caa5ab031216798e0be539068eaa491254448f22ec83475529d25f030bb29d52d569927474cf29d1f244679aa5498f2d89889aa50315241b3d86df))))
(br 137
(br 86
(br 102 (k 0 0 0x0) (br 89 (br 105 (br 129 (k 5 8 0x2d44792a23cab225224653a3549d54b3c7f9aab1) (br 149 (k 4 6 0x67cb4b142c9e96285ce533) (br 139 (k 5 7 0x5ab3d0b1615265a5ad4b42e4e5256f5551999a742d4a99689d42cb12a6722c612d5) (br 179 (k 4 7 0x6accc2d4a9679633929258c250b) (k 6 15 0x296cf19eab24e9ca5ab123296a749cd8496bfc2626fa977147491968c5cb44ea8eff5455237d6a14310da34d54b99a752d13aa92450b14f4eac67223c654ccab3548fc2c6aac61349))))) (k 8 15 0x4de3e2753716e7a27666df1334ead45193799a3e47d333fdbe85899b7ece49ca31272634b4ee3e1b4b59eb7ea695b040df999bc6723d3a232465399eac29d6093328ea2a384e9567fccca351d1211ea39fec158c0c6fa0647adc5488f2a54623c10e129ca7413c671bd4b62d6f4e91ea32a6064b5612d423d375496a55423195414e8a348d2c368b61bd46425229b16a6b6fb3c283394ea1245c51c255228d27054b3e5a33e124584ad9f49614994f53b035a909136a92741ad9e4b5338fad48b6f96ed5)) (k 7 13 0x4d61ec1274d528c23ec328d1b60aa426643cb6c328d8295525171029389d33ca5936a7133a4b0a98d9d0b10f5393a85cac2d54e4b9464da4f17548619464bb04a9525174ab4c28c27e628cccc3aa773d5393a61844a7aa7699aa1194b4c24cd0ac11334f582971fc2c9024aa6a4b533475a198973a4a7ab504fad49547a744792e14ca723d1b49986a96796303)))
(br 83
(k 8 14 0x12d43d1243c8f6792ed33046792ed90a54e92d4f496a943b91e3590654a75822952d4c4972c45bcf5a643d8625a9e94a4eb043a9071167c0c365a642cd96093a4ae5a34cee1067b26e0717047606b5275823f9aa9f0a5458a511e6f946b52c6c2112328e33d22b192553a16a52a3c6cadd560994ae66d340d7234d092de8f1ec69a064e51d5aa8c2d4f6a98b635b7d9e27d1d22a84933388cb191b2b90915a6066f9b224ca98a93d84a544aa4a13b0328c9734d72b560860ccd1528c4c93a274a92d49f99a129682a69e4fadc3f23d2f9596f8bb4c4fa3adf6a90913a46c0d86b3)
(br 80
(br 102 (k 0 0 0x0) (br 92 (k 6 11 0x13a33e1e47c4790a35936cf29636c7021d2659ad59e5486196641b3d3a58c0c558559371b126559368bb5525678cf4b94a40c4f64e81b5427a8d66d9) (k 8 15 0x464891ad4654957030b59b8a5ce451aaa8304ac64893da4451a6d3aa9b7c8484994a4688d2cce46794a912aa45a0dbe2229d13a67a171926c772554642cb14cb1c152754ad1d2668fa453a52adc27483244956f849d396fa8697a75252acf64e52b20d1d4c96a2649125e9d5bb64819162668b917034e84ec0c8b5489d2a62a1334ece5152a424d549f6f91522a4593b0313edf5a8a4c7427a8ec0ebb2b2076337d4b2ba8e87d476ea23a7d1353d4e8b545ce49ca3292a7b2707d9eaba8ec55b2d52125a82a58e48b7c7b2651a4550940c1367b24c972348b0ce8a92e72555061171926c8948b7c47d2241a57114e956c3)))
(br 77
(k 7 14 0x54407b3e8ca9d296324f51d92b649a8b1b1ccf26ad352e8e34c992a4b548919496724fc2422cb79c93e37d1219f394ac9f92a632d19e61a324e51d255314658e9a8d331d2f2de571509d2a4d530c932c48eb667a14d4ecf4d9a48d330d121b2d331c4cb0e3298c0c8f9620a56389731cc359ce5b22a45a9532b19e4cb1c9f8d8d92c492b3e1e0c34ecf4d50972cd8630b6606b9)
(br 74
(br 89 (br 138 (k 6 12 0x9d33cc31226c92f84a664749d5ab04152369d4936393d6c98699099609525a9b26999ea313a6196a2c49d225196099e51d344cd8261848b065eb70b1366aa488cf4fa3adf) (br 132 (k 7 15 0x1aa8b1ecab23e8587d495b251a67551824b9114e9525192f126c16c94949465464896a93347d6e5a8609aa33b64892c5a627ad92c88d1f49d4f4eb470894650ba69194e8fa9109347d0b609be5a9a69f) (br 129 (k 6 12 0xc161d5122c5851960ac4911825c96254aa29d1514e92b54b3c4ead45cb1abf837c81608e2889aa9d5b6aa51d2f9e89d5753d4cc8b5fc9ec449911ec107daecbe56d9) (br 111 (k 5 8 0xd92668ca44aadfd6313726b333d8d645a0c67a7d1d) (k 6 15 0x3551108b916d523ca32874b265a688aa491187512168fa5e2c49d69b0467926b5092933494d68eb1aaa9e81f8e23db3e565557d44451a5e36cd419ea7a663dcad55aec9495cf64ea8893cae96d9))))) (k 7 13 0x354b488ba4cd330d9e4d5178fa16c11523ea141871b43c9aa573326661c0d1760a748192740ed22361eb50ff60a1e5a895a3ad343c1ad8299b1d474e8d30c792c6c609675ac0c8d9ab0f679635d0754964ea38d330cab958929569ecae9619e55d1d2b9982d71a9d4f6361828da929d2361ed9))
(br 92
(br 108
(br 89 (k 7 12 0x139126754752b09c9ec9a9c62212f4f0fd1f23c23e72939bd6e4e43eadd4611e359064bb0c9360a749ca9681a5a4e6822dc37a8e664e53d4b64a06f23e72a38b8a35aa94106979bd46206a34795640d26d5) (br 99 (k 6 10 0x11b495112dca304f66a0e81daeb0c454e946c12762164a8da22185825b83e83ed265a4293b3913a969d546a5) (br 139 (k 4 5 0x34ca1a8c3b90695952c3) (k 6 15 0x1871b2dca33549e8932dca33e8ab9988eaac9734ca35a91d2a50f61c0c5493a9ea5b35186559625284447f6794a429645a8de8f20cd32dc7d19ec35483eaa5032b))))
(br 133 (k 5 7 0x4e5474ac9f28c9698292a9653c8f9c92b25651b1e4ed3) (br 88 (k 5 9 0xc733cd523434c9763869a96060e25bb4d035998667a742951f4b53133d8e85) (br 143 (k 4 6 0x11d4b54b18f2728e4fc6c5491b1272534d8f0f) (br 103 (k 7 14 0x11e9320d2f2cc9592b4765aa588f2a4972ae7245c4e9664192ec793b4c5582053e4392eb52948d16a61a758230c7d13d95a8e2ad3eb58888e92b4f956b521496a7aa9156d36ac0c2756a9998611d47b4cc3c9827d6a2d4616090a11ec73053a54a4c4eb0cea294c326a9f92c6c42895ccc4098eb530d8227e4a2a5ab0f) (k 7 15 0x28d6b35a5643e36c72dcb321ec3166d5111499a64f96e31d460fa8b91ea940cf60992dd1d4ae6645d3552d2b93b4c99c0d662a423e06b36185566a6b2cd1904ecb7478d359876ba2b3271871b9a9533d60a7411ebea225b982c71198d96f3349863a75465584ec0d662a52b46d0314b59a5654ccda66ad1c1a6b330d3a89))))))
(br 90
(k 6 10 0x42ca4b3c3aa3a16535b0a56444526fa45ce4274ab6aa232b1be6aa7c54a931d9e9f448a8e6ca3a3651d38a5725)
(br 78 (br 140 (br 50 (k 5 10 0x4cc37db24f587391b2bac9d150a537cc34cc246c899c241f4f51154e6a1893349c6cc24dac1) (br 68 (k 4 6 0xc137c6c982bac0c679870918715) (br 32 (k 5 12 0xdf40d0945420d6351d1d6c98e3b1b263f046a9326198e555646aa1263c2c4f66ac1) (br 20 (k 5 7 0x28e85a2b85102a49399ad54679be1becf6c939455a645d8e365867d) (k 7 15 0x1d6ca8e85a2b851154e50926502a49334e66b55127a39535c5492de724d5493a9114f9498ecf4013e813db3d47036a94a11d3da5685b3db24ac5252b4d672ae92f33272df25655c9c2ddb303455a619ea7ce52f2dcdf11655a0c97cac6ca451d6390316e88b65867d))))) (br 158 (k 7 15 0x42430cb72577d9cab288a13791694e509ae9b2b8a6b611b26f95d819394be5a36613491826a99e61a8e49d3345656304cf2953e8ea246fa126c8df6399e365156a94725f2b27d1d449046c99e6185b91739455aa0ce67986834ac609aa67a7d1d449348aa12445616c88aadd8e678d934ccf449949599e6191d19db26a92b54d4918667cd51271) (k 4 7 0x40c67b6427d55245be81b4cc3))) (k 8 15 0x13292946c714655b4cdf0b14b48cc55096388aa65a616222eb184c65461bf09212791a7154488946b545584e4fa41a3a38c95325b46d8c88344b64912ba40896a649f266899288aa26624c4e2476320a3a235d2067a8949519112369026546b0451ca4cad1d5548acc5aa61851ac4df224cf30cfaa91323698e3c9221228f92a22245092251540d460eac75484567292922c76f8b147c6b162895b84e6c33d223194944caac15739245554ae4a4e52b24632c76c86392254a3c27244df593494fa4f5191c4dea32621235b92b7d9ea5)))))))))
(br 108
(br 141 (k 5 8 0x1f48f8fa9d4f4638754ab0c95a8e819036b2da9eccc3ea7b25) (k 8 15 0x34d3b4ac354855da7695ccc47d5c2ed3b4ae73454fc4de66a1c84a0a424846160917485aa92885234c1274b8c76670b1766388ea7ad5446664ce8a0d36acccb74467f1f1a6ff0b32551731da64fd179d8a9acd4347d2145e66095216ba5d2ba4a9865d90a6a9f48d03eacd6e999828b8b331d869d13e6090a409aa92c76572713a2754a4a820d4e61a756d4f51d2358245c275064690a5da9cc3272b6a7a7d8887d08f618c39994e9d26653a956e53d375b52b28aa0b0aa4c74c6cf48d26dab03))
(br 144 (br 105 (k 5 8 0x534d52065994a4aadaae9f42cc954189cacc953a9769d) (br 96 (br 166 (k 4 8 0x10b08d598f2269aa5290abb) (k 6 15 0x132752242eccfc28bb272b33293340d2baa92a9d13bcd1862eca330d3a4d11f21695a72b34e9744ac3291abb2553bbd2168feb48b93261df4aba4b6d0a7a398d1669d9988f2cecb5d)) (k 4 9 0x81a364d89b2cd7646e3e85b1c81b3cd5))) (br 96 (br 141 (k 5 8 0x40c8f31caf95e4f9766791f2b0ad51c5b99f2b27d2a4098f1f) (k 7 15 0x4eca327c2562e5998e95aba858b345cc793a72d310a14eaa90b3345d5a46a7a0cf31d33aa83acea7a9d214a5ae8ab98e9d19428d3a75354a5c2857ccccf42d2a19e4fccf998a7a3a756d266ad4f66b03)) (k 7 13 0x2341148181a36d51a634d028d90347d864a9351029ace458d758e851769d859c5d1f1452ed672724ec728a956984191e4d9492663ec727e362cc950a31664b94a999cac2264978da22c726659b0c4793e4a8c329e228db3e069d))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, false), (124, false), (126, false), (128, false), (130, true), (98, false), (110, false), (112, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 125 = 1 := hmem (125, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.main
