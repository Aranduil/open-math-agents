import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (_M u b d : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  match Nat.beq b4 0 with
  | true => 0
  | false =>
    let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
    let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
    let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
    let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
    let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
    let u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight u8 d8))
    let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
    let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
    let m1 := Nat.lor r (Nat.shiftLeft r d)
    let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
    let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
    let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
    Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  by
    simp only [two15At] at h
    split at h
    · simp [Bit] at h
    · exact (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
lemma mask_tile (g N r : Nat) (hN : N ≤ 279) (hm : Masked N g r)
    (hbound : r < 2 ^ (560 * 2 ^ g)) :
    r &&& tiles g (low N) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : r.testBit i with
  | false => simp
  | true =>
    have hue : i < 560 * 2 ^ g := by
      by_contra! hb
      have hlt : r < 2 ^ i := lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) hb)
      rw [Nat.testBit_lt_two_pow hlt] at h
      contradiction
    let j := i / 560
    let k := i % 560
    have hi : i = 560 * j + k := by
      dsimp [j, k]
      omega
    have hj : j < 2 ^ g := by
      dsimp [j]
      omega
    have hk : k < 560 := Nat.mod_lt _ (by decide)
    have hkN : k < N := by
      by_contra! hx
      exact hm j k hj hx hk (by change r.testBit (560 * j + k) = true; rwa [← hi])
    rw [Bool.true_and, hi]
    exact (tile_bit g (low_lt_512 hN) hj hk).mpr (bit_low.mpr hkN)

private def Under (M a : Nat) : Prop := ∀ i, Bit a i → Bit M i

private lemma under_left {M a b : Nat} (h : Under M a) : Under M (Nat.land a b) :=
  fun i hi => h i (bit_and.mp hi).1

private lemma under_right (M a : Nat) : Under M (Nat.land a M) :=
  fun _ hi => (bit_and.mp hi).2

private lemma under_or {M a b : Nat} (ha : Under M a) (hb : Under M b) : Under M (Nat.lor a b) :=
  fun i hi => (bit_or.mp hi).elim (ha i) (hb i)

private lemma lean_rshift {M a d b : Nat} (h : Under M a) :
    Nat.land a (shR1 M d b) = Nat.land a (Nat.shiftRight b d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Bit (Nat.land a (shR1 M d b)) i ↔ Bit (Nat.land a (Nat.shiftRight b d)) i
  rw [shR1, bit_and, bit_and, bit_and]
  exact ⟨fun ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, h i ha⟩⟩

def force15Core (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  match Nat.beq b8 0 with
  | true => 0
  | false =>
    let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
    let st17 := shR1 M d16 M
    let f1 := shL1 M d16 (Nat.land st17 b16)
    let st16 := Nat.land st17 (Nat.shiftRight b d16)
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
    Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b)))
lemma force15Core_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {g j d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd17 : d ≤ 17)
    (hmb : Masked N g b) (hbnd : b < 2 ^ (560 * 2 ^ g)) (fb : Fact N c false j b) :
    Fact N c true j (force15Core (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  have hb : Under M b := by
    intro i hi
    have h : Bit (Nat.land b M) i := by
      change Bit (b &&& M) i
      rwa [mask_tile g N b hN hmb hbnd]
    exact (bit_and.mp h).2
  have h2 : Under M (Nat.land b (Nat.shiftRight b d)) := under_left hb
  have h4 : Under M (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) := under_left h2
  let b4seed := Nat.land (Nat.land b (Nat.shiftRight b d))
    (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
  have h8 : Under M (Nat.land b4seed (Nat.shiftRight b4seed (4*d))) := under_left h4
  simp only [force15Core]
  split
  · intro i _ hi
    simp [AtBit, Bit] at hi
  · have ht := force15_sound hN hj hn hd hd17 hmb fb
    change Fact N c true j (force15 M d b) at ht
    simp only [force15] at ht
    simp only [b4seed] at h8
    simp only [lean_rshift hb, lean_rshift h2, lean_rshift h4, lean_rshift h8] at ht
    have hst17 : Under M (shR1 M (16*d) M) := under_right _ _
    simp only [lean_rshift hst17] at ht
    let b8 := Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d)))
      (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) (4*d))
    let st16 := Nat.land (shR1 M (16*d) M) (Nat.shiftRight b (16*d))
    have hst16 : Under M st16 := under_left hst17
    simp only [st16] at hst16
    simp only [lean_rshift hst16] at ht
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8*d)))
      (shL1 M (8*d) (Nat.land st16 b8))
    have hst8 : Under M st8 := under_or (under_left hst16) (under_right _ _)
    simp only [st8, st16, b8] at hst8
    simp only [lean_rshift hst8] at ht
    let b4 := Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4*d)))
      (shL1 M (4*d) (Nat.land st8 b4))
    have hst4 : Under M st4 := under_or (under_left hst8) (under_right _ _)
    simp only [st4, st8, st16, b4, b8] at hst4
    simp only [lean_rshift hst4] at ht
    let b2 := Nat.land b (Nat.shiftRight b d)
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2*d)))
      (shL1 M (2*d) (Nat.land st4 b2))
    have hst2 : Under M st2 := under_or (under_left hst4) (under_right _ _)
    simp only [st2, st4, st8, st16, b2, b4, b8] at hst2
    simpa only [lean_rshift hst2, Nat.mul_def] using ht

private def force3Lite (_M d r : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let pair := Nat.land r (Nat.shiftRight r d)
  let mid := Nat.land r (Nat.shiftRight r d2)
  Nat.lor (Nat.lor (Nat.shiftRight pair d) (Nat.shiftLeft mid d))
    (Nat.shiftLeft pair d2)

private lemma force3Lite_sound {N g j d r : Nat} (hN : N ≤ 279) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (hd : 0 < d) (h2d : 2*d ≤ 281)
    (hbound : r < 2^(560*2^g)) (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Lite (tiles g (low N)) d r) := by
  intro y hy hb
  let x := 560*j+y
  let M := tiles g (low N)
  change Bit (force3Lite M d r) x at hb
  have hprove := force3_sound hN hj hn hd h2d hm fr y hy
  apply hprove
  change Bit (force3 M d r) x
  have hmask : Bit M x :=
    (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
  have mbit (z : Nat) (hz : Bit r z) : Bit M z := by
    have h : Bit (Nat.land r M) z := by
      change Bit (r &&& M) z
      rwa [mask_tile g N r hN hm hbound]
    exact (bit_and.mp h).2
  simp only [force3Lite, bit_or, bit_and, bit_down, bit_up] at hb
  have hh := hb
  simp only [force3, shR1, shL1, bit_or, bit_and, bit_down, bit_up]
  rcases hh with (hh | hh) | hh
  · have h2 : Bit r (x+2*d) := by
      rw [show x+2*d = x+d+d by omega]
      exact hh.2
    exact Or.inl (Or.inl ⟨⟨hh.1, hmask⟩, ⟨h2, hmask⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩)
  · exact Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩

def step (dm M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  (r, b)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j dm : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hdm : dm ≤ 139)
    {c : Nat → Bool} (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step dm (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, hrb, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact dm s.2
    (fun d hd1 hdd => force3Lite_sound hN hj hn hd1 (by omega) hrb hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15Core_sound hN hj hn hd1 hd15 hmb' (land_lt_of_lt hMlt) fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
private def laneFlags (g m : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  Nat.sub (Nat.lor m guard) (tiles g 1)

private def present (g m : Nat) : Nat :=
  Nat.land (Nat.shiftRight (laneFlags g m) 279) (tiles g 1)

private def gatherTwo15 (u b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, p1, p2 => (p1, p2)
  | n + 1, p1, p2 =>
    let x := two15At 0 u b (Nat.add n 1)
    gatherTwo15 u b n (Nat.lor p1 x) (Nat.lor p2 (Nat.land p1 x))

private lemma gatherTwo15_sub (u b : Nat) :
    ∀ n p1 p2, (∀ i, Bit p1 i → Bit u i) → (∀ i, Bit p2 i → Bit u i) →
      (∀ i, Bit (gatherTwo15 u b n p1 p2).1 i → Bit u i) ∧
      (∀ i, Bit (gatherTwo15 u b n p1 p2).2 i → Bit u i)
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, p1, p2, h1, h2 =>
    gatherTwo15_sub u b n _ _
      (fun i hi => (bit_or.mp hi).elim (h1 i) two15At_sub)
      (fun i hi => (bit_or.mp hi).elim (h2 i) (fun h' => h1 i (bit_and.mp h').1))

private def choose (g M a b : Nat) : Nat :=
  let has := present g a
  let full := Nat.sub (Nat.shiftLeft has 279) has
  Nat.lor a (Nat.land b (Nat.xor M full))

private lemma choose_sub {g M a b : Nat} (ha : ∀ i, Bit a i → Bit M i)
    (hb : ∀ i, Bit b i → Bit M i) : ∀ i, Bit (choose g M a b) i → Bit M i :=
  fun i hi => (bit_or.mp hi).elim (ha i) (fun h' => hb i (bit_and.mp h').1)

private def pickTier (g M cA cB cC cD x : Nat) : Nat :=
  let t0 := choose g M (Nat.land x cA) (Nat.land x cB)
  let t1 := choose g M t0 (Nat.land x cC)
  let t2 := choose g M t1 (Nat.land x cD)
  choose g M t2 x

private lemma pickTier_sub {g M cA cB cC cD x : Nat} (hx : ∀ i, Bit x i → Bit M i) :
    ∀ i, Bit (pickTier g M cA cB cC cD x) i → Bit M i := by
  have ha : ∀ i, Bit (Nat.land x cA) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hb : ∀ i, Bit (Nat.land x cB) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hc : ∀ i, Bit (Nat.land x cC) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hd : ∀ i, Bit (Nat.land x cD) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  exact choose_sub (choose_sub (choose_sub (choose_sub ha hb) hc) hd) hx

private def preferences (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pm := gatherTwo15 u s.2 17 0 0
  let base := choose g M pm.2 (choose g M pm.1 u)
  pickTier g M (tiles g 0x3ffffffe0000000000000000000000000000000) (tiles g 0x3ffffffffffffffffe00000000000000000000000000) (tiles g 0x7fffffffffffffffffffffffffffff00000000000000000000) (tiles g 0xffffffffffffffffffffffffffffffffffffffffff80000000000000) base

private lemma preferences_sub {g M i : Nat} {s : Nat × Nat}
    (h : Bit (preferences g M s) i) : Bit M i := by
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hpm := gatherTwo15_sub u s.2 17 0 0 (fun _ hz => by simp [Bit] at hz) (fun _ hz => by simp [Bit] at hz)
  have hbase : ∀ k, Bit (choose g M (gatherTwo15 u s.2 17 0 0).2 (choose g M (gatherTwo15 u s.2 17 0 0).1 u)) k → Bit M k :=
    choose_sub (fun k hk => hu k (hpm.2 k hk)) (choose_sub (fun k hk => hu k (hpm.1 k hk)) hu)
  exact pickTier_sub hbase i h

def pickMask (g M : Nat) (s : Nat × Nat) : Nat := firstPerLane g M (preferences g M s)

lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i :=
  preferences_sub (firstPerLane_sub h)

lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  have hM := tiles_bound g (low_lt_512 hN)
  have hp : preferences g (tiles g (low N)) s < 2 ^ (560 * 2 ^ g) :=
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => preferences_sub h)) hM
  refine ⟨fun j x hj hx hlt h => masked_M N g hN j x hj hx hlt (pickMask_sub_M s h),
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => pickMask_sub_M s h)) hM, ?_⟩
  exact fun j y z hj hy hz hby hbz => firstPerLane_uniq (by omega) hp hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect (table : Nat) : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover (table : Nat) {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect table h code s).size ∧
      ∃ j < (collect table h code s).size, Fact N c true j (collect table h code s).red ∧ Fact N c false j (collect table h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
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
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover table hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover table hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma b {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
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
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)


private lemma laneFlags_lt {g m : Nat} (hm : m < 2 ^ (560*2^g)) :
    laneFlags g m < 2 ^ (560*2^g) := by
  apply lt_of_le_of_lt (Nat.sub_le _ _)
  apply Nat.or_lt_two_pow hm (tiles_bound g _)
  rw [shl_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

private lemma laneFlags_split {g m : Nat} (hm : m < 2 ^ (560*2^(g+1))) :
    laneFlags (g+1) m =
      laneFlags g (m % 2 ^ (560*2^g)) +
      laneFlags g (m / 2 ^ (560*2^g)) * 2 ^ (560*2^g) := by
  let S := 560 * 2^g
  let x := m % 2^S
  let y := m / 2^S
  have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
  have hy : y < 2^S := by
    unfold y
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hm
  have he : m = x + y * 2^S := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hg : tiles g (Nat.shiftLeft 1 279) < 2^S := by
    apply tiles_bound
    rw [shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have ho : tiles g 1 < 2^S := tiles_bound g (Nat.one_lt_two_pow (by decide))
  have hle1 : tiles g 1 ≤ Nat.lor x (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  have hle2 : tiles g 1 ≤ Nat.lor y (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  unfold laneFlags
  dsimp only
  conv_lhs =>
    rw [tiles, tiles, tiles_shift_eq, ← eq_testBit_add_pow hg, ← eq_testBit_add_pow ho,
      he, lor_split hx hg, sub_split hle1 hle2]

private lemma laneFlags_absent {g m j : Nat} (hm : m < 2 ^ (560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ AtBit j (laneFlags g m) 279 := by
  induction g generalizing m j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 560
      · have h := hz i hi
        cases eq : m.testBit i
        · simp
        · exact (h (by simpa [AtBit, Bit] using eq)).elim
      · have ht : m < 2^i :=
          lt_of_lt_of_le (by simpa using hm) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow ht]
        simp
    subst m
    change ¬ (laneFlags 0 0).testBit (560*0+279) = true
    decide +kernel
  | succ g ih =>
    let S := 560 * 2^g
    let x := m % 2^S
    let y := m / 2^S
    have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hy : y < 2^S := by
      unfold y
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hm
    have he : m = x + y*2^S := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    intro hb
    change Bit (laneFlags (g+1) m) (560*j+279) at hb
    rw [laneFlags_split hm, eq_testBit_add_pow (laneFlags_lt hx)] at hb
    by_cases hleft : j < 2^g
    · have hi : 560*j+279 < S := by dsimp [S]; omega
      have hx0 : ∀ q < 560, ¬ AtBit j x q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx]
        exact (bit_or.mpr (Or.inl hbit))
      apply ih hx hleft hx0
      rcases bit_or.mp hb with hl | hr
      · exact hl
      · exact False.elim (by have := (bit_up.mp hr).1; omega)
    · let j' := j-2^g
      have hj' : j' < 2^g := by dsimp [j']; rw [Nat.pow_succ] at hj; omega
      have hjrel (q : Nat) : 560*j+q=S+(560*j'+q) := by dsimp [S,j']; omega
      have hy0 : ∀ q < 560, ¬ AtBit j' y q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx, hjrel]
        refine bit_or.mpr (Or.inr (bit_up.mpr ⟨by omega, ?_⟩))
        change Bit y (S + (560*j'+q) - S)
        rwa [Nat.add_sub_cancel_left]
      apply ih hy hj' hy0
      rcases bit_or.mp hb with hl | hr
      · have := bit_lt_bound (laneFlags_lt hx) hl
        rw [hjrel] at this
        omega
      · have h' := (bit_up.mp hr).2
        rw [hjrel] at h'
        change Bit (laneFlags g y) (S+(560*j'+279)-S) at h'
        rwa [Nat.add_sub_cancel_left] at h'


private lemma present_absent {g m j : Nat} (hm : m < 2^(560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ Bit (present g m) (560*j) :=
  fun h => laneFlags_absent hm hj hz (bit_down.mp (bit_and.mp h).1)

private def unresolved (g a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (present g (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved g a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  have hbound : Nat.land s.1 s.2 < 2 ^ (560*2^g) :=
    lt_of_le_of_lt Nat.and_le_left hs.2.2.2.2.1
  have hno : ¬ Bit (present g (Nat.land s.1 s.2)) (560*j) := by
    apply present_absent hbound hj
    intro x hx h
    obtain ⟨hr, hb⟩ := bit_and.mp h
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h hx hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))
  unfold Bit at *
  rw [testBit_xor', ha]
  cases hc : (present g (Nat.land s.1 s.2)).testBit (560*j)
  · rfl
  · exact False.elim (hno hc)

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def advanceCheck (dm g M a : Nat) : Nat → (Nat × Nat) → Bool × Nat × (Nat × Nat)
  | 0, s => (false, a, s)
  | n + 1, s =>
    let t := step dm M s
    let a' := unresolved g a t
    match Nat.beq a' 0 with
    | true => (true, 0, t)
    | false =>
      match Nat.beq t.1 s.1 with
      | true =>
        match Nat.beq t.2 s.2 with
        | true => (false, a', t)
        | false => advanceCheck dm g M a' n t
      | false => advanceCheck dm g M a' n t

private lemma advanceCheck_sound {c : Nat → Bool} (hn : ¬ Goal 279 c)
    {dm g j : Nat} (hj : j < 2 ^ g) (hdm : dm ≤ 139) :
    ∀ (n a : Nat) (s : Nat × Nat),
      StateOk 279 g j c s → Bit a (560 * j) →
      let res := advanceCheck dm g (tiles g (low 279)) a n s
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2
  | 0, a, s, hs, ha => ⟨rfl, ha, hs⟩
  | n + 1, a, s, hs, ha => by
    let M := tiles g (low 279)
    let t := step dm M s
    let a' := unresolved g a t
    have ht : StateOk 279 g j c t := step_sound (by decide) hj hdm hn hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    have hnz : Nat.beq a' 0 = false := nonzero_mask ha'
    simp only [advanceCheck]
    change (let res := match Nat.beq a' 0 with
      | true => (true, 0, t)
      | false =>
        match Nat.beq t.1 s.1 with
        | true =>
          match Nat.beq t.2 s.2 with
          | true => (false, a', t)
          | false => advanceCheck dm g M a' n t
        | false => advanceCheck dm g M a' n t
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2)
    rw [hnz]
    dsimp only
    cases Nat.beq t.1 s.1 with
    | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'
    | true =>
      cases Nat.beq t.2 s.2 with
      | true => exact ⟨rfl, ha', ht⟩
      | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | [fuel], g, a, s => (advanceCheck 139 g (tiles g (low 279)) a fuel s).1
  | fuel :: f2 :: r2, g, a, s =>
    let M := tiles g (low 279)
    let res := advanceCheck 100 g M a fuel s
    match res.1 with
    | true => true
    | false =>
      let a' := res.2.1
      let t := res.2.2
      match Nat.beq a' a with
      | true =>
        trail (f2 :: r2) (Nat.add g 1) (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g)))
          (splitLanes g M t)
      | false =>
        let z := compact g a' t
        let g' := width z.count
        let u := active g' z.count
        trail (f2 :: r2) (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
          (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False
  | [], _, _, _, _, _, _, _, h => by simp [trail] at h
  | [fuel], g, a, s, j, hj, hs, ha, h => by
    have hdead := (advanceCheck_sound hn hj (by decide : 139 ≤ 139) fuel a s hs ha).1
    simp only [trail] at h
    exact Bool.noConfusion (hdead.symm.trans h)
  | fuel :: f2 :: r2, g, a, s, j, hj, hs, ha, h => by
    have hres := advanceCheck_sound hn hj (by decide : 100 ≤ 139) fuel a s hs ha
    rcases hres with ⟨hdead, ha', ht⟩
    rw [trail] at h
    dsimp only at h
    rw [hdead] at h
    dsimp only at h
    cases hsame : Nat.beq (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1 a with
    | true =>
      rw [hsame] at h
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hj ht ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
      have hact := active_step hk'' ha
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h
    | false =>
      rw [hsame] at h
      let a' := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1
      let t := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.2
      let z := compact g a' t
      let g' := width z.count
      obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
      change k < z.count at hk
      have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
      have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      have hact := active_step hk'' (active_bit hk' hk)
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h

private def cellTable : Nat := 0x2130782c0a02ff7ebf1f6fa7cbe1eef57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562a950a75329548a250a813e9d4e26d349849a49208e46a3112884321106823f9f8fa7c3d1e4f0773a9d0e672381bcdc6b351a4d06632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a84c1e0d

private def rejectFast (code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect cellTable 36 code s
  let g := width z.size
  trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {code : Nat} {s : Nat × Nat}
    (hchk : rejectFast code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  let z := collect cellTable 36 code s
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover cellTable (by decide : 279 ≤ 279) 36 code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ width z.size := lt_of_lt_of_le hj (width_ge _)
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) hchk

private theorem k (code : Nat) {s : Nat × Nat}
    (hok : rejectFast code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

private theorem k0 {s : Nat × Nat}
    (hok : rejectFast 0 s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker0 : ((((ClosedState 279 (0x80060000200008000010000000000000000000000, 0x40000000000000000000000000000042029ca108420084000000000000000000000000) ∧
ClosedState 279 (0x80060000280100000000000000000000000000000, 0x40000000000000000000000000000042028ca108420084010840000000000000000000)) ∧
(ClosedState 279 (0x1000060000200000000010000000000000000000000, 0x40000000000000000000000000800842028ca1884a0080200800000000000000000000) ∧
ClosedState 279 (0x80060000200000008010000000000000000000000, 0x40000000000000000000000000000042028ca1884a8884000000000000000000000000))) ∧
((ClosedState 279 (0x1000060000200000000000000000000000000000000, 0x40000000000000000000000000000842028ca1884a0080210800000000000000000000) ∧
ClosedState 279 (0x80060100200000480000000000000000000000000, 0x4000000000000000000000000000004203ade108420004000000000000000000000000)) ∧
(ClosedState 279 (0x80060000200000000010000000000000000000000, 0x40000000000000000000000000000042028ca1884a888c000000000000000000000000) ∧
ClosedState 279 (0x80060004200000080000000000000000000000000, 0x4000000000000000000000000000004203ada108420004000000000000000000000000)))) ∧
(((ClosedState 279 (0x80060000200000080000000000000000000000000, 0x4000000000000000000000000000004203bdf108420004000000000000000000000000) ∧
ClosedState 279 (0x280060000200000000000040000000000000000000, 0x40000000000000000000000000100042038ca5085200c4010000000000000000000000)) ∧
(ClosedState 279 (0x80060000200110000000040000000000000000000, 0x40000000000000000000000000000042028da508420084010000000000000000000000) ∧
ClosedState 279 (0x80060010200000080100000000000000000000000, 0x4000000000000000000000000000004203ace108420004000000000000000000000000))) ∧
((ClosedState 279 (0x80060000200000040000040000000000000000000, 0x40000000000000000000000000000042038ca508520084010000000000000000000000) ∧
ClosedState 279 (0x80060000280000000000000000000000000000000, 0x40000000000000000000000000000042028ca108520084010840000000000000000000)) ∧
(ClosedState 279 (0x80060000280000020010000000000000000000000, 0x40000000000000000000000000000042028ca108428084000000000000000000000000) ∧
(ClosedState 279 (0x8001000060000280000000010000000000000000000000, 0x40000000000000000000000000000842028ca108420080200800000000000000000000) ∧
ClosedState 279 (0x80060010200000040000800000000000000000000, 0x40000000000000000000000000000042028ca508430084010040000000000000000000)))))) :=
⟨⟨⟨⟨(b 136
(b 110
(b 182
(b 180
(k 0x3e9dc7121d33204eb48c48e02b496250e2a9a94f5b53750e9a98bb4405721f646989d6df0b60cb1523c4d264e91f4cd5c8a75a5151953f4c50248dd6cf0b11ec9a6695a1e298955152753f3b90eaf)
(k 0x5ca96c689cbd0322a74a7ea699a2ab153f53148c554b63ac934d12acd97b245144a8a95e4a91e7493a65860e1acf3ac952bc5ca462da8675d344ca6675afc2e74a57b34ab3729a2e32358cb92aa264ea0640c9d9dc1c2e418d0270ac65c8b1555d60fb494dd6da1d35132d8318a2cf314770fc872bc89a5416c77678f6077b8b3cc64f87e553f83ca94510289561a1f9d6953157e22aa5255134359b47))
(b 152
(k 0x28a8a9e2cf23a3cab49511d45caa438ea7f92acd)
(b 200
(k 0xa1b3d072bc8715e7096278ab49510b6792a979c22c5373252217a4ac2d093fe9a33d7e50cf137cbd2fc8751d1d4be2eeb)
(b 194
(k 0x145048c5d0d78856e971748e028aa26ed2fc435555f95a9b9d68999a953848a897d34b5c5d372761a89816f271744dd62a4814552f81891a074b4552f2559acf)
(k 0x145979e30d50c950c64f9e2ad0bfa1c0ceb075c06167a952789c27f82f5230d2e52333461eeeeb3265e0cf60d4b434ed2f0cf96a42bf38e064bccf0cfb9a0523206e10cd769be56a068e957430e12699aaf8b8af1e4bf10e9195ead4742db2f4edda5fa46558859dcab0d55e8ec342fd5e5cc0e0f4b)))))
(b 116
(k 0x2fce293c349792a8e90b3335433e8a5f858e2e6b425aa8cbace9049c1c9f769be3b8992959e74ae445d6b80a4e22875ad65978a6e5f87fa2eb134c7733cbfa183bb3cb12151d3b4ad24e5e1925910db9992289fe84d2cbf1929b8bf1c4773261a429276383843d14932b5d291)
(b 104
(b 182
(k 0x54c5c951e5471c4990afa55925fa2e1f49930a8e668475925fb84e32311d709524398b131da4aa4e648ed3f9465f86350d1328cbfa386295b233c51d8ba0416da62490749d4f7699a6f81f6e63590ea1c7450d5240962ed37e2eb90fe6691e0989dcc6473c57e6990e101a198cbb24c9921c1dc63a19969f92643bc62eaf)
(k 0x22e90a2aed29c953a449d4340abe9d883d7d72899c6384e948dbc2b562a19ea85913244b92bd3b839c222e872be961db0745d4d385019397e48d5528dd3450bf51a9645d194b4ff29c8e92323425d2899da5792acd25e8b9aa78aa284858a44b924296abe0e8e94e13b839bf0948cff13b83bb49529c2bd7e5c9c28b9ff0b93a270d))
(b 152
(k 0x58a8c931925ccdc3252aad29c2059e3c9aa23b2328d472055221d731b091bc5461c4c92554ea3972cd)
(b 92
(k 0x226634350265ac63c932c90bf7595a81a4620aa432ceb1dd7eaf0c97590238b3475858c34eb18c7d49c176515f99303548921970349d9b3328e539528490d26415526398eeaf4bcbb204cd4c43f29d7e2fca91fc5b294d5265a644d370ad5893234889aa5972f082709034733503051548f22490d89a6666d7d931b)
(k 0x33646a7abc10e578baa4d53243ac9967946288c29994a248e205776c5c49204653257210d1568ebf0b93b9e2858e3173ac9957ac44cd9e389527590ea7))))))
(b 142
(b 110
(k 0x12378a0e4f9ea71a2e7d9968183bbed0f1d27e839ea8b9d67da0671a5415a81b24aba5a7ef908acbc9f45c8d9ee6598d927a90e0eb8ccbd2d4750346d3b7db7c3ad12838634362e3a88ac8c9523d3f5bc4abdceb7a85493a2ad2cf781886cb5193dd034c5f626428a2a96c6c3aa330350421e2a7da06f774b3c46d4aa3a7e718ab32cad83846d4abf45ccb2542acfe061d71746d0d26303465f6af)
(b 122
(b 106
(k 0x34d0b719ea8d9972703bcb5c665c1cb704ac9c87135c61ac8f5bc5c2066b504ae3391e7b92616f172fc9365816ee396a3c95094cb28d0efb)
(b 67
(k 0x1074f93a7120d1b2aca702d9c51b9594e5f9c68eb24106874e91b37d3f2c53e49946236df21c6128c9153c5c4ea8237e4e2ddd28e9fe123193fd41588a36590d7bbec3d50740e2a939ee6599295)
(k 0x1a68b1ec832c4cb24ca3078aae067a9d27d91b3c4b78ba0e7f8c9334513dcff12ab7048c1ce340d927a84ab264e3fc937dc373e2f21c0d6e34f92651851aad627b90d4acdf2ac9308e17a8c38d3e9539893254a365871c5c3362ee93fd4134ccb43e1c29d9e22eb73ec6496e913a53e418f60934e9ed9628c6694e7ba06e93fc20d6e9d2ac9550422eb74fa3c71b4d0f6d)))
(b 104
(b 85
(k 0x2e5f67cadc49d9a7dbcc11b81abd2b3e52344d2f38d9a7d9aad3086bec714fd7266bfc46c9144d6ee9)
(k 0x13f3251b3a46b28c89972428c949cff58cfb868092952649191a26c92be3624ec92bc9538ce96695c8e972479fe669967496e22acd355e2930d3a39927f9c66a8c983891a54b7334912e5d2324d541cff3e67e10d4a9eec940cff0b9389064a99689b364e1ff0d40d1d7d80419396d634aa2648b24b92567aa067492acd2fc1cd7eaf28e3663))
(b 92
(k 0x96bac932a62ecb08db4d414fd333dd017a80adc3cfe327b985d2b938c3de4e8d9d21ef273a64615f99c5d0738d0334893c353540cf7041919d640a2e5cc6c933987727c21b27406468cac4a7568afc0c78bac694cc773dcad24c3dcad24d3b9391b74a6628f1b8bc8d96c9162329e62326145d414b45521dd24795eb720653820606a59396e659331c4cb40d23204b97495ecd)
(k 0x8b9a6cb6aabc9d3350322e3483da7596c91d607598c9965a1a43abdaa8188b962a532d932738c31833dd6c92a54e6a9725791e232389e467ae4a337c913fc5babd622c4a92e43190e7fa62af65bec8da564899e32c6b33d724394e122b12248f20ca728e65922875b9460838e8e2992e59ae9)))))
(b 132
(b 122
(k 0xe71721c45c73a5a5b0d1639bbdc23c6e499465f89f9d4f153cbf34d9604d35c5cd343bac18d453ac9f24d3709f49cd70d9586596ce38e84ecb49f1f4b10e335962348fa65cddda25a9f236693ac957cb2446e3a499061567724dda7b81acb71b2bc9d2ac3b93a5595f0d3dc93023bb61a42926a33981acb63e9ee4e91f173a50e0d70d22e649531b3ec4ae3676a6eb13dc436122970d3dd378ba8cd2c5)
(b 106
(k 0x8cb2c710789ef176598a4995a8684d69a124dd2321cc5425191ac653ccd38d9f68911e17e0f74d3ed1b8bbac936599e56a540ee73212939f70d0733b8d64391f1b22ef7629260ee3288e45c5d411e47f1846b204633cd092fd6eab)
(b 112
(k 0xf9264cb2a4653ec89882b1a36448125133f7c90eab1d60c2f921d12288d23ca26bd)
(k 0x8d9f254a24fb26452e1a38a369fac613f95a25f21da8142484c353f1c51b919ee3a50d46cf789aac9d11b529f64e8e24c875a8d0d27444dee48d17759d2995e902cf34ccb027a95123e9d27c8691f4e93e4fb58844aa5960b144bac266be74c4c5895a4997e868d24cc8cf910d44abe9b9f2294a91a4104e634a66471b4a8549356311219630882631127f4a97e35c8c793b4749268dbe556c9))))
(b 144
(b 122
(b 112
(k 0xee7da74ab20cc903dd02634554e4f8a33ed1e692bc3594606b96934ed3ed3a4192a5592d29d4f47c8350ca32add253d1720c953ed1e87)
(b 124
(k 0x39d3c933b41362e498d337031a9e2ef72546f9da9692a11f61e964d5bcd3031267b8d647b0e3e891c5c954ac9db7962256912564f0d)
(b 121
(k 0x1f666b7966434cb370bf96c9ce942486a3284a0674a5a57bec49e6290a1a1f46b23ce99692284c1c4e95e47c436a276a127dcad211433babc28caa66a962299e6f9f76b41c729b86b3a4552fc81274af0b126a5a35906669da389cc69278a1c750747ca5bb4df3287d3d51f1ee93a969b9f6b7cad2317)
(k 0x41d0312d868f74dec6a1839a1477a59271747d0908f398ee43c9c5060e8ca2a8f874a9c71195152c48f115a0848bb52d29e2e7da9e779b8a1c5c4b4e674d3d273ee0629c21d4e39c5caf1d465668254e63e8cb33275073ec9ba2a96a4e8c87d47c5e1acf))))
(b 110
(k 0x7747bb4e9254df1331ddda439be25aad7c9ee74b14cd0812566691a5e8f9fe839234dc77255033fdf26fb241f4f90bf3b9630718cfba592aaf)
(k 0x49ccf08ba54ab95ba489294af404f1091ac41a61a31962449a73324d2a544714b43352256a9c28a8115a6a449269574b24fb07db3d0258922899f2b1a960d6913e46516441254897495e2bcf700aa8f0d60f2d3ec631ad5e308cb4b44c50d0e309027cba556b7)))
(b 124
(b 162
(k 0x515034dcb705ba7edea2a3280a12c70b74be2a91a6e8187faccc71f4bd8bd2c23f151f6be45e9645e6e28aafdcd4f4de471b15253956489725e95f40ceb5158f27)
(b 182
(k 0xaac727cb91025c98e4f859e5eafa9f23249d68fd349d0fb4e94e59831acccb2dc5147c691f4992e4892d840a9d5f2ac9d24cec202b31c4892ae465b865c057214e6363c5c1dd6e638fa539962ccab47e961f4c70966e02098ceec74e83edbcc5144634fe4691)
(k 0x3ec2f65e4bd2344d665bb3c9110d7da4e4896e55a0621a952dcab204919f44352a4095a9f96e6598e2f012a40775ba1a91a45569392a8997216c911dcad5ec1c8384f9dd27254cb24c6333d01534a72d94d1dc9318c2c33531a9c9f0a731c062e13e6b21a319dc8329d22c7)))
(b 116
(k 0x991dd0713c65274b305b58946146c75053a7c92228a81cfcfb5992b4dd31585032644b69ef71454ca62eb1f696a9e81a2b0d8bb3c3ec9d63892a19d6898ca7c848c1cf53e52f44c8f8489950cf93ac1850e7d956c72462eb7)
(k 0x98c5ca3244ab1178da4e47a068096222e7321d0d245f6c52549f11e1153294eff23c3ec24cb8392a29a8f2750932df613f3ed229d29c89254ab1f443a168f90a21c7d32e9e2ad167d9941955e5392a7d9963ea3e2eb7))))))),
(b 188
(b 96
(k 0x21cf518c7b162c941cbb3fca70775c98e738f66b9521fce2a508a4f8b2389aa75972991aad1)
(b 187
(k 0xaf2c4a328242a76a1a3a9a90e7fcdc2c2751fc890199d54e91132b1a86899a25cd05b271b043d62e6193250d13325c67fb346f86fa5ab4c5d134767e45dea9094145ced44d0b47458e62b4ac29faa3352edb2eb06fa952d3fca7a88df4b4a7b08584eb172649fb48a9486321b296c5e62e7)
(b 200
(k 0xa72c47d3fcc928c3a81dbfcb14f9a27a97264a2428c9f3245f6c8c927cff3ac8b9feb10eb8ba0e95a2aa33aa443da2697a0e5c9aa5888a1ccbf2e4f34f97664a64839fe6486cc5cbb325d6899ea819aaa9040ce7311d4f1324ee17d41194f33250a1e236b55d6689fe12c991c48b30c8919461b545f0669109db0e0e8b98e549e6649d5baaf)
(b 122
(k 0x3ad527527c45d4336a0640c8f9b9fea534445dd668bd4e3042b8c651c5036e8ee369d67aabc0eb1771a06528fa7a9cec9)
(b 174
(k 0x9aafc6c96da7a667f8528e6bf4ceab29574beaaaa2963555379a82a5b2bf96d842966e2fd5553d3e6894e5d93740ceb5855f311172a4f1435b20a9245ce97b65fe9b9c751097b654a5892a4497268952759aa1076ca06773ad5f41)
(b 201
k0
(b 239
(k 0x25307094b660e29cf527e1abf4551346413f0544db2f3089d54a24c8ea759ce7185393e5b09f578ba4c8ea7315e5894e4b86b242a34f4c4fe669be14f3158529919514c53539d61456d229eb3d45695e57158531968245ced94ad431ed133d4d12be33171325295e29caf4c4962c24aabca51c5197a9e60869cd7e429e6af6a90e45c29e2e5fabc452eca93cc5494e57b24ea1b)
(k 0xeeaf14a25b614c4f557aa24b28ca906ca24651b48557b5412aa32a576759729b8892a4a77a8b0a9d1740c773ac955455e75))))))))
(b 168
(b 97
(k 0x2648704feba4b4cafe28caf3ae624d50d0d0e94c992579b24ab8c4b62eed098abd5550d331d6b2a51433ae2e4e9ea748e364b1c9a9da86a2a90a324ec388ea57a8c5cb665aff)
(b 160
(k 0x1333ad432e4af31c1d4be8aa666394a9aa9c2bc8790a6a8cd8cc1071adc6321e826fa333f)
(b 76
(k 0x16e6694a611c4062a54de863660a648a728d437c9d69914ab910b7fa028c838bfd7617d92a92529a9294b5358b97e7fa2a2fcff85a424054342e32af)
(k 0x27f1331c9d047984714c9b25ba0a5c9ae638ff1955f0b3acc904ccc2d95496e2c48f1dc7129d324cd1341499144f92e4c7528184e28f3ad5e1d3134ccb735cd92e4c73acb20c73e8ca2ca94852e4d709696626759f20f6a74fe0a29e666ba6423e9e52932398da5f886cb4d732abc9701))))
(b 178
(b 132
(k 0x43a44b12dc9d05b98c7638a5a05f748ca38a8dc647a64489d643a1a60aa417d1e3b9d605f47cb56e39a1a6e85ba469110a5b8ca389325f1ce7eaf)
(b 90
(k 0x4fcf5325074349784bcbea5114517495e8688f3256edd48c9994150cdd344634dceb13537aca35adc66328858e2a52bceb2a4be64850d0b573a4a9324eb919574ccc986b641ad25268a0df5714bd65474730b774c85253b46614b193c4571bc87134f51d2b72f8acb251754529868ff324e93052d50e46e3)
(b 97
(k 0x3bd0c873acc108ba5add268e63898276a6429eaf6e98266bfc58d51719be96aaf0d)
(k 0x1d2a32a49d294cd0a5a8b7438d5e4e84eb7532364e34bd122dcd941d3f3749d13f78b8cb30b0e32dd5e1c6dd4bce94c95221433294529cc5ba1d3fb28992144c94a439127695eb71c4eb30422e594c93a1e8e244b769e13f42b8cd99183c5bb591ba71a4761117275ba99d461b0110a286854355e6099a4e95227e6f3442fc656e112a343899c34c12dd4af5))))
(b 68
(b 160
(k 0x99c650d2962fa671742c52cea998f657a9c14a916cb0455d1799a8283992282e34cd178aa176308ec05193a8be90a2a4598f3f)
(b 174
(k 0x2dcd71fe5bb744c96ee33acd509acbceac19e257b64a1b266b89bb1d15b788bd1551828a0a5b174deae186af3454341cb727cbb4dce33fe7f8b12f52a7e4e8ba579d624aa52ecaf5b98609197a669f8ec8b30d0d6cd8ca093a449d67f9a2283054ccf14c812d6f17354eb39d5e295534f)
(b 180
(k 0x2947521c910962f90ea3122015d6d6251a44892e475aa4ea57063c069e6a830a94eb29cb731cea689ec0c254c64ea1573a94ad93fc99489d668aeca786a97d19405b2738ba3a84b3545f08caedae758be755babc1aeca45982134eb1f4e34a47739c2aed9b4b04ea3b52d868a93b4b931caf3040ed5e5ccb69e9f)
(b 172
(k 0x15ed90e994a7e86d45254bc5a53f94a2a90a1a608b1d7cff4ed434354f969da9f1229da2aa0a628ea4a25b3b4bd414769f01057adcdd30682494af53e5a73a1ad5)
(k 0x26f010ddaea2a99c653f4844de029aa866ca7e90a5e9289aacedd38c969b32f0af6e9227196f3f8cbfcd516397abea1a4aaba8e76a7e29e38a1b510d91ea9ced4fe02192e34bc9294a5794e9fb652213192b64ff4353e036d0d4aa395e6496edd0a9a7b8d3f2669da7e5bb6632494b7465ab05)))))
(b 198
(b 97
(k 0x4550d4fcfb25445dd664b1cc11698b9b2ed0c1488a23887a05d51a24512bc3d6e9ceff)
(b 106
(k 0x71a14b7035a24736e8f4772542156e2891238a1a7dbd46d0daa78e74d56eaba8680a0e1179a9762fadd076e9f616edf7aa2a1fedd17d2b4550d324733d477719d445da2435172fcb731986719da22eeb1dc6d398454755b97cc31c4d11cc232b72f8e65147b548b842c1c17cdb171ddb227e8f7a9fe11f2d324ff08c98d1e7f97d6e91)
(b 112
(k 0x5da65ba4387b010bb3098e3d99275132d511268bd47f91e358be7a8c63d99291)
(k 0x12a44bd4d50e36a9fe9918e7f8ee2f9ea6091e910a28a81515c3a6326f98c66b8c511da4a3b9823044b5228ca4a3b38d157f848a14eb224dd1dd1e750731f8de2b992318f54850d1cc39b24ed2ec4ac643acf5404c93fd12389723ad3f3fce93d5228c95ceab102d9f4634647b4c8b27a819b745f35c7d34457254f508ba0ed92b9d29ba5e26a6b6486498c8f7aa44eaa7))))
(b 208
(b 38
(k 0xeb35c7d27429cea5bb1cd12e41f572638be1a26d334b92c853c5d0748d0b414c235ce2a53542edb2759aa91a4a1d6757a9a22ed6e64a241d50d91a0e85a0a60864c15ba4156e5052d324bf23dd6a91ce4496e0e37fc04d542851a53074acfb4145bb8cc92fcea404b705fa18ba0c98c92d311ac6f17d6e759ea752962eaf)
(b 58
(k 0x252f52024fa461bf3348dea6ac34998dd4a4a758dfe40646a29434a4d5335f7190d72de6a9286ec752f80a46404d739d3f0509f94a4292a462532335daa7ac1c465050736397282c0411a0a5fa88a0c05254d49f7686fc052927cf539cd57d873c65294d45796ed50af3b90a6e96f0117e5a1256b95e75164993243abd54f17)
(b 106
(k 0x8bcfc850b78bbb42528b9d4766b414203176ea9c2dceb3a90a309324d0b73f8d73750d414ea22f194297c2b8de3f8da3988badceb2fa2482a1a7390a6e9fe71)
(k 0xc9124591f4851d44e9c405775842689d4b7588ba7fa244be0a8596e4f9d67fa0e6aa640be189d4b98298e369a21173eb1cb21f6e7404dd55d3741d23133053d53330a949989fb64f5739f65c98e828ff60864c14ff4cdba4156e1919fa5b17404f53ecc92fdd6a9))))
(b 218
(b 58
(k 0x6cc5cc3494ff3a474892b642ecc95b94e6b9d49d8b9f71938d071d28a8749b3433252382a5686897c852943523838b4b8c538be42962359463ba1ad907b3f9be96a3264ade2e9113a7da5657a46749177f8a5b760e75a7c4956e8a892cb52b50d232760e8c896adcd93ad1948c5f8b9d27db544bd3348e1aa1a56a08a0b8e2a14f2148d434cd1517d354362ef5)
(b 160
(k 0x13341d41484a2a6b170b78bc64c92670d0b0add4334487a0a468ca1b15)
(b 132
(k 0x117759b25baa4b134442cfe949c613f47b74d98ba46af)
(b 174
(k 0x3adfea91143fdc6a52745d264af02662ea52e4711d91257a0e788872ec5f4348bbad2554b641d5225d8c275854b64ff41e4a22ed93fd07579f6b7)
(k 0x6ec146e9b254c5ce91377f897d0cc94fce91256c9d337828a19fed9324e98393737c596628ada48eaca929af410a7495b2689fe529be96cd4c90a7a096e0b757cc47b1bc8715c5f43476789520c6a717d93518ba44286d941e4a90a3a91a2a50cdf4b531294878b89ab7d5186835aa53f7fa7c94a0a7ca46345d295a5e7d81d9921ab64c7494e92746e9cf3f04b16cea2f916588d64e8c664ade2f19)))))
(k 0x28ee33a4d906cc760a9aa2a869f7332027fcacf52324fa567d9a21ff4312548b660a6a8a5c35157acbc4150d6c8c17a9f67599a6bc8c5296e324a71ecea6b886b252548cff4ad5b8095e1927d2bc9538cb724aed3a49aa4b2d0aead9d6748f629d92578c95bd4522324eb50d3e1f7434bd2b48d4135deb17))))))))⟩,
⟨(b 121
(b 167
(b 99
(k 0x2253f31caf56c1a6b689a5ad7072ca5198498e98a664e97e8bbd447a6255a268c92d4653143d137490218eb78b93115e5098f2b46612e117e4da6223cbf5e9fad90be4d97e11772c7545424d73a4c614572c5ce9424f617ed7274812bcc74743865b09396ab07)
(b 107
(k 0x84992fd26cf945c59939585414f5b2a29fb134dc475612b57a9aa7e7e84ad7b092ceaaf513626ced35d33284c73784766a76cfcd74094a17a61285b2f111d425c272857b74d732509364e54dc64b2aaa12bc095b55a08e516e522824d8de56e04fd9ea3235cfda296509b57ac663cf4e55f54503fb7e568ca4f55849713c4ed1fd553f63b07)
(k 0x55b84b31c284a3b3505cb64da3ba6e5fa6240a561666d42517276812bcbf838a13c42d9664e62e5fc1d6aed10729d665e96e20eb32f55a6397e14f0717c8388e97e329a8d998b0ab331d16e7)))
(b 155
(b 157
(k 0x2ac58956698b61cc5b1acd35953ea1cf438eda4ad27aaa7e49ad416d2651835a8ce35593e0e6ab5b49f4d8dd31c935acb50b1563182dd050b27d62738ab16d0b27d262c49342c673d851cd49f38d0b2ad3620f174fca333416707198eae324d6b1d)
(b 172
(k 0x24f0902fcfe639cb551ba3bd164266e622628fa57552fd2784ad413e9b98a8a5fab23d9ce5889f0e6284e531cb6b1624d32fc50d5f4fa4e72a6c7b84cf4ac926739464d93e3796139d512d47b50d3949e632d0dd52d6a499ce6988bd0d4f52dcaa08f927ce716684ac54128e92143a5a7cab24c7b22e359364f8f6bca8269b967b1d)
(k 0x1397ea629f2c472b9d2d2f41729f7ca7205ea6dca63963214bd431ca97a869397f099ea6a17a7ea7e5a24298be431dbb393652d5a9ceff)))
(b 111
k0
(b 147
(b 183
(k 0x479ecd32c4bd41c17d1658a42699560eeb323c1ee6ab12ac9fb890e7f17a4794e2d87b97ab331ca1459262bd624f95617ab12bcab2a4d717035af62e409621167ab94b1599923d44fd7b0769be42f87aa32bd8b82fb1da6a3)
(k 0xa08be7bd14909452bc932c4ad0de2f9628b0e537a8a8d8be239ac5272ab890e5596e333d0b6c6692acad2a2a42548811bc934f52b48451b2a0b6ff23c93b6c667e142a2c64ab23ca72cce54860e0b33da1c6b486632d))
(b 183
(k 0x8cbe57a8d97224d554aca54658ef5058b26329393e7a8874e49b27cb155b8431a62638d64e53145a423b9624f89b3967a2b49b394c71ad271369f1deab07)
(k 0x236bcbf5194dd214e49f3a4f103c566d946ce1b6a1257972729d29b0aac1e727f97e41c9f47e12165b694615a6a498f64f27c41d66639d25ea2e321ec7316d5ea6c5b78cb41cc6f1ec8b7b93e72a620af708d637db4731ec4dcc54526272adaa2a2e3227c7b1fc4f9cc7718c9317cad07ca7e0e90a6a8c9c28b0f97f9c2559e25fa6e133d))))))
(b 157
(b 131
(b 191
(k 0x8b6caf432d5e55afcc32ccc9135599ae619f2528b6659467097e9b1566c98664a7e6b9521428b3257a63a7c12ac92959509f52cc5c245c9f21c7b28db2b5)
(k 0x474c4ed076a7d4588a3208dc65096c95f35b6a2c5b064ced112bd59424ed109b6cc53973857c255d4a51728cbf5642ccb96c9c26b97e6194617b1957db66a9b1558881ed5ee12f4c95641ee2e6dc266ab515e0f67a956af039b5d5e8b5f9922bc230d67327e4b06f8cb2d6212942566d91ace14f82cdd699942d91b2b93e419cab5cabd3615ebf424cd254873247f3e56b3d))
(b 147
(b 95
(k 0x146c35793a49b84d70b32fd8635c9f2ccbf5c95ed9232588d64e9125f97255b2445cc9232b34b48f28c5cafdb2212a3579f2bd)
(k 0x2f55a4f91113f37c647327d6298cf4ae95a6496e4981ad3ed95e95e2c688cf4ed4e5352db0958a2cbf28c2f4fe568f65b9f2578b66591e35887adcbd3652615f3f2749342c466c6bd27d3707f2bd335e972d958842632bd31cf72bcc332d471d0b7659165e8e6284bd35c6b2ad3e5f8b72fc2be7e9897acb49835a7cab2fcc70ff57b2d472d))
(b 155
(b 136
(b 111
(k 0x2b29ca6a7b0a7d66366e97a87cb445d7b111418da668b88dc5d5d5553388cc4284658ba6640943334e31fd335b450dc67b5993b1d05ca7c6625942498a166a763d9c709)
(k 0x5c850967a530c69274c9204711f4cb458e635a7c50e2ea32bc2198613f014a45b24d095c95e27c6523d2f5e8d69b1359393e94a1e8da226581ed66cb4a48927e3a2527f16c6f5f5554d53303f95eb29c86495ed299c741fd7a5ca5e99c245ca869790299a5271d0602b1))
(k 0x26ea32b47b43c589461464fc4ceb24d0b6ba12bd3fc142bda79fe99a567592640832b1d1b254ab71a12b518e7f9369699a7182eb3463a83073fd092949ba269990293a12e35ab242fc4d97edd3a92671a162f49b38cad28e020379ad16bf26d56296c70b34259a83a827f97edd5a996af))
(b 99
(k 0x232b518e438f62fa32509d640a12b695a17b0938c5f19a5eb1c8f25adca525a20edd1bd198b9ae1ecb51bc6384abc287175e952579626185e9ed3112d7ed9)
(b 107
(k 0x274b7254eb30c9f4dcb52950f044f0ef743d2a4e98e61b84ef0a51be824d9176597e849072fce3424e6af061d054f8da3a64a668ba1e269c65e82259240d0ceb193334a883b5c6b8e69a95e6f30c3fa0ead9c71d598c2cad430e73d4bd3307fb8a7a9997f5551495a2e3f9c6a7a8661cd612d9)
(k 0x1b25b1b2648afa0cc44fc249ca168ba3646e62a3a561b27336d5538e124387b334a527cdb0b36c9927b98e3b35))))))
(b 181
(b 147
(b 124
(k 0x4726eda808962d9f265a3ab3139474f9598c325501474f92f5629896e7b31c46d3f4b4de2f612638758ea625ba4c2e57a2c6368ea4e5987facceb2f4812e67e9f)
(k 0x31c4c5264c9febd12d5e95a4f94e6596259828e5a4fabe9aa7709505012c5ae7aadca50890a73db74950dd3dacd86558951f24aa4c9f274b35c8295468babd8e4c4c707b59875ace2e53a133f5bb842c53e1367b27e761ed4616cb32b44d9ca59a3a6ba7d728b87f0daaf285172b4a3051b96daff14e569665794743132a19438498758cd259a161aca37fa7d7ad9))
(b 131
(b 124
(k 0x95294a929c23b432e4ff31dc29304aad5c223ab0b84a9279f26394e0b370a6c953a4ad2f4c74d4a71ed451455a95656cf5168707ca6a8b1aeda5aa122ccc712cb5968bd2ccb112c6b2d4471f3099e8a1bacc73e63a9f)
(k 0x45af4134712555e3d93e509d2598a322c7b2cc9f1c6b68c68e9354752d5150eb52c58e16aa54553504f4d916454b626d431d63a935cb84b6a5a5a8b946c2d53665b8495172db43845ab4b1474b32d53ed9))
(k 0x13127c531ccb151493424d93d4db2bcaa9fe2393943a6aae8c921e8a14e5993e9abfd4198b841c27b456aa1926c9ea759b6409ccb7a2a128e831ccb70d1459996d93187593a8b9be4091e74adc10f7130d5e5a8e945cf50c78b93f095bb842648f5eb654650ceb2dc648990c9899d657ade7ee12aaa1ab62875d1cd095eb646b84256e9d1fc6f16d432d5c217309324b32649d6ca7d6301)))
(b 193
(b 91
(k 0x4f95e6997a5f9725abac3b4c75a9725f97a539368e9ce699d6c909f69a3a4d883a84d35c99a648af5f996548bd254549b64aa36ed2fd6ad9)
(b 131
(k 0x3ad0726cbd2ac6b2d4458bf286899d68b275665195235843d7eb32856a72b6422adf459365f99a518d60957ab1cfb2856ae1)
(k 0xd73d4d92fd5517a7f93608e94dbeb726dd6899725187fa8c2270141c9d45accdb46ca9166389426d9ae1ad2916d174dae5b2ed38413f45acd92075b7d66559428b5b9ca5f97228d3330cbf44c81284c92a476936318e63597eb96cb9c2fd7a709920b36697ed99a9465b8f92dc324b37c8a136cb37fb843ea725c846508a66fa3a16713394b94749531946d98a907172cdab697b6481394db28ce32dddab5)))
(b 131
(k 0x63a871d47c6f4244268673bac22d665ea126396aff1fe83a8676a2217aff324b52fceb46e121073aa86b32c4b58eb64255365a99a9f996549426c8b56387cc54c72d51d25566e1)
(b 155
(k 0x6b5eac45ea6e1be9b1adfe969dec9394212b383996499fe2f44251783a36b938cc34d9ce1ad171fc1fe871d4a44938c50e1275a26aa97d7f96d62d9)
(k 0x5b639eadf324eb0da3f8e6b68399ac7f849c62e4c32db641592da6c873f5356c913605c25b84ab64e33950f3e4df22ca147cf54251d2dc4a88e879be2ce3a5bb862a75ad445e0e58a7e2b2d9386020c945bfc4b5fee147cb73d62a908d92f4c93963ae7))))))),
(b 116
(b 136
(b 152
(k 0x22e714b4ff05f30838b56463c9fe991298aa3a12d458d64f5147b29e2e08b96d8d334fcbf89a02d11337fa2e89824e2f1d44e7e91a2a024895238e98c6d5391941d4328f2344e5a07b319325f29c3aa468a9c4ab0713493255a2c534c64f8da459aec691)
(b 117
(k 0x2baeb24d0345417e5e4892e9a915559ea6a8970d02bbde7e17aaa5398b010963d9962d92a1e24b355013149f479073c4f707d489aa97c344fc0c95238244f6e71a4f715cc522c259565b40cbf2d)
(b 89
(k 0x73c349541c089b18e3172bd1396b54389e26a95e7394e4cd2b01)
(b 166
(k 0x25e915350709f96aa248aba9994e9fb9c2689f51ce2458f17694f01)
(k 0x3aa546d5349f4b48093e289268a845c1d1d3b5014540bf2796a3a809dad532c94f112f4882fa44ae398ed17caf124244bee729cda17cf1074ed26507404ab04d488be574586b2644d06d48892838e6714f8268a3a44731965b270af148be0eb319cf1d389173f246578e24c912a5a1aed052448821e2190c4e28a8a248849cb4e60d275bc4932bc510c44d32d8dab17)))))
(b 130
(b 132
(b 191
(k 0x5702c10d38c5cae10e717494d092fc7b24a4e9d25f8bf3e89d1ccbf3a6561d71732c873b50d7891c2b8f63990b4bd3a1a57e10b1348dd224c4b15c93bad452b50d05724d1625ca4b095aa2926979ed132de2e5f09d499d262a1a0e793c243c67ea7a1a80c5d2f3ed133a4ae5b9ac16c932786662a265f84e4387595c6b8096e2c2f113f7896eeb0a793e2e85b9c21cf12797e84ca4968f)
(k 0x14d1d22c6b1253d8d60f65784a528aa263ae3a11384c9e1a0af3f3ed173a5553144bcaf0914f78ac28b9d26b80c8c14d8bcfc733ecd686815cb735d34e784a4a7484fcc72fa74a2abae9458715bc2b52ae949c4365e98a46a2bec1d72b5ce4697a7673a268bcfe0319))
(b 147
(b 180
(k 0x49c954d4247b0539ae4f0d4742dba36350d93a669fa8b19119145bea8a3a15125c652795a67011d29389fa4f5b6255f42d4f51c526c6a3a9ecb498a8a93635351d51cab78a0215c754050b06bb18e299a4e910b7aeae2a692c63a02cb9582c94f0d1ec15e321ec2b489565f23c0592b97cf6cb08b3891e5b853e32931bcf12f92edb2d)
(k 0x21aa717cb2ff2551d04b4972b809561aca7aaa7ca470151c8b24e3290a3ae905fc8e1a276e949d0d8cbd50b))
(k 0x12584adcd714d22c7b2de2ec72329380aec784bec732752705b25693a96b7c358e4a95a0968f5b99b176fc04f12fce9)))
(b 112
(b 134
(k 0x2fc1cdd096be46b4ed0183a170940d3304189a06206593d4be9d0ab839aa7a812d572d1ecf52fafc12cf22bc6b144752f90e44cab354d28f)
(k 0xab83a44eb42d2f1567aa26819013349916453cb22fb1c9f8b994fb06185a024946b3d4fb41d224fa74202795793e8f065404c236892858f2578ea23d56092930be749ac7d25cab48b7444c9d1ac592f8ad21c45cca9692d5f91e5f1ad5e07b96c64759f60be99358a697a740f72d2fafd22d5))
(b 121
(b 71
(k 0x34a7c8391e638e67cb5cff3a427e0e7891e3689145d8e405d2dd03fccb2d86a422f91e74b9c2f8d20dc65434ed1f45f23c4f89e738b895c5d1374878cb54d12b4895e89c3612d5)
(k 0x47a7c592fc5faad194bc8b9e28493e5fb543b5aa5f8bfa29ce29a3231d192ac9f05f208b2448a6478e263b565a5b0872b5aa819ba738639a4872b4a60e269134ed47855a3d253fce92fd092b4b653c0441c536b8ca6a8fa97a323740b32b63a2657b5495a8a848ca3e9e27f8ae5fa44be8b))
(k 0x232e73e5012fc478ea868be35aaa4c90ed53fc0ff2fa2c6523dba5f896afd1341c0f72d2f9ce56c25370653da02558e2478cb35c5daaf1)))))
(b 112
(b 122
(b 89
(k 0x27c3fd564f8b649c34a720d1d0a7b0a3a194af24ca7969064b055c5cbe7d8427a85e41873c354d3c4963ed3e4a9ac2f94e318960be6321d3a45c10cbe538d64b0bd5f01)
(b 96
(k 0xda4b1ec25719748816b8b28a9ce8302929c963ed227a9060b2634046f35c833d44ae9a8cb9cf12f8dd1553e6b)
(k 0x10a6107e32a712d839f68b916c50a1c5dc670a3ecd3fc22e913595603ee2f5d358fadf2bccd20cde4992e4a81292c9322cab1ec8353a041157b92c593fd4e22c6b3747d13780a0ed76288b42c5929c6b0fa26f031f62e7fa2b0105535a7dbe0fa4b1ad5e3d4850ab348fa2f907172559a65)))
(b 104
(k 0x45cea24b4431a04749028c8898ca7491f2d50c816b830b5c81a5b146ea866a9c2549c648bdc202873e51e32922308378d66140b7c44dae688a5ba51b8bb3412cc22497e3290e1172d12c2d45c652f8379544b44e8697c6506c51cdf3de021be5a6e8ca4b4781c8f25f2044b35c6535abc0bf071adc670a029f88f4b46b22e2e86840814af47df6023c5c92af3a46b164a90308a62e20a05baff)
(b 134
(k 0x9f30b7c751023a93ecd0b27497e2590a4e9ba25abf27412e32e941c6b3aa9cd504e92c877b94e38c8b3b476a049d628651849d204953a59a832ba04ec504ba6c649f358b66fa0e46cdf41cf7868833dc751fc4960e71b7c9d11b17e8f1923676cdc958082068e6506b12cd275274952bc4095f0706b629f27590249b565a8f)
(k 0x20c3fd066f9ee6a926708a3c05093ed1b579528f27c9107ab452a329c6082178967fb848138c4083dbfd01689d635964837d8a398421e32d13e4832045348b8c902232591ec8780b8dd2494752a4830875489aa5698a049701315baa7))))
(b 117
(b 136
(k 0xbf012a4e923c6520c712541ecc3224ea748939ed01418e92595e48a9c2024b579060b6832bc1d4f6a73364e1224d30ccb1a4938387b4ab5c11b3eb149f3c4cb22c46de24b968919d43345f2bbc415b1602318c51fe2691e6b8bf2d3dca725415e4d9689196d15134be479ee12d4f270366285e8a8c6479ee53c6e1aab)
(k 0x7ba25aa66926458fa47bc417d5630d4e47926659ee224af29c9396906e11ae1d4cd2543a9c72d3fd013ed4e659aad110d5585155696c34836389696c8d86388e5b86aac9322daa1452d9ab0d02fd0d57014dc8306ac349a20e309f289902ab30d372d9272d6b9cec5))
(b 121
(b 104
(b 71
(k 0x69344d53743293e409c66e95e689f61cd014a4809e257a270d6a99b09364e710d6c9f66e99a819c6ff078c35022367d17d52578434aea96882ba24311c448c9e91127919f626a04af6a99a25b2b37ce33c56d3ece74851d0b19cd01228cd2bcff93a970d63c5c1ab234841e6e8a6c25fa7d840cb4713ece62c2b693c46dae66d35131232098e30c04bee9)
(b 167
(k 0x21cad10d268d26eaba5691ced18c4a46f15cd2189ce23a3c7398e2c90d4ac8f374e73ddaa0d28f3a5528197c2048715cad41865204ff575094348e1b2ed3551e11247b55073fc650d974aa4be5b)
(k 0x63c24a90acbc65a739fe47078b5e5a8f22eae8be479da0bf5d23e1a7f9d21d36d5348102faa49e2c9f24098f250733a4be23bc48f0656a9a240891b551e539fee70414785e638c226830b5c81238e22ca7e5a5b)))
(k 0xd6d522dba1aa8f22dae1ac238d6398be47b548b63abc83))
(b 120
(k 0x8ca5a4fb2c255a2a7102448e2538424eae11fe40a3678952cb39c8b355ba7d86ea4ee106b47b54cd42cf506b6e9024e91ecb63abcd7)
(k 0x10152b84d11ac0ff81a4dc250d033ecff4dcf73ac8b9fe75b760222ecd48d373dce77a92c10e75cb46b18c21e5b0147d1d0969ae2e81bc5bacb12792a0e7fa06789ce35896b44cd3dce737e2eab21a1ef1739c8e1951753c81275963dcdd4048524cbe12668a024b47916274e73acf104d969f6758be3dd0d78c5cd6d5))))))⟩⟩,
⟨⟨(b 121
(b 172
(b 155
(b 167
(k 0x4c51b4745c65e989318ea374f0f657a77411413f96a4dafc52e72a0a5a2827ba2a6e5063b170b1b7d4b95a7697a4e8ea6309)
(b 183
(k 0x3745256a2ccd34fd45414dc282d73fc2c1ee829bc9c39cf6a4a728995e1b2b3588bca6cd92cca51553ee5)
(k 0x1cab0c8439e424fb040dd516aabf3664266e628b87b03fabe822fe4f554c49f84ad427e12a896260a2e8da263d898a7caf304e71ee4e05b93c252139d174c5cb3d292226f142ce539eb29b8739ecb5a293e0934f96b2198cb4a8ab6a485656ed757c2bd8e5fb756a195a5cbd1f4ad454b5378585fab76b364d31ed379382167b5eb9c77204b17285896cb52e70939cd32fd3f0d)))
(b 147
(k 0x13103ddc74270a272d514f12620a3b1a62ff96872bfe4f0d46cc10af604de1ecada286eabe6260c04166e5b88479667f3d926589829394615ebd699013962f1d)
(k 0x2c42dd6a04f6eabcd92dcc15193e0ff6eacd1736455c25630d141aaa2e8684e566d7504af378fd43517a287b5563a1fcd7384d9849651098ca5a9892cd951484a2e7b17174a3a5697e6cd5431e2e16557b5e1298a6e6c9c25fc3547011b2a2a6272a422ac6f5150927caf9681fd8ee156d372bc9f3961a272ab42d1927e3ad3)))
(b 116
(k 0x539e2609d701097b94a35f96e6c9d663844d3e8b946d98084b57f132bc7b060c5cda51b65e2ed0ed8ba1a94946d30e5404f127d5b07959a2e3594669c65316c95e0d6b68b89276d96947193b4394d257a1624d3e5385191d812255927d313d96f0d305fe2b72703db4e1a96c2c479a659c650112d8ca1a359821525bc5d6b3e63a80a7dd6e7)
(b 165
(k 0x5fa8dc221255b85626c9ca60c342cd3e549d6639625f89eafcc7425274c52d7fbb44b5c27594a6cb4ce901029b59bb6261b2a32d4c1759621d284a7ab103a56e4ecad613adf689a1a9b9baa3365c301)
(b 102
(k 0xeb13093b95868690aff1aeeb05abb5aeb70ea4e9661467524c27e2e3a9464995616647c750d7db9d6e42b8434eb6af93a94843b9c5aab680bb480a62358b946102b12d50a0b33db9c9b2d4a3435090695896a51c04475c2359da78a1a3db4cead9)
(k 0x16e876095f0122c1d284b8602a324c70b4cbf0b8cb5fe27d193963a558b33acd980870cb4fb3961ae71fe9798e16ec12bcab73a367c85b946d980bb430dfe2e4ab14ca3709d21dad9424e98097e03aacdb2d3058aadc27898669c34a53e47fa128ea1a5f832b64752ade2ed3a435dda084a8dbaaf2cdc25c9d65281fc6d4fbb43fac475274a36cc06b69b)))))
(b 157
(b 106
(b 144
(k 0xaac2539474b143c55926859024f9669e8e6c10811cd6a4588bd44c12cd1d425624d8bd304b52fcb31ed47011375e8ea5589bc5d5344d2d4eca341e024da164985fc1e4e09363d2d0f49d6aed)
(k 0x49994dd2fca3384d335ce730c0f6e74fa02202d928c935a97e7f0d34f9c26586e9fcf928cd3619ae5aa6c305621fc732d44b5566ca8c9b3060249835d164996b2d26c3068280a2e24d9645d6a51b65377692d364d742cb332cbf305ce4b47b1274fb650d31cd769c1c6c84f9568b28c0da9f2cd164d99651b650b76822db28ca7cad2fc7528ccb24cc12ad0b7387926ab89f294a2d0d0eaa32fda6bd))
(b 112
(b 147
(k 0x879528386b5ea7c98a8cbf2c4c1)
(k 0x86af49d3bcd910d4d45f71a0e0feaacd5b64b07f9ba0e1b2db86ac49326a6c94a589b6498fa65ad428cb57197a989c2549b632d0d49b0422e9b90252b8cff43d095a816260995c66d91f0107b3049d23dc6cb24ca90573f962609266d9529f1313f9c652a0e8495251ad5b22cc9323c791d4872fc6b1ec45ce345926c12ad0b28cdb05719838e3a4b47a0a879fe4e97e84ad57aed))
(b 136
(b 111
(k 0xbd1fcaeed28ce116d76962a50e652823af51d205da54a127b1c65c97a6d93654a4cd326a609a64c488a5a9ca6b1711d5eb8dda9f)
(k 0x1fe126d94ab10838eacb51936116d339cb126d3eb324c23a58a02968e649bb53e0d34399d0116d4750976a7d36b91a634a6e65822932cb1d50d1a4935195a10961dc46b0573fd094587f4d91e35824bad26ed09ec252d8ba52d34faf424d723a82f4aeed24d96a89c222c8726ce12e443946bd809b609b36b9c45d7a4d92671bb44597a93b4d3ec1))
(k 0x71ad4c14349d2ac8739cd315b5c9c6931011e5620feb92ccb52fda6499cea5))))
(b 136
(b 175
(b 111
(k 0x1592dcbd3f47ec451d4252f16e399c65196307384272b754561525da84b6cd325e70a0e8b902669c60ed9996d450df3dc2517275b693)
(k 0xb72f436d665b94658b043ac67739865c9627095e12b112c4db1d583271c2136bd28c872e5ce1b6b75895f191164d9465981ed2657a2ebd30c874c513738c358843b6caf60b9417cb358c755b936528e666883a8d3145d334258254972305155884257ae713a5995e40936549867ea8d45266b128aca9099aaf214571abcbd36ce6c13d82667529cb35b95e61a8c9b2e4989daaa8e6a29b69ab050f01))
(b 181
(k 0x13110736d46505625497a4d88eaccbd45d4543a1237a2a4fc053508b5c9b65e94a186ad4f95e8e9625ab4c384a75c9465795a28cc356d0726c136594c96ebd2b4f65890930cb70c37f936bd34c4d96e2daff1d4b75553d4757a692cd3ee7)
(b 97
(b 193
(b 131
(k 0x22c4451696a3a4daf401b76acd164398639cbd3f90ac122eb5)
(k 0x809cc93484fd445174252d47484b041ad728e8ff2f4b330c7346caf4d8654e4c34451b24ccb2a4af0fe87a0283adc45e2289a0e849febd45882acc814e51b41c405665ba728da0e4f4bcff2228da0f73608af91e5b38cb753c73204ff27283a37175abb40d6bd5c85ececa52dc7f45ca92bcb330c81458195feb930caf4d859ced5f1ac8125b17043dd7a559ae67f9fd82e7))
(k 0x37dfe8ead45560e8ac0411e2a3fa3a0b7114757ae710790a725c6021837d1155b8bec84fd2de0e8d96d3539eda39d1741d394cc8138d1b8e9290b7909c69da3ec1a3a8b903075cd2f46e12ed047566c183952212ff5ea2ad3))
(k 0x1daa32e427516b72bc9b172e736c0fe8b76b0436dfe8e8adadca94bcdb205dab5))))
(b 142
(b 175
(b 112
(k 0x1fe8b29c7fb048f274738ba959d64ea1655880c249d38cb337926a310f84a2a8c9b671ac4bf0937f8d22593e5297eb5)
(k 0xab025b1dc6838a3439665f807396c05c6c11feb134d1539cdd37abcb912d37d825f9ce5c94e1569b2b4b12ccbf1eda60e6cd5aa940a58b9ff352fd6a0e363cd4ab2e4795885f9d63fa94e3699ce9f087a957e5582adfe9b274dd2557210f4f956cd41d820acc3d4acd2549d4756a93))
(k 0x45d6a39a3a66a5a7f85996f6d4062a2bcdf7382cd4a638ca3a90aff4751f698dd295013045b9825c97e6fb9c2bd8e59a3a5ab4e629f049ba6da5544c5095b9024c96aa32e4cb2b46f4549f2c49b80810e9b2a526b92bcb538cb36982953663a4ccb2cc51dfe84a628b90f54addcf19))
(k 0x41e1ac726269a1ac324c2630726cf94f9461370909f69c655512d4fa6a8597e49c35ce60a02bd027a7f45b7cdb4f97a43a028c8127499690e65a7a58a0245c643da3235962549266da7dce608bd2d4a3304a924cfd464127175ab5c5e94e22d3e5fb9cb1093538424fe935a97e58b6e1ab7))))),
(b 181
(b 102
(k 0x2fc7d272347146cfb186b11929112761a3e6a96e409ce46a4a7da361f68139e9f2940c1d5d65b98682a06f90c94a817d929549d4b32d4f4e8bfbacfa8f9aa05f759f67cb1d1a14f6aa12758fa1da3d6f17)
(b 179
(k 0xff1f15f92a3f410fe7fa4ea0846cfd4131e3e82d350312746a269ba0a8da07290c64a8e29fae28496247daa27eff47d8e5554d50d5f4ad37171a6c7d055b85961347554116c9b9aaa89dc6373b0b35592a8d89297d2d2551b2356e57e4e61864cecb38198ef9)
(b 88
(b 207
(k 0x2b6a7c5d3760d1b47cfb2129fa9658a4e63d0447d227c94b314c78b90d8d9f67d06b5b92a589966798e7388f2c4a762cac102a1cfcc77f85baac5ba3d2732cc78b89fadcb3254c78fbc44599e479ce8d9aa4a8ab1f495079298c6358fe8f5b8f945d8e67)
(k 0x67c6cf139cf91477fa2e7da36b73549511b809f68b9aa7392b7349c9d0f11b8e65a93a33b1c31de267a868d902949ce4a99658878bfd4140c3c56e739622dc95354e72c6e31746c11e6752d6e58a36939973b248d5404f12c48b39c17c6b5597112d5d08d1e58adcfe04597d6eab2c5233f))
(k 0x416528146c9513a1289261b1c29ec78198682956f9080a7d8a59825a3d9e7888f6a85392c354146546cb311b86a427da3d6e167034a4589141d51e789625c95681324310c9b8a971b047dc4b15758a78966d50ffa5a269294e3285f1ad133ed12ae8f111d5d599211223719d628d892a8675a568f8f4226c659c4c6546c8b3ecb8a9a5f47ade7e7f))))
(b 191
(b 125
(k 0x519f48917c950651f56e519aa409174a89f0a34f9f45f4754d2d4654945462e92a54d523c1c494fa4a88e0d6f928d3e2fbf45ba4a638c71cc95476020be931cc9128de28d1864693a41cf140d3d4a8a34f8c90493d9269d1d45d1f4c30f14ea8cf93ac8d639c410e4325ca3389124a8ca4987d24c9128cae1c47d244ce11b172443e986a335883a4e9fbe54d1253e93a46a3a80c5d0324410cfa46a8cbea9)
(b 188
(b 122
(k 0x3eb249d07db79d6550afbacfa32992a9012a9e3d28d033e95f1d64956d4f13ea34e875619c4354d63a8ca3e86a33a3e3894e8d)
(k 0x83a2c35a7c8d20e628a6468462f8e2cf23a98a4a7e8fe13a3e9fd071ad9e41c35bf5713cd3e1fc671950128c9154b04d50551d8708ba249ac236023f922671765f4086b21c673f4730479f97208f3f628e1609fd3e1cc4053f3fa2ac3234b5051c1d712f8ae33aecfd32516ab))
(b 179
(k 0x713e58e4aa7c2dd2a1d98e1f24abc4cf27cd62fa06b520e63a2e899124aa3ed50278493e22c9f25c6f171438ae7f19c76276f14749540d132f84a576b8a2d4d4948127cd522683a3e8d9fe8badc8eab)
(b 161
(k 0x3fade02679c33f254c722ea9)
(b 206
(k 0x2a9fc67124135b9027eaac1e5563a8ca4ea7ccf2a44ea9a7e952c72367f91a5a98e27cc754853ebf1b40dfa2dc9150d5f0be45ad53d07680b1e0e7d051c05527ea36245664496a6a91a0b78ba351f46d03236fd13b48a2e405034edfe244871a4f1384d55ac1d5647)
(k 0x60a0246cc4f931c45e9e4688bc058e95883070f1405315598204155c04cf4692a0beb74044129ccf30428d3e6ab1c95839ac40d1756d3e3e556a6a3a21a8ba7cab53445d8e7eb5513474d75d))))))
(b 161
(k 0x11d0675598a7899e58a4e6596a4a98f1711d89851c4e02a691d1570123d272c4cb2d4958b892a3b1744d21163272d443a4a5e4875c63b013fcfc1230547e3a8186496f0123a90ad428d8e5bb2e2ea9143818e12d543286ab2c42dd1238b2c38941475595351e08bb897d5658c067e31d132351f40d2a1139bc056f2d42e96a55c5c9dc7cc340d6715)
(b 166
(b 188
(b 119
(k 0x7f494f92073f274b131d011314a525679f2fd12281831d9676408fe798913e4551c47fa08912149d27cc71023ea8c7f94c1c45d3a618fe51894a74f9494a33e922a9)
(k 0x7891e8b2a44e91ac733c29a83b1d3a469c4839961d46525c8b3f48d2258f51454b1063ca541534cb1960e1877d535628a9121f2c32ec813142e223619fd561568b494f91ac8932ccf2a43aa0224b1cbe22a47aecc532c41d174e91ac738cfc22e0e3f8e24688b404714949f558c65489da747d28c8d3e4c363c24156f94291a6481fdfacf3848d618c32358ea7))
(b 167
(k 0x82d052b5c4a351cf94354d44c9885c67f314dd699da9b150a5cae0e9fa2a9e9075a5591fe4b1709fa3d6f2c51532d1a16f86cc55b4dd694140f33f1c47d274abc9a0aa8c1e7621a6b2e226f31869768f2c4cb414558e722ca321cad2ed1e276ab29e0a2ec735899707b194d4c4a91f54b18b0d2c45c6823e9630732e9f29)
(b 125
(k 0x1c4b52ac932367f1709e8ee0eba8c658aab294ac4fecabea527e91b2544c304717096e7e9f692963210ab9f9025493e58a4b15)
(b 111
(k 0x297072f967214fd0927e27ecf22e427ea92a09667da5686a1289a9a8fa3c18f219fa1a82a1289a3e6b09dc1e122f82adf2b722d430e2c7384cf9f91f50d6715)
(b 104
(k 0x7ccc51503eb153e4ee0a48a2a27f3b1e5630723406984a0a7f1e8ea3ea2a0926317c553c88a97d1ab705dc1c7a8191a8982160e3d40d132358a06b098f48d22e4688ac25174847a474141fe9e469556f4310790a064852b47d17494fa2fea7c1d2544e0a2433f234fd15d6351)
(k 0x60b3d3f2cd1f2c458a34a945484a0a7da2a9fadcc9274415033e915424a73ed05618456de5d5b83ed6238a7484a0a8a94ec3044bf452208d24250532a2ab70c183952415f64952915d7ecec7984a2a7daf85b994b3224c71c42dcfe8f9294ecfd60a068b9f67d1294860e82a0689a2e92ac6a29f))))))
(b 196
(b 111
(k 0x65c5d27414e3312dc7d8e20f2b747a0a4ed2a29e8bc6c713ec953e9670711bb5a0aa7a4efd055638e245c494a9f6459668d13fb588d598e24aabe20b4da084e8ba8fa548f234c71c4b39d85bcecb318e4aa362f15)
(k 0x102c32744353e93a027f35492848c9e36899f246daafd0559381c64e8f2cd866a8ca1fc7131d3a46cfb2444a61b011c543051d7d82929864894f273ec1c07332ac46b488ce6a98e17d0d1fd694c51d506028d))
(b 201
(k 0x101101ae8f93550940cb54067e7f31c0ab93d44b59fa86474bb2b6028d063539823591e08f32b1d6a10258c847317d560d658c847331cad6a841653710bead49491808810859fa3c7d2c4a730417daa9d4944eb1c17d1e53a2e4f07)
(k 0x11b4fd3d273eccf3551f1254862e8dcfc5f11f869f21014098e58cfe2e2034f5351f8da3423f4382a4e127b5c7c2aebe5a9ab4f8dbf49d8ea8b853a14758189f244b328640a4e45a3cc7354ba10a7d8a6b14e8b12ccc72d4d522cfb468a31fc5f07f4fa02c13eca70c117ed68ba44fa1460f27d3f8e69f1248d2442030323a3a2f9fa8116590a4a538be2463a8098d5707)))))))⟩,
⟨(b 131
(b 121
(b 87
(k 0xb88d7271c4a740cf51f58eaf324c3364b90a5be4f7718f76195eb30052ad2fabdaa4faf446e126a97a9ba3a2ccbd35626236f5264a924c9f838a72ce06d7)
(b 63
(k 0x8696652afcb911ea9464bd244d505f6b94e2a423b753e5fa8688dc95da39a4c9e47852cf38dbf47321ced3185048f96bb4f91cde212b6ac6c93c0cf3093db5ae53c357eab043b64671dd5212dbaa329493d25063418ef1d0ed3e5563b9d25ed35aaad)
(k 0x35c8f09f13d565497e9330c532ccad2bc0e71b5597e5482362b6baacbf499665794e56bcc83018daa9123d4d21ce31cc831fd56578ee40c2370d3f9a4932f53e6b)))
(b 124
(k 0x319228c91655acc31e1a6184751b3b9fccd1e412dbe76a2d4d0acf3435669f3548f24cb905b24d2a8d821a2b4ac9cc64f89655831c74cb22a79a7d0d465667497a254465bea88c6b30eabd3a516ad)
(b 136
(b 117
(k 0x152932ac9f20c549ec8b04357af599a7e206a993859a04713ae36c3029e4e8dc34c646c6750c91354cb3c4f61aabd46c952ad160faf52444b32d3f46d26af127758a1cf6269ba5a8188b1947e95e55c9d378d9e615645a9a34c6c7708396a4d0327cf38387ac6d134dd0348c2455e55c9e1ad7)
(k 0x3cc972b45b13e41c354b645c6d5a7895ec33a45988da1ced20556328ee44820e3626c75d2b907749848ba4951224388b57b555a78875accd7244f31ad3ebd))
(k 0x8b32dd64bb5408949b55e20e64b91ed51dc43534f62583c4776aa3638966eb459e6bf334e329c21d164b8719969f29d66749265495a474127798b61ca66957a852e0e4aa1a8d9ea7e9f6935596624dd2ad5c9aa2acc741cfb354f92cc1567323e1a6a839c3496658fb31c5f29c7d2ccf61f527206ab1d49135516af3a57ee1))))
(b 91
(b 159
(b 134
(k 0x4c50d83af54e13f075c9d24e94a5495666b64839d24e8f53a54a6a952354e9494f1334d90b61e26b488ff073e556c514e6e9f28395e899a2b7)
(k 0xaf384c9232153192bdba4899ab7354d1314b90e709146daa6b334e9628a7314c9354e1334b97c92a57aac0f948b558a539725f852a9d5e4ab1c345aa1175694ee71dd2541cc72dc9f3563a1b2ad4a92d27ca529d3f49cf5355f20915fb649531cf93c55ebd))
(b 155
(b 112
(k 0x10b45d090329d47b46e6a0f12faac9f32cd52dcf4fb0d7658865f889b5cd54bd1b9a89293e65204f123cbf2dcb4354ab1593e27d4346d2f3c4d52fcb70d2b2baa9611edf4f8a5b15e2a0832e36df04b6fd2d33334fb92c740be81558ca9a8ea5697a4f9225f9aa8b)
(k 0x8bb543c41032792a3a41881788c65393e2a51e5b21a54a3a22e7323d09788c64f9ad56c518e839ae819f68681ae369f41d0d6cae48b0c72bccd7199664afc0c956a451614ec5638f1374c735c6b4f9964a845de2af3150d22cd12749f6a97ebd))
(b 191
(k 0x1f26b1ccbf254cd2749f294cb156b92b44794e1a2cb29c8f4c4d6232e97c856bdd2a83adc1d491355a2659564f835c5cad274c927c8f8e8a52dca71272ae2e84a46bda869fb45f2bd08f2a4d1275b25594a7599a6598e226e9374bd3551f41d6ed7048a9d7a6397e11eb71dc952fc5bbec709a219cfb5b92c1cd8e4e9f6479ad96af)
(b 71
(k 0x45e1ad11922badf1412fc758a84aac9d27c1cd3e5598a86ae48b89a4aa367d94e84abc4854e839f698ad223b8d65549485419f8ff466120bd2f94f1d4353148442e7e98bec95426bab7)
(k 0x11d1ec7717c8b29c23d566b94e17d3329cfb5ec342f55a22eaf02bd12cb29e7e909f6b749c13ea790a4e11ead2749f29e7e6492a7daf63a14e99af4c735e1a6294c13eb92dcb63d95a83095478be2dca74fca92e4f727e6388bb457a6c992669724b48e3a84862aacd729c255a26b95ebd868c50539e5a24892abd37c772e4af35d175d)))))
(b 147
(b 87
(b 101
(k 0x1073eb0d673fd0d6caccc734409156a1a3298c576c8aea02634340c6e915c5f8bcac7d6893ebd0233fa0e68ad27f82db497fcfd852c6e935c749ae3aa03694398e08eac6e98bb44d70ca59902358497498e3e9e66b8f7aecfd07117688d23e8bebd31adc30cdd5995e68895b44c32bd034850d1f57ac5)
(k 0x15cb72ac33586ae88e3c9f24396e07596884b76b9d2b31ac12dae618325beb32e47129891358e652af42e63a245be309f2579862bcdf0716f8fa328b2558ee2f92b171016895e6d093a7f17203196895ef923a0a7194b5f27b8b3578a0a02636fa457aad31c01fb7d225f2dc45ca617d22ad2e43babc995e8d64f9524183e57add3dc3e97a6eb0c832bc246c93e8be3d50b465015eb7d66c5))
(b 79
(b 101
(b 112
(k 0x8f2f4fb3a4d74cc872a51908ebde166f8dd21ce92f6027a9061133c90edd0ead7254bd31cc38ccfc25ac78ba268f9feb1a8e0878bbdcff749aed106fc5c833d51f9aa3a83a1a26af72f4d78583ddbb1742d0d424b33a5332f602075579026396f7cb76334d)
(k 0x465271d46b165867b9f6e12f40cecd164871d5669383eb0c96a4e49e1a90b5d7e16679124772fc951b430cfe388f2595eb644a9d2968ea4198e21a9695b271acd761831e2e7498c7742c9522e748929390a751278687f4acad8ba163e9657ad1))
(k 0xbd2cc22f2d63a0e38a0616f2d5e8c77da362dd66af324135419eed754820e83549225b93ad7385666594a2543ddae1e8ea658d732e5a8f1dcfb57afc2bc9a7c98609fa24fb4b5bab732596939d2419b21eeb70cb7d9baaf3a4d932566688b3324f937c893ac17dbe598ff37cf2b730ca528622f4f2ccfb5ba0e489f23c8da3babc1412fc5e3a2833f80a42a294137e1224f090ee5b9966ac5d0b96b457aad))
(k 0x1c2c33fc9d334ab0939c27fb2dbe10778a06d737ce91adb2b91126b99ab71b2799560d79a9ad010dc5b0ff54a1d213456ea70d95c96e4485ba1cdf30e5a0df599d49d3460253861b64a779ab413eb32a5864a9a25b849e6a2d8969b83c64e98a46f383a068d85780b65aebf07cd055a47a566f98e61859a3c8731ca72d81fd1e39aacd6c5)))
(b 101
(k 0x955fb44b32f429e6f9a30127d7a559c6c9046d17a5c05074556615a9112259a0664c049f5eb64192dd1d48321cab358a59bb0142d433e8d13750b2cd352ac9f5e9074249f274bf205aeb7)
(k 0x245be6caccab16e8085baccaf6f9b2789566aaf4831ae599a214111bad2d2ac4b556b7334775794a649febf1ac02ba6b32b1d6e532adbe4e808f4b64a2a6baccab6c85c966d91acab1136f8c23598e3493248add7a9f))))),
(b 112
(b 161
(b 130
(k 0x13b1330c29c92a385da2cbf4abd44293a4489d224652ac612f9064a84aabca71fc8950cab868a52ac55912418c265a788914e4aa1a92bd4832ec870619d91232aad1717)
(b 179
(k 0x44e7e7f28d2957c17ca39d8afaad3794ba41133cb76771f2fd1b30c28e662770128d618998e57a3e5fa370312544cbe254a54dc19c5f254c74d2485f5f82fa0cb3255460419d4962fb3d0121d1b16689a94fef50bb40d499997292b164dcc7254b322525b1a760c7254ec58cc65aa773747d5e161519177709563906448fe59a6f6329b3b4768717)
(k 0x34c14b93ad431198ba16af0eaf51433c5ba50e2e4b4833ac4c15e954de0627719475252fd5f899d6a18c726e86a66f553ceb3a69a8d055e26835dd1b4fdea051a0cea4495f472160642d1f6e85da0cb3195492bd1d149419ea658fa3ad25a79674d0afa7a2690cfe2ea9)))
(b 181
(b 130
(k 0x32bd54747caf0afa7f134ed3a7a92686a9e11e449948529d3f2555f17)
(b 179
(k 0x11314789b74f959c57e26e930cb3c0c99b0ea0a9ab19aaa59139fa563e4b54ccafa3a06f509f5a91a57a071f05f2194d4eca740c925a843a9cb6206af20d465a474dc5535155d50417f1686d34ff37)
(b 102
(k 0xbe12532a7e5f43503579868f0754fc766aa1a27ed53745b13f57a26758a22dc5cf940cbe89117274be6597661a0cb3)
(k 0x4fa9ca7a3ea3a06af1f280bd4819663ea3629ef94354f3720c2be766e93a9b8a7c5ceb11737541a7a5678abc7a7a882b55373c82be6ee746e06282a1b9ccf17ce92baf146e273f1eaa39ba7c9d26a889d1c7f2153747473a74a34a49335405f3fb562685a3e7aa06af9f819dbaaf11b57bd4c710d57c7ce93e69a8d))))
(b 111
(b 196
(k 0x85a3b4913e81c846a91b29c838ba3e81a43314050d14e9d97e2f9066a94616330c5c2f906bf1f4d521c43a8caa14e41d25314349f21cff1500e95465578f22f9026382f9254e318308be454c74921d061954f4ed0531c3927c7914e2fa0a3d93e610a23f946af3e88bb1d134ec338aaaf1e42ec8e5387e455031550e658870e43f2f9852b07)
(k 0x51c4caf45c3e8a6d3e9286a2a8f81f69e2fc5cdd40d5e225152ac83899fc45d763e91e2f9aa0656ac5d035786aa0e26a911681a9e3d95211d3e40812a617c91c815d8349d42f35455204a989811cfe328d633aac1613a92e2e3f869195468f10e1ec8722c751a48e95055479161552a409265497d5f07))
(k 0xeab389cfd1529e89b74a9129535312a5aa8ac7c9b9529fa2b0334423daa8a8d554a026388f2550b226a7916ab68c5c4a825d0eab0dcbf17c1d8be599fc0bf7155a2e7a5380beab459550d53c75638328ea4919c125aa65a2e86a1407517c5ee22fa2ca90ea6a99e809e27f04697daa3e8ca0a2149545f3aa1a4fa8d1f07))))
(b 121
(b 172
(b 140
(k 0x2ed0263972618e42e491236b6929764088144ca52e4ab31e5a47cc3235132acd54968275075598fa4893246893a648f1e47d2358737047d3d03194851e85991e819d4ba19c911ccd51ad1a3888b2d49f1fca3244fa45d2d50419d1e318be812c556af)
(b 84
(k 0x15e736aac48f29c832ec7d40c1733748d4a5d9013d48159932549a2e943420d764f893a349f919ea0b153c9cd50e631a0c9f9b8fac313e5c9225291352cbb409ea68886a36914b4b328ca727d5eab)
(k 0x17230a34f50a59ba264f9224097610261559212ec25081619aa30cdc2acbe6a9772346840b0c2ed0289aacf531e06162a52a4b34b52347c23d3e1a937938fa6a9eac340cad840dfcbb2469612230a3499919eaab8696c11d9098dea6a863559522acd54345f1cd1a92a4caf)))
(b 132
(k 0x912249d2ac851cc7d20c4354a21a994f841a766e25286aad3f899ea1945d3d4b1274226dd9fa5248e1a2faad5e7f1620658f97c9f1f49fbd5d649a26a909fd15293d6128592344c738d9269b9062e31b44d3715edd24cbe0bf63c6d2d1098fc8caf44e1a8d)
(b 140
(k 0x2747d30ce923e9b9724e9372e4ab8987546cab4c5015794a7f15e559f2529864e9226389131c19d5f1b3c4e93e69a8d)
(b 152
(k 0x22e7f46cf7022deed11c62e9d2a47d30d034dc24e9384a262e66e8d11b44e52424154f27b84a5493b132ed1b9184eae4499164ec8c33aa62ea52569b89bae62e9fa062a6260bba1a9537084a94c63f9324697654c4e461561d22c8330d2329da285)
(k 0x1232fc8d2a52546cf91f22356231a4a5f93e54c9c1d55255a269b9274dcab4695f0345c11b4fd3eab22cb133cfe5298e435312fd274949333d3f126f940c8693a98abea595e9fc6d1a049b1e2e9d30c85688424caa52cd1b2144351b52c9d3f1f552f5)))))
(b 106
(b 140
(k 0xa941cb511a4e9524b5460fa3891b2d4653b125d6c71fcb30fe46a0283896c5c491cc8b28c8d639aa0674a91c8923c7121a7f1cc41cfa3f9528197d6acf20e0ea2aaad168d8819569bc1d2a739620a340916494688bc0d52bb)
(k 0x3c4254695d926518fe7397e8188b344a33c4912e4811fc9f2fe5b073dc126c7204a94ea0e12507344d33ac692fc9322a4798e8ba9a3196af74abd417d1a738d25997e12ab567884a345d2d49d3d47f2c5d6d5))
(b 111
(k 0x152839ba4cba51f1747a874bdd0337552951d2809ba83a3ea50bf7485f9848b839ba7c902ab2464288997285749ee818489669b932756e8d24e83e4d2dd2751f44c4766e7b838a145b46e46e95288daa503434206c74a90a3f9aa5c93b370755990e3e90a4ea7e1d4b354bddeacf1013dcdd5493a9184fa264e9eaa96a96652a06eb)
(b 131
(k 0xa51038ca469b9ea11f46c253748daac349d1720e0b6f547d170f20f25b459030724556548ab23491264a525440d2a42aa5d212a38c544f92a2da341d63ea908b94a76b982aca53b9babe9185292ab1234712dc1d86bb)
(b 161
(k 0x1d62b1f599ce8193a8099655972dd1135294e3aa068f8c24897e549562871733d726592347c8d2a503051aa6264697e48a3e9d9d576e931c0409d53752a7e30acc9d67929094a962b0146d7663863c5c21a9d688ea5d91a952ad7ef51ea8fa465591e0a98ea1af575899bd51f42da2c3)
(k 0x46d0af531ceb374d50a99388dbd48d4dc9bc0dd66eb0ccb1ea4698e7584ee3e93b45868ba06214bf31cab0ab8390a0f7072364e7593ec391a9cbb)))))))⟩⟩⟩,
⟨⟨⟨(b 142
(b 131
(b 124
(k 0xc7244ab2c486a2e93a2b4d0635a93e13a54b2c7f58c74122e95a88d638fa2369140cc748d564fcfb40d1341d3748c56963278e9e4b315681a4e3e8f2f913b5a9564893a91891a26e923517274fb12995c0d9641cc724483a062ee26999c444d968daf9f21847d2a42d96a3098e8d1b4f92acbb2464e95)
(b 122
(k 0x55ca49145c5c9564692287107559227a9e43d64a468d63c82b69a48bd5514e848bd40f33b3ac1d031b49d55c7445dea328fa81883a4d562aabc57cfb2760e2ae06369228b91545c8d555073f5250b63c91a8ba4e56d35ea95)
(k 0x4a597070cb4395f03294215032acc1474c6238fe4391a52bd43e88dd35d29383f93a548e246bed1b09d7aa8e4896ae9439f257852e0e93c0cf51037ca9a97a367da4e489ea6b3a40659f9fa2391a38a2e067a85363a7f235f62968b5355f3e52924ea3bfc9d83a1c429ea7d8239b4631544983abd56b9)))
(b 161
(b 164
(k 0x43c756f0b484b3494c915e85a3a16f1d19d4932c7d3fc19d6e63a4e95c34c9a6a344756665a068595ea904a56eaf57ccf85a5690a4ad1)
(b 152
(k 0x11b064cae5281a5e51971344b391c4d4d1a2659925a95681a4ea685b9865c9933f534c72ac89b445e5866396a609222cd83b8a7664c8e031d048acd9e51826e852947567accb728cbb2fcd131c51d0e5192aaba184fe271d4dd4d4cd2b07f6198e1475d5c5665a9565dc8e0218f2f58d1b2cc9523a59cdc5dd864aa8f2328dea1629533cc72e4872ecbf025ac4ea5354ec328e4f15)
(b 160
(k 0x256773d137576469fa8eab859e46b331d37998c33452393c745796654c0c346ce9f9234fd1b8ec2c3466655a4e638c3574c146c4cd86a3accab2fe470d091ccd863e9120655bcfd1b5597e0714ecdd272948d28d1b0495ba4e518b636922952fd8e2469546d2f4cc1d6668195f470cf52a064a94694cdd6715)
(b 168
(k 0x2ce3b0505bc752982a6e9393a4a91a5c9052cd9212761a36959fd1328cc902fd757149cc93fc749555cfcc7064a971d80a86938c349cc963a361865791c93a55434051b080d067ea5a7aa1c755715)
(k 0x1f40b2c992d674eca391972ab046bfd8e55a0a20a30a94852349591a9c4dcaa63842d3d5646abc58d1a16755d06469bab65488d2ad157f84a6fab0c8ca95451d28d25829d489a468a9868282ac7f8dc741f562cf2fc6d057e368d454b63e92236a540f2ab256464695268b0e4ec9)))))
(b 166
(b 120
(k 0x3aaac2cccb8384ed0394a2ab198265c1d573f1956f141b1a9e6396665993054cc659560832ae52b1214b340c2030794b04fe1033fc550948c40646319a32953ba42ad0a63a068a9a232874b0441a061187e1030526483345ce869235050540c8160aacfe18f0d39c6090a739fc1650a73b454e5491b27)
(b 152
(k 0x54d6f1532cc10b8aac93608ab2758e4552951d6ea3324429925388ac4d03599a263982cf)
(k 0x1271265c94a59beccb10d40cc72759e658f2c9304a38874142358ea3abe2e3caaab1a66978599fca3235631e42262eb1a1292a4282abdf67c992b716e6891a3c886ca525485055799289a2a24b4b4547394e3a9664296a49be4c71273f926a341427eb97389dd7c55608cbd2d0a82abc798390714786ac72d3e51308daf95eabac72105791e7e5c98f1519331d5e544c94552929c8d7cc9e06ab)))
(b 111
(b 186
(k 0x48a4cb3266558ea46a2e10acb234ab5993af515608ad159e8d91a43a14ab2b566e907963a3a9394e24e8d6796632d014553f2ac29a5b46c9d05048ced96af926e94a9f2c9)
(b 196
(k 0x14145c18ca57aa9e9fa5e8baccfb2e42560a939f663912c92bc828713d5034558e5c9f69d08ea74858394e4c94a8a9722551b09167946a689da26cf28e2a852b566e9146318155eac73a5057ea2e7d8feb7)
(k 0x11afb20e7d9071ad3a97912599f252c6b32c795551d3e606c92bc235033258e7d9527eadc57e0e42a1a939268aa1689aa65796e9f9f21fc47516f928c57afcf13f606ab049c1d8e8d9728b82cd2a51c1cb75347f33d1517850e368ebf5132c293c56a6e9)))
(b 106
(b 191
(k 0x31c5988f83a163290a216639f64ec345c950c72aa36254b311ac78b8791fc8f234c77dadc3a851d1eb72151b49df67ea2a4982356f1d0fa47a4f3132c47bf44756f15818a5d448f31c9306a5da4a499255f4bf28d1d60a1b271e60eab)
(k 0x2ae8549c10b3b3198e3cb04bf4144292a3ea7e4693a9386541cab2552745d8ef510131c1f5566590a7aa171b14f8095705838ca9f855c6cad31c1f546429326382aa648538b064ec3))
(k 0x3d50ab32544a98eab1f4793e48d2fc9d12a428d64e9f25f96655b2414f3ec2c9f2cd0112980c148583855c6ca51d44de3652d0c1578594c05d24dc2353b99a54b3214ab41c1c636e97a838a54ab1fc8d505050754c92a4bb040d4f20b230a54ab688fe0c2951fc7d4c91b265370a6c36369538830c6d1a5b2529d9063f91a7ca164ec3))))))
(b 104
(b 166
(k 0x10f1741c0d64957aa2519862534f51cf928cc38388babd933f13b58d518ca96aba3e83a26e9176a385dba5257c98eaa8bb3258727)
(k 0x165eac321c812349531c46d928391e4aabca32ec08f2494f3f3d62e4aa3661823e2e8d8ca89abd2f6491730c9d7487a992c329cb924e4f192969185064f2352cd68d810af5a098435d2c49e0e74a029fa37237c849e3289bd4aaa26e95188b98cb123c2463647c1cc7578c94ec654fc2c9024ec9d86c51278ea46a095e1719faaf1d4ed2949e26858a5c74c721cc52ecc13252748e2ef7))
(b 152
(k 0x13b171ea89a0217ea53d50124e80b0d4f230c18e892b3c63c762e45d2380986f720e147092149d14ec32ec8d3264e14f2941d1380bfc48d924a8529fd868e838a34a518ac930d8e14af908ba0e927a92a90add23314c710a5292a3eb0d4f19)
(k 0xc5224b108d3de4ec345c2be32449067bb24a52dc03091a6793b0d4e10193a9caf2dd172ee3224f2330dee953fc808579ad4b496324a82f9ac957b819dfe0a541bfd3a3592a7bc9d866284e92a97c051f0ff359f2579634fc958bc643598a3c9124653a4ac9d9222ec919286a2f2342c46d5e8b8cab7a7e4a880c74c52c4c393c643263a8588b2552353e2e61bddeac7)))),
(b 136
(b 152
(k 0x5fa4e7f96f15066ace866495a5597e7fa1260c7c4769ea396e38ac62dca50e2a3accd749c40a4e6aaae871b04ca54d75a982569926293a5295751cc94748eb055619ecd304a5287373d42d59ac959c8c26ec16692a52a2a2acb323e91a62a4a86c114f6eade3a0b566a9cc129448a528d99a23e2150e6e5bacd9f05)
(b 182
(b 117
(k 0x3ed3c156c1579866996a6b903272dc3e9821065ab3ca3599264c91e6989d09f2acfa69abca733cc393994182cf4f95e499564cb544996a539ea2c9aa69885a3eaf11f5aa16cf1136a8fb475556611660a8cb534d56a5324435764f96e156a52dd164982dc994fb0d82aa83da0c4547e9f324d56785da94b70555b8a27b1a4931276ba649f3256a95)
(b 110
(k 0x2bcc6a32ec95164671ed0b32d3714ad526e1469529ca690266a94bb418b26e8952aea3a94af22c9d3756a6a992cf16a6099296b0eaaa6e9191f51d4358d37928416da6520aab9aea39053ea95031aedd0fad53269e9f)
(k 0x5bad455849d5e4328d2d475826ba9a5aa7c5d94ecf354315565352d4dd055ba1a6aa3c1166baee9a8684edba8999a57a5eb75a9aa3744d64eb892ab29ba9f3554760c240a54ab5c9d5d95a6195e26e8f8b2cc4c593a8e9f355820aba7902dd214a520b370819dd1cd55bc942ad7660986d305355f4ab856a6198a5799ec9)))
(b 132
(k 0x2d4890b55796e6792b050414c6b75a84fc151360aac6798215f3785ac62d50d2dcc1899ea23e2ba7c871dcb75a4d32d60ab3)
(b 142
(k 0x28eb7324476267f99edd1f4892fcc32bc5d99a579864a96e6e82bd96bf254a530cbb2de6f05)
(b 127
(b 110
(k 0x10d40d2144d232273f4dd2f13550e060b1cbd4323cb61691d2c44cf597a769fa9a929fe4dd2f85a46255573d52f4fc5ba7e2acdd03a1c544bd438fa069f82074f8fa9447d9a75a4260a7691a5275246ae858abcd50b4951f216b7254182c34f9221a92a52d0e6f05)
(k 0x4ac4cc32bc939465b94a09555ca56695ebf3fc217373292ab753c146090b44d4f47d6e7fa4e5ab7409f8fa54f540c9953d9a4e892c7c2d6af0509fc9507135bb5cc9))
(b 117
(k 0x25e57a94951134ad5cc9085cde86a38eaa6a4a26f1551e7e58d5530c750a1c8e8e3faaa75a56aeb30a3d0d5e294a74a96350cc12bd572716a55860d0ca52acb52dd5e03ed0d3e41b04bb61c1411589c7d0b43686226b750c2ed6e49a568e7aa0a1264acfd21455234b5473d50dab855946cd93a06d7)
(k 0xff17344eae9fa16b34dc4562679a12dd0ffab9ba9bc146b9fe9da8e9794b85a9e22aab176ab9baa3b5ccb306269b8a7c7c9365d3f06bd7e26a7d5c76cde0b25)))))))
(b 132
(k 0xf6b324ccb49c27e3e5799e529d618f1b4fd27649d27080ee9f5993acf14f5992a939d2c9082bcd12b731e6eb50e96b848c6cf944d054dd6e5f98e23d5e27cb52bcb732513558389f282a94eb29e84adc47d569f9ba82abc4a4b782a1a6394f494f32463674cdd1358b141325ac6cc7315920d2b138556609860f58dac4ab44cc92d4e13054a5993f11e82b14c932cb507147b1c324d2ab2cd5ed3)
(b 140
(b 121
(b 107
(k 0x89a9f353252549c326375f42c53e0a8da4a15f4f2ce3e819d34b10592a52909d27cbfc9aa4a8fa1a24b358d9f28ea26081276aecf3e4e946e4e24acf30e1737)
(k 0x27c47d8e7c9d213f1b434ab42d134743fa3b250ab4fa172d5ba8cb30f99389bc6cff5ba168982ce971b3a42debef94fb040ee6e638c6849d2969fe89847adcc74585ba3cc7324b325e96be4ff1378da3ee94fad41ff252d50b44d6e0a793c946b1f49d5781948eaea7cd73a566cf))
(b 112
(k 0x1931b4851f43515274536ee7cccc8aa0ae942c48a3e85a5ef316a7c851aac9b99279ae64e98e7095e75ad63685cb42172597865b253355d25267372c423d6a6592658d3e364249aa1a8aa5b1b09f63a672f193afa9e9d963258f865cdccf4fd613e44d6e68a9972f49626df11f82a268a89fc4d05485094b5c265867c15d2204ab2c5131ecf333c934b4cb4164a24289cfd2d52ccb4cd4f4ddf2ff)
(b 124
(k 0xc724c89889cd53712b1b4f9567ca4e166cf3a4ab3e5feb132c12acf8f90d44e5e819fe27f1370863c7dd23a4df53d314349d2bc49e3e74a9f2d11f8995e4e98e489d3378d8a3a4f1546d3753d1d44df2b5)
(k 0x9f93ac730cf93fc455fe519269689bb1c2ab1d749fecd3e56ae113e47c9930d4b13a61bfd5566a166b9be63844eaa96a7c911d43ae1689b7c8a84b6064ec2c0f66d3fa7eae7c9d2ff5983fd22c131cb322ca318279a4a8f96613b572cdfe9f5782566ecd19aa53ad131e6af23652a2657a2a74acc0f5667493a57bfd6acf))))
(b 124
(k 0x5565f1b2ac15597aad6248976d32dd2d2060ab97d55378da66918246992949f246ab1b31cb7749f2b53fc031a556f1b5a9a69393e0f948d771b34d566788aa7cab254bb4fc7f2dc8f32d6624ead22cb32bcab04949d378da4655818e9b1b454f90d63188e55a463e81ad58edf)
(b 142
(k 0xbf46cc70afa3aac95156d33fc918af224a5254bb2d4cb8d852b35566984992b3730cab2dd8ef50237554ca566e3a97e55903244ab63a8e7f94a0ff4fa128ea068dac58651d1d244163378db3505125a3bfd6ee9)
(b 134
(k 0x5f9771f40c12791a94998dab681ba5132365a8495be69a94afa54cf5d93a7497e6398624eab46c9d33ce90a5d0d57589d27ca94c762bd455ceb81881b1455e06cd494a524adf8fa260a1c6d4a9db34b54cd3f2542564a52aeedf51deab7)
(k 0x27c62bd4f9254c71433d56665a6e26eb346d8eb711b2ed6e494eb46c9f11b8e916c5063a7e3e8e84abd63685add621358fa2a9385a6371f92ac4ff10b539ea0abc0cea7f4facd9ec3)))))))⟩,
⟨(b 178
(b 132
(k 0x55a448702597c7f21d46a09627996a4b9949303dad53218a5f3dd4649afc22a8ca82cf426c60eab128c9304cb3c663d90e498eb8742428d5e6ba134f19453d9e5a8f65f9f8439e2aba6e97a8c7b22c26b4f5055f55f0694a6e97b3c9396a3c35e9e9b92297a0a9f80f72d20a8cbe9d03fa1d2e215626b8d71fc5d2150b287190d721d0b9fcb546b3)
(b 144
(b 167
(k 0x4348723ced0f125a123192a538deb12fc7f90e53a82c125a92ad299a8212d45abd1e4eaec14f619aa5e8eaa284a4a4fcbb2b48729e320849d7273f4cd0d35c9da3a9ad3e5aa3)
(b 152
(k 0xc19a9fe96a82912beab53c4899f19)
(k 0x2fe5a7acfd474dd190ab968a8a466ea089acb509544c199828e5a67cd51d5044d5168ea8319305519fbc49fa6625aa35fa9ea09265898282d0c2a33361d6fa39f2969193d4ab329094dd414652d4782fa8cc122d7e1da4aa5abb64cbc8498296858d44a3b054f4b6664d5413d55f4bd4f4b6c68285f66aa0abe9128e47a825f8caab14545bd422dbea0a6a8ec667f25)))
(b 140
(b 192
(k 0x61e7e76a1299a3c4cd2285a7425aa385a323a8bab32523f9f20ed3d8be31ad522c9)
(b 204
(k 0x112ff4cd570cf48b254f194b3045bfd568ca1665c94459fe329668699216d0dc7b3b28e9f01)
(k 0x2765b3b4a541abba432602bfaf6aba1699891154f9275d3370cb0f4ab246ee15748decf92a864a44da1416096b614748596acf3c4be154912d4a324cf93a919244f954501594a33f44887a12947350ab0f6ef3b42c32556859b5173f03fa65414a4aa3c501504ab26aa30992acc980ced25bb814677012d53b4f)))
(k 0x2c69913f7ac956f13285c254120ea7ade9fa7497aae85a6e2eadeb30a38096a11eb10eccf20697acc9d7accc116ad5d82fa456ac912d5597e5a9f23e5664e8ed2fc25ca33190e4591eb3808f311ea0aacbf2cc1daa396a830112d5f91e5d90eb583832c95574cc9985ea0a76ab92e8f0bebf13f4eeee83a06b7a66abacc9d7ab5ce9))))
(b 170
(b 196
(k 0x53c13a91679f2979969924b0b4cc41d6a8ca4a858b5404752ce06d709297daea0a167985f4e858a1445a8d0b59b54fb)
(b 208
(k 0x1194050749457d472d857aacd74cd252652f3f93a2a2f751b750b3ec5b64215f0152d498e9762acf74050b08f305da6b858f2f0b67927419283fc954d50d472ec3294e15f434793acf24e32e3)
(k 0x16a9d8ea48a020433f4bd3b51c0968b58abdab411762136327e849da7d99e8f1257bafca4a4a57a32b36aa067482ed873ed1f410c1a0ba4f74cc4851d7ba32b3126a089152c7557d41b1a768c9f72571d0c9d9d2157633ec116ab928914551967cfd2f11957ac747719da73a0eff)))
(b 162
(b 172
(k 0x45b24df0258fea34fce7928b19248f5d9827faac849761332d37d927fad411f416bade5fa6e7999259af6f526e79a12578a5cfc55d8d7b9287b28d3b2bd66d5)
(k 0x4ee12dd2668aae68498b95a4224a55bfc2ee7719719af473548a86ad055f38e1299a86748455259dc05632d57b5454332dff3f23295a12317252edfe093096eac625b15544cb4051d3fc212dd58ee6499327fc65932f12f5dd634edbe999418aa3a2c72f5de32f5098c954157430ab3a5ade22dd2b2c653380cdc17e59b5d1d7aa8674a568a9927f9ce6f82fac6c92ccff3a63303))
(b 106
(b 172
(k 0x4955d7d8f3fc75045c2556859220deab25d1e64b7cb30fb9da1695a6e23a32d3d092ccbfa58679628f25c12c5f479668b3cc87025acd4f96a6e35a12a3b1926d5)
(b 174
(k 0x8ea5303505093d5252ae14621a19f6b99ea92acc2ce5aa5b169b8497074b5ecc192eb324e9e4ac4b57e7aa3295a833f494f351c2828c8f73f479e69297f4f24ec6d53fca78afc95374fd4b0a5c7546679768c9134f478975f822acf08d8cfb4dd01494897f85da3c912c6a1a02a3125a7a7e53d63a1a328b30566e3)
(k 0x71ac649324163c78ab199fb06232c1aae8e9b89faac2779367c650d09fc64b39da870171bfc2334f58e6e0e3a7858e53196a9ce8f3ccbf324ff958b3475412fcf3484ff25680c24c949676fb1626794650d664659213f52e869daaf4f3d52b58cff242bf025d0e02b3325c703)))
(b 122
(k 0x92943a7b8c28c9d71cdc212df5049349519a7b168588ca12dfa1880a751d434e3425253a65608f3dab49764bec1565aa934f3493a7488cc050b3a5433d87d96a8f32ce99b84edcead38d93030ab9296a48a92849d2798b535d2b50c9142cf64045189dd3d6a8f3a4f3244d211d4ad5ab52c4ab64c1c99a12bba067993a0ca99a8c17d469d425c6649cef5)
(b 90
(b 218
(k 0x50d2504eb9d2f49656fb51cc94dc13ae785a1a4949d2ccc9425c61c72f6abd4dd3a485851c2d0d71a7695afeb79ce649d29b9f6ff055cb4d29da5e42e4a9b81ead592049b7c243ee829d4dd1d03598d6a558da4bb25be0f6b128c21264ab6aa8f07)
(k 0x1475593f4bd575dd0d454cf42dc673a7664bfc1933f55e56f535409d9fb7e76b7a56a3a167f9670712f959072756f4850d4bcb39da4a859fe9ba8efb21259a5e4fdfe5fa7624b0b4253b7d9d34315795a3a6e849612a34accf42cdd7f9929d8ff4ad3b7d919425eb33))
(k 0x212653ece90a3356166f99e8c97692a8e83acc2134f80a3237453d252eee6a1ac695b8e16649965a9d2574bb2526fc34e74d5210a2b54ac71c2ccb8189940cd757c4dd256b9328cd8d434ac4650d6fade35d09466c673897b7d2145606517acccff))))))),
(b 188
(b 119
(k 0x252e128c91434af0ab48946618f228cbf2bce32306b4883c95428dc2714ed8689821e529d1b4ad2fd5f070bf27ccf494716193a449221229f2fd5efd212a0a2651abe8085fc245b28c915045915584c6d1d42d014ce4611d4ed5565354a342d014b4f786815dab2920c67067a4a4aa09eabf28d86d1)
(b 120
(k 0x16c46d333088d96c61918fd82a640aebf9995a8da864a52346cc2a913254ce740cbf1f86129c2f19d253f47bb2cb6519c40fdee0f2cb569ce389465f86598cfd234712da045f8bf3d4317385719c1c4ce3d51b4947b2ca9cb65195ad1)
(b 117
(k 0xa9344a3a6e91854b2eaaa0947344a973a061a25f2bd2132c752a5ee3108d7b9a22c5523459e818389cc8148c9132ceb154a9aa8fc113468aa89344909623d8cea9a396a5388d29411c8144ce62047144cbe65aacd10be58aa6aa6796c1b94e554a7869fa399550655783faac8d291d59693)
(k 0x61104b636aa4449cc7d2bc48d1d4c8c238952579221e2933acad24475c041255e75a028e94648d359667ad4d1036aa4711f95668922518ab0409e4d1559224bd1b39d4d494f354d1cb65695ebb))))
(b 198
(b 130
(k 0x20eab30465ccd0d30c2c5ea6a9325b85b305560bebf2dd971b)
(b 88
(k 0xbf12636b1aace9354dd3ad33132759bac30b53546d8dabc44ca2a19025796ab3)
(b 67
(k 0x41c489fa56b05152c4cf089c552358d334152230932588852d4ad2455e44b244fc8141e26999d6828371255e3741bd198993f154c455c1d22b72463ca2a6e820a7e0a99b0c46d372b96a0b6b5434c932cf730cd51136aab4496324fade2a0dae934d41455050ad8aad60e2aae7282c134d192d434daa8ca365aab646b3)
(k 0x11508557aace93d42aa495798659922cb05ba0e860de789ad252fd55658dc4b4c3a1a3c15aaf64a0686903245665bad422c91599922cabe304b72ccc94f88fadcc95588da7d2d414e925b252d2bf65889b74b7193052acbf40c2fd562bd92818fa59c6d6a086b72fc37304b323ca9a0e9191e81cb42ddba4c95e679d22b56681ad48efd))))
(b 178
(b 117
(k 0x13f3f43f60a94a5b714bd235053308abde3699aca3aa1a91d1ce9162559ee658b2a1b153f4938d9821532f48cd1355d355)
(b 189
(k 0x2ae8e99aecdd414e933c156918394a68a46c111b7ea0a48882a451b839d23a5a299adc51d5748d527ea06197033d55b50cab42d478385690c9122d1d28c7315c42ea6248c66a96e2ab3)
(b 99
(k 0x9997655b2cdd34468b051d294cf1256ea7e839a274a66b70cb83952aea0a749ee2dc63374b52b62ab3)
(k 0x5b549fa6ea0e56accaf3046088d3457d3f525354cf196a92d95f5f08aa0ecf556827e84362acf344fd9787ba2ab341cb1304fd8e83dd9e54a0290acd25345073068e2a3554cd7d51cd5494fdaf88aaacc92ecc13ac16b556ebf4d50aea0a5a8c9ee5a83196cb70acb52b62a0752dcfd527eacee291))))
(b 168
(k 0x96d0d29454af1155195edd57cbf17e4095f4a55e17636abed32fe871b080d0652af9465f85fcdd1b7ec1428d86030a0587298aabe5b9012fc51deb291ed5333)
(b 88
(b 182
(k 0x18f085b0e8699d9d715fd6b186858da51a3b3717ec79462867120285bacd161cfc345865a952998a264d7c2058659952204612a6866482d472a9204251846d3f5d62fda257d1c4fdaa5197e948da99875b24712065e4cd23af8c920461137a69467abacad619a3ad0c957e46548c2b89d6689760fd61bad5f344da152c351875a87474bcd12acd59495e17cb139ceb3dcaf24d7f63)
(k 0x61bac619d651cfd5f061b7687073d52f2fce905fb24932b5d275c8c28e51a52f52fd2f619765a854aec3dede9b95a6eb0cb58599333))
(b 78
(k 0x83a4459a2b053d50b0e959c8cc9123a3992619c4eb11b97a86949d2a9a0e8f851ace46a90915988183952979d62cca9858e20ae518aab32fca930e4657c913054342ca5354cb2d4bb2ac712fe0b7704bd52dd4561674a6e28ea93d5311567aaa7153a5378d838b24612a4b783832532ab30ca32a4912b628ace4622a609565b95408299619d65a96e55922630b65597e7182d8cd1)
(b 68
(b 218
(k 0x1669fa6f15282389faaf9d22531557e6e26f1597c14d10ab388c25995e68c6c184712462a57c2c0c2c94c9869b937578a3598c92bc5529471345232305aa45925f96e1230518c8f2d46d579462166d244cb2d56707)
(k 0x59d54355920b715554f759986633ac46d5e75986519c42fd5f3a63683b44286b38a859d0e0e38a5e50cdd859d668827eb365dc55f2fcd12bcc39191d998b330cfd48d5f2fc4de2a98a5ea0a477104898d665ac760b77))
(b 218
(k 0x29a6897e48cccfd054a2b33a3a4a579fa7ac2d372527e8e2518c3979d285c142bcb32dd298a84a56665d1c7b5486d57ca32fd297e87acbd4768c6c16733324cb2da6e82853c6d7e1930548a520f6d54dc2450ac974c8c41586489a25b8bf2455e122dd17d1b2fd9251c6d4a4c92d415d929142d6707)
(k 0x245433ad2f0a1a460e97b74bf080b06465b992e904897f4785a3f3314d1ed5f6199e5a95e538c35f831accaf4dd2305)))))))))⟩⟩,
⟨⟨(b 136
(b 117
(b 188
(k 0x1563e94ea3093918bba18f667865a4c758982f9d4b52edd6950995a85a9469933c3ad2a7b2f9864f881a0c711dc28a8695314eb5db5caf)
(k 0x1d49507bbae7e2273f8396a52848e0ea32550314b133accbabaccc908ab3cab55d663e99216a990b532e8ebb324cf1ed2b1b156388a5899a6e9053c2d0275892a0387899d213e5d94f13aba062a675d1c30c7cf540c5d8eaa1a1a37850ca2bb49c4d2a07740d0d63254932dd0312d2fa068da52919a64992b131f60ed7))
(b 99
(k 0x11d16ab0ab92a4e6ea3ccb176177272dd4b37556ff25444cbe34a3612662d156a8e9ba26b135bba4216a541c55ca65283a8850b6e9aa3a60e81a9818462a54fc7740d070eab7a187bc6d0b5748f1f4cb7583ab3cab27ccb41e460ead746cd541ce94fc4fe0e6a88eab94a1d5d247ade26b3)
(b 81
(k 0x3abad0753adcc507b3a9ba6294a6a992699061a65920d151f439c8e6e9d63eb3ce94f91e4bacccb24c46d2a2365721d56819d6538eb324af6e86eadc951f4a56b889b3c1454a4086a839aa4392b1b11b6bbad0337566b5)
(b 72
(k 0x374ad2ae738e275a261029f3ad1367acc953a49349c205066e92a75844e0e8720d6665aecaf)
(b 63
(k 0x2ac46da664912bb3a4dd32ceb2dccf19655844eaa8d882c94a883a3ce96bad419e75599566496e6a861a2a6b9d276accab4f9269399635c9527c4a9564fc1cc332d7729022a5767a7d6656a4e55855ab4a727d8a65859a8671204d732ce934c8d9ae9fa4eeb0c98d9962a9d642c8d6a11567a0eb32ac41d5661c9ccb093d4d0283a4641da64ab5d774d)
(k 0x44cc509f3d87529c9f3b5166a9a6b349caf32cad24c54d66076870b3324ffa9a4e0d6818fa2d565799683aec598f6699260b2b349ccb5d9aa37))))))
(b 132
(b 99
(k 0x1d4a53facc59ad50924c8938411e5d63abce9055c4cc79295e40834b1d050d2ab8489ac4d1f415d2c5)
(b 81
(k 0x61b24b70c944c7b589024c90e4996ef711b759c24fb4c44d6647902759c24bcf53a51f2ad92828ab23d053256eb5196046653dcb558a5a64abc60912699925b91e57a26749132d4b76b86944c872c556c5)
(k 0x32c9f22ccf30415d62d308b60962c512610d64abc9933d6259a5a60824e3ab16984370ab123ccf21d8a371925292625a55b24e12dd093a56a6087495661b25a614a34ac49f22c8711658ca4325626091e74a5221ab169d7d8a5b)))
(b 140
(b 106
(k 0x24ec123c372ecb1182cb30d0303d1d54e067328653ab0c692947d589264f9350fa96a7d411d4cb60847bfc7529457424c940d6a7f13e5a98e6585a962c91f48f81a7e29f1b3fd4b415075b8eaf907d4f96a65820b1f3a9347d16eb532dfea3)
(b 166
(k 0x83266589d64091e448a79d51f0a33a93e8159b3cf92ac2d9031d4f92ac9d59982bb32c2c4b59fa4e24ec34fce940e6610365ad50723cb37ca3ec910b3d95620c57e16a7a528c984b532e664fd0b51d0d48459c7d2d4cd1924acb75894a9f474cca38284669f3352cab4856341c47a2a65cfdf2b7)
(b 141
(k 0x752cc9f2d42060e59836a04b34ce3e4eaec2372999946b1a1642c8f2d4cb75a0e29eab4cceb2cdf2b7129999d61b9966396a40d2b41c8b4cc750b75a97683cbd277c8fec9)
(k 0x2373333cbb384c73ac74a8c2ce0e759c23a5274bcab2dd92f927407b409f249d3d6e7081d5f68d9cec918e5bb3c9f24c2c592bb2cd3a2dcc9534e13acb30a79d7474bd6e4ad4f4bcab2dd9259be56b19086bad66709292cc9d5d83ad3a40c2d4f47c24aa3a6c156e0eb58cbd332dd2740515133589765ac0c63a0694c7d92f7))))
(b 134
(b 112
(k 0xeab5294f946c1d69f3a88a2a90a0a374a8e5f9d6270330c13ec532aae619d22288352c7d4311344899a266f9d6ae8c89fc4d0b50d3352c2cd9e74a4aa6a7ef7a3bd428cf67e93e0762ca1c5f1fc531ac771f4a722c8f6292611ef944dbf07)
(k 0x752949d40c21e261573a90a9fc4dd2a19863a41d50e4f96251aaca51f60e7583a93a52ad45290a75932b133c937ab1449d0269881184c548c871741a642be65aa1a46739d60e1a65b40d867594a1beab24e8c9ee8dabea51665a92626701495ee93a55eabb))
(b 142
(k 0x1070bf7b9d23fcab27e0f054cc2c5be8c85f984bb495ee0c199a245398255c14a57f860afccb2c47f57c9ceb074c660a44a6652a5e7a832982f732c9d3a48f2ac4fcf7b1a3265a828ec15f6b7061ac42d5f261a546d2fe4e196eb4cc4653ab12dcff7d8f72b42d6269991232c7f4a6461fdfeb12dcbf7482ece97b9a7130fe9fc8cff3e4918e216abb7c903273ed56c9)
(k 0x15e33cbb20ce732c938eb6792a838f65298a5b9b48b0b72bd4e629625292a83a4e7f619f24bcab4fd1f31ccb02ed574b32bec5dc9d07176370eb5d92663a023d99e6d08b599fcb50b58191f20665a5e2ead58e389ea69855e3f1553d013d4cb5996e2646f27cb739cc540556f964946df)))))),
(b 101
(b 112
(b 181
(k 0xaecdcd26487397c7d3ecc33267e8a9fc14f829d5baa9434749ea328ea0f563b9c7aa26d72be2e529f6d115e909923d9ea81a2604b3ac74c919c5904b64994414f6578af2058e6bc0cf505f3f8c645aca1d391625411d36525c4ebae3)
(k 0x4d5ba032c5e6b0b435131f6f568a428a88ad044b6030d4a52171d84645414b5252c315ae86c9fca935ccd9aa5276a423f24a2ba7b494af8599219271c34ed4d40ff37829d2d9809af31))
(b 117
(k 0x224c933439cead12bc9393a5295e7f9414c4f566b8c7ab5c96849d2b2986a4a06368a52a09523f0e9689529495c1d5a23894a3e9222fd866a0c6488ea2dd84578ea529524895c7f90857c34911173512e62d9)
(k 0x24ec348c6693209640a1a9ac04f5649226398612271b1cd90c62d89abfc9d3a47e21a25b863215b6eaa49538caec3069549c625a328a8fec93aac47b29412e067a88121443632408be7571886a3258b8cdf4d5926c91b41c6540cf53ec21512668ca63c9c838e23fa321c693bfd2d4147f3ab7586af)))
(b 107
(b 141
(k 0x2824d45571464aea3afb46c465868d9f66e9cc1d52a83a7e61a3668a327d9ba5ba2abb13f2edb27d9ba48d1b2a4d16188b8fefb2556f35)
(b 136
(b 181
(k 0x692bcb932475040aedba81a1aa90c98285d945274a9af230c34aa2ed1)
(b 81
(k 0x93a02c32e4af3c4910af78a4286adcc93543b64a8e83ed461a16e693852330ca93466a6f0488fd2a6e848c15da749ae206952e4e675075619927f9728e83fd863b1cd031f6429f)
(b 201
(k 0xde4b18c730731f9ea379aa7125439873379d4265c23a8952dc99244af35dc691822583272dc7d35da22f1825c91271840b75523755e4881ce02753d467355352452a57)
(k 0x40ccc733241d52a5790527439a54d72bdc648828dba6b9d491549272550b354916891b4ecf347420293b0ce657952202751cc4b2449f5dca42a6468d9c261cd6d257071a7d0d3b43712c91406faa282d95c4fa46731be527986f1d4634fc9123689a2ed127e6a6b))))
(b 126
(k 0x3a4c9255173d46492a4e9eb1513a4ab4476b74fb35cb70869cd21254f11bcd6404911831750c3264e8995e489a2952b839a7cc3404af2dc913f913195513d41d64a619224c98f270c94aa2a8ea262598276c0682e3)
(k 0x1927f2ecb94546331cd72dcd109534986269c2638c71ddc66b844adc85134e135c9540c19cea31a2a2dcfe3589639b7632af0fb1fd3a4fd8660844b0cc9718909c6a0abd15245354644d62e35a3234922a90812a5862456e649fdbaff))))
(b 119
(k 0x49dc2c3274e32ec549c682a0e639a248adca5019666a5718fe68b34d52e441e0a5198668838d4138c142cb447d2e54a3a50538d1341d6ed9)
(b 122
(b 106
(b 144
(k 0x1174fc8a9c4fb3b52d073348769540c8b9923a97c6f9dc39880cec73184b71dc4b8b8a7a529ba4698c04f5649ac5b896c353740c17e5ab73760225a9fa033b19c5856e869ba4b8c9ea8f0cd358be86912478259ac8f1418097d2528c954284a9cc851c46d17cef27)
(k 0x12d40cc31cef547d073ecc91074549d81880c0c6d45592335860fb3ab456edf025b456ed708f8193a0d63728d524b5175444b27ca383825c649f28e2add))
(k 0x20e4ea2aa5224cd0404d67b494f53353a13b2d46d034c4fb4fd3724ae310d51c54c96fadca9))
(b 134
(b 106
(k 0x6caa4dd35515344f538d2304597f2d465c6214910f45d2744d295b24b5aa6e80c67510469134559fc65073b417d0a33823c1c7f344653a81eb8ca941c47194556acb56e8f22e8fa0e819b27a97206e7519d6e364f52dc5b88e2ba0638e32751dd7695)
(k 0x4848923c7d24e368145b275244f55049f344894a8ee47aec992748d952819ea7492a66ae42691e1a52a22e812259a8395211e75165131945f1ac7725442d2a8ba3289912e31f40eb2d2262e8fa36d141db2b7))
(k 0x283431fd351313fa2a7194701354354fe8a9f27189719023abe324f9d22c89881c495a1b8e326ca6aaf47aec2329d8a915579226ca0e28248abd351313b47a7f12254b64434de9ab7c1ed529ba765da2601ecfcbe632ec7b46c8a9c64b57c651eb7))))))⟩,
⟨(b 116
(b 134
(k 0x939bb0b3ad3f454f912b5b82fadc9589a6e7ca4e9a9fa869412553731cf950e2af5085d14524b885d150d5f85ba1af5073d268286c9c9f48de707232839f27a8962c93e25ccd5f93b03)
(b 140
(k 0x6f3b3346d1fcf921c5b15e148d638a326693259903858be4b39c1670357a326498e999d61f2993ac4bb1e2e859d4a198e7c8da9f21607a2e438962f8a673883994fa2fed92df0744ca24d59291)
(b 136
(k 0x4790b2325c7128ce91e40c729389d605989d14c312503084eb3f82c9c5133c839cb34536acc21a5f839664a8daaf02da551e12a97c2d155f90a17e598b87a9248574b442677f8ba2691a7e7aa6e0f30b48d27062518a6358b63bc5c85a1828c5cb3435372fc8ba3b1521ac99788ac34c94fd2949c146c6e78384cdce51504c93dd1544d234ddd291)
(k 0x12742c96a4e859ea86a6a90a4649d331d4458c691a082f94c8f15c959ac8b0d62c8ea638cc5c244b4a4e57a97452658725c3adeacd09785b1e2e83a5e0c625a024383c9f47831c970b27d2724486922f53ed3a14548c5d0b40cfb4047ca272f4556631c911233517d92df))))
(b 110
(b 140
(k 0x1162aa6e409f22d92242d014d481a0b1446d62aea5aa290680b7c89a0223d433a62e3aa060db3546c3fa06160be55515132c522d922e8595294a9a41bdc4dd2289a0680b348ba868f8579238347d0306d89cec9aa0729282a4ad2aea6b179f9f207f9ad0d1b1f2d722ee99895b42d1f4ed4b58caf2450d21b1b3e69b19)
(b 136
(b 180
(k 0x5148f64cf745440922129c2549f4b12664895e86a0e91d2c2a88aa2c7f409d698c6c155d64c8ce9898a40854c2c9d4d43dcbe9116c67464c73f13291902c1a36ada26e9)
(k 0x85bac511f4e940c4cd2f85a2666a4653d2f4c523456362673181a9474a268183f944638db24998ca8999297a060ce3d1e45b1949d8d9d2204c53a4c1a0675a46899d2632644d57e4099b1b2acdc1c4f29da2645543155015157e055a2b5cf32c45b3a52307))
(k 0x22f0b334f51379f9eac308b99d8e91902fb05f80a6ac91518ba068a9ea22b0346cfb7ba0e5787ac1ca545cc99182760745224c33a442bee32e10ea22b3727426f1b4ce9a7ca95ea918aa1378cc5503335d225aaf48e0ed7)))
(b 112
(b 181
(k 0x24994757491e4ac5c184be1926b0c9b7a2e4aa3d152758e1ac4bda299a868f275f6225430ce439163a8f2c744c639022c8ea5f27699a3e89b45d2e31f51b0497a90a8182aa3c75434f3a380e99c81254819d50d9bb5c50e2e192c750d5f4ecaf44c23cce5495e6b9fc5b9f9f21f743325173a4f99883189681011c5cceaf20c0cf174e916c73e69a2049d3247da9699a3c4ccce95ba5c6dd)
(k 0x12174bdc898334cb17255074549d3258e08f9bb1df608562a033519c7574b8d1b1174a8184e332c5c897d93a3e99208fb0c5c752748109d71a2e5192e40c2cc963b7c0eac54192a23cc5214cd17e47903373cdea0bef583b5c15e41cd62e899ee29ea0a3c9d3dc6498b173a471a62818084de6a3cd141c66762a04973ce16dd))
(b 117
(k 0x24689ba495294648c946e4e9f866c5dd281a0ee13ecaf19a1234aa5ad130e4e81a6ea582662ecd325d27db8c23d863399a528fa0c68f454404f69b9927d2024fa56364dd4334438dea4f8ce2f9463a90622ed11d4633da242d9ea06ea93a8433393e9593868a7491294c941d13405d2d91ea244e33a64e54a060b6a93a87b16ccd4a81dcbeaf2460ed7)
(b 107
(k 0xf268b5ce3214912a47d2bc205225193add3ec22f1531485718d252a327b9f66fa0653c752a4791b420c6e8c953353cc1d50a5b25ca3245bac73467aa3e6284acccc71272db451f1d485314fb0639d466dd478c73753a21b2379b0c59c99435b2404e310d46dc271cd64626ae12650d204c726a2d8fea6b7632c9)
(k 0xe322e3a946808f211635a371748b74f53ccd124e2330346cf341dba859ea7db0c1ad0a458be7a94a51861a2e3599c753d4ca232dd799ae045dc63533b74a53d4d74083ab8c19e2e7ca0251b74e73d51ec7)))))),
⟨(b 107
(b 181
(k 0xb3292ae95d3a4c651ad286a6aa724c2cd952da7c514fba4a7eb88fb868969a9455c41e4db2d46e23d748bcd4f63a546572ca0b64714c4b1e47cb6c6328c935a6ba27f6b595072d67cd14634e54312e922876511c072867c8da8b8dca34d8fb5d5395161a35c6d45e6a8f17a62aeab4926b88663196e649d22386dbc5393ec479a8b622f3551456e735d554c941e1a7f)
(b 146
(k 0x14f45c8155450e66ada7eb32742cd434cd555e93a8ba6e6ec4c990b3a498b0713356cb37ac7c2ce72999022ba2f0d)
(k 0xbd274c918a789b290cd4f737ce91b2292b697a628dc9b94875accbd2dcc53fa1a5185ed3c9b505333a4ea1b25c9b65eca47ba8c9671c2c83ada2ccbd264b7166c5899d62169bacd1b4fce3789bf0109d5e9028b98e0fe97af41724d3f93a2db6566f52420aadf1de92409b6789377c8a4b7521519fa8692123c3758a6ca6eb3324e9504fe2bcdb205c6b51860b69937d7a8b9026b98a639c61ea756c9929f)))
(b 99
(k 0x72986dd1ca3d4cd3dcc54b51ec70e347942879f63e9b64b4cd43cb20be9993a74b5ceab7119509024a8ae7490e4e8334fa4393a2bc5ce9538a1334dd2bce103967269719b66eb1d1eb508cb96023a96a2f9ea4f8a1334ae216d72d49f2aae54dcf54e8145ea4fa0236d3cdd0751b898bacf1464962f90edb2328ba26aea6656e1ae5478574a189b6cc750ccd26ce74ddd2bd)
(b 91
(k 0x8f52ae4c5204e9063a154e3eadc728a7294a11e4af3347f478e54e9d2bd324869ba5e85720542102a12f4ee38c4855edd2f51eb5)
(b 147
(k 0xbee28c9f2b331c72a8a3197a96a3c11c234652d26243a1a5359a7cb71193fa2e628f52a507454f959859d2445e8a97bd49f4d50d28b195ea9c232f93249d5e98613f8bc650b394f527c72be5669b)
(b 179
(k 0x282af21c18dee4388625301989be66a3eb31315996ea486cc04bd89a3e2dc2721c2cdcb497aa9c364cd395721cb2d37c7f17a6c9c27aa3e432626ca86709ea8f94d669f0a771a3e59a627c9210eb494c4b7298cd384e336cbd1fc524ea98a9cc6b5)
(k 0x8086d99a23404875a8fe236f50d95551911d74bcc050d538b91b4bd29cc539429cc5465665e972cd38d3613ab31fcb717cb922ce52a41d2dd4a84c93b175e83b8dcf922c5b334c28ee871fd0d59ad49bb2243a82628aebd53542d2750cc9a4831dc66ba42f50b372c1cf7436f245c8f0b3b3a875d505794d50d8ca9e8a63)))))),
(b 168
(k 0x17ec32ec5c912699866497f1b226061afac4bb999d651a5419f335a8c95c5724083c5dab18b98651b7410e40b3d6a0eb171b5766593a6185f2ed0744d171f493a025da2a83a26755fb5c33d3e5da7a96a3a458cf21c9f2d8f60cf3a8f61a8fa4a94b713ad135194371a6619e75226955f90740543104a335c47d3199ac65c933a1a26cf21e2eb3)
(b 178
(k 0xcf5dac4bf01d4b671ac59211b8fac5760ea935f90e95093659468eba4515768ea365197eab07717ccf5a94a3193e4392524cbf3acb133d01214f346d075db5c4aaa66b90e51843b3dce5f8a51d495758a51b4a3254bf21e36b3)
(b 188
(b 115
(k 0x8d912ed3dd012447137ccf3accb3a4a98c291a36489d6953cc172679d51f3ac611ad62439bedd029b077ec6cb64897e3aa2e289e645c8150d1f54dba2c5d6d7)
(k 0x3751d254eb294cf12a6495a529c23d99e1467533cc91ec91295ba254991d49d32493204a575ad40ff64ccc9546d62a187b2b5ba6ba46c31263f9864384396c9f296be678ad2649f13e5a9a68735ca533e9a126dd2b4c927cd7294cf8bae4255d6619920aa5f32495739ee0b6954983a922d76793ebf))
(b 208
(k 0xa310b45dcea990b45dee0b13eaaf1775acc51ba42c69a529465f99212158b3c878bc6c3f636058ad5d6cf28e2e99972dd216529ee7590a6e82ecfd2da94a32fcdd8d8e716673a3642d0cdd11b5d90eb9099a49965890e5dbae2ed7)
(b 218
(b 58
(k 0x8cd1cd73752f12a9792d4bd254cdba6a9c70b115649d25f9762d5252fcbb3268f1b064a56366b926439865c95a173432cc97b252530dbb07067a74a53256621dd2269494954321cbb4c5ba0aecf1ecbf49424a3d25e8698aedaf17)
(k 0x479feafb752f294d5325572ac913a5231ae244b96e9ce61c1ce32fc375725a94a4c8b91c4eb265925fc6c192b16e9762ecc92449f29566748bb1d5252c49f2fc99295af17))
(k 0x23eb108bbae6673aa6324eb47eaeb30eb91a664ccf739e2e85b5c9997291976e917297a16a39d67fa66176ed1335a976cf1435a966d78b986dd))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x80061000200000000000040000000000000000000, 0x40000000000000000000000000000042028ca508520084010000000000000000000000) ∧
ClosedState 279 (0x80060000200080000010000000000000000000000, 0x40000000000000000000000000000042028ca188428084000000000000000000000000)) ∧
(ClosedState 279 (0x1000060000280000000010000000000000000000000, 0x40000000000000000008020080000842028ca108420080200800000000000000000000) ∧
ClosedState 279 (0x80060000200000000000040000000000000000000, 0x40000000000000000000000008102042038ca5085200c4010000000000000000000000))) ∧
((ClosedState 279 (0x80060000200000800010000000000000000000000, 0x40000000000000000000000000000042028da18a4a8084000000000000000000000000) ∧
ClosedState 279 (0x1800060000200000080000000000000000000000000, 0x40000000000000000000000008800842028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x80060010200004080000000000000000000000000, 0x4000000000000000000000000000004203ace108420004100000000000000000000000) ∧
ClosedState 279 (0x80060000200080000000000000000000000000000, 0x40000000000000000000000000000042028ca188420084010840000000000000000000)))) ∧
(((ClosedState 279 (0x1000060000280004000000800000000000000000000, 0x40000000000000000000000000000842028ca108420080000000000000000000000000) ∧
ClosedState 279 (0x1000060000200080000200000000000000000000000, 0x40000000000000000000000000000842028ca188420080000800000000000000000000)) ∧
(ClosedState 279 (0x81000060000200080000010000000000000000000000, 0x40000000000000000000000000000842028ca188420080200800000000000000000000) ∧
ClosedState 279 (0x80060001200000080000000000000000000000000, 0x4000000000000000000000000000004203bde108420004000000000000000000000000))) ∧
((ClosedState 279 (0x81000060000200000000010000000000000000000000, 0x40000000000000000000000000000842028ca1884a0080200800000000000000000000) ∧
ClosedState 279 (0x80060000202000800010000000000000000000000, 0x40000000000000000000000000000042028ca1884a8084000000000000000000000000)) ∧
(ClosedState 279 (0x80060000200800000000000000000000000000000, 0x40000000000000000000000000000042028ca1884a0084010840000000000000000000) ∧
(ClosedState 279 (0x800000001000060000280000000010000000000000000000000, 0x40000000000000000000020080000842028ca108420080200800000000000000000000) ∧
ClosedState 279 (0x8001000060000280000000000000000000000000000000, 0x40000000000000000000020000000842028ca108420080210800000000000000000000)))))) :=
⟨⟨⟨⟨(b 115
(b 110
(b 106
(k 0x4a4bf3c516ab2c4672444549155a1707025aad464652d4b89292c3d244674784723c5f08f11e5a6fa32ab45adcab9235a54182a6e9f86a96a326e9474ddee1bc57589f612c9d2acd94b5190839543d19c86b73dd1f01)
(k 0xf90f91854a64a2c9527c4651626add0d1231854a7a9f2649297f982d30a1894ff1854a5590522d0d41d3e47922c5404286b15293e7f9927a845c64833d4915b851d17053fcfb48d37324f580b343d4ffb1a0e9d085afd1943503a18b782a4642d0348c5068697a9f053fe02648d758cd35052321aa0c160ed9))
(b 104
(b 106
(k 0x8f01305fea32646b2c4d3274bf1ba83a1a7d89fadcdd3b4fb8096336410e0e4edf6b796a3c296b7969ee102b7364df15cf792907698a58f4465bb3f3dcfb012bed6e9fd0c08f07a59f72d1c5fe8b)
(k 0x20482a868696edf1843ed0d6fa5a6ebfc8f2fc9698647a4a529827f83ac946520aff52c492fd0d23d6ec5082c1d024c9fe9f8f90a19a65298a4686c1dae70b4c9d02564ad789aae7f892a94953060a91870c34ad494c19384b626b749d2352cff3050d1a67fa8260c160ed9))
(b 134
(k 0x13712589962102758fa54f530c20d022868340d0d699ea8c98a7b883c4db2a92448f089b35624f97e1d46527c814a8519d4d955cdd41cf72551eb70df409ee0ca8f92a82ccd9a919b2498415ee6e8a7c4d1f66a46117054b58a831c49307bc7cea49a4650d1f66a564a253072c49f435a6a5)
(b 92
(k 0x13370bdd233aac441e4ed327d19086c4d33699ba7ca3ec91336f93a7da0a60adc54a0ad90266826eac56f89a06919f64ad030a0ac4ea649e25bc4d230df58c7d199981cd133a9325bac60acd)
(k 0x14376b354a3b56e939a66541caf3041ad6e329a637cc3335255891e3895efb364c91fe5b95257a4e1d47fac682a4e839f238abc5920c9f4799210189a0a4cb35072a4c30df89adcf91259a815ca6ff80abd62dd)))))
(b 112
(b 107
(b 166
(b 202
(k 0x1c2a498a8993e652443154a4faac1be023390648929495151153eb3)
(k 0x122e93ecb31030b44cab0e94f9f6122fb8586296d5659886ca515496022c6fb4251f1bb1313d0d4166a4044062a8f87685a0b3f4850d1baa74242b65290bec80a1ab313d64204b32be1621b6180a42202359bc7b37ca724e6a6294c25ec34f9168086ebf4893ec8b2ad225190b27c7b5981853ec308930a94494c257acc3c5ba7d95659a466a7f))
(b 141
(k 0x2031d47c227016ed3c09e3a8fa2a8998b412541ec81859ea4a9c28f84aa0627330a5c1d8eb1a7e1030b4049f6e84fc7d0b55cf541d2a55c9431eae9f8ca449ae629567dc2418e1684a2a23b0b4551f4f9f6b3)
(b 161
(k 0x12d171524aa1a3ea3c152b1419498280c2c3d5353866657a5664c3474a4aa0b02a88f6aca86319269098a2a3333261a29f0518a579eab3494e90f5bcbec971d)
(k 0x13f1d80acc95325254252b2864a9ae639d31f1875dd5f35d3799adeb195713147a1a3e579c28993f050aecde022cd3386a0afb11f59889a0caf40cab425073550b534c93d4898929d513829667aa6664c7682414616a30729f434ac4a4c1a7a3e958a7ace3a35a7c2cd16f518ec9091839923a956afa58999956352d3f2244860e998f1899f2dd11d63a667ca5e40a4ab312189ba66ec5))))
(b 119
(b 161
(k 0x4edfe99bed03063a1e02559f71d2871f26e5992a529564bdf66ac2d250809ee3aa495e7088eb555730e4b05)
(k 0x43aacdd044e5a6b6e88e8b2b32ac692bc6ba5892a75132bc9f82892c149ba6b13425d2c52963555709d4a9665fd060a328d6d9083aad5e99a8632943244b2409f244957374f1194f94cc8935a26226812452b4cd4341d1f7497d505334c4fd47c156af839f7294bc242fb1ac93be98aa0cd4b6a26a8a929ea129da62a0a5e8fd1e0aff))
(b 99
(b 110
(b 106
(k 0x3ee32111dcdf29c4d4b429f0b6a9ba7dbdc8c88ab7c5762b19484f74588cd2cf14563a286f755e1a0deab4550b0df2f92e5a47012caa8b37a1a1d90e8f)
(k 0x10b10b50c83355190849648cdc464426f88b378809fc8b438f737d65274cd2163f9ee82a328b3ec972514b6f83fc750d7b92f3ed9af50968693a50c8b43495668309fc916c84de2a86a5e8f8edbe9f04fa1a3b275fe2032d4143ecb3193d59a233056c83ecb31942cd51e28307f8ca1686c05ee0aae90811d9654e7b))
(b 104
(k 0x119808aa95a1682abcf9384d944c20edf6ba2a829ee7d882abcd93150204b579bc871fcc547c94455be62a0a95a2615f4f58c6bc4ce196c242be5a7b85f6294ebf14381a0a89a0ee922a0ed155348315f5d4592f575158688cced132bb2522657a0b358086938513047c1e967dabe5aff)
(b 122
(k 0x92902833d49127caf1376293e8c9f609655214dd5792a49a3c3dd194ddf6429ba8387ba449f4a89140d1f53c5941e5a9d095b35f611f6698a839b9226ea0ee9)
(k 0x11311f48a264f93a26a913e50527dfe09611414535792a8f0459d27ddb4d270a261edba21c693749510455134ea1c30544d07254b27a95ea71192058a968a2829b237c9d3647527c938987c902899d54e3e51f415093d49b9eaa1a333330a414f79a9fb2513e66a5a1fa9a9a45f6290f13418df464f7364f522d0d1543d9ea8997d2ad7))))
(b 127
(k 0x3a44b58e929fe7d9d23b9129708b14d8e449526b9b24c9f64e9da41a3c952fc0d69540a9644847abd33205ba8a857a328f454f52758e1a4f53e423e871341dae3647b2bd1311e3d95e89c6419676bf901578a0c0626ff8287ea424398a83266a1a0a20b6d4dcfb1d4d31926a4198a26a67294598cc4dd2a7)
(k 0x27cb6a705b568d664b1cd513a92a864091e5fb5c5594e2129f0829fd3e9bacc9540db24990b23ca72ac598d61bb252cd4347a7dbe8b)))))
(b 121
(b 119
(k 0x13e7548b1ca91a444d026a8fa74a94ff3644f9aa898d266843b55b27faac1258ea0d4a489b23b4d9414f93fd3eb30414fa9f2ad3f22d66494ab2053549c9d22c75105a8a1240858a764e59c1dba50d371d41ea863aa170737422c9f698874ec9d8eaf)
(b 107
(b 175
(k 0x24f553dd3518e839932320f370c77a902899aa5999249c7d55cdd2cd5e5326663956489327fa0a8984d3745357dbc8fa0e64a127fa262272f41e0b5912f529926e9fe3a95613eb32acc9839aa579fc61cea55a664094a829fe2bca52156743)
(b 183
(k 0xfd4dc9d2acaf214f730c53e0acd40cc924a4e98e9b9863b513415255792764b7442e3e64a0e7a87ba94af21686b3)
(k 0x4093257ca4ff32444d56579fe84899648fe618a8d64c930cd51563a933432941dacd529927f2dcf40b3a1da66a928af614ad15e4210b6fc95090ff35ae88995f4309cad1fe7a26f3512925abcad3d45795a59c94c919a56c269a8b11348c852a5ae6398681814f32a0d4b0549caf204c73a59a10689a94c724a829139aabc9930dbacf)))
(b 127
(k 0xfa2c72735519414714793a44b744f85f4fc6947916c72fca53a4d7)
(k 0x27cbf084a2ca76e821a7d4f9aaaf24465639d26b88ca128ed352506ea0626638d26c97e91a067f8838ed5f2d27c27e0e78a261b25b1a57e7fc3556a32cc6195a4e9921d4c927c7d549aa52883c140fa6b4f91e5384fca53f324ad12c7529d16c757852afcc909fa195e7aa0b073e5660769f4b4ad0ad4f9acf70819a51396a3a5b07ac1cb6359aa2de93c1cd54fc3556d3))))
(b 124
(k 0x27c2466b80a4e388734f8fa69b1c773b49311606b4fc347512c5b4b4ed22c83638f680ab4a510d3b95a45accbf08559a4e267133a425f1399a6e91a7c4cce940d2aaba1a9b9670152c20291d550d4a93a57a3f273d59a0733d8c6258b649e3b55226991337aa26919aa24689a564f0d69891a5478859c0e6abcc752b4851f1234a98e8fc35ee186e92bc434c3599ba99a27013e5feb1)
(b 127
(k 0x92c141fe9f829520ea60a242652a27d4a419ea7db34812a4d7539aabf31c20aa57f91f48d8e4a9ae6a89144d433fcf50c14892a751134a9ba4e9ae7d9fea566932b11127d962428890ff4f93aa0c147524481609aa13f0725c8100ff5f90a7d1f44d3f4b44a60b017fb0519355ba0eb250a73ed2d3a88692c674d51f27c4fcfba7c650a3ba3c7d058d55f63e8e247a3260a5a4ba758eaf)
(b 136
(k 0x9f13e7682af054dd2352c05466aacc93055c35ae59855a2c7b23c9f24d5e25aaf29c4154a3d93eaa8af86accd724d46bf15e2549f28cad2ae93a021f60e4293a40abe0a6a82fd5f4b107b0a824e8ea869e28497e92c9ca53fc18e0e17f435292a6a8ea20f234fa821aad315d4f2749f439ff055594329480a0e9f2fcf73553f25478a0e80abc810f72fd575294340541838a1a7cf71ed416ac1566c1)
(b 142
(b 119
(k 0xd34aab49329cc32125383aa3b55699feab2a4f71f62467fb0d432549334e0a6a8fa74a9441cfb149123ed0b41d0909f3a9e29890ea1c9d8e7f84750ed31d53114a938eb2314355bfe0aaf)
(k 0x8699aaf28c992a47d94a6aaac669fe0a77f9ef0525471528415ee4d3347157b0c2561a51a668490a3a9d234c912743ab7d626197e538fd28c850c645a4a51a5423b433c50d48ac4bf4984053a8492c42a7c42a0eab10d838aa559e27d9274dcfb3aac412d5a4791643887435434f8f6539594b54329d3f3ab4d5ec7))
(k 0xab058a3ea566a0eb324c8949c3da024f92643501588d6c710727d8e296a54dd2d3dd3f59909405ba1569d4264ec1)))))))),
(b 134
(b 172
(b 106
(k 0x8f34ce3244a31319ea827b49462a82262df534c58487a92341598d65f842bd442aac6724da68b13f5ba129ea628a9a649bcca597a6c9a655a12359be10949aac9191c3462a6eacafab596692894dc48b4ad232fc9539e826cc04215e2369664a87b434e724d7e548973cca32fc097015f9463590a8f5b85fc04b316e3397e07a6f2f90e42aac911ad172d)
(b 131
(k 0xa1af4b94a516a6a1ab119c830719ba2640a5291a94cb1234a506a190a819f286aa43cd86969165282b86a7c17e73258d671a9a2fe1a1d49338c8550c812fd165345c90e338de3990a102f149cb4b11630d0f978882a186f21d7240a2cb6ab)
(b 121
(k 0x15277166529728317c2c682479ac84a8254892a129f2826ca8691a0cb32d852a0cb345cf447902488a1c8e125caa30d151868b12ae365ba82f3131a5a468492394a4a172ab2a491a0c0447829b0951aacd65f9664188127cbd194b32e4911c4bf09f2ad72489864ca8259a0cb61034fa0d172d)
(k 0x11e499e723245252cc4052e4995635824966411c5160d6774890f410a3848da4b8e24a8e6459e652966488a311d253ccb323d3f2d1739490e506468d81d53eb928cb32a66240a262acb92cc8728ca946c6ba18245572d48e1ad916e8aa4e46c7347cb7205310e75593e6e9524096f2d92a1a16f4d1dc245564196e399028b2c44f6528da3e98a461565b9ae5a9f09f91a5ab6c3612df))))
(b 188
(b 106
(k 0x3ac255ea66a5abf2f5032a4559228183d896d95f9531b374a0a066997a79bc4535b24797e929c685a062052542e8301)
(b 102
(k 0x2d8d6ab4343bac48b065929867cb7cf348c8d902619e624d0d1ec5f3ac7746c49a0d7ed9103749138d9e279a9a86a86919d6d3)
(b 104
(k 0x3e543204e92fcb91098d9f2df0618da068fa2686b4ca1af424e86749ba4a8afc4d4308b2ab4636d9)
(k 0x628ead92546c92b2641ad3e408ea95669be6891e24a95194f106b4fa3d7aa334c24e864aa368191b4dcc557d413e586719d29193221a9539c9110975923433ccf122684be57ab10d37aa4649846dea40d34f911ba6ba52362880a048b1dc651f29534ce766891a630146cb112373c3474a023bb15b214375c04a1be4e742d7aa5))))
(b 184
(k 0x96abd7e7cadce948cc30c35895674844b0ce938d5248966579940afa1afd6e73a362cdd27ccdc518ea91a1a619662368ac95096f8f538cc327da61029f3acc36685bbd50346ccb1ad5e950f11458675a26489f2718f557a94a1952628c28c9d608b89953252cdbe28641a059a2acf146c67464cb2a55edd)
(b 168
(k 0x10d27e86a272d4f494a1a53c2f51ec4b2671c4e5a98bc51522a8ca6ef909fc665a8aba42be6226eaf38cbd86ab67b8519f2bd364cd3162616733365312f62a2bd131c674cdd2b2f6330129e45a2a9ea026e857b76631b)
(b 160
(k 0x4a5154dc3de269bba494a268ca6ef906f8f67ba83134ce7a8ca2a85a6e141a2cfcf74a50b14d6f9267599a69c253712b7ba6ea0c55161199fadde725147629ee30f2951e3217b4151d153de5612b3b1ee5e99b41898a09f29da9b199bc041a75f4f54b0b955952d9314cdb38c534d0d4c54a4d54d434f34f53f4566f1b)
(b 152
(k 0x3dca9a394a2966e66c8c3468e529ee69a4625afd374a548db250e6f1b18a3a9a6529b291935295152e66f13)
(b 140
(k 0x14351d3f4ad634049bbe54f2bceb2667c9d69f852d35152a54f6c919404cb57c6c166bd459159ba1a968b72f5013e69e8d9154d47b07cacec292cb48f4f67f13)
(k 0x4061b471ce50c4b52654b9c81a38a539cb123c9528cbf9bc2c27f3527a5498a79c9481a38bf4cd3fa1a5a86a6e283354dd2380c4c50e9a4a93542c85cc66e68a1a31501454a921c589570d344bf02fe1b6d2c9a25595e95a3c6c2bd4a4a9f213d8aa1b474dcf90ab78cb42559a9bc0626e3))))))))
(b 140
(b 106
(b 167
(k 0x2c4b319c5f2548c8c2569863992a8f12e17c67478de55812ce28f408e625d2a2792d3b84f1ec731dc6f58823a961b3dcbd2cd150bc950ee37ac5164912acd12d21dfe4a8ff5893a0e2ff2551e04592def17454f941d66e311e409e245a0644952a3)
(k 0x5b91e35c641ddf247d6e59847a5d2a54a0e04d458f649589d42dcb1798d609f0d519173cc81055168c2ff08eb31fe969ee3dd66e328c5052d0d54d3dcee25b4d3c44667e8b9bea0c54f72551b2f878bdcf941c37e2e7cc551b2c45c60e78a364fcb7b188badd2957df32d2392516ab06b73a9a589e29294613ab739d4d09d5ba367894d58924cd254a33d878c5d1b4b5e6cb))
(b 162
(k 0xb33349337c2cd5f52e7a849e64589522c6b96a7d1b11564abe62a8644a368992d45d135e86b49427e8bb6c55313cd4b44c1464712c6bb69172d7faac558711dc38a7cb15e90654c9c0d7174556e125172cd034557a8da6e28cb366855a3cb12cc5ea2ca362c042ad327f844ba46b254b123d6e0f689405371d56661844e2ab36680beb756a24991c49f1014b916b32c57b19)
(b 178
(k 0x2c58a4a9bec928c629321e4df3091e37dfe2332b2053a3a86fcec9d45d12b70ad2756e4f9325891613535a7c5f21a891e546bd12d5e92a24b156facc4aa022c96673a36cd)
(b 154
(k 0xa6c645b47d0922d0b11958aa437d6296c6d0d1192756e459928695259986f1028f1944addfe6195230db2599462570949ca342d7b01)
(k 0xed5e9566184fa8cbd2ad0b26461adce92551f4494a2368fa559a0e9668da24af495364c323c459beb3294e2548c308961946ff52d2d464f7254a52a4b31166192e4a93e5194a54966df1be61a028d92a5296654b6447d1b4ab350343078b35466496e0d6b123c9528c51af47109551b3656102b1254bd6196646cb3335db33)))))
(b 141
(b 116
(b 87
(k 0x77314f51eb2f3ed0316684a2a64a1697adc9f0c9246c69ea8691a167aa062cd41274c97d81662ed11acb193b9c094ca24a7e16eab5793a6492d08a924ef091ac35b249d48c1cb1a2e9390915e9fc5ce640c9969824eab68ab4a527d9217d1945566f9)
(k 0x56842496ad3b966f9064ab4872d8c93d9f64e94686adc6b16e494f90bcb6274d6698e615a1a9f0731278a84fca4eb8491759a065b9e81fc24731dcf6b127ea6a12649f62c4c93ed093d96616e5f3242dcbe9713cb31cc9f0b3989dc25c8e398b34fa0e3b96c164ca4e9923b9ec519ae5a2635d1173d93e81cb481a5664c9e1ae7))
(b 110
(k 0x8aa7ce743413d8db2d927a9b2719f67c90627d625b0e35899208f1950d6e859ea1177ba5ed99f84556ecd8d9f68b)
(b 104
(k 0x64b9cde868e6ad28c8327cb103bb25f228dce5c93e10956b64b946d622371519240d2ccb2c4ff5b96c489725b8d152d1b409a63e4a9244832dc77649ac1260e57a365496e42d1b3d4e33ecb19625ba967d8658d9f317689a624ee748c46cd62ca4481122a596e81a368fbe5928b)
(k 0xc94fb2cb116c54824b0c5b2e5627cc9d0d0cb8d96e05b61d3562869cefb14d5883dac46b152d122cf92bccd4364e5b8c31064fb4c2a592cb4363695))))
(b 136
(b 155
(k 0x35cf54d434c5117b6916258f67f93f250b12cd225bd564a92d514bd25429aff55c353740e4f0716259abe93869aa4b31ed96869161466b0c540966649a65b14d86a2d571b15942457ca53128cd610cbd32ca32a503969272ccbd628a5accab2f68301)
(b 120
(k 0xc58d906688e29fac49f11b50cd11c6751ad624fa5507097255123695e459468393ebd)
(b 204
(k 0x535d244aa47739d0125c7123cbd1ce09a45c5ce7548da5e8ee4facc32dd2479012fca93a4409a31b17d56a32c45f85fc6d31345569f8e741d7a46d4339c774c48759abc145665585e4099a578749466205b69aa4bd27ccd2bd0e127899d2a92ccea153272f4e919654c6da217e8da029397a649642cd62752bc4557e5496664aae1a95)
(k 0x17ecb1ac7324471294652249d23c86a0e74916bd11759a7e10eb34fc5592b274c60214b98c34b3839ce2cc2f2c4cb12cd121c28e024597eab8d8bf2cc8b45ce71564aa1cbd0ab2564e7397ad1093ac5ea8397a4885fc547724c9555c36c6af))))
(b 144
(k 0x16ee930c41b4c9d2bc54926192f944d433d49f6996e579f6952563ec45dd243b450d4054b7b9dab19f212d35caced3e54b6288b828e2e8f17e8b968d612d80a3cf72c46b7d92ab749d5e69aaccd1f281a1a5882c5da5b629ee4a99a8093a41c41c851ed1eb71b4b111747caaa18da7c85b91e0e8b17e2ad2541d6e12d2fadcb180bec95579d2b3)
(k 0x16264cad473e4b723cc3117335965b9867aa54af1177bac640462c9d1f424894fdf2224f557aac4b54697a4e61a6612374cacf9809e63261a246589225592ae94cc2c5f32784a162c4278e2809622daab404b19f8d6f913f4055a952124054549d3f8c98a1167114c6b09392c925f32c9523e5aa304db192a44abe2ebd))))))⟩,
⟨(b 213
(b 53
(b 175
(k 0x729ce59a6ac52ec5e86198b4f579925f896c2cc518a96b951559a6c4069e479925998a8b8969aac44057a6399a93a6a7a84be02bd57517729766297ea30a36698e6282752da7b94bf5e9923bccd4b5352ece759a7c0ed47abc712f5ba64a5a25a66c5c9d25abf508df63856d1e6399b4f0af3599b177285da5e5b2b65dafc8aa6a96a5e7f09f8ab3566b5)
(b 179
(k 0x1365a99b4309f2d567552dc2edbe5a93e72a864d8729bc9f2d67a16ae9324bfaac1c648b327cb54ca665fa7a3955fa182196a9f15c6f2eca3aa85aba56f1316a5996272a665f9762bae52fd2d2ed3f1f)
(b 195
(k 0x2d447d3946d6144d3a3d49f47d66fd23ce92fd174a4b09d65544ceaa1cb174cd6b61899c27497f0109bc5d6a949de3f98ab489ba57170a1374b35ac4e5af1)
(k 0x16a88a16729e239652bc98a16a83b14b13acbf26e42ed28c9f5753d2263dd613acf541c44e665fd542c62e5da1ef19c8bb3acf5076b65625d9eef194af22bced136769ca7886b1d47f37ce53996ab12dcbf0431ceaa7b96abb9ec04738315caed3850147cf14d8fe33438e26bc850b34771fde2ed2fd6a4f9552dc5bad4e527cc547cf151817aaaa66031313d4f96b074ad7947c11ee35a93651bc5772d))))
(b 73
(b 97
(k 0xb3839d65a58abafd15583932899470139c44d665d97e64859bbe3e70c54275ae5098e58855602bd455ca7d82c65f552ecdf25a6fc5535599c70d)
(b 107
(k 0xf14550d21a9aa2a71a830b3dc2f507769554d61a629eee50bb1cd554560e2f4d72e4c9264b78981cdb23faccbd789c2272aedf5175561b01)
(k 0x1daaf2dcb34043de0286a5abb45415e675f97a1727550a4c7f07d5e872abc9531c3a4ea25a1abd298bf2dcc70f58a9e288a1abd2f90d4d47aa3e86c549a9770147a8c0968b8e64ea8d7a3144930c8118a731b4cd19c61a755e7484eb957264836bb463334226868f4ed808ce3166a732ed669b)))
(b 63
(b 179
(k 0x1dd92b521a64a9c672ec9328c242b541eaaa19ea25a7a1cb218f8286b559954b72fc9328e1a5724280a1672a3e0eeb32fc5f2ec8f7a8a72fd1786a8274d844fce589a8693a3e17e59a9dea868a13850d50d3328672c7d6b49107729b2aa97e64a7a7084950c6496699574bf898ef394c72863e31cc92fcef1ca4aabe77ace1a9f)
(k 0x48493af27e872c1e42949e244d115057952441d8ab09d6bcc84f15abb4f527d3d088b325f94755398fd554e13ad6d5855d3c44b5c5622f872a0e9bac4eb5e44de82a72fc324b56c99a5e97ef176c04979da948e58782f5caf53b4b1574e390859b144b062accee35872bb51eae97eb505e9ccbb298d6ae8fd395629f9c858ca42aab15997e51cbe0214e76afcc72e4bb45ce52c64f0d))
(b 175
(k 0xc2b953735d6f072cbd7a80a6b4b43c7297a9acb45e9769484fb9cbb2c4da8a839a6ca76696a23ced454feb30bda59f663a4e5881aec67f3356ac913749d4b809f6768c2b94df3153538e72051d2e030749d351427298ee327e5a1cb012f52743d2d4d62b170af839ba5096653857c9d214e5c64d4ed43d01484a35e8ef24e2abf)
(b 179
(k 0x28cb74f49f0bd6c96622f632cdcb4309fa196e9e9ce5197ea0859a9c9f23cbf28e93070995997e51872a54dd2f4e9a196342ce937d6f131355993e5d9465f96f1f)
(b 195
(k 0xe519a3147f29cb55991364946719d2fd4a417b17a1a6e94a4e7589f25a5397a19a995a8ae5bd86270126e22f4108f8bad602939de1b6a344c9b46d1f09ba26db47ad65af1)
(k 0x7296b6d5853918a5aa567596f214a53d02ce170776946709d62ed3e8f8fd22e3fbb51f5a8bd05db8cd9478ae3fad4b326de32d3d4616220f74796a4faedea589c24a4a315d410caa7d623996b3d2fb79838bb4e4ed59c176b52f4b1b0a64a31da5dade264b49b2bc7f08f6c8964dac4bf08f5796a6697a33aec4d9765aa8de301)))))))
(b 73
(b 223
(b 179
(k 0xa4992599d25dad25f86fa6cbb39653074d43a57a5c93e729923dce537c571fd665fc4c5c97a6198e4396e5f84dbdd551fd66f5)
(k 0x9baad6caa84da4d5d7ea8272835d8c9f26ce50e55eac53788cd44e53e162e523d4126cbb24cef334bf88a7aed3dc086b3769725f8c54996e07588af4c531cb7518f71d4fd47ceb5dcb45f93e4d8a12f4b327c9b5d9115745ed04f74f52909d31aecc526d622aabd3a4c745c8f2fd5d2c54701))
(b 233
(b 195
(k 0xb4c4c5a53fb0a823d4d93aeaa9ea3f11314365d670a26fd1556da82b49c26285ed55694dd4189a7a71c0444ed28fc54162db3949b23ce3a782c6aadb3f4e399a2b0d)
(b 179
(k 0x49d01395291015893ea19365d90e9e8b372c4ca1a82aa97e5bbd4505ca6fc7c2ce92948d9396670d)
(k 0x51d543949f324bfaa9fa44cf194a7aed3d418af150ec29ba0eb4976c29133b67259682bc871abaa0ac4bf21c9b07535aee7a2c41db2f89a17390bb89a4e71a37410a32ec9b4e9665fc46ab010e5978fb396529e9da4ac8f4f4728b17d95b76ca4af9da7aa160d6bb2c5ca4a4e737d1f39a7866a5413f65beb6cc53ec16355be9cee59989cbb45899a8f936afa6755594615625dca5670d)))
(b 167
(k 0x2725f8e6ed0b31d4db23ce65497e2da2a35a7c6321c1e32d3dd662aa7318d7262a6c50e82bc96e83a5a2849b27eaa11e4f9ac5990c7386aec6297e21acd3dd7618e8f2856e2cb0d5e4bb36cf110d729d26da23555ea8c2829ab66b6719de5e9ee5a53945d1357444d8ab4cd51145439626959c27a9c741b09414d45b1cc7f3de7a0d99a9cb1349d1b226838fe71d04729d66cc46aab1)
(b 195
(k 0x13f1323e7a85ea7e2674bf4e5272a1ac27aa7a70a3f151ca26543396c24996e8f8f5bca5a17af55043d562b3324bf27eab111276c9da6d8db96a36f10e55092a9998e6d8b92bd36599618a8287633a93f494a5116157d1114e4eb793965b0d)
(b 175
(k 0x11eaf2f4b917a67164c716695abaa4a5e94a2a93849afcbb38d2996a6651c2c4a9668a946f50b5cb52f49e9288a7a57652284b33155515baea8e728ab945c99a6397e4bd332ed1736cbf5e8395da4dd54bb4545262a5e99a5dcb5669f)
(k 0x51d540ea7293f11aa9e250d0b39652ed4f441d5e5e972709d62c84d947553b4bb85889bddca2645e93276af3073851347d3f2d10b5f93e9e82f6670b3953d899c23963e292e51d4b30b39ec7c872ddeb15))))))
(b 63
(b 223
(b 179
(k 0x14b0e5b582e4d6e52d62e286df7497f0717e5c851a65435e96e17ac93a56a729552653750ca721c5393e5891e3f90e5ad7cb759c4c5a97a5c97629d7e26ea711c952ed665bbd45893e5385baf49529d9228cb729cb5334bb2e5d319)
(k 0xb38c94d5d17aaaa728ca2e14e72e544b595630148442d669ea4e273172fd695f5553f4a722e85d06022d46b23cb12fc5994e4f97f553c449ceb5a97e499e258a3f4188853b94932c4bf31443af26296e959d68fad642ed))
(b 179
(k 0x1265ace55d3851f2e290976a09db3d2e229c9f599d25d9468885abf4bb5c57e2ee83550e5b3a865b827d675f2d5434e4b7899461de9f3963e2d6b32dd332fca37ad2477a7aaaa8658d27649553947f24cb529e670d)
(k 0x59511505394f40d95a93f55888f194a928fa7a72827d7e7296b554f642ed0b57e89eafc16af147d04b376a5210f395189495d6104fd95db3d444fd057a0a72b89fb55315630112976a1e3d4e52d6422d46296aed31ca339e7217a5ddd4fd29cdb0e3729b6afa1e6cac457dc65ed54e79982559add2c4a764887d551f1db2920f2114f58aab330e65a9b6b59766f9cf3905aaed7a94ab67ecdd670d)))
(b 147
(k 0x1365ec441ef614d94715314bb0a396b529a86ac8f83cb51b49d5b5d84b6e29faccc945d3528d3719)
(b 195
(k 0x2f31147c267113f52dbec4d2b384f54549693e8aca48884ce228ad0d1fb488ad0d1f4dd6a5b89b3b58a0b7315db1347e5b612fa948a1ad51f44e5a9fa16f10b34d82cdba8b254a10965aa3c9b5d93e575172849b16e5eba54629e9ca3c571fd4b4851b45cfb58a2b19)
(b 179
(k 0x1765aa1c072c4a327c4393e42e265b9ca70859a1cbf7aca49fa6ea1a5a9e8f72d63f610b94f8aeacab32e5363f9624796e5a94719)
(b 155
(k 0x1391ad2d4452111396a72b5133556269ea3e759e21112196b073ac26c8fa79ca4fc4d0b47e5a2ab1341cbf47e437d)
(k 0x62a7a94a6c3de7221e525891eaa846d633953fb8e544e51e64df4e98caed112cabe84fe2eaadc55d8c97e7ea2250cb12fcb72ee52a30b75098a579865f9195c4fd3ad7a7888727ca344d612d48f5e52b3ad1f08f5aaca94bc45e9924093a17c9d508871ec3e5b69fa2d66394b547c65772d)))))))),
(b 186
(b 136
(b 110
(b 67
(k 0xe951a9475194f54fc3e93e8d8f627d2a57a27470ca4aac6ae8a7c6d2f2560a30713415d3372ba8e96a86a3682873c150d4dc953ae6a2559613e75535294dca725c9125444d4a4f92acd20a4a8fa658caa380d5c2d5d24fa3680996c9)
(k 0x12f46ce951ca3aaebba5e55dd225d7ea515722a5e74b24979d213f3f3a4a54a8a728c9f254a546c7d2be8e4fc814bca50a5a7c6c52ba4295e2a0a566e1030508b33c812b8f6081559d6c147ce74fa1a750316ba0a5f90274a941d626758a286a3e52a56ae3a49525c8f32d927f))
(b 104
(b 124
(k 0x2363a51b2bcc662ad4bb)
(b 188
(k 0x74b340c6af5a916bf3c4d32b49f39c3a54689902c514a4aaec3c5e6329d24a8c25f87fb84875198a0a370a1caf202aba7c952fcfe13f01474955051b2fcf114f8da8678abc5292a8e878bfd7951b84c6c1)
(k 0x78cbd4b060a8d4ae935d3f08da7d7e749961c4a52bd822051b3a58b472ec5292a5f9765798a404752fc950e98e92aa3b04af3f880a8c8532ca390a89ad49509f8291b5792a263054ed0d53dc258d3532d1d928e989b04c757)))
(k 0x2fcc30196124ec9d3749582af16a4e98630d4a10ac11fc6532c4d0c134cf132d579b88db04a7939c48157c1426eb55193ae932493813e3d8e327668aaa75f92674946659924150946c4ca6e93a8ee921ac95a9769508d92a995f9d26290a489465d83bba4952ed2534cc35293ad7)))
(b 124
(k 0x12ae95a830cff1b4bc849320cd789c5091fd2a8dba4c7275625d91b23a6996a3fa5a84a36e92fcc70953fd62459a618d6a8ec9cbb55b844f95e699967a9865297606356bd40ff7ccbcfa9f254cb25cbb47d6646cf5264fb1fd56df)
(b 120
(k 0x55976e1314749c25d99e5fa94eb3ec194cd214df939f6af01cd2acf35d627394e5f853b042549f2dac4af2fc282cd184a7c985295e53e4d7e4a8e93fe7727709a6630752bd666294a6b9d24a95660827c75195832733ca53d4951d25783aaad3e49d4a929d6b1709a67f)
(k 0x33c4fd1b2ac7d214a52ec954cdc259bd4d71573c4b1266261620e259cdc932d626a52ac99629966698e5f9a620a60a4e488ea40a8e679269509538932ab274bf10ac7295c2e9))))
(b 193
(b 74
(b 106
(b 140
(k 0x70aac1f29f6098e7d464d51fe8c9aa8d9b28f0e1819f239cc98da4a7fb2c29f1b30e6ea39f2819ab0503fb3e36252c12ecb528dc26399628daa1ff655ec536128cd3df327)
(k 0xab055b3485709763ebec305c273b0ca5156659a6c9092afe85aae94cde0a55a8e060c957f0542cab10b6099aa19d681b864e64842e9f373d5031256086194e49cd5295fa064e993278db643d48fa5a8e34df69baae5591b4647b34c9365886aaccb3accf9384d3accb2ac8524e0ad5))
(b 136
(k 0x9930c9527cd332cd711b30d4abb324254e14c9924f922529aa4ead4a19feab9ba74a360bb48d8cc52fd5346e4e384b52fcc518a9f1bebb82aac50d5781aa6a39aeb1a7e6e9aa3ac9ba7f43859d22af43325378d875cbcd54fc4f8aa52a16bf89f6aa3674cde0ab3)
(k 0x3a4c5304eb2e9325a98edd354c33d44e9eabb13a7a9d26187493e819ea7db35566ab84112ab2ccd36a8bb374eb34ce930dae7fa9408b6f9a6b34f8939c2ab3748f34ccb5d9265f83eb749d18f4b40cab04ab7d8e528ff271264cb2d6ac9)))
(b 106
(b 140
(k 0x29acd1e938fa4b93ecf1272dc7d23d563556682a06a332c9307cbfd56449921dacf0f38da0284adcf947966b524a86a127fa064951b415c2415037c9097389d9f49d204f94951d40d4132c7fc1602c1)
(k 0x30cfb3045b846cbf93b65036096a6591e529f4d501964e7d40cc3608b56a94a8932404762b54cd5183fdc2cd08da3d8ad53c5033256a53d0349d051c232b651f1d582ab0fb5191f0829f56e40a3652aae1a8a333ccb3751c67b25b216a67a0a7710d23d0551addaab3))
(b 112
(b 170
(k 0x1bb252d4e133458ccf6ebfd0325e6aa7e4f9c28f82d6d29f169759feb9b068fc9460b84d7aba06d902aacc7d254cb304e958db247daa7d85194ecf314933e428d1eb56e8a0b3d334346ed3cf346daf37)
(k 0x3eb84c1244a5224d512a7db2c8f324608c12d522518d57caac47d0b0e940cdc81a1648a3e8da7db27d9ea3d992b308f9b94e499826599228f0b464cb2d666b1a362c685a3674cdcd947c99a8e85a6e9da3eff4887f9669f384296c16cc94c932dd60ff9fa5f094cd2146d4b4dd1d32df2dd157819ba6c9aa15781a3eeb3a4d542d434f8294a362d1cd546c957a899c04e93d54346d1f58c2671d81be66ed7))
(b 110
(k 0x1012d5033d4c33a430d3e6b90b47d0311947d0b4f94e9b91e9294aff6eb3cd509760a926294a14b0346cf135482a17413cd5d3a66e202a30bbbae0a85b3ccb46cc53064a116c5205ea12b0b1855747d1b13f85aae8fa368140c40cea4a9ae3e94a8d9baeb25e4a894a4aeb304a547495ab9d28d8aa1ddaa46c8b34c4598325254e93ce6f054fb64103679ce869647d34d3e6a92a749964792ec9)
(k 0x61a7db2529a66ba9cd53246c9ba7086ea063e9d6a735433db27ab5d4a22499244cb64ad44153e4897e27d866a843a0ab527c8112743a3630941828fa48b05b21fe82a4a8db64f53e50324a4f9d2dd30c5a98269a5686b558a0cb7c8c6b531592ab)))))
(b 112
(b 140
(b 178
(b 195
(k 0x2f284cbd254ece73a46796a58b2501133bf88cdfdd264abb830e962a4a97d0422d376285755eb1162b524e325c5fe51a5af1)
(k 0x1915267697b9c4bedaa8a8e85a32c185259f194b5254055d9ddf42bb2f96a4258a0359058ad48b40632a2aba574f9404e996dc46491e55966ae957859d22e2f732c8f1ef5d80a4a3a4f72c4b5314dfa89014b55149549093b899f5d8cc7453a02499821e28f3a5015aaba4655d4056341))
(k 0x5066e8dc75253ac4b6567da366c9412be3f0916a579d68087595eb524c95a6659aa64cd6375ac5f7190a6aad5d4045949426ab5628f68f12b7cba6121629129c9f3acb524c1adce4797b51c7b22d6249abe32ff0b1cb5fe9ba3e959c229aff524e1505d70b))
(b 132
(k 0x58c24cb2bc15ec3244cb8c982fb23203db0ccb1931537588fb0544c13b1947e0a309f2408f32755d2fd0950626d711f489f2829c2314d98993e6480926947b14b11bc9f21cf310e8b57aac47e0a3093e4e87ba8e26489f2232cb10b3c6968091ea303719c553dcf66788e37ac55eb3)
(b 124
(k 0x3a4fb46cb3)
(b 164
(k 0xff044abe169da6e81a5e99a42758b14ce3a9288ec960a10e558fa4792aa332c0f69d5dd223094675ac632e1204b3)
(k 0x82ba4282b382996979d2d937d0b11d89a3e949ea85a8675a4240b5c23e0609f75a26b338503414e910375a267ab5ceb471d2102d92c48f304cb328ea6f885a262270b47caad940c7559847a64a32cc23ca774a0aa09e65f889a9d6675275af3703e66f03415433a47b9d28c8aa8f9eb136b8489d6f570875c2d0558c598b32fd251669f1beda2cc5fa094151d1f35eae49c4db295)))))
(b 124
(k 0xe774bfcdf574cb34d669f2649d25cbf0679d265a65ba698dd4a8812551b2fcd531556b524c375037b87b2bc8133c6f27c932751f8c9193558a69859b75feb1)
(b 106
(k 0x10580c9ce746cfb2cc40867994c1599c222a8e2ac75a0243902c124cf193b64349965a828cd2c53dd5667847d9ef746ce71d56649b543a91e329aa5893a157013fd033e49d608102f951aac51a3cb32064ea3659ac48b6285591ee1114d546ccb0e17fa0278a3e8dac586dd)
(b 110
(k 0x27cda4eb74d507fc2d193a49f40cf96e9aa753d40e97f9029f2c48b6e9eac50789ed4612aeb29c91204f53a98a55ce744d1b3c4e921689b7440a26d5438a1c14553a51b44c65a554702d60a26d53fc44cb2dd0e7415534a6ae6e90221c2332dd66a9d53ed9)
(k 0x25419e9d7098ab1224829aa0694093244d1d265c28da4a4a83550f1346d431f47fc153ec12fdb234c205828db64146816cb74304a334d024ca36d530d8aab)))))))⟩⟩,
⟨⟨(b 112
(b 141
(b 79
(k 0x3ec096b8c047532cc78b8751564a652452f0dd53ae26b848af4c79f89131df632d2545cf52463697a7403cea7da361fe028f006f719a83ef23e95a489715343ec9335645411fc2442dba659ee4aa1247507424475a284a3f5d52df6475255853542432e9e84d34fd8da0447a360f2ad2bccb244bd7d9ae6392b19)
(b 97
(k 0x1f6491dc22f259aa12899ce518a3478929dc3ba26b324c3ca3e3a4b17a7f8c73fd17424992e4ca7d8449a51e1fc511549125c244ea3fc55191e5665b0b63f8da51a126189fbb4dd52d154251b03d48bed3a6b)
(k 0x3d46b4d47542d6d32d1915a358ea48846ddb792b54913fbcacc8f258ad8cc7423cb6a2859a26bca3a9a9dc7f139961dccb25d71283352b47e1baad1fca38c8a6d05034ed0b44d1928c2dc94122778ba264ba3735b0c0445509558d69aa36374a7057995bb3f2ac9508bc94971b0a0de54925a32fb8e86ebb56d4640fe1655a928c92d1693)))
(b 181
(b 207
(k 0x74a0cbd2548d92a2bd09254e98b89593a791ac9551c51e36958f6af3fdf6e113f4257a328fa44847abe367c87927418cfeaf7db547cae23acaf244f93fca70358dcfe53a04c6739163e4af134eb3249d2ccc72444e94e3595e813db749b9ba57a9ea397a6a9d2d7)
(b 200
(b 183
(k 0x1fc7b22c3f84f9fca3244d6478489fcf6b483fa4c8b1bc4f5a4c335c473516c4984e964d5359222d8833d8dc09126b74f2539165e8b6ad01b9f69d24cd613a79254b331cd73d8b6cb13a7496613ab32bcfb2f6fe6b8518d68ba749363901384376272539ed2539714ecaf16d1728d1e4b)
(k 0xaf70a822b28c166e1579ae61cd44995a379494d4c35c496096af30ca3aea2c0b75d9583dd55ce459295195e1ec4ea8c8b16c6b1fc952bee301276aeae2a087d8dcd64a81b9ec8b1ac6586e6f2c6b0ae263579716195f42d3b30daef3))
(k 0x9d7da44af0912bc9a116af59b74950b36ea06d70f38d92a6b97a4cd4752d1b7a899af54774837b1cab1c2e918d4b29c958b8579fc914bca30655791e61946d53fdf6d12564aaba7c9aa519aea0858e42b8d1d2f505e715)))
(b 161
(b 183
(k 0x7f3c91e7b29d2f40414d7dde4960fe4d2bc95644f65389c971ac32cf6258fc226dd9f9664a9061f8d6f107fa0ad20fe7b5351765a1a598464595a3ec45ed2a6af33f46c8f505152ccb4aa286b8c966f)
(k 0x6f46c2927b9a99656ae2a0a4a4ac5d3d44d21454a6a2a11a6a257495c4c328c9690a2c45e520dead8aa4a8d8599464ac5d2b46cc39ac0438de21664a9f6e39aa368a8bca8c4aef2139ec8b12b719be9b0d))
(b 166
(k 0x3251714757a2ee130c4896699a0257a6a5198686a2e1132b50517405f6e33b41ee7a39d4d4d61a948ab1da37c04f924483a09e61d657c04f922c911ec808de3da04fe2567b1023d9164b1e69f1e54e08bbe49b3f3ed0d11745a2a86bb52615e552449d13f9aa2a90a0d0d0a325a424fa9c45e6a94a42fb13580a4294a2a8691613f1747d15a6bb4d6dd)
(k 0x435173247531d3318e489670b3e4d504916cf9598d2929e6d73ec2bc951ae2e244af3cd1d42ca71226b04b80956858d6ed6e9f6116ab293091223595e8ebec489f247a167dbb5aa0ff031bc8b24c7ca0e85a064b355af41)))))
(b 124
(b 131
(k 0x49cd52dc348b1ec9f32c993fce319612a3639855c34b638927719ac1ec73659e6568d5458da246d52b4b6718731e49f24cab14d8ca465b86a543ae3671b0c8993e0ea959394d4fe322067565831e1a5b1246d48ce345d136ac741d29b9c5aa103afa564e5ea665384d8d966f9)
(b 166
(k 0x3a4dd09ac054d3ed0763a5e749ac212e1938b36e972c3056e6ac78b8feed2ace3099c64ab6ea120feab20ca7938a7424733b602f9)
(b 161
(k 0x1135350d3ed1b0a698dc2919c646e1a7d9ac48e4e8d99614d708dc7532cd6344d5465353d889c0d3345d1b4d43aa57238088db45234ad3358d1738e1a9508696c4a5ab018da067db0c3adaab1a262ac7b3442b1acfe24e6892c899a2ad0eacb47cfb9485b0dd9a9f66b4362e0752bdc51707568a46cb0d53d9570da683aa0291cd4d549d21435c71d)
(k 0x1a3274acf91354a9c67cc051d10d7d9a2638e204d68b1c1bb747f1c4d631c793743a9aafb104838e8d13ed8622c6b0dc93b0c7f3e43a9f2a6b754f193b497a3a0d7018b92f45d2747480be63286876b1c792cc465329ba4e55be5babd))))
(b 130
(b 116
(b 132
(k 0x3d9fd0d13a6b4544d50b75a4a8ba428aa3a297098695c0f73f2692a86a3a9307b8e95aa29e6808d60d671425ce76d0449ce20972bc5df689885afce93ec4368e8ec5d2af70ab1262e979d20aeb1c5c9d1ccc3434e20e7274a91e79845e1b2b3e56351cf38492b3aca348c694a4f724cad04b8b9ee9495b1d30e7e1247308ebae2e49e1a3c95cad0ad4a63a8f3cdf719)
(b 147
(k 0x2470147448e12a2a7f1951d334d52107540613272ad0b099c3646a08b1c353f49c6f504938ca42f5056cb33f7ca564bcf931ec67495e9990148d411ed4d5b4938f6df436121226b22c24946359ed4e22cff28c45a1aa3a3a99a9e9fc64f713fc8b7caf388406463d1cc1ccde2b9d52b17)
(k 0x116934665286bd412e023d87aab64a8a9d60af295346b515198493a27e25c047b13580a3af7095be543939f69fbac388fb52c4fcea71808b2494f94bcf645ab62edf3c4e9)))
(b 120
(k 0x2c653bd4d737d3f354c7044d3dee6f95e52c6cff08dc354e56a8239c6315dbe14e2023dc25128fb9c7f1f5fe5786117e91a54506de892bc9d1c4ff39def2723a719128d95e7b9aafb)
(b 122
(k 0xff123539ea11d7ba9dc64e9af2737c2a24d46dee51a4604d1c5eee32ad5e7f81cea2f76f9f317009717a6a8691b8dee07b9ac5d011cc8f425be7fbec1573f26a367d875cad1d24c434de278c64b9161e71b4991eaf3e4fb8c84e8f26f07158e2e93a3e08bb8c5df6af48deed5)
(k 0xa724cfb3a4405ce8bbfc9d0535f67b579d28087b1cc753a4fb22d2af735c0f793a549d35c9392a80b7ce97a880956df3dce97d9feb9))))
(b 142
(b 120
(k 0x49caf46cb32740b6895398e6e9671924e38a129f92a8d966df18e48caf43533938ea6aa5e71a069f9666ebdc246ad39d032153f1f4839396612c9f20dbaff)
(k 0xf67d956af24c246f532d5eb3464e93fc46dbe7ba6669893abc255a63e5fe8dc0cdf1a65792a86a37075593a13f4aa4d4d50d0d3dcff15631a1a4894d7fabdf659818d264ac75d2b93748393e1c4fb275173dca7359ba528d327c793dce38e9fe0e2f748c9f518f549d1728c85065a769a3abec1ee32dd077399eee35788bc54ab094a7e028e8f649bec50ce649b8dbec7))
(k 0x1f4eabd40cfb4349132d010757c98e65a36dd0ea1177914d69a13559595249834d8f2b24d1d1ae3e4acbf2f49386b54405c65f848cdd035e9a65c9861174895647875599e686af51b464c76e996f1))))),
(b 181
(b 136
(b 144
(k 0x2d54533caf041a1daeae996a5942b73241956e11396dc53750a0a93a52bb)
(b 137
(k 0x1a8e6a2acc0bea345c836ba0ab76149b08d515138b93e3fa52aa9ceb90c6acd4645e22c4a8235c951cc8b28ca194906bb)
(b 172
(k 0x1291f4af2e54b1175797261aa6dd1378bb94a308bd95135c9ca5794661b5c58d5350d13b8a6e948a31ccb14dd2932f1a06a5cd2c73b5cdd2c506b303fa0ee24bd5f2ee129ba521876354d1332caf146bb0a361c9cb5b595311a2bd7641ab689dc529a082bec73751d5b4f62ea1)
(k 0x2ec39d297bacc1fd62738b6694e72851d53cda94ae44f545b2aaa94894a6cc9165b8a525b22d6224f714f5ce1132f996d7284b35190f252b332cc9284953941b576b29ce589ca5796a2d8fedd14241a1327adaa473aaa2d8142a92cd7641a9e2d96e4595e6db8a3a0a1314b7b8b9c73514fe142bb414a72ce520835092ac32bcb71714197665acd4731))))
(b 124
(k 0x1459f9769895ef10c758abea58949cce757c1c39e0e41b7cf907aabd8e4494e16ac73a48944d0682976e3)
(b 154
(k 0x24ef50a34abbc8d0f5568e67390e9d02fa62af224755b95293a6e4293a62841c1c9d618a3274bb4c4c326c8d16361a8aa0a52afa5f0756dded7)
(b 160
(k 0x51d2d1b2ccc3098dc4f94ed72e549c146b76d91a54a629f828e96b72bd271cdc673b1c41cb736d3138d0615ab72cc639ccc532e8a618af2a55b6155d32c7358859b6c5766e9dadd294c4c530d4612aad1c6ab2e4db2a45796ab730d76d7)
(b 157
(k 0x39976c344cb531c15b5dd067627e83aed4594a3ab28feaf36cb728c5ca6e4dd6e8998a14731578a10b9419465db14b731c2ad4694abe0ed706ba74bb5b8b2b1cb32964aa1e93a7e59aed5ee3)
(k 0x45aecb157972aa9bedd15e6f9ce5db0ca331c598be568b2a6cad41840cecb528d7663b5c30cb92c4af4da8a15faae65754a41c6af4df334539946234b12bcc32dc5b166a3b885147359566dd2e49d294e31716bade26cf))))))
(b 157
(b 203
(k 0x39c1ce351d2b1fd854c495851a523ac1c7f56d096b841d72d72ddb6ef4dd1d089d047f3867e4ed1d28d694a55f4b451906d783b144767e28dc63f9aef7212b89c69484adba732857183966829462527332d2d314bf1fce328e361b6ae97d5b21ccb147074de3ad9)
(b 115
(k 0x10f374e34dcd736d074c41aeaf83a1e38ca330caf35c45d5f07aca572d26215f3141d2b4fdba12b312fca956c736b92b6d841e5aaf43dc741)
(k 0x18b1b43c83cb4b54742a5b25698b1708d629b72912d6ca3a87b8c1c76941cdb96ae21716ca5a571fcb59898ab0aa218f3f4c4db94907474364af719526ba0e629b72d426caa308bb66ca3f971615ee6289b4f56d5c55d59507316521b3070dc3f82e4a9669b224c11cc366e3654fe828485053665b6438eb2a0ad2f7594c54de3ab1)))
(b 193
(b 136
(b 115
(k 0xa0dbe372b51d332cce50e54392a579660ceaf43d423146b43dce2bd177116635a1e62ca4b50598fdaeaaa1e41c8b43cb51cd4f50b8c1ad2a73936618ce5a8e645906bf0dd4a91255566a7a1e99a0a08b075e489d754f4cd42a3)
(b 147
(k 0x2ba43ae4b32bcd723a59abe5b9fc60b32aea8cc506b9d536608fabf12a5988db0cb711e87aba6baccb92fc962ccdb3047f1ad0e142b9324c30e1619fd3771)
(k 0x2cc7f30cc116f52d33b8c74e32d4bf15faca224a966648b37198643c7d254c12bd7e7316a08b61a9c952d5fa608b5304b36585ca1c7f2d5065f8952fc50966cf4acc30956199e59a0aa3ca4e745142598e62e32d60a665b97e5a8b52cd2d65aba5fd293f50b20c42d8660885b0cb365dc68a62860967710e643a84951b659d76aaa3)))
(b 142
(k 0x7dc450b46d7149ccb1767eae265a8d1d10b666aa3f4cb519f2c2941055532bd76111a79ccbb28d1d9bad4e7061a8dfa4da6e94a82738b92bcc33e4a35db1426f2a182af14f9dabe5594ab938ce65bae230555274b5315460d6b914f6e8da399c651abca52d5760e26e8823ea364492a6096650abdcf0f)
(k 0x315af55394a53246395e2bd925c9ae779865b9467397608ea6d075539c52caf6e942599cabb62c1c1865aaeca36b94a6d9c66396e64bd4555de2bc14711425865796aef6b97262992eb)))
(b 199
(b 172
(b 147
(k 0x11baca2e45cb19ca4a96693dc4c1a0b6461b7c5c5ba6f986c5)
(b 115
(k 0x1cc8b3acef2362b2d749cb8a52a19684a91c2bb5d2705c5165723a84c1a0b645095e7ab94505ba598b88d5ae74982419cac51175797e4f9fa9586ba767192a472fe82b5)
(k 0xd93f4cb35d553bce505aa85b26b8d6af9caa582be8e959ae67ece5a2c35f37c6ca2696d65510d79594341394fdaa9cc5065a9b9fab885f95c1fae2439fb5545c1c71ba09fa93d95b277a522cca149ce9324ab31ce509b2b6ca3f916d762a0cb499e7280af2945ed2732c7715456132c15f2b416c9fa1b2388fec32ddbe0b3b2ae29b20cc13958ab1)))
(b 154
(k 0x1fcb79f9af0f44cb5445273bce72ca9484ab5d2717e94c3d524a5277ea0ad9)
(k 0x3748bac64dc3ce92ac43eca88cfcc70958498e64bf51b1ba7196e649fa15f649f23fa6e8bcfce33f5c27382cae4b30957294259a2e1cf712c517b4aa45d97e95bf435d6e87a366495e60a0ae36cc4c6b9ee6f9ca1af1345d27394b2962949be73da55237ce59f837e6657c5d0915f273dc5d9ee728e667962b2858accc96fc6dc62cce542527445faf5)))
(b 211
(b 172
(k 0x18a9797685abeb785da84b131cd7959c69b8b8b64c32fd3b324d731ceb93d042b3b339ae26297133d46b0a12285953f4509d26ba4f59425772d0e34da827e946394fd5e47f26d410836e9ca6b9ce58947716290f1d)
(b 160
(k 0x1ae999b671a7e848e32ed7731637413f4729768d8959599271a6e36cbb38e4f111ca9f98a166f72c5fa4da4e6b9f22d5c71d)
(k 0x21edda0a235b0dd579f24495249d725aa224a96e6487f63cfc63b6c8e98e8da1e28e2284992fd0326832b9f94a374e33242cdba7e9c664c7464c4456dba5b99341678b88286af71a0abaa2a235b4b416ebf5daba0bea31fd42db14688bf464a6e96b8db3130c962a1e89a22939ae1af1d4b53349db22dc445465fa4e3fb64c73bdb6eb)))
(b 127
(k 0xbca0f2d615715a41f9b2719be399829b9d689b23411076fca4b2adab0841d82fd5d65a89a8c1cd36709ea838e126c7341e5213e62a6d418e9fab1046d067e6d911759c638d6d44571614737a8a30db3990f61315858988bae379565296160f45)
(k 0x3dd5b2a4db1ee38d11505474ddb28795f133f5290d996a524495e4e9de7ebac25293a3659b64e5a08939c651b64b51bab591e519ae8b8e1718e63c96aaf96c1c25741709d614259b85526c9133d45b4a4eb282c2acb1d4b536051cb656e13d5137e82edc32b4dce728d515152db0845e566bd15650ab595472d614fd26cb154431962c2ca60ec5)))))))⟩,
⟨(b 127
(b 81
(b 65
(k 0x415cf233f55954457616d196aa4a0a609fab48f7575ea10583a0ea23c45721e031d0416a283635ce75aaaaea1a7b8b65b983212820d582b9cf7306927ea164fcf7416ba80c9445e4254a82504406831742e7eb4a760fac10c45b91d14226aab9e467bae2ae96e2e2f751440ae2b70c6a8abae0e9220ee2cab9e7f1917145a3a23371505013c559475ba2e3192d88c95f715051d4956f15)
(b 182
(k 0x1ea0423cf289a065d45c16a9920d92a1a16809aa449540825b19d4e18d1e41a3412d1e468f25388e062893f52323506055b18f32f0c41540ce2a528a5a9ea8c94740c8d528464b6a764845e8683465012a828cedaa7d29e3985b9f45b304f7454b1a488ccc642458b8c54d52d507868415066ad2d55455fa65)
(b 78
(k 0x4f9f4651642af0d0dcc613e65219d23a9baa70f7325220c14a5fa9f21891a4489435ce0fa4b27c75518ec2bd6e2ba3c44c379fa2a495157e96e7b844ee34f414c348e4283)
(b 208
(k 0x23e7fa468b91e8996274c84f710b32a527aa468c9925ba273313148d4a6a8ca749ba8bc0427cca1a8ea7e94a919930502ca64818b8c2182612dcb9204ea448e24051944cd542ca1a268295e5cc5cca2171d41525485293fd1f48c2e2f75748f258e678a4264c5cab3f)
(k 0x20a8344c5160e7ba268ea1d034543762a8ebf50108d06a26448fa5b86d1d47396e819f4764ec871c49f164896081f9cc37525620b7a2c35214790b3dcb1485151699fa1a8ab54a527e7ba2af52d4ca2b)))))
(b 88
(b 63
(k 0x8e27f2327c67a1a0689954f320440c5e79902f50b258aba7b8675067e11e8a24633954818ac2c21b295066eb882fd763a91c042c63a7a9d297a068da26237454cd6344c5368b159ba4622b0b40d1727f1348c8f19)
(k 0x338da47244a721c792528199289a3627ef723cb58bbac8cabaa29ee47845d22f71e43723e7e45c9144dd2e70f216a5519c792495240850e06634dd1341cda0f33f41c6701198cbe298cf172d522dd))
(b 102
(k 0x106c92048723d13083998da409123ca265891e6a8a7c6d1f41d171e50344c6b872443c8ea409065b9225888096a5b47d5c44d921856e22ef72dceb3f0da419120da8720c8f2d4e242d0318d1f4086314522dd10107575973172dcd5a7a0e0eb333849f819227d)
(b 165
(k 0x40d3f2d41515143758b74d3d420c75a19eb3b11245882e352d3a5154fca415e2aa8a163aa0a3e9eaa30ff9698aaba2a8283ebad4e6aa441f65a829061bb3b28e2ab5)
(b 172
(k 0x195032a8da990e9415ce6e96e75146328c250cb5416765b8e2252718195e7d44c2f817ee28b16e2da3d232a90e11f2928c2da7cb520d05389e43e8ca17c8f29d0d08a328eadd304c65b814523a59ce1413cb9e0b772922f9925ba4686d8c649ce5bc4caa91)
(b 179
(k 0xa9cdccaf72368194a5182fa2c9f3296c1b6e24bd463396a48b748c9eeb886e2b8a30f73687bcdcb748dc53b2f8f5464b5908b0a9d711eaacbdd314a45766f198698c5ba7e6e8ce0b733d2d3f8ba0a12f7ba6e5bdc4244b667b1a461eee94fc489464f8ce5ab762622ca327c8345cb519e0655)
(k 0x55cca529928cc141966f0b20236a53030c9459064789f9d52228d192d47922e64a44fa1e547155294dc9109175b24e323)))))))
(b 120
(b 140
(k 0x10716281a0e4091b23cff41c8d4fd0cf707f7fa06277158dc648a90745636b19d69faba7b9ff0115281a0e13775c051a92a2b0b)
(b 172
(k 0x50f0e8d1e4236869bad6a9a067d1294ee864095e14a46454c91d4f35715e9d943204af468e33f09f146863a9aa115519d9465b99705)
(b 132
(k 0x8aaa654a46c5a771f58cf508f578fa919531b102918fa3c8aa7e81e66ec139cb747cff05)
(b 124
(k 0x8da0aeb2b411aeb8da0acb47d230a99f9ce97894cc53f48d3b2a6371911b549ce91bd4978abc8ca92348691b1ba6a062368d454cb2a65301)
(k 0x4051b0ea6691a16216a1a03052352311b1b3e88dbf5014552947c3c69e5896f0b28e7e4541fd3e80a7a65a161463fa7cc67d1c43d5164fa1619c9f3fa04406ae8a90b3c4e74060a409ee659e42171bb49969ea34cb371152de4a70a5e919ea8fa1681840d3f5d23ccb4551f011a7cfea08e291c16ae75)))))
(b 99
(b 112
(k 0x865f1bc4727c81044ee3478c98c89ad211eaf58d1396c1c0caab20d0b17c8f96bf4185063dc8127c7d3a91ea90aa368ba2381446e751b5061d4eb385050ab83abc51354fa2a23b3dd154650120c2f0dcca20a3a8845107525957133547b0d53cabcbe7f)
(k 0x415073a4f705591d16809024fc543aaa48f0f731952839aa818a918cd50a9aa8ca6aa0f013a440cda32a7cb6246653f50756b2c968da2b9fa0ae23994fd1f43cc1d3e6a81f53e40d54c613eab1b4634046540c1d4654f9aa7d3f9eec1))
(b 106
(b 112
(k 0x2447d1b48945c5c63242d6351caa8b21c22e5a53922fd06d859aa4f91e11e553c9965581e4aa3ea762f48c1c27c80a0a8da26b18ca559b817e033f4ed372331f6e82ecfc4fcfa559546d0494f956658b82fa45010d42faac9f1960e08c4742d1f2243551c44ac410cbe3286a58c540926317c67b8a3daa7f)
(k 0x1fd828da9a9f848bac2369f3fb04ad2d4cb3709f3f8329fdc2229025691636a2a5ac5c246e7ab8739fc491e46d3dd032b636c908a9631b6490246922dd156829623e91e27ccb234655696a08f45b24b16e84f9fc7b204871e583072461226311c8923d5a3c956d5))
(b 183
(b 78
(k 0x7d3a51532d05123808da39ca98d9d26aa0e5b907829034d0e97ea2a8291b3b13e83a2a27c8b388a5d3d1b4fd075491a152b7324cb3ac4f92e459c48db1ca4809d23aa8e6ea2a82820e9680b15153a60e6a96e911062ca0a8391a4f9a62450707511a0e9f609ba3a4833dd1534d196492542d3740455e7e83a2b132ae83a7d6e7f)
(b 85
(k 0xf50dc1531b3c43fc04e75ca948d0651f8b63eaf2b5224d50e13fa32859566a88a40922b727ccb)
(k 0x27c83234d31ecf532c1529f2d92e16d1a9d9064fd05454809d27391a6ada5221693aa369f16e5f204d3434fe21092bf5227391a8087b25d522025f3052334cfe3703e9553e6aa02b509f4495a548f6408894b8f12a501454f73a51a0ca890837ea7cdd234c93f8f532455e86829d291cec1ef3f62a344fd23415ce6a9942dcbe6ea469b9ee8a9a686d8c27dd2a0a32b79ee8ac4d2263)))
(k 0x1b4753a41726d2396e55923071e4a51824889f41ce73a4da710712ed164fa34d511b73842ceb8747c7da6922899aa2dccb0b78a9d27b9d4d3356521b5031d4b73a47d53d138baa4749c28093e1e5016089f3ac8144d6e7f)))))),
(b 116
(b 167
(b 134
(k 0x1da89a3d27082d5dc67aa4e9ac95030a1d44e296a464a828b65133d4a912dbcc0cea4b56f1722e7a98675a4689a0e4656f090b78ba326c895266069aa1683896adcd910bbe9ef035a51636646b30b328c628387521471588a52cceb2c8ee1c6b328c75375095488f2cc5918489a16819134162e655b90b49c3dce64b56f1741ceb40cdb4f)
(b 144
(k 0x2dc488ea6ca263ba8c0a37364a266ca5438b0c990d944cae254a92de5a2dd1748e82ed14189a4659881acd2d8cbe43a9624581b56f7d5992a3ba2e0ae751b41e9c4b37f84ad1d411dce6af)
(k 0x3ac75a26959323aa8c3adfe85a2e16e45cb626ed4141c552c30b4c265a98a524b481ace326182a4668b1cca5174c3a0be42a62e2e9862825d465f2518651d56eaf01da4552226918e6912cd294aa2e2e83ad524a95c437685161828d1cb353d2330c3fc76298f63baa54646531374731450d21d5ed9)))
(b 147
(b 141
(k 0x10bb4c9493cc49f1ec49e2f3d40d354641233b8383aabc992d232a9e2fadcd18ba1681859c2c772454a22491122a527cc92a5032764f2d054c9c8e9eab24b4294ea939223b14e630d)
(k 0x40d2b49c7b2444b53e9392d8c9ea81be40b796c5d23415967c9f68592221a916c917819eaaf216ae92684a8a928f67ba32262cb4348bc649f42c27ec66508ba45b27cc9c3a93f0396a8c4b50749cda6e90b059968f685a7a47c5d075b87512254c1c52a4f0b145191193a8f69e9167b8593447596c5db225b1746606d7))
(b 157
(k 0xf903895d46769267ca3261a7caf094d0cf94589ad762e869e6ac9460ee93a8c8730ced3e65a752160953aa2e32a093e488a0a45274c5822b2f74661a1f32750d234665ae3344d310b1a6aec9ce345a3249de620ec32dd1938d0396922d7)
(b 187
(b 141
(k 0xed07057424eab14548aa7c4f81d53e5b1dc5f42d6e93cb4a901d99552269f23dd2d49d2a76a127b0b727dc68385a67f13425ea152ad3dceb3364e4b4f527d3d49e2e8b)
(k 0x22695145313fcd1174b32bcb70915baba7b92a498912dd8254986a325254a8293bb444d227f9ea829861eb173da168c844efa9142e5a3e4af21c43a0ab1a2a9e9db290c3b190e76df52d45891122b7364f53fcc321cf960b8c1eea909f49a82939527b96e7a1d6a9968f97981ea2e4fa64a53643dd52589d4d14591942c85b8cf906d85c1c465e63d91625a79d8c61164eb17232a0a128bbd56ed7))
(b 162
(k 0xa3ae9ed1532d273cc37d5996a52849ea799dc7a9be79a32b130425369424b33067a798ac9c4532cd2911c4b1dcc13ce5a69a7c96909584a99f92a98881a255f49d3e24f0944cd3574a0c55ea1276fd752909d966e32d3ce328b)
(b 152
(k 0x244874ac227354551951ec2a330c4b4d93fd467192a61a7cb1)
(k 0x1ddbe512244122c22dbe718ee1166f1d47738d3f1314671a5676a44d1186289da5b9a2465be48932b10a99ea5a489e6598d937d6e1bf2d454af35c1ed5e4a8b76fa4f313b869c3541304df588d71b445d526895e59c2c4a5176b9bef54587145559544f3244c10916f9263b96669cf4548df35cc21665b22d59274e207fa8ec6d948cb53f07)))))))
(b 144
(b 110
(b 167
(k 0x14a4a9027ad0d3746523324ff2744c52d51d462831741d0376a32102b7255034650748daed93e4428a286a161b4851c4772562e8383dc76a0a1445d0a504ce288dab71de9e06d22adc2ae8b1ea0e853ec7703d5ba56761297bc5d1505f7bc6606af)
(k 0x2c7174343652a4299a5bd0c94a4a495be8aa1a91a7c9d2bc37e4a50d3d8a9829786fcce1a7ca0ef5040b64ff3dd6e69a06868b73c507579830b0b7869f29293e7883c6e2af2546502cd75c27cb7d1719))
(b 92
(k 0x1a260a5656946529928096e6e8406c6a5344b76b93af70f66ea1a45962df0a930cb13a94a295ae4e93ed310158a164060a8c8305013aa1ab19393e2955741d412a5036bb644340fdee2ba8275589e251a325296e434c14f848ceab129543364b72831380b343dcd34c51696a1a8c9ba489072c52344d2549c48e864965a98a321d42b48c73a0b5e02af)
(k 0x22ca3374d3040e0e7501e90b2d80adc776b88c8ee5b90276c05ba7dabc6fa7a15f293348530cb76b9d26e9f62be1a35c1c45676abcfb1ce02b11467b99a619b26993ac1)))
(b 130
(k 0x112ff274d937c773ecaf23c06c9d64e896195e5b9927dac47499a6c93a03ab050d2bb6449e528aa1af708b73856798b6aec6493b7d624944337c2bcf72d454f34659695116749862249692a45a3e7aabd6e0ea8b244a30da5896eaf10917c773aaa48502daa65a9e95e79a55b2d7)
(b 102
(b 136
(k 0x25a75404772bc8737ced3cc3a88111684a028c9d5ae7fa1a6f95eb1113374113929d6d31747d036b9be76a36519923cc5b1b48706ac33b4df2bca393a243754658a0e6494a0dadd1c461245ae6facc34cf6658ee79916869461c45140d6348d0717ec4a0e799d251c4cea3dcb135ce90b12b8ee3dc9d2295)
(k 0x182896195e7d9d26989d59881b249d2bd2ae1122698f645b7c0ca81986957b852a55a6499be032bde2e6fa256ed70b14b437578da7c92621caf3b4c124dfe518752bccb1dc870c93a95e9528cb37b8b328dbedd))
(b 74
(b 193
(k 0x3849f146d924cdf3fcd33249d0956989a309fe3a9264e9be6ea943853a1af016c94a2029523cd93cdba61abc206c96f95e669ae7a9a6748f537d3a35d013cc519da4595e2470122dae653a5b2b3)
(k 0x28ca52ccf50f559b24305c2c3274af162529224e9d26485794a28c5d2f51c9d32566d93ec1beb15ca5a6e9667f93a13add3d4c35792664850dae6192ab12bc1950e86a26b36cc1c404f54a94a6f87cac4b3648f737d86294c340caf334b3265ae095789f3190b36f99a9f32c669664e9867fc05bb15))
(b 172
(k 0x5b93a659be7c9464c982dd34c969a65c8b248a546c812d1e79adcb11dd5e93a46619a652b5c0d789a04916c842db2b73fd1537491579f2b301d46553e0259adc4b56edd2c457384c357860ae4d72bccb093b0d024895e9509f4f4ae488652451340ced2be5a86acdb20876cacca530da62369699245a54dd435be47)
(k 0x1eab94ab840af809bf0370acce9057bd52a61a0659881abc931d56ed70c337d624a9462329f2756616b9fc9d1b2cc952dd5edd)))))))⟩⟩⟩,
⟨⟨⟨(b 179
(b 181
(b 243
(k 0x2b94e7393a2191a505a93356a1b27151a1c21eda948a1bfc990feca3aad231a3e1c2ff2343fb249f988d99ca7a21ca5234f5326829b139309c23d52a82a87350995a9924f8e9a19468f96e3d49950d1f2ded749)
(k 0x2d7295a4485d2a9a6a5dd94b59c2478e154ce74e44e4c223a3dff715545950e649375391e5a8b55948f5dd047c870d953574aaab4850dc365626d605f15cb64596abb29d374847f39d35a0d1446ee2949f213772bd49944cef41d1f326d65ba6a09dbbdbb1330e9db8456d6370cdcb757ccd74874aecc48f94fce715ee23766a4741cc4a7e9ca423e54b4fd07b89399a985ff6d))
(b 193
(k 0x2edbae502ed7d1fa093e55d078b9465fb64cd37c4d4b56e992778ef7296e133a1bb50b395014d4bdd04bf6cc4c19b854da165aa6a7297e2e32d4dca737ccd1ca669de614d53e5046f94ab54d4e55dbfc0ff352edfe879b2808adbfd6ae1)
(b 205
(k 0x27cff4357cb72a4a155ce13e4e51433bdb223ea195c9f2edca7094f0716b77a8664b0e87abe274a505574b845d3255f204d75a94e2d6a53249f668ef50dca15799c7d43505b210b99b656f130d9396b6318fe5196a1cb175ad873bd55a284ccead93dca74089cb947527cc96696ef5)
(b 211
(k 0x6f58d045b26d1d1fca71ca4e9c26f9b20b63aaa4cd27576234c95383d4bb2dd7ce11c2f911acd5aa1ca32fc395ba09d5896a51b74d789a6e5b851a54b7295ea648acada4e946dd595fe1d31350cff3d4bf7095c649ba529b29ca3e8381fcccd97a9c20435fab3a9594792b2a31fdfe9f)
(b 199
(k 0x708beb50ea588fe5f9de7b9766f1c29a84e9c25becd7ec89714b541565355d94105096d77595a4565fefd4856a571eea097616c75274f93356a870e5334d93fc86459ce2d83fe6b594e4ed484fe9f)
(k 0x21c2950e709176c993430b1c5db29b9de3164cc5dcb072dc7b9be9b87ee446fa193e0fedf394b54c837b656e3dd37394b55a52d4e4d943c4c2666fd6521d9a6a4dd3937d214d50e0fdb4b64df4fc7c3f8812429ab22949d48532450e529aa42a54dcae5396e2b32d1cb294dcdf4e4de2429cad52d2eccd5c4df3dc50dbe218af294394303fa52076e8b67799a6129c6f8ea4e99273cdd3eff))))))
(b 193
(b 195
(k 0x77b75d28799b1347ce50a5a273f485baff3ac1ff57909aeb78eb44e1e465138d887bad1b48519a5897a86a0cdd5745cbb44c3f92ac982b6450a967494e4151b50cbcd2c57d4b5395b52d3aa2ba63260d193acc1c161e2034b5152155cdd5bd1b45db24bd754fd43445fee1)
(b 167
(k 0x4fb948d2ecd73c417ee56e9d3132dcc93ac26eaab8b0aa29761fb552ed6a6554562b8452e328996b53c7336af2999833b5134cd75514fe82876cdc9b3249f227335e59a5d875a27555f84d902bca0ae144d7110e7ea7d46d9)
(b 183
(k 0x43dba9b8fd6c99285ad4df39c9f1376f8a5cb5b25398aa0d0c27365b89ce2975539ccd365371920ee5)
(k 0x10e9ead2baadab2ae24dc65210e617e43e14cd27d6539c4b1cec2a6c509aebb88a92b8a4215585a7d3741ce10a150db2bb7e8be84faf2871fdce74e65555943e4e9b2c845091e6b9d28baec51aca4583b22ca323c9f73977718ccb46c8aa5d84b53f11a1883a26a1b74b6a0e19a672051a2a8e2548fed95a85953eff4448d11a90c4cbb4a5caed))))
(b 165
(b 195
(k 0x11aef44ca1ab61fea5898f64ca3e46a92dd4dc52d053a66e96a1e08574aaf2143d137fb84556264e54b2428fd5cdd43e9e2972f50d8547d3d375137f88db5d37057b4c150f376f2d9)
(k 0x4de42b550d4909f5552f46d2164585595b3394a41eb1141d3346eab011434bdb288a669ba0e94a1e7fa427acf4e1051b2a81a188fd5d373bd294850b758b550cb931ceb2ee0e17185a7d591ba90a228fa0e5d9c36d4ddff2d23ebd9c2bca0e4cd074dceb4a4cd8093733451aaabca0ad9a18629bf6526e6c99b554cdeb1d))
(b 172
(b 181
(k 0x9ba0a969cdc575554bb2829da369f89dd8d4b9ead213a72d8d4394816ecb719ce54e70b8e7c4726d213e6ca51afa52ce53e549738d92747f314b528c219462fa96a18fe628611fd1350c753153771147491427296abbcacb42ab719fa52b4acaa4872d3d374fd4752543968a5a93659cc7462874ad4e71b529438fe589467c9ca3e4e939e923e6421f2b54057745)
(k 0x1398fa6e2d4d90c552a829c97ee54de42ed0a4ad69607e75264bb21d4327d0b087a2a5ee588850a86dd35d5f78cb4978aba9689b64e14be722c6d946c9b9cb17a09de1daa0b5d4b5e4e93c5392fabb6145b5ca89aaa9ea8662dc65a31421eda3f98ae5274a72ee530107cb769290852e02dd3849d4dd8a4e52d52d1b272a5c5d216c979274dd5545e6028bb64f926496a429ca95cb1d))
(b 200
(b 181
(k 0x38537552ece70c94d8dd324757091b2d5240ff1331d536e9ae729eb352dc386aa96aea51a7a7f8ff3853d7396e2dd37374e51d2ff07f1f9fee19adb47a99243a924c83dee35539dc25b87f44cf528ccd395439ac746e992789ea57c757096f45)
(k 0xa5b24e11d6864e9af1d1ca7ba02949371d4c5334e58ebd4274c94465a1bb2d39535192589d29cd56025b87291add4dcb743cc91925bb363b131ce26add39e223fbfc1ea9d8e9de1eec90ff9ac4d01205baf1))
(b 102
(k 0x95aac4ce7484ed4a51f3c4384ea4cd014e5216c96a8788fa8dcb1d0a7a8d3db8abe8ba52908f3193fc5284ac4d1747cf13754b6c8a5c85397f882b84d98ccd464a52898a1cb4e75155509f7f9d6899e335889be7b872c4d1b37cf143ce14b5293ae021139ab64e147cdf394ad9ee899f28d9bef58e83653673a5aa291cb89929691a3266aa2a925bd8c39d4a6ea6a8f9f664a7e3369)
(k 0x4a43d67a78897b64dd255853c511899c22ab6306cbdecb394dd298cc051f484e70f580a722864278a0a749053a4d73ecdd8ccd4a18aabdd0f899ca8f9c29e851bdd39335ea101b89ee8bb650f789295053541421d4666ce6331d))))))),
(b 175
(b 116
(b 146
(k 0x17d39d174bcb124c4654657a2e58bfc3c9c654a164aa6658b6411aed7f842e52ff5792a2a29cbfc4ca7c95519bf07)
(k 0x64b8c369c657a16d94cceb15e1e9a68ca2675a666194b41d314252f4cdbef51ceaf8739e4af369192be2e6682860e88a2e8b117759ea3695ee7334a96f9a62328b37d011cdc66711978899aa4f1325c6839116f8a337dce051bfd52714ccb72546d12479184e3414809524aa85b2751fe4396687986769924a93a759ce6982cca6f541c13b7534e7296badbe9f))
(b 144
(k 0x36562c93944052a4d91e879f6829cacd1196e8b1729c27fa2a7da0aaf2dc27d012559a5b8beaab016ca0e72a841396ccb55546602859fe699be1a7434cd637a869d649d37ca14653e2732d464273157fa02949da4ac1dcab3)
(b 179
(k 0x1554b49f2327fb94b724cd337c8085e1669d8ca12498b3699bee1)
(b 172
(k 0x2be328baae17a4e3a92ad9324c337c5c840d0cb96c8a16f9262852723ca32fcdf579664fb748ba5a939724a939284b92c49694694abdb2e5)
(k 0x8ca853a57b84df3243ab4ce50ea117709ce9d3363239dbe7a9a672a6c7092a47a0a152d92fce11c2bea3c47a54c127dba1b233c04e13d49f0e139c8edf34d661c3192a4c3254b7095669c22b95251c04bf34d0b27d4202eacdce57a7694b64df4bcb9334f530dcb31)))))
(b 167
(b 181
(b 136
(k 0x284b3254a3166aa86e66946334ea9b2dc1e4873696e2be2eaa8a7acd46bd252a0a1216ed78b86951c1c2cd1a5094628f1346d275553750efa2524d5554150c6939b8c54942849661868f2556b574c91aec6a72a7acd091a91b39495424c934857b7495554c3224b944d053953b31)
(k 0x45caf2cc59a2ebd6ba7e4ea367382cd0e3aa6295294c30b34a9ce8baf5caf50b3899526697a52a0e22e8b1cd7d12acd579312f5ae1554ab341e516bd35c4a966509ae5eabdc6f11095ebac648ea749c60493ab74f716e7194ab34255e1d265b8cdd26ca5425173259a2aadd4c42e9c4e921c8919a57a84e30af98a768b96eb1aaab311754a0e8a9c643d3b284b398a553ae1))
(b 211
(k 0x14f8994a939028da0e1076eabcbd6b840b350f2f5c6f1059af62a102952f444d7ab36b98283a128d8b346c146a599a629cc55094d5caf539c213335ea0eeb098acd42274e37b9921368138ca512ac93050966b8417f132cd52519424380db3559c4cc94257a13ebf5060e12b4149d1b4452d7186bc4d1b49d4f4cd0930473146bd0e339902838926694684a8662d9)
(b 161
(k 0x2dd2d4f49f952e138d15071abcbd4cd13d391535cde38d0e7381cb4f9ca6a95c5d134fd2746c2bdc64ddae61c56c2f525615e9fa565d6e9ae12d7a5289cd0d274b50f46dc6f1)
(b 191
(k 0x2f22c6b771a869c94115d2927d5906bcf62ea0d84bf28e0e2beac8acbb66695aa713324216899b516be8e7414254f98b6413e6c96f855ebac2bd362957a54992c285fabca32760e0bfa0abd29335ae0e70733537324a52cd4f2f50f71a6af1)
(b 201
(k 0x15b3ac252d9bac1ce138d1509cb8db29589538d114fd1b0b3729ae5ec55ea2f5d6252a2b64e583d8466a7e8390738d7a9abc46b95e40a0e529c62ccbd2bd2b53cc37a8e32941c61ea39f2cd4acc3225c2649135d48b4d4bf093a5656a3a0a5e9ca598a168cb35d5356ba1e33129a29c687226394b32f52757913216b32dd096b857b2ce52cca14a98261a1f716c9db31)
(k 0xeb88a2abd38d0f21e9abc4166e153e1e7aa0e12ad72848f10f32acdb331))))))
(b 179
(b 87
(k 0xe106bac5264a9de47d6d50dee12b1f0e5b5d0d6769bd52d04b616e341c5f57a5c986e57f841da76d2faae926d73e5ea43cb337dc33113e838d34d5275045990ea09dacb7f84fe727baccf90754a96e5999a5ea2ed77acf407cacedae57a96e2f44a5ca719be61c1ca1ac687986e95747297a6e966a0be5fe3e4b730c38c3caf0cd3aa765bafa87a544a9be7cacdc319)
(b 95
(k 0x34dea6f0d337c1cbf3843fc6f7b996439bf3d1a60d7b298670bdc145625f9020d8d73a8c6439f2d37a99296d8425b0b37cf96e9a62fdea19a7570993310e17a8e91667c952ff254c950672312f516ca3318bebd43a6faff3256319)
(k 0x4f90e2cdbe76986ff0cd4a966286b16f92650b8422ebd504f76ba726196670bd44f83bcc4b74447c9469f0bd4f8ee5f82a6163baf4e3394bf2ce6227e7a0f96ece6325b7fac32d)))
(b 155
(k 0x2230726d0b27ceb1074fa86758b6ac8d9949ce4d99671cf52d25a1af5d5956d65a4e84a7a94936728e539d6d26d3d4b5ff310af6e9094a49f24d7a6689b6985797add34c0e33f5ea7e5af1)
(b 147
(b 181
(b 191
(k 0x7cbfcc92dc35d6e5e8ea17ae54eca37fcfc11cff5091e658d7264f11d414736b9546ff5e851bfcd93250937d3674c1c425ae649f28b9d2057b96e26d43d171556ebe4a32ddff31)
(k 0xbd4d41e57a6d2a45b4c4f91665eaaa6487faf4c94e4d73a4da51857bfcd7325090f74fd5e6bc5ce927ebc97a4e99217b3149d3f84d56da9b0dd1da8a588df35e0e7c89faccdd254e935e620da3db7cff35caf255310eb6f96d7b3d))
(k 0x1c2df216b2a6a3d8bd4d5835551424e7aae982518bd10c7b4f4d712eaa8b9360eb5ed549f97b3d0717f85eacdea50cc5076fc441ea9baa8364da78a6d173066a4467af717a759924d84fd4335e4ebd4d5e2859967b9ca6c811185af4f96e9b2ff44c3e57a6bbc6632d))
(b 191
(k 0x1317fc44e526d1f3ac445fe7593e1297fc1d113a517190a16197a7595ef1)
(k 0xf12f4a9161709e27ba225ea2cc10e188a3e43a627f84fdc274db5394463215e7519ce178a6c9f89b22d3507caf5164d97e98bd45e9829f849c617a50a7c38dfe6cb2cc106fcfc7b26d665791247d312e5ae60a0e2bce34fccd27ef95ebd622088a555e509cca94d49c8ba9d53911b88aea9c9ee6321eca15a6a9b27c27ee18b97a20eb32f4da61875b7d9a7c8bd2cca12553f3a51b71a2e333d)))))))⟩,
⟨(b 173
(b 172
(k 0x18330c952acb30a16fae64f93228c13e656f9863692a4649251a84791eaafb1966bd13b7fa86559525990208b93a028ba5363464df57b74b90c58095e9395625a73acaa2cecaaca55939893badbe51817e8f57adb2d4a4f527aa49595553d5265b2705ebacaf9da4e97c66c617a96a4eeb314b94fb5c96a5ea2a62173274b6be4bc9f51a2e8f822ec6af28c9f15edf35e52e5)
(b 137
(k 0x1435e986e53c52b34d0f2d44bd435e9be5b972ff13b27d014d49550cf512ab549d7aeb25aaa8eaa1a6a4ccd749dea147b6a8aa5a872d556024ed2f2555f52d1750dca2cd172fd6ad9)
(k 0x897fb74b3093365195896a4fcbcb737c554eb8caee9a9926fa5a6c89397b43284a7b953335d7398b9c2d6bd96aaa7aa32628c555519729ba6496a26ca15dc11d165f8ee35cc4952a4b12d5b30112b35cef43eb6969a6f1)))
(b 193
(b 146
(k 0x9caf44e5ba61a4e5ebfc1e50f7fb64d714f969ea8c93a62c042f5fe99a9e24ed9af8bd2bd399d89d2a62e6bb9c6995e8b857ee2ff50d599c9be6bad707)
(k 0x96bfcd74e50143d27087accd36c8a16b93e4a956b9040b74959c9ae53d4b3d6025496e1fedd35cd32f4952ce0eaf09cbfd2d6e897a72ff4061f133ec5e876b4c7136e4e16f44cb54b23caf45c25aa3739525f8896da96ff6e8817d86f95eff0af6c9bf4b254bd3ed6743096a22dd7f9a67a8e750cf52d5b66ba023d4bf2d5110a95097a5992a5ac05b333))
(b 203
(k 0xd3075af5be5f9b254ce4e52c4396765fcbc1d6df5e9b21a7273ed337ec44455b29b8fd654d928cbfaa87e91e5eb665a254e53f4bd5a859b658a8cc04ad9ae15f2d3751949d33719a6f10b559a4e71845db3012acb5465ba202c51d53749cf52f4d9464559ead33adae272a7d7d6b28c4a9db1735dcb070959d9c65b9866b859a2cb535dd65f91906c37d6650a2d3524cd30b37a96cbf1424797eb56c9e2db)
(b 213
(b 146
(k 0x7fb9c5aa2e1c74f45db3010c59ca528aa4e968e74bd154a52d27dff07)
(b 188
(k 0x1e2af3ad4341c838e71d650afca92f93e5885fbfcd92c4df38d8c3fcf1579ce4fa5e54b265c9d72d1b28397a6482fdfedda19ae5c9a675bb42c6d77a9d664a0e95)
(k 0x1395bb7c3c44ad07b1942ada26ff37e721437fafe2a0ab5797b0720513254a927d1596b742feaa8a9266289f455a66f8b31d49f2ac78afc5b34d0b96b5c6e9a676a02968d934dfa1babf4062a15eb3080cb6c659a3edd0ed4b57e51b5e0f4b095b8de25b9569aa5e738b32fcf13ae030f)))
(b 73
(b 233
(k 0x555ea97c9ced39d0f4545464f070d358858b64d3544e21a6f54a87fc9dda2c49f37d67393ec4a5b2aa99a71a2f010aaaf4d9809fe549c68aa2e69858e534356d4f5551f5454b4be0ee507293f2916ce345cd639526598f5395be559392f49f2ad352e5a6db)
(b 223
(b 197
(k 0x9db1a26a1a66116b3274d32551739dcaf50d761859b7c9f5ebac2cdae9393a8592a6e9429987b2cc8b26cce167132e4a13a91541cdb3f4d372b64195276c89f5e9a6719562d694b6d5b16657c1d156e8ae9ce2db6c1ed29cac1dcaff)
(k 0x1276cafd194b55127cb704eaf64e96b9c7aa66969ff1104a57b277f92a599a60bd7393eff2fcd335e5b070b94d8d65f8ff37cb335c6b38cbf459a61bea12c4d7204bf1acb6db191554d6a8894d75178c9ce628285c66db64fd2fe5b01))
(b 197
(k 0x23d46ad93a36af4d3204952fca91b24fa02549ca4a96ee30bf4aa4e699f6fd16f5f65aad9da2cec2166bd23c9b254ab35cd3b194f4a51772c1c37d162d936358e330ca52a4b72e4ab1564fa2e94af5fe116a526c7513a3aa85b2db)
(k 0x75b6ce73b5110fd5fa222ab5d34db73341c2f5ce549ca292ff8393e142c30d50b6dc9cfb0a5d3d33576529ea22bca6a2c33544519aac04255017e97e73a92143193951340433bacb750d1f6d9435f54f35c7f9af5517aa59ae93d260f2d))))
(b 63
(b 223
(b 197
(k 0x9f50956db22ce726c1cb075e861b6d072a4ab2ddfe65254b110b5092a589568135c55a4e27d7aa59f699962c908c90d0e4a9566f85e2796a6284741d3e58acc6e98a6b89526cb16cafc2f55a5981fafd2a50887558db2c5cad3)
(k 0x3ed5135ce546529107a4a53150bd83a5e64aba94ac2589e2252db3c5a68ba220d96bae4a11c4eb5fc9c252dba19a6aaa5e8aac2729ce88ccc9797e7e86bbf62238de217add2acbf2ccd335c69b960e143332cc76af4df35ce52fdb72d))
(k 0x287274cd1521e999ca1b6ff3264e58a2b4905eb7ce341d154f98a69ca42d5e27398a8386197adb41da7510a12b5266f966628ff3249343d561b6ff324b33144f4f91136c812cd6a22ef506b6d93e58bfdca544ab3c4672d42f4cedb1626db95a739))
(b 197
(k 0xb1c64ff2fd5512a5b9525f86b4fdf43351971a0e559fa5e9a6204bf2c5b24337c8ca5a6983658a9b5f9b7350dfad97ee70bd4f97e7f9b2a3050cb5ba6d9f62bd664a97e6b9561b6676fa2c26af17196e8b9461fee33657eb5045acdb6739461428b2c4e728db21295e80a47bfcd734e0ee5)
(k 0x6d97e808d9406f32d3c48a82cb6b83d2c5ea0eb29ce72d3c38d1e5eaba8aa4f4396a8f6106dbfe4eaea02a7a6e9a858de2a139ce53ac3aec6579ae519cb0796c6417e6b36e4e72aba8a9a61cb5534e666f9f628f013c4bf36cc8abab0a9e8b96ca452eca7da4e99a2e7ea02b897d3c6f2ae9273151973a5225af13fcd91c6c50d67ead57f51)))))))),
(b 131
(b 106
(k 0x214fb30d152350d49ccb24cad2d4649529f8da8a91a890c60f58d98d92498aa46a5446cc97ea0e0677eb150a439968696a46926ab08f954ca9d8f2236f547d3f30cc606d4890a4a98ce156acc195ea2e956618da0da6317cf14989523cc55691a1ea7949d3747c9d1174ea3ea912e438be47a35d6c7)
(b 120
(k 0x429d23ea049946c132e923485918b23e9568280c665428fa3fc8c75598f2c931c4a50523d524691b2352a3e88d46c391d52f42d372753b4158eeb)
(b 162
(k 0x48c2353240a263cb150732cb5074a54ab49d3248a0a3eb24eb02555a8da6e630e455649d610eb5425294549346a0ec708dbd59283a3eb3)
(b 183
(k 0x27d828f93a74aa4f52d48d2acb10a5568d63c84fb046b1e5524687ed350d27d1355b14cb2cc106ad2458e549122452344d662aca92244691242ac4913580931dcfd6259b1d13244f244ca92451504eaa55ac715a9d91a89c8d2ac9)
(k 0x305f63ca3607d54a7eeb244759926b3a4874483591240a464990ac51073cb04cb2d4875588d152568b646922609e26b129469d69d9124e86e489e58f2b2cc5496a59a2a4688baa58e44d270aaace26236ad3f58e75822a495a967551672945d130d2919198c1d25b91a268b93a48aa489a463495a63a359295)))))
(b 121
(b 104
(b 106
(k 0xfe5f5f4fd10939c34fb11e0777d58cfe39a263cc6c23da248a4607fa5b24678d8e610d329fdf6e723410523a1a734a52723e1204795d2d233446b236362c5414a48f19df685)
(b 130
(k 0x32a4e86a442361a42846a26e72163a399ac2d922a58e64990a304932451b21646f91274c91e3a51b3490242b0c2b848c864a49a1a2367d468166ba74c8e26a3)
(k 0x274d281224912947cb243e4c3130a79a50231a4a08ea3264a58985d1acc364c8c3e63e1e5259591b3e5921ae26fd091a569164a267c94624f234950552d03070d6af816e563cd2d8e8984a12b4897c8344c17e96f93ecc21018dbe4a344817c6b34ca50d46c17d2244902418e68da8e468d)))
(b 122
(k 0x1f4b123c7ea4458a34e905d448fa2451a369aca506f608913e9f612748ab4fd4184899c5f3c91e468891f4192ad32a4537204791b47da34d71d14b7a94a64894a7e69469d6f914a0faa5839523485693a3ec95a221b1b17d1a75a8c1546d47c5d2b5272a5124081a63ea939d1e4e91aaf)
(k 0x1129d1f509434c31234c98654ba41eaaf23479274a94492261846a94c327537244993ec6c0dd0d548eb344696188546d2939d0d23c8d57bec1f6360fad105d92a2513529f61ac591467aa25131e4b1275053a446e0e7a87a2264e748f2829f552c1)))
(b 119
k0
(b 111
(b 122
(k 0x11f112468fd48d2a0728d2a4ab224d24e82fcacaf4761a06591a544aa351d2a526174af2a449c6b4dcc63e9529556b2428d523189ba54231643e90e830f93aa3c8e8ea8c9f6869ad1aeb)
(b 110
(k 0x2e9331b1d5130891947d91a1a89b2481384209f23f9c20fef5578f2439464fc8abe50d205072763e88e47c8c48d378ac4d9e85074a54854dd073f4a91f592ad)
(k 0x2a6367d2bd050af54a0a5b82bd1a31adca948e36893a464846bace144c9d3a65a0bec99b824d1aaf0af319d223717548d2c991a548d97e78846a541a4fe44abc793e59208d7c90e891e4e144c0ecd2839967ea2a338c61fc8b28c9318cbe46abd6eab)))
(b 106
(b 110
(k 0x12323d052c50703d55564a332331ab52d27e47832c55138f95647cf558cfb53d138c87a8dc8f4fc1e8ca7f2ac8987a2e8fe1fc53195865598e468504b9562a339963d8a785e238ce28c1d1e438b899e5190e1b91c7902917cea5c4ba78902288ce8f3f94b41422cbe32992338c658971154f13246747cfc13b82ac6359ba3e11e2f9e5294ec85a3e9da26639fc5632b7)
(b 122
(b 191
(k 0xa927ea7a3ed1053cba89275a2549e2ad234175522245f1ada24785f46a4c0baa98f93a368aa09c8f0c46724d1aeb)
(k 0x893292ad11632fa7e4492a22a55a5ca3329f66949c4a8beaa8c947cf553c5d35986ad234438e64091246855c5c492fca33eca932a4c4fd274dceb31827e6575ac72930d1753d524dc329123594d1b4932f92a45bad1a08f8dbd4ab254794ec1177186c7c47845ac48f9f92ae749c3ecda4588fc552a4391e6193aad234252f553e3693a2e163297d82499489234791162f9f66d9fa4da319))
(b 104
(k 0xb19a5053ed274b50d2c69f92738636829f6852fc47a460fe6323c95464d2898f2969f622c7f49a4ec9046c04be8d892a3ed14ad3132df682a2a484116473188e9248b4792c7da1ccb11e468c63c889e462a829411e37d0474d3f97e7e0439174b9e91c23e791188e5f3ec3f90e2f91a3c9ac348d6338fe7087f475f6458a31e48b171169fc932fa3e5ab7)
(k 0x15282adc1fd9291846add23214937dac5272fd2d06d12e3fa2a45adc3d1cc8d49e3208d4b5375ba471b65a2409dafc6d1f49d3f1b592274bf2351965a5a95))))
(k 0x13f324cb1f63596e2dd9e65a3a09393b452a0958d9a4a91650561ac46483cac47aab48d32493255a2c7))))))⟩⟩,
⟨⟨(b 111
(b 142
(b 176
(k 0x9cae41b3874e5425b9395c8c656d2b49cab579d75915b8bc742bca151a2a5c9661eda731)
(b 164
(k 0x64a2edf4c48ba6a5f9272d0c7aaa62b9a965cb4c7191d4c5358b9626999319)
(k 0x4c59339454a741cdb1c62d8e651a2e38e8b2d095b265a8a9fe8ca5e6d8afb24ff83d8c4559214aaf37d66519423fcdf334a32fd574b474163acabd6f4565a90a2e8fa624c54528cbf4868e326560c79692a6d9676d1473144c669fe5fa2ea596759516728eb742ac9566972284ab34c8929c75a56b285864cb4e31a64399a952fd5113edb29d8f27)))
(b 136
(k 0x266950b34a90e5498a40c052f0b9599ba17317729c65195e4ac1c599426ea6671a1e4abc45b5da9994f514bd1cd17424b134cf61d6952f526db03dccd0f49d2a4c97a3e82561e7b5790234caf3c50f31566bf)
(b 124
(k 0x2ca66cd2a50704a986be3f97a7f97e0c29521cf166a3b4301ae5b878398a7ea2a498789fe32c701852acd2a5ba5990258a4e2c695cb480a733749d434658ee30fb45cb7a19d683abe899c62ac791154f9261b93b3b09d2adda49c5c27e7280a4ea1b8d8edf)
(k 0x4b4257096ea4e9ba3a87b8d4b3ac5e9c65092a55a1e3c423aed789268f274bf205b67dadcd3394548839beed424fd405273ed8e789625f99a146c72cced2c4f11623fcbf274b345d8e5293255858c5cb34254522c56556bf57c1dba0b114c1c2c60eb344d332a4b725a84a4e7a859a2f392c5271630983b1dc6c5))))
(b 107
(b 121
(k 0xe331d013842bdba55a4e509af071017ea3aa7192fb24e4cdae73a3a6c9c6081839c65b35d3e55bb43d9163a93e808e68c8f527d198e880d6d073d4e3379012050b31d192dacc99ab670a8652cd77e8579564fb5d4331e0e31dc70902be2f431b4c74bd7a28a7fcbd017e9527195149d594745c63e94ab28b94f8ece48ed1456e4ea5a5ea2a2e8fc260ee5)
(b 136
(b 73
(k 0xbec6527c1ceca34cd4f3bd0b4d43d519395094d5b72915d949fea7abe9da668ba1eb938c15f154a9ba878d749e122031538d355985552af56dafc147639a899ca55f45d2f28dea2cd0945e023fcb3858b953caf8c92953c7f28d1724d0b72875d156350d3344c712e57ebd)
(k 0x28a5b0bf35a3a84a03554d44d57b1934c5e8b224f7d5151980a1e85a66286bd30cb93a95c849b63594676a1e999c64b09496d1949d0b515b6aca3a9a946649c6266b32bc6ec1c7506bbd6dadb5f81fd86592bca310930914254fe848e651a5f3541c1fdd6388d61b55ebf5e9ec7a9ca579922b48b2fc7f0f56b96d7a93))
(k 0x1095e98e4d966d720e6995684bc4ff38c2cdd661859a1ebd075ced2b4d612a7c65ae779c6b70c783986ae9668b857aace32e4fb2cda628e7ea0e97b1d174849cb7463987277f8b330d092fc24d567da2eb987b8427dda8c9864aa3a9b87d9d4ab2f4b352d3331cc3699c677b24e5)))
(b 131
(b 121
(k 0x35cb6e52cd2128c41ce37285189f0735ce35597ac723293827ae4c728d56e10ab8394a579521570751bc40a572cc5723f9865794656863a8cb92b4af5e96653b9c2e4a131c599385f29dea4d9660b6ed3ec8397aa320e9b29d56bf0d256986598bf4d883b1d092fcbd30cd69f)
(k 0x465cebd31c5e946f1334e33940eb3354aa5a7d273d4fb5f86695a478d63f90e5faacfb5c828e4ea5abc15a7cfb051a7d7e3f90e539262daacb963b8418d4e5493636c49ce5369ea9b2a5724a9461268928d1141cf1294b32e4af5e85497a93972752bc4cd86107a5b5cb32f55e5cbd57ed923256a4e5e94a539525598e52cc706398dbebd49cc31ad3ec9))
(b 147
(b 121
(k 0x25aaf6ec1d0f4e4fb4ccc72cc1caad2dcf65c95e63a663993e0de7f615165f855a84c74cc2b3274b5fe9998ee551af415edd2ae5a49cab7688b59a661423ba2caf1ac7345c932ad33729f731)
(k 0x2327897ebd30cc73fcf504fa1edf759864b427e1e6f8a3c1d35525512ce32eb2fd334ddae7d98eb7055cb5f68c853a62c72cdfe13151adca72e45f93eb349e1ee139413b729ae99ae536539663fa2e5191924c29a5a7b23c849269da2ea70eb8ba667f85c9b51e59a6c8c9169788a478e523d174ccda4aa8d7a28c212a75e9664d9527b36c6f455311525e95e935fb641be5ea6cad598d63d97e4998ec9))
(b 155
(k 0x24e5abf3acc72167887d499c6558f625abd3ad46b726c31cb33753e5f9c69386f94eb32f53637526c9394186f14d95e8895251852e2e8492abd7280de98cb4df4daccb928e02d9272172ab2a4a12dcd7838e3788d75f855cb4bd31cff4c52f395012025f93e1beab4058e22f0127dcb07365461027297257c1c28e025593ef1286839ae71afd36c5)
(k 0x18ed703ae3287c2484a0f2d37daeb7374a51095098615f2d335154c4a763b8415537b5ca75f942d939408f5bb6a0e7e92d554fb544e53785eb74d731d333968a53e620e55ebd4e14c4c725ac793e6fc1e12c5)))))),
(b 87
(b 165
(k 0x1d4a71647f46c9128a94a1a246369e93c1af2753a364fd454851b7a8a6ca5251bf1b4fd21a1a7a2f084b8e966e9228dcd46ba3a719a2599866fa0683226389069184f6574b8494d57c4ad8e7c95f4b48e36d5)
(b 105
(k 0x464a63baf4dd3ec812cc830fc731197c906378f239a3a3b83f14cbd6f9462536d374fb3a5713cd1d27e142056e649861e4d15e88db7ce33e5674d)
(k 0xa91c43b8a637abc44d09279093ba068d9662124f2cc532bcfe5fb5c358f300c2b1acee418b61aa5980c46eda6ab5caf28c6b20cfe2bc854d2c28c8b32fe5284a3a3c50149cfb4266a3cd2142519a2829abcd720e4f28c6b15ea2344bd20e91b5ce3374fb09148dae57accfe1c463a9c61acc6a9bb1b42494a1293a6ed7a6c3413499358f26195e6f9060a44d1c47510d5a6569120c3a9063e9934d278de73)))
(b 71
(b 75
(k 0x9ab9c48a3684d14c306ebb4ea8d83f8fcc931d3e41921135513b50946d573d122559234a4e26e99248d06619da193238d894d06134d0911c58e579f6689b284a3664883b5c713b4c931cfb0bd56618d71f4ed31cfb1f68d9a2639fa919da89cac63b25ab0d)
(b 175
(k 0x31c792acd7374c30826d214690a96a8b22a8da42986370a9238d11e47129c8530c9fa69fa5b1092a5865e9a2212d1204d35595e7f13340a2e17a5598f174ccc33fcae3ea8c6e8ae9947d98e5595e2e29aed3edfe6b8ab35ce32f4d98484ae96d5344b7365e61f68db54af365a691)
(b 155
(k 0x1171d4fb42cc341ca348d1b4241bac93aa463f9873d0dd53e2e85986849098da474d0fb4dc818b9868d8dd30c7f64a471d)
(k 0x1231f4c33749111d80bec2a5863c8fa348349ef173fd461aa7d9a4c32bcfe0fb329ba79c5cff424b72052214e849aa38d3d1b2448b9c66a9d242993231a28e9e66495efb1bcd416c8e1b9867389fadaa8c5d7b20483bed1b30d230fed38e8488fed531cb7324a934468bec3748cc379c84535fe539e674891d1612698f334e36fd))))
(b 63
(b 175
(b 134
(k 0x7f475594a4fd2b62b2c750e0e46dfa68a534b0ff192a25655183a3294a026acdc2fd0983a328f9276a9c7232027aa3241cf58d86aa94c33664e2373749cf5b6a3e1574b48d5256519546574d)
(k 0x122d5374bd31ca71c4389e69994f1d0389cea24797e38cd17d94e8481c4e75111755c6c93c24a7a69faa32cc02ed18d8e25ea66205f65393e6e88127d2359b0c4eea297a3a41cd5366e291b3e5450b46d232aeb240425f098d97a55a4ed538cdd157514ce9aed))
(b 183
(k 0x3752330cfb28c932444de2e8d9ae819a6599867da46286b345cd383c843ed86689925e966092812f4c92adba08340912c328cab6cab449e6ea59a691a66246aad0d373d636fd143a5a026a95a2056916653d0264d2d33365136e8a8d2c3e60255a87414be069187dd2c6ac8cc98d899d0d1731d712448f3552f32450d065998e9393e64a066eed)
(b 167
(k 0x1b2852dcdd3ecc31466ea4ab8a823c8505f6d137432af51b22eb36fab4192b0c6d37a68b0df64a819ba0912adbb173ecc342523a0bb4e7)
(k 0x3e6427e8e27db542cdb24fb0c9ba362135f4653748d2790b5c424ea918fd424ad46d2148c45e7e8da12d57c85bc24dd1c4c72cd1b48dbe2129f2acd52cd2320d1b40c50e0e6fa46fd6b86eaacd50915e9ba8d88dc24fd5051355925030dd838dd8b9b2819d441e6f237683fd0299a469f089569666b9fa831c5873d))))
(b 159
(k 0x8dbe4236c7a589a89a829ba3a485097c9f621415a82771c446e1a289f6a09cc8f57b54d905b8fb1b6a9667db0c3d56e9ba466ca4e83835642f53a52748d3741e3614d8dbd5372f4c348cd915193ab29da3a91c1e1ad7)
(b 167
(b 39
(k 0x772dc8f39d2330cfb28c374ae1186e1f60f0f2349865704663424b34787e2382a46f2945c6d244fb3b906354bd30cfb2bc812acb340cb70799f95edd3fcd419234a3d03b0a825b87e1416ea064713d062d2819a4b750492ae2a88ca8cd7da0b74fe206d95044e95e48b74d148ceeed0238c64913c9128d062993e1e43c9be4913ceead)
(k 0xd70dda0bb45330c364de3fc348308c98df2ad1be868ee3faba1bb9c0ab7695e33378372bc533b9be618214ee3713cc33186d2fd0640cdd1e4df21a89a466ab5cfb24668902c311b52966619f681abcff35))
k0)))))⟩,
⟨(b 136
(b 120
(k 0xd12f422d7a3f96e5c95a51a4e529c6689bc080acd7abf2048b4c92a6a97220a45902bf5295c0a24a965052047d5f96e17a512dc7f5995a7b0b38396e166bd46d27789461059b9ea81a0eb327602870816e9660cab32242c4ca81a05270cab93f832a4e82a05c63fceb265030ea83a06b948d7a9f)
(b 155
(b 97
(k 0x8738aac9948d07204910ca388929c60eb9294389a641d03415c6253174250541d1340cfeb30493f9a6499e24748ec1c127636aa0278c5c80c4ee6202499a678c5d1316590a6a94c267e14f3eacc992e49144c48a4cf192a06bd)
(k 0x6a9bc0f6b32acb724daa8b0ab2cd09504de0d26b254811d4aeb116607ba08feb32acb137859adca34394e2f44150ea5962b344caf0106b839a620240d6cae49a4e23ab3245273d853e82b3274d32c5279bbc411d378cd2734c5e3f9462594e0ca93a64952ac6a92aa52b8b7107249c63faad3528c355465891648af52725))
(b 99
(k 0x38afc812647f334e3126668d24490e1fe9f1a4331bc572945f434f11fe873883ba4c8768aac44d4a0873aa7d2544d1215c9f1aa4f9fe74a4a28d8d3244d250659289894d7e24a4c873c47497e1ac93328929f48af4244a2788ae7b8fa3f8d53d5132dce139c369aa7f438179c47721c430711950e571f4194611d86581a423e9fd3eb3)
(b 92
(k 0x1b81457a71accd13dadc5724237a1a2f490b450d4746538d033da94ad065acc7e5595a2acad294ea44d0738d6e78a7c5b94a409a63ccd35583096c9141c51ca67f20e81a0282b8d6687)
(b 85
(k 0x1eee36aaccbd2b4718e2ab49c157137ba0e3f9661c34b98a46e722e489334fe1674a620f759cfd2d3a5aa2ae4ef10b4bdc2c86e7f54ca50ca5ea0ae359956939730103b5a57a718e2aa832acd273f83b2acbd49ca569a7c3fca55e95a448b938491354d12dce74048b1017f8e269c4d560af07244893dc610516a9fd132264f92245af56747)
(k 0x1bc5a5322b81eb11dce71ec5596ef14c43a5225895634972568fa71a7c1a23b9e2935596624cbd3c459b8d315b95a197311670748ce949c59af4e34f974a5))))))
(b 130
(b 116
(k 0x1ea5295cb705d2562e839fe7b127559273c451a4c28307108ae87928de2c5ea274f608755da4b1274b73dc195565f9d33d06555c9e26d5)
(k 0x2a4a5274932ac22d564a94a571567a84ac9cab71a264e9ce24c872e4a32b4a71edd2cd35474815d13170de78ba42c4f115c7b8b9ae3a0755496e7b2047a9c66a9625595d2a14ad53c46f6182758e71c5d0b08ebc62e23a6544e4a70aacb943bdc30dc6939ce488e141d137493a65887065439272510f1349c21e0e749f661b8556ff))
(b 112
(b 116
(k 0x7cc042ccff45d2244cdd0b0918b9f222ef9245fe85a7c21d3236a166589f21d12558ea166f91aca348c4c1db435982e90e82d04a3928eb3e53e20ab345d0b2666e7a89121c9d2a451c6e10a164cace26d51135490e9b8f64f8a27a93742cf5254d527c7abe4ff599373a4ff06b5047684c4d22e3)
(k 0x80acda713592a8273a1c329aa61aa4a531c1464b7891d3788909d80b1ce950c405ea92a04ab2450ee304496687a3903549864a52144d410e743946619f33110248c1c4f9f2499c2a96e98e09f54922a317125a42f9414358c240889aad2544a1dc6ff))
(k 0xd591aacdd2a4919664494e166559527f7f99ac30ca448fa5c9271271f67e548ea74a0a7f6190a638939feab2540d30955922e36686b2543560a38d2ab30d57ca1a4a8d522d0eab3a5a69f082b4daa24ee91a707125439fee32a5566ea4c3a4a7619267fa0e48d07092ae60e919aa872a5a62ad9aa5)))),
⟨(b 111
(b 175
(k 0x1191176e89cc5dca939930737c585ca4a89dad65b45d3559a665fc543b68650a0e6390720f1728c952fdb222ea1324b36f888ccc9d226a1a0e9bc5dcabd26e9d899bb4631cc93668fe8c93a0e649e45391bea5d845c98f198bb6c2559a99992479f65b8e53ed274cd4226f173244066aae9378b992734cd8ee3)
(b 181
(k 0x31d9515ae926a08dc1feaa96c8463a2a51a1c598ce479b65192a358b671942bb0af4051e2b8b63190e3f9420c771a3d0119859c4cbd2e4af31ca1239cc1c673478d63182cd4edb1fc8f36474b8c661ba9d2f4e90dd8999ab32848f35)
(b 179
(k 0x15523e1b95d351439a9329e96eaaa42709352ee3f610f547ca629cd628765319161131bd94e147cb74902cd161f318b67094687)
(k 0x1850578386631e3e4096e4382fdbb07629ef214f4e10bda185eb229921c6336d5589a7a5b9c223d551cd3d2fe0e8fc44f52369ba7a0e643c6c39473a19b63a96e6297643c5dea2374145c874e4c55a53d614bb8381cf0a2bd549ca1cbb4d4f75a5413142cdc2669b67295e9c93921cb75557a50d862701))))
(b 146
(b 110
(k 0x18c868132bd8b97e32948a9083a848e9d2550ebb1fc20e8c9ed3773a2a868485db073d51f464a61ef374657926f0d3183d66e83c544dd21b5c64ed47c15cc69b9db0d2da9c4666a2d9323798a8fa0e1bc7f86919435552651f314e6b1)
(k 0x7324c43426632869eb1729e08ef5869329d5e902a32a441d5e8993a7aa666c9ae5499a40986a7024af62e4e82660e89c5d1f50542bb18e4098a8ca829a97626b0d41cbb37d1947d3a22755464466230d4d5492651f314e6b1))
(b 76
(b 110
(k 0x41cbf31abc9928457a2c5b21c1790e4588e3d5ee6f88390ea13e54322e322daec739d6169ea86a2a0634d57adb39e6ea707888e6a8690d2d8fe3aca11345b399f2b1)
(k 0x99b64b93ec3256217ea721a838418ca3e9a92a8f57a66dd2dc0a32fc7383a3d5e4e9d67c94e99952d73a4399b2629622ecfb5c9195b819a8c6b24c5b5f9d2a102fe0eaf2e4b747839a545b5890e459261193f8f236a3cbf53842de28f45c4069e99c34e9117509d3193d546bd))
(b 69
(k 0x2fc134bf3b495039c2d7ed73ed1e45abcb72a417d5ec736c6f82fe1a78a3d5e5c92a5b93a6daf48c8869cd3516d1e2bc8b5fa2a3bcdf09d3891e6695f1921d76b322226e2f8cc5b39cedb09be9698a7b8f5a499559535605711c76137c5ea2b493161a17b35434c30639baccc92de32a7)
(b 62
(k 0x1cf072dcbd06359a02bf24c465ce76a1a2fa6a3597e07b8caccbf434852a46138c6645cbd464c9119b5a0276a1ab32fcb6a706fb1c953a4a15b9860af0107123a74230bca71245f11989ba4bf5ea8c2f5152da928ca3e5b98a788a0c6642118b3464c52f4a33be1a166f54343bd66a0c2d2108f1b9463fc666ab1)
(b 160
(k 0x4aabc9d29c7d11e629623993ac74cc4d54e3992a4592652af42f51e528466d65b0bd2d98d3539d4e4a852b649513a3f8e62da86bd4fd62b312a53847ae4a929dae389b68b93a0af8ba9c714cc9d2e57a2f4a52a47f1cea703f8d66a0c44d398f62985617b0d2dac5662f)
(k 0x3c4d61fcf11ace63d9ee4fd074358a8ca3c4e86cd040bcf139cb45095e4ec64f747aec868d68a90d29af23da6a62a3243847c35352f4c6a708eb28b63594e2b98a3f878d05379a9be37d07434f1399c6b1))))))),
(b 111
(k 0x44dc6535b8ea4c93e13efd8f91f150e33b9d22b92a4e94e3e82959adb14ae33f4f6242532043316ee93f43d9d26c93e4088fb354ab33fac41dcaa7c883c5ce93f8e24099a7e83ba748f3ece9294b711374a32409fa5f71a4c1b6f117cc5205210e3579525e95e2e0db788beb7434eb47ce1204c54781e2773d9a48f1f53a16f13385d20fed9204f12f50d0fe2f9b29911f2ba6e8c9d566a3)
(b 97
(k 0x1b6a52f4e30e75e972589c68ac5c46562e91555297a3a9c23960e4d61a8fa32b3)
(b 146
(k 0x555eeb315f0d314136b3ada1b1f051c057a1374cc04e7455665893b0701fd32dd295668b93a14f4cc04c55e9c713)
(b 167
(k 0x9b41d350e33f56d899e283a323143aaaab3464fb4dac4c123c9baf215f2d4dcc583a262cceb10e5bc4cc5aa8a941c9b4dcdb04b9aae24daf4af788a3c5d793a47197b4f5153709d6cd7632a3)
(k 0x1d68baf4c1384e92bc2f5266088bbacf14dce938d6207b59b650f335373a408f5bcb5e2bd3054735026def5b5998a5c96e74889a8c9b24d7a1d25ba8c5321c9b24cb11b2b497a6da0eb32e4eb1920e5e85ed6d153f9b636d152f4939489ba32db35cc3274e12bd4617aa33a4a72c5c70b)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x80060000200000000000000000000000000000000, 0x40000000000000000000000000000042028ca188ca0884010840000000000000000000) ∧
ClosedState 279 (0x80060010200000000000800000000000000000000, 0x40000000000000000000000000000042028ca5084300c4010040000000000000000000)) ∧
(ClosedState 279 (0x1000060000280000000200000000000000000000000, 0x40000000000000000000000000000842028ca108420080000800000000000000000000) ∧
ClosedState 279 (0x1000060000200080000000000000000000000000000, 0x40000000000000000000000000000842028ca188420080210800000000000000000000))) ∧
((ClosedState 279 (0x1000060000200000000000800000000000000000000, 0x40000000000000000000000000000842028ca1884a0080000000000000000000000000) ∧
ClosedState 279 (0x1000060000200080000010000000000000000000000, 0x40000000000000000000000000800842028ca188420080200800000000000000000000)) ∧
(ClosedState 279 (0x80060100200008000010000000000000000000000, 0x40000000000000000000000000000042028ca108420084000000000000000000000000) ∧
ClosedState 279 (0x801000060000200000080000000000000000000000000, 0x40000000000000000000000000000842028ca108420000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80060000200100000000040000000000000000000, 0x40000000000000000000000000000042028da508430084010000000000000000000000) ∧
ClosedState 279 (0x80060000600000000000800000000000000000000, 0x40000000000000000000000000000042028ca108420084010040000000000000000000)) ∧
(ClosedState 279 (0x80060010200100000000040000000000000000000, 0x40000000000000000000000000000042028ca108420084010000000000000000000000) ∧
ClosedState 279 (0x1000060000200080000000800000000000000000000, 0x40000000000000000000000000000842028ca188420080000000000000000000000000))) ∧
((ClosedState 279 (0x81000060000200000080000000000000000000000000, 0x40000000000000000000000008000842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x80060000210000000000800000000000000000000, 0x40000000000000000000000000000042028da508430084010040000000000000000000)) ∧
(ClosedState 279 (0x2000001000060000280000000000000000000000000000000, 0x40000000000000000000000000000842028ca108420080210800000000000000000000) ∧
(ClosedState 279 (0x80060000600000000000040000000000000000000, 0x40000000000000000000000000000042028ca108520084010000000000000000000000) ∧
ClosedState 279 (0x80060000600100000000040000000000000000000, 0x40000000000000000000000000000042028da108420084010000000000000000000000)))))) :=
⟨⟨⟨⟨(b 99
(b 112
(b 167
(b 116
(b 85
(k 0x1f44729e32a2e748b23b3ed25)
(b 55
(k 0x97bd51707d4156663d3caf0917f97e4788aa146d1f5673b0769f48523d6703059a7cfa2623b29cf6478ea579942451e309322c8ca0b27f23d668a94f13)
(k 0x59c7531123352bd2524aed1669ba270d06b8991314c6b1950986a4a57889a3dda6f0fa238969949114f3f856b331d332fe1a0b33f8fa3b1fe6b76a7c8c8ff11c374c66a8492a7d9663b94e0a7acd311dcb4a7768a7a1265244bf44d3329c078ee53ace1a7b)))
(b 144
(k 0x27eab2f9ae6394f194c44cd058ca630d3b437d1e359662ac5b1ae1a639221b9bc829da35a7c4a94e14f454b61a7b2e2638479ac751843b1b47f245565e5195854e15e8510357a04651ec81a9c0afbed3ca62bcbe5391e7f5992c245fe06d2fabc59364651856687)
(k 0x11737421daa3793e3d85f1f4850bc5323c9681acc9529c2adfe479ae4a8fa28a06076d9334af40c7d1443eca25391e8192d67310b37b8ea579fe6f9ba06e3d9d54ea9047dc5ae2cca77f882accab0ed59a4ad73a5b263892bb50d425bf070638c837bdc9f3fe1a18f3f07f8c9fe66acd1b25859bfcdf4394f15)))
(b 175
(b 116
(k 0x1ce9131cf12fc45cca48a1225a9173a063b9aa2c623cb47729d7e7b10759a1278a061dc6f1ed7e7f8ab23cb373abc5f8ca6f91e84a06f50b35865e25ad95f8e378c4c2bd0931ce33fcca48913354e3464df5997e9f)
(k 0x38df68c9ce4a9baa7083a3d15579ea7093e89837b657e1c683abc9f44dfeab04fc1cd1585be7b94e6691e08fb0b7caf334f127dc6c7048b64ffa59beaea0a8c99a539ee464594b5051191d9e2f771827719c4ac281a26633c43fcfe3e8ee66a7e2ab3))
(b 191
(b 97
(k 0x3f9527f98eab2540f6af1848e3f9be66acc14b4f3b45b21c8e194d63a8e93fc31cffa7ae24b063c5e9e85a263a9feed0ea32a1c767d8eebd)
(b 79
(k 0x165c683952b31f4951d407af28ca62a71357897e538d63a9353b81972249164873554f04bb09e257a62929da439d476bd)
(k 0x73a6e0e35597b5d929e25f9025b1fc7701d83e26329ac17dce3588f2fdda9a9bc1ff13157252cce72d95e870ea9b95e598fa4091e15e6f5f849aac8f2f4c7738d22f40be915e96647c4cc778885b8cc70473f8ff3646537cbeab23c3eca6478ea0879daad1945ce742cbebd29e4a4b)))
(k 0x2cc077194947759b8c7d2a4d11ac24a0f3a9ea8c8c6a7117585313ee6a17f313ee42848ff2cc633a632117b0a6284a327d9da3b92af43c56674a4a4dcb35a4a8c95553c59a7394e1572527c771f495204169184769f39c772ac5f3facca76c871bc5255455d455ee17a59d8c5b125829f61e292cd56939e7e3b54427ef1749ac0787dda4328fe4f8f62a2bd5a4a7344963b92d76331d))))
(b 116
(b 130
(k 0x73c662e47c75133343d8ee5f8c703b3dafce91dd2613f92b54f1758a7a4a3b3c46c8da571bce90ff49d96909edce66cb449daa6392d3650b2bca73d57e53d07364f512d3d98e85c9dcf0d)
(b 136
(b 167
(k 0x25a938ca76a442ba263daa41b496b3028bd4c63d8632a4ae990a93a48e29966244d544c89966a9194768716635c991c4b321694a2e91a3a3b329520a97fcfd259381db762623a89acd1781a7c8294f8ba1636a0e21e265487b8a273939e22529f45d2d23cbf29e06af)
(b 175
(k 0xec772a44cd329695e4b566e72544b62e28a0693a9e47a66f13fd1303de8a98d8c764a966aa83da449920e25abcd5969eabf)
(k 0x465ee3b18cdd27d031dc0be329ee83d8c0eeba25b9c5a5da35a7c778ba2601d95ebae721cf13b5662c6912950724b0553d2344dd31d0e73c5223a9321e31742e6e41d1748d0b92a060f1499323b494e70838eceaa9254773d82dafd251dc878980ee62d52a44cafc91bc50321d5e2770749d231273a932788b1a44eb2bccb171bb130715f967030329d523b1986a3a0689bfd3f2d)))
(k 0x10373a4a63cb4194da478d686b54bf3d44ed57619f689a4e36a070113f49ced1da2a1ac5f21c49e7e81cd65a26a89b75038086eb8cbf4261af1)))
(b 106
(b 122
(k 0x3d48545d073ec4d3752d32c6d018e028537471708d296b0c0e28520469618f61c651344da41ceb329ea35b5424e711d8e6258c2348d60e2e181849e2ae141d2d1accaab)
(k 0x1016eb840cae1929bacb3c49f0f184a4a3183fcc643b849f80aac41d963a9aa7d94a6191e115869c65718c4b55afc076d939e3a719e28a81dafcf138c7bb549f0d5969c225c561a10732b64c3214a5374a73d80cb036ccc4c3354f10f76194a55c8c32db30737440cf161c544ee1a81b8e02b3))
(k 0x849a2cd1c25494a558076953a896a72ac0d73d99675549572d6cafc449327b8f66f94a5385710383a7ce304ab34cb4f9ce3bc744b57f0d13e719ee3f85e3b840e0e9f6594e549ec18cca2b8de81a263da0e0cad7103319fecb38ce91f53e5487b9345b43c05b2b3))))
(b 131
(b 124
(b 97
(k 0x11638cab244244c69530c9935a5a79ab41ae2a81a1a9484a9adc661abc21a736fa4a7c8af459e618ead32d1d434d6bd1590acc78683b3ccf937ce62f55530cf93d82a21756b7d215c51d30d16b3)
(k 0x5e9268e96c31dbe539ec3f3cc6b4341fa628e9725e9525395a7715c5e9fe49a3e4c9522394e3d8ae6aa2c0e686ae64e5995603f45a3a339e7270df45a1a8ebd4ab1862da1a35859c1d158eb555a1e6b3485254a46b6598cf1))
(b 136
(k 0x2366a9ec5b08298d5a1c6ad4f9ae3d94ec33c4538e249cab549223f9e2b90f69393e49c9f2cd865c926558b322cf36b8ab3546f3cc9327ccb123659664a9e2869ed5ebf086a648b24d7e9282ca94cb3d8d68e8a932d0e1dc4c4eebf22c1270d5f8d61d8ee37a6243916d521af14955e0e6af2141cd5e6ba4c8b11257922ad3c43c55e54a4a8e9225fbaca19e28ec0d3ebd)
(k 0xe263b550330c10f3d1ed7d1ad1d435aa81af413f36af4c72ba398f622a73869e6bf6aa06f138c10d44956d5578a506b4e92b070df86926e32fc23c717a92a294fb4ed174e90a20f3b5583a9cc8b15c6f2ac8524c874747b71abd8e54824ef5839528aa949d3a421d168e95e868d6ab5c89f38cf30ab5fa3a355e67192a6313e7c9be4a90e8b32c3dccb5792a7b16d66e1)))
(b 91
(b 116
(b 155
(k 0x22f3f6a9c655abc2129f6e93a5f815e654fcb5aa38c4b60e9b8a7b5e2e653ecff44e4ab722e15ed53fd094f84fc5de25483b23a94a7ca913e94a2e4ad9)
(b 106
(k 0x2764fa4e3bb64f93c490c941cc66869f62fb54484d645a1aba8767b87b22e3b40cff22c9d8ca1d8ae399927f9ae7e13b8bbcd0d2ae123e4d9122368ee55a1707354a79ba7f96e16e6b0ec6d1c4ab35477b194f1710d64c0e5a7db9ce3)
(k 0x1b21ee96c5da2e71dcf127c232c9739e24f8910494f907649f62b94ee73c63a6b03fe76c9489163b95253a262e93252893a2e8ccb53f4750915c7b689d67a9c66abe4092a4521538734f896e73c4ab6c84fc5cd542d0740cf544c5f5bb5c87)))
(b 122
(k 0xd6a90ab8c9ea4e9aad12948773ab4bf35ced04b4d653c5cf57393e15a0e27dc6b719283a2a549ba16e8fb2c85295072acf5032c8d96d53ed27688dd07b64b2c353d4f735ca541d1506d969ee8ab5527388d527dc6af)
(k 0x36552d73b4cb107649da6b852b9c6b9167097e989d254b654e0ee116ed1547183927548fed906b3a5273d5ce45b443fe0e79b8556b908920e829f63e912ed65817dfe7da12e72bced0d6768b6459e6651fe3b4ff3f8c68a9e637d520ff9f994e9325a2718ed561db0706bc64ea328b255aa4f506b32a16769f674a628c9ead138d4eb7)))
(b 87
(b 155
(k 0x12d4faf5311ba6197e6ba825c99af129c5797ad1078b5c9f3fd5e2ad9a1176ea7cd51375f8f692d041bd5e1171db74b32fd3e92cb57a18d315394129cab1ba35956455663e884a4b511513296692c5d7a9f6fadc8395a0ca9f23d6e4a99a13ee32acd512d4fa830744d235984055ea71694b62e91a262525b8ecff2a67e9f1d69495a9da4e78c957ad9)
(k 0x1525295ead0d1538b67cae4cd1234fa0e54acc5594e6b8a75488ca9c9535da22d99ab70c63d94e07b53b454a3791912c309ec6b1bcf55b9320925398c6f15cf95783e56e57cb457039b7d692685731a4e7f94a530ad5b95e319fe4e9ad3ebd))
(b 116
(b 106
(k 0x3d448dea829fe7ca0e5fa1a6c994fb1b422ebdb2d6e6aa0a8597e86a4622e91355b222f217a9f7630a29f8ea64a1a7d9173ed0d7a9fe0a48f1ac249fe5f8ed0d42448acc9529cfb5bcec1c5aa2b552428926397e268cb23d633fcfb2cca75b8cb42c042b7328e717414fb29cff36d3c3a9927da6a869664b45ba1abcc5d71485310dc7fa79215f9ff03)
(k 0x7527ca513e95434df2b45d1ac198d62aaad4c50d6f9322e92a59b24268d61d9665392a13ed737d911ac920d6911943b254a740cea1179ab7df61acdf868194598b8da54b7ccd2645d2cc4b5665394ad7a7adc11796b7d9685a1286848cb42e8d67156845e5b27474511be8ebd54ed1))
(k 0x1ee245bec921cf91f68b8fb8186d548c68f9ea9194e024d8d3ac93d5a2af03aa55b212ad73255e4f94abf1929f8262d73fb2c1be9d65b451e03fd8d5e668c6cb4a8fa5483ab747d0dd86c1c1d2759ab454eb7021dee7f5b9925399a12ab713ed76c85bc65033fcdd364f1324232d5659ff311557a8636c9f723246aaa9e3648f969fe53c1d5eb3)))))),
(b 110
(b 144
(k 0x10737c102bb32b5c5d21ca30c32559262ab430d625fa168b8d72c4a321e02789aaf7143a79ea8f832c14c3979fe0a57690f177897e4a820a51a1a94f548cff27e02cd13e4392a8fa0e27d8608118dee36aae3ba1c8b494e141c3ea7c952c63a14180a1c9530e0ac108ebb495999ae5f850d035783a0a45505709693dd414f5154c52d0a360992589324a93f1d4660303)
(b 172
(b 168
(k 0x2028da775322e6ea3646ce25f92a51ced474abb0d034335c8ba2a8ea42a1a760eda5a056354d438dae45c65aa0aaa8e99e19f714e97e25b3b4a94713)
(b 178
(k 0xb8a54d733ca350446d3e489465fd557913e8e99ec512d9d8a8cb5698b9468a88ec5e8287)
(b 198
(k 0x48a546d1945593e43ab47f0aa922479691d9fa12a991d2ae0ac135c546d2929d298a129197196b9ca8a865584cda4c92ad22dd04cae4ba3684cae543309052654318523328a3a1c952743293a992886d195031b)
(b 68
(k 0x5062a9096296b3d2305cc5e366ebb495065a44a3b8864c6cdd2b4cba68b15cccb4162f1d08dae686738dad71438aaa69189f21d5348ca320471a5873c74ed28e0a1bab939d236bddc389ce56a363f80aa992dc6ca32b69a60835caa9927c6333d155f838a6431b9cad374c13fe2f63)
(k 0x24592ad2ae6ba463a92a23b4382b9c82b04a9a868bb742759e5c98a374ea389921469d375171178d9ce5197e609553363)))))
(b 165
(b 127
(k 0x25b0b13f75b0e242eb254a544eae135abc852f42d2347d135366e6ac1452686aa89dc7cf54bd9a6a9fe286ff42dbb15075d3d1532a2651889a74816e897a65aaa38a3144991952a13782d3c9bc4d472e52352c6c1d7574751f50e964aa166e9ae899578a9573763703)
(k 0x8db7d1d2b4c328c16b1d439ae5d946e915ad508e9fced2eccd2954d8d9c274903194a5384ff3a5469f09535cae379aa194a351cd72553e5d98abf))
(b 179
(b 168
(k 0x2d54322c769629e97e5ac6c28d6a8ba3ae127697a6628f3345e363d4811c6ae2834927c872ee86cf13ec2ae2a0a624397701)
(b 178
(k 0x11f14a4f946773fcbf2ec75052a8d9e5d97ef713ead21cb896a5190e5db7425e8095d4a121a1a9519524bb678ff1d4634f90ecd)
(b 198
(k 0x2863ab3c254b63b9ba9f2d426ea76793e8e95a79870a1cad5a98cbb)
(k 0xa1d05534fcf53fd2346c28337829eaa9a468dcbc40572aba36594cf5a4df3b68691c5c287173d51f679765f852aaecf18c872ece96684ec5dba568296878754c630a3679765fa5ef71fc3849f8bb74ad25e7a899b3d578ba46649fe5db34cb771120aac927d325592a519764385c59f1b264bf1bc7527ca321cbb3b81d5464cb3c6f0fc632fc8714abb7b8b5568cf2ec9f06228a46a52559b63))))
(b 186
(b 67
(k 0x3a9c4304fe991929129427cc2408ea529372d4cf1dcad39c39e026b9d7173046b94acd1ed3c950a72462e4c9ae61867a4499648cf334ed35d4a3052a5104de02c5768ba4392a6199245d9610166bb45d21ce71cec32560a2c737334b539dae6520a9b891474956082759f173249566921415094651d73840c5cd52549d186373b0c1a284ab3c874767eb4a126b99a505215148f5bcd732eaf13)
(k 0x16ab19826fc5cc93549ba2e6a88dc5cd5294fa3553745dd26491b3ac3ab3537ab94413ea3659ce6aa36a586a2c676cdd17354df589861151b6b994295d26b9d6305533aeaf13033547253d4e1314c93aa6e8d98222e70a6e6a8f446daa4052a5132532194eb1c458a36648626a8ee749ae512551352867b541d6ae64bfd3d2543aeaeed06518a953e7f))
(b 193
(b 74
(k 0x192cf45ceb334dd5554720a8db0c45cead70c94dd321927f2fccd4f976438d73b4b52ec873062f6314b859d2183373a60a6e9574dc6a9934f3763637ced35c9729ca38b94453e3611b5fb5cdf3b62e7aa5e7f95745ccd0a0b3e4a8da2e79cdcd5829944ce6e8294ba19c297a425f8cd484a5ab9ba324dd8d89f384df2fce735e2f03)
(k 0xdd466291e5592a649d419e2ac6c7539c7a39d926a9ba4a88b45cc91dce9304d5374a22fd013851b374cf326069900cb1b10b3ca382867ad5724a88db3cd739cd53a49528a943e88b9f501475d620ac678a766497229ecf3b4651da8ea6abebacc1829331851b404b90ed8e99e52a7b053fe069f))
(k 0xc9113739d60c2650f471679727519e3a9829d9ba6a92a64a6439e0a8fa36899ae649966e91d44d2546571a9a4223a6544e7a0e782b0cd748495318eb194dd325fe9f)))))))
(b 104
(b 178
(k 0x9f404d546ce71c64899a5f99243848b04892feaa950a521d82305254b58a8aa8c20eb94f83764a83cf51b4d56233602ed1226496a4390210f07384b139d2546d727e858c1d233f58a71c743a572809ce5f976409fa20445dbac51a48739cbf839c6d7)
(b 188
(b 114
(k 0x46d3e7f21cf13fc813a4e111b4f9d2409c23850e5d9ff1505fd0e36fd07527e9a6b8769d47135cb624cfe1c2932ec8b4897f07)
(k 0xc6b52fc38d8a648c935cbf21c953b5330509f6ba92ad89f224bf23a99a1a4664984bb10e5a9920e6b139ce9354896294a5d860c8d1d325c25f9c411c926285698cc52ee7638882a46718b89d41cfd518d75f862c74bb3b47322ca335cbf71a0408731b34935a89911d70a1c93494a36097e0b725594f534c2bc8d8a162ad3057691))
(b 68
(b 134
(k 0xe3334bf2050b46cf52e418d9a314b98d976719ee73903170692e4812ee36499cf07)
(k 0x1231fd3b1221228b904b98e947930b9589c4a183052b931c6467fa2e5cba4384b96f9021c2913255345c21e0eb93363b4b0875ca463888bae5be07fc5ae523335da5192b1b1165a97264878d14cd4948b404b91175c99292a9f1b7697e51821cc966ad4b927c6493e3b4e7929aa69b163b0506391855304211853271858b14c121ce25f88724cb1264c911d6a9627ab14bf489762ec87384a537d7363))
(b 198
(k 0x1829909f304c94491d35c9532533052ec3a6aa6ba0e5d92a6108ad54c6519fa5397e7183d6ba04454e96e9fe4fe2e4088b37c87126708d24f9031d10a3ab5e0eb90dd5898242976459027392a6497e709aa20ac522ce92fcb11d2a5b04bb35e0e91)
(k 0xc11a446dae609ba6a96a7090a5d993050d74fd0782a4661066b263a76976439c41a4bf83ae4979fe749922c4e9374e73062e21cc52ecc983a448d870a8ce2718a348cbf45ce3408a3a2e7f5c8709c48952c38a972358cb93a48b9be7199213d62c6ddb0505fd5e0a40b5c7b4f)))))
(b 114
(b 134
(k 0x4fd0c751d24e8e946c8b494f139d4a81852a4c75195034fcc4162f32fcf1499760eacf46d0122cf1528929d4f11cc874fc5414e4fba6368997e81bf417f492c5264392e5d8c31d5034f96b07)
(b 140
(k 0x4fbb45393e3fcc4df1da23a9337cbb27ca1b0d63150c127e36fd03f54f918e9764faca4590e1169f29c22d32899764fac5da7083ea9c9d13eb12058707)
(k 0x9330d6315304fd0c653a627e8ed264cf1fcf1304c521d313f4fa52c6cd30c9459ce609fa6787524c1d62e64a3a4598715589a6474c358d3b44c8b27cc133cd31326f93e4399e6583c1453873a9cb5132b13042aa7c0c71b53a9e70a1e3a132318fe9aa9eb16794ae9)))
(b 100
(b 134
(k 0x11d44d17515014250b47d371d6505251cd173a5134650962c8d494549181ddc68a95cc5808e24ddd2989fa45c774c4fd455051e6dd204828918b88ac5d1340b347ea4698a6689c6d9eb522e93a468da3e8991b27ce9245fa4dd2745d1b27c42a2e48a26e93888b048e4a5147d9a9bb3c9f25445d9a40a6e91a6301315c6bb)
(k 0x3846e898b24773f4dd82b3c48a54f13a4d534cc5224c32ec4a9fa8e99e51986388c3255c6c10c940a0a3887f2d59e6f9225197625e5125440e87056181fe367d30c911648d8fe48a54e9186749c646226cd47c910c35be5e38aae3e892a867094763324283433fd9a40a3ec33286199b2544d034ac15c6b1))
(b 120
(k 0x11b274828ea6484c60a713f4e31fc7d18e4e992ec18d2a66912ad1ba668b2328c21c275389ae23e613acd71a45111f93893d1dc65f9463299a81a052a27c37a3e4fa0a1029f2ee867fc54828a26293e70a167fb8d12b1)
(b 124
(k 0x20aa4a64ad093659be7699e236cf1becb02ac1491679bedd34d321241fca293a069957cbf38c9d334914aad49f2243891211689374cd76a462367d224dd6784b1c4cb071a487d91a6a399c6cf11b389ba71bb5323c4990692493248d9a63224449fc07389a05053a8c6788a2919124cb8d2ab1)
(b 92
(k 0x89a4e8a828313454eabb27c633c49971ac4fd28c7e8265fae94ce0a6ba8e8f9d6489020558aa64931ec6321cbb3864e718a1a047f3f4eb81871ac626b5)
(k 0x20a93994d724e829c23a8a71d5d2428fd6e88ba04318fa3aafc11691c54fd2b8f6e96bad49f0e93e8c66b80ae55328eab58a90a1127371ac4133278d9466b92256976093c960a3a90270b8c62875194a33860a19e7118c6b1951d74874a65af23375629d))))))))⟩,
⟨(b 116
(b 181
(b 147
(k 0xbace5215149d29d3f4b457b244cba4f90997c9526b95e63a7f170bb43c5fba8d693936277359f94e13f57946e527c0daa372a767caecc996a2aff)
(b 99
(k 0x202d94b4a52dc2be5aa19d5451323fa863aba4389ca8a9c62bc593649f07f1ec760b299238932f936e5969eaff2541cb1d35d5bba85f21c1d8c62b8be751f473b29133d50da287fb966b17)
(b 75
(k 0x15d2ed315d439576b294257888bfc953eeab0d059662a51d5766491a4f95e3249f44c8daacb44fe2696844d4b01394f527eaf3090d9d8952c4e52bd1b451ca7fa2e98a5e749b335)
(b 115
(k 0xfb71d0d173647d9fea2b94a193a74c04649d27fc5403b7f9d24e91e1315c2dcea4bb282ba3c5f0e55284cb95423895e9491d172d13fa1a5a4a93a648a9284e58b9d335)
(k 0x74dc50d4d4ff11e4686e439d2908be9d83951b4150e2a7f8275ca57d3d4115f173649dbfcb73a66a6301d476dd879ae72a763e91a1d31345c8d2bcc92fa4c0968bc76ba8a9922bd36749fe08d4eb951786a421eae536472bfcc93a66ab1)))))
(b 175
(b 146
(b 166
(k 0xeaa12bc851e4e309bbb4bb24e5296a622d85daa44b71df439c768b94e4b539455c6aa8934d4bb34f55949dc4289cd656f2e48538d5eb98fa1a98e4ecec45652908899fe72216af968454df2d1fc41c7596a2a5724c295263e8ea4ca7eb2a3)
(k 0x6fc846f4752915ebe977311c646a5251a272d09da7dea52844d1a949fc491b53b3352d38e9e9d1b225247a966e3293ead93a29473899554e5614eca308d949c651b1ca97accc14ac77a93e83a5a6c9761734f4ed4338d5e98932286992bcb94ce6e4dc994ce2717))
(b 97
(k 0x2eaa33894257a6aff0a1abca14a5137f97e1dd9299cb42027f389f64a9da63b8c5ca2e0e6b92c4934e8b155452a4dfedb1594cd17399468a93adf)
(b 160
(k 0x3aca72bcef3fd3752ccd304b91c65c84ac855945d454d50b4555e4ea676331c4cd4a58952db)
(b 167
(k 0x4c4a7a6a89a665d9921db294c66f7d3045c5592b82da3e6264ac2a70acafdba99ac29aa226dd542bc967697664a6a0770da9499234bcac298abcdb28ce72d12d2bd394455945ce656d1751a2adf)
(k 0x60bfcc929d2d4dc5295ec68993ad3a1c6af3aeb225ac9694ff2ed3729c2c6ff57a2ea997275d64eb2744cc71374eabe71946579b275976898e399850c4c712e5372bc4b5428995ea33adfe12d7fa8cdd3648d3ad7f0b)))))
(b 157
(k 0x96a6f1d2fcd94c5054ad2927e96c5cff2aa969da73a6a5552d3fc4a5da739769a9829bd64c907f8c55e9b9533f3ac9c28b378ea52609cef50d7769467497e7fa6249aaa6c9cf0b0a32769e4ddd2999925f9764dcbf4ccc9aaa2e4fcb126cdb30487a16eda0851a1d3511371aecaf504bf3265b01)
(b 166
(b 179
(k 0x2bdc70b3d42647596a8688a523f8db7aa4e9aa8ce74ec075518ee5a0a39c8ece2509c6147554b56d565b673a7c262af2a93eaa8de9a89f4de764c857ca5372949910e9f4841de5b5507557a169093e50e6e7ad8546e5)
(k 0xaab940eaaa976a319c9f85aca73827ec2aa9362fa26a34dd3172cb4f54f45f65aadad2b1b0a9f8bcabd3709bcb50bb6a8d5b72a1e98cd4939ca85815eb657a6a750d99aa7c2db0b2e4994c4962b6af9db9642ed))
(b 160
(k 0xa345c0eae518d435fa9ea090e8b96ea2cd4554e66fa825ba4e9490ebc872afcc9505452c4b72ec878894528c872ec738bc04998de64a7aa090e2871726ea321cc9bc93a1bc8715eab1d02be2f375056e0af9bc5d412fe86266492fca3aa99315)
(b 178
(k 0x51cb535099969df1555496bb45daca9eaaa9a942908bf275da8ea7c4695eaa8735b54345c468e73121d4f76a3ae52ba3196e1412bdf5764d8575a5414386fa64872cb414b67a1b67328c87595350e59ba72a09b628e5b431355d9d26fadec24cd412fcb72bd5d3242766a132b12bce651ce436cbf3993aa1aa8bd9ccbb28ce94d414abf399764e9d2a13b66301)
(b 154
(k 0x4dd273ac855541d434b50b05557f2776839a7d612ed555b54342e5a9e867256989179b9d555274c91da96a7e6b1112750e2ea093a64a171d0aaabce64e8736d9766484a69e8f324bf42db301)
(k 0x1f233d0476a428ba86938bf45e2a949d29f474287154a52139d45748bf76c2c17946c5cbf5557d7684c62f212fe5a51a5213f2bdb5418e8a1933178ab943b67243a5a5d9d221cbba08a0c5d2927cdf9e8bf1cd6b3253953eaa283171418ba72735f51d28ef23b4732fca32ece93266301))))))))
(b 112
(b 181
(k 0x286e9414d912d414bb46cfb24dc673a847d2c4839261159ba9ca125487275c69a96273b1c4dd075051e5392a8a8954e84b60ea72747574817e02a32c4bb39d354fe2ed7)
(b 160
(k 0x37d1b2364050d0a75193aa0c55b6839cec74fc8bb5cb1)
(k 0x4ddb68fb3456dd698b650d3fd0f4547f9be4348d36c7b2bd8e415b25f9076b883ba4fb4dcd7474c7254af3c4ed365c70b063cde1a117539e2518fa89b35b6a09d677a0e1770704ace6263ab34eb43dae10f1518c25ae351a2b0d324b16f93728c7d05940a54a941d1b304bb2c444cb171a2e549b63eb5c4dd1e4ea0e4cd7658946226839b6651f50f8ba85b301)))
(b 114
(b 146
(k 0x1171373bc752769e26cd9999318ba2b0d2fc9914aa08b624b0e7caf2080a86f2a55f9b20bb96a3246c062f071199fa2e2327345cb1809ce909178e8a9868a1c5d554ccbf8abd40caa12c49b6ca1a8a88aa14a9115589d586107aaa1b214d5114b4e746426e869ca0e6da5a50ca4328fa5097e3fc554aff)
(k 0xfe508b1254fb26ca18c97e9d2bc31e2a4d942ff09d50a7e588ea4d99246b34c10bf8387798c5793a9521cf17aa2674b5c27dfe7494a22a9f4d5de044e82aaa1a738093e8a9fea53a4b166b6c879364150d3b49f6d95283880cc4b136c7d27c752a5ae127ad97683a32750ed7fa7c1769d769620fea54c4751c4e126d0739c0542d9))
(b 106
(b 122
(b 144
(k 0x10da7a3c137b2c3602339e24f8da7ac5c72a748cb244b53a369c28f9e27a896c059210d64a2f013b52a73)
(k 0x405c2632a511484eb3b51f3c4c943419ce59a89d4999211ee57387fa7dda5186b19d0b234a7a8264c043fd172361ae539cc445d4622f01399fe90851bfd172c545869010858bb950b769af0723e14ae147e824a9ba10d72c1cf58b828d0a3f8d2e527424e77728c2a53bc0e2a31fd3e0fe4b4ec7128dcadd7f99315))
(b 117
(k 0x39cb5350ed80a1a259ca5db751528ce704c61a734d515808734f898a2b137283ac05153d4809cc9f39d356ba544c50d9aa8a8086bd5579768e58a9cea7072a549f1d5ba4e9ce709ae073808757292a4fb760e3b5273c4a34349f0e63aa1a87a6e789470142dc6a1)
(b 124
(k 0x4ab8c4da2a9694e232954d4a746d2127d62dd39cfb)
(b 120
(k 0x40562e107f2761a8c90d5894e518491047f2a44d7fb94768492048f8f97293a33a32ff4d821475ac8d2ff275623fd151fc7fcd49fa2b19098b868286a9e83c04a31433e4a97f8e2e547b74fb038b650780810b157cbfcd91c5caa1)
(k 0x45c8f0754a9cab1454405b211970c05c68aa0ea13fc38e0a8a8e3455ca12796a331707523a32ff1192e87d9ff194c5793c48e8aa75360954e90a46d8c719cd1537d624b5354551938c8b9c683c047f93a248813fdc68ab95420719cd0780a2b412624e9ce45e8ab2aba9aa2a4d4e39fc651edd26278a324054f42ce53d5350e353cd31947896b8d318ba2ad7)))))
(b 115
(b 98
(k 0x94a74751fe12d7f9d5014d92a0a5256031303ad0602e147cff71b341d61a9893e9aa225055b2a50745c4c68286a2e51b8e02d9)
(k 0x3a5013959a95264275027f9de7291a499be6b932394c91c41d536719023ace239a744093638a2a7293e8ca559ab102fc048d45438e023a98295668e221ae503ac651537dba4650d4c5cacd4da947f8389caff2fc652750f18536829ae15c8145c65274c95886cb9519185174b50f37d2aa9))
(b 107
(k 0x9f86b6c3c6024f9fe7ab8ca91ea454e3709d650952349192750d10786a868cb94f146b1c3f93a4292a152e5384eb3e4e93a886b94ff2a4e123a8693654b64df23a8aa1a7aa023ba7e759fd024cc205eae528c71384eb3e4c73c51ac335c0eb3f6e9f63892a718734549d26c710eb4d9c64fa559a7780e29b3a9024fa55b2c9)
(k 0x949469a9ceff45c810ed2659a21a7161942102e532422701989ca07389a6e98c049f3d5c62627ab949f8ab35071c54a6b8e535ca329ce13d426dae7a8c672b64c939c9327d52bf))))))),
(b 175
(b 136
(b 111
(k 0x102e30fd51a2a8b8953fdc6e12f45e953111174cdc68a8b34cccd989fa84c043fec669a56c1a76849395b447425454c62f071094a8932dc81174859d93a47d398b837cd7b6cb53944d1747d1949d3507776cc5c6db)
(b 146
(k 0x5e51798b9c9b91e89a5e4093a2aee38ba13011c63c92a4ecff61a3e255ae8bb6c57e9659a525184e53776a7b4b8b96328dff07)
(k 0x1b6bd41d1713b6da0f0938d310818397a589c63acff2041155232a6240a75b670c9c9c97a9888e23db64d8ee73962153110e32c552db257073864e751b6718db38d4f4e8e66694629eaccb52f5e5190a332cc529598db0399bceae326ca3455290d6b7862619824acc4c599883bb4db2c6047dc6db63839b72d43c83c64c58b90736cbd2c45785673a6a9b062ca5fa83a2e33a3266a2e1301)))
(b 142
(k 0x3aa6c98c04a92d44e8b9cb5f669ac67fa1e82b8d0b27d27071a54b95a88bad5be948da449265f8f222e4dc3d153f59a0f7191d49b08b1ddc66697eb549d0b57a944e50f5ca5a629fe1d4b527d9a8a82e9d4b522e7fa33074555edd08cabd6616a54bf53136c8ca6e37b8df67f85fa7cb54542d5f6a94651787adc4258a57a0e8c9a62b2dd43d31305097f9b6719beab)
(b 154
(k 0x27cfd6182d55e6fa2e4fc1ca943d6e4da4e42b5c2729f42d272d4a7a12a5a7293c1d296f94f21d1705b4fa4e5abb42a4b5276be36a1693b7c13ab59da2e956daf4b9)
(b 166
(b 172
(k 0xb530d27095d453949d174a5b6bd12d6195e98a5693a1227b594652910bb78bf27eb33908b57aa25aa162528b2fc9fb6cb6c6dd09cd2d274a5ba4b53901b4932d73a72a336c9f5eb94b9)
(k 0xab37b8c9f4c4df4ad19085d8dc6988e32f4b799a97112c52f39415edd4d9521ca2d1ec270459d8ea6f2957a5bb9c37a320f269424ed14f9c8ea8b9bc36a957a0f249a325aaf56e2332f2dc8142d3349cbf61972db))
(k 0x3b44f92d23c7534d568b93723d0945d6ed72ccb939c4c65a2970149d0b27d5f7697a84b7422e812bd5628cb345d7a5cb9421edd2a49d254b72f6b65651942452eb2a2a1295cb4d310196a168c896aadde4d9664984daada6d78389f2d4bd43c4ce26a7811d7eaf839272d1af197185a8d6a291d0934c5b45db6f1)))))
(b 167
(b 157
(b 193
(k 0x4ac9953cef17ab70b37088cb755e7799a5d14f779c6669c25aa042cdc64797e57936a50c37796a59a1274a6e4a57b07)
(k 0xe94e52f4b51b49d374ccbf45c2f69e8ba6729057a05c617add22e0e529d6709b741075af5b67094a2dc812944ed9a5ea6e99a1f13718ef09b579865ea8eaa9af2d83d644642395e5fb5cbd839c215f41274b72954f4dcf72f5c62332938c331cca36dd144657a7093657862a77412f4a38399b09))
(b 154
(k 0x8cabcfd3bcc326ca93849d36c1958a28db643b64555326c90923d6e4398abd)
(b 142
(b 193
(k 0x8cce48738ca3051add3a7ca0e52902b5036a6cf95cb148909d2cd0941dba529163692a5b843d0a7d92ab371abc4ea72579c65283aba48f265092952a60b3453e366d9021b6dd4e9824a83aa8ce3255075997360e12d9)
(k 0x27287add79334365468799b553dcc5084b35ba6c9525b8aaa129d3a4cd7e9b72b0aaa8d6a3793a849455050962adb072f227275719b61ba9d3a4aa8dee323cb336eda83a2a09cb8efb790e33d90e51d5451b168a15e9b41e1319))
(b 136
(b 193
(k 0x93a74814151b4ac6551eaf9c6b89ca94d3c82aa68dd0426c8bb8c242a6815cd29a09298494695c1d33045dc4a3574cd55566718aba2ce321d0f336820ad83554731245b8eaaaa8ccd46e6713)
(k 0x4cdc67509b9953d2f5c66d95251adc4e5fa5497a8bb141bd366683a8ba3990eb3518255034171d5418332cb56e62ad62268dadc8710f554ad2931682236b784c1c59e5aaaa8295a522fae345d079c84a51f4f2529cac717575551374104da7682949165198a314b758e2e47b682a53a409d51708b71a2e51adc28d52c5a28b73161319))
(k 0x5053d12d55a2e599ca5c97b951466e9ca9d88ca82dd8b97e94d14959fa94a5a8cc2414196df4b96b93b4b4a36ea5331)))))
(b 179
(b 166
(b 199
(k 0x1595f427d7e5885fcc4e13a53939a32889119a96e6b0de3953e2f90e65a324466a84a6c1de2e7c83e8897e37e1249ad41d37d8c9ee7e855cb5811f2e532cde0b76fb2cb54d4e92ad273b454e0ee5988ed37cf9394b784a2c6f96a9c97e2ccb52aebe445074e5965057d2c5398c86fbe4e19387caccab2f4bf30d6b205ca5b)
(b 193
(b 111
(k 0xaf27c2fc4f2deeaf9052be5ba6fc44ed157969026c9da72ce42f5f26f9264089351afadb)
(k 0x126f920519364e12dce915759aea17b0b49cab6d8b8ce4bf3e5cb6d1be7091127cf91de129c97e7687ce6cbf72a6c24d1136c261f29f126beb6d57385113997e10b4792d574447749ccb518cd9dd11364b715651926338eedb1074dafcb9a0e709b2a9aae88a729f2d9af5741f36d6da7365217415243e6d69ca326c94b83aae7090b5bdc5172d))
(b 223
(k 0xdf4927d395f53513c2131951a6a4f9ac1ca558eadb4e546232db4395a3e53e5b4445664e94a6688a6e5190e9c9394d57541e329b04f4da0e6c837d393296cbf4991e1c6b340ad494a767ca9683a3ea9a6a17b6b2de721b32d464df3f5652c66d9be83a527c9bc6dc26928b)
(k 0x3793e5fa229cdf5090de4fa160f961a7ca3aca229ccb42fd392d896e4612a0a22b50bf1073952751b6c9f22d353a4f9968529b25b41d6a9cd243128b3e65aa0a6b19))))
(k 0x11b36c5bc649f4e5110ea9eaaa8491643c1c5a93e599ca8c9a64da2eaecc42b31b5557d5856d2da5e9a946aea221cb07444db28e4fae36d465161dab14c5094da722aadb222a0a12ed4e56b1f25a2b2aaa8aa4ad50b5753d0b774aba69db626848e942474a12b71bc878c9190b37bd1d7f4e5553e4ab4263e37d1912acd2ccd30b36ea825596eb536662e1))
(b 155
(b 157
(k 0x15d444c12d5455b42d5076ec247f96a879a7311c63a996040b8d6a52c4cff3ad274ad370b52395e9b99707ac93e16ee327c71a945d2bc813fd1f3ac1d64e4f823b756a4ec1eda1375ab8c2ccba4f9569393a40b74b735e632d)
(k 0x4b57ed726d3127cc130cbd26297a727e9ce8d9b60b6c5d794ce63115a9ca16a94aa42129fb6bf53d4b45ba22e305b88a5adb8f96d5046556b3145c98966a0a2f2d4f44c5734fa3e7296d5ac260ed9093bf5b283a1261a166593d2d55542ccb49c873157aeb06ca176d83a268fa1e5f93d26cbd3f485b6e5273839d7b494f417f3d5b64e8f93e97c1d298490f27d272dc49edae74b53936e62ff))
(b 147
(b 193
(k 0x37c2772d6e9b6ff4f4c145d1f44d073646f9b213ec10bd4593b57cf94d92651d75351ec42d46879f295a772d7fc24c5139424d9504e9385354d8ff46d515167a384ef0a3b962e7caaab88b5dc6961f2e5a9bfce996c6415584b753624e8c975072a4cb1c477a7c4faf65a85982f1)
(k 0x2d9b235c655d424f13048fa12889270b39ca12939d36d8ca6c1b33d8ca12969e243d111277ca7651b0b1930449eba96c25febd0eb127a4842d467cd265aff84a6a8992715584858d9537aa6bd4ecc31555ea92a9be5177fcb53551632db0b6a12ff93a3ea2a36629e23fd3d58445dd6292f928d550b1af546a5ad68b96e9d9876d7f9d31916d55a4e5ea2ef10a4c9dfe78851a76ff3ac753c51f8cc265b07))
(b 191
(k 0xacbfc186ff6d9c30947d6108775883db5092a4bd02dceedaaaa5284b6dfe62c6447d0726a8596aff3aeaafd12a7798a1b6872fce9187112bdfe8986c9feb5465273a4ab44dc3310c32ac5b1d49b8392a70894c1ca5384752cdb65a84fca52b5e99af1)
(k 0x16d7ea3284a62d9087ba5c684bfc2da9b7ea327fa5288aaa8498221eaabf4c146509989b6e12526b9527096a66a125ebc47f8e113598bfcab2d51f41cbd889ca629d63844738cbd25422eea88d14e546c16672ce5ff318c8295314d952ff2f4629ff0747e133d)))))))⟩⟩,
⟨⟨(b 121
(b 167
(b 172
(b 211
(k 0xb12e426d9259a12a085ab1cb30c95aae6be2ccb1b896c205564e94257cc15c9b51d1097e93660a3ab89fc1425f2756a61936b8afc2adae5b84b612fd21cad639b2a3)
(k 0x1416e9425b95663bb4a312d51a82d74a48e8b613bcaab5623684395b1d37dce948fe4d86badcc71ed47190b343986509715197e5a98228dfa4d91d424c95053776cc410e6b936b5125853f4c31b5295c6ca0ad6b9c28b8f5433947f3656228eb32dcb12acbf2b5ce1418dea48b9366c993654b5131baa09cae74dddb3d))
(b 165
(k 0x2dcbf14598aaab31560aab1df642a8e566e9865c9b259a6e9ea26e110998a268e8bf4aca5364b3aabd44b4e15b99a639667794a55d0b4750949db2eb)
(k 0x3a4b370dc4166f170cd4ed2266385c947192d4b11665cab535709ea72a342acb92cd19709ca7887ab5cc92cc16719aa9929aa2e9eb84eb29445cc95c827e7b132ab1d59a324e97e51b66b69b10e2cc872acb9285137396aaa9d6608e139c75889acd092fdb274860acc9d425c27f9a873c4dda076c4d665a97e51b64e5375191565996a51b853731)))
(b 155
(b 172
(b 183
(k 0x52df258b74a128d1734c9f38cb70b1a089f849b269a2ed708da1aa25593e85b1c719b29ba16192a493f4b4e52d4de8655acc1fd3e5295a719ba739b25893d1dcb14e4e31716c94a55a7d66e5)
(k 0xbf4e42fe8a1667c90218ee32857f2124295a4f094c6aab53c408d6ba4eb126c93b2455a4eb2a56a197297a368ba7c7b84a6216693d7cab11a599b252b96433d0c75f9865c9565b9ae648396e3313f53e0b563a34b9364b70c75ab253727de32d))
(k 0x286b30c64fadc7723ab139c1314da7df29c89b5f9622fd2d7e96e73bfc7ea5e63a86739f25f96a4dbac0ab51c75ae6495a5a8dd2e4c92ad3f4b5360a599cf52b31c102b35a96e55a86156d789cb426ed75b9ba93a8620513559b216aa5d3d3d3034359c75c6f1))
(b 147
(k 0x59b84ab28cf10ab70812d3e8cb84f559c7489a6a9083fd66559732d1873d8c85997263b84f58ea345596643ada1ccb92de5a3d8a12ac8d1f22429ab0a55a7ae1294d9464fe43accb98ecc415693e54e57c9d2788b3055be67a3d9264e94a5395a6f947192de5a60864b74e5364992751730ca113d7c8f27294a318fa47accb728e3b07)
(b 131
(b 183
(k 0x8baad8e649865c94af508b6b87aaaca52b58e6c9921e4b3274c930cd9294a12b53f0709e5688c9ee31a0aaaa7a9b284274ba6ca7d66519135d5311fd074f55507f59a7d56e1)
(k 0x61afc426aa156d72e4c3284a327eda52a6cc70ab70b043fd5631c5f972e122cb3294eb365fa649866b82ae7259b84f927c7c95a619465c98e45a53078c84dc1de32d02360ea15c93e639924e94a13f073e4bf384f11e27c9c26490e529869b598465af071394d8c6718fe5fb842360e70bc5573d))
(k 0x173074c49b38c4d9b25296e78c24385727196e810d97ea0e6e93e78a7445d368d9ba5298e7c962788f93851f3c5c60f952b9475274b13660eb3)))))
(b 157
(b 112
(b 147
(k 0x3dc9d3fcc73bc6156d25a5a6589fc650f9e9267f096afc654768e3fcd98b94a64aa4c125b07)
(k 0xf71664e96a74b8d3141cdb0b371b6409d7bb8d0e12a9fcd56256a3277a1e11d4d69e8c98e89b8cdb232ef43c99a32899d66ba62cd2666da6238d319aa0ed951895384d936c7d063e153571a1cad5ac045191a25b1326ec72adc6475b6879174dc254819691255b8cc94250f5a88ea7c27e2ea94dc1fd1750c1c45d6adb09bacc95206661ec9f5096ae36c9feed))
(b 124
(k 0x11d1ba748e6f74dc8eb64ef465070549c73521cad26d2a233654d672040ace6ae32b63ab512d3667214b45db23facc9d31e3a7c97ee715239d5532c9f3e5666395616d173347f3e56ad30294b325562e36693e4d825a9f5cb748932cad10726e829a9963f93e2b49b96aaab3415b213eb6a7ab36982a466d953ceb174812943652a549028734c16240acdc6639a6549ed6aed)
(b 136
(b 114
(k 0x4c4d72a4a51824da1e13f3d17e4d9532d6bb9c549370136c10eb3739263fa2e8096a669631d1495a9365292623a9b1670143d2d16650ad51a27a7f5b51116959c749322f2d36d3eed)
(k 0x4b4e74049b3ad0f2c4c12946e94a1db334a9524e8b6bb4469ec932a542829a6b520e73a1ea2aaa5aa6a11a7b4251122c9b4f49f768a327a98c3ced4d50710f3b5c7174660208d27d96ed4c42868d4c50776ad4a926ce70a3438c615d17838f66685566e4aa1c2050e50a86a571b063ab3))
(k 0x21c9924c38dd252b34f703a556c12e59a7b887265355ac0424d727b98263b9c5493e5984f5366698eb896a9acc54ad3))))
(b 181
(b 147
(b 112
(k 0x11780b846db65073d4e93fcc94f442551808d95b4d79688bbac6323e3a20a9d11587b6475b5cf99e9d264a7c1adfe8b9ae989b683a3a7a992930d754a0e6c94663a621498bbadb6749f27b)
(k 0x136a7a1cff34c4b5fe9ea3a9332cc71ec4d94e276b328cf912d7c972ff4753ec3101bc9621de9f1ec24ab4b19d94a5483da0e8a936b32c54625ac34f4d70a7c04ff4f94e0a5afacc9d34d3687475728bb6413e815598e49843b2cad31c9f5c8f611f4a9f33d475621d4368968b8b67ca6d3d184259363e4cb23ce9969318086992cc33e67a8ea7c4b9524d9b28e9ed66c9))
(b 131
(k 0x52a1d3d36d5a7191a3db1ca9334b54d413d3627e632a44d672889558ea6d26989166dae4469868395a5496a13996b85726db6416ae38e9263d826d52b324ce92acc709e96a3aaaa7a3dad6722e4b5476224591d2727ca7a71a0a66acd3530d3ec9)
(k 0xf964ce58931ce90cdb69f2ba98931946e10f92dc9e9c9b63e421dd339554df70a4c35c7b5aa12599d658856a7c1f68742517b8adc330c3454b72b53eb126c0b6a5274b731d0eb570835d3e8badc9b1eccd16557d72b52c5091cdb25545f0e30a89d9f3859ca2e8708d1cdc2b11bd9301)))
(b 193
(b 97
(b 136
(b 119
(k 0x1730945cff34cbf0e761a1e889467ea7230a9a9fd2d32d5541d174144db4e3ab3)
(k 0x4747e50acc0fec337cb78a8d65f8b6accb744521969ae22eb38eb9c39d3d4d91b96a6a65a222d30739e3a1fa8b5b42a626999432d0c282a1e50a671d5b8931fc5c60e73cf51107fdc4da8babe4bcb483ae31d5cbb429e99b5ca15b92d4cc7f2fd72aa94a669922bf2d15c87a3a7f0d775a668291ea34e4afa0e71946aabb5155994f01))
(k 0x39c96a7a8e888b9ccb47539415a666accbf40440546b72e4c101d50174b059a8a880ae41fd865ba1287a22ff166df305ce5381427d6098e43992ab02cbae3aaaa729ea1e50acda6e1))
(k 0x34c39ced6c9d6b93344b5b2539ceb731cab3d4222df6494a8e9d612acd2dc3ba7288952ed324b96cad4c1))
(b 136
(k 0x39c1d350b3aca6a7e859c1cb78ea2258b045fa0e96a4288861bfd5f1fd172fe2ae70509fe2a56873c54e30863fc1d667e9153f5173acff1ba59a36939ae8e9694762f075c86d2a459953173f48ba0e7f9fa849fc30942e35bbb44857e444e346d6939cbf2728e9ae76c1d66d3)
(k 0x1ff4b414cb59b4c93275012c4cd2dcd743c0aaa6e12cd60a2a7f87ca22ff475ce09b55b04bf07d325f287996b3699fae13bce5)))))),
(b 167
(b 157
(b 173
(k 0xa311957a5aa78ef4b519a1b74eb141839d62f52d958a350632d7)
(b 193
(k 0x95d54e94cd3753cbd295070af44ed699a9f2d1728994a838336c271a3c8b57d0444dc695902a7a665197eb5286a79d2aeae2949725794338cdb26cb522e8319)
(k 0x58d133dd1b11657c6417eaf83a3240b5c96a324e946e336c226dd57a9e5e9d683883a6c9f1cca396841d1ee32fd6a1baf743d5536d071ba52a9e75a0e6dd042f69e9b9ae4095e0bf6eabcbd839d72d23d642369fb34bd3de26859b625257cb42bdae6297b41838cd38d412f4db274af11e579ae198ea3590f2928e3345)))
(b 154
(k 0x6c9accd43cb508fb6af2379b2a1cb43590e4499a6ccf4969b62129b21db20a384b5c875e96b550b34e9ae5b85eb5d432de126699319)
(b 160
(b 146
(k 0x51af5312cd2913141e831b13d39966aeada3591e9896a4dc6f6053d5648f2d6831519a9da524a4cd39e62a2847e3531205734fc9da0c64b194627b157c8af2c4952ae73170d798aaa7c9468b8b8cbd318c96b09)
(k 0x9554a3638b64b72e4cd2ac51e6638d5e89972669f2b30aacacf9465b65995ebd1558aa828ca6216e9553d1b4c4db31533478d95b4af2dc6f334c5095aa99a62cc57e09facd549ba268dbdc89b1427eab312631959898d044d53e3999a51d542b571ca8e651c6612d7))
(b 136
(b 193
(k 0xcd2bc23729509029be0cb8b949538ca30af6e9ca4a967430e559895a7d292fe12718e52ccbd254b9a8527a0947074cc5ee82b5a36ae93a64859c3d6f4b46b46d7e5184ab34b9274c9294a928cbd46e6713)
(b 181
(k 0x62a828f22c4ab2457aaa959464498a9d051d54eaa0871df54143a523958a15f294e42ce1e519d52b152599428717ab1966c50db1ad0f2a6f07298ece439468b859c1d8a166af254a3a1d1427eaa8b98aa199b09)
(k 0x12d5053d12d4f6b21465ad868ab6de4a08b32f57b5bd1b3745ecb6c3430a8a736dada3696a8ac505988e9bac8e6bc82fceb594f9425198a438b1284b3254bf28cdd3797b550506b23fa19414385e9674359c1d536458af439425ad06c22a4a11433d2fca3628a9274a127c4fc24b51cc6b966bf28eab07)))
(k 0x2f633130b34c94261946514bf28d314a55e11f2d5042bedebf12db1c24b311e8491659ae5ae4a50923c812e4a30af5ec5dcac5)))))
(b 179
(b 166
(b 199
(k 0x37abe86dd2cca12dc57d556ea1e50dbf1139422c716e8df58d425e9722beed38d6337dcb072dea3a1e9cac6ac972e90e64f9c66f8134714f9668cb74e32d8dd37c9f2f509505166989696645b753934d6a1ac5b2ccbd2c49b272b5131b8a2dcaf9)
(b 193
(k 0x936d90274a227313e6da8cb717e88aca6d8752ad466b09385956659ca3b872dad07464d94e53e5b1073e53e74a6a519a609fbeb757e9b0e551d395265aadabe2f4ab2cce50ab6d9d2d3b6872be45e986db366ba8b222548a1394b94fe0e4082393e88912dd394bd7c96e3e4a52aca9204a12dcb928db6b5)
(b 223
(k 0x8c93e37a8c4f86d9bd46889ac212db2fd468885eb6cb32853e5b1398c86fc1ce9465754453913ebf2da6a51a6c284f94f96e2857e28d496d84feac8f2fe7288ad49fa5ad5a960e92dead659ca129a8839f2a13a4cb37cb12ce928b)
(k 0x2b29f575113a4bf0bd83a165f851b6ce950d118490e4dcb427cbfaca82889078490eb50f9424398d617b072db6d894d48b50cbf969d22b32d5aa73492827c8c33e55596a6b19))))
(b 160
(b 111
(k 0x28eb3394a3334bd14172a32396629ea7ef902fe36d93e4cd5997a2ccf9504cd2f5cb39)
(k 0x8cb6d090f96bcc4af2dd1150c3deba23a628489542632172951c4bd2acd712a23cc5a76d08fa549fac86f2fd5d27eaa1a6bf364e598a128c89cb4c45a72f95542876137ac44c5a67baaabf446da9b1352fcf96998612ad32acbd394f930d390b12555e559ccd62cc40a669c9f259b5c2f4b3c8a8258986e52d8236e369acc6995e84a8261b945061298888d15316993e7bb5d173d))
(k 0x55be4bd0f96e916b524ccb274ef34c17eb542ce5aaa7a98a82ae8a0c6cbfa18db8ca222629b141729964fcf443cb4a0a12b583b651f)))
(b 155
(b 191
(k 0x11b50e6236dd637c44293296dbfd1f1494fa8ab096a8588e52511ac9ca9e82f59311146ff45cd32feda05ee5622c945cff5066307044efadd5a9ae939963d82069edd36cd32d9ce88871b5cbd34cdba285e9265b1ac8f12ca30b6cb05ba84af7197a1c6a16d9d6409a6b5ac8a132c46dc65b992166776e902b52acd335c2cabd6ea2269a7e62f1)
(k 0x444d93acff3c41fe9f2fe723c420f277fa868d9e331544b12fe121e2bd88db48b1b6b089f78b0aaa9413ae226c85ea2cd93ae123c51f44cd91ee635d064c9e0e5f8262e527df25b97eff94a3650c49cbd2adf2ff47d1b364939168fa368b845a2f653f45b4f97f07849cf3d04e5ff6d5160e6d97e1d65b3e5593351f3c4366ba839a7312fe224c49f4bd1b22cbf4451f14157a625ebc4d93ae12b5))
(b 147
(b 191
(b 193
(k 0x4245ae4e1f2bda19caa794388bfcaf4e51332d1f1b2648e93956d4fc4ef2b5522f517fc642be868993e999f217e47cad074dd133e5aef1)
(k 0x7ca328b95eff256f129e2aab6b963295a7aa4ab28887caf612759ae22759465094ac87a3284a5693b5de33f0a1556568f9d68885b9b30906baaacaa8a9208ebd4ec5ebe4e9b685ae92bd4ee128bbfd458cac2db0a17fa7ab08146db50936ff324cb23ce9050af4af30d473e5fe74db47cd16326b87fa84af1accb11e5eb5de235d4928458daeb78d65091e9fc642aabd7f9e3272aae53a61307))
(b 199
(k 0x22f3f4cd632cdfe759eb11394c6872be4d62d89caea9f91c5bb6939544953a51b10e05dd4f99888b45d3f5e49d324e923e8b19)
(k 0x11942417e2227f4157ca345d313e63262d140493c947197f93a9a89f9bd414d5119897e78ab2037af623554c41865e9d24fbfcf1aac244fc8e7f9d28ba120f99cb74e546c61993271f25ea6a9fc24a335ce9aac66da9b22e257553d4f102ce7edd7f9b331888554c31ad368fa9257946ff3ac5e936aabc6135d)))
(b 191
(k 0x2d5556cbf4aa9fa74a0e9eadaff584c547ceb07fbe5316d97e2f527394d783a230912a3e4e9278ff88821c1d351ccb54f850a22ff3e4bd3a516087759f2bd2e4c34a4e36dc6427df2438a1618f2409525c8ab2bcbd16c03cd8c8e8b559263d91e4d93f07087caa4e47cc5aef1)
(k 0x98c44f109cb6e327882557ef53ac4de526dbc4ffb69d28b11b36d31425ea8c93e7f8ff8893146cdb789d29b059afdfa84a32669e2b51ea2733f46cf72728da7e589bc83d14e913f4e56583cc63227c6b847daf394fcdef5324d909fb5c9f52dea87a6674cc4b58889f444bd3fca92c51f464eb1433ac9f4657aad98a649fef90b37a97a559ca3d4ab27ce54596b0784cf45b))))))⟩,
⟨(b 106
(b 89
(b 180
(b 77
(k 0x8d882852245109618e8dcc4fb04658d35151b89bc34fb719c2551c410c7b08c7321caa258f1559261ff314053d4d425a37155d924a9)
(k 0xca35a36b72a40d63309d8e19c6b5b9527093f3dd2af10719347b5b98e2b9c21ec730cd2a54c041567e639528d89fd8cfb31c6746c124e6b3228334ab3c06e7b1fcaa4a96618a551ec4b09ce6b1063984897d91b4a89220819eeab733d01384b11377890e98c6c9a464f12ece24f))
(k 0x5bd3476996f1364106decf2c4278c29520e3b9da709aa4559ea28bb256025892b49c5992b1f0d9a7a131b3fe9a490fb138e28da12a329e7d99e549c278a120974f8d882236f34a8cf2c47308c77599fc19d6e638c75999e388a0add2ae30897687f5998e268e24dd2af9))
(b 107
(k 0x2cc4e28e2e559cc2693a659fe4f3cc930920f18b9553a5591b798f1599fe39845c56551ac732ad8a7723279a36a0845c9263155667f8e6166731844f18d1b1ad8a7f0c5a89f6659da314fb7f92a1fc771ed660fafb3b4332ac4112477064b325424cf41cc7b6793222b37125e24d11639a6a868ab1dc6b28dda41e367db162e57)
(b 125
(k 0x249dc5b98e83822a4f1de76e1389527dbfc95096c1d6e475157899af30a92550e2b98e1528931c7102b9265a25b314fce68a8d69578870a8c7f2dc952ec248aea69ec1ed2a4398e73278c72246527e6aa8683a368098e712327b8d6953183dcb4731c495262a6a02fb22a7fa968d85bc1d1b45449bc54d96924ef17)
(b 71
(k 0x458ee733ccff2dc41d41968a37f99a7ca367981353a518e72d10e458eeed46c7bbec718bb1c46e2a839f284915194872dcf72ec7b99e2b9ce2e95)
(k 0x388aea30871cc57458fe6aaac1cd098a9ee318ce3da549d0cd6792a8a88abc516b302ee2e59cb51b5593a639092ac653fcf352cfa1f2ff15d41424f312d4eb1c7d9388fb8c9d3fc1e2b3ba839a9af13565a0e6ab80953177b839974c7274f33fc492240970921cf3248f121ce62baac5d9e267a022bace2a77)))))
(b 122
(b 121
(k 0x78c5cff24c8f1fe0d6ff4cd22598b371a32669d247a1241d1b425f22c4ed1f48f2b28ca6a98a4248531769f6479ae2e9f1068ea56399da4386e20eb121cff073588ef2b56c7123e2e9d073a28a29cd6284a5a178ae45c7d1cc69418fb47815d314b61b173ec2bbfce923cd6a3)
(b 127
(b 69
(k 0x11b4651516c5547c1d2a796a168a9f6e30555b8c69893e8f9664a91f4655221cf118d314ec5cf311953a368a92acd)
(b 225
(k 0xa32f2a09069d324b13cc3596254a5a418e34e99a4a9461ecb12a51f2149f106a38b95c4186e2d92a21d468f)
(k 0x64a9d4523c9d15486b8c51662868aa5bc5d1f3cccd28c4359258874c0cb321a35a628c8ea31b24cd5388e0e29f21a5ea32a7334b128cae798e6119719f251a9a39478cc870c98da1619274cb60e7999a8c9c22755f3ed0b3e66e192f9274e928d0b334f3958ac8f52d254a38f81ed625195c8ca1a7b9d2a74c49f1418396e9bab6759c23ea1c99a56ada96a7c7e2e4d)))
(b 124
(k 0x959acdf2c49594e2a5da31829caa636fc5c93254236df4ae06a08b19da3a1da4a93e3da68950bc6b14d1fc7c7d18e2e5b25a117b1cdd3b40dda208ba99aaa8f92a8ca4e26e6347d4b40d2712da5a2a93c1dbe14e632a4b13a49f95b8c41d1b2b93e1fe9f47dda53a3a910ff45a4e9694e8d92a9b9273a896c1d09a7827bc4b72c4a7244932a62ef9)
(k 0x1ff154ad1d45c9529c8724428e563c9f2798154d69f29c953e4313288cb8ca309f1c9551e0d643c5cdf24c6310e9110410e61959da28b8c790aa35a8d3ab7))))
(b 162
(b 124
(b 180
(k 0x33495a66bd455274c449d56ada56ff0a97fa065bd2d3711b208c222c99256951459a708ff54845aad235f0cd1853254a634f)
(k 0xab2cd3749d1d29c49d135596295a669ba9e475194854e08cbfd22ab2cede3d46c2ca367690646d4e47952588a59ff3b4cd37599fc455568c94e84a9e8ea6e57e366915f90a668d9d23aa6e83a541cd565e8e23e93e4a84faf4d6938d2092ab2f4ee29e3aba54b2f527538b333cb7254a91654b1f5072d))
(k 0x33425699749e606153923692262e99af54f1459ba5a7999a29f438cacca9096ba57a2491e22c872ac990bc9527c8f1dd66bb0a599b2b558ff44c8f2c566c522a7f94a549aa55b845491215691224751e4a9748106878b952990c4d532846cca993fcab266bd52c4b43d74a123fd099f95f5bd3753c2c4c33f3ae2e89249172f4ff53c8caa475065248ea348d6893851eb7))
(b 90
(b 127
(k 0x26b174cd3f5e9dab14b4c946c7120c19ae90e946e6a86b24667993aa731445dd289a6e83a3e3ba2a6293f4550b4651b3841fcc63d8e63bc5d0d0773ac7d62b3)
(k 0x8baf4ff08bd0d7af10b176c1ccb0a1a8e2e7fa26e9059c1d624f93ac546ca90f154ad64f91d2a49f8d9174254113d1d3c4632a47703f55b7ccb3160e1accb74b243b9d25e8d665906798ed1dccb20d1b6483d8ee35ac4cb21c834eadc08364c75961b31d3fd5653966e1))
(b 154
(k 0x53d32cf14e51a127f8b63f8f26584119c5905b438d68907f449e4a347adc95364a51e25b93a3f8b7275178d88d9e4fd4c50d53d5f49d1770b241fd6e2b91b49d924e843a3c5891ecf32ca32562ea913f859f6a79fe8f8156168fb3d1b384fe23af10f19aa8296896d34a9515ee98b3e2eb3)
(b 178
(b 126
(k 0x46d93152f4b30e659a36cf22ae1)
(k 0xb70953fb24a3274649c4ff45c3a5c68b96346d33125092ad15308ed7f8651651b4e826cdc832ad2d1c6952c4ff32c9d0b7b18a2389c317649aa2dc3893b0708b93656518e24eba5433557a99024c6ce312b71ba51727ee16483fa8e3d274c950419301d297a4ec5cfd0e94a91e9b962e35b9468919e1e92a3c93a137208f4d92480f52ac91371462a5eb3cfe13acf27cb1254f13862eb3))
(b 194
(k 0x12ad94dc6115f9b952b728c7122acd064cad9a8f9fe529b25488a95317144795b98ae915f4a992769626c97a389463b4d945cbb2dd520aa8b8e2ed598c91dc8332d1f294b366bc41174aadcc24e9b21357a364c923d52628e22a51b534715984c8ce64a569512a712cd9acf1478a9f68592d2ce2e7f9464ad1b1c4ff0c59ae1)
(k 0x2f4254b22085a12a67454413283ee8e79c5d093fce944946b723cd9294364658ba127991ea9112133175bd1f38d2a7f94a5e956cd08b27ccf599aa7088daac9f254456368bb84cf2cd9a71)))))))),
(b 127
(b 110
(b 111
(k 0x18dba853248d12a2991a64a8a31a221e47d2348faf96c90a224385f21e7a3fec23869298a1b1714a899928c9fe7abe41d8be1c2fd17d0698a32869fc205ae0f24091e3e96db2778aa74827d52751945d6e857b74d73d50aa3)
(b 146
(k 0x26e792148b01fbd51642c5c1d5ba7abe440507554a714f176c845b64a7528ea4289dc4c75435654751f6e95e779b422c957a8663791e4f8f5538dd047458f2d93bc85152a52b945465410851157ca74696c7ba6e7a93e578f51d4af8c854b6495214aea312f7a90a3d4c377a2e89a0e203174bd371438ba5e6544db24dd21565414c48d5251352898c4cff4354948541465ba7f)
(b 136
(b 181
(k 0x6db2a52619725490c7fb9c5057157cda2165311c8794a2c42e822ba8f21e52908b1c4c7542cf523537b893e5b2bab89ee08ec9505372196241877d05ce7f129259fea3)
(k 0x262ff0ff0d93d4c4fe9494e96a7d07435214dc25eafc4c7fb8a2e8ea5251a1a998c1c4d0d9bc0428f2989ac68d91397a9646e862066e2ab59505494dca708b1fa5ef799bd429e6245a6e415314dd1302bb762683a6e7fdc4af3688729c5727d6d14996a828b2be520654f90c7515d4648537525413fd313bd1b41cff0b))
(k 0x3d54342c9f2aa7aa6e5ba1eada7aa494a98986a19c28f93e648ea83a1a3850b27cc92e3192dd373d5fe7f1373c9b626ef57093e77992a71464291a77a16339164f92a6484fceb190473f9169f28dbaaf))))
(b 122
(k 0x47c5adca5aa673745cc90e3506328b9ca77c1c10d5bad66e7b828d6b374a992232491f53a12ad75787d35dde529860d2952a4b12e4af27486a95410b5dc4fe9091a9ba824a9f2c372bd4274a52551f7b9928b9d2e10a7528fa9f8aa3899225aaf42dba5aa320fa34b741fd86a527d377296e0877a90634a3285addb6ff)
(b 120
(k 0x24f0f0a787a36414b14a894c054251b64e902053647285fe09594946812a4469c44fa85b226c8f1c4a14849f57b74f50fe868f929dea5f9461f2652a5554fcb11851129ca34ddfee5)
(b 112
(k 0x4dcd91f50f1642f95e9526e8c9064e8ea42dfe4a95e3fc21e8299c04956ca84f5324a495e0ff0104ad750f28cbe2590eb589a3e86857496a11245a9719b95e5f4847543632274b192a51bdc7d52caf09557a665ccddead7)
(k 0x753749b384a104ac04be6e97e8b90e0a32f906f5285aeb507d6c8729d49527dba7a9c2394710fd5f9c69505511c9f1fca36e9aea15a936af294b10992554e74936578b12d4952744d92aaf6eb248788dbbd072bd133a5ae7f94a13af5434b1284ff72886aaae543d0507f4da764697e2d962d709f7f893d8d414dd3345e02a16c992b9)))))
(b 136
(b 167
(b 181
(k 0x286dd2551341438e6e49c519672fb8887ae58341652a1d74a1a0aafaaa41a1e9b86badcaf43dc654ce556d0544c12a6d9e9865796eadd8ee341)
(b 193
(k 0xc32bd051054aa1e9b9ae555b6375377295344d8357d5b50d0b59d74539726197e5991d5a959476ab330c3bdaaa18769b3a3ac98bfe65755ed296351d59a1e44c8995e5dab6c790682ae65d384a39ea649c25d95e890dd899865dc2ee341)
(k 0x9bd0459a0e89ac29b9467ea22b8d54aa81fafc6bccd0f45eb2439fab082557e87a0b2f49c6bccd17b8859b5cf5127b8abd0f1667ab2a8395e50a1cc34de833d4a4858952fcfd9796664ac2556668ba869b85f68caea668797ea794c351d)))
(b 115
(b 134
(k 0x254b36d9865cbd519584a12bcb709f465312cd557aa3e89840bd5132bd2a50c6c20d725992a8f942b0c442e57e40942578af8b858916f542cb526c832fca1a094707)
(k 0x7145acc9f49cdd2d4e507aac636599ca5496e5aa228397eaf0ca509065f8e272b0c7fa5e5f9b688c3c1b6a15491e72832b84db2d4329ba9f444b7465665fa8c0bf72a3699d1e26030d7ca359d1cbf2bd11778f546461e8e398c6cb2628ca7e52878f51465f9627521d110e65fa0c6da225fad4143296196651a7eaa95))
(k 0x18699bd51936ce52cc4a8839928b2a5192c566709b6216db3d4e1444b15c9462369f1de6bc1c51c4586d32dc11db8c6e2605935dde36d7caf4753b5ca2e4357e8794647d0d4dc9f4c4a30a73fbd44ed634152777a6e979471950d862328592a57accc34750f35d6ee720e5b95e519ae4094938d0d4c51d4bd19585162cd1b285434bce12dca34f8989aeaa96e22414b935cb3255b6152952bd7eb5)))
(b 142
(b 199
(k 0x64966d32e65a98e5ba6e8ba024ea54ff14b69966449ee12764976ab34ca12dc897fa02f90b33dcfe7ca5a80b0c5b96a59c3c2ad8e618559ba7117d092547a996b3b587aac4b538cbf376aa3fc75254dd49d1738d3727ccb9f873bd4b52552d43c9f32d6e1664acc56b45e02af)
(b 193
(k 0x6eabc89254c931cb3166d330c2bda6598b35aa0261a0428d6687a023e48728d6a61a9431d557a818f2d5ad54c32cd2915e7c98663cfca77fa0307)
(k 0x28ceaf72d4952048734caf27c34e225193a5aa830702d696f983a864493a8f95e3e51f7b828d66b59ba1f6115d2ed6147cb17b828e5b6d49d0732c166c39bb9dfe8ea1e47d0f12693bfd070a3b1b128792aa0cdc24dfea0a0eb09f32d1f24fc756b491494b56a14696a6ec769a02618b1aad7b42d4314755a17294842d58f372c661947277f89bc05271be1f0d)))
(b 124
(k 0xf530d1d0b37f89fb1c950f95592e4facdeb3d0f559c340ff59cfcda4a88d92b3d7c987191d28e91299a0a89a1a0c7aabd431e0f194a9fe1eac716aff1d4e97c849dea9da969fb1c83a7eb34155ee302ce1aaf809f2a5a26a09ee31c2cdce63abd1308cad676a5a8699a4eb5a5296be4897fa3add)
(b 160
(k 0x72a94ff204f74653716342abc3e4b6b90b651b0c5cc891d4d32bcb5aaa625553714172a6f314a60e1ac1f295c88ea61b95111c6f70f944516d3189505114a97e3a90ab59e8752bc4f9626daacc30e5b5a8297898a825b7ca029495e958cb5c59519a3aaa296af4cc12a8b5ab1cb33fdc67c98620f314f541524117012fe7af70f98fa0e978c3ad50158e8e9f96336d419bc65aeb7)
(k 0x83aac3b36c8319441d5e42a3232acd0f294c3156a194a6d85caae0e89ad6e51075188908e459d4e327df23e48141d860894597e58be445963072a55edd))))))⟩⟩⟩,
⟨⟨⟨(b 124
(b 144
(k 0x40df20c74d1f23a9fe8b4355ad31ec464953b55a933c4bf4043e4752445f3d4954b952cf206488953c4cf2662691854c9c2a65a4ac64997caec4bd254d626818f94a4c52b4cd474f740ccf04cd2b5597c35ea7f82ce071d434266a29fc4d0923a84c8c4ce821d6467ba5602b1)
(b 140
(k 0xaf3a43356a256b1639ce57c0c18b015899e5a926264a525c932bcab489770716236a06678912ae0e0eab12d49924ccf2449d32e5e264cf2c4ad25c937495f130995a81169136ab4a92d4992c65e6589a2a49726493244cb25a7fa6e89996b574865aa48f2c4a5264b304d4c9261e94ab58184cac4910b1378ae5d8c64ca2cc525d56f9)
(k 0x579ea4892a4c93a599a6549962749123cd316c6b1ccc5062a45ce639f28b5695639c2454a2655654a2c22ccf7aa5d7618c8b2a50733c33cc7868ee9104c9ec7518e0656be56adf)))
(b 106
(b 132
(k 0x8b1c69ba8d2b39d07039a647f2a48501d9e64d9fa12768e68f5890e1562e89a8f4343d61b09518851740bf29215a6e339c6d30c58e6e83a2639934dd45b141ea8913485519c64c986435252fd2e18a96a0a85b0c26f6389a0ae33ec58d8a7b9f6f547b3c93)
(b 144
(b 127
(k 0x9928c971033aa166e8ee899221433aca537315133764a8687ac35192650b10d229ea8c92c0c606639d69e8f2068289a9ba1a3b92ebf30428677374f94649642a066094b2a5634144d1146d3e4ea055a1cdcc14146913522ff)
(k 0x1ee6098b431b47b47469aa40c49692afc22d4d29d1e84a4ac715682a2693a6e81a3213f459d4911dcc12cd7622a84a2deaf90ee0ea92a2d4147966438da4fd433e51348c91d5d2d505fe54c041634144d094789b9d44924d7e4dd6615748cb509404227431b5228c95680cfdfef1))
(k 0xed80ac51e598e62064b13f47bd491458971dca92c43e612939f68183baac5f49455b4c7183a2d761d50724e2164b81a4a869f642d074650d7aa3c809ea9f94e7dacc9167b7c415867cabe8198e206450fe81c1d1331c81be47a202f913b49c7f83b0ca31351320e7c93259c0cea28cbb659223c4519623a8c616f7faed4740d16f939d4f0ff518c610324bfd624b5095055f53d3b39cf34947f45c1d56dd)))
(b 115
(b 172
(k 0x4a5ead70996b8923a96a7a94723055ca487315ae156818dad73a851b74f540cab2753313073b0dae5a93a25a0208b24b5c7721cc128d570512f40cea09b9d50a81b5dea7f822d0a47b5c458ee993045d294ff55be413292b7d56125ea9790d4e9663a9fe91)
(b 160
(k 0x7bb5ca30953aa5e21689a2b6da1ac50d04ce06954dca950d276bc04bc828ccd1348e1a166a517475434e3a1b3c435664ca8281a4ae70994aa3259a06286b3264d38a8288ea4cb7d194c4c5849cef9)
(b 166
(k 0x9d1b5052ac08b8ac0cea36be4c334c1053aaa5379290b44cab137a198297a45e20755192f47808519d4a542c7105751a459e4051940d37305f2e3)
(k 0x4be5a8b0f92ccb16b8db0306554a02116d325d626091e78b8c22a757c922a7a460cf519627cb74589528099e7cb8e264a8e32d4f950d2539cc3254a32766e993ec85873cbc95829227c8b1b8cfb39cf94050395822df66792e489f2df07b22d013e64a9698286a46699f68180c52a25c0566e3a181e25d978da4eb743c4cf2564a809014e98269b8e26a5))))
(b 127
(b 100
(b 178
(k 0x38ccc50dee7caaed72544a54159a5b03305073a4598da81897a445953d074e83fad438a44c54b5d2dd099aa6169793a304a325c952fc8729e02748dd3fd051ff335bc9d07753a5aa8ba522e3)
(k 0x71bfd371f7233a52741ca7a0e979074bce9254e735e6f051033a4df959c616add38d039bbe44ce063fc7b1a549252c5a8b254ddc683a4e5a9d3430a0a74ff1050693a97ab685cdd474cdba6b8c148c999d3372b66093358e6e34bfdc6911236f9f262a1a0956fc346940e6610d9787eb3494e92fce325ccda19cef5))
(b 94
(b 178
(k 0x162e33a49d0f4a7053ba49d4153350e6e6fa0e912a410734afc8f3a6064bc17cfe9da5ae941c9d6ead41c56a7194f4e9624dc7103b2e8823ba8c9d5ecb17492ad5)
(k 0x58d33374e91f234a4a489574fd2571a5eff35409d489a6827f9f21636aa0b41a4a4620add39d0b3e4d548e4b0709ac060a719f2389aa0eee31f49735413ba522274753fd333a47193a415d299a44d51fe5f9aa4e9d2712554618c1d3056ea0675082ba5ba7183a64add38cff19a450b5387fb75033a47cccc7ca0e6e9d30548d6b37))
(b 76
(k 0x29d22f328c8f3a43a52281acc3e606829228582f982a329c693e443a0a34aa5c6ff254166d7489c642952439165f92e39d4348cfb255461530d08599a0e7cb5cc738ce740d4ef5)
(k 0xa338ca72a4274e34bd2235429c9a519d29135e0e4a9a453a862e9661f85397cb341d1930cfb48ca20a3489a471174b3628b527417e4a4e9f646666388d51451933445599d2a311d44d664e8f9145431a5ae489c6a725d0ef5))))
(b 160
(k 0x34cad24ca7031e1b4d1d8c6929ce24b3f544bf21aa2c247129d167489fb55333e52350ce71c4ad29e02a32cc4793a49859a147f24cad0934895a59d0cea738b7c247108b6fa3a86d0ce752848934710f7434e3434253339d321af134cce73a5014352f48cc729cd2b1)
(b 178
(k 0x9108b489565f94e3b952749821c634ac4274be38a8c34aadaa990a7ac4a36e9162add26982fd472d2da9eac51d18c969228b058cbd22559d2c171a94282b12cd4f2adba0b36fac47324cc134e066a84c9baa3749252fc8f2b4a718c21cca479a65694e8b1099ea1a399aa74a3ab10b1329a674b05c675)
(k 0x97c2d0308b3046956cf93a503719ba93a94122e3ad9ce7c87ca16e3464e939d014164aff354869be1629142cab6e8b3739aa69a066084a63ab139d2d0dd39cad3aa2cf30992acd548b0476c064b071223486aa0274a8c71a026a84ec1cf93552281ac5322870b41ce93e474c0441d3a7ca454b37))))))),
(b 104
(b 119
(b 166
(k 0x48a0449db2748fa89952a3194e13ec70a0ec312571a5e9fa3e74a268bbe52b)
(k 0x52cf50f9849e24093ae33ec146578ba1228c47683273e4b192b54185f244d46e91628b9f680a367993a45c6549d0146dd289b349288ec4dd2a39868f9f6859c653d2749424a873d5271fc75134ae2ef70914092724513334651fce34a82bd8c811f5462271749492c6cf31f4a0a4a5b9624593b4b05a692f18b92a73a02a0c9c8ba0ea4a7a528a0c94879388789ba63ad9))
(b 115
(k 0x43b8d26939e680bfc7c9d2102932c5011ddaec522c4edd261a024550171a2e24b1345c22f133d4eb013c51b6bbdc254e92d9168d8d61628d96dda808b72e424b2d3ccb6a90ae24854bde2e71a2c916bb640765b8d89e11b4a96c4f35cf71aca996893b24653fc8520e58ada9da4a238af2935c252c996a2f1b3dd16df)
(b 121
(k 0x10951a2ef53243d07693cc3589ce35861ac46b6487c9aeb13a477356273d1457887640a5266926648ee0b1ba62e899a42455a6f986c9495cf2d1256a926639275bccd4a52144cfb1ea479028993a64c6d627b832a82f5494810ca929ea89c5c1e8ca9fa2693b25cf1d1354893a618b61a55a276692b51333546648479d31713a8baf21d91ef53fc3e68313091569869da267cb0a9ab25cf01)
(b 107
(k 0x364cd3dc1133aaddb21931d405193cd9a4e82254ac32ddee63064c647f7396e12a612e5b211d569adee1f28b06164a54a33b4c3669bcdf0a6b0c9d8d82367380916c37b9e611d93b259a6c95c708d69a9b2739ae4acd7799be18ead12ccd11ba4a2e9095a7692a7dae4334d6c93f63a93)
(k 0x16f1d092a3a5b5c96e8b93a871cc8b31ced15cc91e21bf073643e54ee90f9539fe292a0c9d2d24dbec704b526f97f9b27badc7f93a6f9eec373ab4438569ce4ea1d866f9b28999a0968f03092c52ff2056ea3)))))
(b 107
(b 188
(b 136
(k 0x23a67a75472942658a8e8b19d49913ab967a8ee93b4a90bb0d5679bf4f28c8b194454e8a3916c552866a9467902b93a45faa4ea891d6549723a9ced712535ca58d9154251f1ee73bfc4d6131b44b0c48cf61d4274af2349582679161d7231847316c8b5d85f8debb1ec808812ed828c9ee573358695)
(b 96
(k 0x39cdf0c56a9bf4f35c950f6719da5199e6f9196b9d428dce6b9be649768b2b67192a7aa0e649ab2307b4a8a6a02573d46f41d1d739aa6b976c3)
(k 0x4759ae774912c928ccf3ecc735cdf244d5028d8ae735c7f7487a6f99aa508948dd28ea3e459f6246c92edc60aeb96f8648465f64cabe3d45dc23dba52f47c59cbb8ba2603c733847b0fcea48d928fb8d9a950814a8f63f94e1c2f750cb91fcc13a98a0f6df0f6e73248da32f7305120a6c2512e71f4812e5fe0ea529ce40992890e1528ea03d8db24fb47d023da559ac3)))
(b 164
(k 0x224b71f49125445d4a749aa648da4896e8c92a0bb71a5430e12a52dcd53247b6307b384e35296e6ad3c3dd2a529aa3fd86629da23ae330d0146d1f53dbe65)
(b 152
(b 178
(k 0x274a705ba3d3b1938cc9354474e74a9aa8b94a67bdc3e5ceff22e5196e67838dfcd75285db5c354a972d9)
(b 68
(k 0x7badcc96454950464c8d190c97f98af919a8da327a9f283a3e192e3356466ca5419a753de2e7fa0e8ca36cf0a4b662e8d8c5919767aa0ea7b5c7ba3208980b2547296467c9194ed337f9aac3)
(k 0x32632e72dd1d3dd331af172331b08961a3a6792a6bc8ccd0cf4e932649724896e618e31d4614f5194a8ff364910ea679866aa74b71179aab6a4992a5236919c65c9929528d8c356468da0e7fa3248cff2251b3dcd952d3c364cf35d3a61871a74d731c8930d07264ea132c56a866adc8964848db29d464b9384c31418ba1280a32cd3252b3b)))
(b 134
(k 0x14f499c69d294b701ee36951d4a56f93a5bb0c24af34d51d499868388bafcb97394a29f0b4ed3346451d4aaba0f130a4b9d25464eb175b883ced5751d1353ca7a9453d494e96e52c5e36d9)
(k 0x4743d63a7088ed8dc68fbdc404ea739c261a3ecd08bae4bb7aa26df10142ca28f8b75ec8b2fe26d906fa74a52de2ea39868f845e9ed9194b748daa354c348d193b592354b729492a9ea3b64cd18a7b99ac93e8df324cd45c3dcf64c992899268cbd5072dc3280af4d84b0c8b9da26d94ac6c325ce539867192645dfe6a892b8cf5294c9628ad30d1f295bec7)))))
(b 101
(b 124
k0
(b 112
(k 0x52e2e3e4a4c74a330c89a2e87485d283b9ce33b51b22e0f71728c5b12ce33a986839ea45b5ce13ec1ee2e3ea3e839c67a9197da261179a8fc8ba4a7ac65310638cd24fd21dd229453c759a9ee8cc5cf541daecf)
(k 0xf9314a31ce519d2499c666927074c5c6541cf6408eacf4048b3b53a63afc535ae8e9ea116a547507749dab90fa294cf1d4a3215d26b87b10e17f493da32628c64594a8eb9c26636cf93b0cfb)))
(b 119
(k 0x18e718f9275d25c9ea7dab40e970a54a52755acd2dca9054b8e96224fb939963e8a3294872ecad384c374bfc8d8cf49c7d6a9c64949d38c38e4f172fd2a0cf6ac5df615295c9d1321d554041ad525290e5c99b1d30ccf3fdd2f71174e9865d972518fa5f8e22265da74a32952a25ccf2548995aa324c245176792a51a9547265d2d9)
(b 134
(k 0x93a3624e75057a49ed01738ee155267bb6444c97274f72a47567a0e619eab938cc717e8b9866f83ac5cdf71a0e938808ea74c5c952046d1263a986bf3cdb2bb1135191724cbf274977ba0e52889a741ee92859264aafd0732c45cea83a368f902bb11796a9292a768c8d22932d21d1989a8db2b7)
(k 0xc912a359be8eaa4fb3549d04ecad1d2edd26ca367dadcf328c065c65cf1747d07324e34e8649c251c5ce949cc312d3590e51927619c2ff3548b94a749464eb14e308ba76028c88ba764e71a2a3a92632a0e7d986df5697ec7))))))⟩,
⟨(b 178
(b 127
(b 99
(k 0x5b92cc521c2bc5e5ba0225f0b4896abf21aa184221d6a6a92229f0b5bacc7b98a6e9a260859a456f2525e5aa8e938aba5ea39c4e348bfc25ea548ce22e90a6296ee9)
(k 0x1e65f9221aab71450d55cb32451e64abc4592e6a91e3f97e21d6aa93049510185815ccabb459d2648e65f8fe21a912dcc14b83fc348b3fc7b2dc875aa943ccbf3a42f7a9661082dd6687254852c88716cbf5a8194e27f9d2a52bc6938d22a7))
(b 167
(k 0x3a522245665797ec10a72a50e4a91e6497eb508b769c66b92a54aec48cbf53e5a8a9fe74aa28ca4a27f19514769764561b590ed929d3519785bcfc1ef514396ee948d2551d378e8b740cbf2a4e94fe6aa3)
(b 117
(k 0x5aaaaa5182af18cc52dcd7075548f3434c15796e5a94e6ba4c2dc5f45afa90aaa628967b8934fd6a1631796b1549cf711593a0b2f3561a2bc571d46f2dc4fe6a909c682a4d820533a896933143a50755e525866a818b0c34c597d8c2f8f65b98a4991e3bdc65aa3)
(b 187
(k 0x2a546932ecc11295290a2a5263a58343049ba5465d94a57b441468b54a3a7998274b14ff147798b676a3a29c9751d82156652448f2cd57355164852d375151566bcfd053a4488963ad5d46b7)
(k 0xabbfd4153cf30518868eb3194245e63189569a12609460b5b2adc9328cd33b8873ccb723c3ab1309194d13151d12985922b328d1664c1c126872ada65a9661dc8b2bd0d23d46d519249843cb44fe6aaaa428aa76949263dd840ee5297a7e8aa468b5181572d43a2a49a8dab34cc93063ae9)))))
(b 170
(b 106
(k 0x2fccb2449942ce721680a06aba9e939c6658c12457f432ac49cab48523496bec7a02618da42c1c59a1642cf34966e9d95683858e164b19485264f34eccb2fd21a7adc16e8f5f9ce4c42ce2a5fadd273c54643a1a4fd26d5)
(b 94
(b 187
(k 0x2449733cb73148f24cbf1491d47b679da218c639926a732c29c5f3aa02399da0becf29cc103a74a0f632dced48874d8d96a3)
(k 0x27ced6b0739ca31465a982bf107518ee4a9ce8ea9e80a0674d6c2bf072ae76232b756d5747494c1d239fa0616f3b48d01a78b9bb4df4756328e5e6911e6797e519ce232a3474b57482aad4cb28d2a28d494bd294756e7b0245e624b3d6a5292a51829d9e9119e869462f982b532cc35f860a3294a8ca748515749a737))
(b 99
(k 0x8ca02d715b9f90b97a0e9b91d5750353cd74de8627e7b53d2f4dd6eb32420eacf434b7a4a521313ab3cc5ad8d756d0b53e6ebf2c68e8d2adba48391948e7e0da919396e4365eff0c1488a25d99e0f75d926917fa9e535e24543b0d28a982cf1436ba4cf13a8328925f8c6910bed53b501304ab62883a7e97a6f631574f3fd6f25)
(k 0x10122d0ec1202bb39c1d31d4892a5bab4cf24cb50a7add4341daeada02254875a8495ce930628398a438c69ba8636b3c953a522a70bb598bb4dd573a52f2fc9330527258679af4356ce33a90b5a943494bf57c50e4b3742ce33fc3cd2567cbcb73a522a5060a951634855d3f49dae97a2c775d97eab))))
(b 186
(b 152
(k 0x56ad4a73046092a49d1c2656a739831d080c1d155396a59b3c92a4296a3a10b19306021ea991a55b24cad4962aa3)
(k 0xcf03ed3c933c5259f8a5939aea3a6f4358c1c70186d5c2ccc128d164987fa8dce1ff0d4dcc167849a8cb52cd15424a74dcab5fcbc2ce7e85a6e6b880a64c993aae951667fa9680af6406aeaf9ae94873bfcc9184af9f8a32fc4f4fd0b93aa425b43ab8245667a9938b2be962aca32bcb3324f50912cef2849feb5b19634bd4b4dd3b5bd5715e849929495a69a6e85d7e4f07))
(b 106
(b 174
(k 0xa7add012a444966a7a125bd0d7b345071aa7895268c9d475cc28c93434e76a8c1345035ce0e0b394a7f4f4b5a141d095b881cb5094344767f4fa1d2c05dc564a98a9f73a3a7e54898d1c5196e73cfd2549c936a925086a46965fa629f9332d4a432a1a69c9e0e29e92a3cc105f9698292afc25d7e6a9e2d319e738a7dcc894356e6090e78ace8763)
(k 0x2a480a4ead8435670149e86b1c0cab244d54fd3b079c75034a64ea0ae69ba8e9f96616eab12779992929ab7b424b33d4559aac199284a2a7aa4f4b9d8a32fc4594642a12599ce6992679b54c90609942214966912ec495466990e5daaec707))
(b 130
(k 0x56e5ea32b42c69da8e321478ca8d25485099799625ea52b64eff0b19a522404f6498474f6e74a4937a891569765b89db547550c496c6e940451d22ff51c1c50e5aa5828dff77979ea838519224ae2cf550d5b2ed4f2667e07b38a4a2c92aa52ee4f0b)
(b 202
(b 90
(k 0x25ea3b1c550927e67a7674aaea3894bc4bf39e4eff093739829b8f68695a5b85195d372dd3255896d1d092cd415dc1cb7860d2d6f3fd09bba1a1e27b0b33d976929d4f50ae5fa825da127aa4a2ed2560a2c4b68f0db19a70b)
(k 0x9905f4c9464b95a55c1d252ec69a9e5d85fcb42ec8959cfd2953cf549509b1a6f0b094dbd5756ce359a4e69c0c1d2a333e2a93a1286894c650d51dfe4dd2f354f51665197624d0d5ae2c4cc9c852ae0e0315da4a9ba97871a6bba9e61a6f3f05494b8b69a4a9fa9e10ed34948b24cf528d4f16654aec636385897c2d15464cb4dcbb3d42950b59d2c5062a8ed5ca0c9e0671))
(k 0x20347424cf3d537051a6eb7a5af6b7c2c9535451cc94769694abe4c9ae9ba161673f35d0d4245ba5e6ad2e76abc1c14667c565e8ca127381e2a38ccfd0949d0d7f849d2b4d4fc2127fc968eb73d451a1ac59eaaa8c533d1534c93504a5adcbe1603ac2d9ea72dcbb24c7110bbc8ca38851c770b7f9d2a318f57cb522c3d354ca990b72ee8e32932af9aaab0ed2555a55b260f63))))))),
(b 167
(b 136
(b 193
(k 0x1cab32e4c94cc8f3b46b155ca91e848e6a10a10bc6b0a1ccc644eb1444e8262a6635df4562ab133166a0ee3387eb33246b45dc4142a9255024788da66951956639a1e64b8c256822731325566849094cc9513389d554261b341aec52dd720751596ad75489c92a6ec4d66bf)
(k 0xfd4e45996e5a871a2d912d4b1aa4fd304a12b86bad4fd3def21fb2d4f84bacc9f274b72850e02b45f2b71166fd2d53562cf412bcad0539444db3f4564257144cc99aa2a21ce644cfd42515668a53d49d41c7322ab3325c61d49b2d49d2dc970b93596e62a7cb15fd5454abe848264599259a2a398a1454b32359a41e2e286a0e545e72a72ce5451cd274ddc719))
(b 157
(k 0x4653f2a5174a4cd36c87a265289da55298ca6a45ccd4a535958ed83b74a7a321669ca272d4656a878a52853943c4ac659ae319a899c6b99ea5ba6ea798a3be3217245b14a1839d6d7)
(b 142
(k 0x4f51306b5ccc5794a4e345ceb0a17e9d24d9c664a2a8bb34326568abdc87a2ebc9f266852accc95e4cd98ad42e4da2cd0f3a5fa669865c529839f28bb14325ee628aaced2b4c5294ea2e50d3144529334c53e51638d29398c9314c323c8b43c7313b74a9ea2a5a9ca6e94a7438dd2cdbe871a551117d98aa6c4be4cd45d6b19)
(b 154
(k 0x12d629864d9b65491ad7)
(b 160
(k 0x204e32ccc5464cd095554cd8aa324544ce2a8ca2e952757210994cc5552544ac6586e50b95fa6659822a574c67b415f45fa2698a6a84a37557296e16f552cd17669152dce32a57945dee2b3675e4fd0e341d2b5512a55cc4a95a82ad7eb92cd17629092cc3be6283ae42a4b52b4b7a09669520e4a9c65bc5e32d7)
(k 0x4c445ae2bea2e94a3272840c4c9922c8d30c9689294a2ea101b56e40e545613e98a35163196ab96bb14e3))))))
(b 179
(b 199
(b 142
(k 0x1477493a6ca54669ee5fb0c6684fceaab2cdfe8bbe444e6a98aaaac99659a2f0f28e8797e668f28b87fcc5f2b5)
(b 136
(k 0x5ba8284a628ccbc27cf599a268ca122c6b72fe828bc6cff04fafd7d1ccb5ac89f61d172fee23b48b35c8730cbfa0c1c35dea509fe87c441fe9f499161acff4b6faaa8ff45cbf5aa3339)
(k 0x3dd661554aae499a2f3917ec37281d572ef24d1922e7191a6185060e8b4cca946cc34e52ae52dc2dc9faca2ecd17e263072fd2a549375bad5aef53745599a4e4f959992186e941d110ab284892d9662b27539889458b6acd6af96e852ae4c31563a94a7188b61be5caff)))
(b 111
(k 0x1411dc565fe5f9ea6b9b657070a04d9889fa366728742474a3e166e13a4b72fcdb7f8a936cbf6c86e96650cecf9504bf35e0f4913924dae52b2e1baf936cb7205fe1f2b3204cd3245d2fdc21f2ab2e4e51117c97e9cacca12dc9bb5e0e2a50933541166889b6ff1c25496e6bc5c13928acd36bf6ccc43e4e1318df3e541459ae276b93e5b617d599d2e13647f9d2c93354135e7319)
(b 191
(k 0x54b7c74a869ba3e2aae94c5098ca0ee135ce523e98a5e83a72a0a8684a2270a32d90f9398d64d824df26c9fa94a7d91444b69c841d87594d43e5ba8b4e6922736506b7ca72889cc376e6839c65b9c29c8bf445396c96c7c9c6285b28b988e92da2793ec4be50f27e879d272ce632ff)
(k 0x6c9ff7d0ff70bdd390ab6496641cd92cc2ccae6c943317fb7c2ddc298a726c894dc4db4fd311f272a7f394d5ff1909f6f87fa22a0b7cf724cf5364bfbea12444bf3643fd41be97e50a72933843e4ff64966899c26cb7e623fc1d3ab4f9162ccc99ca536d506329b))))
(b 155
(k 0x6ce5672fd26284a236d3c48b20e05fc1d8b413f61241ceb3c6220a988b64ff3c662719b6b507ca35314bcd926d397f8bf4e5fa71a36364e518a6b84fced176c9de5f83664f5f2fdcb094de0f3d0a938cfd2dceb4bdb27f97e05fb167395625715653d09f6ca236d22c2ccc937cb5889ff315260e4c5273fc6b4fccd04598b072a53155b5c32d1614307374c92056a9ba4e879566bb8de32d)
(b 199
(k 0x23ee12a43d6627c95243cf94c5c21f2b930c31556759b2d783c2470883ae227d9535bab56385654a4f94f8f926ce913ca94fd3141cc34583d9164fe54e94c438def65516731915643d3f2a4ab4acf9709b21eab32a4d72aca10f95994a74956ff718b9384ff324d93a60e6189cb64b94accd1c30f1564f9b2d730e6311)
(b 191
(k 0x109083ba509709426b9b2758ff0d79c94307295113a42e67227a225fb84eb7ed5483849d524a942d92aca53a4509725fb85fa8993e050d7eaa6fa56e121ed930cd788cc4548ab2a4b31729cae3313e45093a5295255b8dc2758e92ca9889f392a47fc4464a7c9c9be61a2e0f190a94a8595570f256627c8ab4fc8147c0da34c4c8b2e44ad7289a348155967073adaef1)
(k 0x1b4c122ce303850f6d9ca126d843ce4b51dce97ea524f84f9fe9b2d623550ee1ea7f9c2fd5f9824f9d26d8c13d4d73fcd988cc49c8256724fb846cb6eda619ae88c640c97ba6d3136edaf1))))))⟩⟩,
⟨⟨(b 144
(b 122
(k 0x24eb1145999455564e6bad42de67a4f013c4d7314c924d5e142fd0be93101478d65b98aa335d6b2d14324ce67a896b3cf549d46064cee0365a2c6411135d55f66482da6f277aa5a8cb4c8382352b434b5334dd1f41d9ee5)
(b 112
(k 0x1f68f2ac3fd76b31336c92d5a9fe4f9568ca84892c4aa9be5a99e8c9e20256c6bb6c99e89c065ad720305)
(k 0x255776396a1ef13fcb110196a1e8c91e5890193b3d0510126c4061e93a84b15d99e3e98a183014145d9622028928495609a653c9c45e02e557b6417ca98086c9cd7e6d926699e2588a96295604aa85b3010f14690a24ef54a9caaf107315e2ab5db5c7aa02629627890f4cc266d98096a6f93e85a8412ad980b5d055dacc266955884b52ab52c5ba59a0ac9)))
(b 137
(b 136
(k 0x509ba449ca6b92a9489b2c41d5d680a16951f57e67aa44b6027aa5219e5dc04514fe5d982f50b167b942d976b51a83fdc4b134ce72ed2985acc6b86b86a99b9d734a545596024993a8288135ca723c7d5a9621af3752c7d41616b71552fa3a2ab2747411f013a94b3955146422577012d46b0f35a1657d2734c7f4ed171650e203452c50b3959e1295dc05270f44b164e52d5aeb9)
(k 0x2d42adc2464df3fcab19ee534c6a85acc9d055beda6359ca4049d679e2759ae6eae45553a3fc1feab4393a3cb4dc272955464b5375294b4ff14a5aa4ca7679aec72fc50a6e96a3218e932ae96999fe73a1e82962176b543c7527d0133c2e6b59da523f94e4e962f53c5aeb7))
(b 172
(b 188
(k 0x57b0cc537ca12949d34c951a6c916a61952648c2408b914b61977830af80d8d533fd42d907fb06a16199230d4b5c84b576a291c530ec6b1f49b1fe38b046f9feaa85dd8e5b5929cb157b7461ec616384b65729ba161b2bb254ab3150b579d6d70cf5c9ba519aee521228cd73865a35e329b82ad82e12d4a77f8a3254d7699cac7)
(b 134
(k 0x365174acc54c52939497a769ba8a6389da8d7128ea7ca4e7b1c64df0beac5ea18ef5518ef5fa532116375a5e6c8ef0afc3a8a0af5b98f65624e7366c64fc6676959ca2e49f3bcb72bcc72d45bbd4e503cdccc76296e34aae9709057a559e499e275818e5f579de6c8f3010af5b9b2b53954630cc5365a61e2ef364a92dc8b5451109575ad48bb9457aad0b2fd772d)
(b 206
(k 0x34ca3a02649de579ea25b01ac8b8cb616d90af6487fae41470196a4260abca737dc25096eab192242ff4055652986c71820bbb5bfcb8d54f19694e45d454bd594f531304df03cabd465d9925ccb602dd0ab6383765abb3fcf5578c70a585accb93bd9e6fa3ae5)
(k 0x80a5ad934cef3fd3742c2bc8f1f65a7aa029bb1cdf0a14adfea28a8cac2a2a2ced5f1937e0224cbb3fc7f8a8cad43579b2649665cdbe5a90b7463a02508c72cd21679625d897c04b9484b14ddb2e5))))
(b 165
(b 142
(k 0x2032d01ad92b596b1c28ca14065add2c42bb555aaa2a297eafa526289f4054524c63abaa3111aaaecd396bec9da6255a7a8ea5295a6e425555760297c3c166a32ed455a89b8bf2d4acbb80962699ea07335ae4b720240a5a49a56af31d574b)
(k 0x51b1c0b14facd274041f686588a1b064eaf6eb3d4534cbb2e4679be319265d9a658b24eb2dc6785d99e952fe4e879ca167711cd552fd2916693aec25ee5305424aaba44844d427559a8e02d9))
(b 193
(b 147
(k 0xef4054b4cc879af5149c3ad336196e63a5423ca15d972879a64a97e5b887b85562eaeb6b8ff63c241beab34dc26198efb1f66ca6e7fa3234cab42cd931519a59ae87a02266f542cff3651943d0135cfeb30f561899bfd1367a4e8b9012bcb96c9aee5)
(b 167
(k 0xb357cef4441b5c26b84adc5292cc733048b2d5b2bb0b8cb537465ae6282ae5aaf315c230c3b1ae9541533225513043f96a5da8ab36ca8ce5)
(k 0x3d4b750c61a5e6bafc34df684a4e968f22acbb43d2d2d473594a3b0a8a4588f3043ece282aeca72ba27e968791e50a0ad3ba8ab304a75157ee124e8e8d930ca5a4ec92ddbe638d96b9cb110c75796a1caaf35eea5b9920dd4f8b2c115e4facc952842cd1e4aa5ab5464d751885b7cd9223191f65994e8b97e3fad4afb968acf)))
(k 0x2525897249992cf07f599925d8ef2c5e2729fe49b74d32222ecb3254bf788b367b5c628d65da02499be2030f444932fcffaa94e2ccb969b84156e15c9ae5f95554472a327f9de93cecbf61951485194cd2764b9c16f0f3ec952cdc214259b85be8c894a4e5aabcdf24c2be4e99bfdba13b0f2d4d337cc56b8af94661b3dcaa9)))))),
(b 144
(b 110
(k 0x13e568fa669eed340429e027c8fe76a2e48cf71447f4aac4232f94592a669da80aec4154a5695231932204e14c519314c76f8852ec6ea647b18c812b5f22ec890fd191e28fb3431a7656c8d2ab5)
(b 107
(k 0x26a66b0cf93b4cf2d44090529cc52d5327b986548f46e94a54986294cf44d127f31c8e853d3ac533505769fe9189abfc812d4c748d9e7bc5c568206813accd2358c47e8f057b880c4d2310344e6674a4648d1318d252651f93a048fa0a899859a95)
(k 0x26a993b418b051164fa5a6293ac769a02ad0755691e226a9414912649f2945348b5494a4fba5a66293abb2068294a839323e9126a881a54ad475d20a5679f2569db0514a4cba54e78844d054c94acf1dc893e43d94e3aaa23baa4899327c8913ba7605f5da649318cc2956e98a0772f9ec63244a70ee428a24983160e5f81a7418a714e9e2498634a9f254ab58eb5)))
(b 102
(b 141
(k 0x32dce76a7c9724cab04fb1cd6156f9245163d926ad16d45a5a25aab7c9666586e3692221495678f6bb0cf8f8c683849aac4c519a2c7ca4a3298c0df2b5)
(b 131
(k 0x18cd508b9d47b5a9263a5769527c63bb42ae969392af915ac3)
(b 140
(k 0x10740d1f2451749c93b3c3c6067493298be40ae7547d620eb35ac4bb0c78bb3d3a25e81a551747c26b3c3aa4ea7a5ea5956989e2f92756b1906f30881c752b4151f4a841501589d4e761840e92b52528baed9ef707a2d50376a8e599762c4b347d2717cbb679d255927162283074c5195ac0cbb7c874a4f194550747c8941586ff)
(k 0x1034aaa68aa2e8e99e75ad4c327440d2a53882c0ceb3eccf2cce95a987191e295844dd2cb2cd552acbb4a83aac58640d552659ef711749e064e8d6aba669f9127da0a74893ac4892cd0361996ff1294751733d620cb16cc72344c930b6cf4746b3b42c7234a99e75c5d6ad5))))
(b 172
(b 141
(k 0x23acb31d3e53ae429a9f554c67fa0262ab42660a4894a245ba524472652a628811316e9028193b4989362a748529c692558eb50e26187f932711169120576499ce63840b9cb531d8aab)
(b 131
(k 0x15556a74a53b4c5264bb3e4a730c18a63569c25d92a61932ab0634aa3ab91f24295a6192ab3)
(b 121
(k 0x56a9439e3a359f2ab30c2ae3a5a893c0c9153c3fd22ab7c93a1665cb9d86202c749cab264912d5dadd)
(k 0xcf12a408b1274a732cc655926524b32ad322949d2ae6218e3ba748524c1acc6ab236996a85ca547733c712cd4b04ca2cc2a5be4c70c75553a4a9727c9661227b78874c6c611c4b33e533376ead4e70b37398629d034a4e7679965d95a49819eb54e966c7265052ecab05996b034c90a529223e98ef930dbaff))))
(b 179
(b 141
(k 0xb922c116ab7c9c26794abb2552724d012b4c729c5d8e2264ab2ba3e98926282ad15c9929ccb4c4c6b5)
(b 140
(k 0x13a66aeccf1fcf72267f8fe8c9727c85cc9c9f4651324e4993e7f66ac43b8992c4b91329531c9d244ae0ee589fd260e2a52645f678cf4845f2b44ed13a48be48a54cb127a4a967fa8298be4c6b5)
(k 0x3dca733493039b34ff808534fef71564ab34bb938f9154cf1fcf38cac4cb11b214cd2edd29f9264ea2e978236b34cba49d679f225acf554f94c4ff46606b502551db3c8d135882f8aeb3254892ac81089a95665685995b234dd1b4a93a6331c0aeab318e298a4d6ad5)))
(b 186
(b 67
(k 0x1273cc37d1d6394a4e92a61ab43163a709ceab0ad80a3a5592a61935679d265acc93a7a809278e99e79a426587f30d1d255172766a33d1d315aab108eaae4e254b3294ad749969893a8b859ab44c95656be445d13265664eb3ccb27684abe938fe7c93b8b8bc97e0214574ace26956a8a53e4c725424602ad32dbeb5)
(k 0x8da0a8b9669f9860a75999acf2ad2b30ccb74858a64c32acbb93b842acf96299e274a533c995ab545395a1ce8099ef530d661cf273dd0538556df1272d59e1275fb84b51a49355996186679c4d50a56792a89475622549f22cc52c46f0979466a899133ddaa7ab3d667f))
(b 193
(k 0xe762aaca704fc151b40ce93548f67916769a662acc3752a47912769966994e489165f9aa0a570a9c956798a49ad43e93e529be619965d9a64741f51681b7ce929cc309f6fa06479d2cf5986fb9d0530cbf1bebb5588dd2d2745c67a4e828c63bb74cb34c296064e99655b84274ab7693267b556a71)
(k 0x19e4ab75326aad49f30c1c5c234ac42d52a4f94e69ae4df031ad52a4f9fe475be1357fa7cb13dcb53548f2459eb3)))))))⟩,
⟨(b 111
(b 75
(k 0x478eedd1ba4e92a5297e7106cd4d1e1789e2d8a5204eedb035a02dd5785e2d8ee709fc40a267089ba058e7694a0953b40296a3c25602772fc4d3ec4f57b8c288478053e3b85e4985b0bcf61351ba3c5b1fcbf348255b23d9533b53275a3cbf19af415441e724a872ce62676af4e12147d4c8bd1fcea21a77514ed404695284c8eabd294c72ccf607d3f8bf4a90a4eb74c70fe8bb64969da9a92a5fb8d5e47)
(b 89
(k 0x9316e9a89d14c3313cd91fc5b45526239a44b2cc166af6e90212d13adc9513481314c7384dd35caf34a8c255b23a8ff365130cd2aabdba4096e71871abc9d0fe71adc90a6e75a1e26af4d2ed0711d5666b9726696e0cc5312c7b13c155b64a9f6b771827a645144c85adcd91ed7a07b59a74770794c8a23daf43d8f2b70666ba023d9d48ebb)
(b 117
(k 0x71a2c532f47f22a9328c218a65184ab34d72dd7677)
(k 0x3ba8b2d455352ec366da3b96eada3e578fea0bb4e1077498669e88e518fe9a9355398a2f23fb74d92dddaff03b94ae36689b9dca75b8ed16c931dca314a7f6ca0476926126771ed354562e0f6b7107578ed14c93349c2777182bcd26b8fa773144b205465da741e53e2f49f13c47274f60aaaf27c7b08a96d2abb204274f6289ae40a8cee574a728c2f1dd45454ac9468a94cfeb3))))
(b 97
(b 117
(k 0xbb435010dd869ae70cd4e71ca83a6e8fa1a7092d24c7f2cd5529dff15)
(b 110
(k 0x17a88bb43fd5f8f893151cc455b239cd51d11376a2a5dc040bae54d43f8e6756e84db94239fca7314df528455fee54d4eb5e82a54e21bb4bb13673335151fdb24f08f4d9761e46f14c86102432ecb63d8434d4fe2265dc0535434df39ce75946439dba5ea6a39873bfd351ccff0b)
(b 116
(k 0x57e26ed126968e58aaaa10d2ee5ae5739c6769579a81ce69729fc395268a9da8b2153524bfc4662a7f8ff9aa023a9cee912d455162994e80a3a2d86d22d1714f35768276457fb94eb1edce13ca949a3c1cb0d3b4eb49ad2aaa328090d3b5295550b365013ae9e45ce93fe6a73)
(k 0x42b748f30c1fce7315ca6394e668e2609c6ff364a901268f1fd4a42bfdca7099a0658a92676a6aff11524d357fa028f1da99a2e736c92ab9024d4aff7284aba5133fd9a6b8b906541c755c8f242bfc7338ca93f5b2bb))))
(b 146
(b 166
(k 0xed4da2a9bacc83a6eadae4a7137869ce9a8a71ed13769378aaf42fcf21fcf961aae3690a4e9c622d15216e72fc931367355d355eabc16bbcaf65a13b32af4b92961a61aaa76a529a845c1c9337e2abb)
(k 0x157a7a9455c8f5e98671abc69275170afa7a826093a8b871c0576d92fc0c57695e8f5e9726081b6028f45d762e57e42ca590a3693a45a16af59c1c274ed5d85da3c9d5e9352ed7e1ba7f174952741fd025d90ed9139a3a0eaba956713))
(b 167
(b 115
(k 0x166e138c969360e7194b51eaf0a0b851347936cd11951839d052d28d1ebd08e3b8e6178d612c731d52d11c6d28d1ed9)
(k 0x13a6cacd360666916caf3854f1505e466b3304b92f53622795538b611d371ad0f4b47f47bb417f136e9b261a6e609c25c90e730b75e99a629c229cb7334c5060b8cc54e9865babc899326da0e7595ebd0655b83991eaf21c8159b64962f443dc2b34cccd314c12fc719ba39abceaa3))
(b 174
(k 0x4ec4c899fe61adcc72e43fe5aa2a2a9a94a454932fc734d62673af4e10fe5b9ae63982619725f9766295e0b796a6aa32ec4c96f152bce75e92c2dd76609263fa5a7397e6b95e629373c5073ac2e3155197e3fa1a9a9ceff2bd7a5c9c275)
(k 0x14e57a2ebd2a4b915e70afc6c9fe609be17f551947b35e5abb02febafb709d65e9e2146e13b49329cbb6c9d21c2c1484a73a5273b5ff3517a439b64998e6f99a619ce629ba529366c8e67097203fb75371309d4db84c5598e911e518e657af4e126c15e9d4d87b38546b32e44e5fe8b9f6a09d2374db4b4d73ece9272a2a2a969ce4747aeceb19)))))),
⟨(b 122
(b 106
(k 0xdf1276fb0c3d1b47d2151f3d49d32408f52e03234ed434b47d83a3e9f842a3cf77daae21467304933d43d30c539d4c993b8ce732c47cc52747b135624252d23c691dc6b5183ce7f1911f8a8d647cb526d5)
(k 0x24c7b3a4bf0e330cf53157ea73251937c1d5c64a9be07b73c9ce141cc14e9235353b3e4f364ab4629ee548752a586368fa1223a912c56a8d53dd922de749eb2721a3aa32d530ce10f66fc1c4050d629ee91b253ab1192266fb47d3b3a4c97b9468391f1012c64aa0a9284c1ce110946562fb325beb7))
(b 134
(k 0x126a53ad0d127739d6c332c7498a7b9ea127539d53a83927020ceb274050b3d9011ed4620e3aa1ae73d4eb6784a94e7520d26a96cafc1d4e330d232151f41c0bf499d50741807b89a4f873aa3e80996bf4ab6552bb051d1d2a464e329e50e8e9f925aba1665a02d9899f229cbb37d1942d777a8529465db64df3d49d4663e504f5404bb0a3859264a92e50d4e9db660eb7)
(b 152
(b 107
(k 0xf69489d295827a95a49a325ba9c2dc917198693a324999265849d87092dd354649aa02c932dceff3541932b304cf89986a39aa7a9f67fa3e12964c054733cd58ca6a2c675294e31932751cd547cfb8ebdc49e26202a530c4660254912c97385293b13425aac50ea449335b9224ca3e1eae72dc8964870c04232e180ab72751d1547d2acd)
(k 0x1265693ae728c5282037d91946669ec8b073a454a348ea66b3d7e24b1923313474f541c80a32a31258c9198992a839eacf3ed6ea72468f8404f666c8c1ed4e5295a70926ff314d9849aa4945f21cfd5249314ed93160e2dc9548c9392a9d3fcd5071b14f72c8ff389aa4a96316471405b299a9626c1))
(b 164
(k 0x2dc579c26180eaff204bf494b2a30598591ecf3dd6ea70a349dfe7ba3a4a880b34af0b7194a585a023e95eff71b04d503d529550cd095932b50d472bd0b4bcff5b87babc952dc5561292a96a7a56cd0aab066a2670186a0e9185bd3e16ff71816e8f24d5e549224ac64bf6a84755a80a1275b0c4ae8297a92999338ea3e11ecf475018caddbeb1)
(b 92
(k 0x5da3ec91be8f83a97666a8e64ac4c14b6268ca46e30e7a385bc4c4edc292a26b17b84e8eab730cc96fbd416cea4994645851d557394633b64e33d996275765681d54ee30673d8ae2ab0b484fd4343546a2cc4d4a6595a5db6582186f5464c924c38d7e266e1495863850d48d92f711f3dcad38d86df02fceb137192f434e148cc364b356327)
(k 0x979ea7193abf0592759e7195ec1384cb2ec708434f6bf5397657b0cd53242a5c6315aa97a86739965d99a07554b9ca550c99ade7ab84af355863dce107fb0d526aa5ee738caf24d92b1)))))),
(b 132
(b 99
(k 0x24b0742469474e90f692a5e2ea120fb42c92bf44d095b892c1d0d56d134e84a4d28f3ed094952b10a5bc4e9e0abca4ea4a69f1374cb458d4f5ba8a93926738e62de122273f49d3a127133d4e774a1b19)
(k 0x8760c1cf544c28295a168f44cf349cfb224992459e12d5fa7f074ad1349cfb45883bcd26af13a498739250b1c4951dc99089cd4f6458de4bb04fb1299fa2690a2a7da4c11f0724a1649a264bade824752711d47c2d473ed0d4ece97b93f2dc93254f9435090b757926fb49e32b1))
(b 147
(b 160
(k 0x9fac5234cc99a8ca714f58aba51aa2ab88cab4a399c7429e469da02274953264ea897509391a768ca9d870a391a765baaf63546670d0539bf3f9da46283274c53b495454bec612551a4285a5c1c2754f9f91d99a4b0b)
(k 0xb14747ca1299a9eb1c65214353532d231357f895ac41eeb723474ad80a4a658c94ad2353c4956e6494a49a9eff8cba42c9f32742c388a0d8d4b02f9ed5ac9266a26b84954ec34bcc918338a969d938a4c9c2df16979772d475452bcf349616171a0a46a2a5e05751dc541b69ec21696af12a4793a4897ec913f579469793aa7aee0307))
(b 152
k0
(b 119
k0
(b 134
(k 0x14f92a7e5c4b1294bb809e6939230707b5f9ee4e892c65093e5072fd46264932330d08c8bd1e4eadd62f5)
(k 0x16e4b519622c4b799a8253cb725ca72b6125dbec9d49513324f91333e50956899c344cd2a4ec048b5184cd1e86a8c28b1392a1aa7504435469d67838a3d0b0b74bd2989a17333ec4ce023dc2562f509d978b15d94e4584ac261a6482c4f72f0c94a916bb5692509651a3cbb10b5197648a745db256f07))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x80060000200000000000800000000000000000000, 0x40000000000000000000000000000042028da518430084010040000000000000000000) ∧
ClosedState 279 (0x1000060000280000000000000000000000000000000, 0x40000000000000000000020080000842028ca108420080210800000000000000000000)) ∧
(ClosedState 279 (0x80060000280000000010000000000000000000000, 0x40000000000000000000000000000042028ca1084280a4000000000000000000000000) ∧
ClosedState 279 (0x10080060000200000000000040000000000000000000, 0x40000000000000000000000000000042038ca5085200c4010000000000000000000000))) ∧
((ClosedState 279 (0x80060010200000080000000000000000000000000, 0x4000000000000000000000000000004203ace108424004100000000000000000000000) ∧
ClosedState 279 (0x1000060000200000080000000000000000000000000, 0x40000000000000000000000008808842028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x1000060000200000000200000000000000000000000, 0x40000000000000000000000000000842028ca1884a0080000800000000000000000000) ∧
ClosedState 279 (0x80060000200010000000800000000000000000000, 0x40000000000000000000000000000042038ca508420084010040000000000000000000)))) ∧
(((ClosedState 279 (0x80060000200000800000000000000000000000000, 0x40000000000000000000000000000042028ca188ca0084010840000000000000000000) ∧
ClosedState 279 (0x80060100200000080000000000000000000000000, 0x4000000000000000000000000000004203ade108420404000000000000000000000000)) ∧
(ClosedState 279 (0x80060014200000080000000000000000000000000, 0x4000000000000000000000000000004203aca108420004000000000000000000000000) ∧
ClosedState 279 (0x800080060000200000000000040000000000000000000, 0x40000000000000000000000000102042038ca5085200c4010000000000000000000000))) ∧
((ClosedState 279 (0x1000060000280000000000800000000000000000000, 0x40000000000000000000000000000842028ca108424080000000000000000000000000) ∧
ClosedState 279 (0x80061000200010000000800000000000000000000, 0x40000000000000000000000000000042028ca508420084010040000000000000000000)) ∧
(ClosedState 279 (0x80060010200000800010000000000000000000000, 0x40000000000000000000000000000042028ca18a4a8084000000000000000000000000) ∧
ClosedState 279 (0x2000001000060000280000000010000000000000000000000, 0x40000000000000000000000080000842028ca108420080200800000000000000000000))))) :=
⟨⟨⟨⟨(b 142
(b 120
(b 166
(k 0x6552c14a1a7f0306540cbba38c1455032e4bb9b952152654552352ba4304c79f94ebd8ab31cc129dd21452982c1c4e94e41cab42d19113154f8a1c0cab4c97629f3341d474150b26552dd055962558a9721f244aacb9294fe0cac12ad051f46126422582558fa30972752955327)
(b 126
(k 0x7ed551538c7f50ca7049254e32756224e75559025f94e9f09558aec48ce755a644550538d122c92a759028d98e7ea06a5)
(k 0x456073722a3fb74a5115678cf54a62429c65289f1d4892cce91948521c0e25b318fea538e46a702748958a94c611599c9d052fcb340c465669392374a4acf3a8a9294cf2cc63534e343854b04a338d152fca71155997f034cbdc538559674f4253e4147131d03166718ea84a7d6212538aac952a4e35d893a668da6ab113eb32ed9edf)))
(b 110
(b 127
(b 96
(k 0x91c4d1546d191835dd579da151741c510989de0a80a368c8a29da0efb1137ba0ad5031cdd1b5a9ce6f9d62a5234edeef511b45d6a899ee8a9332451744e32dd1017ba420fd0196a52989fe262ff9a89a9fd1522a98dc4f539e3303)
(k 0x6503aad4ba53a9edd1f44c9ee9fa46d52542d6468a8fe53a323a899c751b7bbd43dcea3693f4b5154d5fe4a9ea9b91714345c256f8eb4b4d54f1176faae7dcdcf72968ca5e89a529abfd4b0314a132852941fd47235353f7b9224f8711b47d0713a9fa855382065b4ca54a324440caa8ba46a520e81a268ca9a113a4a64a58a8a5264525331591a156ae9))
(k 0x8a8ae3d9e2b51a69f2b48a8fe718355829f6986ea64813d4d55a94e05718c65a5ad54af91ee69aaa4c90320e74a063fa64ab274e3075549c6bb5aa544d44b608f6378fe15cf71fcff1f4e327532374c11fd194f94ea314a4e9760a52b53ec11dc5b2ecf732da653818d3295374d5194752740f4b67ca2e2e60689a956a87119475f65288aa94b545d1d81a021162ca2a8522b032c4f731dc6df))
(b 114
(b 140
(k 0xa929c931fc4e92a3e4c63e54a254a92757607e935d2952ac8f275261d25d2ac3f4929d8c633a750eb5176498fef70938a95a5390e558fd4553e4e94a95976cd)
(b 152
(k 0x6541c2769351d6a2a499295a627d4766a549d043ad4ad699628c93a7b8fd34d494a4f7465264f8952649f66c74232b14e8fe7b92a5a94acf)
(k 0x83a36d33fc132b131cfa939374ccd331d3f464f740c535a66f9528bc9d2af50d383849c1c98aec63152870bb5498ecf4e8951271f5a67fc1ccf40d4afb1159382a64eff53cfd2547f474cd274bf81821d76a9295f621c1d50e498fa3593ad30bb3aa964eb7c24d3bb69bea9a9e0b8e2e074b37e4e7d98ea3bfe0eab)))
(b 122
(k 0xd324cb5244cf374a329c10ee9699fa718aaa7c6324cff11771b7d195894e1ec730dd8ba064aa1c91087719be4aa4d6a5fa74334ea2a93a438ca5190a4a8fd38d0725449dd2819f683c74ff37d26ab20e08783b4c18e06fd56a2a6794e1fefd48d1928c4a5f68bb7d62a5)
(k 0x529ee54882a9499105389224094a4c91341d0eab69b04cb33c9d06338c753e4713d56a5f8fa3ec4162e5fac45d4748728cf534ccb3753a5698208122a91a64915a976e91825a840aec6124562829464cb8c9d4a8329a6e340d152ec950ca4a9ea819f6b137415e0a91b047d528206753893271849ce2e9918ca4894a89b04255d2529f25f9fe244993a50e0ee4aba4ff49ad556cd)))))
(b 115
(b 144
(b 110
(k 0xc31f3fcb52149d058c0df26b9566e8df4e85ac7d234aa643e50a22d372056a1ae81669a67f850df2948ca96a2dbe4e92aa5)
(b 134
(b 100
(k 0x12d2469bb4cf933d193dd01117a59328fa4698ad4f105a8967a2463945b1437502b188145cf9254a2748810c4511c420af792a2ea93292d2d501899d4406262870520240c4e4a287051d51325491264c58b9a6cd)
(k 0x204a192a3a48155d6a82a646d3d49f244c30b544cbf1b48b3aa867a881afc8b415324881d56b03374f740aac37e0e7a834e269537c853dd32a5820e89cb606b510796a0694916a6b4cdd2864cbdceaa9))
(k 0x1a6c13141ad5a45a0260aacdd18a52a6420b0769a3e6e874b4cdd7faa45059e0cf749ba99204913ecc32260c392d0cdd82a46489027da956269882ac52b10581c7c49d621d6665f9a7133a52acd)))
(b 140
(k 0x1377ca94ff1438193a619565c83a93ab33351f2d4ab89855ae45aa952b27440df2ff334c338c54132c362840932ab6fa969b9267f93a1174cad49d254815987caac95264156609d53e1d54a749164c93ac530c3596a4e90258b7d730709945d070b383be49d5a9d603ac5e3ed71b4c3275ee10307494b32749933ca52d5be2746d45cf92c4e90b1c052594a9a7cb0dfea9)
(b 134
(b 100
(k 0xf911b1c9226f987074dc710a095d9a5a8e224adf7ea326998a1315acdc9337e0e3ac45c653abdd1b24d52f5042c8d41a1a3e8c952499fa050ebf2d7ec6d3745da60e2852d48b1b4f912d8dbf58a152328e289c5c38923234d5eee9)
(k 0x2d4ca449be4592693aa4838e2246995482d4b32aa641a71348d327b9eaa94aba423e7540ceb5493ec305a9d51754a867e98640c40986a91a51748e3e22eb5094a2e7554bdcd3315ea1328b45c8140c1313096d171b4812e6363a878cb48b9482e5172d4c606d313d2d92648a02c50f98197e34902429263bad60eab))
(k 0x19ea5040aae0e534ab5499e236555b4a90a95699a8d9d6628a97fd3562c3))))
(b 121
(b 144
(b 110
(k 0x29cab27c5d085458bf2c4f93a66e4fa64c126e6ba0a7f9e23b4d783a067483a607377ca941aea558881a95f25f98ef5)
(b 104
(k 0x19b0545e86a51d24fa4a7cbfd2740cc7060b1e46308ae6e9fe3892252932102c7304912664a81c1c5891763a4a5fbd495a7e6e9224c99a76a3a8280e6b17497eb5474f14943c5027c94a6acb5af13)
(k 0x75899eab10749d66e539433a458cd7414ea488fb1758a6420562c33542071749c2b640ad4ae2295a92c1d3a0cf8ba75ea34b1c28dd258848ac5ba619a653a96999f61177da661949f0c332a26a7913251f60ab166845c25234148ba0a91b3c92a6640a2f1d039d159e8ec4c45d9e4085774a0a7c824759a2ba5074b4f989ad5aea5)))
(b 132
(b 104
(k 0x14b48c305fa4fa168bab6991c41f34f7e8fead8811c56322f2724646a504ea058224523123238ae819292307d6094635a046535c614fc1c1ae61838e2528d27e8e949c912651d07f34b5e4713)
(k 0x2052b28ced35c911a4b13acc310740893a25a674848e4f1d3e4a3414e963889c8d0930481414893749d5a84ebb4d74151326491186a7a12fd3a424e514ea0a48a2613b270f51f6b83fc4d171a501414c7748fb2358a94bf))
(b 140
(b 172
(k 0x8bad48127d2d4e81eab49d4b49152b1c9930c2449944cb56b9fe38aac29ea51ce9d2ba2e569560eaab27626156c129c9d4048b929d23a4ed3049d4fae420325a59d26b9862c46d30ce99ba06558619446d3c4d740cf94f8754b53727626b3)
(k 0x1f33727572a50e955bfcc33ac1323aa7cb15996a2029f4fcb15351f2655627ccf2d54a7f07d99a1274882d3ce957e4a31d2f33cb13e5d631c6918e59a7cc314f5293261957258f82c5671b41431e3e5cc9430d32e99b849df30947c242b181a4e96b3c22cb16398659957257f81674367a36929feb13e4b92ae26fd))
(b 134
(k 0x809fcc707559ba5230e97e9320b15abf51b405ea8ba46ab09baccab8f9ea74a02c31628f82d636fd7aa268b85addd270a2cdd0a7ba5296c4d313f4b974a9459844d0ab13d55f134932e4c32d47a96a598ca1e89a3e9873752a061272d5351d1dd01296309ea89a471b2d4206265c9ea63c0d5707)
(k 0x9d8399ab13d48193a63acc992d4b920223ab13ed8e5a96681972ab03ea7cfe4c956839725295a0fe9f224691127ea95070fd8ea028158b0cd3)))))
(b 110
(b 140
(k 0xc30cd81a2aada9e74a94f727517081a05ee207152a5be0a57ec0d9a5ac7c0f62e4ea627ebac1f25d3aa6e4ec1c18dd29b94a1d315448da408fd6694e838fd455074ec4c90a2e8fa324890213b0747e6e26b1720e74cb48bc8454c64f61633f3dce947e4a274fd41c58a0674ae27f4f8e98984fb0d0344c6d0f47f2762aff)
(k 0x133a49fa7da9ea53ac9914af52e43d54e4790e7f9320a27f3fcfb3d53ec3052a148994af740d070611d49d4c8216471352902b5335d207542c645395243bdcfd11352b35077ab5c44d4a4ca5a0511fc8e360ea9d265132966e40891ad51f22ea52a40a2a9a18b1c5d1591bd50504847f235a874a953a43c4deed5))
(b 114
(k 0x7558952c32945293a3a9ee54a0683b5cc1)
(b 120
(k 0x3a9fe0add105929ba7b9524e94e8c8573d49f1a4224e6348e2549faa5066a75fa7195239a05be1ccfd06954902dd38dfeb1264bf)
(b 122
(k 0x27410738ceb1737ceb4e8d20dd54a3e81a2a7eb7ca735d2352ac4950329a4fa719224a9ea08bd3ce35252b4ddba753acf540d3ab5)
(k 0x3a93aa907aa24dd528d2408eb3749d38d0344c3abd411391ba50a14944dd32d6e8d27a83a693152a473275ee22f1541c292658aa0e38a6a8cba4465d240a2ee39ba95aeb537cff2fc12aa5245c63f97e6b826e8574b5cb140c3fdfa719d2dd0e944dba226811a475719f675a54f52866ea3e7fa26919f6819231f47fc151552cdd26e898a291a0ad771a956acd)))))))),
(b 203
(b 111
(b 175
(k 0x1176ca331506eafc2be5b17aca7290a3288a9f0704990234b65378babe3f99a52b6c585391fe666683fa65662dd5b44d378b93a5faf44b519a7a4e9da6a4e6662c6b0a272d8b87724ca34d57ee3)
(k 0x36ceb1c66d97b133142dd7e59a2e2fc7f62c1c16f2d5ea6e4de3e399c211eed5560e9ec444e4a91615bacea0b8e266daf26285062ecc8fe51de53d315852ee0f013dc506aa0fd855754903ba55762fadd214d6269ea3f15166176d9384e90cc813a8e341cbd4553223d3d3a4815ba6a8f98b19))
(b 146
(k 0x2f51747d411cc9d36d37314e31b27193a409526dab68aa3f0d2fc3f94a71a3e6ca1a4e952628a308b1fc734c95eb324d41314315da518e6bf2757b130a35e85cb643493289af62e06a9359ca33157e23e94d6d131465d94a539b25fa641fd465891623abd6707)
(b 76
(k 0x6cae4af38ccd45478a1abd0bf5e95e75a527ba568f9e270a2b0b02edb6d98fa569b896b6d373161a70a2b351e209ba8dbebd2a42bd6e5d9625f9c2e336e1a12d51abcbd3642c6b36c8b662d04e983c0453851a3c575e902748e6589720565f11d41274e90fb71a2a6d97a74a3d761cebb0cc7f2c46d9cc365b683a2a3fa8d6719)
(k 0x23c6b14162a5a3d90e41c5b4354eed304365da3f8ae408f6439825303f96e1a718f6b113a438d69a9623baec44dc66c8e23f8d95e90e6d9cc1bea33ad7a719c22570d07b5998b0720ee13ac07f53addb2669725198a0d23990ea35e97f1380a3e14e3daccc73148aadcb938c39d4662af63259))))
(b 73
(b 167
(b 172
(k 0xe5146b48b345c8f3b4bf4f579596b32d1956297a5d959729b33914f61576b2ad28a9be62ca43f95b7690e8a84dd9d7741)
(k 0x9d4d9d72b3f4e32f4b74f421f5b4adb2759b616eed4d4759b95ef145412ad926566579c67890a549721c7372556e0e69921cf1314b709a8b5374c9b25ba8cbb5ec4c9e9155553dae9fabca729a889cd4729b32937e9e2f4b7304fb36d35998599b31326a7197e8aabcc5384b7070d6d669696e45d2d57a8c969ca4391e359364faef2a1c2dd3642fcbb5796ee30af37d469e9823f9132bd365faf6b30d))
(b 146
(b 175
(k 0x2534fbea22ed2528aabe9a9c6ff1494a4a7ce5da12996af4db4d4e345456d666185d946691d49f5e9b25cce5ff9511559a0e8b82970757952dd38c5565a76a6a8a8ada8cbb9caf5ff59)
(k 0xe74d5114b42f5c6969527b8bf2f62a62c4c25ab376917505558a9cf0709b4f4f7949ce9a817b5daacb44b57b352c62227cbb2e555505354f45d4dcbf1f4af2149d2529da7a42a6a2be4e2066ec338c4e546aaa829da7a41e6e9aaf62aff))
(b 97
(k 0x6ebfd1f2bce325aaaa6a75a7a38d2d39dff111397f85ec1cff3665a5885ec4cd916d9696676bfe6afd0b36ca0e49ace70a1e6f85d966d92bcbf31c36e4ec32da9aaf4e37fc54335662fd275783fabcbf335861fecd718eb2bd132cc9abfc999fe59e047f967592fd7b0d)
(k 0xff4b4e73b515554d72fc28d7e5ea2aaf141838fd455fe1fb953fe1abb15e7896e0c137576bd2ccaf7f97273a566d9d6136bb2c4b330511454736c84b5fa8aaccc52fccd3a4e31637f9d32970cd46e9be969264ea1e7b98a8989956cf153d2b3ad075e9ce7083f986b32dcaf38c4557671a745b65a769ce86af49615f0d1ff152c4ed39d35094bfd76a4a6e95932789d657af4b9384eb0b))))
(b 213
(b 53
(b 97
(k 0xaac04e7484b115589a3e7fcd4599b28f89acb430e5a3f96a26a7f2d5676d0b5599cb3d0e52d96b557fc54c50ff8383face2a9a9c64797e1023cb357673847aed7b0d)
(b 111
(b 179
(k 0x21aaac1d5b265614f4e147c0bb5b9dd2a5290a4c8a52dcff130fe86ac25b8bb9e8faff)
(b 175
(k 0x15e7d071c5ca3c3a5ead97e770995197e730bd5dab67697e6685dabc754d5c6629528f039dd70ead8a614ab35889bb8c7fd6dda7f)
(k 0x1175dcf5113c40ff5589a2217f5526662c4d2b161b6bfceb90bb55d0bcbf555584c53c5463c436edabcc1ceb4ac6d8db7898b137688ba54791cc752fc990b7405c683a3d772d05bd8521899fe09d3da8c731dce91ac899fe5b9d2629fdfa44c1ec77718ff2d3fcd91cde335)))
(b 146
(k 0xbb10176aaa5198b07099599768f98b1318a2b8d2409866094615bb098a9b454e35788f28c9d1cd770d10d2fcb639834bb5354541dabd3c8fe62abd360af15444c55885ec4cc515b205ba719869aabd462f28f26d76ff)
(k 0x629367fbb4b14544b5e27b9fa8aaec93a1e90ad24785f97c8f1cc7b969153c50d5e4c13f87eac58b3503fe2b6db8889b76b66d8a528d355e9c218ab138cbf03daf65a62a8c730c59aaaa5ba2a7f2587fa6cbb2c47fa5a62cd515384eb0b1b2146b7554bf2ee0eb09c228c15d463f962b71cc9b2fd678984b5474f2c4bb0a32ee5b171463f97abf8684d5b29b17abb41c7336c2b8fe2ca8de301))))
(b 63
(b 167
(k 0x5e5db0728d554544556e9b872cbd332deaaa0c4c3f91e39946f1155ad962708769fe6e4f9392fe2b0d)
(b 179
(k 0xbd1d5491fcbf2ed27434e147ca4a268f8bd44cbb2053d7fa1ae50e95260e16ee923c814351f898931c289d850d5559156cbb1cb3d7fad4599d2b3a0e8fa1a0936ddb5554f44d1725d97ae5186a72cdfe9f)
(k 0x12116d3fe429ba228983157aff44529729e215583c44ff1fe899c6b28aac1c839b640bfcc5b6c84f15abb49f4f41da8f25962499fa243072f493b8d3d3f42fc733f8ee519625d9fb395a841d66dd30d272545db8c24dfe5f91e73af53f0d)))
(b 167
(k 0x2f41cb294ca5aa08a0db56e16b2d28ef3074d436ec24f9c65f93528d7a478fe0a36ca04bd0e32f6c28f3227f5bc4c3f91ea097a608a09fc9b5897e16a8f1ccb19a857b8d071cd7626ebd364b526e5acd546f126a969764d42ee0e9bcb4cd4a5664dd7e8a92d29cb526ca92e6a58e69bab6bd1075e55e4fab658d919b9fe2f0d)
(b 195
(k 0x3fc16aeb31566121bcb752747d1342cb1a5ae37fbf529028e5b611fc29eda9f7f9cb150db51847b6d6a4da52f11fe939f6a5a1e7e94e8a88bb8cfd1c6bc93e9bbfe5b0d)
(b 179
(k 0x15eff1075b8bf11ea32ec9b1dc7f435ff0b47ca4a1a8f8930bd2ba8c7f4f50d2e4b126cbb7fb9447d0db3830b0cbd4f4bf0bd72c34b32edfe9f)
(b 175
(k 0x1c6bf2f46fa5a2f5ff0b12942eea969ce25aff93a7c0da3fa3ca938c5776902518e60c557973071364f8fe44d4653af5fee50b345e0e7e8e66697e05b94eeaa32fd7a11f2d4e51f45d2771814dfe8b9665f94e3996375096e1e0e71a2e97bb4feb5)
(k 0x3c64f073ae827e9fea48e53fd0b44ca739c732dc5f96e89979585fe7598ab590a529ebb45c97a20eed1cc4b1497ea8e16739130ed4d98aff5251f2edca0ff7eaece74f823e5f51de4f73c5650f15ea0e7eaec8b9263991e11ef1718316436d3fbb56b2d)))))))
(b 223
(b 63
(b 179
(k 0xe922e6c9be9ba3213b5baaa9bb7c58d6eaac65d30714a5eace1d2bd2ecb92fcb5334e54c85aaf56e6cc4c6c96a529865ba331f0bb93a7a9ca6e5c5274dd2985828ec3214653d1fd6a12959d1d4b49cb930c6197b3b0a55998737728185cab94ecb5334a72fcc72f40e2935e97efd07942cc29bacd3eff)
(k 0xbd464f741c23365439fa88abb01484b1093a16ff9c89cc4c41e2f4127d553ad2b33602729552f48fa72aa93ed93c4cd88a921fa75b645556a62a1713059b656a2cdca43c1c153396e98672972528a0ad4d925e9ca6e9db957a5b89f2d5416dbfe42ed))
(b 195
(k 0x4e82c24f599825bbb4bb315b31f04fbf5b25ea2eeb05ec85da7e93a6690e62a16445ca74c4c1c7371d51f96a52f117a78a521cabd38e2222685ce52149dfa27cb33944d93f2d2eca3157b0ad4b78abfc51936589f62c62e146b7384b1749ce8a8e52f49b4856352ce72c44b5ba72c55ff19)
(b 179
(k 0xb31be7295e16ae95bc1cd90876eace7493a464b55b9b31309f5a9ca7b9767390e5b9468cc7c14659599625f9760aeb2aecb92fc431fce72c48711359976a3728d92ecc32c4af31cbf08645acd3e5b87ea7c5f23ca32dd6aff)
(b 155
(k 0x1274045a93e89aba5fa028b9cab2ce44e53e4793711026dcb6562889b953315b72a0e589b65bbfefa1075fdf47b5e423ec2ff5ac84e70435d841e02dd36441e42e54d8aaaf4c51fcd94f9ce3d871bc47f3fcb71ae7b3156b2d)
(k 0x18a9b272be872ce55d8caaabb3f56518a72a52788e55555d8ca8d1105ebfdca8083dad4c14a5fab8ac21feb8d9632789131074391f015948b2d447a023aa4ef127c2faff7293e3a96a0868722c4b2faa32d5c63fd2957cbe90e45d3d4b5560f1917e4f96afd5dcb4136bd28d0788808f5dc1d7a3a98a548fe4f90f2d56d694e409983af65a938ea9ca6e32e7)))))
(b 167
(k 0x21aaaa8c9f3a48f504bf272a0a7a1fe1a4fac49ca5227a8f5f878a3c87a0bb41fb5599ac270a7a83a8315)
(k 0x4f5210e3aa9fa88a7a595114a53e273133c4ff5a82f67aff444beacaa0a9288c1ce372bb45391e266e336cfd49d6a59889accc5272aacdc2732976aaa71bfe16020f5f90af69eed049dc57a6d97671bfdcb0d176282e583a165ba6e7096a216bd1665bad487334d947d3d11f59b962616737869555844dd625da52e5137aaaa6a3a769ead487272aaa22a3a764467a93a529f505ff15))))))⟩,
⟨(b 107
(b 121
(b 75
(k 0x9f7da4abd30c4a4a8c350b20d4140d8e61b8d1b0e9419ea5e8ea8c8e386a362f606d7071489da8d906619174352341c28c6d1340d66d9132578a29346b48a3618e4d30cfb2cd3e53d352cd4553521494c3505061669120cfb8cb74869f68d90d46cfa929ba2370d3a5555153f4948348d193ee5622eed1c682d5)
(b 175
(k 0x6e9fced1c4fb1dc639da8d9b2719f71704fd36367da3c16cfe298ee4fa6ab31519396614ad58d9f6f3)
(b 195
(k 0xb30712b8c64191730e36819a46b0836b97a7d98659a5281a36378d68511e2389e51906358deb72066f9aa71a2e3690a38cbd48a367d86ba94b32f4fb3f9dc529663f95e48856dda59c5d033a9023586395e59c5d1f46427d664194713a78a32bd862bdf6dd)
(k 0xa0c047d9666ec646a96e6ea6681835636caa4b4b94bf48583b8acb746c245ba5ba365b4be4a81bb40ae2bb693e15d06549222831d3b8d61aaa91dc9120cfd04795a069f2d8466368f20cb74a4dd40cfd236819ba575183ecd2a33752940d412da319071d0fb6abcc7d8ae749e64789f245664196cff21))))
(b 141
(b 110
(k 0x2647520c5718c3716e47cb72da6a3a8c68f0969a93e2d976770c67e96e8ca3e0c7193f66a4f8ea7f0a1d062e81a268ca364ca3e73)
(k 0x39bdc93a060e68571b1c952ecb70c71d62e8387515c73274e21cd2a5ba061cc688ea8f2dc6540c9d9faf445cb780863d3e7e8aa4e8f92a61847e9e3ab1ca92ed06dd09d259fa5d8e649cdd4d507364bb3d64a122b72e4d18bc6c1a6328e94a5497239894c2cb70b7a6a7f1949d1b47d3a5d8730e6c7204e12bcdd47cb716e3f92e39b447d2ee2efb))
(b 161
(b 132
(k 0x1c51ebd0b7a79d292a820e2bd8ad2411f1744c775ec8445e82619cd0d21a07f86c6e46899d2c9)
(k 0x25503059c34374a98ef527421475599a25cba42e632869a2fb0b63993a1b839a0cfec90d15c98605b1ce66c34a8fa1a2917482ba44a3122518e6710e6955e81d51e318ac7f4346f0f63791e868fe5b1ea81a26869cd661533f1fca31cd1d4346569286c5420d72548e664d3636d90fb8ca16358ee488feca886b24bd1023faccc72ecb65c63a2024d20d462ccc92f517434e65250d133a4a330b49e9add))
(b 136
(b 181
(k 0x10b53d6344d1711348dd26ba14b317b0349c49ce24a87f59a6a6ba9b0d1172f52240a4e8195e50e26dd07f91946b4a76123a496ee28a97d524732ee5248e6a2cd15434bb3269b1b)
(b 81
(k 0x4a5451bd25213b441a360b6a4b75663bd0c40d45a0a2a516421db9155652630915e8eb1cd667508b9357a61b444056693a2a41a3622f4176885acc911d51720d299abc41cdda5e9e64a8730c7352445b599930d)
(b 61
(k 0xb310b61b75231dd1b122a18dd59e6abca3a8aa426311775a5291a2a83972818b3375032a473a19d43b60241c7348d1746ced456521664b5a48346e3a22f034fd0b48d2946e6af110b5ea2a898b4d3e36d11271a9513b45866aa89eb3317a64c9d21146a6c6efb0d)
(k 0x11b204952f42697ae90ee4b8b6948e6c9122378e69a8b64facc178b60389a42839896f14b8f641868d2480a4e76bc4ee22f351cd2916cd123a2d8e62cced94a6a2f37d0494856aaa8aaea42bea1a2521f434b60a92149d378dc4f27e6a2d2377990d27ce66b))))
(b 116
(k 0xf9245171fc22ec78093e48bb44d5e2b342c4349a388aea1aaad508aacceabd883bc69e9295d4ccf35361ad73ec05723cd32913f8ba4aeb215aa78a1b2307f94a6e379f2938ae898bb1ce06918378ef2925c7f21447adc736a87c8ff011073aa7e9142c15e6a3b8de47a8685acc3e5434ba16488973fbb5bb410a33890a0692bd1efb5b92a3ee1a14f7a9a50d49c7ca9f036b8639231744c8ba267cacdbb19)
(k 0x7dc35032cc49d72d730cd1354b71338bac67d83ee2e418dd8e89b741fd6693a367d9ae6a903384fb3548d9ae59adc488e64789fa44fe4ab7632af))))))
(b 110
(b 97
(k 0x48b74464a647a5a758eebd206c991f4648322c7311fa5c0dbac548c269ba4194a619ea7d8535e83e94c9f9cd1547c8347b7c17b035c9226e8a1c5d034bdd616c671fd0e08c8f1cced10d322331b2a47d1dc2668110c0cdd62b6411a028a9761164d35c89a2a79294c7238fa39863b75062f440c42a53a4f547ca1b1ca6cd)
(b 115
(k 0x19a4d8c99cbd2bcf70f524467579dc13f26b7e325f03a91db2086594e99a48a1c0ce9d225ba2629d1d5b2831194e88535cf519d5e91833abc871d5b28f)
(b 117
(k 0x3d4e12454342c18aa57a8a51dc9925616d90755b9ea4e9c204b9fc2cf74851b455451cd2d1ec3c4e619a6a258f7011d5b28f13a709355a4a92551541c9923db27d9da83)
(k 0xbd489cc231ea54932364dd4897c6b9523a4d73754a5e95e530d935d3508d21529fa4898e4ca0c339eab68a0ade026e886a74a92be32404a90750ac9236a74514be3a9fc21d3a7699cc613a33bd4dd14a4295e18c64e607f85a945c932548b3190ed3f953012d83688c312dc8516d068f))))
(b 116
(b 99
(b 65
(b 191
(k 0x5ba3cbf16426a2e5b883b5d1e329d2753345fa0e939ba1b52f1345931e2e6696e3751974a4412f3cadd7e939d62b85b924d1264af1a4898b91744c4d7483f9a23c8826badcf7224e71c51ed5)
(k 0x2a2f7435332a27baab212a297c940e7b6d462e479f681c6449e1ab69d65ba6e7b8eb39d0d3de563ea066683edaa32add333dccd40ce98cd743a8ca4797e7493f4850b41d0d3c5222c88f2fce942d0d3ddaa1ab130e7a896e638b24aa7f173c4fb40e334507ba45d247a326f92a5f9ae08f259227490ad90573c5197bb54d7336c715))
(b 89
(k 0x1a2791a46135ca2a068a8d21a4c537d193dce740d159f9c48c9ae3f9be7b98e4fa545162e2dd0d40e027385bb44eb3ddaafb0662796e8090742d1949dae1ae494f8d70c4b7101429ce348a429f076b8624d25873134851e51335cf72dc0a46e439d64483ed17688a47144c96399a5ab2d)
(k 0x859c50d25438c0c7d0e7134597a9f64a83a63271254f76ad1428a7e3e86a9ccbf3a503434e227ebf4cce94a86a9cdf701057388ca5f8652fcb274881b5ca51f53e17e4d45c3993a5fc9ce90695f9d2796acb43892a04d289943990e289c47d2564a7d8c7254592446389a579962e10763cb431e066a9ea839c4eb4cd233ed3a2027145cf53551944c8948c953edd253)))
(b 97
(k 0x14c9122495053489c4fb1378399a8688ca3cbf819da103769d4c56c9f60874ea1a530a68f3241c65622e4d3ed92479cdbeb9)
(b 106
(k 0x1d491398c5799aa123453cd7e8ca2c398be2dcdd434e7799f68181cdba369ac63122773ec95122249164a8da3b96e5f8b82dcc65f40c505aa7739d7e97073248fe5f9433153f2ddea7da2e1da85a5cbb464f517eb73ecc73e496206853e47945c4a86e7c8498ba5c2f8e67f0e6bf3a8c31ac371ec531e44b06b5b896428ee118f673a5c1fc77a0a5a629ce8c90a7b9cdaa8f)
(k 0xd645cb4bb035a5dbaed3d4913ec389223b97e808b2438a6258f623d7608f011dcd73d49517c710cd8c9ae39da2590e20e60f3c42498c4b454be76a452ea5))))
(b 122
(k 0x77314a91377a9c2969be64a7cf7071c64d63ed1e76922458ee4182fb342c8d700297cc266ba4472048f2750648b1447b7cf7519924aadc19c714e838cbe85039c1e4e8196e6742d013d51e2622fc9d1537c5746439a4a2b8ca4e91c6e9013445f1ce2e6b1ba7c92d1cdc64aa3d2e1ef2523c2b8be2dc853dcdd39c714792d46af)
(b 134
(b 112
(k 0x1073dc478fe0b3131197191e831f58a40841afc8166a8c972244dd1e41902759a29d0755d91217e51a9690a028397c9b9ba83c6ced25440e022822b42e0e8c83fa8dab2d47916af)
(k 0xfe819c6839525188d8a53b124e34a4f7134a36aa3c7a84aa3ca32068d8fa83a0c916c85f0e64481ce02d9254f53551e4d0734a9dce75799a4eafc9f0833dd7e52838e26a53651b40cf53a59a4c8d64785f9d48b22420f2d5f8463b9ba38d1b41d0a8f3cd5ebb22618a47a947525c7d2a4f72bc8915e957aa0e818a905299e367a90a81a0e5487321d3e3aa3c1d53e5fa0db2b9))
(k 0x1064fb34a923c146df269ee4aadcc509a89fade32a59b2973dc67033924f92563251a6abb1012f9da38a36296ed1ac7117c8c9f28b9ccce518c314c3717c2f9ac2fa8c44e6a8c9f6736ab151eaf)))))),
(b 136
(b 110
(b 99
(k 0x86c6d312c72548c03b7fa46da28f6340d5e78a472d47427d6e438ea868a20775d96e47406ae2d5434060678a3c6796e092956ef4b5bd1b4fd5e7d055578c6408e210b23ade4a286b7434cf404b54edff1504f9b68607ba1cb5314850d40ef2918752de4ad70ffa19aa80ad20ab97a53a548cfe868752ad015390d5ac144c51d48c811d58244cb510e3ad0d013d59e05541d0c914056ee9)
(b 81
(k 0x22ce75798a8f0873d889964911d5054048367902769a6a725497156458fa748874b97e4ab0407d319dd5e4392ab524a73a3a3da4294a2a799314852941501454ed3fc871d59e48c77375035a881c75a608ea448e82d2d23485291298295e7d40d829f)
(b 90
(k 0x106ad29c7b2fc2af0d2b98abb0774f85798c7720c5b1c54e5d96ecf074a7c5950505178aba7c7d22d8ac109f6287b21c6e9829f2ec8e10d649dc47696c1374d73186ea7caf1447b44caab5)
(b 117
(k 0x1562a8e2bb314b5274a71134153a3a92acf0c12a855954b5478c65392eaf0aa2da065b8fd39cb5096add036baec8e318aa9f505609a69f)
(k 0x9f204af2b4cf11e5dc4d050ad29e864eae64f827d4f43404d52ae0a1934b416461577316ce955c9ba5e8fc16ee13f0507b5391b2dd3e4a96cadb1d342ad766088b5a9aa678c935c35c429195e492dc6097676a2a5aa465b4f85590e5aa9c9d25482a4a6ba2a9f25cc73b03d4b2cf539764b9826a956698d7404f51d42ee8eab3551608296caacf314b712d67aec630811c5d22a98ac122a82b4d3f29)))))
(b 104
(b 115
(k 0x1025791e4f93a4a91c551c4ed089a2c9523902d708e103474a90a38882a8e47214c91c5162a96c25ac645a8e0ea4f91e47254556b8e2bf21a1dcb523cb721cad138c9629829105523881455fe828e24e810d6f2d15d1f404c53064aa3)
(b 119
(k 0x12310540a8693c7427dfaaa9da5b58d4711d40a0b291547120a4f8d270a52aaa8e8981c31d438ec9527d027f57c828748ed0549502389e23ea8c414e943a4a3790544d8a912fc3e93b2fc910bea3a590e244bf27c8b28c4f9165f9564e087a0924a32fe0aaf)
(k 0x1fd3e8b13b899fe2bc810ee4a86a8c27d023f92213f2d404ff519e686b14419ce319163141f53e579e32d06f57c346351afc0638da04916488b2449923c85578ea43840c4cc962843c15490fe48c4cc528cbf05f424c647abd6eb5)))
(b 106
(k 0x5f94f2709127cb51c5015f96e1e66997e38a7cb5245826ac14c90a0c042a8fe38ad4a347879d2ca5abf052043cd2532892282f14ec9d82dd)
(k 0x256464f8e23fa264193a3ead4bf2ec35c93c153206369a550529d5a5db0ca30b530547244952649f7491e3e8e927c7d065b1902a744e0a2c64faf680a4a8e9029942c2760a7492a858fa52d6333d1e916e853cdd631414eca35a85fbf4f34dd3e92c142557e4f9063f90e458c64b9265051d4b509494f353c4daeb7))))
(b 106
(b 140
(b 191
(k 0x459465daacc71f457c55638b513bbdaec9f55c541f2ff27d5f20582639e6649aa16ed547d034556616eb5304bb08b2dd6a4f9760b77fd654f4755f5191d574b06b4f83fe527ca2c8127576488fe6194e678176ff94d8cf949422d5741204f347582648519f44a61a9d1d4c347d8f27)
(b 166
(b 188
(k 0x47aecb529c559f2678e2c11762b7294ed4147d051c582629925303e95729bd894aac9db1860ca60b6f0ed6798632562828e2539295053152cf3205827f)
(k 0x1635f4ed3f47c52d8227e82ca51f495623883b67a86a42b128c1fe3ec11c6be9f4548288f2c50328cf9908e29d9662dcb14fcb38aad430525a0a9e86a7a989418fa2a283639582c67f635ed154165245457e4b4b1c42dec7059daac05970aa0d8c8e3fc950d9da562bf052c54f5ed6f1763596ec09822ae0a6182baed0d58d8e5301))
(b 141
(k 0x519dd2729c22d8a518915a85ab160a4b9028f1416296e808e640882b3e4ab12ec405465883bb156a3988aa2d76ab)
(k 0x46e9eb74fcc707f23d6ec929e6091e638e279a74b32020fe82a747d101b7a42828991c64e64a368fa7966116c94155b92921055d463aafa3e909aa7cd3d2723a2447f18c5f5a8e6459ce80b245463aafa7725a5a120912c58245d444fcb147916d52ec296b747a0a5893a89ad447562459765a8ed304ff271ce45892a692748a76256ed3fc0682c5))))
(b 122
(k 0xf591a5a9d1a66097e51aac4e992499163e86e5a9f2518589548111c7d11b5aa127da5a85a3d6e82823a8c8f3e473324b134d56df09f869622756a1c52643916518870e62ea3e559f2854a58ad5)
(k 0x10b49dc27d3ecc904eb1562d52dc459865d85db9c2c73f7fa46c1215c2519a65b843ad4a327c6b34d0539cb111e3f843add467384b1cd0d589a6c56aaac9f84391667adc5ba7f1502e9fc4b1ed6e4296a8f96a0a589a6b3)))
(b 112
(b 141
(k 0xb5204f930cfb2a289af68596f42cab53c55d2c5946d02af96a156c91253fe7ea5a7a8fa6ea0a3c9d1637f93a7dac522dd0b12ae4aa096a5d892d2d4f4ec968ea94c4c61849255050952c42652a0a6f4340b5c5188e4e90294858a74695268212f8fa7c7b504f94a53b8484fa2c632048f1eccf274930694fa1655ac64a27c22aad27cc62aad4972accf24d92c7)
(b 166
(k 0x216c32969fabebd96685956914ac485569da6294a5696a2abd96af904070690a7692d8d4f4ca3f05)
(b 121
(k 0xc2ab4145d84cd050b4b52b3e64a849d20eaab4b56f42e260e747a4a3fa650b31c44e02e92ce6e07d48ad48b2cc9327427d8e7cac592dd11f5d9ea9d8fea191d4862612725204c750c1575f7caec27cab3091e3a9265296653c4e5a3e43e547252ed43206963a541494f32ecb32043cdf282902243413ce265d95444dd2599027998c44dd2599e6409fe6ed7)
(k 0xe9899f2a58649558e414255d2828fa64a44613e4a7a82349d2c79bb74811766387b27c5048e3dafcf37c88717c472fc8f1549d93e5f9467517e5393e5591f5f8984862640a3c61282539061552abf31c8e82fc748740d5f8998ee920a439f2259764abce6ed7))))
(b 124
(b 111
(k 0xb122691891cec711fda65fa54f9244406464e9767c9fe04591d5a91205be62aacd51f47cacc1ec631ad5a709560734f8be3eb7d2a6a9663497e4353703598c934e8fa55b7d22c709d6391e59962529562cc954bc49dfeab1f5f218e55d7d2f47c253a47484b3712755bfc9391e4a8c6a5a7522dd)
(k 0x55be411e995da0245922499aa52c23b514098edd30c8b434b358b152302465a2448327d233e4d6a587fa444d48d4b18516bb1fcc75592647b7c07163ab53e7a9aa4c94a5d886ac4274c6ad22c48d2a4191e5b2467f1b4f93fcc555966d3))
(b 121
(b 132
(k 0x6b98e7aac4812647d30c13ac12c4ae518664852d21ca589843546812653eab)
(k 0x236b131c2c481489864c85da05565196a52848a6e75294ab2ec9f44d6f3e52d11d244f93a95652d2d66dd3d4d30245133ab74f55995f52cbb2d4b3374c347c7d16a61c8c2e323749f24087a2e976618fb375298e05d9de46a505891cb6368ee4f8fe9909f238fe5da0689a8231a0413e5b869463f83fbe5056e913564811fca3819d556d7))
(b 115
(k 0x1c4df2cdea1227c91d231dc8103a902479287548c392061230b7c185238d878cb55f9481d51687818612061ad355b5cff3849d20a0818fac412a812c46d23a5a928924e8e2ab6f850d2355b5c951c5a6c3)
(k 0x58e0a4fb04df20a52ac424e993a6460c6ab2c60aa7354b5091569565f9464a896ad49537d2661b1c53dbe5282566ee90913753a3e90a4ab1d6a4c97e609fe6a826ed752891295ba81ad48a9227cbfd66cf)))))))⟩⟩,
⟨⟨(b 104
(b 106
(b 188
(k 0x11b1158dafce1344cb324a711640845ae4b18d9fa13a64a2c818383e8e2b9415c2dd3548d81325c8b19c91589965a9aa78a4c19522519121fcf141d020c71b21d07202929fcf14f87121a928c27f11c4b1bd620fa6341c913f40cb1b3eaae80a0e929fd7ec1)
(b 182
(k 0x2768ecfd231cec957c0ff4f47d6e6497ed558c2774f494fe0795b90245d3d257e8e246b74af97ece8fe8e9462538727479182bf326c60b73c9275f324811f4aa9ba9d16e24996859dc1c204a37e9a26aa0e2a91a6487d17cb9304c953cfe0811ac1d7f470fe4490a388c93469e07a89214612d33f29d23346761fd154754b3545c4fe68a2b3b55d4f10a5a91f6332858a14e73c4934751b17)
(b 140
(k 0x23f1508ec05153fc4c71234025a267eb7304b53f91b173f4e122e2cb1d5ee26af8358ba89a443f9e4852347128ec616a4723c5bc14cb2c67707)
(b 170
(k 0x1fd6ed5017c7a7f5b982918e31710a8e83c97d6e1e582538791ce650f47145c0f62e32a4685b1c1cc9)
(k 0x454be5ab550b2fcc13d450d0a609ce6a8651556f1708b994794ecb532d0a5f93b1223faaa51a768e9945f9e5820ca8517c490f49158ca8a3a795bc1cc90e748cf54299204097c521d8d620a1644ac6b76a83fb04bf3dc7124c8d1ce608ca49a04d502297c85448c2408ba2a8fa17ccab78b88d2ed3b54c79324b532cbf065b18f2c1049428ca3c82adee26b1ade0f3f)))))
(b 99
(k 0x11b1cc235225f112e93c424a6348b543ea7c259fa868e649a04cb3841c62a74a46828c26892245447409cebb03148912309022348105e23902712dafc1fd4a3a90a3e89227f1320d074883fc4d02b71233f9123c458e6224e5518c8591b84e27e8c21fabf0de48cf5384be9898d220e9489123e98cb7688873f449cd63790e7891c8998cd11e4439fd02c1)
(b 117
k0
(b 183
(b 78
(k 0x2446a89198c8d205ce7e93ec512718d077090241d3e809aac132c8aa1682a3e7ea368393eb7)
(b 85
(k 0x1ced12dc7f32c71102b5234a18ae78a027a88399513709ce4f91a0e12dd349f3c4e72364eb9)
(k 0x13e7f204739aa4c92e4fb048b0899fd12b7324b50329ba8b2dc9646845dd283a2ce72dcfa4f8aab908b6e9ce3d481629aa5aa1a1d2f5404d53c5826583fa2e45355072d56e64a44248b6309026890a6296a5b893ac4e139c9f2357224ee72c47393ec1324b511744adcfe2c4e1304573d48d2d4c90dd898ca7aa0e8b8ae469926316246902194dd709aa64c9d226b)))
(k 0x38a2c22685408aa6892e6a84f9fcf2c103ccfe26b72d45b8f2939e26aa2645a448d107948fea788d9c27f3f64e8b88ba033f46e2622d1ab9)))))
(b 140
(b 120
(b 74
(k 0x1034cc2d070794c95e92c9cfd04e98e0a459ee11a94a64af1fe4ea72a4466368284de53074642ee531b4fd258081b4c68d4bc4a606a949616234812e415cfaa92bca393a3c23502838c61fb4f4cd054dd2f49d0341dc21e52741d032bd52cb)
(b 102
(k 0x47caf40d0b4cc830b24591a41ac42f95e209021f47923481252b8a9b198d879205068f)
(b 106
(k 0x5ba3c1fd4e40c9cc124e46823c967f83a068a94701083a0a8d9fd273e824e4b174fa329fd4e58a2a47a7c1f53b8396281a0a06b519f4811e48d23e36cb)
(k 0x8593a46bac5388d9e48da34cb75a0e0fe9f23d0132c3fa0c4f8fe36a9e0a99106162572dce13f87f4c90e4591e14383ac48f4650a36903454b115b3851b93a87073eae47e91a25307029234658d9fd6224f29235092e2849fca3478239aca310c6324e7f1958281))))
(b 106
(b 125
(k 0x46d524fd3c495fab73c5072c42256e838e249024c1d6e0fab7549465f07d7ea0610ac183a2a25b072a4b58b91ae1)
(k 0x117324852ec7d2324896a4fa022d49f406e3091013fa0e7e9760fa8b4056a5f0965a99e4f9c44060e3e9ce0fe651553e0bf013f56e46a9c33901244852de0e13f1b3f95246976b1102474a345e02589fa28d3141d1720a7ea4a9f8939947d709fd3e105709fa7f44c318ca238be3c93b3e9632747d93c1d22c1))
(k 0x3847f3f44490248add1532cbb070add96a92341c5523c94e6080f3316090e359fcb132d153f4a95b98a52893a9d4342c28721588c66b2d51940470a1d731d05d9d4e138902478812448f2a56e629324e94aa322a548488e25293a4291aa70faa95a90260860a440ff4f4082fa3d2325079245159f8917ea0f135b98acf)))
(b 152
(b 127
(k 0x79898b2b73247d31491049e367d53d725296eb11135b90a6a8e210145e4a1c48748d2921626d1528ea7093246d131fd1741c0fb313fb8572c1)
(k 0x3aadc8523479204891c4d108b3e9c2549224491a47906b909338a36418fa688226a538b447d608ca47a8cc92c412954b2d925254f12235a527b8e28d87d43b4c458c6359cea75c8f21acb120ca91fc871e43c90e8c93ea75b9460f531a4e65a0228d4a2c962d103fd452265adc3850e7eae5831d))
(b 170
(b 74
(k 0x9f3242c5324881152258c9ca532572cf34ccb1e4a3176539261174dd274a526819eebf659a62025d996b12d50a0fa9f09f3cc1d0345d0b0bf27c9d28cfa141b8cc55f36c9d82af0c997842cfd43ab83fac46d28cbf4a4d330460a4658a9a8a947010bf57b2e6e099216c70132e0e3846d2fcb140cf732c4c898a64af4a52329cfd28caa17e993a898d04fd52b064ec3)
(b 86
(k 0x294feb707f53972cf49cc9354791174c5825b90a202852de2a6a9926588dc9c85324d57eabca3)
(b 80
(k 0xce7f18cd309395501214fec12d441d7257883dfcb7083c04aa1fc674047ea4622a44a393abca535582cf26e83a4e40893c1da6919fa10b48caa80a7f371d4b8a7e7e95e9193a409732735413e7f4c902bf972a0c1d82093a9f372aabcc9144593854ec31498d90640932489a67e8be27caf2149d3149120eb9204fd2d483adca553891abd0b27d012dcb93f4d5295831d)
(k 0x13f1b20ca333d1d040ae586488850e67f4752324d5eb114a24c852dc87579fa15ec32dd9e20eb930cfd15e8aa0e7eade3aa7))))
(b 86
(b 188
(k 0x1527393eb90ba5499221ab129c4121cd35c94a3cc74bb2fc4b45f24cd15f9aa6297652a8c4894a434490869f5725296c6d245621fa7f14aa0a92929aa3e9ead13c582cf08d589965489f9946d29c1f636c9759aa1b4c90154931b6594e39afd265d81e9fc350588f4fe3c9c2650bf27cfa589c255204495fa389e26d6095aaf)
(k 0xc1035c5c871e56e1ea7d21d726299252c7454a8c21ab18aa7e7e90a6a868add8254b3c215fa9fa2a13efd2a85f9546d215920a965a147d3253fa3a0627ab116919562f51829f34c58c6a46b2e2e15258a7e3cadc8d194c934daaaf))
(b 125
(k 0x1471d5aaa4c9075cdd324ea0e3085b5490a5b82ac9d02c3013efd60c9caa2fd3b40c938396e0554f9534f428bf649234551d384a7a468aa77712362eaf)
(b 119
(k 0x1276794a5ba764cb442ea4e7087ea53274050345d9ea3ae4790794ee6e68a8e83892a6481384653549f93b0c9b8ce8b88bcc5233f45541dea1fd0d41e020ff17155033f5074f9493f5653443f65251a05175142fc7a85a02439233f4ce48cfd4752d4fdc64eaf)
(k 0x6797e9906322e3ab92947904dd7e55384853253224e21325724fb0c5b9726490a26e64a4ec38c8c92fc8d1e45fc9caaa2abc435725b84362a839013fae4a52a4b76781fdc245a474905ca4cae1b8fe33dc521049973717a90a85a325bc355e27e7f2e4811c4d141cd52a483c0c4060e2da324f9aa759928d0d1468e224b49435726495f2761ac4a3)))))))),
(b 147
(b 183
(b 162
(k 0x87b845595e959d69ba265b9eb3f324e512143dc272cc412770aaca16299252e329b84fd5e67b74f57296e6bc1cdb)
(b 180
(k 0x39527294dd1078c9334f5316caccab0ab628f53dd1952d07599f693b24d70569b2eb3263270956a19eab709fc65d6989567a9cac7)
(b 99
(k 0xf7679e2b315ec736ce55251941c13faac65a620cf541db272b0c3661e579567aa0e6d9eeb718698a4254a0e6c95ac5)
(b 137
k0
(b 81
(k 0x1430b4bdde22bdeaa89437598e72875accb78ccfcd915152519619b2729ae5bc1c2de167a9568c830dd69b2dd49486966b85bbecd943eba72cc478a32a4a267a9ca5b86ca32b343cd737527394c1314f52acb7ad862bd53744c5ba1e62bc54933c4dd6f193967e182d943c8332487c64c52ace598859b64c349cd3284e935ce52de0f71)
(k 0x99bd46544d2b0a55c9526e88cacd92629ca7a9575b31c2adc28c9ca7acfc7a98257a1e8c98a72cc4173276c956709426ea9674c1cb7))))))
(b 181
(b 199
(k 0x1275a51b1fc93d7cd76542ce43173e42ead94192a72976a88648976f35c733e5512ee36a28c32ee4e7496f49cb352ce546e433111a6e859b4c5b45caf254ab2c5925b9ae618a59aeb32246b17c832c4c5394c73fcfc162dd649ca508dd395722bd211928dd2c162af69cfd667489d9f34b0509ee77273bd3f6196e1b2b92dceb2edaf07)
(b 203
(k 0x93b64eb3e4f5089cede254863ceca92ddd67a890bacf533cc93fcfc374d7be893b64d7af98e1877d2ecc7519d27c9ca8bcc4242b72edd6729f25cb6c1475997250c6db2749ba7c841b65273a4a33e58672878cecb72b54928d213e436676bb45daf07)
(b 95
(k 0x6c9fc21ed97faeca52acf93acf5036a1cd72bdb2679f27aae475b0624ed93d4f72bd3f3ae763adf2c31ba2f956276e92ace2112b14a93f2c4e93dd66c9)
(k 0xa30fe4494f3f2ac165ba6b966849cb070ff23823acce935ca78398e2edb62a5094c4cf11b509d26bc1cc911dd4365767598a5ba7e6399213150ec4c7678d74fc2bdae509725d9ca55c1cc71b25c98edb3271a6b0eb619ea62854d2c953e4e964a42d305dbfe7e908d915ec95b4b923693aecb783835ae5b6b1))))
(b 177
(k 0x44cf141d3f36cbb1276c8bb614c36f9a672cc433d529f89fceca945de26d8384d935d7d3b0e13593e69a8c5d9667598261b7cf5396635d05cd766267a7e63a425b81ad733141c59b24db2dcc7368a930cd3284ab35ce531cdb5187fcc49fbd513394eb36cd90d95dc1e775515236a2e7a9ca9d8afd7599514f546d0f396621d28bc84d73960f3d)
(k 0x72b645564e55936aeb8459a929f8b8ace7a6398af54c441dfe8fa8a95893d750778810761c9eaa8f9b6ff3bce5a4a421b30b3bce51273257d305fe5b83064e509caff6c855bfd0b49dc231d2775d5410f4adba93aecb77f8879574f204a550d0b49d2b7085ba7dd615edd43cd721e6bc2ce56cd766309))))
(b 183
(b 131
(b 142
(k 0x4daad5b2a4e30b358a4e56d548b0c527ca9ada523a4f549d2932e0e88841d7265aac49dd6c99f8cb2ccc12d4ab2bdc73d3f4db15e64b3650a226c98a27d052acf5445666d8874a57244c9f4459731)
(k 0x24e9f38caf394fd3a56d4c48d9665787f38c9d6394a6197211b5893e88a327cb8d92f536c1f214bb8a7cf583952c3275ae6d94a5c992eb12946d62988e3889fa394b325422d72d73f4a183943465b6d9))
(b 127
(b 107
(k 0x186c527cd9070abd8a87826ceaf16cc9caa936aea823698541e526d9c60fedf38e930b1296f98e719ae1529535c83acce36cbd441d3f7aa2671b943f95225a0e6d8515d307a48879675b1bb3f36ce5594fb4d9f319)
(b 99
(k 0x1217ab5c0bedd5a9eaaf27441cd95081a56a8f20c20f795aa32a49065f6b982b7294939c26e91e509cac318a1d307384c52741f45f719b7375a8a2bd6324fd07729eec72327a95e0eb072956a989b613196d0cf144d0742cf746483bd5b2242f541dcab3)
(b 83
(k 0x27eb52dc9b0fd59a4e7a9c64ea1e20f2136d3121ce35a8a53d4d944dca29693be4fb4150f8cd943dd667298e5b844caab331ca135cdb16663c64b70e17b9725098e62dc4fe14259992df315313f51936e520b372c1d313850f3dcdb7c87aad4d935cc9314c171d547086fca47f548be729f235d19172e5274c53660e0f95acdd196d9c745)
(k 0x1192cca72d438e6e7a874c1e32166f572d25710f59fa0e5a94e6d90772c84728ea5395e7198a12a59a2d6a5f0d95c8b92dcaf8589fadce321c9b8c82555ed729cc17a8e32e4c5728a91525ba3c870eb3e92a469cac73f43f9522ddc646a627ea856a93))))
(k 0x95a624fb8507394eb0e3524a941d0f7098a6e9cab1444db0f531898a8ce34fa8a0ff49589496db6493a1e6e8af83a6231c5f32cb30ab2fb150f719366d851c2cf532d27065a8d66e326db2f1)))
(b 191
(b 131
(k 0x1212ed3d055acdc263a7c5db6cd7083a85435751b3a6626dbf561093d553d43db27c9be1f2c92e4af19695cc45d9725ad54a331dc26bc4409f6bc1d8a16528e0e9f37dd688863be4df649b6146b336ceb6cc6426cb32a5b263a7e64893c1d29619f210f28d56e16d875a34af11a5998e5c8ff311864395e5598e2bd961024fb0c8b2e4a92bd5f5dc1daef1)
(b 99
(k 0x44c102b36c98e2d5b6729c60b598badaf115244790ea1a4e6195e6bbc41b2c16196a5b9b61c28342c749b29f5984fb84db1c2c2ad52763bf42ddb2639ca6195e628b326e8395e3aaddaf19)
(b 91
(k 0x31c38572579932718e5cc2cb735c2cad736d6e5799319232e51c6ae9e23990e2f96590b0a7ba221c6c736dfab5)
(b 83
(k 0xb726d9917cf7385491c26197e5b97263bf4c12221c2fd46566639ae5f982719cc38d871fc554bc812fdfab507f2f907465315256a789c611a98a0eb3364c331ce339d146bb3e9f8938d707c28be23ad24da62718b5788e590ae22374349dfa13731063b25ba5c9ae8996e9bc1c74b8e3365)
(k 0x44c49e62839b671871bfdcb112d4599726497e1c6c714c4708c7d36cb35abf459b426492a94a927198f190b5639e260966a4a42729ee15ec7254c33242be0e6dace3345)))))
(b 177
(k 0x4fdbec93d4e535cd90bbaf9866b9925aa321bec92ccc3659cb310296f95ccfdc27489faedae639cb070f547d669b94a8ca2621ebb6ca0e12abb2bc3d5eeb341592e3)
(b 157
(k 0x17150b650957c7f2e3312a4f945d3f0e2598c327e626090655a7e2be8da8ad783ca4b5)
(k 0x93a572147cc944cb53d47a9c241ce1645215d6ca2b56a41c3e6fb2137ce538d623e5072d47c9ea759937d152989367c9c60d790a4e94977ab4c49b83d953e1eb3f4c45da42c6c1ce307cb5d76df45c246195238cc37c8eb639d238cf931c8d9ae84a4e9f96a94c1ce94f8d94fc3adae6cc1c41dd66ca365998f653256241c839f2c93a4c331cc53ad1719))))))⟩,
⟨(b 157
(b 131
(b 106
(k 0x17a7b9ad74a941c156d75f97a6182ae0ebf2f4ed21d160a54fcd48730ced1d4f73d051af5313b4734f9572d0bf5e9524fc344c4d755898b9d9285a7e3a8254dee726a3aa16559b43aa8d295e9869b)
(k 0x4f426ce7879b6638f251a948724c2a51a52982164c13d48d29566508f52347524ca55c82169b548ce7b09b3aa34599465cbd41c46b9a982ae9da9f5eb644482253686a55624fa5a5298e7c97210e7a9569b136f959986c9))
(b 147
(b 116
(k 0x25a45accb128c5f1f2c9434c126c932941194d9bc7b24d2b25a86a3245a7dbaaf0af4d8a12cd0b2bd333fcc911d4f9fee213e6bc244aaccb932459abebe152579acf73b62e2170d4c52d5f82ce170d4752d27d46d9)
(k 0x2e4374ea639565cabcc1212549625092a2627f3dca96b98e60a0eb726c464fe8e826e333f4b55e0756ea6ca91edee77b24599725f96e608c92ccc12dcbf16650a4f2d838b32e4bf25a5bb04af32662d9))
(b 155
(b 136
(k 0x2e4499724d9863d86a4e8bd60c9cb32dc5295e6185e966b71d546398aaaf55b1a445d7a71cdc7358859ab64da6341555830125a849825c8d2588e6409fe6196638cb93053a9f)
(k 0x26f0151962cd43c12e3a3d9623592d49825a851324dc6458a324d4b10b45d055517e4fcb5aebd083afe5a4d99a2f47f936969463d9d445e5a589470112d518c658aac9312d9fa0e86a629f6e858956cd27a9b966a0af49b2024d95649cb5c6af))
(b 119
(k 0x162f74050d23a498e34050d669fee14b428d7a6daca9684fb6d073d4e30aea326e3a38cb1057b8a1aa336c9b50602d9)
(b 167
(b 99
(k 0xcd0f6aaa1a44d3f38d373a49f4c47b6695512d1fd6684a2e4b4357ab722e39aaab8a6a25b0d4d6124391941d664dabc36cbd8b986435294c49b5f95e2173525aaa8fe565319a92cf726d66d9)
(k 0x6f5e9027ba3283adceb2644a82052b3f23ae37ba6e0e69566a0e7797a61b24155399fe7e5497a6b9d622e6bc660e30a7371abc5792a137092fc4b1c49b93e22f3557acd7a2ccaaa7b092fd175060e23ad726c7343c4a4e6af46dc6d9))
(k 0x4ab240bd3cb6d9a4a9268cadc4d9c659a12af0954499242d5e4c893c260e4996e266952cca343dc6102c36db64ef))))))
(b 175
(b 124
(k 0x4547b4daccbf27c9331c1beeb1bab1abcfb4cc992cc9531cf649af43a8af2b475739c2638e7558730ac8f6af7384e4e6eb6391266af4719ce8aa72aca0a38d8eb330d3ed32323ca3a578b3454bd04baab8d3e6c986b1)
(b 136
(b 116
(k 0x769467393658c0417ec12c4a380c4cd305897e99519864a8f2f51365184cb948944c612e5628d1275f9d6768f52fdce5b81fce694a32b117ea380abc444d3609da5b936519527fa1c2cce64a8b31cd46458c62a48b49cdb76857afcdb6984aa84b32fc2fd52599caa316e51a764c9a65f9e480a163690b5f9a684a32af739ec1527b06e4e8995e0e78b962ed72889a8ceb2be16152a32bdea93)
(k 0x8769ae4c3254a93b4932dca72225f96ec108b254bf2c4af38566499520a16094e58a0b015bb8c1da4395ee55c97e4a96e096a8ec660c04b1464d30af519bb0b182e559c1c2cd6e4a9a6619da569821a6b32e4b704a5cac346ac4df3b4de2dd26069cd566c1284a930d0139ced2dd0edb))
(b 142
(b 131
(k 0x50c3d7ea52bc04d3053f595293ab32c495043d26ab7f92a7a9667dae407b5790e31a3af537d4a7d9b671857acc8d146469c69336d564a828d66a52acfb2149513a55b6c2527328d4a55c1c8d15e5590a4ab8d3ec7)
(k 0x1be8bb1c8aacc599425f8ab27cbf375199897215e4f94eff2fcb98aa0e4db9ccd18e669fe4fa6a5386faad0f2fd0749b0416f0187820e8aca6faaf2ddfe1865996eaf8c855612cd465072cc1fd5e6da1e5196e71bfd3e5390f1e4bf2bd26b1))
(k 0x27ce651c1da609a9b46b4fb4cf509f2fda70b31dce88a02bd2e4cd30c5e825a9cc1d8e509669f3047576a3214685af5ce126ff4d41ad62969829f6da0213380a8c4cd66b122c932666db9deab7))))
(b 181
(b 147
(b 124
(k 0xa94745b01c5a6cb59972579528b1fc4b1ba27f391a6f72bd66939d29b035af5730475997a2d9133f275160d695475629f1152de7a8ea5a4497227a3b4750958896abc8b1e51d5ea4c1fe712b58e2b4f931c4fd3b32863b2ce24d8ea4aabc995e86d1e4bd3e40cacb69abc951fd667b)
(k 0x31c26a7b69a12aa88b9ecea4c81ecf5febd274b901ed664aabc992c4dd65926528874f4ff4049b5cb844d91d4b5010d352857a6ca3a193ebc82ca9d321ca797f9ed7ad90965e8fe2d82027f59a1d21518de11743b84bd4587fb84a74b427e5b093a52616675b2c8d424a929cf53fd073646f9b29aa42659fe7aaf4f6b7))
(b 131
(k 0x4c5555ec1d1d3e44588aa2c7b234e3254a321c28e0e71c758e4d823a8d5593a52a4c9b25572e11664a952708bd3d9072f53e58b6423a9aa6eda9e98e2ac2ce263295663a536d0bd839d263cf5160df56a2c5b4b4af2f5262b832e7ab32f4f6165568f6619661c6c727eb34a4f930c89459633d0bd6fcb5350875e96658c753ec9)
(k 0x4fd5d2b4bd364c932c1921bc28c627ee1aaa7a889ccae966758428f6b327ccd03ddc49643addc2166b730cbd6ca8c8b)))
(b 193
(b 91
(k 0x17f3d474eb0cb57b244b58e7591635a2683aba909ea8e9568a9725f82f53f2d475b2e708eadcdb5b4a72e5b2939ca5598eed09f3addac1)
(b 131
(k 0xe747473873cf4cb4d52d31d168e9d635b24c32fcc1045a7a3db1d5e11d45a1d3d1cc7b5991d4d48760b842f4b39ea5a0ed45946bd8e88e9dab321d82d9)
(k 0xeb0ab66b84bf21c7332cef4b4a7a6a5faaaaea66d911d6f8b71a4b927496acd0128db2ed32425ab32fdb26e9de6f9967f9c20b36cae4ab2bc364df5995650adc6c9113b51d3e5d62d9febd4582cdc2b7084b7dd6bd2fcf6e725a7088e8feb34b56d4f5552e40ae875997a90b9c35825ae4fe519c638bb5b2c1)))
(b 131
(k 0x7faf42b62a1f27fabd073acc721d7a61873bfc7b31d594251d59962c93041ace6659626095a648889ec8b32d1559b842221b5998660942589da0afaa9ff09474ed21d7ad9)
(k 0xb2b7c2b24b6fb847f4d4eb03fda66a2aabd2546b38ce665b64709b25e9d6c14b4ff0c7474c36fa6e879fe0b958c1c255075b9825c9529d5ccbd6cbb422ab3709ea8388aacd920aeeb3d4733e45b3fd7a3f97e60848582b32e4a90b3808d64a982969da909febd2fdb2e7)))))),
(b 102
(b 136
(b 178
(k 0x9128cf72fe7eab19e51a2a769d2b332c4052546d3fa392d47485295253ceae17f2d11d3acfd5f83852551abcb54347d354cce90bf188fe79cfe2ed7)
(k 0x4ce3e6eacce906e9774352c4d3a62e83b5ce109fc2dbaab9566ba5e8d8ab8397e748912cceb13e9297630b5ce98b842d674d28d5f274bf55ce91aea4966748599e6d75d8d23dc5ca36300fb33a39d6166e8a35c4812ecbf8d833d66eb184512e4ab125a1ac64949f2edd6d78bd3c50d333ad662668b9d5076b99703))
(b 166
(k 0x7da8cc340cab0858bbe42334782a6633d225990745df275905253332ac45e96f947ceba7882a3ee73b42ed0299ac6828d264b3c2054e4fa0aa308acfeee83a9e8bbe4cadd)
(b 161
(k 0xe940d0544c9d23cbf32411bb49958228d666590ed51667da0a92b16bb9461d6cf28d2b8ba3e29b0516a43ad251c5d01a7b74495465247b1962e5f9d28183ae2f774cc8b7a822ed31740cb33a46d2fd762cd294955f3a49d24a80a7e8ea5b172fe26d7)
(k 0x3a4fb45cd51d24e99232b74cf29e3225f1d4873d92623ef90be613f48b3ad7617e5f21e26d720a5a9f6559924e88bb9c7ca0a619261a45a4d30567a9c892ec45ccf1e8a2328a7b246545ce97c9d6b56e85d97d13404f529c9d2be8fa8e9f8e9818b1c950344c9f194a32ee2e7530daf19))))
(b 165
(b 136
(b 178
(k 0x24a8f46c2ab3f5587f59c54cb4742af25768b34959e7f97f05045cd636aba3a838af9564ad7)
(k 0xb390c1d0b1671b35ce909f46dda26ab3679c261a4227e3b05107a99ba9fa5ea59ae7f972758cf144d785ddc6ea164c57133423cfeb957c57dae59bacbf8d9fe0b38fbb58d5c4a3304ab3748db5c5a64b1d82d3c6e9568e91d83a125c9d66b84c90236987431aea3bac850d7839bab98d86ee357f4dd712d29096a53a2acf19e92c760b3b11f23d0b5991b6b9968a97217f574de0b03))
(b 166
(k 0x10361c550544cf90a3639f218f713e481bb986828f94151fa79220cf90c150947c292b57c98667c56760ab90a2af914382b3e26dd)
(k 0x85a0e81d24e91074caec3a4ee5fb8446c8774810e91266368fa0ae9122f33e49d44dba409aa5fcdca588da5a9f05cc6dd240a3a59a3f371025594f82a0f2542c99c4d096ea060d2429ea4e9ab1b23a92c1d334ad0b40c3a69e99a76a1a566aa0657d2583a3a85cb5136bb148da060b99bc6cc7415334b5d25f88dbd51f53d1311b4ac0daecd)))
(b 172
(b 136
(b 178
(k 0x58ae440aaccf46cbf254a31fce91054e9623a5053b556a3a441fd2a6786d24455a39da1466155acc22c9728cc23690a282bf1378ec5d2557caa0eab33f91d494c6d7)
(k 0x374a39323da06b32ecab09da7c516b9562c8d20f49ba4a619163493e11745b5d1d30c7b631159ba928ea4b3b4cc1435cca30cf634a4a5da0a0f69935d2551cbb2ae76810a73e8692ec9f6e9d21a487558559a49f2edaeb916674a4a0f44951edd0c5198f6b3b19565d85aba5052ccab524bb4967691))
(b 166
(k 0x3087a4885234957632cc7f204309027c87a8f9874f1054c93a3e5223287b3b)
(b 121
(k 0x913ec28e9621ced3e52d0514897295d2e4a4088f2cc995d84cbe4912745c93a48bb4c3648511f4b32942c62192a44116412a8fe829d29929e819b81fd325c9224ed041173a6c6551fd3248a165ca0b3789b741958e4f96682972408b50a33a88e19a9e458ff2d18e2631ca5061769aa3e90e992e476a066e2d49f2948f1f208b4ccb62694a3e5c95576d7)
(k 0x1175c98e5189d488fe7c84a93b1716c7f3e4a32946906530a0aa79f2990997491e34831a7592919bb7443adaa49165f87e409261d4615d81a4ca28a949523ca322e89a64bf0654c9465f98444c63a487e98a066ed7))))
(b 179
(b 60
(b 178
(k 0x232e9354ab29cff33451d2a9b9d25188fa8ecf2eced59b64364b5b884ead5227f89d94859b649d2d5467cb745a94684a4a7997e538f35052559d3747d9a2bee9334bf46d2528db2d7)
(b 168
(k 0x4dccb052865dacc4159a639fee13e42fd178d9d216ae9204bf28cb39b9f2d7)
(k 0x8b8ba3e7f984c73d416a5f6baaaa3a3a4392a51986813e418e618e986599f2e118e7488bad4e94b51f3dca329dae8c845d6b374ad1b3e5ba6a86e9af174bd1f3a42edae8fccce16c944335ea979ee4dc50cb59ba563ac5cc3274264a26393a5c97ef56b9667f9aa17248c2d371679786b967413a66f053fc749562873727cbb28d664dc51185332edae5cc5db363)))
(b 81
(k 0x162891f4cb3a495146768caab19e28cab264a5198a34f8519d49589922b30b35899655b54c90f95a966539864a85b2d5962fb840a2b1bb9665193e7f8b117ccb13248ad676166a347444922b589b749b8961e6b165a06618be1eab33a4bf3ccf90be7c97228c5c3e5eb03a485f17e5a9e67540626d7)
(k 0xc32dac4cf3dd1d22ca735c474d72590e5699676916cd35422d3e23a2d9ae7523a79b0ce1245621a59e5fb6421e269b848c4c6105f489724c90e4ecedba0be8b6b8d76a89d8c2873e49117ccb2fdc2b5)))
(b 200
(b 178
(k 0x2540b2ff325324eb74d536505069589566aa44255c2488be6487b9626598c5f1bcc527dba76a24751460cc5d28dba4a82759e631d4a36c9926aacc4dcd2599b24a9124e88f2cd16132b528c93274be15730acc693ccb52e4ead7)
(b 168
(k 0x474eb184b912ab53fcf90b95a8c28c9ea759664e93ed7)
(k 0x1b29917e4fa24e93849d0e14e96a4997e9111719986708ea4a9ae7a9aab302aae62e162896e9f66a8eb3845d3fccf3e5661176ba641ba6134896759aa8923c9d1d62e9ae679f2b31ed3cc90eb8b9f25c9c26b8244eb8bb74f58ca0a17348973173aca4a4a4c8d3056c859922dd324cb2acb9415ff3b09f348c2758be09528cea6118c5d1828e94667bacf959837ac4d93b4cf1f57265)))
(k 0x172559226592a29eeb4dd171d275a7d03245660b1acd9f25304cb27c4756692a82ed254c30a7b3d66609964acde0ad93ec2d52214e598cca2349864f8692e4ca1f2b326469244cb3fc6ca3282b0e762d4d93fca52745aa24690c95aae69edd01ff3525a8d665a8b32fd4b3a52d484b56094e27cb565b8445d6a45db21e71740d3e61a3e62a32334b57a93346d433e50111767a9e8da0279c166ed7))))))⟩⟩⟩,
⟨⟨⟨(b 97
(b 116
(b 112
(k 0x1be49104d72540eedf13496848b6768fe3ac04fb07f1d8b604b3b8feb3275be49c7490bcc7f8b6259268cc34084b7c92891d4cd56899334c73e88b924fb435226b)
(k 0x61bad1d4042b12c0732b67a6b7189586a6a8e9cec937cf3135489e276932738e67f83c5db2937d71484b6818c32b521799194a44b5c50949492bb430efab4a0676aaa899bf3580824cea912ccc91f50304bb895a76bc55504b599da81a663ad9))
(b 144
(k 0x2126481e2b15e639cced1b21bead30c6b255215b9925b0b0ade4a09296d6edfac8e6b887315c7f94c04324816192a4e92630da6129359ccb334d5f0d1a66c864d44fb2559a499be0776facd6f1d)
(b 172
(k 0x4342bdc25b886abcd6b492679bfc18e6b6496661b4c2de3a8a95e61a4a84b7c30ce69280eb29be9acdf3b57112ce70488cd6e4c90264840c15863896e7a2e4c33b41fe36b4acc718e9e6d9)
(b 179
(k 0x10d19a819ea7496628ccd37c3fd96869fd86e135cd519a2c2f316e3249a7a8e88ba7b596f9dab70af79a1a4a8968081c4dad31fccd358b6c9)
(k 0x47572e13fc1030161972498fa5595e35b64f31b28e9867fb2432e3a065da4771d1ac35e32f3404474caed6c91d1949d3b525425be05701484f37fadc6184aa4e428eac345cd5708c31870112c6b3cdb234c6b47444cd6808b6869fe7108d9ae7a8e959869fd9323)))))
(b 106
(b 55
(b 116
(k 0x9aadec28e859c74738c98c7722c0e6d9448405b30d3fcda30830daaeb40cea5727aae876b64b7214ff1d6021da571ad55464f78e87fd55193dd094561a6f)
(k 0x80b650d2ad1d354c9186649164656e8e901434c9474c7151016caf2378c6b0a421da6f8e8065599577d6c9fe5718c9386c1c1924d398c2339ba8e8d6368c64996e2a2f7554733b54137b8c1925bc6d123a916938d96ba7a10d369eed50f573a74c338c3aa327dadd8e1b53d424fb3246516e8b9f6639930d1ee8c92676c7556d1))
(b 61
(b 175
(k 0x2f46654aab3524673454e33cc3f87f1c4ab1d5a2769462247f1091c46dbe8ff290eaa76183fb54674d5661da36af4e31d4d5488ec1d4d22a986719466a97a2547138cc70d518af4e617ad938d226b17a1ca027ba323484d4ced94554e3fcab52d1948cb3354692a4d1456528b)
(k 0x768ac6ca465ecd45eaa29a9cc3486e619227689107f619663c4915e85ebdccd68cd461c841d5e25c9a259bb4771d186359927f87f2f4dd2a46d2444630c7f8a0b74d9788adda324bd2aa3deb2769be38d195e682b0a522b1c65e891b8d351fcbdaa8e26f86ce7010ab324bd49863b444fd2239af4fb7383ab24bd6e986f30556e8ea349a20d70111d5d4543aaf4d13cce68b))
(b 73
(k 0x1b25497b352d2318fe17a2f18c4d38eaa73156868ea6a8e665bcca311939a362690a4996e26a4107f9ab0c79acc559ee6aa26699c673869da4343706e7bb0ced135436c68aacc16e373f9a2499a68ab2e3a3b0923481d5a2491a4d30ecd5868ff2743b768d10d16496e86b54ed1b83266b3d4651709d5b8dd64ab31d232b0bccd3659ac3897a2a835d855186aba0aa2f39822b5da08bc67405da8b)
(b 67
(k 0x1baf16541d54e35a325851939834632539ba3b3566b0d32c2c2bd5040148cc91035ea4664bc66a8c83fd54011dc17252b0a82506323b9922b11ce7011411d89abdc6b575015547b9db41788709e21b8ecd53e5254063290c74434fea09aa49a3624d69504d3b0849db30d4d5e2658c7364cb30cd524c0fbb0d8d1b68a2a86ade32f3)
(k 0x3c52265184192d12dcbd8c8bd8694c7719c464ce3ba2c9d922344372dc912f4cb8c8bd435e26b)))))
(b 112
(b 73
(k 0xd2d924d193dc8e835bdcf34055d3b42ce3a35972d99fa1a8a8aecfdfe7f3340dccd4aa36619fe7c9f6519aa6b9da06e9530cd73b5096cb44459da8e8ff4dcf74761ae30a380880ab4d6077352b425accfb8e9ae2cc4506b8091713355da25eed28cf52561abd)
(b 67
(k 0x5192db2a70a3869e68e9fc9310183a6a7a95aa2a1248996df21a5e9467b9c62d84955b016fd84659266f8b096ca71fe027b81d9fc25bdc932169ab7e3a1fde63f0959aa0237ca335cf31acf55e98686870d7571504df8a89db84709ee538898ee7ea59257dc74255b26bbcda319)
(k 0xa08d68cb64cd454f728235a3ae30d6899da929926baf41daff204651f8ed35cdf584f1458f979a325e4cd2828a9c6b4b7cf72f4f127f198ea1a00f8ecfcf1424395841178ecfd093ee32d13b50738cd693)))
(b 124
(b 120
(k 0x1011d47190738ccd809a22431d4047312c255c63f9aaab9566e9a30d3a95c80a821cd353d5ee3f9a66583de0a81cfc4351d7b9b27107b9961a81a7e798204e6f75060295127549a25c9d26ea9cea630cb1adee459e66ca323652341d1538cd13363a6f)
(b 92
(k 0x1cd0d1a4d106916c1e202e31ace6752cc8e8e69a9960af012b51d03f1a5a6399963f8ae5396cea3598c0dd3d4066a0c7010ece6699e64583a9ac1b2acd1464f322d5a0eb1907668a02f73cc8eb4d966f)
(k 0x69bcd0115c9312ca70b63a8de0756eaf49665c740eabd56a52909962f5e653a02331f28f9328a89fc75a27fa1a17d1dc75e280832b4471264559327d4048b1cc2a54e1e972738fb29cd11c5018e8737c9d4aeb0866cd45b4a4f922cf30d26886e389aa2f47116cf93355a0eaa91fcd165c74de6b)))
(b 130
(k 0x224ab35c7a9f23adae76af4df1ea35db2329d237cbf4a9f60f59da54d712d070d98d92a4e95a0ae9566c9cfb61a042a4893a9c6329d2236d7194cb41ced4e88bb64e92746c9d40cb256f9fec7335567d9aa39cf927e36a124eb5cad1b2ed4357a93)
(k 0xdd0ad3d5033a5566e9f62ac9d195071c6df6397e93354b328c9502ba457a15c25a1a37a02bd1accb51815e6e37af4691adda41c475252baf4cd32d1922dbe20eb31ea258de3983aa45032baf469334cb6b8d73b49112576a4307434bf0495e6d7488963e84951d2ba45da4595a86af4cd32d264ab64c3)))))),
(b 166
(b 120
(b 81
(k 0x1050a7709d64795623c7d29c4fd2720aadf2992c4b70c19993f58cc12c533759291452782aa45489fc05193c5d670a0e74a2a41d154654f7cacc0b2fb58880a34654153349d1e4f9074653347d1511b0b5990349d5681)
(k 0x8131c42d6663aa4a341441449e668194a7675893a170709f496d22fbf4359468d2a58e55a74f9041a8d027e849d76815596225283d0d0b40566c51054c966132f91e5052acc77e83e533331ce33b1d1aa7))
(b 127
(b 110
(k 0x4648c88aa4481154850913cb267e8997450caa85902192a945633030949c60e11d378aa3e3251515632e907f8aa264ed071e51542c3fa2a8cc4e7e2164f9fca781864c65138f9b4244a94494e23275324a1a028cc4cfeb7)
(k 0x14e3ea44852949d2a489106538feb107147c5d05f5a9f46d4883aad5528184b52583a62654a460e0f3b40c13e75c195298ad27ea4b270249d4a92bd3d194553ac7086b05225aa166381e6ba7f17d073f64a15244a3cfd544a76482f9fa7f29e26b7))
(b 162
(b 112
(k 0x51d1b19494a925a538d654a63174853744c4ce12fd0d6808ea539d24996a11b411acb5244a98b9624055151e2665cfcb7a2e324ab90a529296265c1c8babe9da66449662241d22d2d3857b276b3a385aa8e8f4ccb131cb31123ca7659aae7f15)
(k 0x8d2069fc542362ab541cc11fc4b62e90a4aa7a32c515222eb546a06c732c11ac75a962598a908f5ac55313f5d20a963a0c71232b332ca78183faccb50fd41ea27929c51d6689a2e93a4556c9))
(k 0x11a6d08d2d552499fa538494c1aba44893ac40626813fadc2e28d4954d324bb0a1a9a6b46a051541d6e3893208936a34eb2a4325525b82053a2d8dab72c4a946a2a6b3158e55cac559823a96a1b427d8a9d454a90aa8d63823d027f1d4b524444cfe46ac682aac3ca263aacc2353a499228ab1d6ea3))))
(b 121
(b 172
(k 0x2ac912e4a50a346b1c6191a5da262428f3e51349d25414bb080aed1e9291ac3a09d41e59267a4a4697689823546c733cc396a740912a9d58e5c9f255859a44792ac9d4f8b95d8244aa51b1cf92ac81468489748d274ab2cc7964d2c0ea3e9ad726a91a4e8f20a25d4ac811aca31e48d3e58e33c6d234913e56613b2720479414b12358737)
(b 165
(k 0x10ba59f35b27d2553c08da1acca5a59aa55c7cc315f7cb2513093c6e3a216b3274d5679d23a4c9235f20fa992cd8737)
(k 0x18f2b3a49d28ccf30c30df6859f230e4e74a0b3710292966448a5acd3e4e8619668f9b87cb9d920da5730cab1a4b909ba3d86992742827559c4c245ce58b267e7f0757c90217ca53251289a6e4e92244c2463e89b3d47174c313789992a5be56616acf3e4792249d28c3aa1aa69624ecad8e8d)))
(b 161
(b 179
(k 0x10b081a9686b32ac0eb1f46b1cb902469a8d9b8a1cec9998e8d8ba5e5d863a34b5224bb4963eb710367a3a95a0261a4ec918e3c91a93859b1cb930e06e10b995a3a5199e1018e9d4a30914aa7547276b8a5a4aa256e2f771475010b74a90e5189bc05192d49167a24439d56713)
(b 102
(k 0x20cfeb72e4c732cb1254494b35b9924996a659625c98f4b08ba35d64aceb649c2489721d71742d052456e51a243ed176485ac5d3f53d277591a5ba7429a8ebad8e5b875b24b71fcf22aac743881a3e8babe48b252a31c36a5e5fe3e81acd9e0beb75188fc0ceb4cd2b49c4a96663c2d8675)
(k 0x709d447556b91e4912649d2c41030b3adc28fa32c308eacd6a5c96261b2445d0248a025c9491e616244b310b474f2519d410f691e63a6796a8927626b7113449221d444cfe3aa1648b3d035995622eb30809b5129d93b1350d330fe4ea04a30755993a915b850602eb61840c952703a99d8650422502998ff2b1f4a32456e5a95659c2cc903abad665c4815b93a0d691274872552b28d8e55c5e9a8d)))
(b 111
(b 196
(b 112
(k 0x95454b920c7f1f43f51e1928acec47dd299bf4a34a8fe912349d8491e4f945c9128e0e23b773e53b7e83e4f2392451ac707f48a627c8c7244e9414f953c7f7e88ac4d1a89)
(k 0xfa8f274890fa3891e155225289d44b3c468924493a8287a41c4162a74ceceb2ae74bf5229508b2eae4d50ba226cf8aa967c889b3cf9469c211d8992ac9234f925e75749aab31d2348752249503c8e5227d45d92759c20719d8f228a2ec94aceb28c21c9248946124f245ca338b853a19f5f45c372e22aa8c670f2f92451ac7))
(b 191
(b 86
(k 0x13f5b9d27f1f24fa2e78892679463f87091d09a69968d1925b91a8fa4e3eaa427d6e64874c6d9e819f2fd09f2356e17d9231cf92352740dc2384b733e2715)
(b 96
(k 0x20e9527ccf22cb728ceb354b90cf1c592a7a565b8f6759461aca333d154ac871e5c20d6a346b1ca9)
(k 0x245fa468e2952ac22a9548adceb354b907d5b92274a3e549d67089e9acf921c6729d1ac70a559956488fa079639556e32552234a92e4ab244548834692270b1c734b083ae445d1ac73547f2a65622cb731cd52a495033b258e5c9d74d2463a5182ce964932cc740d273a47496655a075308d63972549f4d57c8819d28faccb71223895246b1d9e75)))
(k 0x226e2b70a96485c9fc8d5b88d63cac2de9a46864d35e26a846ade031d08946952829d25b9472dc918aa54a7a2e8488d3acb7548c63ad27325051534b32e62046ceee2c91929da2646ade2af9113529aa638b8a34a95b8454ae2d8cf711cc5f1fd92cf)))
(k 0x63b244f99261a62a69ce7c96215d9b90e98a04b90f29890e891f4c95b9fc1d5372c59e3e4c76187919cc322c369667c9d43c8fea6a256e8d12b33d376397631cb92c4e71fc2a5631d11563a54236e2cf649aa1173594e2490e8d1fca90999f66b44d1a829531d053e2ec7468d248a26cf2556e064c6e2a490c95c902639d729075ac57299a0a38902559fd869d)))))⟩,
⟨(b 172
(b 112
(k 0x14941479184328ea3ca7d253440c2853288f10c6b4096a106d13ca0654aecb18a5aad0b58cca249164a8859f4652cc958182149286aac9f22c0fa8b238be40ad676af0792a89fabe5510a538f25993b2ec874aabf7b2493d2d4a918cab09580956418c6792f8a48977121c3292ab50b55d9e4634583ccfd5f11d294ed3d27cb50b38e9fca909f9098ceb13)
(b 120
(k 0xabbd427cf2408a1ae57358d2346a4b1b13d4191e4a848d1b695051d80b9c82879234a3a1a4617343254813467685028c7f40a36865c8b99d8f2dd187b1c0c3a9026e8f212520c7ae74ca0611b73ae5232051a1ead150d23505254dc4c8a26890640a46e740d2b27)
(b 114
(k 0x46b9c632a471102dd29d0324c2353b739ba819ea7d21455a7e4991a9393b44d1d4854b21292a8241c9dce22f6349e062a513495494ec84a4a8b9669f6e9d4478fe379032828da07714b4932149611a3185ce6076ab20c8523d761565a8ec1714d271c4a743a2c11693439661ba92909760a9a1c5c631fd2942b4c4ee3696a8e8587d11755a0285abe9611e65117a5a367d2d66e11e652364f0d)
(b 110
(k 0x5551d6344d174ecf51437a902559765ac3450d2257a0a8993e4057d5057655b9c3f98a3887989902578a4ae69fa6e8fa44811e494c4caa2c63aa45132ae2edd08bcb51b4862703)
(k 0x2152344c7d2c424c754a9624191a869233eafc1229573a066e90a41a3ebb102085409cc55184d12445f62a1a73873a2c790493c9a240a14dd5d899434812aa40a8253932235225db9d7eab0ab4692a11e952a4b122d0a4ec8f1f4cb28cab5a9260aaa72543e92a38a4c5f40d7eaf)))))
(b 102
(b 180
(k 0x2fd1b3ad2510a8f2e4a5314bb0ea48a4e6e90e529961433aaecaf2e4e227e75294dd49cc52fa24389720e275215765f996b10439d5721d57e588be3185f1d47b27c875b8429d4a52d51b40cf7184f35da0c1026352851184712e4812c699c0c2dcc7133a92e2e922b311b75a4616aaf1c4b93d686ad8b33acaf1e880ccceb39e067d)
(b 188
(k 0xd4c34946b4fc9d1d69f9725f986658a5154bb32e362ecbf1fc9138ac42d976628e2518fe489962f8933ac8d275035fa240bebf739ba759725da0c3d4b544d252d848b9ceb4052540ca35d926122e717ccb2d4670be378ce3f0bb3a8ae5a96c83246935f95e95)
(b 168
(k 0x4cd0144c8546d670a39990a8d997570b3a9972ad95e5db741769496e664ccb52ed46226a31c4eb5f95e95)
(b 178
(k 0x13f91afeee95475414a4408832fd2957cea2e93a57d292752a28d2942d5c14b4f4cc2fd068c99694e1d511a8bf2ccb7216ae57e7e8d818afc5b3accb2cd1b2d4932152b47)
(k 0x5dc24f5435874fd6755c256865a9968ca1b1f37413ea9c04f5a7a3ab39d28fa7e9191958d01484cb2ec792e284d3d8b4368f1b02a73361ceb4f1e4c30ea7d1548da3a7e0d11457e58d1cb3244b52bcf530d2a122514fcc32e47947dbb0b)))))
(b 130
(b 112
(k 0x4aa3e55cec6555ca532ca392a92a7e17e9565a3313079a3a7f0b4044090a47828c651257885184814ed562025f2c50b03b42aac184be5da0ccb17)
(k 0x4e916932148140449dce4291e51962578e7214af4aaeccf28e42a027aa1611b994349313b24e36e7938809069299e49a2d0d2c44990a55c6e2eb90ce2552780a4a48d0d49d0173b0c46cca236651c4894e94e578389062291240a74b98b986a38fa186658dd3d20c911e5010ce7592657c9d2abf))
(b 88
(b 182
(k 0x85a07674ed5f277372fc2bcb930e53271438595e8997242cfc939ba8593f51d2744d435265265a6e51a061025c96d7e8ec54294b32be8e0c23896ca52bcb39b9d20b6c32be4f2318a598fe5f9961024f92ac357cbf14a93ae4af32c853393753ca53e82ce614a8b99394a5b13f61a14dd2be2b4d)
(k 0x23b0133ce905fc052a7490a9bc8cdd12a0c29539cb924caf2068e29ab36753f48c952bcc353e6e26f154c4e74fdbb0b04acfe8e6ea6e0dd8aaccaf214bf2e493a193b4fd2374c4c749625f8955793a102935c987272025797e9397303))
(b 179
(b 112
(k 0x41458cc33747cb92050306145a0651a3ebb2065f946af24a9494659c4c2cd3b4948a287054fa06408be22e8b274852fca35788ccecbf4dcb30bea38998c45d123c81e8f3054fa064088d9f4b313780a325a97d5e5295720cb346d1927c9bc06267f)
(b 117
(k 0x1d4930ca7babd1b2649d0aa51d177b946ab40cc3206498e295)
(k 0x51a94224912bd1638828d5638c052a4faec7f03fa94a3679227491318d2a0a1994c6cf8b84a8fe06236cb032a45ea2ba2615d2a4393ecf2d8459c416b17328f2818a325626cf6eacc8ba4e9bb269da2611667acd2527cb13c492a1493a181fd171313b4590a7bc5dd281840aac652947d214528fa3188e194e2429768b8dae41bb057881fe073342d2727d2548d438084acec712042052b2740e36c3)))
(b 186
(k 0x2bd1355b9cc3214a50ca3a94ab312544caf32d565a92a528852952704fb9cc275a558619e4acdd5b27cf123261b9caf495133a5666324e80a367499e5a84a96a932368557893a943ca4e95618ab9d51719445e9f1b3a56671)
(b 81
(k 0x5ca3cab2fc2fcc325a0caf29c0fb094f95eb71059b9ba74a3e7aa2eb314e116af20c9fb89a61eb0390845adcb32ac8313ec339cbf34e920afc1cdcf586c6c376368f95e85a6e15f4f56ceb58d4313e57956224b35b8f62e7a88db0caf9391b0e7c1875aba36b7215412fe273f)
(k 0x253371439b94a4a9870b3a4f510b6197257880b74f532e525fc6c236dd5c97e619ce75c9c54d2a5995e6797215ea32fe37031d25995e7394b17)))))))),
(b 136
(b 110
(b 67
(k 0x2424650b3d54a8696e578832466e76a9cd31a69f324cb2b40cdada26cf2fd4a48845a949164848b355e076434f996b50a3aba57902cd3fe025f96a7486e8975d03ba95d2b50778995ed51d59e11692d0c512448111faea06af161466ba74a4a4be028ec4d6ea3)
(b 74
(k 0xa36a91666abcdd3240a3b8a0d0d50d9e5f976a5051a959e8710367852aee86aa96a9191643881b3dfe699e29f)
(b 81
(k 0x4945780cd06a51d54e6492a2590e03f4192ced21d3ecf32cd3044d9e835290e2e2234f90286ad4096cb4f95e438a520c9f21d0d2d486b543a59a7b9ba75678529aa4b20c751bcab21c0764b45a7d6ea3)
(k 0x3354ab512c4097e5791e102a52bd4e3a92acf1bc478808ae3ba949145906bb1475f8ea40896378d520c212444b1bc354eeaf0dd2b9d59e26e912d475057869ff015d90d2ec7512c23c96489bd6ea313791a165b9fe13782d0caf3fec66e847e6e7737437d76b7899312dcff50e069f))))
(b 111
(b 104
(k 0x324748963b9c238a765f9aa17e55384d5579464095cb71c25f946bb0e1799e21ddd26994640a1c2132f5b9d228277254a37097e6a9ea48d1346d3b475920b74597c2921ca31c55e63)
(k 0x2fd5ecb29c7d1372dd46e93242455e4f9464eb74a504095d323b9764992212374a12775293e6993ad71d233cf329493205412ec9f424246992b9c2e96693a0699d9c26327c612fcbb28d6e69891ba51b1fc71649aa95))
(k 0x29cd3035516895793e6b84995ea32945295e518c68d9d23ab3cd727d4e658b8a2c434ae31a8cf320d56bf2b44253e216a74997e2169d90544e4a57a9d9e1ae9523c53ba4bf3fc20a89a3e8b9293b7f95747dd2ab51996b73240ee83529466e93e116af28c952fc256025ba4556194a5254cd30cc9274ff09fb7dc25f95e43aace2bb)))
(b 124
(b 140
(b 111
(k 0x31c492bd130b75792a264af3893f3b15e25f6f1562674b344de367f8e274a5e2a9013a42752a2ad5d1b1da31cbe2693a4455d227faa693a061718cc6d5e748c9bc51b3a5035041dcb3b8cbe267f1564a9960bf473a4b3119bec0ca0a5a8ca632f3f891254992ccf132d312dcc6f9)
(k 0x1067f405667696e9f2b4930ab3fce25b8ab7ca0266aec256ab7ca668fa262ab13808405071349dee2bd274cccb404b37f9133e43e5e6869fd4d46e32b1))
(b 132
(k 0x10d4ac4deeb112623ef7224ab49cc758abc0e71b2ad3e44cf9018cef4927e3a39d54cb15f89c347f58b4c8fa369d831c6d8e2cc5b05f4a9d27f2fe2615f1b7c96eb5)
(k 0x4a98e4ea0665ad45292a2265ad54751014c96a788ea3fc8c61bfdd24e96e7c98eb112706374c8d3f40c8131cf9589fe4ac18d2b274fcff40cf95aaac979865d9125796e15ad32dc47c9d31a6e8195eb56384596b1b1fcff47d56203552dc40627033fc33d22319f23fc7d66df)))
(b 112
(b 140
(b 81
(k 0x11b4fcdf5054b55ce94bd3313e236f3494b3579031f42d0511b57a16bb885d7e662be0b370a3a2d5e7c85aabc9f494a3bba0a11299966f90a355966af41676ff137274af2ad4627e9daadfe65a828c88c9fe47a8e84ced1d1d280d04d54bd6b13)
(k 0x19e972b44aa8c8732c9f20c8b24c23b13589468fa12df1664f90649996ff048aadfe4e94674a361a6121c279cec9d28d0927d2ab50b546e6e7095e7c8af244f97f86fca4a321248ad428e16ff3e4505227cabe2655))
(b 132
(k 0x20ab10a355a5a2173f47c47d472d5056665abc18d620fe57acd1b51bdc930b179a12a0825c2556b5)
(b 134
(k 0x61abc4d1b2664cd1ba3a7e7483aad4bf2ceae4ec0cc307d4faae17ecd3a68e52a8292c7c7ca26528b314740ccc9d5dd412fd257b8a0d5cf957d0346d4b0b3a09e692a1274d1d9af5079ad52531d8b7a8551664e97ea0c04c7818f546d032867aa8c9327c29e33130be4389651a764fad5d337)
(k 0x9f13718d8e3e91250caf14667cdd132ed66559ff031334a98e1e699c6e6e1574146cc73fe0629c8e8aa90ac49523a53a8e5898e4aad5d2e1))))
(b 142
(k 0x7c9773f1ff032c52b4dd0546c698146bf7a90e4fc9d5699a0a9b90a40dba5d93a4a818ce6952ac4b244cf24c872fdd2cd0892947baad7e67b5405557c9c9d24c757a842a7cbf2d48774840d5e9d255bac70af5594e3f97e4f94a1769518c4b1bc1ff2794a765f94e3fabc18d4e379fe3fcfe78a9410a4b6693a5794e6fa7d62c3)
(b 115
(k 0xb3049df2cd1c4d35295681b5c698e2c33fc9d2bc3fc55599ae8f92a55986404713c4b12ac16f7fa2c815596a65be55edd)
(b 127
(k 0x1464fd0c0a1cde268fa36b55298e4e8ea6693281874946a5274b107f9b875255ee86889a959ab32fdead708b5796252b0c13744dd2d72bd6a06189a94f527447d02b193789bdca190a868fe146851fe3eaf59b5461847c7cff57a264892a4c94652826ee96ba94af31cff5a89f29421ab13f94640a3f130b55287520546075a9a6e7f1c51f4fbfc4dd3a8183fad49f8fabd66dd)
(k 0x9fb4ccb2ccb50f95a89fbe5fe5982d58f3b8fa26dd)))))))⟩⟩,
⟨⟨(b 112
(b 134
(b 152
(k 0x12d9bcd50146d0b43c22f195a9ee87843ad4c54c4db29e6e4ec4cfd061508be5d9724988ecdc154bb509332d17650c656b07)
(k 0x6cde50b3d42d52b4146427ee32aa664a94646cdc3ad3250a1646952314d93b60e0bf1d203353b66e16a9542cf51c6469eb372a6660699b87f3aa8ca711953c1c99284a9a7a3c55cea194759ba7447cf53aa260cd2fa8ca13dc9d4a88aa031342cf59b82932d3aa84c53660ebf1b225aeb4c51d4dd6a628285b307316027b8454cb373ddea2ca874b5452554939cbb4d53f8ca1f17))
(b 137
(k 0x7d58b3426b576ca850f0952c59a654545298e4a9de66863a9d192862e0ea1ab644d59a9b9de80a54c73d6667da044dcedb6a62948ef3662a879e22f278a62cd1415092a9ba1e8bb64ef80863a2675b363a0fba79eab6cd501476328f0eb4660a074c36382ed2a8bb6542879f69d1420a5a1b1d0b8aa3287bfc09bb8d03437f8bb8ca924663a5c9e2464e344e6ae9)
(k 0x4dcfd53c1440a54b941ca908ca629ba0e8f274fe1d6753fc8f2743541d524a9027ea84099bfd1946cca8153982364c14a9524b51d2d481117329eacd24243a9cb122e9d2558e0bba5c1d1310774cdc13b71205d282a971914a4793a83a328bb640f2a541dd2a586aff509f6e3)))
(b 114
(b 136
(k 0xb13043fd62609370f0996d93a36d4a14a3eb6e2f0510745d62329b698896a2a4f554a9195fee5324bf0bf45d074f8874e9e23e96a1ea40a169993a4f9d552d726226285504a9455134cd1e2827544d3a24f154d50f4652d384384e64fd55137f854bc51b41cd744c3c60e469524c98b014562ea1)
(b 146
(k 0xa793a3e8e632a94955e41d4c5809424ac5c52a7e8aa66548a7c1d331451545d3a4dbd4bf10a4e9114c521464aac1cdb15b2b9764fa6e87c554aff)
(k 0xa502891aa17da0e52a74b526252a2a62c5cbf16a66b24f70575087f44424d4a61c558eff12d4294a8991a4dab69f92d4551d83831543074d49b56c2aaffc9c563213f8ccd52d46cbf3349530662e902966a7dc65017084753252a02e15aa66a0832a6278ba44662e99a8226a7353d1789a94eb6684ea82a53a5de284c33a49d7fb6c1194f9e2e94ad1a4e846afcf72d43aa751d3c4cd315ead7)))
(b 102
(b 124
(k 0xc295414f73fcdf093bfdf29890299a3e2fcf9b384656af946a0a26a90ac447a4299a0ab529c9f37cc2dd11a7cace58b1ceb)
(b 120
(k 0xa35048ca3c949ea75a741f2bb28dca2eca36e98eff1b20faa713588a2add3f4a17f932469ea839d6bf)
(k 0x7a97e754642557e40ad4f72350f274eb08bbd48ba567aa3e8d2756a529be14a697f9d6c73842551e5087ea2aff21d466b93a0d299a54852049d29472bfcfd7189aaf28890e47465315245b5fe899d7218b95f3fca116c3aa4e879ae4ab8c465426b9ee80c5d7621e7525417de28fa268ba623e89abc4e53acea83b5c4d5fa83a62789ca80b757ed9)))
(b 111
(b 122
(k 0x691f485384c91eaa08f138d2150487478733c4e147c9526e9090e7088ca8d3139b8e2e1463990f07334438e6e174907464b164a347091a3c5073fd467a99213170a351518cdb204eb1f62e10e8ca430747c814ac43bd44750e80a62e13f5c69d)
(b 124
(k 0x1c4b13a4793ec852349d046a3d3b286539c5051439fa427ca5a98a66829432c62a614cb740469c74341532dd308e3409d695)
(k 0x1ae757186ba04693848d6c8a19c28f0e299bfd136e9ca102d913138dfe8c9e23e83e95c73385b27544c2fc736ea4e9b9b23a8fa74a35422671f142468e345cbf4c90f133ac80a622629938d1d486668a97e7eb64e109aa65b6959e2e94a889a841cd423292a72a6317454fd0e3175423e9f2ff039a85c60e7332547d6d8c68a937729fa7da054acd)))
(b 107
(b 124
(k 0xcd41c9d1c4d912a7498e4c89531c81265ba46c54286dd204734159a7f9d23898ee3)
(b 120
(k 0x20a63a74dd284d9394205b28398b411158faaa46a5675ccc1fd43709424098ae92529a84f9fd19274a31be2aff)
(k 0x10139a3a7e8fe6da2a47c753acd91a4994a8f14753527cfd0753f902759b2c54545566a8a932319e28c8e2bb4e8fd18c7f0a13d4ae70a3e4d5e27f840a27353958ae336d4acd0e607380a2a8f9fee13c4eb4e8d208395696c511d74b7c734dce50e678a3e9d468335198abfc525016f9ca629da399ff073c54ac7)))
(k 0x14396a8a2848d2627193646a6e9d3266a26299285498aa02cd0e1274e23c9ce469ba72942c313a619824a9b226add2344d51e72b8c4ce267f9cb153f59a41d19394a520211b1922701364ed9884eb85fa294e14651f0e22aa329abfc8d8a8989d4f1294d947c4c60278a32133013952b13036a94759abfdc6cd50aecc7)))))),
(b 178
(b 134
(k 0x80cd44fe828ea6694a7ac5494a09e250533545552760292b350928222f3510e5dd06024797e8aa128388bb15414fd475464ad926a3a90e5d867d45334fd3513c633c5252fc644088f3c50121cbb2a69e4ea4a13ab528d0923cbec94ea5f85f57943ad50925c8f3c42d5028b9d2cf13c264a3628de78afd2524cbe3c4bb4a5172d)
(b 152
(k 0x204ee309128724cbb33d9114e48946309333713751932a093a3a9f22d512afb142ac8918d6a4e9466785966acf21d4f1919e609f25895613553b3c91264896e992ff)
(k 0x14161d476cac4454b140891204754797e455feab045a3c8258af62c87fa3c9d164b1488ea1476f2c47527515408a0ac52f404cf49512dd02769ecf6292a2be67994ab35507255b2203473745954e29f436eb3dfe28e8ec04e14963305)))
(b 168
(b 122
(k 0xc2e92b46b22c8924c23269539464a9561c32d3ec8b2b4fd504f5325592553ab5033d1f3734902649564f8e94487ac1d3ac50811a5d22aa865987b154692244555cfb2ae2e50d2acd)
(k 0xab12d5192ab3194fb09bb660267a867498a2cc954ac2edaee91a4ff50cc333119c39669f937314ff749f6454465769bba4593ee8606580cdd1729543224678f67aa54c93ec8e8f69aa5a8aa427f9925dba6668129659a0e64a6e8ca6612d40ad53f4cdae35cff2cd15474c9225d24abe4475f22ace153cc94851f6689ac75294851f7b8a1cd5154c5414851f6c867ba4e12acb335e3305))
(b 198
(b 82
(k 0x14665304c72b49512aab12d5195a5aa32bf8be7b07fcb5691d49d5196249890ad2a37bc943a58ebdaae5986a7fade7c91d7d9ab3722e9b9f666bd42b58e82966c9115559f2599166199e16a9522d371d5076b93abb)
(b 122
(k 0x11733c8b1d40c2a34291245d3a838ea64b149524c428e11453a1e92a648c934ad45993a3292a8fa6e032a8d0a69275634ac8735c752562ecd)
(k 0x30d628935c5392a2aa9530d47598f56b89537428c99255d2b33ee866114e6b89bb5ce92cc7f4c8ea348ff4dd194492af90512269ea19325a8d2112cf50cb332632232589566bd3c35e2ea397f4366883a7cbb186518b38e98267c94696c859986a32257f5c54716d53b3dff05)))
(b 208
(b 170
(k 0x5dd04ff0cf7fad22ed4735e83173dc4d54b67a5e6c9eea3a83212faa59f2af99e4e89ae1d411d48545db226aa37bc942dab3628f65396a708d249455efab3205b216266c94a72d591a099226b0150d2f325257bc743e69a7093e45a0292880a4a878e98626aa728c99274a949454aec53b259f19)
(k 0x195af0b464264ca1c2a33b4bb5987bc2d193a51f37485b5e666123a8fa32859ba6b87b9d45dbfca72ccd920e8bb5ccda183ed9f1947c8cc94bb4dcd7032a95ae7dc2e6664a0416ad74265a59a02257097f874a9cab2ccd78cbe445e5a459127495a2144b50e9d3a48f2acad5a9624f9262149d10a4ea7c811dac91168491e6962832d8d433ed1947d9ac7))
(b 218
(b 58
(k 0xf6dd35ce9414bb10ba5864a44c72ce0e7484eb1c912ce2e5d8c352cc982b1412b157a824516b1286d78b88ea4b4382bdc22f4399a0e0a35992a6bc94bb3860ad91432ccd782a562866bc14e94dc2755ac73ee2ecd)
(k 0x7b66d04f741c48cdce10b531522208b25498e8f224415323a92abf1ba63b2418a61a1a6e669864ca167a9f270acc33d224c8c24496641df295bfc455fe7aa6e8b9d22cc952aca9a186ebfcb3224f54ddf27084cc1cc92d4cd3dc495eee112551a7a83a42ff24a66976709ae3fcc53dd4159953438281d66e7aa128a98489324f93ed0b3858e65))
(b 68
(b 238
(k 0x1d28935cd913742d1f6b8c29f9f74352c52d8a7f9d2f903d4de0e8ca2a7da1666b1c4fe32aba4a839feaf9414c5253fe5e1127533cc92d43fd3e8c9928b2ee3e22ebb3149f30d19384f72ae62a327bc968705)
(k 0x2ed257fcfd1f35c3fd4b3dd66166dd3a43657666a6ed73ecc340d0c3de3e85a6e8c9c230cb321ced2ec8fb5cc2464fb45d1f4750b22e6b976a39873732503331160e14ea1d6a6b917494fb324f562852cd7a1c5d9a61b1c287214258a8c9d29fa668fa2a49499224b37f9c2f9))
(k 0x74d2c64aa695a86dd0ed28d224aaa6b326e8faaea5a1695b5c2f95a1ba5f55ce93ed3a619664ab1c5da6e4b50942c893a58a599176c9f60d7a1c5cfb47dee204c72ce3333)))))))⟩,
⟨(b 120
(b 182
(b 130
(k 0x42d2b473d53f1f4650952b97e248ca448e28ab542e3012d82dd350d849ea4ea4a5685c4b67d2a4d71c69f27)
(k 0x7f3ec050740cd32fc769529382d95c6b464a73e94b4d1714a4b62e27f494a308165ae32914354cd60241d235e4c927e9aa43554563a455015c432647674646b4d45c6aab48d68ca2b43a698c2d8d62ccc94963a8c916173072bd353ac325d6c195f3f26ea3a9e64a4f2380bc499a0e9d818ee21e9fca34ed5f3d4d59182b964093d42f1f4d512c49cfac385e258fc5854e42d277b9aa699278c98e9b0d))
(b 188
(k 0x1030a6bfd120637a9ce81a243d9ba6b92aa928ccd23137449c4255ee81a46569ba26689164651f4dd1c4d7a1a044fa527b95a86ae4af0b5a54ff97a16255ee929aa7887b2555a254ff425ced1)
(k 0x1077aa12b912f8ac2ceb48c084a7ed2b9839d63ae46d7344ff08ac2d293fced48502579d6dd031c6566253431d4f1839a2978bf42423a6375a0e3aacc75b74d7858eb374891d69197e40acdff3f21286828c246312f5ea6ea3b070d0d15692f86a53152a5ea1677ba54bd34451d1e52a9e71c344aa8737859ba29c94a5e1d659324979d455a38cab320c4655240b74ed7f88ac04e73fd212528ac360733)))
(b 116
(b 155
(k 0x103048d2e869fc5cff4544264e94a3a55a461d6912ad614a62e9bc945c88eb750d4891622d0d47557070869d49f40d723896691845e1b5f3fd2268cbc35a1a127432b50d8b91ea0a5e83b5450d078ea1a14b84bad035064e055a45bb432e50d8b850ca3354752f436264fd292cd174dc855064701)
(b 92
(k 0x9940c14b0d368c24b9641cc929f2b4398925988268862938fa56831c4d4349cda750737ba1a759263e95ad5)
(b 134
(k 0xf140c49e129f9ea8196513081ace0278a166d21a49ceb1cd373747a084c8dd77757d474890142cda42d0c59a1224a912cd09a485b4764220251454f340ce625291afcf34ec5fc9e1b07)
(b 106
(k 0x45cdb01494258da24f0d39e1238a06123011ec8b1b5674324280932558b37896329c712ce1b070e63d8ae45da28a8de86926d5)
(k 0x86a444d29cb19322028eac66315c8b3c50d4885f8d691539121a2488dc3c4ae9197e478928192c8b4847317e0b625d8cae3791e53c34e2a3424b31134564a83a9e53891194a723c73049bd8ea91916718b8eb50c49e2ee741d2f246ad22e1227c6d2448b0918997291c0566df)))))
(b 124
(k 0x46d231c4813ad1343445606ada769ba7e97a1a127a6bac818da0e2b42d87e548a256d548b2beaa9c70d899472a50d3556726425e023d901434e6568372b50d1c4b32dd5646952e49395289a5e5590283a9659972535011e28ea9a809d49aa2d4f4366629a631254f22c15dd655c34992e636ed)
(b 114
(k 0x4d49cab10d2b9a71b24483a7e09355c247193845c96459f48691625aae36af2cc25f3d9fa0e84a024246b475019389f525351ad011ce36df2524045b2b48b24c3fd570d939668181e317419250d116a7a1a68aae36ed27e21b1324e8e78aee329d281915434913c66e1ced14dcf124c85c34868ca2ac6d0393852636489664b0dc3aa6e81a3673484ed127489569bc360ed7)
(b 117
(b 134
(k 0x7b54acc0b66d5994740caa2ace634a54650513c50d245664acdc558f64f51640d3746e0279848cdd1b2032386c1c44cc248929435528193a4347724d5e7588d9ec4b24c5b22c8d92a53a470d505a327)
(k 0x236a91c421b012baac435521a27b404f11d4ab3cc8b091c2c7554a36179aa55c368e05f0d264d11d4d324c155523986e529eeaa9520e1011a95c631ec8b8c73f599aa4a8f32ad0924ca707b7b92645a564e32c9922cf10aaaa89628657b8a8f0118cab07b288fa318572595678a2a49c3636af))
(k 0x3fa549f37c752064895e4e95a7b12c8d8911fd5e2d88dc1dae8c891cddbe14394a6a91a067f25d2b011ee2d9224b93e3789656c74f3)))))),
(b 111
(b 110
(b 179
(k 0x14ca722e8f2fc8718c3846e6697e319dc7f09f9c8fa3f90e3194e1cb659ba3e7096c3762677992b5a2e8397e7c9c247)
(k 0x1dc5b11c29e228085fc050d1dc7f45ce690d143e54347d07445196e9be6c89c96cbf23e1a72aec0cd9a8b97e3f88611866c04db575451dce65d52168d8d1fd452fc8f350e552a6e8792a6393a7d9de64917334f13e55b47c9da668bc4dba0952dced1b3c49cb2687a371708f508ee75a6653b35b2ed))
(b 89
(k 0x9cc04af434376eaa29b6909ca9ea4c404af39a9243a422bc953ee1aa30f150846d5edd2f6027da7a7287dabcbd86972bb0a1c35136e9b645d4f31d5d519ca1136ea54bd4bd1b32486b1ce73521ab5a6672a2ea09c3151425ca1e7793a5b9f672899364a120ee55e952579921b2a9284a7a2ea0abc5095e78b35baed)
(b 101
(k 0x10d18e51a74b733421aed18d9a81146bf06e9adda31e2a40a1ac9)
(k 0x4cc7d194db294a9364b90ee810359dd5ebf2dc0e299668b28cae68ab2426eed4d48115e359cd274562e10e399ad92a0876c5c5303509c250dcd6938e27324d1528d3ac709976866c344c8d64ac5ce6a08ee12d4cb74a5648358ce3b8dd3a1c57ebd04727c7f769268a976176771fd0238cc54e85345c7f0dc2f13c471da4ea7a40a02999dce60bb9691ce11ad7ea1))))
(b 146
(k 0x435bac531c1ceed4553544d1e4bd074ea664649b27ce6bd08bbb60e99a6e8c841ddb4f57501455353651eb9050bb62e04733a6cbd4e852c0438c6da7a668bc3443473a7aca8aa2e73a6b1947aec9b85d91c27d8a6fd0cef29cada96a1a66b58bcd2d3360d5b5ad4a77cde1a8f85dc04ed455174dd6f17976a2a7cd2e0e0b69f4dc7326f3551413b5d4f98a53a6eed13999bbe26b3)
(b 97
(b 110
(k 0x2da1ca6869366c8969a8aec4ce1444d903fb7626709b28ce54871506c90e5a8c97a458b66faec52d0f29cc53bf4a3ad3a63bb43fa5aaf94326dbe6293f8cb9c435be74a320a6a14a8fa479da44d19434df39e6e73)
(k 0x38e2aa71cca339c09589b3542649de4e9bebb31c669b622ed931542499ce3892a20ed9255aeb9051b1cbb14a5e359b645dda172ed28ce7758bb4d4db2be51c54ed8987328d17454e74d55d8c828e9e8f2e45ca2675a669d146bf3261abd))
(b 167
(k 0x166578363598a44dda96a328aa3c5093a398669b3410af6ec64bd4b4365424c9723584a86cd938d5e7347aec59972be827543195d97e22a3189eb32bc672fc8615eb32e4bf1acc59a82bccd5986cbd1acbf39a6c575660b39b96e2a4eaaa0b7a9654bd769927497ebe83669e5998cc92fce99aa9c2dc7126ca74e88cd3c7f2f4d90d9a7a9d1e628c72ddd223c430eaa73157ea3)
(b 181
(k 0xb33147f21c93284951d22c8e23e92aa30a126a73acd0e5c95e2bc2395e7c8af3e5ceb333a6c3ec4b578635943d8cee71fc4b16c73599524996e314af2f54628ca5a1e93a7e7d972753a41c55e08edd599ae5c99d768f0af479024e992ba9d259aaa16ee98a87dd0ce92866aa7)
(k 0x52cfb4fc2cdc30f1c321454e90e68ba664e972548af284a75f9927481dadd47abc9526c9d2e4a90af869da9aa9ce93398f271de1b287d754f3a5419a8146e97ec1ce19684b546a7a966d94e9d296bf1de7dacd3386828d7ae92fcaf3650d3862b0b))))))⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x80060000200000080000000000000000000000000, 0x4000000000000000000000000000004203aca108420004000000000000000000000000) ∧
    ClosedState 279 (0x80060000200000000000000000000000000000000, 0x40000000000000000000000000000042028ca108420084000000000000000000000000) ∧
    ClosedState 279 (0x1000060000200000000000000000000000000000000, 0x40000000000000000000000000000842028ca108420000000000000000000000000000) :=
⟨(b 136
(b 134
worker3.2.1.2.1
(b 92
worker0.2.1.2.2
(b 110
worker1.1.2.2.1
worker3.1.2.1.1)))
(b 134
worker0.1.2.2.2
(b 140
(b 106
worker0.1.2.1.2
worker3.2.1.1.2)
(b 132
worker1.2.1.2.2
worker0.2.1.1.1)))),
(b 88
(b 111
(b 140
worker2.1.2.2.1
worker0.1.1.1.1)
(b 127
(b 101
worker0.2.2.2.1
worker3.1.1.2.1)
(b 115
worker1.1.1.1.2
(b 107
(b 121
worker1.2.2.1.2
(b 136
worker3.2.2.2.1
worker1.1.2.1.1))
(b 99
worker0.1.1.2.2
worker0.1.2.2.1)))))
(b 78
(b 116
(b 136
worker2.2.1.2.1
(b 130
worker2.2.2.2.2.2
(b 112
worker0.2.1.2.1
worker2.2.1.1.1)))
(b 130
worker2.2.2.2.2.1
(b 144
worker1.1.1.1.1
(b 102
worker0.2.2.1.1
(b 172
worker3.1.1.2.2
(b 165
worker0.2.1.1.2
(b 179
worker3.2.1.2.2
worker1.1.1.2.2)))))))
(b 83
(b 130
worker2.2.1.1.2
(b 112
(b 144
worker3.2.2.1.2
worker3.1.2.2.2)
(b 136
(b 102
worker0.2.2.2.2.2
worker2.1.1.1.2)
(b 124
worker2.2.2.1.2
worker3.1.1.1.1))))
(b 127
(b 116
worker0.1.1.1.2
worker0.2.2.1.2)
(b 115
worker1.1.2.2.2
(b 119
worker1.2.2.2.1
(b 107
worker3.2.1.1.1
worker2.1.1.1.1))))))),
(b 103
(b 179
worker2.1.2.2.2
(b 175
worker2.2.2.1.1
(b 167
worker1.1.2.1.2
worker3.1.2.1.2)))
(b 83
(b 127
(b 110
worker1.2.1.1.1
worker3.2.2.1.1)
(b 115
worker2.2.1.2.2
worker2.1.2.1.1))
(b 93
(b 127
worker2.1.1.2.1
(b 115
worker1.2.1.1.2
worker3.1.2.2.1))
(b 88
(b 127
(b 183
worker0.2.2.2.2.1
(b 193
worker3.2.2.2.2
(b 203
worker1.2.2.2.2.1
worker1.1.1.2.1)))
(b 115
(b 175
worker1.2.1.2.1
worker2.1.2.1.2)
(b 175
worker1.2.2.1.1
worker0.1.1.2.1)))
(b 127
(b 193
worker2.2.2.2.1
(b 183
worker1.2.2.2.2.2
worker3.1.1.1.2))
(b 115
worker2.1.1.2.2
worker0.1.2.1.1))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2.result
