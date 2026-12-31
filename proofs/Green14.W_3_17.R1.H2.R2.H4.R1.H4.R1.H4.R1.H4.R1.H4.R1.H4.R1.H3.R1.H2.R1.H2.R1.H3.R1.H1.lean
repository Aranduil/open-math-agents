import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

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

private def cellTable : Nat := 0x1098441205007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac552a14ea652a9146a250a813e9e4ea71369a4c24d2490472351889442190883411fcfc7d3e1e8f2783b9d4e873391c0de6e359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a2411888401f0e87036190b854260d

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
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker0 : ((((ClosedState 279 (0x84060010200000000000000000000000000000000, 0x40000000000000000000000000000002028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x80004060000280000000000000000000000000000000, 0x40000000000000000000000000000802028ca108420080000000000000000000000000)) ∧
(ClosedState 279 (0x260000280100000000000000000000000000000, 0x40000000000000000000000000000000028ca108424884200000000000000000000000) ∧
ClosedState 279 (0x260000200000080000000000000000000000000, 0x40000000000000000000000808000800028ca908420004000000000000000000000000))) ∧
((ClosedState 279 (0x80061000200000080000000000000000000000000, 0x4000000000000000000000000000004202aca10c420004000000000000000000000000) ∧
ClosedState 279 (0x4060000200000000000000000000000000000000, 0x40000000000000000000000000000922028da588420000000000000000000000000000)) ∧
(ClosedState 279 (0x80061000200010004000000000000000000000000, 0x40000000000000000000000000000042028da108420000000000000000000000000000) ∧
ClosedState 279 (0x80060001200000004000000000000000000000000, 0x40000000000000000000000000000042038da10a420000000000000000000000000000)))) ∧
(((ClosedState 279 (0x4060000600000000000000000000000000000000, 0x40000000000000000000000000800822028da188420000000000000000000000000000) ∧
ClosedState 279 (0x80060010200100004000000000000000000000000, 0x40000000000000000000000000000042028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x260000200000000000000000000000000000000, 0x40000000000000000000000000800800028ca18a4a0084000000000000000000000000) ∧
ClosedState 279 (0x260000280000000000000000000000000000000, 0x40000000000000000000000000000000028ca108524884000000000000000000000000))) ∧
((ClosedState 279 (0x14060000280000000000000000000000000000000, 0x40000000000000000000000000800802028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400004060000280000000000000000000000000000000, 0x40000000000000000000000000800902028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x260000280100000200000000000000000000000, 0x40000000000000000000000000000000028ca108424884000000000000000000000000) ∧
(ClosedState 279 (0x80004060000280000080000000000000000000000000, 0x40000000000000000000000000000802028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x80060400200000004000000000000000000000000, 0x40000000000000000000000000000042039db108420000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 172
(b 189
(b 103
(k 0xb90539d54a5c93b54886ab49a2b4a934c142249b5c96a5496e2fc9d2e4692a54eed254449765a8895b844add5a58d3b53d4154a142dd2a5692e12ab954a065a97ecb16e5696214a27c3d6a738952b4b59d97ea11525087a3c8d25b854bfd726497e518b6d64cb4aa4c295725f86e4396a6f849a54652fcdf2d453a7832ae5aa12ab929d92c1)
(b 119
(k 0x2caa52253b14b0345c286a18b912df085b192e3f9cea6a767faa41edbe3a849a247b54a425ca068b32428606499521fe8532c8bc86764b87b13b3da84c7485be6d1ce909921ecc965a06325034998295)
(b 131
(k 0x2ecb329c82ac49b2fcb52a4a51724a93a5a833a2d4a54962930a72a66e0bea78b89ec1)
(k 0x49c9c53e0e24d8132ca12d72193ad495050d7517b3a8e769765a8aed2d3d2ec954864edf304143272259a549664a97e13ab32540c76749cfe4196aa112a3f8bb58e6e59e4e5ca4e0660ac53b0ad5890628658cf4bb0bb58a76a1a9e6330437a54d5a38bf2e4a32eca92c4c1058a860654a566e2fcdf58c95121a19464acee2e26232952b52fcaca6a9ec0e0ea7))))
(b 183
(b 207
(k 0x2aca94ec296d26fab44f5525f9925990a6092b310955594e3d9c6294a92b47528495a185292ab92ad83151565fae6648954c4136753f92b4d9da8c27e8b07)
(b 198
(k 0xb5b7cbf1312ff229e9db2b0a13b55d6062a7f85fa868a9e8a1294b32e6429cd0c9095a9e92198ade152ab2849532e9a76cec56a2a1fcc127cad2a4dfb7a765f852a9f07534df4553b2fd8b4b)
(b 99
(k 0x90a5465334891c4c126293a564e5277393958d27b9a1ea9272a591b9e942a0a56989da60a42df)
(k 0x49aa4498fea32b44852a43ca3254c1549129f14f90a7a989319d95aa70aba695a5b84aab4c914a4aade862852b53e0e182a91315498e529431515653a630726255a96a2a7695095559be548531dd3e60ab6d6732d65d95658d275ad314e4ff41d524dd3d49d3928c5f696a1adc9548454cc5be2529ea72ad093a5b1ea1adca727b31759312ce9ca7a9892aa5ab43f9be549669094e4aade7685))))
(b 201
(k 0xb752cad04aaddc651aad2b4153d1364a9c616aa55bc850d26e569d6438a32b5372554e5a8ad254a72a4bf2d53e2a4792b4b527c9562898e2cad28ce34ac21566a39927b2d5570f0868dea1dace32deee1724aa429f242e31193554652aacb52deb61c75914a8696b6b4d67f2715957cd65c93e2dcab2154e0ab3ba54b329c2ee7e98d64b762855ab4872e56b1b)
(b 198
(b 191
(k 0xeba9ddc2d77d4aa6243c84b740c5098e285215296d5f4a15052b1519a509c6a0a060a152aac9532ccda997e1529f28503324bf14a142a53356a6293e5faaed707)
(b 179
(k 0x12b4717e6495656a9e4adac14b155a98a5f9524a90775d4c53e9a4a9c60a15fa94c72562a599525693d2a4ad41ca7a7ab7bae6343262549bec7a9a8acac41d1538d4249a6ea38296b24ac553f16b95a9f075599703)
(k 0xab52cfc14a9fa1956639be9ec54eb51c14b599f856d16965f90332cc92a4ed2fe2a7fa622d73f38d8705aa869e5c99a5b9c743089b59c666a9f4b90c1c14aada2a9616b2871a58ddcc54dc62b7d478aa6283cad29)))
(b 192
(k 0x11a50d35191470b75093b5971c0d3105ca7ed65b98a2e6b24b8c5172b3add315ac6c156ad3270229f5b7584deee51b8e070f10357566508ea908ca8784bacca1638a7c1555484a186886d955551d2b27)
(k 0xa99ed0d194fc2848541ccba0a7aa3cad5352d3904aade82a7abab5c9c256562e52b52e9a5ba4f2143413da1a9eb1bae1ea9a961d74351d3152e429ca3214b150c951e2a9890e2d60e5bd950f04dc1d318796eeb9582b59a54ad652a4248d942ccc266b2553141aca8eb595a2c48766972eb0b1ada6283a822bb0750cb9a9a424c5151aca12cc2052e3f8de589924fc1ed6b593c151b))))))
(b 132
(b 178
(b 127
(k 0x3690a4990244acc9f03ca7d6e37d666c829a7cbb41d560eb2956a54bf13a14122bbcb741c82ab52e49898c1cad4f830d052aa9)
(k 0x4aadcab0b759aa49327c559264f97e27cb32fd4e2a49f5a88728ca924c7b27c48d524f94e6390eb709f3aad682892b422691a4eb36f9225a95a4f84fc8d054bd5206d59b7c43cd6a92546f952a71055994254ad69e0b763ad49d25455a0e4faa682970b72a5973f92e569b216ea9284bb324bf364ad499562a2b7225154e4972a4bf3654f17))
(b 170
(k 0xdea92b4c5174bf16e8da268e97e91b7c16e5697f234ad7242a3a3a94214ead2fc2fd4656a7a77aaaa98bce430ab32853d3eaaa4282e70b4324c4fd552b2122e2e8a12b4955855b4752623aa927cad38c5699317a1ca41955203daaa5435a0e4a95aa96297e13bb4c74ad2fdc731)
(b 174
(k 0x16ea12acb52629caa43b53a126b7504b5b149f5494225cc51ec932e49d224a132cf413eb93053a5996e5a89e94455164710de3d914650eda7a2e5c98a49a355250c74ad05a92e9cd04d95252948cad5098a4f54116e56a5c89127535de87b1552751232dd6a4f92250491103379294e5214093eb92b54e6091725d42c7)
(b 182
(k 0x5fa84a72a4508ca469564f992172c94e9be13f4131445116ed54a633d035324b94498250890b254937cbb304a14e96e24c9f1bd1713ec538c38912629568b9c68d25c7b54c74ad0a0a04895391a568b7509be76982c72520a1bed0e8223ac9504a937cc5b095a3dcb9474e32848ed0497a4ada37d6d2dca92b66295)
(b 186
(k 0x2fd3a519564f819d4e892ac9f28cb52e51a3a94211adf2e49f4a88d1ac9553cc51d53d54c3c55d6e5096616eb35a84aaccb92759214e895f898d3d412fcab46c98c3d270bf9fd4553070a75f926519664a827c95bcd04b75c88d24d0713d39c9549addc703)
(k 0x16ec74f54549d131be4e95256982509466494e4f875254a94c5232b69a1529729c9f28cab2e4ad9e8972e4b52b4c563c3c2354d2fc8531cb929e5c94e59a561e09f22a54750b75a92a50b1d311435993e5b8b550a633d2fe0f21))))))
(b 182
(b 124
(k 0xf776d855156539505491418394145ce3314a92297260cb56d08a4d8ee13144a2eab3b52128cb52e51a6198208ba12e541549431d05362ea09b49b305562431740d075396a58826d02ab4d4792c4b5629d420ea1a0952156f77198a2ac9f8b9770d01ad82b55582368ea728cb521cc662825e9abb60ea745838cd4ef21cf728ca92853ea5)
(b 188
(k 0x434c718eb92dc39d6e4aa94918ea4692a4e94a1cea127473ae53e14ab12dcb931ce748d2413b3d5c82cae54a86b242250fa0956a792253a2e4693adf0509866391a494b90d2753d31483b1cf744840a9c9b20e4d8fa4892e5896e46b1d72525594bd6551c1aed6f716e87a0e97d044bcb655942489168941464d2fa796e50a56589ee1566b29cb7b59654ab5)
(b 196
(k 0x4750d4b44b5be9511237d2d3aa9227d2d4aab4c926a828f74169218592449053bc7143cc110f7ba3a495aa9429e1a87a7a779da11a914f6d2968526daa54b60a27b4143c8d029a091aab44ced4b425eef43d6b054492f5751d1bf3d0a797a2e6fc352d147505569ea5b0f052daeda96c1492a9)
(b 204
(k 0x86aaca72e4c730c27d5664a7aa537c40c9e4f956a11722698e5b962063c154eb907582aa4c325453c34ee52887cf51d2e4aca552d3250d49837c9eb130c9f0b12a8ea5293eb55089ea04c3162409d49f1629509f5aa944194e87c355689)
(k 0x17295284c1324b7234c710681ab4c30b729c9549820eb953a95da14a95274a7558a4a44953248695a9f60d44df096c154e77863cd52f8c9524b4a71d54d31c1d5924151396c3c44e5a81a54ef94816b0527d8e46ae4a10b92a9dea91d5da235194b517129aea85be119bda5a5c9ee87a4c29f19236523ca3a9e94aab3bc324f2173234bd3545c7596bb6a289)))))
(b 152
(b 178
(k 0x29e5e49adc9f2fcb5a5eab16e5593eb52263bd3f43d5394a9a8d96953d312de5e08563acc9d304a116a4993ec194f4f91a5c25576a894e3c9125aa62918a8d345aa7691cc55acd13b8c897a24792149556a3a63aa2102850f2951b4a92b4ab59a425fb142b662948d26392a4e942919825aced296ae94bb4a6296ca5795997e1264292aad0da4292ab307b25ca734aa6a317)
(b 170
(k 0xb343ca911a5695313554a104c55a6197f19978c3254ad87842ab4955c4b31a4932fe360dead1a426d2ab32c4bf89b1455aa2a18f212b6724d5a287514a566226a72ad7f17)
(b 179
(k 0x8bafc5066aaaa6296a768b82a526c32b4b19e97f192cc12640a24b56198e1434158869085a0a633d255522848d31d355552d254ab09736a6e55cf56729232a895213d76aa44f5428cac4b5a084ad64ed4f52359829e9daca32895f82252aab2c4bf2344992a2253d2350ab311276a7a89aa6631d1460ee509029e8f6c3235564f93a25c8727cc55a98e11335095a1a574d4b51d4f56321)
(k 0x1419ec6427aab50e828c97f1d087449763ca4656b3513))))
(b 157
(b 174
(k 0x2ca7d6e60939164b7214a55685298b6b2acd948c9712b5292e8b9652d54cc4a12e445d765296a3ba9611ab912330a956f212329496e83a5a29e89ca52d47519b081956e63ae4a1294ab9084094ab52e4a3a0896b34b50b562a9e8b95696aa4c998a2425a8990a3a9ea06548549ff5d4b51d31cb740e522146d20c4f54aa998a2eb3)
(b 170
(k 0x3157f132c68ea7691ac22d4a9474629c6b0ced23449233157f192cc546ce59a3abca87290a955ccd97854cbe3a91a0e2ad1d4a523878b3334ad2ac970a95393e5594a5f966c589cc4225665b92a12b4328d79335552fd724bd2352c8925495add4b21)
(k 0x15696cc45056b44a628e97e4b53d8bc645a859ea76196a623049f284ad11271a4eaf291725596a2d5579392d718ef2102ae82a5334bf4b53d4a63293a5e898b9224cd504e327aa1ade3b0302fd43594f68297a2625b139884f4ab44a82a544c55aca96cc46928497942bf8c848f0eb52554b12eb329cab2fc29d725997ee313d16c855a95696922146a75fa24254a5b5a4650ade4307)))
(b 127
(b 192
(b 116
(k 0x20c9b2ac86a7425e1a7faa4930ad82a1e1029b7585b98e5a4e886c14ff4b4814751354a142631b43dfe8985d9572d24e1a95)
(k 0x2e43a89e9d4b2a88fa3c8754498e34ab5210c35c82c60a86a255aa7097569264291a4fadc4c55a7b84faacb12b4eb1661a242b925aab4c61e952822d30d4148127a4091b0f13d87a2677a328296662434c32ac852dc4c67642bfc2165a3a96b55d3b3b61aa69feef21a97a1e89a5512a9))
(b 212
(k 0x4c55a5494a2b2891a52a5fcbc2b72f44a631d034c665e55a7a778ef2fe43170eb4a80ea892fd8656c64475122c8f33155844cc4a51313baa4b324e7a1df2d49cbf38e430f3b40a955ac632969fea5855cad5352e62a197e7684d88a3aa2485162952342e69b49cef5a97ea52ae430715975854aaf0f8ea724864e96855a94bf274b32a4ad9d8792aca929c952ccbf3b62f0d)
(b 202
(b 116
(k 0x22482a763590556a0cb704dc1cd65b95a2630f49e0a55926b510583a5a7f95a2ac8541662a9)
(b 92
(k 0x2424e95652963073bc1d4da5c96226cab1dc935ab0c2d89f52a0ab71934b50f4ecb18c824a343b9d5054b4a514e8598ab43be0a76a5a434b741cc324cab3fcef8c841a145b30cb524cab1b42153e4b8da6196a49956499884358642c3c82a2e93bbca72de82a9)
(k 0x8cbbcc3215525c8f28696f4102cad4ab5281491a368e2cd1e47d21a668fa4694a5b94e592155a4351946d1744d07204a3ad30f47487a768e9c4535fe82a0e5594e303354ed1727696d7e1e5954cc44d9020b2b50b2b720d4a3499a4693b21)))
(k 0x56cee2683cc5173b541076cb4bf5252f44e0e15744c3d2d98a731d05594e8926d863fd5a4e94a3c854cc4bf8390f4bd135052b1925a05977a1ea909b2a49253a5a42ab6625c88393ab5083966628ca72a931c2948598ab4b944844a77312754949d67050c72961e224ff295136193e4e84b5679352c2058e5993a2d54a3aa6cbf38e0e3ad1744d3b41d2b21))))
(b 124
k0
(b 192
(b 112
(k 0x58c3d030e381a1e498c110459255172a56986d4482829cc64ad84ba40d0544ca731cde4f4953fd2659d130ea4292a55c3d513fd6224e833bd4f2b6a7c3d3b52ca59c6d29ee148a254aea3cd461a89082c9d1b44d0a4150363a2e38c6d45dfe2a5034a84ab54975454f20aa94ec97a9eb53ad1786acc4ed4d3aa264a855cedfe8b84b8a43aa32b4a0a591f4855447916a54acc52d5155d758ca261b31)
(b 117
(k 0x21a9d165312dcff24e63a1e7f9522356eb3105598b2b9093468b13bc4521e825b93e63882adcef24d7221aef21ca73acab2de9e89)
(k 0xbb2cc8b9fe54a0a8da264ea1e9740c485224f91a4e95620d6628cc3254b354b541870f2a65a98a929d96626f232ecab30c9581b8c48e068e8ca5b9867f9264f8f24852a2cd8eb91464a9026192e0c791a049527d7227b0f4352327ca1214c710f5cc4d6210a9f28cc32545bcbc8d5495689)))
(b 92
(k 0x4be32cd15a5b9570349c4fd1d97866ce5412dcef93a47052e2a8a4214c9f12791a5eb131d9a5b877a7ca72acc93649321e9e2cf2346e830d1da2c4a149c7715a9f214eb24c5895a29aad9a3ac6305356a7e9e48c8124cef27e825cc3c27c4d3686d27d0aa69b209f8ec3d27465422472d4ad1b47551768c0b34b9504ef04fbb49e5b9de43d3e42262cd13f4f014a04924fd055707)
(k 0x87a0e591c5521dc7130d9aa08a941c29195274e4b70ab87a468da32669069396e105a19b60e5952cc4274cd938ee9c91a5b826e0f27604a114c6530c16492b74e54a0b3073fd73210a9779362b55643905324ab93a06095a2cd6a52e4ab0a55090e7695256956978385750a4698c4154a469b56eb3)))))))))),
(b 93
(b 124
(b 146
(k 0x8d2bc1135976a2e06b339ba43d6517308bd1848f174b99a86723c9b88822f4f9f95d0f6ca94b104b8ba5e8682ecd53f4bd7726c8785872cbd5f444c355c19e6a9fa5f4f8995f175135dceb1352e9872f24cbdad839bac8982e5e90f6507538a325e902e510b3389f4f4366621e874fd0d1cd771312da6d2f0968c92698b3a6c91e389354bee6a4d3ea6a7)
(k 0x14f2cd1321cbd29e59a1e4790e9394ea52b42cdda8794e9b04493a4dbb566112909a5150fc1954a4e8ea09f4f44bb43a8b6348aa4087e729371353b3c1d55a13633a354e2e9264493a47b2cdd))
(b 117
(k 0x2b449e0a84a5e4989b76acc95049a956656b6406b43a149d20a1f9daa55980be5942a9471134e508121c6117d0a3887eb34d91e44962cf071cc41b55a4291a4990212c8124e4e975985121c8d214753b471021ca2b363a3a814d91ecb)
(b 159
(k 0x294ad395131cc93274952dcb121c9b042c251231c889ea5794e4da0469235316da02b30872756e1eb592348126c952756612a84cc4e51f51326d5acb1b64da1a4a8954355a5c8db07959a0a855293a2cc9514e8552cb727562cf)
(b 180
(b 112
(k 0x68a149b394d9296939ba7293668c1426cb398a12ed04adb49684b2c32d365990658826c9593912c705e92d8f4b6e94f13)
(k 0x101224c72c49d254d12dc9b30c4094a8993661962d9212cb09b5e912225da3092614a8ebb50d4149342531235b28084db1c8519c592550d235962343944ba4a627e9062ca947131c26e4a728b2b2969868bd294af2366226cc32f4a52be92810a5258b28689fc4d5b4cd0e10f3f4bd4b4dbb5b6b3))
(k 0x6dcbcad12f6d92e5395b772c459859a54bd274af4bd0d6d95b270db3b4695c95a374e329d274fd669b0796797a6c852d95012f4e52349d29d3f5995e2bf274fd054bca756c4c254d95890a469027a9da6d9364e99657836d0261a2641896a72bc9d1b69b32d7222482cc5513f4f532ced56856c14ed20434902db3748d1ea989fa6c88d2559e12edb214d97699d672d)))))
(b 73
(b 110
(b 136
(k 0xe32dcb54bc718e697a3d0f0854193a47ac4448d2388ea9a8c24091e4a91a4187a61a9c4164e118e6aca9677a1a2a7270ea9ea62ef42854632b10c22c9133142d016d83ac344b4752d3fd0b659314cd2d0ef96a628ea173f4bc8330dda97)
(k 0x294ed1333b481405124694a3c8396ae1ca61529d696a5f195250913553a7e4ba1e8ebb5728680b48d98bf549204b13950d14e9796287877a5c899fbb566db2b49883b567314269e12f84a34ad29d1d27eed3984c52ead1a47523c0eb174fd2e53bb5decb))
(b 117
(k 0x214b256b3c828fa4992e5693a76841926a525cad3b512cd2e4cb084a1d966c986950876593a76843a0c3f082adc83679ba853b54a10f65aaa5ba4f53414ff30c49c896788d3d54f21d9697cfd2e049cbec76ed4ccb364f50bcb738d26b3)
(b 159
(k 0x42a1cb94a926b12ece52f4090b6d0e44adc83678db5c95e5e976a532c1314250ecb4a9a26697a44906ad10223289295723ca22869a26695a13b051cc9a93adb4bd9e0bb63a54cf2750d2341c4e646ab596a7)
(b 180
(k 0x8539423d0276abc8d25cc32549d2dcbb2f46d9862ecc33344497b2752a12d90bb53b2c40825cfccb80aaa589b266840a5cdb2c58e1849d32e1a13125a145264249b34e5164dd565050676ea5e19d0f4bcb1a9a2e21c97434d92142f1667edb52887a2e9724cdd2c49d29d2f04292c792048929db6669073f76acc4ba5e4390621ca9c9d5928eef3960a5383be7e53cc49d56545425da0ef4ba547529d96ad)
(k 0x33ca70b1669ca67a948d274af0db53962939265793a77ae4415c697a6a4b9ea11ae525d0d3649d6d986b326293a7aad02246967a54b958869274c732c36d124a97661906b945d4e36c89578970b197996cf30d5a1dac723c8d24c953642c59e7698e6da4e46a5cc304bbb4853651233e4e7a8b129c9d6da0d672d)))))
(b 88
(b 183
(b 107
(k 0xdb2cc7515a6ca1277842accaf20d0d1d5b668c44214d6399a22cc791cc6b6da22a90db41926428659c4db50d2f24cd61b6b32b4f54384865ecf39bac365363992689841974578da559ac4d9264f0369c66a8704343936869cdb6bf)
(k 0x548f63591e41913111569d6599065c88aaad7e12cef44d113448354cfc8f4d95c2a47f6d9064b4db2a4c34753133509484834d82cd525fb6d1edd136579661969b2acd923caf88880accad55c937589b23d7e87098b355a6d99e659722f411323b2d2a9fab439d8e096abc4cc34fdb6b323e2297))
(b 193
(b 101
(b 117
(k 0x262cf32c33d0a65a4259cfc16d9e16d96499b28702baae7e1fa4e97075b3e7a09d970f)
(k 0x262ad089da50f5694932d6661c44bb294b909756a5e2b90e2789f93d2f25d663f4b33d4b996a1e44cbd2ccc331e22830719f88e262cf2cd3d71a1ea912f6d88e4c4d926259b6c9349d4532dc6908ab54c9ecbd6b8790ebf005d11d1d6655cfcad5fcae19b014561e438ab4854547451e6288b6c36d7e9ea025297a5c99656d65c6eb))
(b 111
(k 0x4b4d92b4f51ac672250d404af36c262e321dd63a96a434932d4cecb0bf19d31295b2bd12a719121068d4b4eb2ca4690a86c44c36dacc4a99e619265797a758ced10bf88a1ab49ea849fa6885b19c3989e61a0ce51ec429ad9ea9)
(k 0x65accad1766d9625e823d4adb25c9332d0d2b5671105d9ac734a844b6d266897a4ebac1cab36dafc19eb34b9726d9761016dacc955797a5f86956834ac42d91e4b9d688c4cbb1cc1b69239b6d4a4ea0c296e5224d92b4cb6684bb2c5b21c930b649a24f559ad410647c4cbb1cd9e11eb320c9316649a26612144f30c239cccf0e359a7e47aedb6a9)))
(b 203
(b 63
(b 111
(k 0x61a259e11acb5995e56cb4bd0ed5e92a4493a579a256a267284352a5965c4411d38b2d2ab51b64685d1ed366c97a4eafc26d7e4552d44ce54745cea689cc59e3d966a9)
(k 0xb327436e26a92fceb12c671cc832d45a816aef11a22531ed666697a3a89641a5c1adde4383ace6cf3bcbb31635976b58e6db119062a46d906689535f2fc730db2597e135074789a9c5b0cf428d26c9da68885aa4eb5adb65cca920cbf2d42fd05b591d75a226c9a34311aa61b6b32a543365312ecb60cb599725f95257a58bf2a5110a92bc2c56d06a5b165fd1e269b))
(b 53
(k 0x16a5da0c1b6a95895a4e9fc73036cf65aacd1a6197a2a53a11c6b1fc832c4b50d98999604896674aaac4195609cab3ac4b398ae2f839896ab53cbb33a9c2d59a24eb52ed96202258ceb36d97a19cdb32cad2cc7b2d55697)
(b 43
(b 101
(k 0x34a5c732ac5c956d9097599563a9965ccb4156d95e9065d9965398e04bdcc974732d67110db1c5565e95a538a65cafc445b6429565990668aa4242aca8272b3d0a2d9b2174d95580d95c5b17c4b94d96b5)
(k 0x176a52d42d4b65492a832747319641966449b66893a5ea1c225a219ec32b4cb4a966548b65f96a16267a54a92349d41aac042b6e5a671cd66568cf2ed6a558ea66815b27669a46caac4d2d5113d45341a5c20e265590aa392e5d9de2b836e8eef21d2f358be444eb2acdb2a44b44ce6a7))
(k 0x2cdb62f94d273f8d677ac44706c8b6a55893a830d605d4a8d64b226832ec5b238f617c6b2b8950ac851acc333aac3ad665a9563f8ad9fd0f2223eaac1b2ec85a8687bac222ab2a4bfadae689d1c8e97a6c55906152ab2b8469784b1acbe5d8429ad113645f10d4f20cbb33a9c2992a0532caccbd2ae22136cb15d6a3a99a538892ac4339c1708c34956671ec5315d0697))))
(b 213
(b 53
(k 0x2eca9254528b930c6733cb54bd522fa3ccb274ad06dbad762f996889b21fa5ea70db5296661962196cd5aa5c106bd4b94a16a3592423a0c5f12f6599d2a5f84a99ccf20c973654e1ccdb224bf2349d54aac17b0f889d64e96a2acb35897e53cbb2ccd91e4971ccab53843cdb4f0da61aad271cd5293)
(b 63
(k 0x83090b6c877595a8897e18ec38beb796c3f5a95230cb32b43f2a61e9b0d64da9cb102ccbedb30c9b8896a0963596a9526d966789b1c441a9d731f46b21c675f96208ea9d0f24b3cb154aac17db64382ad66db589064d86daccb92ec9d2c4bf2a5ba4b833afccd32cd92a54e18e9b444eb2fca91664d94e2c57e4188954b6e1e93)
(b 159
(k 0x59a1cbb274a91cc25906ab090abca96eade87a4c086db779261b95625a5e4bce6a7)
(b 180
(k 0x4dcc456c9d0f2c4a74242ad2a5f96a0e64b598eacb19c43d264e94a4b847a1497588bb57c974bd4e0967324c5f19c49cce2e94e8316d5610f59d1cbf30ca952ca5ab68acbd36db)
(k 0xd92acb1374ed24d2f2429791e39c9cf50a75c956578979cc6130d66db25e55898acce54050f464f56daa406135a9c736d8b614e7316c4717cc3558ce58863e1e55b6cb119d2f37526bf08725d9a49a1e24d2a25d1e65952979560b6cb092d2d1b2fb7467cbcab25c147a0e06429ea3a97c3d36b5)))))
(k 0x1b6b326cad1c6ab033d56674a95a418db344cb539361fa769ea5f59cb421d7a4688eb2c1ce86af893a3a16db5395a09353d1cc350d4b4d93abf1b67292a24b4750d4b4d9624e882b3c3bce511b2c51e86ada66db1ca56d4742d336da4d4e56bac23a9aa0a96a7aab3b59e156b120c3ae668db8c9b1314d95658c3c217358ca3a1270f42533a3a9db6a9)))))
(b 98
(b 136
(k 0xb31a4ad0fd2c872908d23c8ceab2420cb3ad0c98aac428d23a93119d56b19f844d0690ac53195cb5170b144a62224755591a598a8c654104fa387633ac461404d206746cc4691d5412830d65aa41b6b7484a571a5e1965d93d0e33842c848690e25a2ecb4bd135391b4345644e5690e8b85d9a8756190b31558ab0ec4f1526d8d72b1ed62eb)
(b 112
(b 132
(k 0x13d1126c874ad174b42cd6a968a2a7eab45c9b44d2b0731fcc72eacc87888258f5112ac7f25c25ad4a984d544fe223ae123ac3425ce614cbb2dc873a9361c6ab16e871ec4f26dd602739a5c7f1ed5212d0f0fe3aa5c5f05f13a1d6b31)
(k 0x6cc9c85111599115d90e6ec14ef0555ead9419d60a56c8969721cb13762254c4cd12620bb010a5cc602b51d52d27ea2a4e3ea5682a1a54c531744998a1311669ea598b15250d17555151aacac2c62296c4c1cc9634829164693a8fa2d43d1d52d25c959fa73a0cba42cc5b2ab))
(b 132
(k 0x84aac4d809ce6438beab19ca73885ad351136e12598ab6ccc4b9155888c21d71784a4a137491565aa93094697213188a12ab2ccb92ec044c4e288893446123397259849a6d6a3ab1c888ea30a62ac95220855aa52f4ad1731e130d)
(k 0x26c6105988854a23014d5657e8a275a4a63b6c850eb345268280ff21529063dbaca96d96ab9434cd131262589265b9365396a6d89386b0c9d3a91a5c84daf4435b6559063a8ce3489fa62ab21c9726d7b1111249a6282ad54ad9))))
(b 124
(k 0xa7b3c8f21cb525609a986a6db3651744d1e9f96aa532c3d9625289aa4e86a62db4bccb0cf6dcad1345d1e11d4d61e41a1a8bb6d26a92b44f50d474ef4494a59956899ca28e8d1cc2e686a3a1693086986621d89e062ab53e3204fa7a4c895c88c8b50d6cd4c21c9e2187639cfc44d1e449b25c8a7c64d94991b176d95aa7)
(b 110
(k 0x5b5010618ca02988e23c9a2a54341a54e0a3694b566448eaed186ad04dbfce54348556855cb44167e34a624794eef24dda6db2c13d360852b48a4b1caa89d52e4f425c2a2885275226624748523c2260a757687b23c414ea568a20a9b609e4b20cd21da5d624147b21489274224ea56996958f69786816e568f20cb52ac1f9b655a5c466022c9660c3313954182a154acf)
(b 117
(k 0x9331ccd026cb2851f4835291258956cf32c4c5125ba026583355665cc501295367aab433c973b50e4e95604e4bcc50108567aac9d46832d2ea990e63a5a80cc4f53f4d93b55a02746a568520ced0ec3f3754ab3)
(b 159
(k 0x1c596a72349d2941ca7f30d4a449968093a46ae420246a1489434b12756616c27eb730a6cc31cc832c4ab52b3c21513808a529dca7a89f99aa70cb66a6e62ad)
(k 0x539cd7267a949d2ac9391a5293a7a895b8ca74bc4694a43cfcdd4d88d29513374c325cb16dacc25ca53487e27f133bccf3960a26280b34d155ab42e5627693a65825c839fa2eed4ad0d5984c5da9b2ed19364c33d44c5b276876c4cfd599a27aa0d5b2d)))))))))⟩,
⟨(b 88
(b 99
(b 146
(k 0x48d069fbd4ef3f42671345c4a6ab1f3ecb177893a44837ec348f90ea4a467d9fb0109fc7d054b5f6236834fdfa909d23ec809f73f23d2744d2920e2307)
(b 137
(k 0x226834fd271c447cf589a1aad4c447e127dace96922e10f589a0284a5e7ba4e8712748a1a419da80a26fd)
(k 0x474f33bdc2989f711263013b449dde799f70d0b54b4e2439d30703bc8b0d93a7223e3c95ac77aa03131074399690a7e2630d94821e4f0d41c91898a4c9cbd294f13852d7eb34b110d445019191170a263ec4114d070fb88a1a3a56794a13274045a906892290144539554ef4252d20f13388ef41cf704294ddf27438e149ca5445facf)))
(b 97
(k 0x6dc1cc72ed1349cf50db838ca939ea673f436e0ee33ccb10eb68a4e6d9c63e91e871c238c4b50e7e8e307385a206746c1d0d30c876daac26283b44c3238fe4191e899e67ea5e2f91141c5f13cb52fd1f3adc620edb17c8f33ceb31d0eaf)
(b 95
(k 0x1de43a26cf05741922618cedb2c419e3e4387a58a260dadb38d06a5)
(k 0x41ac48706788833cfc5f5a8ae5885f2c47915cdb419c604497e7b0747ceb3d4e32c4d114d0ea51cc11c80b6c713f4f52d4573f867419c620d62619a210d7b9facf3b489404f519e809fadb43a641ac8d329c633912419c21cce320c83ac4711014467e76a1a899326709b9ad0a8768871bf44fd228bc048733c8093288906758256fba4c048748c1db6ab))))
(b 68
(b 99
(b 146
(k 0x47c1f6cf8885565a99295fa8f9d3073c4ff04c696d98396e949d27f841e2294a3ecf4e451245de53d2f13d4a51b2733d2346c49ea294a37077ec344c5498b95583a9e2437341cbb8f96b011137ea629185dc8d2f7d9de126fd3bcfb48d5513d7ea530d08d17541364a5595fa77aab1393898aaafd1277da62d92470105daaa6246a1b2983929485314450712983b663ef9)
(b 137
(k 0x15b6f3f5da9ec4ce13dc84a0289c5cf94fc0de568ba22fb1117ea12829f67b824d7a84c6d054455b435137cc9c989f684a4e9ea2289a1a2134f4fc43612ad4f5da0715698c9348d13126731ec445c29ea7286a5aad8474b51b49e9a91a1df31f)
(b 136
(b 74
(k 0xe11be8091a384f91ed01b38bd070fa708d63c91420d4a2530d404f93850b5110d94a2e4a50d7b9be20f1f37dda47e0215d24a14b17ca1c20d4afd)
(k 0x4342edc243a14546225465aa6a629483da161a82a727090489a7e88a5a10d3cbccf9385093de5e11342a1aef21cad4053f294e18b83b50a52cf50d4b442ca4b144e0e176ed3be3e530792e829a1c79174cb4a4fa0ba454688fa1d2115d385e683a6311424e912d779e670c3494a0ea89c2f94290d415091ef1f44c56aa2aac454b27))
(b 134
(k 0x131434ed4146b3fd0725e8988bbbd1379a12a7931575113bd2d44e0e1df0744e3e532128692279a7a3bc91425da899942962282aaa9e88495aa54c4fd4a53d83815af3a89e3114c521425c21324117491294e112946bf41b45d17932226833cd1f29ab61b27)
(b 144
(k 0x7ea7aad3ece93fc8d5541757a42cc5091274e89ece437dfb271ac8746a3e24e53274e93fd5b0d083a166289a1aed16e79a3688a2621b534f4ff4449cc4e5e21b09296ff27a94cb60e08e83994ad4c63e41c4c6528544cfd2b44391a5689a3693a2530742c364ef9)
(k 0x276ba90b85e711222ff4a4e944cf14244291a52c0423e8d295de7da0e7fa2606d3d8ce358a68d2964f0d1298ba5e8da7296a3e9fa0225a654e626ed))))))
(b 97
(b 91
(k 0x84bb42e9b2f9404cf36c1c67f1947349c8e359064796e0ca6b0e399a4e8ba0e4736c3e5b2b742a64e12129e9fa36e02348535a309769077097e1fa96a52909947936c51384ff21a5da122bb4d8fb65f29d038d1f86b3e7a33d1738d1f3ae567685363f013dd8e484db49cfd0759cda23086f098382831f84c1ce336df2a5)
(b 155
(k 0x4344363e425f26397f234150110d405b6b717e88976235272eca586a120bd8da46d136df2fd2427ca0288a528f87eb464e5da8a1f2fd14a80a23494a4bf365b6639963fd0d364cb2961307)
(k 0x14f869f28995617ad136c8d2942f839c2671761b8f268a4e23889ce43757467226d19187c89ed123c677082129d689766391c2929923a42db22294c9e0f1f2dc9899e9199a44d5d7e87eaae723894a659c2242cb3f53105e7e9325594acf9393d32d6ef307c9e53a8984b5094eaaea8a3e88a43074bcfb68846aad1347db66399eb1)))
(b 95
(k 0x43b6c5d9c624ed936d1738d0f0d10eed093ca60e77894be4ed439c31f11f298c6b1033c35133bca620f2721c418f96208a875b86c99b0d404f9719fe202e308783a233144c36ac43f4879eaa25899e80c3410ed97c9e280c7db699088c9ede33a76589f25b90733c2273d6dbf509384cb3b65e033a4edb83a1b110bb7ebe5c610ecf554e32c5130ef889f2899e286b6e3ea5)
(b 100
(b 91
(b 119
(k 0x82b6d0940471a4e75c34ed242968a1bad2d8492221b09544ed4f5b263888c04d96dc1d17)
(k 0x27ad94bd173bcf71ef1f44c1f2d902e3e989feafa6e97a2e1facf9f92d3e43e63f0937cf13f513405173fede650b7aee0e8b85da03079f888bbcf13e5018fb6c25b093fd41445233ad874fd218383e43e4b8fa5e7bb4496a125297e88a3e2ec6b14e1a899e214c366ba6d8f6494bc6720cad1f5f327084b45f2889fe4f5093fcbb5560e1f3093dcbf444b5868acc0511424d98f906e3))
(k 0x199f4ce138ae769e6779fa568c34fc67104ed3ccef2b4f60916dc1c20e859f9f66749c10a532bbccd658aac9f99a8697a7f83a1b31f4bc275b2f32990d3fcfd44cf9405b668856c34b5424ff4ad013e51f718d138c2eb6ccf3bd624c50d3e4b14250138cef3b56e7f0f3939b67789192c3460e6dc4cad3bd6283))
(b 102
(b 91
(k 0x3e50d294e12fc424b77c99648976208a20a5b610d83be4ed47db25d1093b5a26d85bbe447e122771f44df2d136d012583e60e709eed136cb72dac42de5eafa9e8d8f94351f93a7e20e8fa5a93a26d136c38d2f47da30d40442213074bdfe21b113b62e15b1125e8da4e5363ef92fdb253)
(k 0x434f971a0c572c42dcd246a3e11386b647156901234ad10d365e68f9f26daecba5f909434ad2dc630f988b6d1f385627f))
(b 106
(k 0x1945f0d11b6764288a7e8b6338fd6dac5271cc11f299e59e23e372153f4846d3fda215184c1ced4bcdb3f56e659273f50905e32997073fced4046db8cb75aa1cbb)
(k 0x19ce33cc36530a1cfe0e86a4e7cab624ed98996a8717c3f4417983460f435cc3389e56cadc606c7190d0d4392b41cad44d6283080b3e7e8682cf2752d3b6cc34cf798cf4348336d0e2b5073ad3b424cf2fcf9405c611183b64f940513589ec76883c0531434ed2e9311b70d058c1db7014692717438c5d558fe41c34cb384b70878896ec73443c9fe2a8fa708c63fac55a91)))))))
(b 78
(b 99
(b 166
(k 0x50523809da94ab6a5c7d0d3fcfd052e531f525414cd1380a5e9384c6fe89c9dfadb12f86a3e839a209cc155163ab4ef3f50747441d3a7e99497a3e83b6c7624f0d47cfb24e8fa0aef13aa89b707a5b3c44d5a5dd133f65e98a3a82897addf62951315d56a669496f0d4764e8f9513ed292532d2a294bfd13131a8a1a94a3eaaa8296c9e0ed9)
(b 187
(k 0x1493b4576529fa3b0737cad3ccfb2627a84b50ed9345da909be2bb2937d4d505214c59e6dc14f1093c1d9e9ca3aaa96289a464a4cf44dde689b70d1139c8ca7a87321da2838a6c8539434ad37c0bc8f4ff035d6782eca54933d07245b701)
(b 152
(k 0x2b58f133cc21e7e68c04ff3f43bd1a67a5e5690e5b9a27e82e9ecef21cd933c992b4d13f64f0d)
(k 0x10eed3ecf33f48d10776a1a27b130f367c352b40479a027db1c949da529f66da030720e89a2e7f893ca5513fd39344fb86a02ada4a0c7f8612b4cb5452d4a61a7a98e32d132b4d176858becd180a4427b271fb1b799da07dab59f2f2dcdb3bd1b07ea34ba5b8a194c7f18c4b1ad5a43c9e1a4a4949fa7fcc50147452e428d9f62931d3f5219f8ae9950d94b3c4154aa4aaa98a5210f293f55186c9e0eb5))))
(b 106
(k 0x176086d90f467215f26795a7597e0d685364b73f4ad5a9fc3666a209ee658e2364b11317b996809feb516cbe8f927434eb47ced40404167ad64e759ff0745cd68719e6c892aaa2621afd404fb47c21a89cf65ea8a364c63ed97ca3c17cce7995a8f9de25a26434fd3b4cf404cb31cad4382f8f32321afd1012fc1c4f5fa3cc4c9aa3e873bc44da27a8aeb65018fab56283)
(b 100
(b 91
(k 0x4bc23c1ceb3b48945c1f2472de0e08ee32de1a8b9fef744d010b132a0e809128da4e10cdb4047b1cd1e7a9a31f20a24f1b3dd1737cd186a7e8083e5b26733d213b46cad494bac32afd0183847c34f9404d13d63e6b)
(k 0x471ed9e669a23385fc1c435b69fa029599c32bccd658aac3ae7e7c81accf1f3cd766f90736cfd38cad5a8db38cf35b812e1a532dc7d589fc2d5c6899da23ebb174ef3b53b4ad133387a6f9628f))
(b 102
(k 0xba299fcbf2d409d1a830798bc57679767b05d20df2488ae5aa3c1f2cf25a268f844db6f947877896cf405134b51f36444cca559debf23c913dac47ca1a5a97e364bf38d273fd0145dee38c912d5761fe7b658258f66520c33d06489da5aa3e3e87)
(k 0x20dc70d3e4b13cd130fd418e256c04bf101439fa7c83ee0f013f57e56b3cdf0835890e3587e5b8ae1b883a1adb3e4ad3b4cd0bf83a1a669ed5639a448f)))))
(b 99
(b 187
(k 0x834eb3c3ee22a52f4db404f5093b66227a9a276a02439b610ed136df335077c44ed428cf275f23ca0221cdb4697a1c46b21cf93bd4a60555087339f24eb44b170c840a6ef48ce1224fb3e4d13d4db888f95755723c893ecf549e1233d27424f9111779f35d36e0e08523b45071496da0f3f23e0245087298a5bbd574e4b121cca162cf4491e10794b3cd92b64e20da21decf1448d405b70d)
(b 175
(k 0x77cfd4f194f955ccd2448f07dc74e23e4b532a224789faecef12cf929d2c0fda799e5a438874193f5aa2443a5a7c896889deb727e6c838d553f88a5a7c898a42b53f52d9e84459e98cfcf9434215b248d56a216a41b3cf94c4713f653271d27e89fd44fb2c52988a02489fe2477f56d5749d29252a8d3df2db)
(k 0x1f30d04953e1a7ba1268c9cff4052b4fc53e1256d3348d274ad4f7c8b153e023dcb119c8f49c1d8d6958e65d91f2f20e1afb04fe234380aae9ea9e9699e959be1df1120d4f7684937cef23cb74b4ff36c55e86939b6833461b17070aecfd2dd31888df3ecfd52e1a4c51d2de567789137c833f50d3e4b7918832b4df48d312de2e3e51710a6c94a98a862aa8314d9b1109494d9e6c906568d65bc364ef3)))
(b 106
(b 89
(k 0x17799fc2723c673bc5711e49cb691a7e7187a3c8453395a871e67d9c29590e7784297d113be0e0d91792cdb21e3eb1)
(k 0x2b5624b0bb2999cbf1273f507298d60b96e2fad4730f95b85d12cb71075bad4797197e8f8ce931fa246731077c9fa76cbce157d3b3bc184bac09c31f338ae2f9628f097a7f51344e34060e20ed149c5fe4e71a5e4b4cc246d149e0e2f19df249c5b9c64767e1b3351acf793c1d014cd6a9d838c5ed123c178a6672d63e8b97e87))
(b 102
(b 91
(k 0x5f96b0d97a469ba4ef705e4197f174fc57d274bc217c870b4522425062156a9f997071da7a9f296a728bb329fa0a80858a0e84be4f1414f72fcf513318a7f01ae83e59e8f14d3f2c4d1909334e4d136cef20f2706c9622f7c9227ba025a97e44d761b1f)
(k 0x17c7f07cc9e0e1f2f7799fa5ba5e0fd2ebe4cf2fcb771a4cbb15c7b107719223bc83384e38fa3c8388526697a767b16e7f7c91e1ec7f4883f4e12f9de8fb3d7eb1))
(k 0x10ab131c731ec87041cbad12385f7991e1eecf23d074391a63a4c67))))))),
(b 175
(b 107
(b 211
(b 207
(b 81
(k 0x4254d264bd3a4f90ca6697a6896e6997e391d2528a56997a6885dbb59b490e165932569a6779f25f9b410338c05256b8a56797ea1)
(k 0x1210a57799c9115c679f67c9de5f0548ca4f1bd767c8bb3e4db2fcbe2ba4c6698a7c9b613acb364db5d9de0f25f194db2e4993bca920696a425a9de896798c509b27499a1212fb3cb92fcca2ecef33d521ded71f65f9d25495a8da2681b3d121d2cf3e4486a6489debf6d96c2fe3a8ca365164a988e93b65a848cf2e4d32f5092b4cda48296b66715c5f13c1b5a8a4c04f93b4992b4da9b))
(b 75
(k 0x6d912cf1012d4e967976a5344b7314cd14a5d98a679de7caa416ec56c9b666932659a670af47c819642d72a4d32f60277867a95d26dae4509d23646d5488ea26a517d36474f76d8909d2cf3bcf724274a5a4dc7512bf)
(b 183
(k 0x96c74cf4245ccbf6cbbd031a681965849b6f7344a19a2364ed33e7ae908d96e57849525fa426d85f9769381a9301)
(b 63
(k 0xe94747d33d294045d99e5484396cef449f2364e9405b79b26c2e59e8191617e5b6d9262521b44d367795c5ea06849965795a5c90944d360f949ae552730a95d9124d89b2e4a9849b6f7)
(b 51
(k 0x2266d202199364997cf721c74a7abf99652e02225ee818424fb234c52d474f96898c80a125c86d2f5366299a3e90135c5d32856974c56884264696d242b6026d549cc2d8c62626346d138085fba4fd3ed2955498926439124d99e6dc04ae0ae9b24c4721c1627d679f26368818e132316def5f)
(k 0x236899260bf22d36570ccbe7b976202bb0d13e90ecf3e4c616e8dc04f72d82a4a5119766316d1b194933dc688b6459ee4997c175f))))))
(b 219
(b 181
(k 0x23ce9454cb5fc46d9e54a2a819b7010bb16dda5f88aaecbd36cff484e926d962249118c8326d15679a74715a1dacf3e4c633936d1)
(b 121
(k 0x8acc4cd24231d2d2945c484b724e02819024e9d28bdfc91a624986633a3c4c62a212d318cbd316466d884c0503454db8bbdc2e503809d24c4f9969312f4cd34cdb8a8d733c13d7a66cc4db3e642274a50da4e90a7094252db4205725d0b633a461347)
(k 0x147244d1334cb3645cbe4bf28ebbb6cbd1212d916bb82c4fad12d4b92128a9d290d1cc68db3c3a4d145d1b679b65b891adccf2d51b1ee689168d8b6ad84a1c8097ea3a62709a27b85cb5df20cea395d7346c51df674d6d9e9b)))
(b 227
(b 81
(k 0x80afcd72b434c876ba2650d0916ebb5cd132b602284ad4559ea50996b99e252ef3e68e0ff91aeccf44e0274ae419e89d1cad76a3a6d90e52b3491aa65b952899a26da2a1febb36cf93be961327915cb72fcef2b426552578ca5e95a5f93e8e1febb334fd3ace951474a2acf132db129a3bbc5ba92569324a62a43c2686c5)
(k 0x5696d1b48d172ae80a4666a3a8b8cd688cf24c4159e4895a5b2f4f92fe8f130b92fcada38662e49d2b4e9315172d916ef0b92849e3288e5a8fe1b2a53349d3a51714a469223f9320dacb428d93a59b472daec52848dfe8ddfe020ff7f48db26689e899d28b80dd2d2324c4c6970156d133a4ae10927a2ead68835d725f8ce1b1092fe0293075529724c8cebb17256902698a55fc4e8e9b))
(b 235
(b 207
(k 0x1a71d4c4f936d2533462d5a5c8d75b9b681c24809fe7ca1276a425ec4c14b1d6b880a95135fa4a1e4af2fcb567a6c62a2e34d099282fdb25b20c630ccd336e4239a3689bbc34cd94654a9e99a8ba2618b1d45ccd98869d5cf93a54940e46296d33bd51574e913650c264a0a54d96c3f0bc3340c3cb6c6714a5e94262ade42bb)
(k 0x506268ea624250346d138bd5c424ed384bf314cf59ce643866bec6754d014f5675da2607f54aeccf5dc8b21c7da427f90e2ba6eb7233bc54612529b66786bc24cf314b936ccd3ecc608b5f99c733adde1fc671d68e9f7730bf3fa12679df5b4d81fdaed903fb5d4a66c74eb0fe05cce75c05774b))
(k 0x2fb44c65dc8c35c1e5d8be6d9a2458b74b5ac4054a2f9128a8ae17da343041a945b678498c6b95d852a245b244d324cdb2fcbf47)))))
(b 115
(b 137
(k 0x1f252a0c84a4252d3cff36c809b2142418fa29295052459e699b67fc4c14d9e5295207952b3cdb1752541aac1c2d352879274a094a3c93a7d2150524453d0913d214ea259e5f)
(k 0x2adfea9454779123e9764851d14a5c9fa6c9febb224404be7fa424cc2494a4a90bbd420fd7faac84bbd4f2ed52d72061ae5f2b4b584844b5e4277890ad4ad24aef8a84497cef7d83fbbd4753c4249afb40552cf0a1809725f9525b853d1277a84b77db6c2f96a7590656a2a14784b5c23d72bb36dfe12b53d124197c8e88494b1d48525a3a960be892a656ab3648f126329025592e3faedf61127dc75ded3))
(b 99
(b 119
(k 0x7cb5c5f36cadabe5aade8706b98c930fc6711c533886c996c53ee422fc9c17b213ecd3528a5c04ad365f26581c572c5404fb6dd3cff0ff2845f4993a4c9f61fe498b2d93f4db3ec24e02d32657a0737d9c4a117d213a596bb05c95d1d2d5ae6d98aef)
(k 0x5f20cab083224cf3f4ed2ed564ad7204f67a74b95a99618ecf3bc14b276298e81912849de8356b3417dae2b856c9d4f2acb54ac638be3185e49a56bb7da8453e4e95956264db32c13d3a7b9d23999a77b3d8aa90d96b92224ee1699423b55a1d2ad265012e4db0ad225275594a6db658a29531474ef11d298e6bb3e4db1277b97655d7c809a68e99694a426cd3df6bd))
(b 91
(k 0xaeb71095b99ab52ad2711e5b893adc891ec833355ad10715684494caf212448fd93ab45f2d48f2ed9a2430931c91294af2b56e5fb14294b532d6e6685aa25272b42429d659b2b76282b58acd515212d45f10956996b768d3c0a2c04fea129814d12cd20cff6896a212d70849c5aea55b9761fecb2248336caf3bc19e895595e4c8a533d092d4bb76893a0d090bc71127559de8956996cd2fd8b6f)
(b 119
(k 0x1b6fb384d13b4f9046c054a269122f8a3a2509779a2d72ec13248bb57a6d9965c9d284952449dec5)
(k 0xc534417ca55599a6c9da659ae629de639a2892ec224b97d94a0d35f98efb5a99a689769b2025d956404ab33df60f717d9efb2ecd726d6a68a84448112f74059e5336cb932d8a6992666889689b2a90e96c9727d9f2709de659a61455fa52fb46e021276c97cd1384f92ecdb335fa35cd93ecc70892f9f6779f24d96a5d93c5fb4ce10e144b4642bd))))))
(b 167
(b 115
(b 193
(k 0x5ca4ca536d766cc0414969923013654a98823da66f9fa3ba84a95d95a1725708356a025ba424485717c8318c8969a94ab26612d70b731e026f899364df3d501569b65f972f921208984c8d0d1099dc54f26d9526f82961286a2aa137c7d212a7aa55a908652bc9d4540f2d12254a57c24a915e3a97e7594a60854c75be495095752153e770113b849066f8be5d92e2258f4ecdf1dca9a7c35a6cf)
(b 199
(k 0xa58ea2a5d9fe81b4c50a6252869c95761be69c35ded7364db14f294af2b55650952639720a61b96e329563f8eed32a57634db701091c054a6d97e5c9bef9068c554a44a3a305232b4fd102579fb2137e02779f2888ef2a4548198dc7b17c93a795a890d390a2a6d95277a94bb868ae9063e8ee81b4d1536c3c8da2f94b36d1577a84d124229ee118e7bbbc7986a067ea264acf)
(k 0x70cf52d59c928849c27a9b68a98f2567d6f4451d0a5679a263a12909b30d0d38e8d32de426dace23aa51ed09b7c06b67c8a73e5213f4ef4c4475126896e54b8434d4a84853b4cdb929a2122b729cd12264254c0434d5690869a24a73f4d93bcad2b96e6392168c369f3b0849225db8427325454892a5c2889fa90b3cd92fcc709dd1e124ed9e05fa3b4ca75dc06b6779f323)))
(b 211
(b 178
(k 0x7e96f6b1526734cef0bb709ee4b8ee6f8f7314bf34c9937cad31dde5bc5c0f633b343bccea72dd8b3b305030b57b87bb3c793bcc738582112c1548ef5b8ef05d8cca677dacf73bcdca687e4b9eeab8ae68a424d96e17c17e5f69ad4a937c65adcce0a5678f270a4e672a4ad2dd832b)
(b 172
(k 0x2dc772ec14ac1699c25496e3b9f25d9b73725c699425f95a5b97a212673de8a0bf69c75be3843857a5a9423e56e675ac97908226625ba94a92b4c72fc69b3cf960caca740c2f5ee0e25fb4d7b2b469b7cee2c73153a426096f17)
(k 0x90aeed681c9c0a6d35d9bf1702bd9ed3484b7829762a4af2b4a1304294ceb784cac15a62b5e127798e5f99e92a3a81be53724e172d382a3a549ea6686784d99d724c9526895f2b334ad8494e176bd2a4b70f7388be669de909dc1947327576b5a9e2ee1)))
(k 0x2dccf454bb54c16e8ab15b66b9c24051103347c550d3359e1ed569181726d498c68f43490a1af717ccd5dcdc029c46b76b3de4e778b745d6749d7620ccf3e41199cbb404ab1425497a399ed570e1558525af154059e45922639f2c195a5c3e5171cc6e2f9de0cf73086a3ebf5b9d9ee11f6763d030f74c6beab9f2b386f18d67bfc8c11f7f436ce80c5d76a7)))
(b 159
(b 115
(k 0x5dadc276a7c05a6cf0a15d8ae678fe5a91f2b29cdb3bc081a25be8494ad314eef14e84a066393a77ab59f13)
(b 107
(k 0x33ee71b1ae67ade07367ab48734c5f2de7c98aef8d82f56ebb2b4a5474d336c4255a9ca42698df4860281b3e2f4356c1974750cb95d95e4e4c55697a779f26d9a64e4db3bd035ad1b5f89cc049ca12d346c0cf47b791eef21a528e680ab59f13)
(b 91
(k 0xa1ad51323d5b3e4d72dc769f25bb4442686959a289b14029abcad2258a5ac35036694210162d0d6e4d80b96e93d0c531eda34f)
(k 0x40d9e11780b3cf9569b74319e8ba066dcdcb749c58d9e435f29da4e8a96e6dcac0aecd56a2a6997e6dc4c2f531809de2b98a68a06202bb344c55b98234450e0a2d4ab80a2e84b4d13174c5074d0d9e024e0317a1a56cf44dbe7ca4e21289d0d2b49d9aad18ab700cd9ea945d8aef304ef4f))))
(b 115
k0
(b 183
(b 127
(b 107
(k 0x294e133c5c8794749316d4a45943435b64159e478dc1aeb9386120ad9e279b65b95a7315a0cf6fabcada19324797e870e61f83324c6321d1e7aad60f2632dc5b21e8605ba7596549b3432f5eebb172679193b56753cc65d9b6418b686bbc3c95a689b66790e778769e45d21d1f13)
(k 0x15acf36d0d49c258f6ab1c25b99abb3fc3ff263ca4713066ab556679b65d9529187ab6d6e14d1b1ecf777d3c21277ab4893fd9a488fa5d876aad132ec915e9b65c8ef334265de70b3ca51e4d1404cb36d520a1b2ca6bb2447349c46d9686b6cdf3bd6e97078d0d6f20ab794cff076c26867f9dc76a3d9a13aff31cd935caf3bcdf294ad5b97e87))
(k 0x1b6a7a87013b43dd76a7a4cad434ef35d6f0e195a1c97097434a563b4476865bb42454b01384990d3158b676bdd765c95aa7))
(k 0x7eb5ccd384711f4d1023bddfa2987bb3ddea91f2b70e17ba2698a468695a6696e0f2d72b4bd17531384b70cf829fa7ba26efa79dc0ef6fc3433e36fd669f27a9b27b96e6b9965fa1c152fd669d27a9f25e96e04eab4df86b34d777835dfaa91c2bd21cef2ddee2a44359a5e9d278ab4f53bcbb2e62697))))))⟩⟩,
⟨⟨(b 110
(b 106
(b 112
(b 181
(k 0x34cef32d495053114547d3d6999b113b4f13f50511741bd417efba49faff0fbbea3e5f8a487666c44f917eff3b66a26af9414ff3696b39dfb39)
(b 191
(k 0x27a7309ab3545809ea8fa22a139c525314068a8c8aec4501145067a99acb2a2368b6cc951ae9027ec14808b5c05171ce8a7a857662a4c4505778444f679204730734094d9afb)
(k 0x43df701465392a29c90b111969ca630510a123ae9cd3b45d964d912ff09dbec734161e3fd0f4141076b9d8fe39bee462baa124c9dbed058fa32f913d88a2e7e9fe8c9ce82829c5d1f03f9f47e3d8d351c972991283c45f6ef)))
(b 119
(k 0x85389fed70ef42912e705b42a9c404e27f9ea44a4c1c5ae4486e4994efb)
(k 0x17f3929c1131158becd717244ce703ee6a710eed67f20d7e6b8899fd963a9021c4634e512a33d4102b13f9120ea429273d2ac891173a9e3137394e135879027f2e49329c891123f94ebf7d996d30ab449765397e4e4ab3fde28989cc4ca140551474cd7390a143353fcfd2e5ae23b51404ff658ff39c47531aea720a7a9d45395b4ff9a818c7692bf089318b6238f6475351fc3f4050653ac5f679)))
(b 136
(k 0x10f4b5393bc04b42c06829aa529c841ebaed9687dc063a82a24ff0fb13dde0e6713bd6e518a147d134b50532c932155a971fe77877b9cd7225010ff3da4ced0737f8a6fb29d6e4b4ef5147511f398a22a31f3690a44926ff29d5b170ed3ee029ca0a0b2ed4142c912fb24e5a1defb2b513415feb90fe7ea3e27475225f64994e738550378f9d50124d5acd)
(b 121
(k 0xef1d493105739da809b441662898df5f9020eea334d265091d76ae44c4ea5392627b31476024e9dacd03ac064e47e067f92334cfd4c626f1)
(b 111
(k 0xea793fb3497028a0cf2f10ea378ce6989e8924c23a78b7ca26b9263f815453114599f90217c747d3f512bf)
(b 131
(k 0xa29fe7b07f3c9ae53a3e4e8879e51378926b12e421e795452d7894e839fa779febf)
(k 0x7b2e4bf0533aa8a7f92e4280fca67b284772fcaaad0795ca827897e899ce24c0ed2e298f6550de752149e9427d91f55e26f156be47f92d1b4ff0d77f9ec511d55a8e836a157e3ed131ecff41493214d725ce72fdf27d0509e63a15741d728bbec855f9da498ea1d43edde7fc5d5d05b36ae4cd2029897e3b9daf156a6cb1))))))
(b 134
(b 112
(b 136
(k 0x2c4aafb50c9347d194f4449423e88a23f3d52539464daff1117da7a8ca2650b1c298de98a0e9aa32809fa3d87fa85113ec93a7244c14fd44d62751391d50653936298fa829fa0b1558f73544a94a5ab6a0a6214c89284779e9268988740d4b49d3b1de3e2972d47d0307d534b2b49432712d7ea25f70d)
(b 161
(k 0x4164e588ee0a7313b48947caa4dcb4298fa44a328f84151958a62699e9367501f68b1f4f62283a4a8ca0ac722691a2e8cbfc142fb938574fafb3b505135889faa12993d47d7107f9ea3335204fd44936a5)
(b 181
(k 0x174a1434990f44527455075154a67724c0a70d2aa4a7fa5a9e87a83a24224f6418ee21afb3b4cb51d4315ca6839f488a4e29a629c87f9ecc73b9960539ad84c744a44b482fa69a4c445dcd23cc36727e9022725d1ed031cc0e749658d25594cfa1f7110e63e8d30d204fd1e5422230d49519204fd44a94868415033d3b50d629fa4982ebfc813f49aa4f0d4c5e29b)
(b 191
(k 0xa67550d3d3c4525313a8f12aac43c6965ae029da7a2a7072c5f604f179ec9b1fc5b05519962508ea5332eb70d08f9e5f6248d210d3494d96408aebed1f22255c3525464fd3ea0a4d840c042c50780bec1746f17e022daad12197114f42d87a224aa204692482f2ec041125558901444ba24c3432e2203a690550f4363aa045d8083eee749445755a5394f4e78694d42a5)
(k 0x7d5743aa1e9b52d3f3ec59075198aa77)))))
(b 115
(b 92
(k 0x1f6ed414fd3fd1d2024e9322d4994ecd24063aab13a2e8f2839de4cb24404f27793a9d92d7eb3c19d6a7d9fa0fefb698e73ed1f2e84f62290a3afb0aed2e4e0c73f41e6a7ec04f2a5)
(k 0x809f6792e4993c4df24c17c9d3c9724ca9c1014c902bb3f94e4996a2f8aa5590a6786904b3fbbc8134d3a770ea2a9062e8b2075529766f9932729ccf2d45e0d3529fc2651134c4f779d45d29926176931d47f2ac3abbcb533ceea1))
(b 121
(b 175
(k 0x24ea1034c854a4eb14930ca50b9d030a12964e829267f9db012064450129542a88e2649fe9894ecb)
(k 0x139919dea12e499194a50a598a1a5ac9c0cb4194ed3528a528503083528ae499723f94ed31fd5c4ed4e938933287638849b7d7f44d034ed3f142b555d271fd360d2a71fa931d4b514e49ae47f3b99c9d0a5a38fe5a83aa84b54c6ae628a3a2e738fed33f4ef0cb5096a1f4773f93b2307f699fa8090e62c9ed653))
(k 0xed44bf4d31364650544cff0fb0d6984c4fa9394e0e9909c9e4ba3e8691c4a63386714c5d44a9424e4e93e0e19e891f477779564d90e2e829a845d40c4705d31194a726cfd089769968752ad42ea2677891bed01475193fc4f602499e521679a6b9))))
(b 104
(b 112
(b 106
(b 65
(k 0x435f67d11155e4e899fa86ce5513d48f85ac3ab4aae929fb39898311cd0d1b488da49abd50193a0c7c832e4f0d3f5111f689a9eadaeea8aeaf99ca030f14169a4a45dea4941eb478fcd4fd5d62282bbc14189cd5037ca0aa89fa24b1740cfd4d5ea2bb1f4d53b525178081cc4a690644916b2e8fe428c41251f398d28188d141a67d32d0115489188ea428922833b40551369faff)
(b 71
(k 0x88b9c9ca0667a8b233bc7399f173d4819eb254347d912819eb130162d89abe5113f50d3d5f615d7c9ecb141dcf27)
(k 0x1361e95c372244918c7b07795c7f4d8c6350851845d3e8f62d94e2f0c607449c5e4d9747e449ea1b893bdc49eb63f0dc3d41cf52d881ad63f45d072ba0c0baf9178ae2d96e11f44e72f90b63fc9cef05b40bd4fdab95143d0d3f4ff7b8f53bd278382ea0c810aa309fcb722562145938741fc7e5b9841a43a7f9fa5d3d4f63b)))
(k 0x2f936449547b3bccf06f954cf3c421b3937cd27b0e8be1572533c8945cf12046a45cf97f9d4d70733d99e21af933cbe44a140b1349d5de15d7892e2a9fe731e29b7c817e1a7fce5015159e6d28e369de67814d570d21512639f24349b4a4fd4e4f70610f48547da62e8f24cbe4ff7883bcc23f2ac851b41cdf2369fe429dea39565313987a8aae9ea6f9fe10a7f8eb417c93cf67d))
(b 120
(k 0x127809d49b3b4d731c4e4d263bbc3c8da3a9327698e1e57646834932a0aa24dac29ab5cbb31ddf1d0aeb1dbe7f880e345dbfcd33abe43ca727a8ba404933fc7529da61d4ef29280b4ced0f176a3e9eaba92aa27383fc9d4f4ed1f809e642a5)
(b 115
(k 0xef16ea090a3ab3cd33c404b86a24a70fc7b3c831a256e2d8a67e8ba0ea9106789a249704918c5b19476539274350124e91a1e8fbeca67f6996aa5)
(b 121
(k 0x435968524c0fa42a050d65c9440499204cf41d966d2d448e069c9fe7e9a633bc46f833a15072047d24d965aa5c7783f39c530bd1f04980a4c8b8cea76981da46839e4819ea2265719ca67ba0ed36596aa5)
(k 0xea44bbd5d1b4ff32c4294a4b9224d9de7c83dbe45f224970ae3c8be428c6298aa488b64b8c2a5638da04f3a9127b08535e428f9fe86a5c739f6a2a023b4e724d1f1b6428683ac7c7b224a724dff171017f8ea539ae4486b8e47d24ce75447b091388ca3690b0122642a567adcab)))))
(b 140
(b 106
(b 92
(k 0x2050f2f8ce2d8e2ab11f5695692a32ef0fb629ce3ed6278a3e4449ca3f0d4f4f53c4ff56c4cb7)
(b 107
(k 0x1eabb1077aa3e934ed0f45c26e029dc84ef24677beccb)
(b 119
(k 0x73a7428a93a149b196423e8bec53c4ad071819fe8fa4283a4c7fa4e4ba2efb)
(k 0x11307d47d351fc6242ab5213f4bf1e46d2e444d6b434290d4851d46d569765f97212347d5afb484cbae94c569f673a3e5d84d5ce78ab4b92ed1f89c0c1f4bb899f65c96255bd4202935d8202495585d8a8f9723a962314b92c4ef7d93a65242808898e2bb4990a7d834c9c0fcfe428ae45cf72daecfb14d8a3fcf1069458fe3d9024d4dafb24d5a9b))))
(k 0x21aff44c205760bac526df253912b92ac194893fd565c94e2422c86a831c477224a73fde21de16aac8329cf94e9221130d3fca73e84364e8926cbb42afc7f96e122ef20d311ccf91dcb721d0a5393605f206627fa6c4b6627fbbc3ed4e3b887419fe0ff0d49536f93a894a3e2fd1f89926ff4153149452d3b62a2ea7a4e225295ace747e270d0fb43df21368352d2755d4547d31899fef132cfaad))
(b 92
(b 131
(k 0x3ac06426f8ca789dab9294cb226328a3868fa42819546ab8e8146538ea342c63a6d1e23ca14871f64220ed72c48524d1f2e4a79694abf)
(b 119
(k 0x2031d909bec720e7f9361173d9a5071aeff5694a47d174158eef32c5061a5ca6a7e88fa953b45d1d7f9962bb0157d1f0aa1ec491c4ff17ceab932c7d0b1318f6519265aa9642cf)
(k 0x1211215f825ae4b5839075685b0ad0ecf0bf2e517968bf2e6420d2b90ed3e9fe52afcce428319a4c72b4fb2147fa9562ef05b5281956a52c845a9de52bec9344c850ba77815e5a53839ee3caad7e24232c744758e3c8bb073fc1db0f415ae1f6ed63bbd720aac70df899fe7d33c7b029c4cb6188d23d8434a637559d4f707f29a955a9b)))
(b 86
(k 0x184799094ea52d4c72449926cdf314ab1be5a9925283694b213154ebf10a7794a6781ee22a0a8e94bfcc71b52d40ced35cf11fe289e2368533146d0ea7b31e26df4dab417d5a6585290a8293b112654124c4ed9ecb3c5fe1964eb1c47c414621489261678f234a95293c642b7)
(b 152
(k 0xf120c7145c6d0711962690926b935ccb1de5c93a5698e4390a6592264a9c2ad1a63832bbc995c902488ea0db13113ab8d23d9d4f73fd5a42a6c2ec90a3a916397224677bec8556992b7)
(k 0x3ca9d21404c52acb51213c91d295deac9769e9920b7a8bed2167a26b90339367952932489566493a42a26bf1073246d1e4755c9565a95a6284f58b0d2fcb92d4bb1e491215365932c13d3eed68bc853547c795b8690794852651a94755c91a4c9960fb3ca94d7214f144ccb5f9c43bc24285528b27c996b71dc830d4b163992488ca032aee0ea72dc9b0935b8ca64a95724f48b98e2aa6cff29d5af5)))))))),
(b 124
(b 175
(b 132
(b 103
(k 0x2628744d411ec648244e28d1f4872254e4d95256c5c1c4a155844c754e72848974bb0912e912096a12448b116d924c7336a9db6569372508d149362e92296850c95212a5b67fae4ac90e3d94221ca13662ea485a8da50d3c61245231bc511ec9d26c21e2d21d5664a264abd)
(b 93
(k 0x184754991e27aa49126c9d3acdd21cad0712e5b648871368ca5e9521b66d3d47d194d926d0e44a9cb5)
(b 78
(b 107
(k 0x3eae4e53bc912ac44b6c36d7248c4cad07199d1a4e9222e92511572a2e6ca46564d998a347f1f5b656aec2f4dd80a5a92a1a3c95645e26524912847314f92a4648e2e6ca1a6b1e5b656832b94bd44c928c244a2e86a0249501509b2db27a4c11adb194e26ca1a36cd94f50d2b62e87)
(k 0x1927143449952a13bc811f48d224bd2449d2ecad2d48709e448824393a1ecdb4950d4896a548670e6278767b2d50d5095aab))
(k 0xc91d5464393abb2b4dd2f450a2e121929f4ef1c465284f687a8243875284445494690e3aa6adb718431d4ef0f643d645d285121c6932849b2246f13f80a5ea7a264d8928ec4f649ec875eaac5146590a624951340d173bc8796889869ca494b90fc878e8b4b8c71284890e65c912339c61fa2e489f4876d821d56e31757aa7))))
(b 146
(b 172
(b 180
(k 0x37a948729cb10f2489428b91254a7ce3266ac82a662e349c89ae8ea8b838e92bd1d5195668a296a9da42856253a6ea2850aad7b5992aca81)
(k 0x1458ca92e356424d42479ba4f5314cd4e649526d0da52a7c29e4a9f9924f94a99827a24a725693a4299b8c13eaa5093e45c96b30b11e1277753d4e4d952718a938cab3249f4cc3687699a9d3f39a620818ca9c6f324e3244538ba5ea7e8f170a5478a4aa519244af64936508999126d20c912cc8f22ca958840c95172944955d81aa290a66988aea673da49b54f23))
(b 147
(b 103
(k 0x90c4c0a2a9cba61246327a89ba266188a94898aac4d4b51e32289eb1705d8ca42449227aae40c2af4794a3e91214b1920489089a7a8eb9222a3a454e0be612057b25)
(b 93
(k 0x5385a892a47b17ca11445096657953170ad9265f5397a58c9410ebd44c8f43d2529cc250922a5)
(b 88
(k 0x5269e8f3d4c254992932ecb11d43956243a849107545cb94966aa391788a8cbd29e91a66398ad92189cd53142c465132344453d26ad9765cdec9e29e9321c17d262250e4fa984f646a1a8f1944606495312f29aa8e284879e97b194462ea7)
(k 0x9aa3d1d435510a794658ae64af524a48c84874c44952214e9ac950d45531528f55494349089ac48f515423797a5d90e2cf131cc3f12c2ef03d0a2e29f37496a639922931335091a918fa92aec0c66a91a1d4f19))))
(b 122
(b 103
(k 0x21c4d50b51c7f308e66c93788a947b13d89a6e88c5c186b29a81b543591cc7126a6124632989ea0892ad1c918887122481245b325)
(k 0x9fa8c4f444811252950e40a225d936e31312ec8b529364848b17cbb1ec4f5195ec90a124e321d522438e313ca145c9126c6d1ec24c866c8f617536a38df2540aac989262627121c4c50e499b2e34092210290d24a1365174744087913d2622f3143c6424ce230849c65314088724db250c94daa7))
(b 177
(k 0x232ab0af40a32509b28708755a7c8b0565c68155952509225c9b245892952812e4a522d924fa4c898ea4951308925ab719564910ecda2e44f1d48ba4a8986189e6cd4cea6d03f92a268b4989345c1031956512489b4a51028b4fd0e0add3e6b1948487565113642266d2468e88a6a6cc953ea7)
(b 107
(k 0x97c9517224284912264a8b91145d471e54a175729f1d4246b27194a49572a7a2e9a8308e3254d5515e5317285a55972d1ca497299a2613d7321d5b5269f358c892a44931f489112499d44d5128ba1cbb6c9b423289ada229895351d61395112d3319b84d67ab98984863ab94d4e3446922b3314fd4f57d491618c827ded534ceb29f9b34745e4a81)
(k 0x1b28955a2e8f26c911533264ab12e4a116251956aca6290a2e439926c9b4a522c9f))))))
(b 104
k0
(b 144
(k 0x8bc2c13f25648b6529c6439368a96a02da1d130b1311d4db152f54f21027d125497b0b2951526d9256c4c5d9c60ea894c4bd244a51125d94b1d40d4e4d9664fa262426d4acaca26a5a2e8b38c244895393a29d5289c549f08e9b5525385383e2f9b46f21c3f5293a5986d4faf5929311224d315653d4747b2748744e2a56844a4a89a4c872444ce268b87e7b5e91507144e8e8b8f605516c9512bd21d3eab)
(k 0x14e6d1123493a518f64588916c912f53f2106f2054e519765486f458a71947d1c5210b6892f5112a53f130712e54e5189ebf5015493a0e6a7274a3409662958721c511d491458529c4892a53e93)))))
(b 146
(b 147
(b 103
(k 0x8dbc51944429e7688906449694854578a9b1307b5494a36a26449228ca4b0f29f0b0e25792247836a4c5d23d4e14a71509120c288ce4a743d5317)
(k 0x1ea352342c50a72a92ccaf5240812fabc22e813fa4e47992458dea4aa5265acac479263d9168891214953a347b285274ac90c65e20379c55252da51928490a8a9ca9e2f1314208153a34898995e5492271ac4284da5794654966538a7464812bcb3036a9c7a43a862ebb))
(b 155
(k 0x4450326264a331721c4789e22eab42d0e9fcac51e2a55a069590e93ac4223372ae2a23c878d86b9384e54e6d28caf2a41b62a518c2a14662ebb)
(b 131
(k 0x88d7d472d238a3323098c45e28aa9a29647130c64fa570b24299a0685c9c0a38ca4e6e52a9e9595e559233c54f4ad19245621449109b9c6b248a8c794fc3c11ea74acd63d90e57847a9d152bc875d95614e549e579030cc54e3f97a49ce5194f93950c4f8da8c902bb2449e89f0bb368f6615cd239c90e48891d55458cc4d4717)
(k 0xa793eac90e8c81ee7e8724c91466561546d245475dd19246445e243a66812a5630f))))
(b 115
k0
(b 131
(b 181
(k 0x1531528c28ca917c6d21e720f6a348d2317040d65463cbc4235464f9e28aae4ac84e67aa7244242514f97660abd0d8b8652a4a704f9dcaa48abd72598892ccaf2ec1dd1a3daa4b9464548aa87a8a9f788a7304871ecbb135a791691a7295a2293103389528791241a7d4add)
(k 0xa50ca5e9392e4415493a45d0b464e31ec7748dba3ace345cab2449b274b9294b321e569310b5c9e252a4e196a92f4a54854f3052b2ae1e122bd374af4aca912351572579225e983432962e9f054a4c77244a58b8b90134ea388ca9151973173ad96bb))
(k 0xe349d3721e9f1eca12b47590e15295a1e8595a937193e5cb9475a668b95a548f65c9bb1322e3a97a4ea4e5595a5c84c4ca4da340eae58da2e93922ac9fea10918da2e4d93a51af5c6bb)))))
(b 175
(b 132
(b 88
(k 0xeb508ea4e93e5a96664972a4cf43aeb222aeb525037299224aeb4893e017d6a97559c4a314c7b334b926a93a2ea481c556bdcc5174ae228da06e3b6a54143115596a04155c45034b9223f93a4f81968a715387aacd92bd091c0ed2ac93e8289297b694cc29731496da82a2e81a6e9fa4ea2b8e22db)
(k 0x75a74ad28475324bd08556cc453966428ea0db53a4c7525d4240cff1d4b526d49569b429d3a0ea9350a625ca7c55522819267599230a4a5b49155428ccac94949f8484d5d7432d5114941c63db4cc4494eba9a7e48a2f555681c6db092e428eeb84a22389b75528e82a6a88d0c28709819ba8885cdb46164a4c308719b74938cc51a21cad24451cde499ca6d81c56b492b662e3324ea95))
(b 146
(k 0x3fa5419d024e9ba4f94a12353c0c9f033a9cab40c457aa10617194a38d6554a4a8b83fa04e3036a9646a781871bf4a12c49524d25093a58fe93a669fa04bd88accc9)
(k 0x23495294930de15e8190a4a52a4e91a560a946a7c8149ae45a9052348514a428fd5ea7a815993e4f495414e325c3492a9329d72558e340c8f444a52ac9f040dd606a702056a41a5a224f9110aa52ad64e28f1348d2549e06b150849e0ae344c44dd69196a8892782ac44d6065a8222e3a5d4d173ac2c697034aaad5acd)))
(b 183
(b 132
(b 131
(k 0x12238a8cb3109868ea9d2e414d47ad7094a93a166b92756929c614e491a1a345980fa549d51a724897a81)
(k 0x779bc454f25ca71270312a50a7c3fcee4a94e4ba4456902b7853a44ab28e8e998a6de4b709dab4b753d0e061b693515550db4a9673188b8c4a89d27c91122509464e9d4348ea5687a86902951424194e4f92a859d8469dcb30ea40a849f252a2a6e93a7671a5622dd286cbabea7ade9f836acc4fa84b929a88a6a42a55ba12b3124d1313171903432e54eeb))
(k 0x29c36d035ea765b94a7589dbf59a4ba849f374a93241fa81649aa2269559412b21409455286d2547749b25bab927e5b92e222fd0fd88a528190edb3adc648849a059210688b6d3124c24d92a528485244152a31fdb624d924b90e816eacc44e22539064395681853bac972ad1166952ad))
(b 159
(k 0x1669344c2cca344d02206a35094a5c8932e414d3f93a06a1485314a8ab40c16a63828fe5583b20459093a9a54b358a072729c127adac656519571356b34286a74a8678a96e04e953744aa6256a1d432dc5090243871a1d2b3f12a9f40e4e102a7454ad376264944a8daa199a15b5b3da1c4eb24b90f6dd08155a8e6ea8612aad274a149b8e56cb)
(b 155
(b 173
(k 0x13b2069e72922ab32d43095456868c9b688a52126b736d3f2b4cd95d1c2851e5e90a1029ea9c9351d9a5b9922049f9fab36d849515a1a9ca30b72b515a3a4d9737)
(k 0xb3284912f4a52e44fe9f3b2a453e8e4793129d5b23d7f294b721d0d1bd43a9a6e21cb71be7e1b7111d4dd244a995a5453aa69fa564b888d1d372a53b478ad05aa54a7a9b2caf2a556811475e94e6e96a5495a51c12b3155a86b54dd116597277))
(k 0x126b928624cb750c67093218ea46a8e6ecb04097295275966f95e5e95259827d46cb24c911d4a92bcdb3f4bd93c4ca5081648c66f8ee172a532c9137c632b4a71dcde172c92cc631e2779b8649beb916231a7ea792b52a1278ace4e05732db6a1324df244a904ad0c9b469522bd0250962194c952ae53edd))))))⟩,
⟨(b 166
(b 127
(b 212
(k 0x5de5f1f49cb326c6f4c4a541d0f0b188a1e7fa5e96a524ed2f2dd7749cd58fbec0df5b3dcb193a1e98a762bb274ee3e52c14398d63786b1bc737a92f1bd314d8358cd2b3b898c6d2946454e62b9ab7274bca6ab)
(b 164
(k 0x25f1147c7b2c4ff2ad1b094a5d0639a3e96c4c1067b46ece4a52349d62575418fa7531)
(b 140
(k 0xfb2c47f25c854bcab089cedf68fa36878b5c34b147e4e5312f13a263aa6c93a3289a36879274ecff4b51b43e1a58a3e77)
(k 0xab11faba1e0a6fb2661a58a0f41043d163abecb234b0331034d9c21b4b7d96682129b3bee0214b0c905694d50f88bfc0d29b89a3e23efb809328684bdce8dc34fd0a70f98b7c576ce52a3e98a1a414e743d13274fd2987e9f68789d3628b6b2150746d1f5b85751f88d150d4b416e7b20df62690b410fb96cc482b3))))
(b 99
(b 212
(k 0x97c451b43d0756440e528d8a5a7cb78f96d2954f5751f93a848fa228ca5298c140a72726cde3b8ea1f8e6ab0b6d055d9392b878b14be3e26aa547d674a622fb)
(b 191
(k 0xf513173a8e80a527a92f7dd3c40531a2a92baacaa6bc511083979f682a026fa3ea39114c48281d7411f96c4d1920a22878a69346934d753a9133ed2f819fb412229496a359a698a8e598b4a83354c54d6f941445f76b)
(k 0x89d145056721e5e59a0283bfc2269d94a8a9a8b3d15358fbd5310a0c365e958df899fa98a332d1134396e559fb1b2528f86f1cc9f2ad3a1fd1f43897d04d314dcf031019aa5a37d2b2ad2da0a3298c3c4b5358987b8fa0611fa0ca501435114ea6211152cbd2b44d2973854a63354461efb)))
(b 162
(k 0xb3a2729113879f694a32baaba0334fc3c6f2c65b4143421e37311438fa3654c0444e6a96a621645155acc49e2653a0214981cd5272970d4053e98829c3d1b4ad2d293274c556d3)
(b 141
(k 0x444b1285032ac818a926ca77d90e58a1ed325220e9b40c411f687a3e89a0659a089f9889f43ea269cb444d055895644c8716d0351d3b545674bca794896c4d2329df6f5)
(b 120
(k 0x1fe136932dcb23bd051941482cc47d96e3ba0b012c42c5f63f8ee4d81746d9abec9b41423e5b4983fcd5317d9cd3ed32462daa6a83077da369d9292c6260e7435a52d4c60af5)
(b 106
(b 111
(k 0x222b112b80bfc0a6fb37926398d64190e73b4c93a26f5)
(k 0x9354beca11a40fe5350a0a8995220b0134c5b1a52f3d5139387f15d88a0298aa253016cff5d69a83272cc1b5063f834e4f5d2d862a924689a4ef57dac40dafb1a4a13d90e4996a023aa36b7d942499eca70dc8739831bec7b3f4e721cb324c5d3fadc1262223efb52c9349d0580a6220a7f94301a8a2640d13127509fc9105b938e64d9522d6e743cfefb6983ee3f5d44dea9f))
(k 0x3f9f65913c5b214770dc5517c690734990e939ce0e61916d0d7da760e73b21d278fadc8308fa8559399361a519536261ccb77d90e9f)))))))
(b 181
(b 103
(b 196
(k 0x14d515115a505434fb3c414abd3eccd1d58588a1ea69e21ceabc9e1ad322278a1b2d0a3e050d9a9e2df25a1194a2aefba698af5)
(k 0x2466a8f94b11415291071bdea69ad63da226587ac1d263d4ff4b505444df32c91a1848d0c14d2243d5e3e1aa69245621fe81cd5274149dbd5413f54b49053738df4b545408f6174ab498739a5621ce9aa069db4c893c54b19127a4a9ab4a52a08a5bec45e4e91d248fd04b4ca50f6991f6f889264d35065b0d))
(b 115
(k 0x1bf0d1163f9bf1124488966559aa4894c245a62a90e349dc14588bed4a6aaa45363286888aac913f4a5122ff2ce6a948692acb32465a8910562a8a6ba52a698e2453b37d1f989493545b96bd4354c52cca5889114b56b4899a7882da94d554898a1b354b4f16f8b3295472443fa0a98a8278b54878f855b34df3d52d3c478acc911529a9be86dad0727)
(b 111
(k 0x7a93174175110f5266f9125f244750de0b89e498863992e2da6c2e8de7721c46c0b89ec5224772e90a40c2932cf51dc85224de438ff40d874b4f52950f16b0590b271fa0c6f85254a83434df62a5a7da066b92740cdf2229da5a9fb1449ed6fb14381a8a98d1cde53)
(b 97
k0
(b 99
(b 55
(k 0x46dbe88b029b4b4fb47c3a8b2ab9fa45d6b88d2c445f687aaea90b3446ce43c0c50692989314b52914b41b391f439be7ebd429491a49315490d6fa3e81a5a3152f45ce751e2214b494c48740d1f3f5ea53d17504f15ad6727)
(k 0x20d430752e9230737d1f1fc489ce969f62c9be8f94c489be73a068fa1c0ee2b3984da0e5d024b32950605d59a0ca6c52a42a527659363b90a10439964892928ca628690e7ea44a66f07a8ef9f628fec3a1e18f9aa5b4b4c4f547df621adf56d3147cf505d62a0ca91ea6fdac20cd28894a86b3486a62529d64e7b))
(k 0x209ea0586e449bc4f086c9d225290d4497c2cc9e5294c47cf67710d7d813c1623a6a5d1eca520413c1645a1e3f8fd060d25d4899a262fd4ed2d43d190ee39a8697c35be06e48bec4d1dc6d22c9d1fca51a4ea9b))))))
(b 141
(b 178
(k 0x8347c9124e81ab67883da5cab27df6cd055ca6224fa7e8fa1e126ab4be0612f22c445b27d1f09f3dced0f7db4c6056588814e5f9793e692cc3dd434bcb23a87aab949054a5414be3e98871d05114c54b1ed2f4edf72d)
(b 172
(k 0x2774b13b4f894a475d5462215d4bb8e3efb13b829f649c3c5744194a2291c0c3f91f3ed054c503244854b841d0d315588f9d491588589fcfb47c26a7b7d95682a953f270ab38c9f8ba1e26ee307bb394a4f89f58c9e2281827d427dc9d031f649b8e3f45)
(b 180
(k 0x4b9a48727cb1214b6a3e52a8afb0ab3168e24ea2d9e5252d278f81a52e3f94f6724c0dd3e3588e29814d43274b94ea57dd24559515b4fb505295949f7aaea20eab25c8b414fb9682a563672948727e8ad71279794582a5a25b4752ce314d5611682afad317d71a5e3d93f4512e54a972d0a9498f64fd75f731)
(k 0x55d2d48c535354ee9213e9dd255798a060b3cd64efb2ad474ad1704bd9d03a493e54ca60ef543c0a9d264efb83a56131718f6fb8bbf4b0aa263863bd65252ab259a3ea6a8a0b18facd171a491a52a19ae97a7eada7695bd6926992b45d0f5954d49cbd5f45462f3b0ea4faae419532d24eaba96a285893e3daa6a229c7e6305))))
(b 161
(b 184
(k 0x4b9518f962a0a632f12d8baad592954526294c1429552a8956438f65b8a8c5dfecb)
(b 180
(k 0x6fcd4a53345099aa1d152d1f625e93d752e2a253d9c9f2ac9715d3dc7e2e163456691751d052ac0bb514b94ecb16b285271068a7f96626ea24ed234bebafb52d24606da668becbcab6f87daf4cd32c1a6cd7d996a5a2a0a1673dbee5a162ab2dd4b32c45a963b90a55822acd96970b125df62095659a96bb31)
(k 0x15193a8f3525f291be6ba369384bd5798a82fb514ab8bbf51f11b4be823ed2f59ccb8b8a5c5cd78fa46ff2a263a8a3d52f32c7ac8cb141cb3a4ab294845ea37d55d4510f669527aa4f6d1ce66a8e3d92e5ccb66305)))
(b 191
(b 111
(b 178
(k 0x41ca4b50b4d0d318086f5cdf60a6b522265a0c9b21d3badb3425e524ca229883ab9cfb71844b9cb36299b2d07390f112c9f61f66f39d22276fb39d3ed3073cbd4f4ba6a2b66f1fcb566a762b72f5ad4315b418d6b1628fb8b9e2df)
(b 196
(k 0x39c294e3ad9ac7710c9b0fda48a66f9ce968e345cf74bc8537c3f6b6a39ee535acde43854ebaa2c452d4650558a0c16c5f45d0f4143a0785f4d90e3b89a9fd511d5494b4df3eca69f13e25a829758aae90e03f34a0c6b41477589e2b5)
(b 184
(k 0xe373974d3244b50d396a04df3c420ca64896a3aa9451602a8a82889a65b5beb1)
(k 0x107414b694a8bc452914196a3681871db5350b1b6d7475504cd28aae8a1d16a2b2a8e58a94d788d24f100676d2ed9d8a0a2d24bb673793e4391a3a8a657427c6f144871a46bb6903453c5411d6864447198aa083bad48366db4f11d5620d63f04fb4e6a0e6c51bc5f1ac91a29744f82ec454114549418eab10860da6ea78489bc6b2d475ad84f9065ad1541a194d4b01))))
(b 106
(b 174
(k 0x11116ab2a764fad76980d14446d266a3e7acc450d455f5654ed1f8080da7c631ecb144489316326b8aba7cb518c7b2c51f98abb51)
(b 132
(k 0xba458de1b8d6238bec510745e028c9e28194934d5d8684d5225d0fc491ec612a47588a5c2e8762ae3b17d07434e62023b3c519434f517cb617cf615d50e9298ad71141cf1049989422228bd0d5b5ae8a7a8eb0116b69c645d5a6c6aba7dc34a69f)
(k 0x970a4a5d0d889ea7e80bf4524a5cb70feacad4514763f8249fca62fa7e02a1013f172c693357a8a4c8c63575a4abab5a763356335516028f9415456934d3116756ce380858d4d5b9884fc5ce356c7fa4d145b53550551808589a73b3f551a489f1056998d76227896944413f694ee9298b4cb386bed19)))
(k 0x22efb3f42c6da9a99697942a0837b2ebb111fa06f65d75451752d88a1e06da89751f82cc4f1014bc6ca52f5d88a3e7d92f96826cb55d48843b2d2d418874b56a215173142767b9aa9297bedbf0d)))
(b 196
(b 111
(k 0x4452d2931b2c50743c0b2736290e378298ba6f21d223b86b1749b1cd1b43c8717c248e6533acec4edf69fa5a8c853878aeb8cdf3d52d3c51943c77188719248501386d8a53398fb46d074153b43445cdf2d4650f2e92d574fb43c7715b8da769fa8e95a1e96b8e228307312d2e8ea7da6d8a1630f4fcb346c418d639cb5c65b9ea438eeb520e878aec3d173eca6529ea9f)
(k 0xb242cbcf13f443a0e7ea1a9343c15d87b14871bcb75b50d17e22cb3d43d4b78b839b8c9b4d52d4ee2216f3b20cb538e1afb047d6e6d43d8a8b9455a50d719ea548e32a5512d54b05))
(k 0x2ae2eff0e37d88b174b1628be5290e45cb155c4438e3e4395647c5d544b1628b13154b050b1a59360de9b225568190e1f72d47d4110eb54a56f0d))))))),
(b 106
(b 112
(b 116
(k 0xa908894cb51b506c524c938be62838c7e29b144c5526324cf53bd6a7f1ec2ca1c16b27628de3da9671a067a87318c7f1ec368c6470fe368de531ad522f86294ca94c47b17d0338c1746d3d4455446b12459628f643c9d0697)
(b 130
(k 0x25ca68307f2e8de439d62f8b23d8a8974591853e27e2677c540bac54b90e47d254653e039c4506c51645f1ec7f061a68fe928de2f8a8964da9f939def5)
(b 172
(b 191
(b 81
(k 0xb6a93815a45266a92ab2b4b4d4114936a0a92bd49a90e16c87b6a1ea08a1a0d1f3ad11bea4a86c5412622418b254a8227cd350a0a156592d414d569f3ac8702494ed250a0d9b5d0f63798a9b9ba5a9264386294ce71bc874191f314874edc6062148921e97406d064f8ea4394d5745)
(k 0x309fc5f0a61f8f69726e418fe9f06f9f9422f8d23faac1825b5596a4f8fe4b817c36972987f3da04a4ad2165a4db58d2927590e88d65258a8b54c54906166a92106452aed311ae8b522ce724c7b1d41f88e2f8b63da7c2aca65aa1e8a49))
(k 0x8324b8c9f5144109f14a2220c54eb1d4ff))
(b 88
(k 0x14729c6531a2c9c5164e92a620ab359c72740c5388a1ad30abb3a2243a4a879de111b4a0cb53ae63151259aa268aabaa2889d253b5157946444e93251ee8ef5)
(k 0x5d13e7a98a8a9560b63f419822390f13055b4e2283a62828c2464a1abb1141cc545487c682620b315444f9562c9063588e43c4493271455463269af26ba1a07ea9454c1174539882234593c651543454a2282ad2415118a9ff3124c3c2a29f314870299cc7f20d3e629247b8c84fa2a4395649604f134e62869fef7)))))
(b 120
(b 127
(k 0x103155557913b3be0a93a0f4944cd3242226fb92a6a8aa0ea8bd4e13fc73a766391a8393e699eaa7a2a25c8b3ec5f1bc931f69f24291a82aaa927aa0e4f0110f8a9ea77a3aa89c61ee41d448fbd41645f14eca41a472193c6421f278c96692a761529724c8b3ae0e0ec8b17c5325d1a1cc970ca59aa211dfeb53adce0a8926cb2720c7348d3f31)
(k 0x8ab2440e4a8ea5ca70be378921eb6934d03191278c87bd462a8e93b46535545557a9fe9f1a61feb50fb8fa5c6749cc93ad0f17c87a7e620e7034746f38c4860671a06320fb40dfe71c7448526c913569a4a13f6590a3a8ca832780b9c9d9ba22b013d44563313052602fb4649617cdf274b881c64475ea8aa92a0a4a4b4047a9bd4e00dc64a7275751321e90a028ec548ca4a0e45d1663aa8bd53ec7))
(b 184
(b 130
(k 0x939bceb1d648a06a738c48a0608137c454f5948340d1f93a5c8aa3a7a8b59fe4e9f0fe242b9b141b164258da39a7d2b023d6ed6a888233a1e4eb5)
(k 0x1472d4ab64a4ef72220432b29c14cc22a8b29f1ed7a8e87f2ac9f5aa0449d3e24e8793eb514588a02ab248be378b538d032a4e60fe4f95643ad44396a49d3e3d84f8bf2740d2ebd40b9c224538893e759ee1648314d131d49f3ace61127ac74ef454102971fc753dca64991635866c752b22c75434f733c9d6a47449e1e5590698924913bd1310f939518e822a9d227784992f27309cd52c5))
(b 104
(k 0x9f0672ac971fe4eb51ec2ce1a6988ebed0d8883fad48727cab03fb8d6a5585593e6705c5f09c931ec8793da602e713e488f6418ce3c91623a814552140414d022ea0235c9d2e20a3383f81a1a24e431fc6188a5d66c7)
(b 96
(k 0x37b5c1ce3a12c5263a809cd2ec51ec49d5260837c4403f358ae565249673b14ca4393e444c13d49f39c3d409eeab31cb4825ca721414e70de73c45154750140a1e41497092c9e0b11639eebd03b25dce39d56648e74394e0fe652a43f08e732058a2053e5a5112aa329de4fc858eb5)
(b 88
(b 208
(k 0x248c2829c29716c79010c7a228c311067228d2831652e3dacc27d82348be328b22290e44527195153d58aab097638ce558c66487f04590a2a671214b8e6533d58a2d893acac74381da3b213d45b4c53eb5)
(k 0xc27f21c1553864f1140d2eb33acc929cc5095b848d889d664a067a93eab22a808aa9c24f876427591d4052b41dea98ad424a709cf114b8f21ce1f66718c5f186222ca5d666494e1112291ac51f69f010e4ec12f622e75590541c41dc263aaa82a77210c74ba0a709ce46c449f827d9a671fc3f21c8d93a068a9ea64c0420321415ce83a2a75cc56b69))
(k 0x4043160264ad4f53bd13384bd22624e9721c7f10eb51bcef7aa8a8698a80b1c3d46940dc2828c93160e80a1a2295d4053538d254144952e43bd5034358eb3)))))))
(b 116
(b 112
(b 196
(k 0x91a2e75d741c66f4196e4990f1110ef1093c451f4a6ba78a1a7f9d65b843d8aa2c0439cbaff21d253c50d5a862ced534100928388b8cb73aca9ae86294e1a02980d75e24ba34495565451f20ceb524a9368b49b48d495c705)
(b 178
(k 0x4ed0349ca92dc11b272dd03a481ed1b80cee820f69743cc594d743bd6388925564c534d294164f51)
(b 190
(k 0x40d3b037aae0689a3687d75410378f60289d155107b2355904ed070545ebb6980841b84d3514811740f789488dd47c6f175064996b5d18a2ba832e96a17d26358f6106ab22c973ac81184e337da623270913f916439561f68f8df13419267596a2451f2d48124d4308370d264ef5)
(b 172
(k 0x1ee3eb707b5b956c52865b90e0fe3790e738f8bee3129b398ebe9a65051f22cb52ac8121c9329e8ba824090e49a3e3d50547d4171db68a78820cd2c521cb6a04ab1434b8fe1ccab17c38f16a1a0d8a359113d9741536b20d3b24503b38978f89dd16866f05a975c63da4ebb27)
(k 0xc74d50305ac9e52b0825e2663bd4e347e9270c14f13fc3fa823d420d0f271bd2e1076d3d58abc821deac69571716d7a956c55e4e30f61565d3d58a40926438533bd1f1bc1ce81418de46a3f274b94749d6724c8771d769225cb738c55a06719bc9311f4388fb8cc5379e23d8e349c9dc311)))))
(b 130
(b 99
(b 191
(b 79
(k 0x4b2e45f18410e5317d02808d3112d294a1a82aa20ca81114391ac28f5725a06a197e429115b86a22df)
(k 0x4441b61a94a346128491111208ce5c85310439489550831ca930d6f9ec52522109be8094915da494311414f537cba2cb018f8a4d74b50846115b32b7e1a8710347deaa2a929a83ee92e11f71f2d64207edd56c5f053258d2328c22fa141bb67a4ac207f5d314df4847baac8c49496738f62fbee2226a9fb7d294861a81))
(k 0x253030f483085492851115d88a52a48fb39d2981a0417602909028182fc0ce337a44aaa1a7da2e56e1e8d89fbed572de06df0913ee2202fc5c7f314fb88a047b0e6421117da5233a04871f71f40dea3ed1d40c4fe4aaa90ef51119fc35bf13))
(k 0x9097d2937c7f05f8192246896398404b288a847da1a88a44f6b7088c5cf660a1c812d4c5))
(k 0x2096e7f9ea5a92624e9da235d3d4ff348c3011062625d20c8b18d225a8c2498d2e137c024aa622298db313c40e6530a906338da07265224378e687a625355c35be809c690a348991a3da0e738909cc7b9387b07b9092c5919c8e1cf1d43c4b086ad4df0ec9c87a4b132980fdcf2714cef1ec4364e7ac4d0608890d292250648974eb1bc6b3d4df042349014348a8399d5681)))
(b 111
(b 112
(b 196
(k 0xb53c4889d61e9ee454131dc534fa760e22e84d6a3a9cc1d64fafaf78aa22aea1a7f9654eceb0bb113fc75879240bb3bb493e759221541d77d0a49f246d25d0c5759c62a3a87720cb5256eb4ec9a83a904558892b9d8e20bb27759ccae9d64f9259a7fc0417d064f841926759749f3045b2462a81)
(b 172
(k 0x3ab8cb525cf12442238b2458aad90e73d9c38d032c8e34193e1c6668ed6a75a4cb4a4abea223492208320974592046934c91ae9e2223251d50516b94a7688a2e66db68b430a4db59a50a2b0d)
(k 0x3685c41515a19e28cc9ce30a18931192a330f3bd0d062ad65278bdc49d3e1749f1d4e3334d724d0d39837c0d2e494ff3bd3b4356d159386866ba1b27059379af45889229d20a147b4c9d4543e2220a3271a5228f4935ce13bd2944d198a895b14939a62ed1cc17aa1a81)))
(b 127
(b 88
(k 0x10f111499be868de489071327cb51d467222444df5264a46a0a948106cb11484757084fc54911e2b684f494a60234e322461b270964fa76a49e2138ce75882c948d386428690f6f8b5ad4eb43c38a7cdf4662b3127670a1a88846c454927e2a7aa322628d4645765e9f9328cc34f5455bf1d)
(b 152
(k 0x29c74e7191a4498eea18ca7b91910d8c8f27d8d2379cc658ea642624924d0d8785326273a86879cc7124c653de3a8d)
(k 0x299d43ed0d398ee298de990b580a22692aa2aa26223513d63a778fa04b3bc3cf7988e1041c9673299d49322221aa93ace65aa64831905d8881cd3f11708de4444762a87a34653fce11d66213f310a1a7d2b399265d39c6f1275659a7a9267f9a40cb491a6628ea36027106b9a4e12d475434ca8ca224f85d4e9ee91)))
(k 0x7112e112c17d82e86a04cd24c730914b82d52e814f9e23793246926d7)))
(b 131
(k 0x44a747329c81262668814c62a7fae41c43ea84893c4615b94e6095248902d7)
(b 161
(k 0x889a53a5c88cc3c9101a61f1935d2e5393273549020969925c831dc815ab143d52e12fb18de2f906974e94e4384baba43cc42452e5390f0d87ab4122b945c6f53982568485078ca4541435153d51f0f67db7c4c9192b42e8de911a4df4362f115b8488fe3dadcb937c8321a56ad58ac7)
(k 0x205193151d485315ca7c1ed198a89729d1917c7b28d7aa2a226fb1d0d2a4d73048726266a327a84561f314a4d3444494834bbd5020be731b47b22c7f21d3a1058ead))))))⟩⟩⟩,
⟨⟨⟨(b 181
(b 147
(b 103
(b 120
(k 0x242db3bd5925cf1294cb3940e5b5a0c898ca53031556595ab0a4240962768a7b6c9b37c914494b0905166a9195542aca12246554d50966890a347729d764a850e07354fcbf4f55d4e5ca0ee4ad1c9325c8f1da4997e1945d39962a12252222a9c92a7103c95ca79ca2a91a1ea124d4a2ce932950f4fd3b0579aa9a8792652844c0cdf4e5453689190d0c3294244bb53701)
(b 112
(b 65
(k 0x14784a62ef404cb2247d2024493122612425963ea6c8ba12989964d88544a1e9113f4ba0a77a1e92b94bf)
(k 0x1454c4df44491394cb3b41b536448fa3b923092021c4831e54a5e9de728e643922394913b89a51d1b4dd2428487848fa729221ab394241c5ca84a2f0353a1e7797a263091e4cb09a3c9967b395363d0a5538ee5e852a85121e28b85c7b425367f048c0c9b2262220b4f495ca26e81d0c9b224b1334778090d225032c61295))
(b 124
(k 0x6d9222fa9ca7a247b2bcbd05ed263288850922368e204e3fcdc6d30a2ea7809dea5029aed424497af1)
(k 0x52a45caa73b52120cdf10965a1a909e211739bb4934343b4e26da5cf105642906a580a8410340a129572842a9d01224df25c82a1280a55221aa48d9ca536d09079419aa488a65d83cb54912d842ca5b70150ac44154a449da9890241596509be78af49083b5aa298fe879363d99a43a2e7882b1847f52a860240a624c50109b80a6309262f16f884a44b2a528126dcaaf))))
(b 115
(b 159
(k 0xa18294e296025cd9c10e89809672b3c50914e0bca5569e26d97e2b5053c4298da42c24db599228b14a4491e5c84d5be80c24a54a5252e52a5f8a3a0c8b19d4d01fa0d5a6d15d661b5635ad5f135424da31d1d4f03)
(b 191
(k 0x1b491178ce2c92a3a90e27917013bc5ccb505063529ca459de829e2849021e3092ce48c05661399589f7d1fc5f4fc18d064ad9d2556c4417c8f859e28489ad9c9580b7c78afc2259a5692e479420df8897d630fc6d5348f292a6a52a391ee54a97e08ba68fc6721c4269a2f0da8f2249314758e228496394a02b597d6612e532126695a529729aa4a788fc891b66694784972929e2256d65f97d0703)
(k 0x4145f891285013c4df25cc64092a12f0b404b31649541cfc0bcbf45899a5e77a8a96a22a5c2c88c146fc04f125f03b3a3c5f109a4883202889be8f318df2797e78a7e405190e594a3284a02db2b4df14ebf4e417e5b36966394bf319be12f6b3c50941a3e07470d53c60284845c058f4254e0bf445db0b3c67e1014adbd3f2fc569096f9ca5997e36972a72785fd8c6326a78cfcbf37)))
(b 91
(b 183
(k 0xa1a76a12f4df25a508b0a635d50dbe81abca509cc0d011fd33539765eafc37e02859029d97e99a4276a5a29b3b55511516121699dc453d4252f169a1a5f2981acc2568ac9a9ea18a69984eca7094ceba4b4eb15582c44df2fcb499a608ee6fc0672202972043f32d094be4e081a1c450124ca52fe06ad)
(b 159
(k 0x44c24bd244bb294225013955e116a55f99699a9c95084a4a88a05015260652853d265f0bc534c5164aacc20906448ee20709294f113d332254e424a5335392253320483133849e277518f6ad)
(b 191
(k 0x78a02af4449530c91394cb2f4a520a95a1278888a04935253145acc13c8b6fa563a92228d6718d2b88a5aad086a85e2a7a4a85a66bf1361cb434bd0928d5a4794a5e97e286a4c45053c50119aa1ca54d14d44c256703)
(k 0x9aafd2f09998d5e212b3296065181234f4ccc6a72847697e41a06af28c951dece8f21e3194e52a5606fc271e889dcb32fc6314e48a5a5f9e288a2cbe21257a84b32b49510960a9c9f37))))
(b 121
(k 0x14240a7f114b4df0cb2952a0c7014fc29602b3c9c40a6d665f9fc4d88b95c45e1a49c056722e86afd423f97a77077c782e602779ba9eb39d6123012fc2b2e5090ee318fe349b63a902a326e2ea7)
(b 97
(b 120
(k 0xc7a9e95a5e93a8e48c250f59cbf06349d0f4ddbe0c68f13dd65f845d36df3acef0125e0bf2f9b46320e8e4ba4e3385f97c630f25f9ca3f3b8368452937d8720c20cc69297f391dd1f03)
(k 0x8bc0c5f245253c48908184912509da0be913c49b225be3957eaf2544188b97c7587f0326d4e2b82bbad370fc912fc953b89bb05672848ba6cbf3fab42f916318ce758848f46737ceb20d1e4a9011050511780a529292edb26cfe1072729ca78aea4a9a8f3ae06b3))
(k 0x1177697ea300c3677692aa1478ee4d8f125c9120cbf51ae4c113650912488fe0918bbb4e537d1e5fabc17d3693a6e09e9b254893f86fa232726d470774d92a38c5d2e7597ead))))))
(b 137
k0
(b 159
(b 132
(k 0x934397e5c95a3fa844a97656a7cc12f41b5092e55a6da628b9093bcb945576788951b48aae5173c5314f9120ac3d5166d13c431eaf12248f10a6d9127ac5d0ea7)
(k 0xb9284a52cd0b2c472850bd5092e546989de61a2aa7072ae53e529661caa32850e5d844a02a33c47512a989464990edf5882269ae50917296640a62a321280966875385993ea7034a2e222d89e3693e818eeb11334c61214f0924d3980899c9ca74e62244a1d5acd))
(k 0x8980a7ca384de9ad5809db0326277b7cbf))))
(b 172
(b 115
(b 159
(k 0x59a6e8199b0902569e8585a0a60a1ee528a66aec41884a4ca14a849526951b4a159856a94b9116b32ed9b27)
(k 0x37d7759d652de2f91152dab374fc5664a8886ac449550a7a90a0b272fca2a7e48d3d284a3b6e9ea18599433d12959906db93c0cbb15995ace5a859a8f6736d372b4b78197ee30a19393e5aa0611abf254972ee4ba4693946911039189b97c91c9c9788a85b6848a9cdd674ad2748c4de8e91a4f036a9bf0f))
(b 121
(b 159
(k 0x50cfccd1428299a5397f17052a7d42599c65f99b2b40c4a84ac34bf24d425a966048b7509273314fe87174555b4ed4ecb)
(k 0x2153e5986da853b424b30a72b92e91658a1a44db434a53b5310a1a55967694a59848d0c83435433b0ed5982c7414ad0c835752751543111214884f9cca32454257966bf6ec5c0eeb5939434ee8e5ba569b8dd1b57e51ca391f1525d770934aadd3f21e06122a71d429aa74a96f0321c36c63509665293647afe2ee3))
(b 103
(k 0x10ecb294122cba1a96b9a7695b6c05bc5d9693c2686ada1698a56878ad4145c96ecb305caeb354276a5509123996e2bcb748c933ad220932fc2dca5f850ceca76d846d7256a8489255aa0fe6aa849507b85adc1ed42729065b8eead02fb54911cd423b9cab92fe56254b92245f1dc912bc2e61ee540cb74c4b2aea5f96a87b6e86dd)
(b 97
(k 0x8f0af8197e7596a1cb273ad5a8b96e17295284b72450f2bcb5304bf529b62ee5f53d0b43d6722ceb047c3ceb4aa172759b742857e5696e17256b74b781872966dd32d452bcb74c5d6e32068b9b66aadea7a4e878ad52456a12729b70311784a4eeb7192738c36d27599223b94e6096f112bc2f95a39a4e4392759b7c0db175394a22d66a4972bf1093955a38d665f95e6094e3bbadbb37)
(k 0x42c8b95a8792759a065f96add050a44a59da065fb8c2cd6e7295eeb)))))
(b 160
(b 147
(b 177
(k 0x1ab3f4252322d772dc25d225f8de5b8ef5253f4f047ac6124b8f637a2e2cdaa4f8ea9d9b610923eaeb145cbd2fcaf27cdb43cac6f9865f9b66aa22212912cd111425994ed52fd621aab12cca713c12311589670945d0e9d8852e53b564cb17d110ad88997090ad8897253b553f37)
(k 0x11148ca3a46bb2dd43084d254391a7c4f96e9d8df2447b4ec8784cdc425762ed092ccdb4ed0d3bd6d438b713e889669d90e53c24db2fe6f17055567094385692688c266f0f))
(k 0x2129f37d2b2ecef14f3beb621d1130e6e4fa570f))
(b 115
(k 0x82a2549245ca36ca15f91142d334ddbeef4bd2b42404d91a8749729be84c0c1039ba9cad344b549dca7894236d7ee30e56d9bf0f14284a5214288c9cdf10593a0695b94bf2edba10294a129eb95b6eb)
(b 121
(k 0x53a44b316608aa150ea12dc9b9ee4262e31a069da7ea76599aeb25c2d5cae31094a829e12cb4895e52848c5d7e4d85fbc50945c3ae12789c68bcdd42dd)
(k 0x71ab4b72cc759ba84c95170e3569665f9865b8939e3096ecdc1caf77185a5eee5374cd32cbf2bcb336dd65b9032d4af38cbf2ccb70d172996509865f9be57bae56871376d85ab9509304a72bc912fc2dca1a1856a55ca12ab54ad376db2dd61236fbbcd54ac2ddde95b94cb424524b7424af2b5de65cddba9f)))))),
(b 127
(b 180
(b 101
(k 0x8e731fc8b0f238d2f1ece6358be4592e0ba731ac8120c7b2e6791fbec094e622a1e08a4b3c85d2a53a692b24e859398d2468f63ca4c1755a349023c91a548569748102eab6ce6f1e46b1eaac4c8e62f88a0f502358aa92c93364e134897364b70f433384ba85)
(b 119
(k 0x1ce4b01be76b14595e308919ecfd4ece6fb1fc298e6308fa3791621aaa964f634b2c398c6379624c8d22a45d3da14399763d842c9cbba885dd4dfa93)
(b 110
(k 0x2267f1a46b19c7332c384d22294a6591a28a5c7c8d2468c67ea1e9307f1acb238d274fcde7da1aab)
(b 155
(k 0xcb27a5e58a0c378ce90a5e3ed2f2fa2c7f0f991a3e87a56979fa33a4c14e0214c7324c965699633a7624f6739d3b2750f4ad06ab)
(b 65
(k 0x2b63e8b0ad4b9a48303d52d76348be33aba3789639a1eb78f645a141eeba3fa426c822cfcef44d570a9a0cba408d237c9c8d43c4b4bb2ca88d29fa0e46a1e24e7f1cc18a4e65a0d5aab)
(k 0x39aac65a5c9d1fc214f6398fe4724c25e9331956458ce5f01e9bd164b8fe5587ea2cab33834996971fc33a4c6f2384b22c7b19cab2f82aca36722ccb0d4a54849790a659575d1354287e499568dd040f45d429f6458d21f9265283f9746117c671ed9641418d727))))))
(b 188
(k 0x3ec236528693a91a7687a5a7e9128340451d594d4855560286880d653551d174351343c86eb2ba4d96e8684d4c2930f4974a470ac4fd5055543467c398144d2743d2326d0d089c9e6aa0a9626e4697a8f6710146c96b7218a0d44fb51d2977be446aaa708309a52b2342bb2b2291b3b7f93a6389da82854bcd986a1e14b545a194951a0a14545ff4743c545fe87cd5f31f)
(b 178
(k 0x50506cb3acff3ecd304534cada0c7cf95a41f2d943d577fb021971f44d0f24cab3aebab4ca41767d88c8b2de8220e209768524e5255b0298cb43cab294956429968081e597494d5692ad294750122a624a5592ec7b44ccb9d9295649332e1edf04b4b8de588be3391f4583d964633e56e23f594990627f1d5052d14bb5ca4339623dcedf6264f91bc3990693ab4931e5560595da5d4f2a5072b59751)
(b 172
(k 0x14158cff0ca6d4d4e311fa0a52f905da0e3e549d67ca4d1d05750aeb2a61e41e4e7c85492f29505598d8df5663aab0535588b43d1b3fe3e1ce7fa1e972ac8d24d52339d6cb0a0c8dbe94a8a48df22eeb18f8a2b8d1d11d41dae76fb)
(b 170
(k 0x43e267ecd54b51d2f4ed454745663ab295a309fa49d242b5568f90a1571b45d1f2dd599687dab2313663b5132c87a766fa5e8e92b3f5261c230d44df39cad42887ab4fd39d562a4e165cc48e8ba87a3e7c8559265d578a4d1e5ab6822c7cad6150f41c83a3ef96c96711b418a6b3aad0f24d1b29)
(k 0x1512ae8b8ab4c4933ec9b48e1e4596edf1355265aa8a3a2ba8ec4d5152d2f24e822cedf514d951d8d4753541d5194be45466a7da7626aab24d233ed528791b7c82fc6c7dc3cb722d2945e5afd))))))
(b 167
(b 99
(b 110
(k 0x11f23ab44b194e719c6b1448d1a40c23f4d9bc20c7e2388a348ce378d6b113a348723f91d3fd0d658d67b)
(k 0x2a3114a5315152d2acf921a21b417c8ce7e9454a4df3e467889041bcce58a3e8920c838de2ec7e5289d3da6c435be2530d2e541405f27ea3e4bcc161c5154a4187baa93b6b1ac9b2c4670cb258ce5883e6d64bb3d06232722e8f81fc961988a427f9fa7cadc739451a63f996909fe4b2b51d88a1a1fc9d4351d2b5f232d0141cf94351d3f4891fc9d418cee3))
(b 115
(k 0x101419527f22c8694a7ea025b9be7c952888da222df20c35a0242aa4673dd044a5f2909fa80a3ab908b2748e30912a39262f89d9b49322506559232020ecad889fb3b4845f274fee3)
(b 119
(k 0x2261a25a2c38c2e2228d41cb93f4c7259fc22516a09723f91140cf92a4a2a433b7194a6f2ec1cd4a5c87f90aa9609ce08892e8ae747dc693111a0a1a2ab173e4df4ecb20febb1bc474ec48cde49a767354911564a124c8932c967b)
(k 0x5ca0e36a6d1722c67294153173e5268382587f3b02fc4483739527ca4dc6339fcc111a6aa0e868d2bcad64ca828b9014353b45d1132c445967f95a86b8d1337888b8d1749aac7b))))
(b 132
(b 178
(k 0x484f64494ac9126ab37d1f0a89fceb3d9be3691254a3eb724e5440193d9fcb2308d2228d615393a5f5b25d74678887b5483fc9d2f53d176fa1e2ed1b37cc749d0f4863e97)
(b 170
(k 0x259fe223d8de568ad5485d9fe3e5ca5c932249a87b88a3a549be0ba7b24cad11652909117083dc451f1bd2124ca9aac5c8ea520d23dd5622908873795a324872b662475214c4385557390e56c452607373a4cbb0b2428ce878fb8c4b8f656a2e95839e3f314d55954438dce9595b11484fe75a0ea5)
(b 180
(b 155
(k 0x1cf1d2951f2da98a3e5687a329025281750e40b9c7b29469aad140be4b7391a398c63d992459260969724d0e33a3e04b73a5d473796321c4b4ec1668ae75b82b6812590cad0737395aa39bc0876d0a95a935582c90e40b9c7b2941742aad091c9d3173a769fa34ff5d)
(b 106
(k 0x1fca319c8b17c870de2f95287a0e1bd2115a2cd156d475650259fe46378c2184b233d764e97)
(k 0x2a2b724c871fc6f2b481484499463795a05db3a62aa926b721cf7172ac2aa1993a42708918de39c5d1ec691bc812595b272dcdf2a6822ec611a46718c7b234ad47c0e729a04ca5691a3d8532ec7b1acad214ba592a41645319e4e2f9bc0fe598b8864856e558de102611ec5da14c70f66f1a48d0e74388a378d25d91b239392eba97)))
(k 0x47dc703055eba978794a8b952379c65ba0f1d2069a942476aa32aca21c7b25c0bb9d8ea3e41d1fb698ee311f4ba766490ea5a287196e0e39aa3a592ed2e91a2f1f2ac24c6f1fdc633c0c4d62eeb13b39a8ea0a2e91972528c2c915a3d869468da55aa6bb01))))
(b 147
(b 97
(k 0x279aaa09132721d170ca4da062232b234ad3e64e7f0b945c2e1f32f46c8e44501484833e64e518ce6f0f94057252a2e17441194a58888739cf9486065f1015c8b194b112e6a244911739fab7)
(k 0x45ca32ec673e45f22c1bdf288ac4089398c26f21d3658830a5cfd3fc89898592c46704e9be222ca5c83909a41bc97514b180a5a8e86f0c2589023795a9738422a26b395a97b54878881bdc25db549721c329c2c2af2ae98e5bc44f990a14a50444b2529fd625b90e20c4a55af90ad2c9063590f112752ea1))
(b 157
(b 99
(k 0x6f8fa5aff3f51743d011138eb7c90a3a25327899fa87be4b38d2879426095654921514c12adc623ea11856e285450a8a146b276aaa2c5cab1219190a6f90741040a146b2b4b255885094431fc6125d764f11)
(k 0x1114844b20c28b1140c17d2788d2c25c8483499fc246e344cfd1ed2627982c93ac406468b812d4a7f14571a2e9328c871be228e871c451747c22f1121a528f9fc3fd26709850122642b704b2f952448e647521384f943cfd3fc1bc7e3f9274bd2b4990e40a6311718d6ab))
(b 152
(k 0x15986aad0f44cb711d55926126b744c359265b8ff1146d1d3dd042f96e35a3e44d5749c7f2dc49ece809f28796f414288f9f34143529475111ad424352f43d1312c8d46d5697156185a1a6a98c9d1b2632d88a1e52d1324dfe0935bd2d1f21d1325d2986a3b17)
(b 172
(b 97
(k 0x1679197ca947cf905938ca93e49e339072712b7190654ace7ca427f45c6f3ac7187e758de1a4f930a42398a0d64a591a2ec9222959f256a2e44aac46a068f9417c88f953172e47b0f7113e6a21f327484a97eadc11f27ca4fd4d4f947511504ab19d177194a87)
(k 0x4390c6f085b3a3e438de90ac443aac8b23e90837c7ceb60887235568903d5592e3acab3e54140c862dcc12c4858f952ad09744a42338be75992439428b858a743d45c81559ac1752155541329551e95e2947b38c9d2228f8446baa094c65106e387ac45b94a4b8b28ba1d4221f0750443a1e9da42e345c8887a8bab5567f))
(k 0x21f033f52d058a84b21e8a925c830f45d6c84bb565b113ac4b9c6f9087a0cfe359f2759530d07ca1ece49890b8d2b2ecfe8b893379d61c6a13e5351bcb73852d0934b5b24b4eb21c97a0c35310b752843adc6f2967f2edc66a8631a48520c6f4bc455b1f))))))))⟩,
⟨(b 97
(b 187
(b 131
(k 0x3d50123cd11c4cd425193e42a5f2709ea938fe43986bf1662d4e1284a910e425c252a1aad916b376a465f84b972e121c79284bf38df2cf)
(b 155
(b 136
(k 0x1010a57da02106a53eca78a98eb921cf9284153013dd278a94e24ef713d0129d4f6988bbdceb424f943abc21240bec7f3de46808a4a422e66953e1afb29f01698a6863c5d214d50d2c903010b2f948d0343acc3ba2256d1546503a4ae2849f211152becf740c4398e57c04f92c8a90a12a4fe1f8ae438dea5154cd31cda2a24bddc7729d232aeadc251533488c9cd353c1658e42a2a69a1e1aad)
(k 0xe67f53c0b227a2eb343b1d15246639425c9ea21d5a90be50949d0d))
(b 159
(k 0x167138d97ead10967e360ad048cf09404f989936cf02ca9566334a1294a714a45a127cab69889e40accc36782cacca75f8b3334346132f4050f31c49e1a5290a78a265f98e7a9f31b56a1c2cd0e0dab50b34d98e4394e5acc5132a4669665c95e89846accaf15d3346612d31524d9f25c90e89b0d9e8aa3c7b)
(k 0xdb2cc0b2b3529f26399a5cb840ad548ca6dddc7e070a2d66a7c25114355b4565e5aa4e05939acc2a61a66a4ead485152d5eecf10126d7e1a72f0d233a9e9997740d5348e5e7305cc8c7e408ee27a6d9ea7))))
(b 181
(b 131
(k 0x1dad125e93acc8f2a4ab3f4cd25e5494a3f4a99ba4e8b8e13a4ed404630b2fd22d17599d6cf21cc30eb5390e599565483dacf014bd277e90170986bf)
(k 0x1030898d8f66c9dabf3447e86995e56bf4ed6fa0278a5a1ecf13fd7e54b5c1b5fa8195a8ab3c2fcbe618225a64db5ca92cc1ec6d69b3ccd87834d4ab92aca931c07780b4d5e59b3d1e196571bcbf15a819e28094a61a5ed723c406123ca5e6188795d0540cb34055acf3e54e1f25794a55b5cc73b48f334659363b99a05ec70249b43c57ddaa71de360b381b349b34c7ead43bace1))
(b 199
(b 131
(k 0x80c6cf14550d334f9464b93f45e9da889324e952919fe7ca068c97250a1a5990e619c2bf1157088bcc4b948ca98085cc8df22030f274bf2ad1b4a4b311e1528f8793a16777455018dad5facf)
(b 155
(k 0x2a5b6438eed316a8693a4ca2a50a065f97a5c95e56a32c749c21cdb5996e56be43f47f8c94a7b9f6869f2439421637e9f2fb22a50817e2a5947906106d343c055e3dd0120454a0245a5233bf5313e5230529660287598869643749cf90598c99a599f23b101bb89e8304a60654b3483869dc45d2945606889fa7ca1d5acf)
(k 0x33d2f12f2bc5f819f23c4ed3e566808af2ccf94bd1e871fc4059ea78448bebf35df676a2e0816dafd0d06d5e9a256a2a9391e464092f48705e6749c8f448d354b5c338a57ea2a4395a2b5192a4d74c4ed37dee17e892cca945d023dcd123c0dd864c95a81a2440cfd3eced2fd011baa4dacf87aace114a7d9f225ef945ca56b9667095656a4eb7)))
(b 131
(k 0x2cccb07f52956769f270afcb92d4eb0fd5a9c6918b3bf4bf2e5578788743cb52ae4ea3852c04b93a49d284bf2a4ab8b84854a82cc4f975b3cb7)
(b 155
(k 0x875996e75810e851b4a569aac3f8206ced345d56509f6db1dd7f011665f90e7e95af94252708092f195484b51efd454f90ea758fe439f3015797e4450d25c7f3e54745d273ac29aeb809fa87598fb0f9938ee3f15c2ae3f5499a5090675a4e0b30d4d9fd4f21e939f23fa2e8499a875685f9d7014541a6a92b6026d3e434cfd535f6759f243a328a8852a46d3f4751746b1e5312951521cad8096556cf)
(b 159
(k 0x3eda7011dc572dcc733e5ba1b2f2b430c0db3153da676aac7f1ddae1a6af30c57101478ce3c8da61aac7f2b59e63c3c7c97e43cb72b4cb36ccd63a5e0fc21e65528da44c051b4bcad3e59e87)
(k 0xb2c04fd4650d0ed989e25497e2129b2f4a97ea02d7098965da344bf4440fe9f577eb3c809da6b9be7f9ee6dadcf902c65784b5e5e0b2c069e670a98696617e9699e1ecf23cad3e4e1558f924e9798e688be399f2e12ac17a91529f2039a4553095696e1ed56d703fb58e6b3aae2b8b35582a47f0d8787358c5f9781ad526facc77224d7404b93e437ca91de1aada7b3d2efb)))))))
(b 91
(b 187
(b 159
(b 112
(k 0x8333471224e30a567a7271a027a912b343c43c96979da59a5680909719f21da6d404f93da6c346121ccd1576864499a8aa1e2cd0934489294cd8d887aba453e5012fdc6a7)
(b 124
(k 0x34c38e027c94a3da6cf515d80a5e86a367aa1ea7)
(b 116
(k 0x196a12d4813b4df2244ee12959de9fab65cd054049fcad4f434c7409f22428513f4250ae3144db1f50d334c720a68a125391ea53e4b24349d234f92942128d4341210547dfd0d95896a79f29b31cdacf)
(k 0x63b2c08d9b5a2998498e66869a37091a6cd22404e61a68ee8f4e921435092250134d2f43d4acf38c1a6916b94a769366d9ea849f229c9b09d4691e80a1a229027ca9f090a780a1e889f2e312b479166390253b359eaf))))
(b 155
(k 0x1b7170db1423f9169b9a2b33e6025f95ec749c49e2a5991e047a761ab37ca125794e8184ed4556c5c8f1774c51e3f894d3555484d313b45cc4574d25698f3f8bace02cf)
(k 0x11e6320596b308aa4e6d25c4547eb3a95ee779f2848a73dc4acf73bcf96f93a52a3d5e0657b8a6970a8be51d4ba1a81c9ccd294a74dc305de7b93a53a0a81c5c448da52a56939f281a3d66cf30c5387ba02a73bcaf8b9363d9e27c8de9ba4ebf)))
(b 181
(k 0x29cecd91e244a9e529b2bf23ca734437d120a63db7d5a4e932528ea4895e40a5a1e2a10fd2c94e14a6a40a257ed7080c5cb353a4e47a6e669426195ec931c295965789c9da6fa9e869164d902af6b9f223280b5c9d434f51ecf931caf294c92cc9b36ccb5f87b0855390f29d9a408eeed1be699124eb5cf931d5aeb)
(b 159
(k 0x262cd3e44c5566da1a64afccb0f976a02659b61da82a02d123cdb5995e66b1c4a5669990f3353d295334fd6a2b5f265820542ab26ca50a568a66ad05291283a1ad41b61e329129f96a6889b3a5214cd3f52852b44814fd5b71ace02cf)
(b 155
(k 0x16e9d810235a247f6daad7e68993013e4236ab7c91e3fa2e8a99616747acc4c5115995e5fc5c445825990610c6b1fc9d5f9f2ab34602cf)
(k 0x669ecb53042d4591aca513c6d205b6bf16a36d15345fa849d25f95a294bf34cb32851536d1134602cf2027b9fe78a1a769beb74bcf9196939ee8b82de77769f2df2029b8df3dc89384e94e62e9390f68acc43d3a578fe236fd9b92ea7a7e21b1b2964eb5678af5f96ec9)))))
(b 119
k0
(b 181
(b 131
(k 0x11eb97ab2c93acc89334c32a4af29cab0cb529f2809d63449b028e9977b7cf93f498b451eaf32c970fd939964ea021beada8eef1e4e1404fd47acc449be8aaacf6cf07f55972172811b46759ce9404ab3ad4e0899fab69893691c04ef384f132d1f22cf6bf)
(k 0x5053b24426ef136602bf2945f95a999da4e9528a8ad3b5be96b3c2b481bf97e5492d4cca9b38b24b8eea38ad3b42a4bf4ee66fda783b55aa7b7caed708fc35de1de97b7ccb1bd1f67854c3cc30574d84db4e3e40952af1bd2f6b8d714f3390153c772023bab533679331a6338ae3b9530f3bdae7b558c335ca50db7ca623d5a6ab986bf2f420ad79c9f267899b3e0225e8932d0174ab54eeb))
(k 0x59b4d7f0122c265de7c869ae4df2a4f930dae71a028f3b4e109b8081c4b240accb9052b4d7a1092c9a677a95726fb5c262709e566c70733861286a6293966829be888ea8098e136d11ccd92cdf266ab5f676a5c2a2f945d2e3f886972cb4783fa4670c050d3e57ec9))))),
(b 119
(b 112
(k 0x1090714e92e74810ef5889fe9d25ce9435decb2f4df0df4b9fe0ea4d37d0d1f479bfc852c48741df252912d9)
(b 106
(k 0xef63a24f51b43d586910b11cc977ca76489a20e7070973e871a3c976d97a68be4b52c9d6b9097388ce479127f90e2fa669d838bedf21f2f51017c972db4853b1f4d71d4e92f4dad9)
(b 102
(b 132
(k 0xd2771c4bb0e17aaba909d2869196da12591193e841e2321779d2868465de7dc35b6769d480a8a839da4061245a1a778ee05986a128738c776dbac202db4385d404ed4348f10d2e9da872c8db4590d36cef31ce13ccee91)
(k 0x7c8fd2f5070e3014c8ea46a328698edb1223ecf349d074341668a3ea1a2f8e2f963a12d93bcd708f5a85912d909fe7d344bd7c9221d719084a64ee4992e7e825a2c774bc7325d2790be5b680ae489))
(k 0x31c3e5ae0ee915c9c6449e67690eaf2d4d932c464cb12c876da4e6b9de202db484df1658e0b2d90ff3d4db21d0941db2b53bc77619765e8f92128392180b6cc73cd0d35cbb3bced37d5e99))))
(b 122
(b 111
(b 88
(k 0x4ac912b4ed3f4df222809da8aa4244841dfa6724d7e52b5cf504bc4dfa769ea7191113f88b8d2120cdf80880a62792b5173ed0544c37e4e9ea42449ea96bf4c379833d2557098bee22713a5151e64892f2111549cce389a26da0e0ed9)
(k 0xf32149990a2b8f666a44db3449d294e33d4ad122838f61fa768d27c94a912fcce4e9072b4bf3e5c63640d73d8bc456ca44f91c49d2fca57993124448bb4df1d4a53e4112d988922389a27cab52e5905337d5a7c8f64e97e15a339ace11c435e6256a26939f2709ed2277))
(b 106
(b 99
(k 0x404cd344db05976a027aa4493a426da3e689da7aa02b90e2769fa35a027aab4488d60f589ab51d484fb404db418e22b41c60e56c9cbb36e22d9)
(k 0x79a443442e799b23f8b93f4d91fdc617ed947cbb49c63224769fa5c964ce9315c68a026c866cac7f14c3717c3d506448a60ada88de830de4e41d1124ebf31c912fb65e6226533ac6da9e5f95b073ec4ec6e2f87ab6626f31075ca268895a5f9eb2f2b817dead111179b65c62025cbf4ed444f531cbf33424e6b79a02899fe7d893a26a797c8347cff83b64ce8b))
(k 0x1ddf266a021f2fd41db6992ec2269176891335be719127a97268a020997e9dd013451f38cf57c97e1ea7741ce36da4c6683bbe425ed12b9c60f6f9365013ba4516779270ed638b2809ea399f2359129104c5016f92276b64eebb3bd2ead)))
(b 134
(b 112
(b 83
(b 96
(k 0x21a75275093b47f86f9f6d93bceb47cf7869c2689ec810a8c351f44de6435f6719da7b9dec7)
(k 0x3f4e386b64e950cf13fd09384f716a11f799fa86b3c79a1a899da84aae223c9969d2227b90d3cc939ed5697a3e10d799fed91275abdce95d886bcd493ed054ad1321adf45c1d49d799de38c4445576bfa5e89a86259df1f67a5c445569898e1ee7537c8a9e6fb44cef3ad9e3ddda8484b2ac7321cbb1f4c320d091c6eb31c849b2df3de1a99))
(b 89
(k 0x249de4093af315c3f6269f852c9c4894b13798c32568fb3dc68b14a870a64ea7e3686c8fc6b1b5c623aac41d3984879cace94e489679a28f847d03393a5de424ef3c4ff272f34fc8941cc789836c34693849131d0921a229d2779a27e93a70b3c7e824c1c53319961d2532ca964e97)
(k 0x23964b5098a349d798ae36aac16622a09968b1160d9344e388a3e533dc7b2c98e369028724e33c7998e9114ce30f36c8a62ba95167782f4388e37c47e2a8285a94e1a7e8bacf44d112452e21ab53acfd37ced4c49894a3dde64b8f77686b14c871ecf34ecf7869655689)))
(b 111
(k 0x79ad51238b3cdf1da3dc7d6f8e29924407d86a65311c4836c9fa579225289eba48d3ecf32bc9120a7b98620ee93f4f73cd4a8967843a649d0974e9ee4ca25da590f73f59e6f95e7688bbb48890a12c751a513298259a449224eb3db3d3a115889b26f9ee8cbcc3ee9e93a2695a86719ef0d1438bbb53277)
(b 114
(k 0x3c85dc7c8745d4f3ad32979e644c34fd08b23d223b8d23bd1221c45e128fa267790e889d67713c8920c8b4cbb44393a1a479165268380fd32f33f49d47cb521c3d9c66390e934191121a8f9da5d90e993dcfd063c55093c9fa34888bf4f623efb4251144cf33ac594ca4cee07da661a7741d6f05dc25da7da0f2f1117ea0ee306693a0e3c82ca657676a2643890c9dee02caecee9977c7d1ecf)
(b 152
k0
(b 117
(k 0x47d12ed424e12041f6e120c41d0e8f454f3115408d2439de421fa7721c8f888e2778063a788c829708d8a9dc8f3bc18dee8291e8744b3c20e8322c696c8811f453195150a44522c31e2a3e9d28ca127e9ee889659e46483204ed435096583651d839fc6f32d31444ef3f4ed20e659b288a3241dfa7f9da749ee7799c27e2cc1d1f679b2829fe889967e841d9e7688cfd40a1d12a5)
(k 0x5324c9709747c81659b23b49738d1f205228f))))))
(b 137
(b 112
(k 0x96911ed1121c38ce63baaca50777aa223890e7f9be8b0ab9d9ea848917f82152ecf21cb16fa2433d2358d1741c9647c5ddf247d095292c1db1f529f24699e4cc4d6293847df3132452e059528dab14384260e871dc67a12e32749745d5683)
(b 114
(k 0x11f0ee7c92245902495134050d3e5fa9911e899ea448b16d8fa059478e30944cff36c7d3d54a23cdb1dc7a9f4713f5f2b92ac7c8ee4ca5e4596255b7c1bf313e5262c4711c64c94a838fa4e8e3090fb58a3edb37d06484db2648102fbed0283084a650d445f689a0a7ba02719f223e713f4db909647cb7d1ecf)
(k 0x17c933d49747c7ca0e2ba7689a7e8f9134b8de8327605984be50171a261867349c7d36e3e4ba3c41922222448be13b25bece944d06a50c66d9f23aa223ea2a849d29d679be21252b5d010faf936c20cbb1f0f9294bea79130714a7e852a0cba3b87a92e591dcf227c4d72b10eb448e240a223ac3ace98392e93a2683529be4c8cf234811f4f524cdf096c359e709d27ba326c8fd6f9fe7aa2586ab)))
(k 0x8fc54ef2e4436362c877b3c598fa0245a6441cef65838cd677aaf072128d93d839ea4b9f677be513082be60e8ca127ac7d7243a9421d3a7a9867e9de3ecfd44d1f21c20c9d2fa264b9330709d8fa0e89a6e4cbbd9e0a3c4c8307464c35cac406b47d4a5920572808245fa8b12141dc689a0258a3e5921cef2d5324484ae3efb1068fc05132d4ef1322ca028fbe59eaf)))))⟩⟩,
⟨⟨(b 183
(b 103
(b 112
(k 0x14dde4db3488a266a9b27d1aa6695e27f133bc695e952428fb3105325c9b668d96a9ea6ea945798e1e8fa4e8c23c9726590b09)
(k 0x34956cf2dc2dca66ca948126c2759e55afc4057eaf31c14a897ea764da3a8a9de1130b3f5b65b9babd0ab8a90132d0f6ea627e96e4094e6f9de4497a6a8fd0cc4badc71042d047f4487a14f9ed04d25fbbd9ea91021854a4b8bd2bc8129413e2a7796ea7102879be77aa69e44834b54cf31c812f43bd125b90690902db1e44591e4192ea52c837642c710f63a24df29c7e9ba77aa450ce66ea1e6ca9536b9))
(b 110
(b 83
(k 0x9b3490261926b90511a63a8489e9f497215312b427b8182a626944509435decb44cbb2f4bf17299906539de388f223cef1e4dd5f902db1124f4754d46b1ce2a3090a4792e14f6b25d337e88525d6e0d29b21425b473090a8f06936a5dde09b5fcf51d43586cf)
(b 88
(k 0x23daa1669b9f95c949de98a7ea19ce56a230f0d25d827b296dacd364493a3d8214d2b34f47b39d1edd0e63c8d23189facccf278ea308d6a7)
(k 0x144f6b31c52f37d364795c15dde7ea629f92627abf6195b0f21e4fc831738dacd431c50f37d362637344c7b30c349866fd3d1e5db7420d5a4d912359b6478f2498ea14ad52149361a9c2b61a114896d94a3aa3a989864c44a6e689bbd1530d9e9713b28e9dc3cbb1cc4747a7e0e6891b49d20c752b4790dac3538c312c7ea3a3a9969890b6197a52d3d092b42cee665a62a5894acc691d4c3a7bbd2e63)))
(b 124
(k 0xda5797adb2b4ab1663ba6c779862e465224752759e4d5151215cb0cef6d95aa7)
(b 152
(k 0x892bcab0794d9123ea5a4994e8296e06da5bbcdd2dca707940a0a9b429566195eb32f44da126ea625e96e4594e559666a986ad)
(b 180
(k 0x2148929ccb2dccd31cc3044a2d7aa51b666abc5392e5290a49a5e4fcdd25c9b2dca74584c60294b6ca732d021169fa24dd2043490289a869b15e31916db3d506085296ba532dcc70c76ea6c7eb6cb2b30d9599764e9ba558ee5b841c4c772ac71224ef2dd2e2cd3f52c9fbbd1b50c71334638e2779dd0f4d899cbd1b50ccb0baf53654ead)
(k 0x38a74a519a05365bbc7143d366aaaead24caf0891a55a6d99e7a9eea72dc8f2624ea1a7e9aa639727aa3a6d95e252ef22c9b3d49f9de6ec4d66116558ef3f43c8f37420a80cfc47b9ace43a862b61e9b0ef26d665e9966398619a69364cb5683689ed532cd95ca9e7683))))))
(b 179
(b 103
(k 0xad4c59a5295e5f996ab475092a42a63a669b26e84ed8e96ab4a52f4bf2e4d989a6c5a898a6c97444df04bab4a63da259a7b91e539525f972ef1fa4d94e5f852a6d724287eced2d14796a5221662ef47552cf044c2d7a5a95e242449649b42572252fd2fd1d4c52d44552db)
(b 110
(k 0xeaab0a3cb67a8e97e0d28ec14eaef4350944c12f0d7790aad24c2ae7e2b2bf4ed2d8a8b1a773d0739694b4f44c9b7ea1a12ea3a773d4dce744d1527b3127aafa8e738d32d77836a3d312046950586cf25a186bf2267a949ce80a6213f59ca51d4447e8f3314b519408b1a76fd4fc51d2eef2c4c617f3d404794c439dba779fa89444eedb)
(b 101
(k 0x222ad1fcbd2aca72e46595a7ba7e4b8df17229a5ebfaceb54444455a9dcfd134089c2cc31d6656c454f2e5134083d902b32b5be0daad2e4c31f493274535a93cbf0d25c9865e9be5f87f1a4792fccb3647b2e55a7727611185a131b4ed8f0fc84cbeb620b6b4be268b)
(k 0x205725288b23c3bd4f73a8637e26972ad675d2f42e59e5697b150c7599565f99e15acd274a5444ab4085aacc9d2fc932bcbd2784ba7666a9e56acc4fccd215665cb3c51d4e4b95aef3186e95a89a9e7eacd16890779d4b52048522c8930cbd2bc8f24d9a30cd932cef33c2759ebf539dc116a51d49d426765895e214892bcb098e45ace220e736926b331cb95a85391f0b2ad7edb))))
(b 195
(b 181
(b 93
(k 0x2be228914e67afcf532cdf09b1e487889ea5f9be7e85fb6cf561acc2ba5a7a8ea4fd5f4cc9fbd6225f9bead)
(k 0x162a52747eaee9715a378e64b986479bea737426eee6595a4b52e9a87edcd1939c9b549be21c9d2225997a4489696a5ccd37ca90bd5997256a5a3a9529b01d9e4ad418ea6f95233a9d033f0225fabd55972618a75f98e6f866a24bf5781a4f2db5489b1d4619ea9999a4e94e84c448937cbf2a55a77))
(b 177
(k 0x96a72ac970a96a97e9d9361aa834ec0cea726daa43d6c9db9d033f087b19aa9d8bf4ed4e4b8aba5c8f21c5fae6a4a76a717e9e14a8725cd520d3b0b32a5aa8f17e599b688952a7b3854b54e74ed5b9f98c6a85497ea726cab2d4b76d85f96a9d2a59e56853ceca944454afd8677053b6d7e0f25fa9cbd2c4af619664292e36cb326c30d664496e65d3ce72b56a2b6d1b553b36d3f58e228b)
(k 0x2b52d0ad6aaa4871624b9861aaa9b396e538ecbf09786952689625e843acd1e186d15398c67986b988aaa4af2b5be969dce7)))
(b 177
(k 0x1671daa40ef6da3d595c95a5e95242a7c972c48b09f5b94a1aa9f549865f9633712e5493a5e96e2365fb6d3e444531969da9e7b4dcfc26f1159827a4c8f5497a5b802e8f20d728890a5bb6d3f57)
(k 0x2a5966d2a6abbf515445094345492e8697688cfc4dae6774dc137b2a9edb5c95a8897e9f166828764091e869fa2a4ee88a6e295165e9052744baa413acb889529b1dcbd9f97e2623e9525c9126d97652a6caf2f53f13))))),
(b 112
(b 132
(b 116
(k 0x964ba5e952048512f4e8951ed2f444c752536428954bd0f22c1b65a428ba972364e53a0c45a5e29846a629394e1eb5085439364e8ba87bac98a0a3c93a4291a4152f43d552352aa9)
(k 0x828398a229722c8d27d0908720adccf39411584a149aa709d904da3b8b2097ce441669b443d9e8b9de729d48d2983949a6d63a6c214977284e88b0521451678f28491a5383acc49f041968f2289b4594daa446d6d88aa29483bc3d3f4dd1744c14a6e75aecab08bbbe5a82a22414bcd998877cb59e49d1746c20c770ec738da352f0b529b361295))
(b 174
(b 116
(k 0x4452949c2a65a5645461e97a151b6fa6294a9210b1388b54758eb94a5aa49be54b3ce3149979be45a2e718b28894b43c585be88c9cb738d2ad9)
(k 0x12db690a52b64276cd49d4ab6c04ef2b24fd3952d5745d3389ada9d84ad64ab1f4d9939c711088bad9a8ba5e6a9c68781067e93a1e490999023a91a3e8655636964856c9533111358a2e998a925c85978a987833656eb45ca722f331579ec3e6245c75cfcb129d3314d5490b0f80a92cf26685868cadd6779ba55d334ed11544df9384069acf879c6e5))
(b 111
(k 0x5d29c8910f989fe53b64aea626f9b2888fad13540976f9b5aab3089d253b809316f9868c94e3e8531f49b12e894f90938d311ec12ebe3d9627194d2f3dceecd11a37c7794b11465295450902ec464e979c687a13311f59a4282c9cc85029c047a2ea24392cd9e43cb33c489445b295)
(b 90
(k 0xe50893453e969becf374d530cd913322d9e4fa5e6ca9d1108cc5cf7077cf63331544368ee1ec052d226e567aa425a8ca251367892979b288a5493a226c88ba5d2f6f8ef549c65a9d6b3)
(k 0x14e2e9b2a52f29c14d66539124da2c2a61e6e91253a7c13ecf8089b7292e4a9665f9b21f48b25c81256224d07bb66621b4a94049745c4f9e45492e809ee892759e3adca30c113193347998b3c25cc37fb94d997a221e4849b3310614a90e4d92e5dc052f18e68952e51173ad374fcb1669a26ca5f118997e77)))))
(b 116
(b 98
(k 0x1de814050943c9f9de97a2edf077c9e528b9c615998a0449e22a4a765aca602db1522e88263822e97779d617929bbe1e82a5e8d6f8c24bd0f22e98a5e97020b7cb54ba92339b675cfd02cb16a38c89165114c487a4edf36d1ad9075986563d98e6fa5a3c81d701a0cad2d31ce65d81edd679067a7cb4e32a4bb428a7cb4ab36d2f4b9b2cf)
(b 88
(k 0xa0a52cf444888f24b90a5a953013c4df13f95a2e979b6939052ac732a4b52161e1116dc152d0a4bf3347d2bd0e088b6e2e9d9d7013c4f331212c31b64da2658825d624395753149444df4b952529373f9389db3ce54242a67edf0e76594e559b636d532987839d2edf2a541424c30a7a5dbe7590654ca62eef)
(b 93
(k 0x235173accf31ce7127405be419d6792fc12765a5c9b4694a6797e759c62948d365b6871174b9c6979d64eadcc3)
(k 0x11a7594e6392e96ca42890f0978ba528296e53a92cb4bd1adf2a4a52fc8294a5b97ed903dadd1e364b520c6ca154a5d90f3ad4f20d494bce32a4df4d95621ca937d132ed2b5252ecf0d952a4e8b9ee6594e49867a5c9336cf208d4bb2ca53dc9309782c9c3654ae30b587a16db4382d64e549969bc2c6fa526cc5d6e25d2736d37274a52fd1111e5392f177798cc3))))
(b 124
(k 0x274772d5024f94a9b0816d8ce789866c962a72bc154f21e2df779ba20881375594fd0f262a4a7221e8bcf5338cbbdb64ed173dc43e827bc54ff039dacee6dbbc47912528ea40b0d9ea9)
(b 132
(b 110
(k 0x9b4e48288228a1e3c92adb2ace509b828f255b7ca483bb754f028a3dde30c3d2f39884c3cdf10930a553f4d8778f24fb7c4f165568d10f4989dbfd6e3d8828a83da6ca725d0f7795518541114894b52acf)
(k 0x814daac28a12b7364cf1174282ed0aeb1171e6120e63cbac9767a7d111d56e6c884a62409df0f2ed2f5a93a474df4c42264e43d1d4c4adc24a64d8ee6da346d9126c8825d0594f8ba5d8f2cf129829de8a89fc4636104899884ae4e4536ce73bc9f33a055695))
(b 136
(b 110
(b 92
(k 0x4147a3ba2a6b0428f5fe82adc0ab3d1d9064294ec309f2d94e4b829a7cb123c671eca742819cf50544ce54c431c654327c7b3bbbc215552887a499569685592759252db14177a163295)
(k 0x21e6d176619dc43d0a9f09f2790a61a04565023290a37d6e2146d90aa0814da6b2614aa2b011de42a5e24eef82aa249889a0aef40b9420b2777897a1ef721e8ba5e4a853694ec565d69da2e97c64db4b430aca94c1662252954c5052d5154ee0259))
(k 0x4f49325c24cdaab042984792ed3e61a5e095d4512eb40562256f755a540f29f4fc5d1d44920515559761dd214fd154056a9d10a33a920b28524c79254b12ac8122dd62540b28742a7e4badcd943d3e4bc90a5eb743c813348308775a1e77a256aa5))
(k 0x21261b1caf022552ef6194e57a047798e44936539563c952df09fa948126d122c93e4693a3c94e5d96ed9))))))⟩,
⟨(b 99
(b 187
(k 0x3e672ada0e29a36cf1f283912688d614c6b36d9f4f4446d99eab9121f2298bcf52255a47c4c3edf2358ed404fb41cf92350d3c81ecb33346d2b53dc2226532649d1c47b569cc1f311416620a682a275746c7b424f13d55a7d85923c631ac8312c530b3c47371b7099b56d11484a8a964e8a6948d96dbe60f2702ca361725667358f63989e25888bc52f2c5073e5271793344cf924e68d6cd95cca687)
(b 191
(b 166
(k 0x364ad20e82cc4fd0838e5b27ea0a6895aa5017b84f61f8e2318ce36c6735a4c1e49d6790a5291a569a2274791347d2dc6b2b40160a8ea15b30d)
(k 0x111424fd33d053ec829fa89896358ce5b9c226252cac531ecc72b48112e22f31fa40aaa294f33ecfd56d6a4982b4e1a8a95554c6230715b7d9074b4fb41a0a749e23cd071ac875a856bed1363d7f41ce9414544b2418d6299e2f388856bcc6b2dcfb1f5053a4873f5bf0d))
(b 181
(k 0x3d8bd3f27e2b87f57088ab441bf473aba46273113f67ef319cf923c37d5a7a90e849d27f9f219b117ecbc1fb5d6787ca5b6f61c8f4fdb707)
(k 0x10d53c86be5111c23e57797a7e99ae6398b5a7839be4df2d656fb26276a0295887404ed6fa9f1725ea7a368ba469f85e13967bed3f46c63adc962562f55d4b14d1b1ac29656258f73f2dce6f3033e9695be4b514ce9226ee5ba229f85aba4f936d114386cd2cf3404893f4db3ecab96e39be69f07))))
(b 106
(b 91
(k 0xe31f5111c63187596c5718c2e1ba4e5919e569da309f2588a23e489a0e33c311ce3e6718cca2b88fb3d274bc5451f6799ced2c8bc0b31f2d4eb8da2e27eeb0bc365f327194b58391f4fc47d6f95a9edb56c749f3273d4ce6b09fa9e4b4ae3615b75a1527838eb23695c1d3b3e5133397c869f2a7a6680ab69392746cbf5cd2f3ae0e1b7113ae261b239c6ce33e50756c222e3b98c6ada4e99b463e53)
(b 187
(k 0x49c370667c9c68f44c12c5e44457602cf4255a2da0e709b6b11ccada9e41cdb3173b3d55b12b839272735867a772b53ccd1cdc225a2667)
(b 75
(k 0x11d404db204cb0d92a9b6409972744c2aa9e209029d87e89a12fd25683a9e5fa36106cf939f2e11e61b866d1a36c587cd3d269f879b3cf536d2f41c83a9e79c9e566b)
(k 0x40453c97073c5234acff44cf53f4e13ec7f9fa7d8fd7c8bf1ce0e1eb3d89cbc04b7ec9ca60f2651ac8da0e1e626533d4ae4451b22414d9f073e42fd9e6ca0a7c9fb273d4bef30f9444f28688d94d5a828f94ac331e4372d4ad202eb83b8c7ca0e106fb3ad07679b63acad899c2b1))))
(b 100
(b 91
(k 0x13f8fa129396c12e0e2b8ce48994710204b32b33865258e62306736612b7039c35018da0e76886c9d1384a2e0cb314093f49cf541ce306525b44cd8f94c46e3e93836c66f93acff46e0e8b846e3e174fc2b40419da23e4eb6dc1e566b)
(b 75
(k 0x21a83a3edb4ec660db8699efb47cf341e562308fa25860db448ca3b838895b92c13f6dcac9335847cab0d3b4f9618a7b8d3f52c852fc4fe56a5a4697b6e0e731e67c986435fa23f2b1ec9356e0e2596e7ac9c30e4e30db64799e6688313)
(k 0xb32712c765b9fc6b1131d8e6a587ec4d3b47ccd299ea3596e4f03313c7b024273996e3f902499073e50147c8305c7ca0e23edb31c651d96eb193c96e307f9643f348fe67825c1cfb47db647ac4276832246514c0cadb1dc1c9620e5338c4f0cc4ae7e6b398db20c5330cad23d093d62657)))
(b 75
k0
(b 102
(b 91
(k 0x279d619e65258f6d107cb3cca7097e76847ceb32b3c635890747c4b404e13b511244bf3d8bc4bd078487c8bc0a32f839d68992d3f38cbf3d97c84a0e444eb86a26588fd5f85907cc6da271a7278a02212fc535f2d945e3e53)
(k 0x3d92c33e0e4195a15b132996e3d93c4996e469fa3d85fb3d117097c434be7e8f93f4cf4ad3b278935b888a147f1ed5ae30692597e7e89da36f30bf39a1aa7a132f41dc289855e1a532155a5723c3ed077c84b44db684a3e7082fe0f1338448e0e8995a2b63e4b23d9eb1))
(k 0xb2f991b8d4f3cc7f1c65f1acb70e367a1c4fd131790e1019fb448763a4e5b8923fab45323cb1)))))),
⟨(b 136
(b 174
(k 0xa51f42ae62a92740fab7528a3c3ca725cad20d0d5493a29202569964695653896a7b0f29d525c964275022049753ca752c844b49e3393a439564b877cfd4f43c6d20c21eed27a14ab54842a94214b7314b55a89)
(b 161
(k 0x52d4a89584815654328f31424e5119a1af24097e51e631308ba250b8c97ea3b6c22eb7529525fa7ea0854972574d65aed05b215412fd4a29c9536c6d2fc8d5c93b21)
(b 44
(k 0xa51a4b910f5481e54a5b2fd4e4b92b130868da3ca547d2356e449725f87f8db312830d42d52cb079868731e54a5d97e102955c93a4c5194750d54b6c12e438f2b75297e14e87a264f5499aed10e56843a944b4a8f63391a769024e97e41843d7e4093c29a5c8339552ab)
(k 0x2a43949d414552544d1d4f456c3472a96898896da3aa0a9452a3a9890e4ebb41fea919c9e43afc29489668592b52a224955493a40936262a9294d92e44d54a559e5b6254a7274812249b2a41c55a5494e44cc40b2974a94f0d6581e4b2a5134c71c47d0e2a9335db6d))))
(b 132
(k 0x76adcbf204cd23c8926cb52ac08543c24733656e4d84b94e610732d58e710ba8137576053aac04933650d1d5050968790e4b8e68126d569512a5d9ca6d812d2a2e8f2db1cd091214092a3ca6d8e7697eb900e6db46cc493388c25c84c4dd14a3a712e4ff5fa0a3aa1a23a9b4c50976aa410f31298fa0fa40d0d552fced2ac4a957314d96e1315550e953fd0d2a485176121c4751f4b729c4c5fe86aa5caad)
(b 144
(b 122
(k 0x214b726d13444892fd2724a5697e8786793853d12bf3b5112563a0533aab47121e38a424a9067a9368198aac388d21c4891a4bf8e87119d051a64e5685d21cad28e34cfc9b09ba3c3e26a50d24e91212553eaf214448714727cc5020d244d5d654454a0e22d1649b20d0f29d7edb)
(k 0x890791a433a4e43a254aab26ca72ec29ea76d9364492ab90b96d95698a4e89afc4b8951f42993731559da254a54c47d43c51e1e9b8994ead))
(b 124
(k 0x445523c8e64d8baed0a9a395e5e843d525393c73ac8548a4bd2bc799a8acabc2d26e22710da3c9ca14f5e912559365493c87ac85d2f622810fe57902478fa4191248535525194448124a9ab950d539361596e8a5492f51910b9fa8eef549844d8af294792254e6e92d46552b9)
(b 120
(k 0x28a729da90a6c224da849ca2db474553d27413c59909eabd25e320a192c9e848ba4ba24731e4105b293c73909d685a92848ad9364f175ca3ca058e09ac6547abbd46926d653f5491653c8a4984972cc8426cfe3994e499024192ee552832c8565065539e4a922425e2e9a952591ea348f244a6ddadb)
(k 0x12e43c97669366890eab2dcb52a4c705eb36328495211598a426eabc9b224a940b944d5094d92731c85425a277843c9776a4eef3f54b42405339a96028485b124fd0d2979883992ea521e23130a5939127e913225271f62251e1226c893f4d151d1152e62ab669caad)))))),
(b 152
(b 126
(k 0x126af08989a227fac4bd26cb518a11a5324d565e96a3d84b892891ecf92452558c3c2ae2a7c8a7aacfd3fcf998bdc455565a936509464ba048aa22144691137c9f61a5134ee22791218989d8d32539c8788a1e895896ac7)
(b 166
(k 0x202b72c4ad44c589420f2b72c5412d58e0fba0c3d0d3d51356a5c8784d5f7010493cc3d2f54a428982427139c05131413cc3d0d57880a458ec5)
(k 0x87aa5252249d2bc494ad63a62ae9ea5e95e53a9e8ba448a93a86aaa1ccaf484b11514ba2aad2d61e5e8ac9a5233d517454914d54163bbc1ee9e4f97a929265a962c928225c4062a87a1a88b164e0798791a8aa1a888a2c508d80a26628983cb149f5e9420aa7920419d1a5890e892455e14c28292954972493a89c3c8b898a14998a9fef72055aab)))
(b 164
(b 130
(k 0x5b984814a49f097528d24f90e1f24fb5425e46a521d623998609d4ba3e42be4c34552545cef5ba848913e0fa9f6a92e5a893a226144d4a9489f25297294310624bc44852d5f2ad)
(b 172
(k 0x3e4bd1211a4bd6a9564b8e6a290ea14c4a92242d53e7c95e073a6a7c872acbd6a893a5ca12acb52a54a91)
(b 102
(k 0x20429a589a6523149f0ab4f8e449529a6956692055e91117415de95922a28972ac918989f41d1314789ca4fd13f056a92d4a55112983a2741445f2ad)
(k 0x89986578e2c5089aa58a912dc07c9c56ea561a843d95620ab7295f24ca26354f9414ab3ed412452f44f1aad2525594a1fca522c9b2d4af27cab48827e6ad530d424499448827c7ba4a44a14854a27c992247b1c55e5489f25c25dba498fe53b54549231314988a5a94be489aad5a082a7d5ad505b4f92662aacb51254d4ad4891155a425096a54a965681))))
(b 168
(b 112
(k 0x3fc356a27f93a7c9032b1fe8a9225a9f20ffa0a0a499889da225a9f2492a49da8c3c1269f2acb593a2a449fef7)
(k 0xc9101328e688c84f70494ad565a9625baaa7bb0ca50a582a1e4095e309ee6196abd113a2a22409ee808d52acf74066277878aac7b355f212b888e6ab24d2f44d4aa907b17451204c33fd15a0aa25e87bb0c8143cf94c8c94ad3b5549d31aada464ea565bbe49f908c92d53b3541668a87a46092a590be602a1))
(k 0x20a9f294ab44cf924aa384fb54ab8aa829d8aba29f296a047d9f240a4e224811244b49240e055155c3c4b9569d22a9682c49796a4515505451449f6a9f2c7030325279e2696482cac4a727d2309ebd3ecc12adaa5a8b12465a96e2cc9cab3254a24f2916e52c6cfb43c9196e9aa5209fa5b54b7579565ac84ff12e528623c90a93a524396ebd7cc04c3))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x84060000200000000000000000000000000000000, 0x40000000000000000000000000000002028db108420000000000000000000000000000) ∧
ClosedState 279 (0x80060000200000004000000000000000000000000, 0x4000000000000000000000000000004203ddb108420000000000000000000000000000)) ∧
(ClosedState 279 (0x260000202000000000000000000000000000000, 0x40000000000000000000000000000008028ca9884a0084000000000000000000000000) ∧
ClosedState 279 (0x80060200200000080000000000000000000000000, 0x40000000000000000000000000000042028ca108420004000000000000000000000000))) ∧
((ClosedState 279 (0x260000200080000000000000000000000000000, 0x40000000000000000000000000000000028da188420084000000000000000000000000) ∧
ClosedState 279 (0x4060000280000000000000000000000000000000, 0x40000000000000000000000004800902028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x10080060010200000004000000000000000000000000, 0x40000000000000000000000000000042028ca108520000000000000000000000000000) ∧
ClosedState 279 (0x80000260000200000000000000000000000000000000, 0x40000000000000000000000000000800028ca18a4a0084000000000000000000000000)))) ∧
(((ClosedState 279 (0x80060001202000004000000000000000000000000, 0x40000000000000000000000000000042038da108420000000000000000000000000000) ∧
ClosedState 279 (0x260010200080000000000000000000000000000, 0x40000000000000000000000000008000028ca188420084000000000000000000000000)) ∧
(ClosedState 279 (0x800260010200080000000000000000000000000000, 0x40000000000000000000000000000000028ca188420084000000000000000000000000) ∧
ClosedState 279 (0x14060000200000000000000000000000000000000, 0x40000000000000000000000000000822028da588420000000000000000000000000000))) ∧
((ClosedState 279 (0x80000260000280000800000000000000000000000000, 0x40000000000000000000000000000000028ca108420084000000000000000000000000) ∧
ClosedState 279 (0xa60000202000000000000000000000000000000, 0x40000000000000000000000000000000028ca9884a0084000000000000000000000000)) ∧
(ClosedState 279 (0x800000260000200000080000000000000000000000000, 0x40000000000000000000000000000800028ca908420004000000000000000000000000) ∧
(ClosedState 279 (0x80060010600000004000000000000000000000000, 0x40000000000000000000000000100042038ca108520000000000000000000000000000) ∧
ClosedState 279 (0x80061010200000004000000000000000000000000, 0x40000000000000000000000000100042028ca108520000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 144
(b 112
(b 196
(b 98
(k 0x222e724d2946d1945d0f16d7782a4832d5c6e74ed2d599ab053c4738ee6f9265493643873c5cdf25cd5294f14f8739a50f21477629eb1308a0c8524a441244293d4ba0412e8a68327c20ca6df348b6962e72f54d435654ed5137d2913b0d866533c4b2035b9e227ba768bdb42ecb54d4a44b64ea59be29c3492ab)
(b 122
(k 0x13dabbd5192fd3b37cf716554a761dd136fc3c20d4a03a9fd4aa916487216ae598d2a485d68f9d4f6770502cda4b3ce82fa7c9724c830b2ab1dca743dce1563ba6c1dcba9724ca928c2acea4894a9f29c854968e2ea408f27724c9124a850559eca3b69a5bf11)
(b 110
(k 0x4f5130d4df5355d09739d66779be6aa142cd26aea94f1)
(k 0xa52145937c0ab3a8f65962a8a16428ec52c9e2bd9d5510da3ea95062947d055b14ea59879de0773ec341e25989a5e9e9d5be9b071965466fa7a249e2589ea52a9c6f83bc4cab5349b5d4ed13683a0a53cf4eaae89f415115289e9dd5b1f49b07726e265db7ca78686faed3b276ab78b34528d24988a89a5aae9be9e9da7890d20d5d4f4f109745cc586a22df42956b3))))
(b 116
(b 178
(k 0x9736c9d4b48d3b03152b4993c450545c25e4e88842ade7691a2edf13b5aa4f3d3c412b655c64e2ad1381aae9d9494ec5592f2738d06a78954ed6b29)
(k 0xff093aad2f24ca3a95374d62291a367fd24df3b41da9d2158b2d1febca8649a265895225aa92f50376ca4f129248a5a6f97e5883b62283529e24995603d78c0c91097419171112788a2636b7d0b251074169225d0a55926768ff43cab24d6a0f142c3d176f844e5285415533d))
(b 180
(b 181
(k 0x2fd4a2fa7cd5334971dc9aa8b2525a86a4b292c45150d8b81a6dabcaf52d929624ab7c17b4b92a063b8ea4292a86a9296a7254b9c1569f1dc7b22d7a5152921adf334ff4d90a2db474a52d5152ac5)
(k 0xbabd26ca1214a518a929da52a2e5faec9508553936379293155139d5b5590e5b93e4a9bf3b055af68e929da8684968abd4349594b542ceab96856d02ab30d435ea0a2b65ad62ab4a894a555737ccd8685252aab1a535574852850d4954b271398290a97a5225e66af6925f929768b39cf2d5b45150a50897b7ca134af427ce75ea964aef))
(b 124
(k 0x14e32bd3c4934bced4347880baa53c63292af53e96a1a4384faf47d22c776296313)
(b 164
(k 0xa59ec1503495171574157a4aa5a12e952f4c39495313)
(k 0x5ea0c753bc9f1134f9da7d2a44a552c310f9494a355134ecdf869de126bd4f44b4d2b13c4aca4e9dc3427e2649a0a55a0e77a96321630f1cead8fb0d41c14d3e4a9be4b58d335031f4ff27e4ab7d5654c4c4a506252693a98a9e8abca53e54b543b61e82a7a6fbbc44cea7f96a86b0ec28911761a0e52a0676861cf461af25892612aab214a9529db194951351))))))
(b 124
(b 162
(k 0x103aca8c5381a53aa327c776497a4349359851c34bd52c844663a7fa1aa684fe4b03159ada770f3fd1b5188198a2eab044aaca921cbd48e7e59889234a52eca926c112594f936ab2cd469898b13)
(b 152
(k 0x11d4952f314b940d17062c761e86a2e97a4c3257258a2e62c4c2061e86a2e3bd0344cc328cff43512ab)
(k 0xd651912408de418fec90a952a2e71a9c9b1dc226a3928833bc44cfe449062fa8d4a3ba7c20e92cc4ef4752145d025182ea7cef4483fa8c8352aac0a69b5462214abd54662474a711d2e93ea8a6c9d49cb3838a79368922cb361b14242a3314a95296658886c3d1120e77a332f40d175388ea25172a4a50e327e0e51af50d2cd56e7)))
(b 106
(b 157
(k 0x5e63b5143c40d869cc351315634842a831d3bd132ad1319119b2aae82a762d61b2101a576836694e5b85bc149314e691e57a598b2c152f45d132ccf11e5533111641c695a5235e94e5b82a4eaab29cb70224be811e556499234d4d2bd215398c93b49d1d485414e61a153652cc97a2693a7216924a04791a53955af66311)
(b 127
(k 0x262bd2a29fa623c81b5669b49c693d60e8330cb70a8a551276a0a5c96e7a89e9db071ad66b51311e60e113194c4694a96e9f0bd3c91d44e0e2258624c0939bce31941d7aa4aacb12d49b2cd2a0cd4aaad21414852dcb33b6a311)
(k 0x21eef24e98a427ac1c83b0c872dc41c7e3f94e26c9325c91284da5582e9c4a34f855c1420e5f4b8fe5393691c4461c849f408831fcc92ac34a7c98a067a5baf44861e7fa322a62616eff5da06f1)))
(b 127
(k 0x255272e4a74c4d52ecb705dcc4953b54e4e838a54ed20e47507889be9e9ea7683cc45654ec950ee92b7e628155af40871124cb54a93642a429e82c45355a54932dca726c2c52a4d94e5b97a893a840b9ccd26ca7214b78688576b0c0949bf5b3c52b0d4f421b11949e214c9b255bf3146879224ab29c9d2dcc326ddab3)
(b 115
(k 0xaa40a240c94ac85e288a4a9e9ce691e44761a88a84ed4c4255e25d9ce6f9de6a9dab90205c6ab44cef2ee326a9daa92443a94e6f96a5484f61e739d4949cf0d44d125c92276b0c49de2888b24e8f1255be54529152f12548912786b7d1a435dab3)
(k 0x14e4f92e4d9462e9522caf429cf1989265c99a8d274a113d539724e99a509be484ab17b2149b21ca748e23254f4f50594b90a4f94e4d953315e9e261a0410ea09ce83a22cd5087f29c25dce50a7a4e96e6f9a49359c345496a9ea1a429865099a1032913188a4291a7acd04fbbd2388c9452e22989319ea729dc5d7aed))))))
(b 134
(b 112
(b 180
(b 196
(b 162
(k 0x12752cc11365d94e0ea694b93f132cca58f23895e3a86246851576312bd2aab)
(k 0xbcd2ceb2d08d3bbfc972940929f5595e7f9861d4593fd2e165223caf426cffb094aae83ca7c9122e9686889bfc774355d4bb7425e4e5995eaea6a7f88d25576234752bc294af1d6969f0a5dd61a9555c042acea26cab57976469223e8d2069b0ae275029a6e265d9165a07dbcc4c3aaacaf86896c4c2b32786acaab4d52adf))
(b 181
(b 147
(k 0x45c9d474ec7750c97a8a96a76a1a4f614e40fc9b37892d0c9114d3e24e8b58d2c3e94a3c936599873514962a0eb3a869c82c69252a87654364e9297914c92ac50750e8e97)
(k 0xa663a955d1dd393fc1225b4f9364a9764994e4d57549d254baf49d98e24eb11753ba4a8aa1bc50d0a3a5ca7314ab1e93e3b8ab15c9298f47055a34eec5298769d57d5653957476b1cf117996c34d22c2692ec914649709192cd52adf))
(b 191
(k 0x106b11dc2c50d6ea8e0fcbb2cc13f4ba8a72a580c1428f434b8fe4f831a5d5b2d5352ecdd21d4a0f23f13c9737cb54d4528c6dd3c562a107f4593e9a8ee43838af47b38c834b976434af25562930bb2e85d498f64f8a4abcf128a34892955892551cbd1424a9762ca6a4bc054a37d013c42763b1fd6e1aab)
(k 0x10fa3a84a745d050dd8ba7c80aaced4bca5a068ca4a8795678881a97013c66e96a5f590ed4657a57a5a78919101a1c5d232ad494bced6a85d494631dc92ac45ebb577452c23ba5e8293e27e969a8ed5d82ea54ed4347b56d573b0ed8ba7ea1a760ed4f8ef2550e8e9796aad891a7cab2c44b8ea5598e4a963251398dc35be1434bc8cc14bc6f2c5baef))))
(b 172
(b 191
(k 0x10391a2e5a9d627c58c0cbb2d4ebaca966fa4c2cd2e3f9263b9364393e292970929f21cb152881c8d3b37cb51dc7f3ac8727d0d16a4f92ea5aca841253b4f88925c7321c9b2cd6a2d4b32edd7052767881f974b386a8e9a94926aeb98824a7c974d4b552840e1f353c562ab)
(k 0x4d5170ab52a1a14e55a84ed59a333b48c2c4b35a9be9d9d68b93e16b2b52d1b07b87a373b55cc44dd06024a946991ce53e86a1e4ac0939ed9d624fc8d252ae06d5))
(k 0x2268930c4b62e9da5e9292d2f417a9f8296b312cd25a3a1a276ef2f40d305435de9f30c87a628397661a723bad67a81bb4f11252ad1930e1e4962615989d842972345cd35186889a54752bd3d2f55d53424d764392277a9a8ba5e6089d9cc972d446e9af155c3662df)))
(b 160
(k 0x20eb3224c94c4c30b34b9072842460e6489188a063bd1cab27d7644af42c51388a62649860efa395711484c3205315da2edf11216381b54c941d625c91148d1721cab27cb95dc0420f13088af5564b96257bbd1261896c5d0f1318896a4dc1d1330d66c5)
(b 152
(k 0x254bd2bc4093a4a95e09588c6491a228da770d1594ac04ef50986bb2e446888c4c77c353d2352544a628095e434c344c793bd314081de4e3c90f3f534dd22286a9697bbd425cac45793609faaa1aa11fcaf5d98a6096a5c96211150a5eb12d4af26ddec7)
(b 120
(k 0xa7839aac72ec930ba5d92a619ba2268963c6409381966b191a0e4a8aca546941d929d9361622aa0f2124d7701)
(k 0xd3594a84dc7faca972327c5653791a4f116a9d683ac413f2358812b113f90a7584f9d47f5aac64e73a76a526c4dd2727e46a294a40c5338ca0a2214ab524eb3274a8a54651129681a225594e93d160ebb034d254a45821d7aa15e4b53158e0a524eb2712ecb10972960a2ecb53ad0a207592d52664a0425c8326c9329e465d893b1e224396a75a76a12ae02b3)))))
(b 141
(b 112
(b 180
(b 122
(k 0x899c6a30933f942414a129498a4e4e97304c522e538fe6283fc9d2f45d2b4650f4dd4a10f1749c829fc8290ac598a2cab085628fe5d90e4986b2ecc521c9355892a14a1295314ba5422e913750e24c49a5e89c5c429bd4e93826c9ca12152e25e8b25c856283dabc750493d9828324485558851e49329294a0298c143aa84fe81)
(b 116
(k 0x10a2c922b12ec8d294a920cc52aea390621563939c678a5c1fe0253a2e14a412a48315dba07ea56292e8b2ac5251a4295207f54b754a1bb69284f51fd8e234a1214a978a040bedd4b9164d9c6419262c4a124cfe12e836284694c931a414cb24190a489bd5695)
(k 0x509c48926c753b55d214af4b50d10e37b041fa2e71a9c8292f3b58a438fe4f8dd608104eab125c589fc2f22c418833f9829f508c527c7f284893d43e8d29b912508fe815381e92242ac49b29cc520c529229f07b93aae62a8e97a26974ab1cab)))
(b 172
(k 0x2872750a0d4b1d52b41414ac791a565092a93a7d0f040aad7a4a8a709542aaced4898a50893aaca7284873b50613650b1d3f3b147499da4ba4e6e90e28e934ed233b4fe232bd14c9528d564f849d42c71239ba8e93acc9f2ad6303)
(k 0x414d2a55848931c31552948ea4893e7b8b3544246b394cb54b4e49f86844cb4a98a853a2b471667f55c871bcab27e06ed09f93a2e98922a4a529d84fca4dd4c51791854840a9c48a5ca93168ebd27d2d053d1e9296a5f1518a54a4e55a76d096729d174ee46097abaf4c74ec9fa383acb4bd4ecc761ca6264949397aaba8f3d3b49f2ad134142f4de6e92e4f9622c64e55ca606f5)))
(b 120
(k 0x127012a49d1fcb308ac0dda25602a712376852a9c952262a619036e8952747f374a713a5994e2349f4a94b2380ac4bd0831fc286424aa7cb140e025e88bc051544d0f08997e8f031213d62a077a19632380a7d4ec70a729501418a529c954f9861daf523552c5)
(b 116
(b 127
(k 0x295011263891a638951a4c794892a1b3f0ab4690a5dcc493bbcc3053429368292654b75031112d6e9de619ea7b8ce9d840a2454ca55188a02ed)
(k 0xa780a8c9538c24f114b9da8992651a2e53b7440cda16940c95e24894a909ea12992a045465682a26ed6e93a0934a922c92567195609391a548593c449392759ced10293919570380ac41fcbd22c9526c6f226220ff23809da4dc1be067aa8d171acef30d4e244ed44d03093a552e28ca53b4a10bcfe5393620b274bc85116ed29cc137c45bac7))
(k 0x2b31528d2329425d4a5793e5d849ece9bc44a727c43e8f0358b1c4455612aab29d22819864a4b140452af50330cbb63bd4a902c9764fb7515508911a4811233faed173054e4d88a976a76181429f8091209e89080a44d31722a9f53b1d5e4e95654bb4c5))))
(b 116
(b 180
(b 88
(k 0x297174fd1b314aea964bd4759d373b40c17c4b4b9462de7f30e972990e4194e1e2a725e0612ced1a51207fa5c5d470aa9a48a2fa4ac54dc4c12d2e4d8aca6cad4a52152541349632f4ad4a521428f125d6d5249b50a0b27)
(k 0x78d74a6a32dca7113519de8916ea5a9451d178996e973142949750a5e9092282c9c26e2e14b0752cb14fc4db16269b96e3784bac4bf294a193a2c2b562378a282a825086fc4c91284ad4b844dbe6918434a0aad62833a854a95))
(k 0x1652254525a5fab2a292393c85515043ae261d71392a825fc0c77a27051427688bbb4a1255219da0a2bd211d70529420ece528b245a84bf9398301))
(b 181
(k 0xafb09728904fc8d726f9429dc84a50975094e4d98a4484ba84488d2bd1e4c330489314244894aac5be20d252c49f3c49b08b4db145893e4494e439e26185a47a3ca6d8a8122e0ae491e4914d9864494e9705f5094e4d89f4a98209793a8434ce48941a955b110a527e225d9825782953f1145521509724496228f032251537d394844e54a44a0e90c454ebf)
(b 161
(k 0x5fcdc9f76c8cad37c2fe2aa8a8261a7b1749cc50918bc152505ecbd4a5b850542b78b98a0495632790a54a745cbd3045ba2ea16f82fa9ca11dd2727d7e24e812dc12b5197c949f5e55d46c4db14b48c5d2d3b5163250a1b1756c44b9)
(k 0xbd0494ba84852e41066350973012fc889225c8917694a42a8a83a0a49c3c64f1153d153b507295172e43d9da5ca4ea292e4a89f445274ed4b015085ca8aa724e78a428ba72a294a8a89dbc62283a857ebb0bf86a3244a525c850a249b37e421da9b224912549d9765f95a4ba84a530622c3))))))),
(b 134
(b 152
(b 130
(k 0xd2b54bc6f2140fd4e4d98a3490e12588a32912654156c4cb1088a7c695691d127899f7114bd1958a2a5cbbc898794449940d133ba0223b01434991f4912ce58c45f6162fb13c8725c9d315012d4d211d39a2aa720c7721c910e69f23a1a51d93a324fa028aa5d42bb)
(b 112
(k 0xd29d034ac53a7b93203b9a5629d1cc6f24c992824c892f755c9c7d9274552d4961e97a6aa4a828c902a3bbc2b2998793a20525a0858c952b88c4c88902a389712e4f936a3c4cb124c1ac2d4aab144c9724926ab87cc406958d664e24f0d4c51f7d90d10d348de49a6a59d0d24c7350eda5ac6f1c4993dc154ee37ac6b327037c9d0f58a3614ce6a18d2222acc34a5a1f5d595754551724cc55701)
(b 121
(k 0x1212346944444e3a99055a5711205154c9fb3113a88a62559ee90c644892f4442fa4e5593e3d953633489d285214c490a048d17429cf20ef3f40ce67da4e3fa663b0d0d2a78b1155aea1b2147c939391f4951b456da06158a641635d9393239926389a6b211aa1236ab454810494c8f239926247814fd35409732104ba0562348e23dbee3a093a4eb2992e4811a4264755c95e558d28dc8451d3b58bee6301)
(b 115
(k 0x3bb0c4e8ef222899de8e942a88f29d86986989a45d4acf70559ee49449422c8d23ca220929a4ab61a24ca8d0acb246511155cc51387877994e721d193de3a9909ac4e1e4850d475316487ea351d40c5061f1961a0416a49468276c3274c4d28c84c8d35952ca3a6a9da3b21135909265595b8ea620fea124c891949dacc9d9301)
(k 0x204b50e64ca328692261aa5012bc618271e50d1bcf724c654693e053469cc793492220288cc47d195591ad4710da7a329891b1d3dd32ab)))))
(b 172
(b 112
(b 141
(k 0x14b3eca54d4ab08758926408de7dd644c6ba71a8aa59594c62a24c972ae4e24e3fa846f24cc18f945444ab49d350b149a2a8f94a348de7dd66065907f9398298a2a818a77d835c4556751271a4ab4b8fe37926831267d898c14b1284c1605590fe55a962a3ecab0e693284c10fe55a964e9f)
(b 121
(b 196
(k 0x296b1075db62a3ad1193c151b1065a8d2c08e23a87349dd69daac29506919529d8b4924b11c622fb)
(k 0xf64a8cac51f4351b07f58839b8d1b5594ea50692ad623150d47c871fcab156930c0cd43224a8234a3282ac6da16a41c34871fceb24c2acd2759061e8da3f81dc76b51fc9d494eb2aac6b208350924b50812d9fc931ccc5059399623a8e2ab52c9c23ea14b98a559262232547c75465053ed622225b088a8492971ccc529c93053418451c4e63aaad4b45))
(b 111
(b 196
(k 0x27cde3d3c497604127c0ac4da358ee38ad42d64eeb0599a8d6348e20fe3bac4712a92f1103ad0c6946c59a48a9bf56a4ae760e269455d6019189747522499294690712e95622730974f9d649d3b5a8971ac716062249)
(b 106
(k 0x868314c5b1d45f1bc9721c608aa2987a02e311f90e07e9f06c87249cc93)
(k 0xeeb127c871bc92a6aa4a326901a40648335588bb891d81263b5aac6827e92e388a190541304fd1a4710be9339834ac50d24db41256a106731c5033790e4f8b696455174691d44656a3aa8e49588348e23b49d1441a1a4f8d23884e1074327ceb3790e0419b46fb69042d4ee438de55083249a5621626d1a47105f2e9d6732752759)))
(k 0x370318fcc51bd628b26c5f21c2a6225a8aa3088305b1847629ac45f1edf601d9847ab120d427f24c6296a4990e1f68324c690a42b4f9cc0b28327cb51fa3e124839c6ad8fc7b7d831ad4751cc7b27c094b234a0d4297))))
(b 127
k0
(b 120
(k 0x2429f23e27d315651d41562609f6d539c6050211b59525195053b4d51d50a6224e5d828564aa8d077408833111b1d90b2413e78a3445556420b17d906da11f15642b5274a710293ac890ac4a9264430e4a7554a12741cd1a38a4e3a1513a8e30546c4f962fb03fa35624c8329fc249d4f14f92e4995e39c8662bb)
(b 104
(b 121
(b 106
(k 0x4edf6b11cc5f0a63ca7c49ce63897a3594e3aaac124c6388e62f94e308ea97)
(k 0xa4a753b2f4932d4a70b13a94e4c8e649a22439562898f4532418d4e4b90e5599249d64558493f479214711625393f59408a25527627d3f3f7028890327cfb46eb23028cd54932c51fa283a9e5111840b51193cab58bf44b83bac56a398c209eb149d664e690738689d05449494d2288495651a1629d25c9f6385ac9c850f4731e4310532aa7d031d))
(b 106
(k 0xf29727ce70fe539c69dad4c92ac22b1140c9f3f82a9024f8c27f1e5924b813e491e5111e9fc2ae0671ad63a03734a0c75184871ec790e71e98e0f46117c972d4632482498c671d4b514914a3e611d9fe4eb1)
(k 0xaa8d1a5195a8b54e80928d2dad5034ec88a763a3a893d64751378a81551a7f1a64e55c444ad672fa0e55c0c2a9269f6a8444fe4926aa28f2aca0461274103357e8f230a828881b4612051a3d9fc93276b24103b9251a4c87a2e8da3c93b1d1c681adaa2a3207677185191d493939a592b1)))
k0))))
(b 168
(k 0x4c5e24eaec7da1e8aaaa70ac4f724a86a22958ba7b845656815450f3c5115882edef1539d4aa1314558b527d513ecd24887daa30d88a2a119789f669584316324ed451525a8a93a89c44093457daa273896bed0288cc65622b412d52d0ef86d45110e612eef444ab7d96b318782d6a2a4c9deead)
(b 120
(k 0x162812b4c71135898e829828908158a3a4f9de64a62990f18c9aa988814c519232f1374fb61a3a1318a9f681474f1465552757622b1d26cbb08ea046f8aa44b51f58f21)
(k 0x45431b253854b275e4bb0a56ec4d3b0beaae2aae94b3112d98b1a6aa323bc15779aecc551464930f4344996286a320d2972ac930591a64eb11c5761c2f1434dd47e2608325384ab2a27dc350f465de9d13e6089122c7f1f90e5088c9252e25c5b1624f94e43a8448b043d94efb6a86f314112a57d9423ea7c690fa528d245ac5de2c4a18ba5888310489528ee4db7412f4b86a6a58bec3151648c7e26c7)))))
(b 141
(b 112
(b 172
(b 182
(k 0x3ed432ac814353124cb106150972b292298a7cb495e98a0a1634b2858f111567d92658c0c919229ba4e98a8ea2a6a88a82c0905284a73ec6f2c487316b31f)
(b 164
(k 0x4aca2a4a8293f273e5471229a8ea4fc5c2c53ba5a066093e1bd032949327d314edf723)
(b 103
k0
(b 206
(k 0x93ac4872968788fa5c832446f1d64e223051fc852bc937190781af425278d66d27d89db8c284fe4b9572712e558df0307f509f660c7cb20174a6ab1eda424f1147edb0548803d9398d429724c49cdeab30506b3)
(k 0x14d3b07f559164992e3747f25e3f273ec9daa225cb12ae0a71a444b967284bb1ec93939827da0c41d2e1ac8524d623781e9275d559f70312571888ced3748d25aea6aba8a1a775d3e57587aa212e55a3f5d0535592e8fa4493014d5769628fe49a3e831d64e10f072be06bd)))))
(b 164
(k 0xf994a4c89a0a62a2a2530744ca74542152f1140cab2c68e812527d8de62a2a82a74214936ea5255855b146f4a53114c7b30494ac5221fcfb25d521bd2907b4b8defb44c495f6c541acc7ca8e1a4bd88a2e8193e105a4c8d130977c90614a7b4fc940de3d4b94f117d83ee474924a8298297c462a1fd0303fc4d62753ec69304c5102830a1a39f660a7e52c7)
(b 180
(b 116
(k 0x26c8b08b978f6a591229b14a938c3ee4a6e90a629427f08293cb242922a38be0f493214912a4feb10f6378d241862a0c4f17c6f51ce14283dd452550a1e24f0724e7b26ca938df6970532e9023e849e04d6348a4a4b474acdeab)
(k 0x3592f310971fcb2419221c4a187a04508a194b05a8b0224e9729c87b482953ea11668a5886f29c9b21c9f604e122c12efb488d2c0c34488d2b1969810f4b11430f50a60b029122c0b69f50a0aa58ab1ca9))
(k 0x12d4acf72049d0fb4b897314ab41962262972c47f54acd15))))
(b 120
(b 172
(b 125
k0
(b 167
(k 0xf5539bca51ec9aa3e9f090a05313fd3b5ad3e298f68f94e71aec93a3e1f29f294912ed1f9183de4e76c5)
(k 0x11f0bb7ac8cb345d270672c63e7b9027a84fc8d1520cb35dd643e562a789f0932f8934f9273fac646a111f59898a7d5149dea1371f2c42c5225d94b238ac142054e379265287747cbb24ca54f99213c171fc7527c29d272d9126f0ea828433b9021029f49c8ca55888f9f29331c910915893e8e8918e6997c9dd8b21)))
(b 188
(k 0x62c551f27c9b2f4fb14e47ca727d8a6e9629905393efb409ee8f814cb64eb74f7265620eef72758a5ebe413efb5d859a4d156297aa50a37c91f2c4489f28129481a0a8aa3e6f53848c14f92958a1f673314dd51d351dc3ba451f13513606538e28f98a4ebe43fa953ec7)
(k 0x629c305494a52f412541acd8afb3e51511d6ea265297a4c8a727c1f2931fca58ebed7613af94751558897b84991134e9f682be4a562809f70903134bd1753ca5512851507ca054e1478ea053eb3bed8ef5)))
(b 116
(b 127
(b 168
(k 0x21aa92a292a92969a5010a9838294d246a2cce3dbec33932959362927f54a4293126348de2e9324092241a56ab)
(k 0x20cfb093839c25d98e1f64526cd311083a0d267dc04185017aa768f9520e190bc4bd2250126cf51278098e2acf126c8514c4d92829c04c787da425c9a4d9567da034988a040a1c9e930131d061ec20d3280a4c8d081838a2ab31c1064563a1e98a026988ca410297429627a956162852ae0291))
(b 115
(k 0x46a1a4094a70c44a9048c1e4a5241fea2164c244922c72642665248c96224adfadd274359169b8f6b3a8e83842b74a32247b2f863a444864edd41cfd274de0de21a255612733a3e8193c35aac85498a108294cab8781eaac2ca864f11484850a1638a69124655a5649a9690c0c43d1a7ea0a26a4255b24ff01)
(k 0x1223ed271229b22e2296a06529267e9bc4b123134932160ebb38c5e87b1bc214de48942dd3d4a485a57a81224692947b88bec4a491378fe52c058e7e91a1013fa14a13f49d14a5e9fa2693a3fbed7697324ab)))
(k 0xfb17c932948709652aac12d2e4391f5da42939ba4f9821598a886dd09097dba4fa15231278fa468894a7c9fd62c7102101529f24caecf75e93e70bf4a903baa4a74c8ca2acc527493474893849912e42932489c262a057a4f9622229497a37a0289a2e6293ea7053c44a313c831dc9f7da0224e7f4a56260a2a0cea71fca321d7aa12258ef5))))
(b 152
(b 181
(k 0x1029111f4f8fa48ae46921cc5127605f2091b3a054347d4188ab4c3242a094e3f9724f93262aec17c43a4aa0a5a9723ec57c89aabaa3a3e8ba5d410b3c9ca63f90645b1622b309aac294a5af959a3210662c9c5340d2d3ec0f7677d8b634b0218a851a49f17cfb51ec627eb32453b41c9622445355ac89069b3b153b089246229aa33259089390cad485030be4d64ef945682b1)
(b 167
(k 0xb0aa3255541be4a449031d45c26f1d58ace91a2f011228b83f474ef2b4c32dcbb1ec17cef2467693ac64b8f6b192c44069589365dced039292e8b9f30d)
(k 0x1633b4d4928b4963254b56130e4e8c91f315df114a51540c94a02f901bd3658c96060695ba3a59a4e58987250ef5bc5cbb06926d66c588cbc20e22107113e519475154b8f947d155ca1a2ce2ea12aa868b50b79298a488f7112f5de8ba020d325474c54041673bcee4b0d53d765ca0603c9126916d624d943112e51945d861e50d4654f554b9285410a0ac52e5a8aa92c6f5cc0df321)))
(b 172
(k 0x47448a769391f2c5f3212b42b52e2dc4bac49f21d4a90893a3e973e51709f30a950d5da84474b1495f612288ab30547535162b950549041a1d2e58972a1938186925691242a5327052a5c7f1828793a86ba037a5d832706f4b96e52bec3e4b54a49193c1407e7952a3e8ba868a1f2a11bc4b4ec50c7d052d42c50a214973788a50a4642b3)
(b 180
(b 182
k0
(b 116
(b 127
(k 0x13681056d464e5b89a44936a4c1420e4e448ad4d96e6913694932488c237962459125b841ac4b722d5a85)
(k 0x4a52f414fb106ad48449cde2f9164395a1bc4b5bc5c2b50e204ad50562127b4a43255055d37a243e49a508c294a2e56817c972140d674fc4b5028bbee260fba49423498420eaa068d32905a627652684d949367db02134852857a44a04063aec4c7aa59f682885378d2ad93a5c20b516356957481308972f5420971e98c5f07a6f21d5aa5))
(k 0xa8be535285812249749425dc225d4a379df5d0735090e07325c7f24a854a4893745069408ba21b2545d22059409ecc552c48a25df2d)))
(k 0x2952d89aa2081de5371d2ed1922a81b0d1f2cc7d89f2644b93e3b94e81081948eab1898a39dd278c96e3783ba041dd029f3ec1d4fa4eac43ba469a92e6f81be642b9))))))⟩,
⟨(b 163
(b 107
(b 175
(k 0x8096517454484fab9098bfd110815f9d721a58b35ba3a1d7254054145d1d4462acb3dc45602aba225f95212e91294a92e56626d152a4fb55d02d31174957a948aebe5feab88ec446d2d4b92de4209b5cca54b96b6425aed32e8e5aa3a54859905f61a74544c9d474cf4462acd)
(b 165
(k 0x11f1458f8cd17e2a7f9f3471a6b753c4b68e8eaaea7c5cab)
(b 195
(k 0x2b481052c450d7da526fa3e54acd252e547048a94672e45f3acc65b8709da972e4bf43432a2aa52c85bc3513454da0b25f8ce5f1b4972e47f40b2c408fe5c82ce225f8b952a39d6cf1da3993a8e8fb2755d3ad173fc475f6a91f71551cb21befb3b869a7275a2b0d3f502cd0ee369fa8e8be8c9fe52877a77518b9028fa8ed9)
(k 0x3344445ea799e131598ee7a9526b9da2b172d44289ea387e166970ac73206266ca3e13252a149d2443585e2f8ae279b48d09d2785e0bd227a96e6305f988ca4d9527aa04678709646d052c44b254a52d35993b6c8fe2f5748c66b261fc82afe2fc7f8099f230bf7fc4d15a381fd6640c4eae67))))
(b 119
(k 0xeb2924ca9294295ff0112e2eaaa98926df1227da4a6fa1a2f8533dde206d1d662ad2f52e122ad3c4369eedf2a5262f47518ca904ba4602599654ad31320aec44914850d8b8da6f9fd3a789423b9073dd2537cf14982cacc2582165e46acd21284bd41cb23bc4425e9d869321fb7d2ecb)
(b 99
(b 116
(b 191
(k 0x1bf0d053658be40c45053e41b55a5e94a2f005342c34e16597a5988888a1a368967ed74816f9fc384f12b4814a4bd88a5a1330d6f9f29302f83a5a3c56763d8b60c1661b6b58e2234dbe7cbec2c90282a428e9fa2b4ef54c13ca643dae1a0ed2b54d6b334cb2b6949027e94e0eb505550d4174f5b44d4b3d8ce66c7f19eaea99ef1f)
(k 0x12958d131fe9cc8cf53dd4b0474fcf71f11318d3f2989e958534751f435132c90357047eaea59645e2fc5c2babd88a0213f95a6d6a49c1c869be1df6b41c40a1b2f88a5a7ca3e0b23285e3f08ba3e2f2c902679f27b9c8889ed074d9eafb))
(b 104
(k 0x2f4be4996a4daaf0745c33def1f3e4df0cb2c922434d931dbe7c819cbecb2442f876df3e52641c32d027b90d6c93d6a0cd86aaf5b2a682bdd4b8fc9c103112f852d97113e49b839a614b40c452b24edf0df0f9dc913e49b1394068a8ea1a639f22f3d840a7420459889226fb2cf934c4353a8e96a63b3ca6fb)
(k 0xa52746d20423ed9204ab3ed5a7717c49d9e4894a6986fb6457204a5274cf13a408ae6ca22cd56a6c0be6fc9502669964c93a05f3f9f693922cb07f9f8be93b640bed9888b27b8da7eb4d4a222d31136fa3ed93e55abd)))
(k 0x3d8be2064e9f99e83a846d26c56849e3f11484cf32d39508f159b343a93a5a9be45d4537cd9548fa5fa4a52850c94ad2fc7724433a957a78888bc440a2e52aa40b2a5488ca0cf25409b27b90a3baf5a621aa124cbd504ad10d6fa6424e937bb4d311e2a59be7d8df2f4ca142d9274f72f64e3ed5215a76cad19434cf4c51d8a964469327d95a76a1a22eed7b9dd9aab))))
(b 159
(b 107
(b 175
(k 0x143010da6bafc8f274a9242808ca4d9026dae4e9264ad2cd09081509fe5997a2cd152f52d899d277a624c880a948d21499849b608ac4dda92d1ce91265e90a89a6224aa53fd3147e130136cdacb1d2a3a02599012744e8329031f36e8eafadebf8a921602659d243848909b68f21254a0501242e92cd72cf090c268e59a0610284a434789840c75215448f2753d0db4a61298a0aa6a3b47679d2cd)
(b 187
(k 0x212cf3e50161c14740972cf35dde66a2e88a0a61a7e7a867cfe03430815ca1a7a99a2cd0d3e419d664eb3ca5476132f1015c93243a625299a59986549ea779f26d82a46577a625cc248113184b359e8f)
(k 0x125425da8ea1a4959e1259f8ae034326210f0933c909fed710a4382f01a1c5c8f3ed5b3e4439967ca4a10f033e50d45dae445093e51945d9f2f272409669899e74843dfc5b1bc5299a6314739b1ead89e439de98abe80ade2ba1864d572b90cef1bcce1af7f4542e5ae6699e778c65728e6f21d1e13b092e45699a679de6b9f2593d4669de84a625690e810cb8a90e6f9ae7c9b65f13)))
(b 91
(b 134
(k 0x265032cc15edf2b4b386902136b320e47a74992b63ecf32c4251f4fd3608f8fc25059c897a3d6331d3f8a8a131d3f2ce06ed)
(k 0x10931cb526c67ab481244c337cd72fcab2bc4fe0221b0141d967695a3c5214fd2f45dae22ad7424f13bd2736cdf8f863c5c31d013db5ccf2b49d37c65c24930d780a32939da7c9866dbc4b247d15107659268b97cdf196f142502a10535db091ecc76596a6f90d36de24c95a424f14088699e9b274db2028f932569e3173fcdab3))
(b 95
(k 0x335535b2cc9d1966b8c6498de67142669663bcfb678959dea12e5ae571ae659666793a5ac1c166932d59e789f263a026b99652835cb290a8486b349936e2a038ad4a967c24d72e4db3e4f5618405434536ca5acc425dacd050b5e964e966669b7218386fc3444566f941c9c9bed718c59942275394459a54852c869b2a49d84b3ddf1f)
(k 0x3dbed42d736ccd083cfdae549b66699c4944726ca5978cb2ac7f33add1f))))
(b 167
(b 107
(b 175
(b 78
(k 0x172aaa3ccb2fca497f1d47c2a5a66597ef72cca5abea7a7e91892b6d4f819527c857e637f4fc9753e3f01)
(k 0x2359f092cce134cad2fc75264809011bc8f4447347da6a50b367ae490a62ae8828a952cd08d2649d28ea924612166992748f263473dd9a0ff01284f9274b5111699ee8ea5ea3a42915283991e59d2cdb2dd03274f74b98c5e852c0515425a65997232a065f95221292c04b96d99a1219fa5297acd3148c92a631d10384a0a66a2a90a3a54d1d9e81))
(b 187
(k 0x23a67c5c9d3e421292c75391d5ae5993210d2ce13395549d097a699b1d0998e9f290a1aaaa2a8167cbd010a9699be5c9f2262cb13b52a12929b63a972d38099a2a50d37d5d484910ef5a8ea6d9528106521a2aae9524559a5967a3c5f9966f879099d44e65fb4cb980a7af7)
(b 172
(k 0x1115aca93dc296fe7bc8d4706fa628fafced3f08e8ec934953137def4f)
(k 0xcb34d1108f699727e9029133c3687e979ee47b7c3de06bf2765697e5483f4cd3b5ac4eece4ba3d0311d2ba722cc3f264631be9e4ecbd9f0d02431d86a132f5fd2254a7e918435228f48ece5aa060cf24473274b38ba6282d5c122a52a63a0c70d5993b2f10d699eaf7a7b841025f9187e09791a76cf5fd03478d736d254851d4365ef9))))
(b 99
(b 175
(b 116
(k 0xed9eb51cc7b24436e0267812c76cf2fa04930678ee4ea58a24ca623d8e64da026d96e7c9642d59e296b59391e489f234e065b9b663)
(k 0x1223a9024c99ad333cc72e4ad12167820642a5699b67f98e9b0592b46d699964c9b663adc202812dd96206f712552a9e8f9b681c05a6bd242638ea4896aa485f18e222c9f21a67336c40c44ff4860243447476591f421b2b5a8ea809b4c701d682718e9b663a059ea1))
(b 187
(k 0x292569364e8ea5c892ce4df48423cead350b5cb32640d388a847726c36da6b3088a94db11da68fd382f4e2d311def013341de811e4ad508ef2b4751fc6f1dd1597882a1ab3334774543a8b23b83ab4c5e34d154045945d2149436dde9ca2b0d27a85ee0571d8c640accb92447506d2e9022b9be4e8df3188a8ec63505333aa851ecf)
(b 211
(k 0x1bf051fa81a425b8eb2523a9696a828d381b84c70cd679a65b9be12f37da648b3d4207d97b3c9140d670d069c0cdf33dee5696f01)
(k 0x5ac4072eb5c44f71ee889c223d5f7c9af2307f272633f1bc245c26399e166cf34cb736c6f8686d91e570fc6f7ccbc1edbe0df50b5ccd2ccb73e435d227ca3cae1315994ae135c7e1ae6f95c6f4b4b555e7e0b598a12e113a50b5c1316fe5e1a8ab3c84be65f2b22e9696a82a066fa221be1fc9d173de1a0b3afc45f367))))
(k 0xd70ad11dae4ca2e122e13e54a32c91284a937cad2ccf936cbd0114248836a4435cbf37cf6a1809327099aab0df2b5a6549b66399608f95a4a80b5d4224ad701eca72580886b0d1e66cdc50880a850d2b4e13d85ab3d010df5eb5def4f559dd1f)))
(b 119
(b 175
(k 0x11e672b49d0fe4e9425995a972a5471b24c9865696669996a719628a8a7789d35cd934c9930caf2ccad8488094e675290134cb33e4202a15eb5cdb0b3768ed5e8ea90b2d2e59101699966b9f22023fb4cd932d5b3e4b34b9520cea52a503384d755d2d0b36cbe54e6d)
(k 0x3dd5a7891e3ba8e2cd4e1d48724459e6697206a71dd96e1084a225965a0654bb43b6125491132ca12b5fe77b5c4455f4395229a7e4b94ea789321c52a76819324286c9b552439d23aa22a725e8701))
(b 107
(b 78
(b 173
(k 0x1732135cfd42499504db2fd1d16d7ca328ea42a4a4a17292a8ef994a2ad93a414789a5b094553d4fd29769fecb2969fa9e2141114352a7ed92b54fae884a4acb364b32e4ce2a6a525d255fd170bd7b9434f2e4ad498a13fcd92f54f3a4a92ccbf1238ba9edb2b68f01)
(b 187
(k 0xa5d1d011096ca0290966f94fd154746ca4a2b6ed49509a39414252548517bfbbc2a65a69a02abadea2a42668bf4b5b6404c31d5532862af7)
(k 0x43c05eedb2a54b080d2d3f45543b48d9484cd4fcff9e86ca3ad7406a6405d2b519680865b862a45501549b6196e95bca952d7e26c9f8ca549d35b54d6f50c50ddb1523a80d2d6b491b276a127b9525f92174d5c6582e5af47365de399662e4d92f5552cc652fca944d1d769fa196bd30c99334b334c76aa4bf36dee09e43b2dd32d080bfd5259a62a8a4a505ae5fa42495b6f9)))
(b 88
(b 173
(k 0x4297cb9334bd1b64b94a65a825ca4a3f59a67129679b65ea7a6ba2a659fa8e9d27d05cb6c9e8499a439012fcbe931215ca2e2f9b68a9d2202a917cb32e4a584813d325ebb59b47)
(k 0xcd96bb5093f4f917b01090b3ddeb7a1266994e90fe5a92e172cf404de898ea4385eafc194a52f68eb555cbe9b19e6ba525c99a9e97a529d280aa40cef92a4bf949d2485098086ca8f093dcef2fe3edb1529f8ea1d4be42525334db3383aae4e9404a5494cd4fd6a3654145d093354b4fe3f15))
(b 68
(b 134
(k 0x113048c84991cd2d2f68e10390d15314252d2a5662231553d036cbb424232a2a2ea5a54bb519a2bdd1d3f4e9)
(k 0x11552d575744759667c0c0ba46b3d4265a023e9a64893a56822b64ed1a48d2b4d324d52136b330c9d2fc243197a569ae508ba3e8ea4e932063599949b4559e97059bb4ff2f596509fa569325f890bdc8f2a5111ccfd699d2a508f659664e867a3c9d1d642274cf7c9ee4c81165a7d2749924c3e5fe8a9d5b2b9))
(b 173
(k 0x12eafd2c37cfd4f47c598ba5c8f24c8a526479275524a50135cb933c9748d74364f784a9e8e9d2808478e2468f24353d4a598bd284b33352e6709eacdda6b8ed35ca553db28e9d27d12d384db8489140521264a12ccdb3a4ad5287cb3cd753c7912165a44e936d7209d489323fbb59b47)
(k 0x122cf364b52e433d666b8ef3fcf96c85cc84cb2f4cd2ce8e4860225d092e467a02b5334cb4b3a42945e9f99a28e674fce996833bb62227ef73a49d2656a1865099aed0cd33bdc758fc544b8ea1215cc7df28ba1aa799adb04cb659e48a027495a6981a5da37a3d722028fa229fb64d3454e95284ebb4fd3659aa9)))))
(k 0x2969ed7264751fc933342fe4a6683da849134e9ebd23c0d6ad5096a870102851d59eb550880a84d31e46ca022f9a6815e95a97)))))),
(b 110
(b 144
(b 112
(k 0x295426bc44fd41d2d4a4f11079aa7a45d4aae9fa78bb43c6924a4a54e5069e9fa7a99b1312d3a82ccb4831f4a5224d38fc145293683a0a1b4a51d4811cd9a47d174ed6b0ad4e44c4541d311d418e463f5358983c95c75204491ce228ba9506fb)
(k 0x7fafcef34d0516242a0a76a9c933f47ea2651828dff1348ced3f57e69bc4988a341c89926449468327483bbc48e0e8ba7e779468fbfd7e3a94efb13d475177fa065193f889ea989512ad3d3b60e3fdfad7))
(b 102
(b 140
(k 0x10345384418d2ad2e44e62640a927ebe4102733f62a7ca724b891ce4fd25e0a42b3c1ccee8292e5590b19)
(k 0x515fa993d43c4d73493225b177a906ad2bc0d2ad8c9f210291be5ea448a89a4f5475da6bae415b452149a5581cd0729464771faff376267787ebfc837d896d149190a39a8eef11cf100b95ce683768318af23464854341a652569faf160afc86b023890d9c9fa23a71436a25387b1cc5b29c831dc974ca2a3b46121444ce739464fd5f92328cdd3f42525c9ca1512cf))
(b 165
(k 0x1313f62aad4b4f94750d3fd29304262c547dc24155a40a6a1652d1a5032951d76893d4535455fab926447dfe47d273f58a81a0e11f82c9d0d568829c4c1504306a2893f62acf3c43c6521ff17464ad3c50da5a3e3c44192715315da434f11494ad268b8ae8fc5582bf0829351562a528f9f2869e213f2dab50610b174154ed3)
(b 88
(b 200
(k 0x374fb2e5053d4ed222d73c43ed4a7c9c28690aad1ba1bb113059e769123c814aef88a1ac5374b1698528dc3b07dd6d4a47224591355a5b0629af112259e7a8b92155a789c4385ae7c84a4f515224d744461528ca445e2fd08ac45c28f9f22161a6295e8e9ba107151fcdd89851c7515434ef19c42b05f6bf)
(k 0x56a7a6ea0af547cf1304cd1ea69a627e99a78a2224d826ec5444cd37c9da41d134f4dd3b5037a862bd6320e1295ae57bd4a133d5d0ad419de4294ed388867c44ed224f5041b4d4a5c9821f6833059e5b1116b857c459e710e15b622899f678afe2b4701c622a0c559e3c9aea293250a76385157a8fb1115588928df642c557f1d))
(b 186
(k 0x22403232cb5da15a3222af535c7939ae4cd444990a8bed8a9483895c6d8a9121af39315151c46d2648970951519111646d0fb83a225725c990492d8e2a89cdbacf0f1768519c5f67f91544cfb1e485629826b8cf3b5293fca11cd264484560eed4a4d7304f1434ff145839de28a7f9dd463390d1c4b933d2960becaebf)
(b 81
(b 200
(k 0x4991a3494a6b9f68aae41f25b3f58a53926d3434ed0709a6a26ba2a2d8a224942444d71a4e2cf24e106690a8a96927e926368fcedaba1a2853d3f505434a701fa96fa7ec4ceda188b85d2744cfb0a52c89a348da78a1a428bcf6ad2227ea2a7f98a455da8691551d1f286dd19e26bf)
(k 0x1317eae424dfe7e89e0e32d6eb3cf51e424e8ad32646e8ceab8c23f98a8390789afc76817a4cbf3b49a3e83d54b453b4bf1d8a13f5314151f2fc4554a96bb4e2ad))
(k 0xdd2221627fd2cc194a0ebf262b90bfa29e298bb48fa0e222938a9a62630545529445bacf0b2508d74557e348e23c932789a666972fd)))))))
(b 104
(b 112
(b 130
(k 0x2eb654b013b40fb49aea6a3f913112041ec8b1ce92294bf164fe409ae2225f1544f10788a025f9cc5b4d83ed4b07204f735cb181d141f3354047a40852c047d2c4812fe9207e611c455164792047b3f9126bce43dce63d8438fe59a680ee6a538be39c04893041027fa294e60c466e0925f9021d2240fdf67b8fe5941c54a28aa0e23f0c45da48528ab01455112c92e1237c92efb29d02f5)
(b 144
(k 0x3341eab19e8ba7554539575451545150249d1147d25aea1410349cf52e8fc37418fe3980fc6e830a4b6538c22a88f8fe3f0b141eb65b11f809ee8398c81030d145e7a9ec76a5)
(b 165
(k 0x28b0147cf93c414b1f80a0a8c9e3393f43a95e07e9b16c7f11f9f8eca7528ab15)
(b 172
(k 0x2322a9759af133cbf14520c555f8516067aafdf267a14164ba58902af018d0637248368b6609245e538292369245e7129c24ecd26d0324a0cf51f84ae0e609625b22c730f98398c074ba308b27b3d476a5)
(k 0x1450dd528ea578aaf50d35297f1547c17e3f33ced1ed11428ba2a8889c48bb0e8fa22939f63f164fd5295f390d36ea2a3fa3e6082964a7cb4d192fc7c94a2dbd68e05f428fcaf1a45505b418e2368aa2ca967281)))))
(b 124
(k 0x2f3bd21042aac9e30c54873f47b831ac60252a3e789023389a902672e4c77da2410b213f49e7da468385290a328db016990e7f0279962a698809cd4a78a4c1854a908156427f224836383099c83484269eb075d80bf0126a147f1f4242851fcc6c720562dd)
(b 115
(b 147
(k 0x17c4849a9c8b29a8be22426f01429223f8bd8e2498c1fd222f92e348fa0f644b1c909763d8be851a48da89214dd579d8eca724c8105f4283ac858e6694e4089c8bc8529d354440bcb24294f213296cfd)
(k 0xd934c13c0c6a51a51d6699e638be028902c9e4be2772345418e46203038ad1c5e1fe794863e779fad70657fa2a909ea2d9fa789a63f4296423a8b26390a2f324770fd1d81d5a62a8ec791b45e3f4eecd809fc679ae0beaf809026c880abda67e84564a8166a4c6986c994d3205269d9fa3f8a3c047f14ad33dcd93bc66bf4961a63c8b31f40c853f4b6a7))
(b 121
(k 0x810fcf10cab5a2a339ea4092b195213d60e3bb751f3dc2e43f8a9ba7eaae7a9a62767748cfd3d51533a9c17479669ba7b8454ea529cc3a94b015c93919441d4a3ac0429602d914af7205a693)
(b 120
(k 0x2abec2aa244d184a517450e2a4894a7ba9c296027693b47e42dd1517f9f2038abca591ce602769fa5242951da4a6a489fa609ff012262a364653fc6d2bc1c58e3abe40fcea4d4ca3cc740a51f3ca9642d7)
(k 0x35c8a9269589a3aa0e242a720493809011da22a614860281a0a7cb75113c4f522a1ea0243923455eaa7639ee194ed4550341c63a068b828f571fcae0e8abd4f707c90643ce54b91a0e20f59a2a4e525352055933e2a22f1509ea18b63390edd1930790c05aeaf3f4d9))))))
(b 134
(b 112
(b 92
(k 0xab154e50d2940acaa3a855ced626097283888aac2b15d3522d4b0112d7da1a809e252834c7c93588a53ed2d47c874e4f6d9107444b61f7071ec5d1d46d1f44d76982c7)
(b 101
(k 0xed069c54e62046d1d52780a7f432acd91b2768e6a3926559ec809da499569f9b307)
(k 0x34a2c731231b6028998e832449d1fa71117869fa7d08f9a5b283a7282a327e9828083a2231316b80a3e98bec931f663a3e9c93a39a8e1ed053ecc124d1f808bd072720222c731627f53a0e222c72049ba6aa3a2e91a3e0ed389821d1254b0141c542c5164986cbecd3465473c47dc44fa1470fd07b98249da8e83c4d0124d0703)))
(b 120
(k 0x13b033652127a8ea0e7f9a60eec790b7447d12409764858e9293a69becfd1027689d3b5c27ea3a4ad1d11d6ea047511239a74fd67827e4d5124479494712758f150ee698989d60e0ea892045b24c9d589ba24c7547c48c8a794ec919fe9a95ed32749da6a4ec9d1d6428fb759e1da8f8ba89274a703b9be42dd639fb01)
(k 0xfb38429cd34549152840db269a9d324eaec3283f5da559ba2ec0512408fa0ee78b64365a6a733c813747d4c92622479405153f44851f429de838f248e027e8ee8ab3c8c99e8f90278b4c4483f9dda677a0ed94eac47d8408ea49c55070819aa0add0909d5ba498f240c9b83c0429e469d679e2af)))
(b 140
(b 112
(b 101
(k 0xe6a52466c8fa95c146d07b40a023a87541d0d6cbecab07117d26828eaf7)
(b 92
(k 0x294d22d8f46d1d44550a228ba9a8da408f520c811254b011563a9155c46d29d050be53c350af712d36a1a434fa11f1aa0d4ad9)
(k 0x101214810854ebd40f62a4e9f41350a3e9166087ba4d2345c7f4dd138a844ce71748deaa740c3a94a7ba1a3e93a36a7e39a26274348fa7da94e13041ccfa60c34f70d93e9ee6d9c882c7cfb51c2fa4cab11f6cad64e85e83c4e062030524c81294c1246528e64e902fb0a56c8e69c90a70c4dea83)))
(b 120
(k 0x3ecda6524c1c4ff498ca6e9027da6c4d304194457f9fa7090289048602a74890638abc408e6242f74046f1cc98bee8e12167c04734ae46225b27517e708ac8b523364731dcfb4181dd624b16c733dd4e454bf51d013ec6560a747f9f61237fc0526779ba6093a09380c849d375153040f6024e8e6fb4186ca4d173ed130f72d9f689c554ea5)
(k 0x48cab00ba0e0e0fb3887f014e449bdc811017a9eea75d9015888f93ab13c4fb60936a52642469d609e23e9ba5d81fd3632c04f11dc573ec7d042c0479174652047d4d8eec53043fe968a8da3e9c249d153c5ee40a24245fe9d55832977014e4f7274c11356ca027ba249b52afc6e84557e5f0cf80bfd26788e22026127441cfb24e024853acf418a53dc6940471274b13d54eaf)))
(b 92
(b 120
(b 130
(k 0x23af50ef2d89a7abb476a268283a8ac712745d2c4818a9b2a7055158f223a55076a6c9acf2fc2d278ee5192321)
(k 0x4049d38465564d90aa4e905274ca1630120465364ea5fc843660ab89633666a90890b5c9d0d72ab6519369fb2d131234ca3a93a0f363909ee9a9fa708809b28ea3ed73dcb1384daff151829c25f851d7f1d414ed4b4ca2e9fa0623696c7120432afcfd468c1204f708bb05ee808cb353f4ea30461204ed4853b15))
(b 112
(k 0x4f4d92952b40422307304aac744d3102da145d1f5b2609ae3b4c14150d16ccf2158f2d1ea40a8e4d94e26aed404cf26cfd7b82b20c26b116bb058f15)
(k 0x90a9d152946e9828a9ae83a22809b2c73fcf505f2b8b677906389260858395c2145f1c62af7204d94d9f649c5b04292e2b471474448516e565745d13081ad9de9fa2e8993afb6081dd3b2155cef01b13cbe55d274dc2f83e27d1c0b318ee3391645501205260794e98cef1763ec137562bf)))
(b 164
(b 107
(k 0x147a1c8d1731c252c78ba06158e68982267316c8515b1c3fa196260ab4bb0a59c9b20b6b14e923638a5384c7204ad389820f31d2bcb116239a7448e8658b1c9a1032355ce1246b1304cab9)
(k 0x28e7119481049ac62a0e3211f4936bafc385014eae4d91262fc41cae0e3014552263b5d5e409b26294a09afb3b493455013757224c81294754042eb642049a20e2c90236d1cd948dda20c7d1c523123269edf6c756a6c184d72151d1c4a55f98e0fb40965011234e90a529c55ac1))
(b 170
(k 0x11f38a9ca5304993648a8484f2a5274fb02f9c8ee8e9b2374e14e9654e0734c9b4794041e5262ca95212bcd94d9820199b4fd4cb5ca50736b99e6c86ec860270a9c485aec1324cab902c4b3214e956788e2809ae214ab2e4911f451cb2559729d295826288552d012bcb9184f11fcd71154295e5c94b210652ae3a80bed36bf)
(b 86
(k 0xa524416481889eead274fd03dddaad3890a24d92779f628e2b81ead1949d2151d294ab60afc0e24393a338d258976a7679826b9fa4c9b220e9b0614eac4a52ecaf1fcfb3757f21)
(k 0xae6eb3cab0858e95e7b8fe4994abf093988f25f8d7204a590ae451e0ea1a0a4985fbb5ee36956ad135526022031119d9e5d8fe7e882d0d411e5315693a8e92320291a6f6b45d1f4c44850182d0c4863ef75ca9c295012049d48449afd726385fbdc15475a4c04fd4455ac1)))))))))⟩⟩,
⟨⟨(b 142
(b 68
(b 176
(b 175
(k 0xfa7f94a70ae406d4c9f5a2ad444af0ad68a568e93a1faaf2951147a068096ed33644d60698876a9e3e8895690848ae48796a2414aaf31922246024c95643a84202a1559de7c848bfcab44d2d3bdb2569c21a47d224a516d32a9)
(k 0x4c6c35b11f2b51d190fea3c4d4f21c16b2b53d329890e8c9da2a4ff2b4ef3b626ab404b704bd5a8ea44ab2eca13652d37e1a13bb0b4e021521f8ad4c9870d23ae123b01a78ad53cd33852317756c7b69a2a7095b3b30c9c93a91a5e8e9b2ef11e80aee3e14b632eca90a52a5a65095a5bd6c34cbb2845f2ad5e5c820c62d32b54b49022676a5275a650a2a5496f0109da0d4a3e95a5b9569930e56fb))
(b 120
(k 0x69bacff3f48f1a67594247a9418e52adcff90a328f9bef911541844c1d0f53d1353b0c24c7d838af3fcf93f51944d1ebb1157da0e6992e4e8fa43c22a658793b0717c773dd4e11707465155b89bc3d1310f90a3294a2b0710744c7d1eef)
(b 106
(k 0x28b112249954a42ed3fc1bd524196ead1f244a3a6088e9e50721d133ad0f809fe2a4f33ed073e5faa10ff8ea2256a2a0418c63afb40cf32b69277a829084191eeb3be3223d0f4cd4f3bcf3275fad3)
(b 92
(k 0xeb53d0708ab4d5e5f9e61ee7d9e6a937ceb21e3a404af2b4ff3cc9701ec9f0f3fc763caa626ab0df86a0e76a0a4b9fa2a4a13dc83b64ed37c41deead31e820df86bed1399bbc06386a9db23fdbe21ea74cd1353dfac3)
(k 0xbf0eb43896208be3495e243074ad1d464fb15cad55a847d34c8b30c2b5fe5f93a4c9d62ed4207dabda6ab087c4d565d9dea90fd5d887bf4ef3ad5643a84c33d96f3314210f27aac91444ad5496e6f9a697)))))
(b 78
(b 140
(k 0x8e95d22893047d29cbb176328fa77922a1119779e29d13947889bfcef3eceb488fa23d76b92642d4ef3c4bf40e1e759c25dab442512469564c8b92644b4ea913c51e32b0c509a234487a0268a0c4c60e95a3e8ca3ca1a996e12250904532dc5f1f4650ff95a0e80a3256a0c6212b8a8cafb3cd82a5)
(k 0xbb5ca9c993b4b7304bf13221e68c24c15693a908848d29c892a70fb2de129904e9a54e4c9269cc8572638fd5f9f47f95607598d72a7274c7232bf77841e5aa747c99276128e844e1e4c95aa7087bbd5747c873cd3b53b643f642bf3ad86891761de692247d2dc997f834904b71e54a504349330944cd92ec895690f465012ed1d10f77a3b213c57ea1))
(b 83
(b 167
(k 0x8958c5f15e569c34f0b725922f914f34cbec324a9f9faa9a9699ae684a5e2fcdf17cf12a4b99b88934cb92fcd943d154863eef26211d44b4d0144491364fd2b66e84a663d85fb4d092a656ab054b4d1e5397e5685f97509484fd0fd57c0542bb)
(k 0x44d23471f4ad404994ac871fa6182a6827f47ddf37053dee8925a5680853eee84b7d474b41ee66a3aa626ab2dc21e5f619f29b892a85de438f95b95224a5095b470a1259fcb555bcc3c5869997210ea137c87956619e256b4ca989844a270d4bcd3086a869e97aa70f77bacbb))
(b 93
(b 92
(k 0x13b2b50f41c4e5d69b8ff1323d4f1a6809da569fa09da0e56fb41d1347e1290a9495a1e839b27998e8f91ec310d2754f47df6899e68391f41ca9294fd4dd136c98e25aa747c53bad3706353a3c56e1a92a0e8fa6ea7bec295a6568a5548a24c9fe1eef)
(k 0x9114f7da0e23aa53bd0615e61beceb44d074790ed32dc22677a9d725f9326182263148a0cb93bca71e4c13b4993654a651092b54a48890c7d2b23c9d5c98e5f9f41ec7d3c455475a66c95a4c8f27c877bf5010fb3c9fa77b648f5297ea9))
(b 92
(b 161
(k 0x1527f0a717a6e113b3aa4ad14154cdcc73fc3c5711987bacb70a9ae9b2212a934d159a9d63ae4286c1c3660e10da6a435b4d5234ec6fa0e56d761f1f4cc23a87c35352b49d69a4223a8798e9bc3541415be2131f4ddb24f50d495fafb)
(k 0x285a70144519484ed133759077ea1a20ed3404bf2a4c72b6ba1d6d33f4ff4cc3cc854b131135691e2f895b4cad47c4ee5680a3ea57d96e4387ec4c5f0be899fa5c95a6ca447ea6a874352183c24475a626afb84a268c81d5b2a78683cdb2a79089dbedfac3))
(b 104
(b 106
(k 0xa2c051546509107768851e4d321d0743e028c9b3350fb3c9327fa3207f7dc75a67795a3125687a26799b2809f2fd0eb699fa7796e3c8b741d0f91875add0a0b77cc04bb3bdf721)
(k 0x2f9d68384055f073ee1263a3a9115d838fa5696e909fa3ad0743be4244f626f0f23c2fe4afb9c92e848579e62a0d27b25c8f548871a56eef212478be9096e11eb921cad1e485435d64b9011223c8ba7b3c5214247d215f6bb))
(b 110
(k 0x13225c4ba3ca7349b25fbbc8989588628bec3f92f0751c7b23e1291048c1c9d47e12a09e25f90abb07f4ca226891e8ca020317da22792dc8523db210987a0cd956831264510fe47a45192b5a6a5)
(k 0x5dae4b7052c1d4e4cc24c103ad72915396e4292e4cb7cad0c14e85cc1c6520d224c92e5b97656841d22a721cc1109818fb68a2a7e84ae12fb3ccfd43cca830a25c85dbeceb3f46948a3cad52b4c123095694e4c841c24fd2654a4790734cb710989a1e2f9ee5da9c9ca3d727d))))))))
(b 140
(b 163
(b 181
(k 0x9d12540a1e539d6113254e9671f11f5289eab4894095e328a54ec540eaad92972a393a59b7c20556a3923434ad8797648ca92b566f1)
(b 161
(k 0x4450f4a50d48ca70a555c9d434adc3d193fc7cab41c2b6820ad22c815553188a95b25c844552a5598a5415074851f4e854a7a92d0505484fd2e61efb)
(k 0x15252c0487284972acf106d56986b33643654e408809b2a71dd1f37c651f576081528daad1fcaf30440515879fe969be8955856a347db8cb908188a3ef108356a956731274368fe20287bed121f67894f0f61a3e077a39d4a92dc7f07f7da9d764e888bc4e32951f011d528b2adf68f90e5bab418df62fa9c80818c3d0d10311789c22e836ab4fd4845d529fd673b)))
(b 154
(k 0x52a12d12ecb310959a3a44a7a94bbcb709d9d86e838be25e9d4ee9e13b2353d1f11e8f9073b14953d22113695260e8f9831d528a914a48a3c1ee3e82a7454a6e8f97f1d7784a60ea92bca52b4224a58ea1298a2a90a05561de7b12f83c254f25c84a1aa7a4281a2c2752e48d034ec1fd3b1f20e125c9642a67684a0ea797e815983fc047b18c7d25c770b23a88a3b8da5ca3d76fb)
(b 172
(b 121
(k 0x2cc5383a8ed3329d1e59c7cab4acb7054a4c4f5525aa3e88a9caf718b5425ff07050a5ca73a8f209152a3ca72ccfe10926aa4ad29c48a949925cb215ea12b4a7264a93b93d1d49d8fe7e8b6a536d092e49740829d4a5497e50dfc5394a4895b692ccdafb)
(k 0x83a247d8da21e7778a4a839c622733474810f14369e7fa7a98c3d0738d12ab47c2a5f6759fe8f8559d6a947de223e9d4c5c683acc28e55a05e20daab53c1fd4253a9f252228ea7aaea9e94a3e897d846cdc24ca99b88124d2b55c3c21e6f1f29c206228fa56fb41dc6db))
(k 0x53ceb040a256a4e952ef2ed1336cb351cff089a0a427ea222047b8e840a24ef29cbb22e4afb))))
(b 146
(b 166
(b 175
(k 0x6cacc10ebf8fa125095e59a22a70991d5116ca12fb3f459844d3b21226991f4a15ca2243b442bb2550952529fa4ca126c9fe908fd48481245292529ba6295a3ee34456701)
(k 0x3f416f21599425c97e9894e51c1fe6e95a32a397ef14ce465ab8cef4bc2e48789bacd113a5097e71966166eb48ca14389cae51131ddf1f1015098e889326c840c45015994e0998f9431177842c44c74ac9125ca92bd09212b95b97efb))
(k 0x41cd93251f3ec445f68f8164fe971eca920436a960eb3036bbe5271972a7a26157111b48b7d87da84c947d4f3c47b0a13f8ea53a1c93090bdc8336849aa51120ca171925204e34fcff484e92445944917078096abf0e98a9668682251183becf76c97e7a8225c69d107488da52accf52fc17e1e47a46165f65b892ba4e31648983a8602c7))
(b 144
(b 163
(b 110
(k 0x11f2ac0855dab4fb3d9323a837464ab1668cbbced3250144d13410fb59a3e48956618b53ee3ae30575df1f5694e24636bfca743e020ea44c750147d0f0639d89dbfc8177c45f6a5)
(k 0x4e972b730ca52b4830c3718ca528ad7a9bea71f61be9d6495a7f8be8990e489568e94a21ab507dc861a3fe3283a9cad6198e890f25ba0e1117796edf0f9aebed8e868bb3bd450975d9567dbe41fe633d5f241912a538d5aa11075392e4993a056c454a71a1a7f8f9565b821e8d2ca82972e5be434971947b1b4b71fe88a3a86b8c9d2e4116657c91215ae3224ef41a95f6b3))
(b 175
(k 0x21d1d3bd7e5296e63a26893fcf94242f90e77a2a48956a79d289a12a134429ebf449228494a0ff8494b015d8ff25ca5096aeca54ca2709445f2a90296bb1f778a7bec875fa1268a2625a970c6a7294ff24cad034964995461252b444b8da9b94b53c5f31bedf2b3)
(b 166
(k 0xb389b7ca948c6f9421b5092950d30d66424c354c7cb702de92b38698680841c8c9112ea4acc5f30c1756661c24ab95a227785696ea52ac5f30cef2e66e101529bead42454b0c59bbe3efb)
(k 0x156fd8790e8f9227d98e5296e5684ddc6a9284b75da13011fa88a1a89a6e808448f24f294874c4c33be3e0ab5fa24ef31ca50a556a524993a328fd295a2b330c454f6599dea7a268e9861fa809fd4aa98796eed))))
(b 130
(k 0x5cba4106e94460e8e91123c7f21c8150a94f51f69082de42fb12180c1c4f20542f937c439c64ba468f95a5b87c8b29dc05117d9c208fa1c7f80a4240a960eb3)
(b 116
(b 154
(k 0xff1348c592dcf747c53cc67a9fa206971fc9320d2384bec4f2ac1fa8989a2223f414744454b23226438ba17c5d2ca3e889032f2ae1307)
(b 166
(k 0x48c2052b88a9a84b8d032ad1f2b4b7081529375dd3b406460c70953d1f4dd5a4c818cff2b5bbecfd07fa893a2784253a632fa6e1265f1ec811b467a7956888294ba96c25213fe2627b21575033fc4aeca91a3e889ff094b50f07)
(k 0x90a2737424fd4acf747c11b134f52b3f8a59b92b44dfa26f7747c8125d0943a9e568932048d2b420cf25690e6d55c3c25b4f44a628e9692a44393b2d2948347c9694b1184a7b07)))
(k 0x40506a574c1c47d3743cf27e96ec90ff3ed072c8419747713c793f542212fb265193fcb740d132d24c9db074dcfd3e9bef9))))))),
(b 172
(b 183
(b 124
(k 0x2ac22a9eaa4ca29d4a5990e7fb3cdd09b8a9529f9ba478a929d9e5290e041b76d2a921c8f0408c36b23e6243a9e728cb6cad)
(b 152
(k 0x98b1cbd56a129b0dd4695a4095ed50af2f55aab2a414389b1dba5592682acc12f4b44d05598ff45531255135485327b43175054c55acf)
(b 110
(k 0x4ac253129d0f49c25612ab12a106954c4851e55a4792646accd12941e61238a7629e724c5292ad1a8894316bb9a828891afd44cb58206aadd18c8d1eee688ca566db0f642885135898e65590a954ccee5b926479310956da0a4295b3b87905274829ccdb15a4aa14ab5383dd5465214a524d194153d3fc358e25989e5b90a3b95a53834d556d44c8d2952a7fdcd2ecf)
(b 159
(k 0xee6ec4cb91435b93613ab75da265c956cb09b98850e1e9b1ecb729cc76585bd0dbab304aab49b2acf60ee53ab53f2ec5992ab72e6860aba6c3c2553ead2ec15a9ed6cf)
(b 180
(k 0x4a49d2dc4fdb64a90e04b4a90b692bc8d554cd948296a2a091adb2adfab30d54c53b4fc872ee0a15559a54ff31d962ce531314a94b1b1ed5614c771554a87e52b74255966e9ec8729c375365290653a6259d0e26ad)
(k 0xdb3c5fa84a4e9facc4d94e52ae44fe26559553c4a721596ad13a0f25d956952759e4495e055a55970935442b3c810955590aa5569092ec9b0aa9dd2acf126a55c85b902cb1fc52898c4d0933ca54aab40ee95376264e6422059682ae6769f))))))
(b 179
(b 146
(k 0x3f5315993e5ecec4095e5298e5e895cc47104b98a0450656fd59a3311038a7d963f4872548f24c8b5996257ad459502425968c9fa4455913b4f55540ca5415344c67688a829ebf5662632b4fd4753c852d59ea91478a94a309523c9ba0dd529aca98c9112acaf2a44d952a393e72cc454b7502bf)
(b 136
(k 0x4dab4ab294810ee559729f04f89e9ba18e746c4c50a498ee56d0f0258ad427d4a9f93aa697214e7726d5aeb0973b90a4993e5a96255b7c3293a52afc50dd69d8ab414859589d994a52c62a89882cecbdb1f3d25cb57e8aabfc2160aa5234972c55aa928613f434fe2640a42528ad2acb34eca924d21505be09b59952569574d13e569562db3595cc4854fdd695)
(b 132
(k 0x2555a9b23493274a72e4812fc4c5525396a5c97ee5152424694a49f262ad2048d4a99a5faac4ae62a18954c4c788842cc498a548f1749349d6a10229d0ca1a6212b3195b8cc7758989b48d24d52b3)
(k 0x1435692b1309ac4dbe88a7690a0ab32bc5ca263b9560fd4aeb2b310540a86428c645ab6222acb92bcad1024ad0a4495e15a894152ab36fb54098c1502af2c4bd2adca16a9dd652149d1116afd2ad13425664a826a4b3ad37134450913b88a7e12ab52bc9f2f4a598aad5acd2a4bf))))
(b 159
(b 181
(k 0x2a4ee53962951be6796665cc44dabe43a72b79169983bc254e19e95294b32a562ad454112a526c77669725496722d66dd)
(k 0x1672565d3d472953759d3f2ac9f9c6c796a19add92a8e88a32e52c453d6654962252b14955a5dc52e4a90d3d3b5b9354654f5fc674de7ecf0174bb4ab2e624e98e5e95e549bea79725fa8a6e9625289542d2141467126dd2c5662b4cb26c87335312c42cd9add728a68cf4f4c452d2a5295654ac42556e5893a5595256b8c2950e5692a5495633a625fcfd9f2b))
(b 191
(b 181
(k 0x9f2b4abaf97e549dc8b0a9bba62a4a8688a5c20c3f6369f1debea7a865fa1c6f841d9c774c4a956a223c4df167112a5fa8a97eb1056b34ee5f84fb34952a4ce6f84bb34df3c577415472fe360834bab4a937ccf2fd62a1cfc2cd62579723ba36116a52c45292a9f846ac4c72956d4155545acc9d2ec7788863a6c4d58e4295eb36f97e1029597e3bb6d52dd)
(b 157
(k 0x25cdf2b4276a52b4954295225556cf2e42b5115995250d314449889f42d11569724099f5522d294fd2acb2fc276b72d51131caf4a94a1536544549599621e4dd5fa2adb)
(k 0xad2d4ab2fd112a4223315596a5d97259d112ec3bad4a94ac8b5699e9506dcc5528896a2a5112d67e49895c44934597eb30b9ad5564590e4f92e58a6e95852a7d6e5fa9e414ab24cdb2cd112a4bf0ad66a92889525fb8c5aac5fa27c632a4b12fc15acd5a9525fa2229e2c5888327d3b2a6cea799e5f9ec4ecb14196a8897f2b9f824d5e56a0c97294b10b3a4d3f4ad6711166bf6ec2cdf)))
(b 155
(b 185
(k 0x2ecdb294ab51c6d8cb2ac81b3a8e9b9169fcec9d956499a22b2954f4811a485294936789da92954ccb9959a4acdb6a90ab4a90263926b3972262b313b59898ab53b5da54a924d9624c3f54a49976b36dad42ce95989674accd5989f99698a54a92948b274bd2bdb71103bced9e1529326cb52cdb6bf)
(k 0x94a433b12556d1ca916b3f2fca5a6688911495214cdb6136832d4bf2ac2529b5995a438ee5a94e4b9dd9c9da6a4a4e532c812e4ad5a9214957ea4d3c1cb3f8899e2233f107679da9e1373f5fa132b))
(k 0x1b69d9363949f2fd3b2a66e26ab92a4b32fc8b25cb1a7c2c56a22589064794a5783b32d529d97e1671137d6f2e4af2fc08e936daa42cd526f97e8f958166b1a5c44df2bcbf53d16334a93b82fce2cb2bcdf294295474d9523bab4bb09ad9ccb4d952b94f89894a4492a9d9caad2a4b92ecdb37cbf14a5492a4d9069d97e6face7f13))))))
(b 157
(b 124
(k 0x2a6328891653b6c1673f3bde2619ba6799688c2c22ca961bfc44cab5994e0a98ba2aa72cce329527679bafd)
(b 136
(b 174
(k 0x59a5ca529c8f0a75c95a98a7c37d313b91e659661df312ccdf4baa42632d5993e539725594a2d65a957314f51537d530f098aa4b32d5fa1b6b34382ce2698a5cab22ca52d55b2f)
(k 0x54a16974dc9f4fc4a5525ac3ca7256175431965593f3187a42529430ef3121ccb29412aa715aa9294b398c4d0b4865eff098aa4ee719660ec6742d175584baaf1753d3f89829c9741ab49d2e4a52ccb504b4b512a196612b139890252aa65efd))
(b 112
(k 0x4c57a52895599526882222eb652a8bc9cc329d1542cb35597677a12fd3fd0f149254df5c5fa425663fc9784ac9d3b4192f365be6e852b353efd43e621454ab64dd889531311131d198ba9e166d94ee5e71a1e1115ec5d0f04acbd5652a1e71b64a998c1438dfe12f0b44cff43dde10f98c14f1077a152e4e887aa4e349d2a63c45664f9762869722c9f12b4dd0f16f27256e3aa84b9ed0f38e6292a5612cb)
(k 0x10510663a121de9f1e412af12c8f25b952a522632db3f4df0959393a5e84c64e78a0aab2e4bb17ac3424cd4091a04aaac9f5e8d2fd2d50f0698b96a88c150952b643f54a639b624f09414fd5a8a549412add45e0a78b1e22549beb30ce08163c15665d96e0ef3bc5cab49d1337d52859fe929724e93ecb))))
(b 181
(b 136
(b 168
(k 0x25e4a94ead294589ca988ee2632b8794e12aad294b310b5693a94a7b4997a0c25cad4a9564e99a5d9ca9894e9f166538ea4794a4f962bf14997a9e9ba1e278e52fd311319dc3c9395887cc4bf4f9353944165e8927b312fc9f9f84bcf5294c4c38b88c9ff3d4a499aca8aa7a56d844f64e97cc54910f32b941d6660ea2913c899eafceea9)
(b 174
(k 0x4c6c25c93c9d2944fd4e4f94a588ee4e8a79dca74fd3125298a7e9ec3cb154bbc26e1e588b314972a62a94b8890b3aaa632f49d1629ca90973a91a42912e504bcbd0f3a98e42cc4b1274ee1530f29c63cc47521e44a953ead)
(k 0xa758bac9f17d54a1e9a96285a6e0a94f96252bbc2254ead0eec336c29b7d449969890a1974d4ed2536d0f2c66a61a55d7094553f0ad549be5fabe9086fd84cb2cd212fe7e05fb0e6b61475194ad3d27c2ab356fa66a2a9a84a7a8ca5aad87822572a72aca502625544dc4ee72aa44c55259acaa4a54a483bcf5ca84a32549969c94912e469164ab7d3b98ab65eff)))
(b 112
(b 103
(k 0x1ca40c15093d4112dd8490972a1e7ad54515ea8491272d0c2260a65a1e729eb310b6a5)
(k 0x6d1664fc6d32d0f45cdd13d06669be44a5c590810fd2e349962f8b22790a438b6a712e25d2b13c0ff11829eb1743d026fa6c059dba834ba5e53963115253143d3b3ae0a08bb2d069713ca72c4eb7a9be950f525da24a87ad24752131137d36589dc4452e09fa0dbb111d4f137ceb2d6888ea61a2e75bd6aa08388c14f55284be23053750f3d662444eb3d5628b))
(k 0x892c5024fc14f54247930c66a1edf26cbb2548bb2c7a889204671a54e4b94a6e95e6f80ef4d4fdea9543cef12177b74e54fae4969de98a42949290b2a550661cbd4745dea78a76848a53d509255d614982b753145cc33bd3f09fa5c8949e0a7888ba7f054d9ea53a06220dd93bc5beb3)))
(b 174
(k 0x98a42b509f5a86da5c7754a42ef4ecdf07ead512242b52b499aa61698cbc27ea97790e589724ad0b485312c56e2632b4ccb129d1b56bac29dd656844a953151d434f9be1337e95a9fa24ef29499cc55317)
(b 165
(b 98
(k 0x1c63ba1e42aa41be8558858915313f54126d525c93a3c94b2f27c214eb5894b210b154a62224a9164b11e46750438d5a878f244cc6da096973ac3f512a9a9844aa4df484794c4eeab)
(k 0x2dac344aacb9136a523c9d2fc12eff34a3a5289ec3d314297e0a54761ec34c4b73f498bfd26a9043dde98a5e850fd348d6935498c1deacaa4ab8795a4396e9f0752d4c7214eb569265893e4e87fa4cfd5043fd267e9de58a3a892145912fbaa66b692b7fa3b313955277))
(b 168
(b 146
(k 0x1174fae4b504aade7644a925aa94b110f9eaa285853e1e71a4cef22e779bca52c512a9)
(k 0x43c954b49d3fc85a2e4f854c5dfe529171c65292698962891e4674aaac13b179697e2fd4a5896b210a9a7ace5292193a6e1535353c9b4ecad878b59dc9f2e4bf16b2fd433ba62a98bcf44ccb95391a0b1969d55a5a92d4e93343c266893b97f2d0ee9897eff5482caa4bf4848b2ad4a0eaab2dca524c672c41dcde498b252a82a94c52b2f))
(k 0x87a94b525c7729c53afca7ac4858a52ad2f5b51d50cc74c4a8a62db75c2515095aad474ccbf152989364396e56cbdd6126c32865895a8929456a8e1532b56ca597a3a9dcc4bf879de16e5ccbcef2ac16f2f5495a5ca7a77a245c96f21097ae4a561afe2eff)))))))⟩,
⟨(b 188
(b 120
(b 187
(k 0xa1df4beaba95aa275a62a5d653f08d31eba7caeaaa8acbdd31bed1c3eeb34d2ca5b9baac9f269a629f88d594fba6cec228ea4697d235027c84ee869f2ed193982da24cb1d58f35)
(b 96
(k 0xdf3b102529621bca52c4537d25c5126ab2a9a6593691a2ea8a9f19102af0193a94e4e89a329129183aa7d9755)
(b 83
(k 0x9bd551b53d3108649b252b50ca1a528e9baa7a6e4dd4749d4f21e932c4c79ac0c4fa9e95826d3f854654fa391aeb2529a9a67ebe43746f4f93a5194e6c87d9d5633b)
(k 0x6f1447f1d4185352da054d1042346f1cc8130b2c3e5626292e53848cbe3787e936483ecc25b32c894fe1d3b046a7cde13e5323502639f2145621fccb324b120ceb3154a290b729e6aa38ea7ba528e857a4c81575f21fc1fd474d73a9341cb7224cb64849d64566fab1d1d1d7592e43))))
(b 114
(b 216
(k 0x156a321d0709197d0781922b11ec40e469d8ee939f649a7c1c53b49cc2afb5d454ca2147b0ec1a4e2735b8289c4811a4eec509faa8f60d23dcee1acd08122a3e13a8724c591a4817ca1ae3)
(k 0x2769a9f2fd22e0f5231cc85408c56bcf934842944731ecc538cb32909f2f90a1024f17c4d4ee38a7daa9f843a14932c50d668348eeb12158a2c46720d034ec9abe5c6611022f89f274a76a840854bb718f62aa6919c7b1dc5ba158a91))
(b 115
(b 130
(k 0x691884290c6d4ec6687a5298a36c7cb24e9135909750ca426a44d6d3f5363e1c71f1d6764eb64b59ee6ca9a8e8b2d449d16e8e3e64636475224c59a8772948911212cee2c96ec514c3edb23a90a3fb8e7691)
(k 0x7a409c60c50b592467190b2925c3f8ca4ba443493e64b6449cd91ee3228f032860e629f68f86c9fc3f9127da46911b41fcb66a984974fa9448eaa9d8149778527e1a7c9553e4a14a4d9144eb37caa9421c8a291aea3a276d9434613ed233169a9d))
(b 119
(k 0x10e468eae3122c51b47b25c1c4e60e52e3a91a36a7c8f91f3653b21535718be9cd3539c9348d3b3662ea122445d4e142f94ec48c5cc5a18365134f8683f98b3b3dc752769aa53178fb1c1592c8c4e63a8fe13e3a9c4196c91213e5b0fc5328cc13092e1cc16e86448c2711d4a314c3f25c12dc67f0fe7b31522a5)
(k 0x6f65b8d1735421a94a73accd22419d4a9d8ee06939a74a64b90ac524c8f84ed4ee32ac9f658a24b88fc64654e99a274d511f4edc6731b51748ccd2441c6a78fa150d23e94a5d42bb)))))
(b 167
(b 201
(b 115
(k 0x3356114b45434d35a54d3fc2468ed859a528c707cad0dcab0d9a6cad8a4f80de22311344b244a11a477214f65dd7416766d155588a5650646a68576b6cd2a63a94dac614bb636222b69fc45fe7ca560bb88c7d614a51d4ae8ab498ee3)
(k 0x4fae45694d294b92bcff4f9165d88bbfda71cd455056e7b2ac8698a458ee0ad939ec7712c732e4bb09d1cd523f9225c94d3e12cbb53839b14ad295576b0576aad388a62a6a3ab482b663112952b25298976a6c7d175a5fe555174752b15a5d96ebba9abec7e8ae3))
(b 180
(b 206
(k 0x39d4b51d0343d1d4fd5b0ad52d5b71ac658c7c52ad63d962a58a92c4bb7196f37071d6daaa08a5b8cb1a3855df461d9ab15ccaf2dd470adc5aceadae657a8ee3a9a2e2e645926ad2ec9f2bc298e2aaaacad852bf551296add9c76a3ac6d727)
(k 0x15daab364f4705dd7646a88b3858b6555a88f75d38e4e5452357d5956d6b8ea533f0acaaaff719aaa88a8c34bb475152b59b3711f8a858aba6faab23b1aa28ba1a4fd1547cb123f518eada2a5512fac6a3eb0c5437ca9b3aa6b994a8fd756d939f341153719a66fa2e66a1e93838d054752ce75b50f45e2a0bb91d2d1f45c15a45be9ce83d4d0f4febb31))
(b 189
(k 0xaecc4566d715304b71414c529aeada7faa41632b8aa0e9ba52aac0c5454d959366aa965da6e94a831f16794be42bcf68ead613eaf14c2dd5e5495a7b19e82df)
(k 0x282a94aed6acc550743d3128a5ce566f94798c5c988a2d8e566ca971f3e50305454aaadac5054aaad1c52b650d3e55258858cac505525bcfd4d4c5176f87fafeb72a4bb1414b9b295ac63e28eb12dd1f1595c962b5cfe071d1528fa06ac91f7f9f250ad20b1b3c7d0751d031672c60f6ba2a1f29))))
(b 125
(b 111
(k 0x1526f19c3249613b5b2b6227c90c56e1e8d912669c68a89d21ca52b64e22487294ad336566b033a3622648de569d67ca9c26b314a61e8ea6e8a8446baa52748993a820eb69e446f0a188c562ee7)
(b 119
(k 0x8baee1186f1546cff088c54ca4ba1c54ae64f9d6504978f9f32711554886223153e54e1c6a0ddd2302c43a5ca2856cae2b178f9d673)
(b 103
(k 0xff5499a8b92c2469d5499ac921cd511f9aa46123bca828bc7c6ad1ce753c5651d1f4185dd4a8b9aa4b53c1bd722db24879bc544e92e1aa33cdc9713a6aa0e3e7c84bae51773827a74b9294373e52727)
(k 0x25c96a90b125d5256c9c73019ac94ec9cd53e5625c92e8b8e34dca745d733e54f25cc95493c2a592192a92c63e24c870a93990ea3a9e669aa71a9e6e019c55526aa9c878b854a2cb131c9328cad21cf9939bc0f6b11bc7734e4ea29fe2b639c3d4eeb))))
(b 132
(b 182
(k 0x87c447147c9f5049d059468f63c9421ecb6222a12450e22f113149f504c753d0338adc4c4937198a4b863a84a38fa9e918f625e1abb2948f9524fa8216546a7ca93893a8cae41cd2e4981ea953e509060ab9aa960605946a951738d3150622283430e6e345c878f922ad)
(b 170
(k 0xd33f2447119455632208d23892948d3b32aa4628ca3d93147dc6bb1524f86c9c4a91b33b6294212b3190f454ed0d48e2e1431f4452b1d46f45c852a447d0f3b71adc2a54a49a3e44529535590deb394b3b718819649f1d51f5089aa94e345d111522ea2f4505d6294a3dcedb298ab452aaa3a9265d93e56a32b9)
(k 0x7545cbb25c9f29ca52ac2964e9d93e46e3ead40c0b2937192e16410632388541c6826562847d2e1506f308eaa524d5aa9)))
(b 111
(b 216
(b 134
(k 0x18a592349f37cbb0ca9329c9d2aa95a368ea326926a4ea1a8ea2a8912652a1a14b2746d31299d607787a228686d1dc69938ed620b3113acbaad)
(k 0x52ab4972144d51181852c45699389da9c43274932263638c7194aad25c812148987b4c3894a6491250ae64885094e499133551d418193f0e357a824e942294171bc592b6d72751c51dc6b5cae23150d53f8d66b94e41d8a9b9764989f4eceb40c9125c59e06e356bfc4c473434b1568ca4ea3adf))
(b 209
(b 112
(k 0x2c4971c4851031e90a2145d25d227593e49838b8c5d1bd1546c770fe530933f8deb1888ec3b8d63ab642866f2981e9c49f0a47e8690a348ea13b669bcc53acba73)
(k 0x2326c855412bb294ad150fd9da2a1427f24ca53164e94c4419b0793a0694a2e1776b284e78acd41f93e38d0d1cd76948de445175351541d2b3ad2962dccff06f5291a4fa1aa79760feb11626b3647329c6f669354ec0ed5d93a768693b114aceb3658b3f1528da6213183c551b889be025a749f29936218cec556c4e98a6b39e4e97))
(b 230
(b 112
(k 0x81b34df9aa8e8a93b890b14f90a759f23ad0421607293f440d9ad9145668e26f871a4e511c531155a61d4d311)
(k 0x2c4811c4690646d21487a362966e176cd4d541354a593852ac4a91d467958a1504d94a43364e8a9be81cd71a1511595a369b81bc8562aa4a53364f73087cad1b88a52a19f206954b154739cf9939be9704eb8c4337d6210d4a4693e5da9e1113f8d68e9beb11c59a23695c444ae3a7e838d4e2294aa58b3f))
(k 0x15387cd53b46c93a32464a739cc524e8a86a9a28ad394a2a1cf1554d5b5453720e73c9cf94653b9ae348da8a9ba0626a7f93a53732224483fac59a53a9e7184b2d71b2c53562cfc4fd8a9aa2e989ce01bc7634aa6eec593a5c1cca623414e22049746962ab67388340d3b46d271f90312788a069da365d1c48515388a76ad94cde106d910c535881fc45034a4f93ad26ad))))
(b 104
(b 216
(k 0x38a7c871ec44526cd10724d0e3db8c2c8fe4385937d1f4b9d607314a94934fab41ff3771a4e759924f841a752ebb07a488f6278be368939227f0f46d2752e4288f9951152d1507c964fe42c0c771023693a429b3276a827cfc13d3a3690a4fc0d1520ceb3644193a369b20a6591446d3fc9d9a17ccd34d27455072b4454b24ea76699fdc6b1073528da4b87a429b27f824dfe734453b2b5c6b7)
(b 209
(k 0x38d4e811ec9313e539c6648f62750d4ba3ebb364a50630fd4e20e5d47d2e0d91da953ead122948cd1fd3b2747b17d3f8883cb350a0fecd4edb23e51f1ad2eb10a0d14e66ca9e1e90a2c71121447e2a9d9ccd98b9c648caec451727d2947d2eb7)
(k 0x1c6a71ec873e47f02e9cc85538fe0b271abb114ba82ad12987a32818a09fce3354eb8f82fb347b354f9919039d9234443f25c5f4a46e92f414ecada7691aaa8ca520753db34852b6827f93ac44fca5a0a229da3e0e79aa3f153fc853653b46e2e4d5c624edf514f93fd3f07343c7d1b4a52eb7)))
(b 97
(b 216
(k 0xcd544df2ec4f9be669c622271b4cf934a2a408195624fd8c833e422b47889f262b8cb72cabc71224a50711c91266827e1f3549d314a4eb6988327c192262ab91039b9f205f588fe3b21cb72c8588ed060f6cd294f94f893df5d6ad)
(k 0x7eaa54147c3f64e959f28ac44b906fabe2a8c972444812e4b72c64f354a4d904fc5656949478f817d3eb92a4af0ff7cadd4f919d627ce38b8a92c49f2dcaf3e64e6316e0e6b72c58f54888c5d416f8fe4ad3716f354a60614b1145e3e16327759371b4d93e53ead))
(k 0x9f8b8329a47b18cf92748138d8aa90c54f9763dadc38cd23f9023fc2b4dd3eaf0aea5d4593a765d9110fe448be3bc9d19668972bdfe041aec45196fac4146ba8695e58849e6b410f50d2bdbe6c8e31ccd927dfead)))))))),
(b 107
(b 136
(b 73
(b 112
(k 0x3aca9574fd38d03071b4d4a54c051521a5494ad90ef86841bbcfd529f2b30fd818549cce12bca584a2ad110d54841b44eb2a54ae9)
(b 120
(k 0x1a2ed2ba6da2a40d2d3e5a3132cc2c8ea7e966669f26d9cc194b26da2aef242578ca5995266a2a424b3709d219475164f911fbbaaeb9a967321e74c4c44a2aef03aa25212a5da719de7c9d34f969654bd293e54747ceb3bd153a5b68125e2f881cbcb55251f379d612197ddd0162d254c454a428aa5e74c4d1f1218f9526c96674bbeca226d147d01918166131f404e924274ad69ea5)
(b 116
(k 0x25239aa51353c434e6cd073669527092e328be57a0440cbe44a3e7d9c636ca938c8917e9e129276934f66a3438cfa449062c820dfa5d66a2e870a97da02419de9085cdf6734052117d1321e0625e5f40c688bf214456a53cd1404a114186a9290bed3f2ba90a869ea629fa2e9aa1ea3bbe3ea5)
(k 0x4b52f45532449cd133bce928e25e5d34d0352810e129917c19612699d28a8e2a53350e5484ec24cd2a499152748b2344679099669932a523ea186e43a8e378712f8ce89a7ad440a2e6882fb44164e28143c87848876680b3654792321504792428aa630f34ca5b441661290a06699b70152952af))))
(b 91
(b 88
(k 0x335d60e6a5334b244acc57a0cf91d4911c68da06809b6b99d2bf0332f8484e9a1a0ad119474c55035288db45034559a1064f1bc4e94a988cd12b5)
(k 0xcc6538c5f04cad442acc6584830e12b51cc8f4495a17e8fd4c8fd6d731a259aba3ea3b434b5c610aed30cb5474e92b45996a2d9324195ad14559a03f4595c730b38191540d735a9c6332ac8fa46978b60deb5909c655d6c06f19b44b35a8b32ac5b398ca35d0d4a59))
(b 88
(k 0xe136c13cfa1a89a2c912549cc5f56c650ad93c453e8ca529c275a5e9b0749ce5e89a928b8be26dc6bf3bcab081d3c85a392e129548bf4f0674495274a2aa525d5645429552a58bf4725ce9778528ac1b1724f25c5f0fd36b5)
(k 0x792a4991d2971f4910ab46b341cce15696a55a3a32867474e94045d5fa245f0d14c8ca74ae48995216aab2a5158e89b1cd2116d1568890ad5094560227ab51571550d494bd4520dd2a5))))
(b 124
(b 97
(k 0x34e32f722ced3a5450d7449437197292cc4cb0d332d4a4d839a64812446d47ccb44c7454be4242896b9223697a5485eba4a53fca965c4c4954f91a2e5ca3e438bd1f680a5292b8c35224872e5024c4929f3294851951d13021ce32165ba4485c692a3ea9a46749f68790f484e924692c0d1fa7c04dadb)
(k 0xab17cb944c4693a3990674a944a5de8e9866c9d2890ef264fa3aa622fa267497a8b9525c9c67c8405c7492243aae5b6810893994a23a80b4d565e8d30e169a426ca25de749f21b274bbc8308ca663e949cc1221b39c05b6224d336d013a6266d14aada82a7a2e0d9778ba8927ae344ccb2c8db0a0bbe36988fa89262e340903236a8aba59a4289404e938c476327ba7a658b9bde0274b6cda87))
(b 142
(b 91
(k 0x2b45f1d677a5a48a3a892d42bd03769fa5aa227f8474b289bacef3f48169a94f903de06a1579a6559b2658f93dc85244814450f568389a6c332c65274812bd6b09)
(b 73
(k 0x91ae4af057c0e128e9d6889f2a52345b869a94a12b4992251d6195225a992a470ab4166064c96e888ce54a9612264ad17a56c7ca91094ccbdf27317a5095291996699f26184cc0d2d3e521204a910954a424052181a95155c8889fe81b443b55281c3d5b1325e6197a509a6578294cb1f3acf91d4b7205152a572091a3c54f90d98fa5284a1ea93ad5aef)
(b 97
(k 0x17303244f9081c25725b97a7c97c9906d386124c8f7384993ad860b301264812b5f27305ca6481849869287f95a992dc7538501474bd36a6c295a64c9125798654aac2e606549125685ea2aa52848942496a06759a27c91eb92c84daf4f92ad0234c485f275a0640ceb8789ac0e02b92ac3ae1e7cab4db13)
(k 0x84c04ed32cb9234ad16a4487e9cd725592e99048b4d6a5c80da6c732ad324687c86d5a6d05ea6ca94554a56972294ad84a04295fa6190314ad126d2d4544da04a9405724491a424a94555b13))))
(b 146
k0
(b 154
(k 0xef5ab4ccb2e42256a810408e62dacda22d5968aa1c8b17245868bb51d44ccb2c9fa7ca4c0a8cbe128ea3eb3245216897a5c87dd54d13dd0144da67e8ed2f4b96598c47dee8499a61996899f280849a2ea9224ab294f92064ca3e4292204e731bc8954a230934da2ad)
(k 0x2a2669d27542426aa568c4d010d15297a4c9f2809b255a4c1b61252902749b244a1c54a1265844e127490650a2a43b44d93bd4a5797a44d354c5154a51f21d9a63))))))
(b 111
(b 136
(b 91
(k 0x8088e59202b313a83089369020eaad5089d599ac8f29e59a4e9f90227ea52b49d49d0f2cd060668947ad420d4a7188e0ba9e47966041a1e436196709075ace8641a6296b8c3ae1e4c4f738d06a7a0a88a949f8969389f9ac53ada22988ed2de9f95b31436562853f3ad113f48938e86cd2c811dd68923c0d6894ead4a5524f924456896ae8860883633a0cdad1)
(k 0x22471294cd106668ae1362bb0c912a4a5335133f274ad044b349b17d6a971f6a389b224ad80a3a8a9d266820512c3334a5132a92749168b8c75a2a136bf19c2fc8d274a5284fe48a42418eae323c8925c0b2bf3fa9e56a628da8f0f8090f17d454b5154248f20c972a5ae23abf19c9743ca91115697e338b34ad2947547719645cd0f9fa12a78ce1c5c65292e44a05f67b))
(b 142
(b 91
(k 0x264b7052c256a96a224891ed32bcbf07595a84c3cfd3fda65ba24474815f9f26896e27a4ea1)
(k 0x224a5244992842257a4dafca9041a054a5f9224d88123499294f61b4b726c5e9fe2fdde89a24112a15fa2220240afd367b2bcfc102d3294fd5e9524c93a5087f9648920d5a9712d44a125491d224ad1530944cb25f8892b499112969d6d30cebf368bd2b4a1294991b45e840a8536aea4e298dabf22640aa4f70f))
(b 124
(b 140
(k 0x4044754a92bec8096a408bd3d8811b49d3bca52b426c6d92a2e7094abd2d4af3f067368bd4054a928892f46dc04532b4f70f0da9e88ba0d0f2060287092c9df60bd9fabb3153c499224e94b4543d218096ae3)
(k 0x4845912553d26bd3fd17294b32a44966290966749fe54b8c87121495d294850c454f1646d7d90e4a4284db251648706d2267f172941fd36378d648942448da43836ca531495212451149b8e02db))
(k 0x275014890284b4c3450640c974fd27699f2889662247b21ca1424b310e9896a4b8934dc752641ac5352a5286a1cb2cd769c6ad))))
(b 119
(b 142
(k 0x3e936449520e74f2e649a129b18c5f16aef2bcbc5084d9b4a918d324483beb6634fd4f5299ca78485f663938be294808c6a12b4997c9fe1529d7793697029632c36984866aa525d424495e6595a938f92d5de0f91ed7d7354d5b22d4f3fcef4b46d19c32dfe6c95ab50f9529661287)
(b 130
(k 0x1129f9b645a6c448b25a9f6769165694b2f196e314a196db53d454c4b3719867c94f36d2e93a4c2d4bd3454a7c8b924c99294976d95a1dacb3e4e35986da949d2b54f7798c224db45542568485a24bc04894f529599de3685abbd016c8285d65f47425d6a76a2e889d6b3117888da5abbd9687)
(k 0x11184a1c126fb819fe8896a80b4ca92bcc32f4b90b315e1277a7e24ee1364f94b8445c265acc84b4cd943ab4e3)))
(b 99
(b 167
(b 136
(k 0xa904b548be1de094d8764785f20c2faa695ae6aea849904693aa4c6b515c4349b6998eae83a8f66d21f0d31d424147b4346f5482cc143b4c4c710d5084a21a8982a224458e9898d9aad086c9c8b2062213b0d7c90621a8b5482d5025f47c1d8e6c498e988be82ddca5a7e87a5eef16a4489e47d521f8bf4f14ab3a1a639c63388ed2d2b19c8f8f895ad5114b4db98c9cc6b3)
(k 0x24cfd2d4cb2f4b9172399525e8a4af4a92e64ed30b384847e57093dda67ca0265ab422280c74fd5284864e80a94a13bc995c87cb643e51f95a0687c24fd4455ad7066c44cb484b94054a7c94f334db24d66c7))
(k 0x2d63b010b518c9380accad02349d8f94a3d99644953015982ce22549363ac050d3f4cd3a55acf))
(b 155
(b 136
(k 0x40579434a50db4094a5facd1f0c72c8f695ab4af13a2e6ad9fccb0959fd3556d418093b1f04ebe6e67e840dad1b75a46d1599860eb36a943461235c3418e59808ea86c7d5a870d11bc73548be2b9424d8f64044861a80902d151c9d4555e4384ea4efb17c7c952809ec9b15c8702cc7d0e54b2d668f)
(k 0x6309b18e02b349cc32bc6d850c0566948ae8c8de6c9865796a8f2b411f389429a912488a16595b01599b287010136a92a9294e657b6c69c9d2612b80a52db30cf90a2c05b6939f2814d849c8134d6a9b2bc9d284ad32d0ebf))
(b 91
(b 112
(k 0xc734ca13e4ef2cd090aea37313a54a44a2a6190f24e127c9fed113f8093a68a56669028a86d1ecd12fcd7879fe9b)
(k 0x48542d736c8926d150a52fc9d2bd09699966698e0cd52c0c3351e17ccd444b2a7e8499a8352b442f93a699229085e4788f4ca2410936c3d8ba989fc6ee64052122525544d3112cd4b6569b67ad4404d15299a84a526588ba0244a6c2253680c7d5b11212b90a951f2253681ad44ad5b43442917653354a10152cad1f53d364eb459eb3))
(k 0x36c69850b0caf3e5725ab5cb321e4d9860c70f5795b5a966cf)))))))⟩⟩⟩,
⟨⟨⟨(b 88
(b 178
(k 0xa4a0e4e971fd033acc908d94d8180a06cd1dc989313ec33693274950380a828c9eed3025e9ad8e4eb327cab4b92731d3b4c58a7899a14c7740d1b1494f92f2728cab8eb7c55a6e1598dd052353c4fcdd2f23a4888232ceeba1134bc44ab1dc14e029fa584fc8e0627ca32acb524694ab29784bacd23296ab8f11d78a4a668f64f93c8427ec97b98e97a2e9a8aca932745d2550602949bf15)
(b 172
(b 206
(k 0x8bda4a15e5194a4a30ab198be88b8c7b0833acb5208e28892225d419485445c5f8d98a839ea7d9ee5188f96a592ad3b20cc9718f60a6b5104e366d5428d2e2f9e2669d45f75694b028f85befb07336b25750754cd3bca62215534ecfb03d8ea5275a2e4f87db8ca188d76d32501e92d3b1254e2d9062f93e4b94607a7f28c8338c5b298f6a5)
(b 191
(b 214
(k 0x534baf4a31dcab0ab2ce224f96948b4c9aa92a087f9da3a92bd4b2ac67b8a4d76462fb65b5c844b96a0551c8ea531a4774f93acd)
(k 0x56c94ab28c05f42da64ab30b5b491a668ea51c741fc9741ed6559ee0beab24c8321c6b719476d0e39dafa8e8ea13a9727cb9316da5664b1f0458a8ea9aa925e8bfa937dae866da4bd34cb3576da48445ebb6992cc43984e238b6648d6518f61945b1ac5f14cfe17c7d9ce5320ca31ed2ea5))
(b 196
(k 0xcd4fcfb09dbc63682a2e92da409169da49f8d820da6e327df6759675d1c638d6a66992a58ea329d6234cd4fc84c0a4243875db54938a4a05fa3c1d373ad2b45ed315)
(k 0x5f13c734549f1119b9d68393e2962b590496d671bec556231b69838e375549503b48fb45c55b8c7b7a8a51ec3ed568bb8cb318a8b8fe55c6eba0f69138c3eca6519c6a53c4b390cec0b571cfed24ecb527d113251fae8839074fb34ab8188da7c7f314ab45dea088e2e7f590a15293b495062a26e91a56b553d3540c38ec252b3b3b0cd9fa0a46a06508ea3293faad26431d))))
(b 184
(k 0xa3882888ee6f9e34b088d55253c4abb496d698a53249721cab315253de8a555253ddbe31d4741cf73c643270c94860e93a3e9d9a6085a2d1d1d88b8c8eaea3353548d69a2945909a66f89fb7e4b0312ba2ac652ada2f642c456553eaa4950345d2f5163a9abd4b686293b135145b21d256391395a6224ac9245214150338d1f49d31a3859e93274ad1f4a52f0eb2dcc42d9d649d473ae4a8fd15ef15)
(b 196
(k 0x24e8baba71bc42ae560fb4b8f45f1fc87195668e97a1567749d41195bf113dcb49572d51147dc612ebd3359993851df6e352c9f49d6590c14a4a227da3e0e28d2945b95ace43a4a2db113ad494845593e5b19ac0856c449f324ebb49152520e888968f9d671a39be16aab324df0cc5f02fa43659290a9f0a7296ca5695642badef15)
(b 190
(b 164
(k 0x1fc44d2e278be8b9c63b90e5593f631118aa0ebca5229cb3296d25251f44d3b91b1c28a834edf6888fe7596a4f9be6ea2b2b0a36eaa69da56a78fb5a6268da8a69889beceb27cb583d546faaa9d923a0a9eb0a8a9a8a713cdd2ad534d6d28ba531d)
(k 0x25eaf3f2acf181b7cd349ca4ad278a0683c85450a4c9eba89a3aacb028194b17b274ad03b4810ca648e3b3f16920a0627629d763afb0439f8a3a5df66ec9dbe38cd305441d2e4393e538ee518f6a1a28b35044fdf6b4a850590c445162294888b2656a09be8f80aa91d15431152442c84cd37e8e10a6fa832753c5099aa0a93455b5ef15))
(b 130
(b 180
(k 0x911cd4e2fa949d2d48328c7721c7b15db3a3a83a2e39d17a2a2a0967f10ca52151727c5f93889a954528e9fa6a8ea5ea2d75797da5c299063f93e5a94ea2a2a1497da5ca71fdea3b93ac5)
(k 0x25c48cb525e9e8f871ad49748eaa474a538c97a4c84df4d450ad2aca825149109f8e92e5a9221154b21a49d66fc5491891d25555951f5060a8b96b2d49f48e520a5b5d25594bd418a95729cab9f69713ac54bce345e3af5))
(k 0x2356650d74b1d16221665d12f6d1d5ea6692b51ce38a9ee1c6329e28182f8b6b38c62b210a6f508e94ca3229323d829a7c7f2d86514ce32acf59dc454b49)))))))
(b 106
(b 81
(b 127
(k 0x2425304cc9c593fc627ac64831951501d2e8ca639c69105d7a901175c613b80a0c5947d131d4a67ba2aad11f7fa3271883c9c5948e424949f1651f8a892c7d51405ea3fcfb38e76b9)
(b 103
(k 0x5d17c05dee8387e2fc542037751cf71d8b92fc0c4ed4f8da0ef5177524c20fe1c85d72a392e1b4174884ecfb5585c611d54739d4253)
(k 0x55c7edd206e710d1f2423a8da2c80e1c6ad419032f8b5c9d23474a6fb1ea8e9c680a0e40cbe7b8a2c55d6a709914cc214cf512d031d57269829a0d3b3acb54555a0074b9744511c611d47b489fc10ca6538b22f814df64b17c4311192a1a8c97453d6aa3a76868fc591d5420d61d975011545b1645f3dc07e551a43d164758094d5aab)))
(b 130
(k 0xb517ca30c62d8da41a7c6b1ec17cf28ca3e888f610d226296a4043910519434a141a5c1f6f5308b53d465184eb10d7207e65175227f)
(b 116
(k 0x299b493324a305f8196a3d893ae45f05d7d8d22fab506970a6032c92d453019918a67da0d7286a2214c2996a5d154611ad0317ceb1ed5a7f)
(k 0x13e2f942788c28f992791224b9c6649d41f6ab3149f29972831ec918da498d63a85338c71aacc92d5063d85c9e46d1ec754b8c22b54b40cf51213095a531ecfe49093558be40c534f8f6484a104749e43492b420f51938b71924bdc4188ecc5013f9465094e3084b8fe959067d9a7310fe4b8f641c057212e8311c7b17ca13246129c0fc5d3d522249a6309fe9265))))
(b 178
(b 116
(k 0x6497c6d3c47f0a12b4be284ad245213d9beb703dd8c8356b1414d1b62a2e0cab1c46969085f818df444914c5215b88bac636d253148436907290ba0f7633490e36813c4225d8d1a50b7e4e97)
(k 0x1511274bb7d212843355a1ed518c897a5dbe8aa4363061264aab68d298a52334fb3fcb740d1505666b6b66c9d5a12734b4d2148c0437ca11a6b21b40baa193a4a970774fb1522a0a2ec711553e82464912b4ff124d398a06f705d48a422647891b2131c5d46542948ab4dc334d24c98e7892e3d9475d055c967f0313f518f69093297adc2e9e29299a274d26284f4cc9dbf1d))
(b 196
(b 116
(k 0x222519747b1a4b521d0123420e4e1754b14d2e46813e024b9fe8321dc6758ff5bab4df)
(b 172
(k 0x11a19909fe18a646934ccd06588a8ac08555c694ad4c9524eb27ccd4c86999b49454eb4a51a1c63b334ea711c632aaa92ad2910279cd4e3f8ea468cd2352126438c54533ecff4fae424a731ee2a024d75c6d30c315514413fd060e2cd5a5453fd6a488eaad)
(k 0x1079396e9f03bb14e338aaca2aba7f96e38aa2107a98aab4df08aa22715599418ab53848d2dce20a69f174e11d5728c829a65156f87f97266a6521053bfd32df244cb1d05ac9d2351e0a0435396a991d51938c857f85a9941c56a8d10c85075a9cca8e90a998a8e305a9077d09c54f1235191255af7)))
(b 187
(b 130
(k 0x9124688a82928e6a137cb35b9eca727c1fc9f538a6418f6b9115439f63d9063bb8c0e348d156ea6a2a2225321c7b1a44b4283ba8d2f14e46143454450144cdf1c72727df6970913d8a64c93a246349cc9753848c851537d3ec5)
(b 172
(k 0xb727c1157bd64b3be827b8ca0a6acd496da2b321788a12e4b31a43d8d243ab491aec9c0533f8eec58d94615ab7324773ecf615ac51dc3721dc73b1427aa2a388a1668ea1c6912e4a11c6757fc7421c82929423d99a38c714a42763238db49f0b238a92309235508594c94cd3483dacc731c4314e63f8c23693a2d8e21530b25568ad505253ecf13343ecb73d8969727ceb45)
(k 0xa11be8aa8af71a488acc9d0e38e93e3491a1c6ff45450c9c9f7b8e325c7b314cd4ec647fa9288a8e09a4a1eb2525c438ea2e96e48c653a14ce321c1edea7190f253c4ff59ab465)))
(b 97
(b 172
(k 0xac9546908d909fe88aba2862a256e381a4a7ac74ad092c44b5208aa1eb251c4d240cb55689490461284cd3ad1438e525091a92892db55a5997251866d148d5645096a990cd55946692ceab27)
(k 0x132712851d37c93a2af73d49d1565b93e38d27514f58e8b740d15049494fa2eadaaaa3a34c9dee1747b2e53b19194b30cd55849e329f40dee64a265c82526938a332744cb94e89099b114a5191eab91263a59b8494892419d6888834e871add66ad))
(b 214
(b 70
(k 0xdf4cc44b33d441e9212eb31c6227ba0a8e9721054547652e101a627297a84bbd60a9a8bc9046f92220af2971bec5889c6c705937e4ea5ad25e9c6274997f888c75ea6999b19)
(k 0x4741ed4246c64f5194b3122389723d9fe244ea29cb31c9492451d414ff34b84909fe88893c64df1963a7da64123213d60e5994511da496b2113ef538e0a6f853a841d542348c2972649f1be30922c588b1c46cc99ba8e7da0e8ba9ea58fb574f5069a5ab31b2467612ea1094bee7683a929b9a41cd4e3b96e3f93e5aa668a2ac8d27c9125c61114334e24893a4b9a4b916a4fa76999396701))
(k 0x48c45494a47fa2a156e34568e7ac64df0e18a855a8ab5324b756d478c9bef71635150538535a4a5220d134eceb40cb551d29929be6490e7facc8a9d681a6a5a9666f8246baa2a5cb729d79504a4b16222dc9729cb938e32c7)))))))),
(b 175
(b 107
(b 73
(b 155
(k 0x14707f508f24487f51d29455225f3ac8f91e06f75a7437a468ebb15375a863fa9e87)
(b 92
(k 0x2129d2445940c752a68fa5a9f9224268691a06870a3c85d69fa2a2e72f50d5751e060d1a0bb4e996c4c25b5b8791e59a1a74bbc3a52d40cbe7eae6ab95277a3e3386721e74ad49f4f)
(k 0x142f93a4153133f95e3c9424381f56a9d164be418cf091a64e9b28aa1e809d25982d5fb093bcb33a4ca1d4911f499455b6b90aa3a8f23fa0622b2f2471f20d3f5cceb50d034395a212d14046f2b426553153ae2621f1f77840ad47d19d1f2a69ea5)))
(k 0x2f99c10e6f10c67908ae1bd4341a94bb05b1bc5f3e9c25794a3c8ea22a8f41ae47f07d7790e5d8874295e3c8fe0fa8f0ca871e46f2a4b614a7ea1f1341c24a79762f8863f906e304f3784499c6f2947f0ca5087d274d32fc65284af214665f5a844a1ca952d4319c0cea142aed131fc860b947c4d0681097a9e57026b61189fc044fe02bea5e8aa2626439c68b))
(b 137
(b 89
(k 0x529fc528da2f4050f3f41058b749ee8197c508318dc5b072219a6599b40b1e54a33a1c84972579124895a74902548451e56726290a02e943d4b130879b4755095a3a5010f7258be87886719654aab)
(k 0x90a74a910f549122c8a143c892cdc630e87c2481a9491166260a1259b4b30a936a255627489244ab2f9fc1530989a9e2fa5a87a42449ec4454a2065f02c99090ad4c621a3e9d449565687cb8c814254f5141650376c3d421c663264892746d59a1c5582241748a26a52bc9d1d4b5086ab9083a522a51d47b2acb52f9528f))
(b 117
(k 0x1033bc1fdde2fa02419568913a77a3c4945336912318b2178928b365434be0ef92b226d2151e454ab224ad494ef41a9e0bea5c842f5bd57224834fc53d130f21eef3a44068a8e8ea418ab8790f165df154ba8411f369fe1e458971bc4d0b20668947c3c4088a8355837d169e5d825e5ad94241641b0ccfe27941479070f3a5dea9)
(b 142
(k 0x406ba81a94ad2642125987a8e8e93a80a248b156819de8f13552a121f3098694b225039091f25d2153c7b1217ca529a94a8ec24b2455035747cc2429f0d87a9a4ea026ca3b2136a8411e7f53d120b30f114833f52e43cef5282acb3451fb0f1b29abbe12a9)
(b 112
(k 0x1c68308fa1e1e779d23688f8ed151d4e3164fe224af214e3164972ac249126c9b506a122c03b3dc068a74a1e2031f3bd0623f01087c1603131648a9b274bbcbb3faa45493a6383f98c571646d528aec2497224c794812f11aea12ef40c7c90e86b8e3eb3)
(b 102
(k 0x2851122457622a934c1d49147851dd7211f291a9e6d25c815083d90c6f1fc63205524583cc0d21444eb2fd670102250e633bd423bd4f548ef21c4716c3b53c296ef259c6a7a2d6603b6d966bb03b719de849a64490e5998c5b22d1f1f)
(k 0xbea51644186517c85529b62c91e55accbf121918be719d23a90a2caa52150210f214550f52c97424b214b7744d032acdaa101db8e8a87956408a5426265daa4599563a52121eaea42590ec1fe068f9b481508a78b2a12cc85204ab22d4a36c834256d4751f53d5289)))))))
(b 159
(b 112
(b 176
(k 0x1254bc40512a78ee92a32999530f12987a72a69524e95e52a8e29f0d2bca54c602214af99c4c1161e3693a598a0a730f0a9a69bf011f4504daa8ace1b1f)
(k 0xa0c35052ba448e32c88336c051101654301415124eb7c14a911d60236a324eb4c4493a21e9e9b485113a0c36028894aa92221c659294a980a0a44a061b48937d032961ab322697a5699a629280daa929c7799c4d4b40c53542418da3b93354c3e02e9))
(b 161
(k 0x1edbe53d6e1b0f212978f943dae29f0d264a129ca94f4af31dbf132429c93953cc7449f25c9666fa2221ea91665c91287a9ca50a9aaa727c8b322477a89394651e29c8f5da76131f)
(b 140
(k 0x29e4e9bf19444f34ad1f01b5432b6b8a9224591b6264097279899c4c3bd3c878fc1413aaf465be9488caa4af294474ee908da486321de9e9d8fc240da71a74898e81a66a408db1d549665c8a78da95a74a92053d3282a4db3311d36a42e32e4ea0f6a12e53529ca94254f07b999655e1948f2cca9284a72242b90653a0487a3289a56a79654b01)
(k 0x224a5176a7264933ccd70894cc7724c8323e0279832c049d36c087094e95e2c94aa710936ace3e0551dc59809aea11f4c91b4df36c80acc426b62c877a78da4253b4e54f8f9e689878449e6a5414df424db98a1d03109449824641768f8fc250d3ccf93a54ec3))))
(b 163
(b 155
(k 0x13a87a3254913372ad4729d213f4569124ec8317d21509826489b94a7f24cab5987f2b4fd4346f2ad5253c04126a92849e23f01a389d24d0f558809934710f5091256907373f94f15)
(b 120
(k 0x22a5f53d1d370a7a3a02d3202b3)
(b 204
(k 0x17926a92b4569566b836c04df3bc36c54fea1020ce515194df1f4fe699821139f9de7f54a5ca720290966549a6056c7e1e7f1951d4048131e2aa51de14d509de1e908df2f94a4baae5391f4054729cde16a8aa84c9242df2fd2d06531902a715a8aa1e7e818ece8cc3cfd365dea93f86fc4d2145486a769695a6fc3d5689)
(k 0x44c4051537e7e2f86d2a61e23f0d164453f52b27a56c3eae7f10a3696aab1128095256818d66779a67f0d722c86ba51c5f5aca710f51cc63d98e4dc5f20ca743ed67f16a4495240aae2aa5))))
(b 179
(b 111
(k 0x2448f9da235b2a54f40c6fa1a20689ab6a1324a980a56e910d9984ad42a7c04f284895a854f4246d2cd0e61bb430e7a56a6e5f88ccddbe64a061ec93a7bdc1ee665293a6ba325688f3b501204b322461e7694a1298aae96c34adad8a6ccd0d4f5572b626212594b50d32471d5d3b2b65606d498f6a90773d96a4b8a949a269efd)
(b 95
(k 0x7f808ed577ed6c2c8f61fab537cf7446b62af779597d1f03dcec5e56dbe539061b56a7b8959ee892944338cc78fa068711f2d50e6f93d5dced59c7b4ace9465378a886ad44f646b3c0424e1a3dcdd1916a8aa672b7eb240c927c062a84a0656d3d4cd0355dfb1327a898f66b94e152d71d51155cc90c6df09e9b5129292eb5ad818d13412e50925e3eef)
(b 87
(b 199
(k 0x283193b42054aa0a765691117d770b2871152c90a52ced3171c0415b8cab4962fa62f710d998a95ed0d4ec59809ae2bb3b56bf428525449ae4e88ac348152a263d9beef)
(k 0x86bbd0910977c7c5f1fb2b1fa9e831bbdbe529a28fc4ce31257b8c0b2454cee020aee2c973b0adadbde3e819613a50940e27470ceb26022228aa4701044cacc63d8b2872a4c37695a1196495a54e042250e8c95b1f37dee8184f6470113d6dc34592672b2b44054a56a67137e892ad4df044ab68276a228cc7ddf67))
(k 0x1ee0f73bd424b44d125c8f67e9dc23ee31ed42369664ca1c0edc6819d21dd0e769faa7a269324a102a7809c6848a124e9e818ee418284f7010f276a9c9334e261a259912a513c671ec771be6ba065a9dea1081b8d427b9fa939b97c97))))
(b 155
(b 187
(k 0x9ccdd030933248720d1f15139568a3c252d36d3991a4261be5111762eea92cd264588ad1cde4192e1f84ec764b324934c4c7059599128715b17883166764559240a4253d1cfe2325da42639071529cb32568c976d34c51f01)
(k 0x1371474dda2aba42a794ef93a42a5292ce6e68a6292a3a91a428491948d2b485312253f8a846513672fd4f51c4e97e498fe54cacf917e54cdcad80bdc0ff3751cab5689bba50d8aa9e1fc49906b4a9e56acf4721cfd23c454a93f9125995a4190e639762c6d32b51549cde0303))
(b 187
(k 0x10955d4e369092253a3bd47529bc456ee3ca625c94a708b340d2109d9089d226671537dee0db232a4b32e5f20895accd252e45cd6a53c24a577a3c50850a74992ccef998a0c352b464386670544c54c0512818a72a4ef2755722612484ed4f4ef4654a7f)
(k 0x4ea1281a267cd1cef1337e895c55474649d425ee7c9beab8df779fc84886ccc2e532529124ec54df7ba227ca064cd0940cf93be268f1122e9f21b7334842673f44927152a5fa709be21a89a75de112572d4e151c931c2d12c6a2c560737)))))))⟩,
⟨(b 78
(b 110
(b 172
(k 0x1567e9053348d152ec436528389643d335155d2965608f9dccd76d316341a1e15d2692c8694a839da66a7976ad)
(k 0x15143c77a567ea4670c153913370c745063e3d9413be0e5da57150b692cef97a467c8a53e656aa8aa9c2d35755127677a93418fc243be7284856a0e70ca51d4cea28a897d252b4755111d48a1e9dce4ef133479a2419de59ca5a61c3092ccdb17695a9e59b4c11651599ee87ab5150899ca1eae8ea5691e8abbe830d))
(b 104
(b 178
(k 0x12b12f4ae12a7a968a9b7074cd3b1299ca121347d03b20f0226ce55d10715a08a0d3515564b313b29a8ab45da568fa0297a521b72b245012b503526c6076931dc4a4b540d265fa792b404ad2ed4f9db4c5454d4967690ab28a85ce73374ecf341d0f0ce4bd3e5224a8acdd4f41d3305d91f839c9b6a7afeaa9671f1394555a83c3e82ef)
(k 0x92bbc47cea929b6d30bb2b63e28290ad54940c8383c2447ea2a0a6e798f63bd215a45920cdb0ea529de6dd260e56c5436e529c8db84a3a90be42b31550485cca4225275a68848f6a7ced1f2ed03107073e63a0833e4bb2b59d3756cbb53d1f133496b248a52d36d83db4cf9214bb454792948f9f2479220ff8b4ad063d9765fc1c47d0642ab6bb01))
(k 0x10711552a729093a7d4049913a418d24ca823ea62db0559c2b53ac914e95a892fc2949d3e9223b8910ea3d83717cab0bd01958fe4250f4055aa524cbf419320ca911d47b41cb936ce11225260e80a0675a3ea547824d564ba3f4f0db55c1c0ed56608be41cac87ab512d310741841df29742477906258bea53f95625d1225c9d92e9ca1a833ad03264895686d8ca84be42f9d68f92e4b10d99afd3ab3)))
(b 88
(b 121
(k 0xd305f3a93a3d8ee499be69a847f2cc4251e498b6238de71aa417d3a329b62149d7186d9f572a7)
(b 111
(k 0x3b304378be33a568916a8f2cca91dc228ea0d9e6448d27ca6e831665491293112529065491e5995e7b)
(b 161
(k 0x29c892d43b9821d92e13a892949741ca62246741dcc1d52e338fe18ea102497274a929d6c8b0a6289722b9be2193a378b9478ee2f845294e113a5494b3d36c53d163fa0e8791f0d31d123314e2f93a1b6754b98e29edb50509484c75295220e7f25d251a4c7275126309b9fd5243cdb494df225424892e284892a53a7b)
(b 71
(k 0x1f323294e30f6579424e9f3374cc24ca75f9be338ea639c248d6c52d09318f62d54a22291a3aa3b8cb520c1427b9ba7ea5c9451e46a5c271707084c1cd34554237cf92d4834b9495282961ad348cf930d15b18971b73345434d6aa5bbcac34d3a40d8b10c1be9d979221b98d0f538b34990734cc12cd2f4f)
(k 0x8b4494a0668918d4e2cd2e1a6a111614aa4df2cc458c67ea0283a9c6f4f12b548509fc8329c9d22cf9718ada9d720fe231a4a10e169a74c331d120764794e319073d1a69ea6ea7a3e318464195c116752b8ce3f86611cacc75283fb4c548d34e9066f8445d1e4f73b)))))
(b 68
(b 176
(b 193
(k 0x20e59a14d34b4db2e4ad08aa84ae5693255916af30c34e665984645aa44b856d24fd0795696a44cecdb41952a5)
(k 0x2a41772f54a4298a5a87c3408b9db4e022a2879fa6dccd2d0895493250ced030f64b916499b32f86d3d232a612f5dc6e8b24d4da79b691a1e14b4f284692644b11252916ad3e67629f0f2ccb09f24ba1e8f2b5de12e7d091a16a29da3d1d5dc7c153475ce52908a5aa4b351c8996a9248d474b54f43e620f63fa84892a456accd120d0f15dbeaa290a62a4bbe5f07))
(b 155
(k 0x96a42a3c1d1f4742b5667c86995b3b8f9fa2ccab83c442867e28b3b4863e44a6e799527ec54296226d9422b4fd5497d3f62a598d390c042ce3eb1a9e55aee8aa420d3b1c454f5351f5dd1d99894ce569131599b7514b515486570d)
(b 120
(k 0x12d79c3cf936d1f12b69a4259a3e56c14e1262448478cb2b43da66d9c315)
(b 106
(k 0x8ac74605114c5a64c6a2b4a2b0d4141071595a2298966a7bf43ddfa95a3e82a3a14254a448b0ae55a248536c4565691a0e8f9b68380883a9cd147c54942ad88d743e96a808c23d820e02d3688ea0b1a7665418fad38a850904c33851321)
(k 0x509530136ce14b4fd0e153c845485487c63539423d9262b5570d0445b287bbd523c97656886bbca93850134d314ad213f4ada7a5c2bd1e3bcad2acdb508fa126bb445012ad520b39ca14ad1f4db11f779f249a563d956a94b84754254c04e13f5210b9c85862ad525098e2a5de6dc351333)))))
(b 93
(b 161
(k 0x971ec1f54a449524b89db04a94dcf625a750715284a4244a0a7e9f23db64506221531f84912386427e84bc7d374ec83a9e33896bfac68929e9ba66549ee1ab3)
(b 201
(k 0x59a02ad28aa48f29d2513a59ae4568ae1da4260a2a478572b5666d8fa10169c54db0cab3202a995a940ccad86a2a9091f434c67e83ac04b323ca9ad8b33f521258a91530d47d5d37d2195a2429582488ee3e95a38566434ad44523385153f5527b)
(k 0x14b0141880b7d5220c7d1a47b2e4a50fd129724ead66538c4866e95897ab4e386d8d666d92c474233f521448ee6d8fa95844a74fd0dd015483191c670ad224fa3759d3c8f)))
(b 83
(b 92
(k 0x69c15094c52536d2d3bc47da670a2a425de55d741df1f53c85010f32aa5a6d9c2fd05cd3b9cbbe3e9781ef7350bbca917d3b9b89dc3cdf4cc5f958ef13a0f9debb98c671de7b4aceb0a6ab24e9f0d)
(k 0x4549920d2137c9102fb7c7da79c679976a72b41c6af488ea47a1210d323d90147ce34254f4eb4c569153f50d71a1e6f9de04334c7cf94acad3850184aa40f6d3444628aa1277880b8cef426420f6428aaad1e4bb17c53dc6bba76d304ec94f6998be3fbbe1aa1))
(b 92
(b 178
(k 0x2a70f169a0cad4b0bfad8bf4b6565f484568be2ae912fca937ceb959e76301fe1e9ca9b5b52d298f93947e66b1bbcae8509ec8f43d87386b66390920c8f958adb0e7f3be3f3b03c95cb5978f60f8de1dedf2d4a94b8ce499d74f)
(k 0x14f6995b051dea7a6292a57090ada0a3a98a56929bea79c20d954bbd6351d3b4c54f4ae135d0df105de3e8ea638c2428a52754f7092e4888f61c8487a02988db95a6692a1212e23839c221f074869efd))
(b 99
(k 0x1de7eb4d06a52740969d329a26d8e336d06a791eb30bb4843a778be0835692c3753c6da2a3c97c4ccca8a9b6ef86a8423d66419fa8788fc3cdb1d54f3f5dea9)
(b 106
(k 0x23a910ad80a0c851ed0523c7d2a48f95a548d917e0f11082848fa328f21e51169914598a92cc794c4d349507889c20ad8fa0c9d23e121223ca0ca723e2b49132598b34acdb45506a791efd132688f24798226552404795084ecf6a127677a0c8f6981e55a8329c612746759c34419073bd423d93a598285227f2d4a72748f1bc751ecca3090a0fea1274613ea9f21)
(k 0x1f522a723c6921441cfe3ca848303eab4933f91e0967f4e8f2099548ef50a567f0bb54a3c93218509fc792155b2fa9f09091478256b399a9a90aed253054f0fa59a12a797d3a41880aec5f3ccf941c6395e3a9b74953c2eda7210bb0f9de758ce1b8fe52cbb2a6770d509ec17d42538a120ca717d224783da43073f4d31e4eb4e883c8d630ada469d838a195ac65f4cc2309d4863e809fb3b434fee3))))))))),
(b 115
(b 175
(b 134
(k 0xa54494231a56b544d11194a727c2328964a2212144a94b3276270b40c112c94249f579669e84d606b3224c94c4b512381a044c5129f52c040eaad1b55627d114c50952972d1)
(b 146
(k 0x286224490aaf30c244932e4dabf06d449225293a50a224fb44b31496184ed24912947d5c90e3a95250843ccd134ac8b27d7e88890945334ad2d44499a22b3a5a95c4c244da5298d66dd0b328622909225f82fe9eb328531444af424914864701)
(k 0x3bd12a9018d12c954896c4ca70bb3beda9eabaa92855b332e425ea521eba898295df192cc59c742cd125bc869e2a418edaef2db13436670b0bf4493a9892e29c9761a3a5097315374225139994a56844d222ca951d2d4529023691ac95c9564f90ed1)))
(b 179
(b 146
(k 0x53d5e892e54727cc31729e9425f9564fa66a3ad490851d26f75f94a99a569b98698a231507b5083fd9d3751c692151226f1148d47598a0a246d5f93f01)
(k 0xab54ad4874952b4dc77ab426f255995a54ace61a66325291131d48525a7a570b44c325528995a50a3a25d865cc542bcca6195a5294225b3144cc326e55a62df444ee5989695f312942aeb69ba16ef2cc2bcfe47916898a7c2d4a959263f53e55b25124dd0128f1337e06cd))
(b 147
(k 0x26ebf3f5114248b4149f1672dc42a7eb32bcb916648a2254854a3d11494871d657570912cd525394252912579733713557a7dab0b0c345888accb92a4834bc599529690688a3ece08f57d24df2a53f13d05a382a622c317c83284890a942a5a6dace6e5f8449b6b92fd3f13)
(k 0x2d4a714f0321c53bbcb72ac9337c116a94488922e9e46a063b8892a656499570b216499a26fc4c57ca380a2a68a8e61853ae4b3122c32fe06429b27784454acd37c91234812a41150a52a229591a5baccbf06aa2c6d53cfd2dd525193e9299a2cc545de40882358f243a24d12dd4a5cb6406945b64b3539be5fb0e1737))))
(b 121
(b 147
(b 175
(k 0x9790acc9b284a72a445e26bd32c0b941ace92659225a829d728b90edb5f852a9c7d21481244a92f4cb296b36495a6d1111fc67294875986750848d66832454e5a85ec4ccb2148d2964294ab336caf6498c227175f9225795241a42a092e8486da0ca9285729f)
(k 0x51d6727c9da0a4ac77414bf04baf60a52936549b65f8ee6fa38bd36d013550932c405726597b474fc4c2dd3a509664895e6197a55ca7284bf2bcad28c5e993434389d9fab32e4cb2fd0d928152779593f6b0bf6da771b14ca30235b6529c57e5ca42214812a46d59d0e0232cb30a7659b65ec4465a7c50afc5f966a90af5f8a6659662cd214168642880afcb32bc8132c8551b262717))
(b 175
(b 131
(k 0xa55f953152cd012bc1666d6c97e5492b4cd3f27d22267114853d45d1d4548740502bd0915392e8e9024290e499364f88bcc51522b334ad7acb)
(k 0x10132d3f2dc6599a87088cccb736d7a5a99a8082faf4651f4cd23c9b65966971015ea068aa426c84fd07491178aa7e439b2bf2d46d90e89a5b032a4da226db21ccd173014f9151b4a52a4b945d033350117aa7a2e619525cb6c2e46d96a6686a3a206815eb2cc6a7))
(k 0x48c544fb2d0140ca92cc24d465c902669015990a4895257892bdcfd28c51a52a3c4d015e84564a77a0289a9cb724a5e90a10ab32f62680a8d96c9)))
(b 112
(b 175
(k 0x4b9164393eef4249b294d126240888af4cd32e2668a023448140d0e0cd87cad173bd3716f95a6e0d19ab367e8aa5a87c4d094faac18d528a97ea2a220595e966a926cab21e624f9170fc9f22a2233332d0f455525b98c8777a0213552a22d12a49f8481535b658ea8ba2b2d0c65c99aa52bcbd89a9c14e43a958665966136539a32d27d0943d452fe26dd)
(k 0x870872e5aa9f029cc59a4983350f3142656ad843a662b9dc9332c22652498fe65a7e270f1aa9594332c874ec7b8ba1e77844b552b50d3e0daa3d9d2b24c8b21c53926438c6448f69fcdc26d962f94e2a4d51d4549366acb4a52f4de25acb43c5c0ea9b6597a9f1de26dd))
(b 147
(b 175
(k 0x9329c4f4acb3514a332c14b494794643887093a7a671753b6c29c7b1da56499212d32d8bc4c08751c5ca71133790ea56d8871ec9364a2c22aa5474296974f2254521d920bf174d5494051121db62e42e54edb2a4bd0618aa22a589a469f)
(b 181
(k 0xa51fc7b21c21ca736d4a449463b852a2c774988b2a4773dcdc29487b3853d4e57a67671ecc63b9168f14e86a02658a7a9d5d4386fa03353f50d4b5214983b91ea94d4cb224bd274a13dc5c1f512488db5793a508ef225520af9ac2d725e888af44e51e6da9c833bc7348d0f4354a9f)
(k 0x294df0b1528ec5cb317d2346c45d4a4783fc048f21c5f47436b24c34996b2b3bc04894b434ae0288a3a86c5c24d46a7c2d920a7a1a57173d450ab292a230b6d8b5c5d4377a469f)))
(b 131
(b 175
(k 0x779567b28ca51331da2681a5e43a9c9a9b25c9965e86b30d4a06f998eca754a4c4da6653891294752cc454a253a265ea02a949a2c42d1351cd9538a2809260faa7224b96588322c7b2448724d7a9f)
(k 0x9b2164bc3654e22d462e5870b444774066e55844966529864586354cdcab87887103539565490361a1b373f5438ba4c40d4e43926878f655830d26a90da49a9c872f4b32bc49a2aa52ae6e29aa31ec65a1cef3f4df8bc4c455ee80a5685a2614e80c553f21cfd3bc112b96ca7e4393f28d4b0b37e6e2450b44c933f4ef24a9ba2643af4273135190e8ac0451a3a8990ecb37e2e9f))
(k 0x406561fc93224b54fa66db44c43d26809968990e9a9865a90121ccb4f829f1536b0c9f11721cdaef077cb487369365cb2c85912899724555b44d3f2f5010a7cde2e9aa92ada6645a269314a9a8fa87368a54554909a8fd4a8bc4d014fb6d4f07))))))⟩⟩,
⟨⟨(b 73
(b 161
(k 0x2f47b95244a426d9028a9d2a7ae51121ab32b447e9654a2e9494374a2a4b5094a531494e936c2cc541651e1c53a4696644c84ada3b3c25a9d5c94a599128895a5b8e97588d1046d4fd52cb)
(b 121
(k 0x12e4e9ef1f2dce3034a765a7519e48d1f1656656be436cb94ebac0668f528fa6197a3a836acd1a670cf978da3e8e2568f24091aa9036b35526ca4251d4354cf78a833d1d1d4050d719315551d404b30e165c84bd115769f27fb669691)
(b 91
(k 0xdb2747d204892dcaf1a2ad334cb02ec8d3f6896e6d9c63455341a9e2a721404ed4b4f74fe3eb3)
(b 211
(k 0x76ae4ea892343e91a36acc9d2bcbd1667d9c63893a618ed3a9b61016d9c676accb9344ce7bc7c2bce2909b62946d25c7d0b68d5993a5ebe4a88fa8495a57996668cd0af7c9c28eb44e35997a2a2fd484b312159c05b6911094899a3b4cd59a02524b9465b62132936d962448d2043465a749c6894059ea9)
(b 81
(b 209
(k 0x47d164e96438d9ea91025299cdb2e6eb0c33386cc265e8b9b675a3a91090a8691a4a5aab9f2479d7771b25685ccc51d424ad2cc24709bfa42f91c9733acda33e2a475a713d0117a8a99d2145d473ae3f8b)
(k 0x97b0cf94241c6fd3b5093e52151eaf234fcaba8e718ce2bac5aaefb8f9d68a833beceb9fa5f5322275b2628ee3486ae112c39f890c7c175c68fa128aa44ab9e697a3ea9bb89309e7986e97aa4434524999c2e77745d571ba3a2f8aea382ca1a7933a473f43))
(k 0x57b3d112cc33d5e4ea5e6c88b1e46d4bd8b59be42cd573446e55e8e8aa7e242d155d1d1ee1da0271c8d531c74712167a126d9f32fbba4433e124e9864897a659b68699aeb))))))
(b 93
(k 0x262b990e0ce730ae399f2439d373a78cc475093e45fab90e5f80cdb2733443b2fe9e9323e1b3570891ca927199e9e43876c7ce317c0ce736c9a26dd3c8749c8d2f52c4b51d67a127c85fc85093e5666d9fa424673f5a2748eb2354f4bc242cfa5a0468a4cbe1b24f5fcd115c47d0a688aeb343d6c4fe026b9962fcb3405127f97a568cf8a8f93a501204eb32c19e9e91afdb713)
(b 88
(b 97
(k 0x2fdb2ab2a417b318aaec8725a909fa5facc21d665c95f090abc85fa84a2a173214b509758919cd4f7d92d51d5715b51d7f2143509455d2db)
(b 89
(k 0xe7155150921d1b08ac5ee6ef345230ce5999ebb82b9cc4f4383386ca91d6db5586da2b4777d0c33e2a4497e59a5a74867bb5a25e877d94e9404fd4bd236d8cf2ccfd6695b13)
(b 81
(b 181
(k 0xb7cb5155051b51442515b7d1d21067549125fd3c454a9339b65fcfc3465a548fd6d97f57)
(k 0x23ea39474fd15424a9a98b3424db2a48499e6dbacbfa5844b851d2ccaf296d12f413d9ea90bf778f243a5edbb986c3e9965295e5990a5e99a7595217e312a475214cd6d95a1a2b3244cd2251519a6711d44afcbd033c559ea91323385f9c47d19c5f2189942a462ce1a66b6c3743296364cf4762aa29d2849660eb4c99c3d1d5b609e991acad1e552bb))
(k 0x6da1c209963adb6889d26799ca905ec54e32a4fd147759d2db338ec2455677a3e2acbf2a4b3338eb19cbf0dd092a4b3ad90e2acbf3bca9424fd147779d28aa028fb6c87a1824aa4752446521d1536c2a59e152996d9223890eeb1725297a599fa14b75a64fd3a5016d99d766b))))
(b 78
(b 144
(k 0x25a5b47c831154994947c932fce61120921c1b2f43b10ce90bf449d293a7b0c39906529661d28952d7e8fc744b5323491a9894a4363e808a7cf551404fb5fb6c11f62ce6b324c36adbe410f1598a3a3a9fe1323acc65a6d8b37c9d2bb)
(b 132
(k 0xeb2443a51a4ca1a8cb6ca5152599d2478b32fca9358eb51c3a57e569534339bbc15273a39fe9697e36dd3130b33389d3dcb348a02749b61da86acce936dd6bb)
(k 0x9904caed9a6b97a56bb51d3a4db404225ee7fa42809f21d4f92650120c549f296a43136884994b213a5316dae41fa89988993e49121cfd23444e0276a0da25d8d6264f9091cc5f2b9953014b50d6dacc1cd123bc5c824e9f3d225518cba4912ccf93ed290fba9a4689c05b6bf)))
(b 91
(k 0x61b44fd12d989f266b64e91214558674b3d012745db2c0ff38b0da2669b2ad089748fa7b93abf13d6c8e6669fe19e8520c931ac5dae9962156e085a1a467316dc60ba4f02c370429d61b264a5a1866732268f96da2b3)
(b 81
(b 97
(k 0x90accd92e4992acfd2fc484bd7697e4cc4c29566548e244922579726b9b22a5327ec2415357689b2f9)
(b 100
(k 0x1184914fd13c549a20d159a0d3f13c4c5b19e6c89e13aecbf042d1d534fd2f4182eb3cfd1c4bf3388527825214ae1b13151e5a8fa12a0a7a1a3575dd8b47ca991a2a979762cccd484892a515a99de9f93d53d214bd154fe2657489524bf2a5154bee633)
(k 0x34522429965d2249d35c8a9a2658b332c1133c5b00c90aec719f2908248a10648d0d13224ae19e852e4890d19aa8e9fa5e9119a94bf10a899125491e0768f5d8d92a46517a91072892fc9d1985fae471274a920c2ccd9769c28c83967a026b996850d9a468912568f96c90a4e97e112d136456952e92fd9e75)))
(b 97
(k 0x294b33e41f4b94894a65a2a4499a5e95e5f2fc1fa5d599126c9323897eab03e5b2851e47159a2a5e97254aec1f2b96883f61296a42d1599965f9d313)
(k 0x234996c91e2e94a234a5264765999c51e2646a2e4ca3e9783bd0a449b25d94a6910a3e9de992fc790e35d91289a2a779528d3396c7515c488be429f214a8526556478a92cc713a5157782dd6632a146c9668d0675494a8f5d97e6b056b44b31949d2fe8633c1b7782fe8e101a6acce94bd2d6799467c5496a8e28f0945521af921ab896bb4ff979359fb462683)))))))),
(b 136
(b 107
(b 175
(k 0x11945d4b4c51d43411b0116e8e4b8de43966143294548739a5b430ca296eb8e8fa43a1a3a8de6c88d1d6031f08f274b33663ea78ba86a060a0c0df31fa9a2e9886f4050d0674793a3a9424ba931fa587d4051f1293ea3e339cc0bd224c8df47a198c8aa024063e8ea2e1e698c051da58f94551f5b52512175a6a92a2adb0eb3391e47ceb40c9e37c74455324893a3797e2fcb68e81)
(k 0x2ba58d292457386a5a92a428e9554c51515248ae64ec35092fd25979d67ca8e098a16227ebccf949509475159dbec7e9f680a8e51e2b03094acd33b1a96a1a3224c852a60216397c35194a5214f4a94752d455e71709d9645ee2a69d1d0d80a06b39e607569a626d942276a19d62b018baae243010792769a42c2511205d621aaab0d012cc81474aaa1a848a91d63a296754ee02d309d3aa028ec55f71f))
(b 95
(k 0x43515405071218aa1aa13f4ab4c43f50d54866aa4ab2cc7940ca17d8ce7c9173e5031331daa6027583a952fb21d31424f940c50952808e24c8f233c563e9314b3f5158690e3788096707454798fa748f867174eb21d42498ea4b972489329893acb)
(k 0x23ef740d073ad5acd0b24e85e8395a4cacc81888b2d153e5032b49e47cf93dc5f93823b1f8abdc215963a9262fc062e5a521274ad40e0e2ba31b2c812b49375a844449b3b90124d2741c9d2b45f3e423ed33a92656a0e489f2fb50821b5b49a0efb2b47dbe46722280a0e15a597dc7d66972a4869f620e7da2a9d0359b5f6266598a8e2931dd5217c6d1d49719c87434591dd330869659a38ab542ab)))
(b 172
(b 140
(b 107
(k 0x51c2ff318896a10239d3cf3444bf9d952fb17e0e6912155521c8d2653d9da1a5483aced3d2a6871714b50c75a493d4c4214634356d6a1222c903455f88145e23071f6428eaa1a9607c8fa390523d7713d55242a5c1ea69d852d2ca92148d1d53b15da5c5e2209e991b425e5236902bd4348f0aa964d256a14a105947a0e379f6a515336a727d8b245e66908853ee76869d4e71f)
(b 116
(k 0x4450326c8718c6d204b51ec6722e81894ad51d36c938387d93d292842f45e3e970b288a0647d263095e48952284592056a8f)
(b 197
(k 0xfb053d264bbed7a35942ab21d1f4dc26e93889ee8b90e9dadc4452254a2e1d4b52e47d8e2a52be3e8f)
(k 0x5ea0479234592bcbf047d1edb5095a5e96e1029723d4a5784caf44896aa5234bf2bed2712a40915fa229daad7a4d89323d5e0b795a6e8fa4c23e7549a767da3d1726d52153070b547ce297059499364badc56df6839261d4718fa3d4b45069498ea659720af5563e48a3cab25cb55297e0fb47cecb52bd4321))))
(b 146
(b 116
(k 0x24c7929c9745d1f23e4990212711153949423cc7d2e2628f9b4793f4a12fd4f070a124e6e47c9383a562629f9662e871114a517499364b8c65390e338dab7)
(k 0xb729ca9041d0aa72949d2d49b2dd7a20e81126b71dc8f3f51f54b645292e0a5c460e67538ee4396ecb040af60e438839328d2f475294672a54ebf206339f25a97e1b4971dc873a4813f427e4ec1d564990e5bda4e210f172ac5f2fcfb434813f66621cb741dfe3ed1f45d072fd4ea1))
(b 132
(b 119
(k 0x852354e4bd0c4b075a9cdb3110a4c9424898e5ea92888ea93)
(k 0x2cc4f1c4a114a5093147c9d24d670723e8ea2e7fa1256a8a9996a16b0745c46a3a78aba8b98f1f24d6687021e9b1f2954247e620a550c25453a4ff2053183a3c2b4dea79ee2634f7d90e7984f3ecad1314294a5ebad118f848c54bf3cd1121d1f8b8eb47d0345d3d475315aca2a422d290cc50347c495d68fd14bfa3d4c19ce636a7a40ad2749653ae63430a519e125ead2889fe9e840af4ff98d2e0ea7))
(k 0x9da6ca723c40d3b63a84bf02ca4d6e2f8de568ee24c911dcbf0f335a2a83a04a555a3e115a3c0c98a3f170ff3aa630753af5090d68391e7e8935b95a8f8ee0e679c5d3328a8ac7c811029ea3f073f54ea9))))
(b 163
(b 132
(k 0x24f1147cb32d492850ab4812f62290a328e9fe127ada57113fd1d83a5c9890e49adcbf056c45f68a888a45314553d8b85fd1e0ea7)
(b 140
(k 0x2228fa1af1088a5d668a9523b9568fa4c103114952e5b97e3b9364caf41de3eab8e25b956244ab2048726e8a27a972529896f0d41566ad0bf435f683a2a272a2c4547555735acd98b9ee17efb51e3e0b37dc5d253f49ea728faaa6c9571146676a7)
(k 0x90c54b31278381c66243a56592755a8a9563bc44435151dcab2f64e05d88accab7dbf410eb39394e5584350eb32a4b70b797a9e5227aff41d1d3d4fd22e8396f115e9310b54b93a8b9265e931539524f30e3ed9)))
(k 0x2748c852bacb3285966c86caf48732cdb2cc4868e7d9faa73fd7f071dc23e83a9c9d3c4fb5ca224385ea04875f96e48498a0e8fc4449d6a83bf566f9))))⟩,
⟨(b 136
(b 115
(b 92
(b 161
(k 0x2d412cfe33a76418f66fcdc6344d2309dbecc65ad3c23c7b278ce37d57484a7aef2d4c4a7cecc619c7f11c2f4ec9653d392b4fb4853b036a856a1b4fe2b92f0d29d6c53c3323eb67ba6a91a762bb232522bb5123e8298d6d3509cd3e1b3b31a6e418aebdd234ec971f)
(b 112
(k 0x1d227a76630574185e2389e7e8a7131ec3a50a3c877214a53f9d64b88546531535254f49731cda4b085368ea749beab)
(k 0x53d52ab17ca52eea7952559a28f903435233dd1f4ee2a988a79530d48c937e93c5083389e231dc470bcc6608663d95604f5092e632f85053b8aa12a12fcd12753947c967911f8e8b25285318cb524e9e0db0925c2fa04a7a124bc351f7d895ced134f5234b42d4a6538f63b92696d3dfad3)))
(b 140
(k 0x41952559ec511f6809b43bd2e369f40fe633e8962da943ecb9528509b4752a42b4a2a511552856a961a8ca267da0825df70d3acfda7a0215b54c352b2951941d1f848844255e5c8da0ad41bed4b31)
(k 0x6d07d538fea52e4549a22f91e5387bc94a9264b98a8424aaa92e54f7e93c09d199f47b608ea6b8fe3b86317cb9539be1ae531dc7b1d4a737cdb0a0a94ab155083f92f412955241bbc20d1530459529d2818ee4e89a9c91e6f93929cd737c7740cd1097259de9d8f62f9b315509e42126d1ecfa4d509154970f22ca94296022a8fa4c9b4e95086d1063d9a477444592647d1d4d90da3fa9552ad)))
(b 175
(b 112
(k 0x2853d2bc754d44d55d42b5cfd3a4c70a1ae9a651d414d6127e86d20cd954a2a748a726c8314c7b44a943be529a9faac929a8a12089ae8fb0934c1cdd6a940d15a0c34688fa538849c4751b47b3a53629866d5d095751f31d153a51331)
(b 117
(k 0x8768bac6725c669f68f109aea2a819a2a715bae9de9ba3668a0631a5693a8412d4256cab25d2b16da63ed5b53c6329c9e15753067a9a8eef0a7ad8b63183bd53539ef814b4ce81d3d2b49c6619c634345b23c4b4ad0e89043baea60b633bbcabada3698898ad6eb426569b)
(k 0xab7da249b4942946644a9c454d11ee4a69a021a3311ec5184a3e29d1521c8f0d7454f280a847da6253a2ad352888a429d454ed4c484a228fa8290b459aaf2028f93613d44b4d2d57477aa52145436d2d44a6df653ced46d3144ca547c1d34f1c9de630ca732043ca6c8315b96c554eb9)))
(b 167
(b 187
(k 0x8aa6d1eb92d5573054f063ad8e695847d6e7625afed307f61d4fada4641aae4dafe2730d7b92ead15d88a76a7886a9ac115a8aa4286d049756456c46b6ef)
(k 0x115222ada9e14b159da63013bc1dd6a3d95e47982338a7b4cef2b5126681999cad54c342e52d8a94252a1a5f96a5595219827ceccd36d2d2fdfa414eb2d4bf0d75c94a98cecdf1425495f0d6988326cdf25ceb10da7b1e57454b270d4c4779d9ec8091252a628ab055b2b))
(k 0x1ed5aa19d93654c044ac874c602ed3450334c295a6112d72d61a3d9da92bdc6995266868a24a9334c195866ab626fd15e16a95a3d6b1ed0ea797e55952608df141535474ee12a7a371f35dde0895c8fe539830137cd12d4bfa1254844c25015c94aa7c7da61528ddaca52255b0238ef13498371b5a27b30486a0a69a627782d8ef093348349ca960c7d5aeb))))
(b 142
(b 161
(b 199
(k 0x2acd32f51507d69bc42a5fa6ca940a75b5097a548c6b901fca6fb5697e0967f19d1f20c8b15bbb8cea998d62a397a5ca2517)
(k 0x112fb264a71d47b1a66fa1218e3298a9e1b5215764b5b1124d94ebda3612d4cdac8494e3daf72546e8e438c6113214253514744c9515a9a4e172a7cb50d4151d45426d725fc8527adc1c34edaaba8eaea12a794148d0912175cec9751d322bb2346d479290e121789bf4d465314245ca12aea628c9b33b06d69a12ae9be2bcb9296425e844a9ca9295b34151eb71f))
(k 0x4488ca84ed32cd952c748ca6e78a561424ccac19d4b377e9d66f83ecff3c66ed30d94dd7a17d7e92c1e3a809252941fed39bab52b2649b2bc3b60e6c97e6f95abd98aac2b64a9189117cab1f4a9ad93b2b55753ced3c63e7e856a6cd323cc12a41124b528be3eac4b513657a4a80952ab9590e1126897c7353cad265272a4142af9294e7f8fa5496a9b09b56952ab08956a1e0f09))
(b 130
(k 0x2b4b120e89a0256a952721c22ad97d962ef26c262b92fe0e5aa023c90edb)
(k 0x95a24d9078a9ed35599713048502f14951f45da6db0ef539d254844d12ab5e9fe136a765a4e1f71d1ec4de1aef2448744d01086bbd132507dc766e92a4e43a2680a94b9698fb294bd2e47da1a659d2a3a328fc95016dc1c779960d1959de1332b3bd9aab0a3a76eb8fa5709044b646d3c47b25d09559960574d9a23f264a92247728e44a625347ca7131949a252c1c7b66c4d5a112692a4a534562ed)))),
⟨(b 188
(b 115
(b 92
(k 0x1233ec69304774d437d412f8d22830d4649620a14164451450a9a8ee34a44b9)
(k 0x6aa44dd134fb3149d0313ec9d3f92e374a737d0a0f4972149d408da0eafb16c7b144972946d37c9d0ee37a2a5b8bec5488e4505ba7d8878fcdf08b6190a5bc458a4e88b0ca71a447519c1d53acd539a4b906ac44fb538ea222a8b555d244cd6e85ba14750650f6285c8fe7d8f4444b6911d4c33162a1232d0f51903d4fe228ab35be59))
(b 119
(k 0x39e2f113e4a745429e229f314244b925d4e739be3f98a39c45dce6e98b110c588beeaa4b172219be4f9f6448fe628bcc1d034454111148b1424596891038aae54e7b9bc448863f9f61968917d4125d4e0ee39a7c632658b0d01ce06888fe4bc554e62a941c6a7819126292e4bcc53dd3b27741868978b8a1504971a4cb0b234b16231f)
(k 0x45c7728c0fb4e92c7547d42971ba509969f3140ee32d9e228188d99683c451528d027187dcbc9738d178f834a5c9f164cd38c2c8ca34a461aa704d3ecc5224771d53e52837902f918c12c7a7519473037c54752d96416cc6895393a4b846a83492951f0595293f194755565ae4c1)))
(b 180
(b 119
(k 0x7525c5c4d2c4a74a4ad25e1642c499428ee5e5f75162a82739832d29445cb24b98a18afb294cba8a820870a9cf635049950c544fd2fb1a8212f8fd8cfb49d438b93225a8555429763428ee3493265d44979964ccece762a6edf)
(b 115
(k 0x59cb2dd3ec17920a15aa949f60ef510c7c4e9697a4e416058b2d294604d2bc9429b95a418b26045b214594bd511519393aa16e8164827f29c3d20c752b497275f6cd044e6b5d4b89d8a74b282429f69dc9d5143c7762a0697a6e2c71352cfb4dd2d4ec49e969ba6a979435b1dc0c485b1a6e509373bcfc2972d7d9423ba5eef66b7c3c8b63b8a72758226ab22c83f9e55143c87294912754315)
(k 0x44c10b2d1581650b2d32c827c9322bafb44c9b40c774559aa70cb8b93e22acd5388ac5d5d29d51334df4ba8410a41354a50b237922cd538f61bf0d47cfb1bccb142a54f85933441454cb06f979f665d447d8ee24e8b42b7d8a122772141be2b489a4cb08532d06413e52ead)))
(b 182
(k 0x14aa12e45a5f6609428ca3e6f92d16cc14655937d122cd84172fb43503264a194a3f510b95395a629865b8385724d206772dd126f982106b14bc1d52e3f93e5ba84c5304f341014d061a5c94a504e32e4a50a55061a5c9029fa4827e82b92948322ca31c6b72ee0628421eb94f92e33d05178f845e1ab7315becb)
(k 0x7da654537c2c626a2847d631343cb92dcc196d04314bb2dccb6f97244ac31d089374375625b95a08389ac4ad44cb4a1a089930529336a27d9963145ba965698a5d8b12dd1d45df751224aa92e4f8f6518aaa9ca109f62943515bb2dbf0d0992e4c1668f262a522c65a1e4893152fa882c66a8528440d63416f88bc349738cc52b4a52e59719)))),
(b 188
(b 115
(k 0x444e313b869feb09c687a3227607c353b1f03bced1234a522772927565546228687744427622698fb141d529274d26392b284c7334b2529722770d44bec166223a8f64e93e50a0e2770d4494ad7)
(k 0x7521ca524c4ecea48848902cb0a4d71d469224ce4449f43451234a52990ac50a739cc58c9f6b908f912c71c4932e4a55381a58aa727ca511f88a1a757d81d54aaaa3f1173875284a527dae25c6f1149328c509ec25ca3889d4ab1f64494e1ec911858a738e249a7d96b7))
(b 170
(b 132
(k 0x11927c338ba378ef3b1c50711f21d3b3ed5971864a3e4fca5193ec5393e7d8fb3d927518ba1a2468ca1a94a7d8ab711fbc8f62ba41164296768b9df51889c6ac91f45ca5594c556445e3e52953518ca1a1b4591d45d20d032a417676438eae343652ad)
(b 180
(k 0x1292c4a513b3d962fb2ac44d625b92e55b5c0599dca551245625b94ac512e94932145525f650965817182768b2cbec9b1672caad131dc856294aad)
(k 0x9331565224d70da5c9129d95662a1f291f6618276a194b8c94b5414b1532156ad4756321d1324cd744d8447d424989f4a4aeac4f94b5f6558475f6b91ecd72a4a52ac1cd29475f64990a26d56c54c83bab49f2c4ab048a155ac52942c63e83895c7d2d4ed618eaaafb35d1351)))
(b 194
(b 180
(k 0x15197952b728c9d35c9344c44daa9482ca14770ef13629c6669234c55b3bd2f18a3dced137dac4102e724d865b55501e9dd32298d22c9d5314345d629416baac09134e042620897ca49362531544546dafb44cb2ad)
(k 0x39ab6532f3e4b9224e70b994a3f1911326652224e745d1f8c9af613ecfd083de5f635ab12aca747c2b626878f6992dd032e4717c89f2c4b72ac569ae9488225c4129cab2ddf6690fb539ae6288fa147556a261a8ed04117055597e96565475f68c9af311fa42856bf65e04cc6dfac545c0ea992c58a4bc651d558bcab50f2c56d246b6c1d553e503475f751))
(b 134
(k 0x1577dab53546d131e469504276ab62926988d31940d1f2821fd414c49f5693a55c351d21a538611a4a1165f63a825a7581544a8aad131c45962986145349263f8ef1f54430a8fa1b5d544b2fb5d55b11)
(k 0x44485224225322caac8b9f2075528a459356225c912fb15d4655acb035cb33154a068f9962a2cb1652947e328e85b956e724cb10b7948c2fb132d705da092654b2c9d0b250a822e8a22f962284fb2ac996a9c652ab62262d150d)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x80060010200000004000000000000000000000000, 0x40000000000000000000000000100042038ca508520000000000000000000000000000) ∧
ClosedState 279 (0x80004060010200000000000000000000000000000000, 0x40000000000000000000000000000802028ca188420000000000000000000000000000)) ∧
(ClosedState 279 (0x6060000200000000000000000000000000000000, 0x40000000000000000000000000000802028da188420000000000000000000000000000) ∧
ClosedState 279 (0x80060100200000004000000000000000000000000, 0x40000000000000000000000000000042038db108520000000000000000000000000000))) ∧
((ClosedState 279 (0x4060010200000000000000000000000000000000, 0x40000000000000000000000000800882028ca188420000000000000000000000000000) ∧
ClosedState 279 (0x80061000200000004000000000000000000000000, 0x40000000000000000000000000000042028da108430000000000000000000000000000)) ∧
(ClosedState 279 (0x80004060000600000000000000000000000000000000, 0x40000000000000000000000000000822028da188420000000000000000000000000000) ∧
ClosedState 279 (0x260000280000800000000000000000000000000, 0x40000000000000000000000000800000028ca108420084000000000000000000000000)))) ∧
(((ClosedState 279 (0x80260000200000000000000000000000000000000, 0x40000000000000000000000000000000028da18a4a0084000000000000000000000000) ∧
ClosedState 279 (0x260000280004000000000000000000000000000, 0x40000000000000000000000000000000028ca108420884000000000000000000000000)) ∧
(ClosedState 279 (0x80260010200000000000000000000000000000000, 0x40000000000000000000000000000000028ca18a4a0084000000000000000000000000) ∧
ClosedState 279 (0x84060001200000000000000000000000000000000, 0x40000000000000000000000000000002028da108420000000000000000000000000000))) ∧
((ClosedState 279 (0x80061000204000080000000000000000000000000, 0x4000000000000000000000000000004202aca108420004000000000000000000000000) ∧
ClosedState 279 (0x80000000260000200000080000000000000000000000000, 0x40000000000000000000000008000800028ca908420004000000000000000000000000)) ∧
(ClosedState 279 (0x80060100200100004000000000000000000000000, 0x40000000000000000000000000000042038db108420000000000000000000000000000) ∧
(ClosedState 279 (0xc060010200000000000000000000000000000000, 0x40000000000000000000000000800802028ca188420000000000000000000000000000) ∧
ClosedState 279 (0x260000a02000000000000000000000000000000, 0x40000000000000000000000000000000028ca1884a0084000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 102
(b 180
(b 127
(b 110
(k 0x134550c48501d4522b3b90a4198441144932ac0df55978159dc731bc4f11f027d8a62c7455452d076238ee3d8a755b396d0835547e32690aa854d2cb0758aa3a3e527474fba8996029be8a28e9a68a12cab1d4392149352cfb44e5a71)
(k 0x93718ee8a9f641abccb214530d38f8de2ea1aad0693a8ee9d9de538be48829669969047738c1f2693b9c6d30a734c851525ac43ae5a93a3612cd314c79337028aa42588692c63265821a6c4f94c7313c52e5e939c68da2a83a1e1ce6faa92ce2ab))
(b 134
(k 0x1a63e9f24ca70e24983faa4538f8f68aaec1a53e499a63d8de388eaad0ea75921308ca208a21294e14a2a7d87b4347543d1d4ac9f3c9515143b8778f9f61d71f37d1755475191276f9d6a5a3aae93e549f70d1d4d2b1)
(b 155
(k 0x1ec932a439d02ab32cfb43423ea724c864b50a10b2d32d15559362ab2d4849347df686aec6f12d3792686a2a50ab44854e91a7693a565694766ca722df68c956b1)
(k 0x38a7cbb32ca93ecdd3acc1034aa4cb4f8fe43ab43e537487023ed2d03cdf45521242ebb3a3245ac4509528a8549a48532d152855a90834b7cfb3e5212a5155886b39cfb29d1b558532ac1a552ad3048a9f66f952b146ca722eba97069388f65492e284a7554fb0cbaa9272147d0d2a5760534b95275d8c4132d15569632b4974ad193055532d5717))))
(b 188
(b 115
(k 0xc9214972ac465127ca3e4f085328da408d218a7cfd3141f2a134e46464f9314d341c9f308cd2144f40c27a8ee3349192140526186a3aa39a512a710db599a42bac7c912b9)
(k 0xf92190e811d49f3ec0d2774f8de419023ab14932440a6831d5424f9220c6a727c8525ce23d85392c8547c4b9470d1ecd224d0d2448165aec0b69f1f2279a451389a62849134c6926c773dabc0eeaebe5ba448932048973a527da3e8a996b9))
(b 140
(k 0x89a83231554f8f257a461ceab48e5afd3851f37c1a6aa025d1cd35554a3e60862a4cc15c8ba1c76747ca925c75568894a43e62655b151f37d0338d6319)
(b 132
(k 0x972268250c340c593c36a250a06719bf1938427d72328f25095a54862bdd235acb953ca7c363252585055c0d765692e5d040a7cad25d7255976e109fb1a1f0da09bf15)
(b 92
(k 0x694bcb5612aa8eac2156b1384a98aca4df25a55962429823052d12e42a5aa98685cbecb143421a9f54b045d022aa52eab8ad04268d242982868aa9bd566f8cd544ab214e314d6faa286982304ab8ad056319)
(b 84
(k 0x1191464649758c54cd3e51d0534b93e538e2629824552d51cdf55886e04fd4751904f5093e3092f151154bb7d634104b90ac55594e518f66083de2aa3d04fd4751913c8788229a328aa5d6351)
(k 0x152c547ce1097c09ba7dc35293f4f92c621f2351cfb7ca5270a3a559fa2ac44dba8f92ef93f4fb38cb425e3a5d95a96b7c96896a5d2341dfa3ee3a8fa2e6fa06334fb25ca7214c109f6092e58aa412e536fa5aab8688bab4dd47c2adbecd23eaa9f2c540e3351)))))))
(b 88
(b 188
(b 114
(k 0xfb3142cef931565a3871d1d6573881be55d2235543df661434354e37ca5aae9c283a2e1cef995888b9eaa439fa868aaa1a39879ef291475051788b7c27ca7a38f60ee7162a2ed708b9651a4c872d5afa9594f4ac593edc27ba1b15)
(k 0x53a34cd10a469f24b8ea86a849130c1d4d7608e7454398aad72254a3b93242821a5c449c65da2efb24c114521e91ac529586037d1d829fa5683c443151a529af152830d12b889cee165aac43652669be4ba2a3091262861314df21a7c9be592242ec97224c5119d44748a869f23d61883a8eb98f695bed1f52ac4948a3a7ca73edf2be9ce449968e85393e2c94b7d52427d96b2a9252a362ab9))
(b 180
(b 152
(k 0xb3ac4cb055a8576971315594e959531701e9ed624d93e4193253820a14775799627ce743c39d5246d54bb43556c5)
(b 182
(k 0x7192ea12a4c3314b12945d8cb2349f388a9cbdceab0ab579960ad171eca538ccb2d83dabcab3044dc97b6a8262a62bbb3862abc8d304a91ec0be8db6a5aa0aece347142839ce6194a5498239d310e7b3d0d37559970f1594996265838e44cb5ed564d9832b)
(k 0x15d294d71c50f5f4e74747d9968e94a87a841d5527d94a18b4739cfb576f2558e74acb129cc5b29476bb4c1d529718f64b9176b9ba104b138c772ceab1c45326c9f29c1c68e6ba52b39568ea1e7daa58b2d)))
(b 182
(b 132
(k 0xa3b8c971ee538fb4fa56b937cc5304a543c1c6bb4c68eb1a6a8e92e95a1eab)
(b 196
(k 0x12f5f50708fb0c972c49f525f71d5ad3504b63b937dafa9798289acf474342a5265593e44982f71355c98ab592eac91f7d8fb608c337c97565570f)
(k 0x62972739132916d57a3a87a5a7e82e55e96ca4df335322ba96962acb232944d843849f5c8c355a1aac82d9d47b19cc937c9f3f4e7206649428f9bf0f3c861bed593dc6148c20e7f27e267d9570f04f96c462bb61b3942c08e20c5228f7671c69252d1d3341)))
(k 0x96b4c699be9490743e5a5cd043c99a968fb1f63c956448e2df2e4c129682a290f28596acac31d176668df4a42a5f694d04cb87ab27bc347da8a94b0235d0d698226f261b2286aaafb39e5afd))))
(b 74
(b 186
(b 132
(k 0x5d2224b90a2fa9c831fc7b24d0d1fe90ae490a229da3e2c9172edbe0bae345c8d47d0d50adc37932869264694a5c8554d2df295114352ea907138d4727a2ebe94a0a1cfdbeacb14892940ef3b5cd8a64a076b51ce622b491bd0d4b8aaa62e315b2ca950d24e22ab)
(b 188
(k 0x3a9dc9f0fb889326f8fe6e9ce62adc890a57d9be37cc529489ac926738e7454df8886f94aac375866f8696290a4994e16467225294544b20c860da993bac437d863a9121ce7552a447da2a538ee4b94ab9)
(b 180
(k 0x1429689a73de42edaa7395625cc333499284ab10758a95f7510719c54e2c9264c85dbed421cee3334935587524c53aad592c4a152c544b9525b956df)
(k 0x969e4449ce5c98a66a5a159a9a8f1f2aca91597dd24c98a855a24992a5bf312842e65a14ab92ac932c4450fb5c96255a643057261ab2892a62a1623c95638b0ca12dd59225bf4128294887b9cab434f9609ba6f86fbfd03454b9978df4c4a5224b9436b212e53a848930499294379265093252aac7ca3e86a623a9264894aa9052bfc752266254ae430e622a7314ba76918975c8f95550da0ac5f751))))
(b 179
(b 115
(k 0x12d454df5846b9f67e8528f7238aa566fd0496a3e3aa8e8687dbfdae6fa2b3119269a62159c8d44d3605fe6f8975661a44ca44edf66ba3e27e2ab0a8e6f8a0b0cfb3f5237cc84565be71a523d9aa4b94a4854148c856b80feef52a7cf92ad3b1edf711)
(k 0x4b53efb09f53c54cb1fa948253577eb147fcc5f67ca2a889313f51527c4993e3dc458212e8ab150d44596a928521088a9d0e1bf5547d0d3ecd74f91118d154c5290c53d93e7cd6526af22a6fa76a2834cb68265856676c539cdf454cb9884b4550d2949335ccb246422d6c5564973065214e43a35070a990ea56087ee73e52b22a9327e22ab))
(b 165
(k 0x98bf48fa46449bea399623ec532cb9949fa8bbfc35e62949970d098c7ce14358a81a527c9fa6fc84264fd37ec2ac91216279a88ab24cc537d1f226821ad2f24d59224c19888fadc7f314ab2bcb92448990849aa559304bb21cb92959715)
(b 180
(k 0x58d21295514c4c119a52d6457956242e325d6e1565952b9c49eaa2c497334a5ae9c296b7424d5e3da2e4b9fe96b7c2a2b16aa2e5ba425582cd54d3565754557d52b5c2ed2e7f8e354a824c4975594acb)
(b 182
(k 0x1613f4896455919281a93514b51f061d3f237d891a955951d292bcab818acbee3e7ec84df1c2bea2e0549637d7da8f2f8f9926fa5b31)
(k 0x5041668a94a3626283bed1b96bf51f32d0337c509f2c5aee9d9a696af289ac26f9233ed474ed2932ceb37c5f65e246974ece34a5f6a38c565c7e62ff059284b72aeba20759579c26597252a3e294b94ec2e63ee724c5456252a464bb1452b2cd71657cca5fe2cafb374d74ed2d3e5fb21))))))
(b 81
(b 186
(b 110
(k 0x1fc1d54a5924c41134df4a4b92454118aa089a126cd6fa523ec75434dd37c6b30460a4ea26922a94915899be504e74a4df55852c552918a751ac9337df6990692ad8a469825292630515464ab434aaa6286beea222b13214933042e76b629263dbee8289086b16a2b494aaa873dacdf5150f434629268692e52d46321bd151c51acb)
(b 111
(k 0x151258eac329471075888de86a6252912fb24c2a32d61b9c242f940d872901ecc4cd96992818ba4994a25ccd0797d9322ca94a124e23150893148d13b299bc38a4cbb619114cb7c54c83719926fa069d91508d219f68caaadf27d491d45d4358acb)
(k 0x315971540c258e2909223ab8ca8a0627d1f8a92e6591547d2171a843aaa29087fc647540d4132c12e8264a5b153e48ac854e0eafb1345924c8ac845062a81a42cb4fae43884454afb134f26ea5214afb375292c9126f8d248440e429da82fb14e49c5447d2edf508df21c591bc931a447d0e4ba8286871974f646a841c5be9b8be3da424ba7d96b7)))
(b 214
(b 179
(k 0x4fa4ce74a48932c1a489628b26b93222294a6291a76c529df60b27fa4694a1ac565aa48728462a52509ce6b8a97d84c9dce30e642af1196f9ae7d9f2958a538c897393e6580faa4591c4348d62cab299224974fc4b91a531758aab)
(k 0x81c852937c71a27194c51b45c12f54b14b78da5a739c622f31485f6fd32c2e6326f84caa4b938cdf988a3b14fb5448935e420a98fcc438d525bc64df65bfc126e335cdf579966093e4d94a24ce737ccb2a24bd3f7fa5ac5548b1a42c52851738ca55bc442a290bf58a659be1faa9484ab37c2a6629097655b2cd77fa06f7))
(b 179
(b 242
(k 0x29c933e4455f665a7c3f5294658a60a2210da8b1596224691649949aa4a101662a9388ac26ba267c8f924d1523642af0a8cb53532e1a9488fd04cb8a9a67c871a4c9727d0d47cc545e3213ea147cc113e71a4e22ad04dd4a95c462a909f27ea327d99628297225ae94a1a257113e52d4ec226824ca4294a330d24227f6388a774362881ab4a91a49b46c89252e319d26ab)
(b 32
(k 0x8ca9cf932d1508d6593e5384fb2c8d0fd2e9f8933249760aa5212843150d4f8a0c348d3e529499aeaf0c58a8633e4df3fcfd4c54e1a5132852e565313f51132cff28465a23154fa32ad131739ae4494a7da5265a1a2b286a648d1d4a51742661a38cbaad4fc97628aca648a9c6ad4a4cb1a48919d26ab)
(k 0xfd445213e4cb2828aa2290a331f1f255a2a0a8d358a1545552073294555e50896c45153f48d56a4c2262a7fa2290996d71518ca8260912699fa7d9fe50a42a5)))
(b 165
(k 0x127298dbf447e370d32c31637194c4df12f8c9be98846526c535d31434ad9488c9765796e56ea53558456cc63eff0aba88ea9484358ab72ad96449bf210b216e55a4d214494229e8d384d713ea51431f65951564891325588a38d045495656cc4fd093579425c94b210ad2e51f4f94252889164712b556cb0981555a4c943414ad29164157034ac9f49c8449a8243a9e4f94a62b2f1b15)
(b 242
(k 0x4b5fa949f29350cd747c529fa5d97257a868fc8414b034a6429aa2e7ec542de5e559ce65a429d9f2548acabce3284a92dc2b53e6296e559c76322e559c650db4f949838d4315384f92a63e25aa912162add0326cab6b8699570348450adaac95a90c554b11)
(b 32
(b 256
(k 0x444ff37d2932c88a4265c54444ea455113fd1a3fd1138d21455c25052154511315f2932427e9f64862aa52267d9414455a61a424851544493579965094a6087eb15413e51155862c85413f4f93fd6ed71598aa3288854b149727c88ab4c132ca52e4bbaddff1f)
(k 0x121044cc5fa6ba272d47d5d08fc85794c6ba2df3196c44a5262a8a426591f4c4a8a631135d4745efa529fb151214fa86222a92bcad4992e5596e658a8aa4b76b94a0b2a932cc12ec990b2ab06d46ab662ff))
(k 0x2dc8aa22a0a5a908e4899fa8b8df8c9962be421c2ff159bccb52188846a24151d5212bce18aa4c1c329284af2b5fe1637fb84af88a82908a8c45413ed217cc7c88a827e9428aa423155e65911504fd4856ed70ff88a326096e508b7909f6222e12848932e2aa5)))))))
(b 127
(k 0x2b40972149ceeb12e4a52bd0f098d8d274752165a7cbb1f25293e30c1f2e47f48c5513d5221e7f3f55e3ca4c9705493e258cf153fe8e869fa878a91a4771e515225219aa3a096388d26f8ce77224796182b4d72743d2eab)
(k 0x1ecfe2fac481a3eb7206ab0ab44a7c7953c5061a949fa7f80f5329303d44aac91184978aab55510f548d386a2e8188fb55177f9412651f4c62ad710f4b9265195257824d1f8bc54ff5b8a0c548925d620d6cd1fcac9128ba4d3125d56df11f5d8fe5295a29451dfe24e938a8beb92ed1f4fa1a3fd314550d47c9f1038a9fe8ba3e42a1a935b84655a7fd1d56cb)))))),
(b 103
(b 107
(b 120
(k 0xef52c5463a246913d449ca9089faba295152131e02395212fd2d1362b1318e5288adf5415351d32a5aed09d8aa468596e5695272a02115908fd4b050f2859b25fa4234b6c505123fa0a7f9b66396e56922408f212c0a6824882a6f2047942d2acb)
(b 106
(k 0x454c25ba463995258bb41c66a6c96e54a0a5896c8596e54a6a58b6c1b2b13c8b6568923f9165f85bc04bf39a840b74f3bc9b5b8ef4153156a142373548d0b768a1cc52382885add4221cef4145b9128528642b5)
(k 0x1b691214b52c42156286a851304b4292aad0db46afc809b6568a12b59698a43090858092a348f2659222155a244715fc5c0ce5f2d86e2590e4d9de5481a646a3a7485414913951531c3c90aa15882690b13364a14255a0fe769b62d8ce509de4f2447921d7e3b45b0aa7789225a84cb2dcc721c855aa2418ca116c852556214f4493a4f2456a44d5acd)))
(b 115
(b 137
(k 0x12a5690b2513a50c24a90da3c9da1e5564ea0a6d8369150a5aa944a956528908f3674954242b345050a769b6849420db351a4334de33906ab48cedb69fe9086da74ed4d44d242a12d40a76b378ad2fa42418ceab14892a629aa5b4f0d952c844d2855d3fd2224f41485595f5014c4fd36e0a89)
(b 117
(k 0x2fa7556909de42a2409e759ea2a3294a5690a334ad0233a95a55c3d250ccff4849aa4285bbd12a1)
(k 0x112ab2b50525d351fca10a1216ca4ea0a0cdafc4d4f48c29f3581a7ea5e0cc92465090a829575b2b96d4142f24408e9e89896558c98290689a385092b131354a99a42a8282c9cbb2acff010b79299a3f8ca5c8909f53a5489aaa28ea5a90a4ecd09190956b693577c94118cd484ef32450992ab90a5f3185f3d893bbd514fc9520b2129d3d130b)))
(b 131
(k 0x51c20b3d454db5ca74a52acb71d42246f3b5055c96e529563ac2c45d523d92e92a12a0a0a5d82f28e44a350b0e2a93fc6d36c103812450b0da5572cb02434730a14a92556e4151d5dd3742c2ded73549c84a322de4292d1c5ba4282c8d7255b9c22e7b36d212152a1842ca143f2254ad1)
(b 99
(k 0x8985ab5011d4cb274832a405fa1897476584499e16778754c52712c30a943bedf4373890a14651f48932c0bf43428ce3aa856ab7)
(b 179
(k 0x1472fd1539c4d54332dd673ab44385b4d97e26a42769963e91e09e892accd29542b5)
(k 0xaba6a7ea4a80885c849565844a55a21454870250a94b90a4cb5aadcab2ecbf12542cb92956e5d956284ab5a99a738a12e4cb2fc50996b50895695266aac5c94a44856a448922e52a14be2e48921536b72bcfc12b3155a0a42a12659365d844a1aa107b4a9222fa128bb2c45e8686ab45095a42842d7d23738e69082582c3768a956e20a8508297c7d194895295ab72ac8f5a97e87))))))
(b 73
(b 115
(b 117
(k 0xc92149d0595293aa725cad13342a12a914a538de288ca4198e6195a4895215a832a50a4ba24494d62c8973352572840906a53fc6525c9d24485808419548525d4f1d4a727512a1)
(b 137
(k 0x89549924f2b4a5284489214a8ea668f20b23c96c895295a1e4912254254cd42e52d4193a54942242b921d2538d22a7880a1e07230a8a44b99694a508ce12b2744d520b6a52a4a764b642a54a4aa824e8f280a425084aa25014852285)
(b 177
(k 0x1d6e54a99a59ab448a7471a5a418ce7596ea7059a769ea9324269229689e619524b9d63aca932418eb9909fb2d34863cd4752a5422b3334f4ef4fd27324cd123251de90cb43be9e2599a2f8a964d450a89)
(k 0x299128352ceb0da2daba6c942a8a1ea938c5093a448a09355f50d3f0896d943531b261a432f242829da50a2681d1d4e4bc5412a4f5dd921e92e42a4624b7954c4f6cea5a9e6dc8ce317989a5691d1e062a438e4295a4b4752c529474cc4f113a3a9c3d1fd4254cd456e6aa79c69084eaec4ba3a15d701))))
(b 107
(b 106
(k 0x1b2a9454b52dc2256a2667354854ab42b42cb320e26344892ccb79096c22a595c9122a5669081250ed122ca7a24a910191c0d6aed22a1c96e59a02db0c3758492ccb719e06909220675bd3c731c56aa1)
(b 120
(k 0x31ccb36c38d96909b6275153e841c4d5b430cb96854c149509581a5a82b2c65b6d7640d2d36d2141408acb90a0a9120d8e6f1b68a817512859bc83638f254bb45052196a3a54854cf4ca28290b2d2a113053b444a2b2163832cfa32c84fd424792cdb681)
(b 112
(k 0x44bad0338d2d0a94aa0a3a98eae89a6f10975a0654a5a719b34318e54895718ea2b9b241cc47294265a630d)
(k 0x1d6cb639860eb43b1d424b88954adc2a52e66922639864e90e0876396ced08c4d2043aa8512b50cd40cfa719b610544ad49738ca16393a54949224c917ccd38c3fc0c32d4f4499ab546acc75a0622e952cc812347f2069d4ccb52f93d669224184894315192db2dd2e54947525574cca94b4eb0eba992d3ae8699b2dc6bb))))
(b 119
(k 0x254e71ac8902ca150e76ad47f04ab250365a1673a8cd130c3f90e42a5e234754ba0aad0ed439c686a5e4845d3450b090c2d0b0d7592e5aa84a1a6212e39b2c694bcad2152a5d846c75012d4e72b4bb49d0d42d6622f3111796a5ecb2b5dea9127599de979a221c7f51ced3452f81a9210b013452f53cef485d612e358ea3c91285b9d0105b3da42d1648508a0acc5917d0a972421667d1850a7fa1d6aa5)
(k 0xa55aa1d0f073aa50b599964e9864385093ae72cc970a1819d64e90e5992ecb5d84c55250a5d033ad5a68b8c10cbb4c5474a91276a1a059479854a1da8f22ca528cbb548ea434a52144168e4146b2252e4ab9c1025921d468691a38c892346b2a52ecb59827a5c6d3345f1f48321cb924445533418b6116b316521224414b244a0dda12193a1c5d20c8942a956ac9))))
(b 93
(b 115
(k 0x2255285135211524489a44cb32a55a90cccdb09a5397e5692a1135ca9cb6113356dc54294959aa426da0a027b6c4d44b250391853a1d1348d27428855a92f0112a52a96938da599523d92e324a92b5012d4a79996e274c92dca792842a75c614f4f24a4e9daa89352738c71a4aa79d65f8416469d255926929e54ac28ea6a26753a8a5a4b64a33a15130b)
(b 107
(k 0x1528d38c5f224b916a449521b7215043f4151d5ca041f891b6d725483e9a5123aafc2fa9e918b6429425a854c5c852b45f1747f17e6720496a51d61748556cb739cad2f96a0f2852fcdb2849d2b54a87)
(k 0x4fd6a2f97e569a29b23c671ec5482b90ecb2249d152e74356668986136cb56b8c999ce0659ed7ea92043093a80a95724387b2663790ecb1ac528506a6854ba0a76b9d6610e4ea5c892a4b926c2ccde1669717c57051448826f42866a55ab242d4a32a4de3a92e56834592399dea928cad25cf608d5a8fe859ce4aacca1344910cb9890a37ab50eb7)))
(b 88
(b 115
(b 172
(k 0x12aeb48ca90ea4e952ae9b64f26a85294970a09d542548ca142ab21d6709396cabb2cad4ab506dcf5254de4655a268aa8a42850a958921416aa144d4a54d766a26b1348e8f03)
(b 137
(k 0x13afd4b436506339523a8a127a0a4ac4d285255a90b410411654a4a8f266913311924e841992a52549d4b5352194202dad506a525464a74a11483aa949d828752752321)
(k 0x6b55b24a92842fdb66c942a090682a5ea730c970c929e42549665f882bf431cd250a8e55a0b213b5130b01572b99a966213d50c9c654549d29e428188aa84a72a5ca5f876a9ca50554789e3f84f09433294bea112b418762f8a7c3d219ea162b32b0ed3199aad12b5)))
(b 107
(b 121
(k 0x4857284a6691b6c9b28ea49d6e32a44b68e82a8290a267585cb2d3326b15334eb1159ab8ca927d9c2d4be559c6495d64b86d97cab2fceb2a428aeb65a2ae31d86497edb26ca919680a668ab8c9f530db454cd2f8a3a2b2144ced36ca94057255832ad4c920cab36d2f3f17e54996262eb80a8e639422e475244a12aca98ac5c197415c9fa8e95622a50d04e571a4666a1215d89cd5234960303)
(b 91
(k 0x196eb40c1a8ea6d8fabf0a58193a4489e5f996b5)
(b 79
(k 0x36d03224a94bc7925a549d62699281a5e1f46509e68aa4c727b037684952b21475034550525a90a4ac7275964fc48ace27c852345d032cdb6242db2953d13c52a7abcc0c834b626b90899789a3a83a9124f45c5f55877cb50d1959627f0b48d47405174c52f6dafc2a4d6659a2b39121da0609b5c9536754c08aa91947544aac9eb5)
(k 0x103398d65f3bd130a15f96a8290a77a264f1535a90a8baac2f966254a320d3d5c90a4b82fd4d6a3f0b3d0d375bd0b57c9e97889cd51d818b917d2f1fd0b9f83f36d052152f08587a62aba9848d727f13c851ccab25e2e4b))))
(b 111
(k 0x12d2fce508a85a74bb1d41d57e448f65292e42c041c67536d76449364886d5984d5473590ebb4a92ecb12a4493125a8943a42d10a9529122f9664b93607632a5d7681a1e43ad496a1e97a7a4a94a6486dafd2d3244cd7f7b2549e0975a9c6a113ac9254296b547a4e548b5124756489c2de975a9c65f89d64a1e3ba9898afd2f21c972462e25f153f527424a50bfa0c7459c9606e7)
(k 0x43ad4a32849d2a4d102070159a6cfe7383f996b34793a4b873a3c7391e3397e4ba84b32a576e30242d127a8c8f5c9ce4b813c86b92a4851d4658d654a74975d90e04b4ba24096892152ecb134a91ad6604190f534addaa52a49d0a6529524d93a8510a4db2d6ac9))))
(b 98
(b 115
(b 137
(k 0x4d45f48aaca31ed2f04b488ea3d9fc134ab9a855a246921c676c942192489bc6742cfc558ab21662348ab2168224a9119c7590a032b08964952a0a0250a424f135aca2642a5e91880a868303)
(k 0x15996aa2892a5612cc3ad0a2dcc44f2846c9ca508f24ea420a3c0e32a0aacdb48513151564184eb252d09d64a924d29e679f8225932144ca92788ab95511d64ec86570b09aa244ea426d93d9229690a263b09ac4ece9293c89a42a590b2b75889cd5412ac4acbab6d1cdb8192f01))
(b 79
(b 111
(k 0xe713fa3b2d334550b10c75344a71d627a2e81a1c9709890d9635871164915390e4baec449ce80a9471898b6519488ea0ed174c4752cccb96871a15d639c874050d38e06ad)
(k 0x8f202909725682a64e9721c8f28c40d46bb65b8d134bc0e77191297598d6859366894ac90d16d9924495a978a919d0314696952e3136c93448765adc2a61610b8ca5a98ab626404896d88b9725d8d2913acc99086745c4b4caa0ae4eb20696ab513324a936487234719922e4e345dd6918b4c25414752d81aed96a7))
(b 91
(k 0x3ad4e38d664d89686b2d1540d0b294e734432dd681ab4c30a18095a14b2b689ce0ad7589c9165adc112c319d4a488a0b450b19ccb2461a133acbad2d24662ab)
(k 0x38d5a5b94e5d2a4c9096ab52e2a54e818e63399241848ab5564b2065b92ea513a529d60cb479cec91fc9b42d666195a142e31d4892b52f1d64d88e548a94b89b33b2cd110d688ea80966529cec95b9ec28e65aace798a868691e4e80bf412e93aa364873ab5150432ea1a73896cb4049d4b8fe32d430b275434196e3336864792e55a426922a40d154c4b738c91659754ebb))))
(b 115
(b 117
(k 0xd12c8faa5274ad02da3c852caa45682ea74cd2b47555a24bf0209d451276420a74112d128183aa3d7e2e83a9fc912248f194853fe02a1)
(k 0x224bf2a50d25c2849e485666692e3b46925ca9146851925497eab0bf27a85130b40c428eb40c855097228c2fcea6da84175428531d1215927a066dcf4913ac753353a5292f0116650a562793a5292e4896e0d333404891ac7f075448f6a15488cd1d231fd2545606ad2422af214fd224289e08399a25528082252127a74a5214a9648464d351085afa46a79fb010a19195642d0606d1))
(b 131
(k 0x27eb573a142350acb42d0122408939d6ab31d51aab2e49126c8685f8ec21ab32fc753db2d1e489366896a44aa4a306f5990e558ea28eab48d1d5f8ba196b32acb5869b69d10a30a0205b30a46e73452b478852cd2e419464d9560b2419666f10a81a1d6aa5)
(b 111
(k 0x1fead2448530c67196a92942146f80996549424493a68986266859a2274397652bac28e7f379a28a94a5d9961668743d2f73c0c1319facd1a5d8ea529ce2b42e68d599366f15ca54ba568784ad1e892dc9d244ad2950eb527e4483daa53a1353aa85966194f0a19aa4e90b8d1d19cc3295ce438892856abf)
(k 0xb332cb52ec13c9d59946528d126d5a5fa1c4d8a52fc5f8de65aa49b4795a06f56aa52e404e732cad43875274eb2a4872b4975db8c5d95a5287b3bd572ed524386895a2ec9b65a16779ec56a1dd626c9709fa964295a0a9792e872856a2ecad2952f16697a1e06b7)))))))))⟩,
⟨(b 131
(b 124
(b 103
(k 0xdd20e20edb24c8f0de47c4c7b6ea948a891abc93294cb80a4e8e891a3a292445d4660e779fe7eae41198ab6cf223290c3c14d0fb58a52a4f647854c068f13435baf1)
(b 111
(k 0x7522a22244b6d03839de8990378a04fd30c484913b60e819de7e986789b4a5)
(k 0x23ccb24c2026d2067f4ac771bc633f52611183ccd372e5164e81b5963b913332e46336c226fd6ebc4e347aa4911e2809670f11d881cbcf155cc645a3dba2161f8bedd40c27f012e5b67ea0645bc66e1b7211132792640ab2890908fdb64862680ae60ea70839854e5d8f6418fe7e9e2404db51d233c51e618dd1fc83304bb0b3c4c8cbc5116ea3cc612f76a3d370ea498a3073c516a5)))
(b 106
(b 120
(k 0x1134ba12795055501644a6349523349828285a8983c4c6931a49ba06898a283b6cc13cc640c3412ca262a2612dab0a263092f153ca4a59bb443d073b5096d883cd5239b84f60e798988aa0edb92c8449d07309e241e464b80ee6a8f3b4a725c83254a3a6a4fa4636a829306389b05bb01)
(k 0x15e888b3151d4908c2cd40483a0a348db1950588a02bd08b77a0e3bd072047f21d5e6e93e55837ad49f5e96e54a2404b9c4c645b76b2494854c4c14161290892a4c414cd31cc48130424e4e95a4a88a4660c05fa11e894dd1351d0140c2159a8ea223c8db072dddab3))
(k 0x23c91036e0e7ea0642a0a0627d2349c9524d0380ae441e1a11b0d2e486c1d3e409da5ab2c11e9d80880c8d0d44d0540c9546811d4698e0e977692613f44e4e1971d135012f49383a5ca940acc256023c9da404a7599a2619b648890b6c8d1b646c4c1a59a499b72510753bb41129f2744fc1d9a24d134152b015c952b1)))
(b 147
(b 124
(b 168
k0
(b 172
(k 0x23d1753848a9c8341c7f5d982226894851722ee340c50c9d66c7142a7a0e3d850c9d0b1fcb129d3741dc64f92724e39a224593e7f2d54715d91c1d4a2a52144d314649b91f2308fa49668cc9de22a4a127c7b224a5304b316611f3d50a329c982449220919cdacf1205314454e3d2bc4fa4298a4707091aa4a329ece2bb374e53f516d6bd888cdcc14fec6102a7294732bd232ec9f9d9fe2edb)
(b 175
(k 0x14549d3132c242999b4e322c51446924f94a8ba622a6a794f408e6a728c465729f4466e2ece328d1729426b69484915c4da40a3a98a22a73ab6c2928cb6c4f2066a98a22818909029ea8a98b6d118b911099c5db6a594aa2bb53d2b53132d59525194588ca4288b6d3f13)
(k 0xa79bd4e519524fb6c26ab96da94b309ca42abcd5b7170a4a3d728b891a4f4f55ca527c53831a9d1e4f9831786bbc4dda78c96693a3a6195a8680e6a1b6b6cef435135262298bc423c9f1bd276da2e3c62614e52db5492e51744e329c99703))))
(b 112
(b 132
(b 116
(k 0x93c0c832a4c12ec40cc6a3084aa51145adc2162e81886126954c48549d3b718a2668da7f0957190a871054c529a490a7f8a4ca65a92889ca6061c71744d03227072dc255c663c9e2297)
(k 0x3794d074a906973048727c45e1a6382f9b4ff5b9166693e1270652f5527d0d4a917445272447727d0f0904de2e669dd4607788b050e4a84a9231749d4921d2e0919bc2442ceb175bbbc869224184152e910e38ba129ba4b1120d2abb))
(b 121
k0
(b 116
(k 0x24a93414496071311344a52ed0cd93a7619b315a9e28b889c9e0692c0424e5ad253b45c91a569da2683a2e93a458e14795a9692b1e07091031e4be448a250a0a1fcb1a58630f54b144c13b50584883a2d4752c52d6783c9d434b84964e76a5cf117d174b45568ea5a5e96c0d374148940c44a9)
(k 0x16249c052f4c485020d9b01818871fd390be229d9da9883f3b453a960d2951dd2f113349f4897254c4c44d717eaa28296e44cc72f66214b6722cb708182c5e2254bbc4e62648a0aa58871e4a54053e17343c06065a817e270322e93a0683aae5aa1cef1f4829da60a2e3ba768192a898af80a44257054a8915b8fa43a0e93a6e49c591fd3750c458f09060cc61241cc1093a5c8b418b23ba862254a32c3))))
(b 130
(b 116
(b 173
(k 0x44c45d2589af2b6893d969252c446d8bb9bd1329d3b2dc879494a58888a0e9350cb11b64f010a3ca54195a229da4a5264e83a2f09)
(b 180
(k 0x9b09525014a52529441d2e52a1278857613138ba4a8112329a260972968adb2254b4260e5ba6e294970b2b1212a49be4e8b1138ba96528de1792f41d1323d129b8a14cc975052514544e0f176d8ef5b967284f1425174a64e63)
(k 0x2269097292a63074150938c718cd48e4e3689529c6f9d913011b68ba62a49c697a1694a76939de878719da96a5d1755e0a92865c8d172253b1bcb12052b4a612076974ec8724c85a462e4e39da4a8b90a632c48b80a4490818d6e47c8d2b49e1224e971b4b729c8f25602b5)))
(b 120
(k 0x2f522aba172130d2545cf13bccb43c92c0cb51da48a42546929596a92a068999709109818da5a913255034ecb51b52301)
(k 0x52c240bf3b6da12b7304123496d94ab10a1c5cee9d96252a0ebb021e76af5396e20f33224af1338891280a9420ebb5395f172dc45d765796e16aa780857a9d130948884abcbb36c7522a3ba44b722418db65898684883a5d095dc4542ed02ee23014a91e77a0641892a457a449da409820754aa447d24cbd117489c68385162e93c452ebb40d42cb)))
(b 106
(k 0x93c0d622269f57a22479825b97701083a5e229d91e609765896e8096aed107a8925849e29ca825aae4a930c24e064ec41e4e89c0d2345c18502a980a3a1e45120a92a0541164a1256225ca12b3)
(k 0x25266a049108983bb5254348d465113f4c3107a4a0666ae4ef048a22ed8399a127b3a2695c446d33449e52a0a9e84a4b0380acc7504460eed5093e4a91a2228b8daed2a68b9529fc05663aa1a444418813b50120d2e49accb902f9d5254a97a59a8c4e62e11749c450d809fe84a0ea1036d2b17809fe929da5e97283a7d96bb)))))
(b 155
(b 124
(b 146
(k 0x2b685c849fa1e8aa471926f114c5490758ca7686a9a6191914e8ccdd4f2c4ab8aa7f030919d54e85a2e15bbbded0b48d178c814955ddef691c650d4c453a923ac84262aba48ea93c4503070a52062e878102a72aed71722e98a4f112d62a9f887aacb3a7e58c9d0328e2ad029f8be48899a736950c5d4606f88a8e814655942e0f01)
(k 0xa79bbf4bb24c599270740cc10bd839e23ba06ab041c935ec04f13fca12b556cb))
(b 112
(b 132
(b 176
(k 0x43e0b31098a346d59956f1494554fe5d90e488ee8512521d2e0be6d22c59488ee3eb1c48d26a6a5263a0aa2903928632d45a8ba7f20cbb24aab0b55b98e82a1eaa54d0f49d2b4ed172a49114991c166295)
(k 0x4460e94a543e888c1cff0db013c52b3140c49cf188a5224e88d552b40d495352931e027f85b646cac1443a0e80b1c85575110a9b4bc44461eff98acc4052a78a4ea4a529688bc95294b60615351622954b4cd49ca1839febb))
(k 0x7eb0d0941c88a0e8ba029da12ab41424ab349d4941d1941497a0b317e82956b274147540e02cd03aaadfa8690e78922284ab51576a8849e22fd41d0d61a0a28aaaa4a42c44a54a4f12230d415661828749c75495192949348d0d05955a463490a8bc1d0f0a518c950b2752a6da246952ed2d4be92adc1662d9))
(b 106
(k 0x1075ac9c41e229db6ca9474c730d0934418c912a6324ee027e96a81ae5311038b9525a830cc5251c491a8622126b57e97284acc4ee6259a06113194442a4c23a957314aa4a24319494415525acc5032629ba4a91a1a61c4502222b34dc22552754ec5e9665aa1c8f45884a0a87cc44856e2431d4c60eb52429e9fa98a1292cec5b8f234a1b031074c5664796e20e974dd272dd7a61c44c6d9)
(b 130
(k 0x40d765e8f24091248a525bb6cb51016db2c2454e5d90e6096e5895e5ac25310cb41e9285a4a8ba6287a1a8190740c6f4c61242c21d074bad52b4ed170de43a7e8396f0380accc3)
(b 121
(k 0x1274949297a83a4e999065496e2768740d1741d9b0130c20eb5809b6b94c50d24422f0380a6282a1a495034844092a12b29819524696a5bc05b6b31172a6329296686834acc9d1d4bd2a488a6254a060e0695ec64b327f0d81b642d60e0b74aa7e8d2aa11d5097b114c4912cd028b927073c64a254ab0a2a04a188c1d211312ad2a83b1e9fc9c4a93a59a76488254eb1140d461033b50c5e02cb)
(k 0x88a05252e42acea1131161a4a4e9425cb64cd1494a9029299a48952818a9a4e45c44914fd2b2530333602b3))))))
(b 175
(b 115
(b 144
(b 103
(k 0x52943270d27690aef424912acdb1312b4cd4854a5cc4cbf)
(b 93
(k 0xef0b32a69e14988acca593a121dab32fca52b5257794430d124b95a112a952922929d42ef3354a9e5c97e47898a7b7743c4d59a7f1316687)
(k 0x9516641903494945f10f41a1cab29e55840aa54a9299a75075349b6529664897e106b32a62643841b34a9408753bc8744d2b3f2224895a5f8275666d2fcada48a52ce4a1b65f9b429d413692ec315a40a95253a9560a96d95a6d29511096c655a2a6628aa429512d97a6259cfcbf898ec444ad4a99a59a264e9425c8b35fa4a4f)))
(k 0x1355ca23134244f27cab04d6cf274b459cfd0617693c05313b4ef224c321d6a25ea1424ed0bb49e03134760611250c4d27484ef2e42060276a06bb4fb34bf099c96224cca52a45095296a249f7698625a91293014150329531494225024894a50850c064b1159a324048091948c4f3b5474bd5944cda2268945923335f8918a2bf09f44e925fc852542572db))
(b 107
(b 146
(b 124
(k 0x4645a814352336422e9e99a263793e86a2422c5a88a426ca02a55244d6326ca5e91813d023f24c6f2949f90ae422eeda78a7c5489135bdc645a9191d4cc90c8d31a4a1a2673548d2d515314742a37376a33173a85a4deed525314662645e026d)
(k 0x1b288a044452eb342490ae4c32a424aa12462236a4244836af496a0688acc8976a1210241c85035cb1c80a6290a124fa3213f21465235c8bd2cd214c5b22045160297a6aa127c4cd315eb64508964391654ace22a5))
(k 0xb904066a8ea5f032a48348d215ca94891d48d204872bc768a531d1189a0a97a62232894c52f4b497c4586ad27cab13e6895a12148acd1213780a5f1330c9ac254147606cd2fc1d4695e99a5ca065995203acb55d4d5daef524bb1664b8be66cc50d494ab5691d11776a92ef4c4ab045bbd12989d57e22525444205524597e4f9a25b9d52140c445de81a1d0908ebb55290897bbe228491d8198d4ad9))
(b 134
k0
(b 111
(k 0xb7c95b2814baf4438652850323c6d10140a1a952dd2ecb2a4222a16d8989d416a22818a0c0cea4396a816ca94b310f4a9960ea95284b3224b70938e2414a96ecb4b90e24a43c0d1753d31425a2ad0db87a5e3da2e15333d3d173694abf024e9788a422c8d2d93b4895e8974c4953455a5785095a976597e9f)
(k 0x509765299c9f2b418f4f599b26d926494db529164f852a4a3aa868bb64cb5248b778598ead9075a189640cda40d434fcc6234754f8cecb5da5c4e97a3aa06489660a2d7e2290a84b54c4ed6398657888a4261b64b3528ed08b88a5a31b2d3f40c9f3455a87)))))
(b 179
(b 115
(k 0x109224b926280a125ca7d2d40c2249f1dd2777b7cb323a439da92a122ae8f27cad2ac8749c59c95de5f9864244c60a78d5d211e32d37cbf89b643bced5494281986207255c8811450d31d41484d9415315981d6428cbc57e282a395681a84a915b888da9f91691accb512378956bf27e02db)
(k 0x103255313b5094049f21a3c9daa896688a62254774c596ad137779da8c95a224cb89a2a61a1aa7a6280827d467f4cd1d0a3c64d9789da754353126e95a6299c05b6bf))
(b 91
(k 0x202a163c449f0535e966182b33b4532ed035691ed90a192d423a926559da21b2d50c5315f59982778a6a1c4557568a1c04ed4f9becb)
(k 0x4e942bb234445b276a06a5059d0d2e53ab4509da5c95a9f37c5d85db1c912ad3136cee6194a1ecc736c9f23cc14b94e750ef31c50aec9327cab30cdb3b94a3b54f370b35d95a68856c0d966dc94849560f663acd3b27cab0a34b93e29a7647aed965384b9771127c8d274a7294af3b4b32a5b701))))))),
(b 172
(b 121
(b 106
(b 111
(k 0x106313d453194a940c205063fa7c409263f840bc4a9244d7270a13c9220d679244e220c932b414ce27f29c92a5629a0601679939526b248159aca71fc434087f32c4446e9615388a57454853f719ea8185914c3d1ac5f0710ba7ca19385f1fd3f3eca79d95273)
(k 0x11138b1439a7cad065398fe41d641d52e0e6934fa846292e8fa06489273f85e9226929c7f24d3f210b11fe6a539fa0fc650534f9fc811eca39182dafd24902790d60f98a4f8ca9115a388ca409fe2205383a7c5f29c0f98ae31ece609f38c8d6540cf947c48df281c94e724efd10756d6b93a3e91a7e98c452efb))
(b 166
(k 0x7d9d4ab0a771a429393e7da0424d8a559f6a92c4a111b0771cd3f2347d4749a0a9387110d2326d1929ca11d64229b314dd472049dc854949c4f8a240cd5f6b9222a4a323ed599292549d0548d268d87da353b49cf5416621f69738c873163e088d7676e34d4d548c55a0a2469da0a3d535f7253c562ad)
(b 196
(k 0x93ac49f11f5890a62a760da692e53e4bd2c9103ba7ca75c97a1a55f212768f9c69fa2283888a7d1f93c1448d7245c0eab94fc8e9225dbe2a2aec8d054a51738e3e0975ed2d6338d178884fd34c54447b1fc51e4ab19dbec13e715e93237c7d8ee83204f549d5a4443d1946d25d22ab)
(b 206
(k 0x55a3214771c449f499a43ee228c9111247593a42b1071464fb284d21f6b1314734947f56c7c166321e906669555493e3a94281)
(b 96
(k 0x23efb27cab2b47510556c341ed275692e558fe6a8cab1093bee6aa4a1a8285a55afb2ae4a2e64281)
(k 0x92c9cc51fc222ad46902ab24f0507d964a94155a508ab1648340db52102e6768d58883409320ad58c9cfb38cc58fd64555c6509aa8282c4ab669524fd2cbd4164e41d2b47c8d91f2c5f686cec4155a4f9be5e8ad334df2a55727b6a423348897a539f68f9ba4b92cad3144655a5796447d5a8317abca3e58a7eb269))))))
(b 166
(b 112
(b 174
(k 0xe387a8b31574167b4cedf687aa2a3c9519097b497aa8a4a25d99ae972c4a6327)
(k 0x1253c4574a57d95711534a2a96262537d98287888d75753052593a063d0e6ac85764b5904952c454d13583ad6719cdf64398212425c9240c450355a3491a9aa48aebed2747d259abd4496baa8a9a2071f5151b38c46cee0fe9f25e06718ab25aca9249cf1354a54d4e388a842569ddad4a91a6e9394b40c7724d273064a4ed45565254dcf7535c719))
(b 115
(k 0x3ed8a914652313a40887a8505485aa93ae4873c41a642559322c8ca6081e9ea9abecc12ad270fb4866a91982888ea654889aa4f214449748c311a4c1409272ba88a3e95a9a3abeca73c449cea2f85a64afb43c9ac9cfe53c8d42a5)
(k 0x1ea73972509266e90e5391117a4b9f66b51c733c47f29c9355952a511ba59fa95835d45227aa32938712444ee3695a0a9aa4a7aa32878fd2764eab5e84da7cfb2344d2750529c775c89ab7d053f45adf691464a5236939be8caad52c5)))
(b 141
(b 112
(k 0x55c444ee4698a4a83a56f547c98a8a9aa96c7a6e86ae692852a7e761454bb8c9f3063efb0834c54388a3e498eb0f0d658a6a4992e25cb18f8b12946f3a847d2f0521437aacc14888fd149316d496b26930436956910da55a953f271569aa52939294354d4d5f61bc9f24c55ac6b303)
(k 0x1571125d2b20c8d1ec932649b2751f27c242914fae4235425c8ea4084459aa1524fd204d2274b92052215983c453b3051f4842acfe53a7d4ab1))
(b 111
(b 196
(k 0x16511aca5633a94e74a4a904946ab2df18a2924fd642243db4a9311529be810a6aa4d2439025880f623690d63f912653d54a910a4a52195650f6056537d064a549604a512559594df2053e1130f45cf53c5d62d6850a240cd5594146fa5d221076715469294174622c8aa7318186a4a6694a7faba492041d9024da36a58811cdc656c49298f622ad)
(b 106
(k 0xfd2a4e76508ba7d2ea3d24c4ab33b40ceb145ac8f27ebc42b462508f27e9525cd2b39cad48a073508928a32398d6524971ad3539ce20767f5083f8ec6b1952239cc51fc2487a6b408811645514c6b2441ce962b24535a329a8f55b11)
(k 0x224bd25cf12a49308d66a8a222fd37cd21a5228c902b106faa519515592a91126adf3f529464d212cbd2049b48b142e92637ceb4654943545102868b2a296b576db112a9454a50d415190de49a1a9f348492056712529ac43032588a529ac3522ad)))
(k 0x3c4bd2e427d5a5ea429325c126a922c67628fe4b81fe2239a7ce3222718d297568204ad1ecd4fd4ed251fa971227e92e16d0232c4562fb09f36a225c83c5111d9d47d9ac4321c1ac7a2b2f1444e324873a44ca40d3b5ad111d9fd6249a84489166e9264392e5e9ce26b372f4974f8e6c1)))))
(b 102
(b 112
(b 166
(k 0x24a8fa267faa37914d40e5a93a5ea3a36839ff493dcdf43c3c62695a3e50982559ee7d99987a0e28f5d7f81bb2747f334d3856d4b54782d042bb47525c2509e2a28176935d7a9c62a2e1524ada8e97a4e95d750fa0c444bd2e5054738d0f7397226cb125d2b6e8b125c8706f3ab8ceb8f89b47c4d1ccab2158b19)
(k 0x5b63278a0a590be2d98218b4329a7c91034b144fa39f62d8be3f90e4990629af535ce1488df10270a7c830e12fa962ac449155c4c4968e20c9f245fe7d84fd056382a1e5242ae4a4fd8d0f20e2211f4fd8c832ae32ef1134ae5278a3e7d8899234740cf1929ee879293860ad5))
(k 0x38aac7d204a92e494a229095e55a441198f9f6735c956f91de5e9723e8549c31920c9f114932445d559aa0ba7129cfd24422349414d2062498de698c872a908fc1682a4a4a90a32b97cb148702da692059b1977844e46917095607b48b143d64aa4a5a90a32b937ca125cf17cac42c5227eab22a92e40926539423e90e60893c44df28481559f2d7))
(b 165
(b 127
(k 0x4dbe4a514a13e772949b7c986b92329388cbf5f26aa1e1fb513553182aa44c60a26c8524eb3c15f252ab41cd4a11f53bfc1dd5a54c665e86854cc4e3098aa4f9a89fb2782898a9ce349e42bb12d4ad4b5bce38c9294860e21a98cb62e0eb56cc4fd37c2a4ada89e26f8e2f98d87cb0d214a451e326f922aca533187854b854937c04928d45526fc64ad1fa6f97a56a8ef93c64eab)
(k 0x90a94ab14af14a44f956102ab3f47f5e90e13eb94c5196f88caf4a913154ca486a328bc7cdf53aec7e893a951743556829e254b5c47dfe11f5dc64f193a1a14182c7d075451743daa4a45da5a559d7053fcdf3c66228f053fcdf524f143459cbd71c648ca1a49cf14d61e050d5d673f9cc9f49c498fd05f2ad))
(b 179
(b 112
(b 88
(k 0x12735d0d44d051f68895696912299c61f6ab47e0b3126250a26a3a7660ab31928e82ab224b6d889f66f9e227cab3c4612149766682f9)
(b 60
(k 0x12755a0b253c4ff088a95562a926aca3f1916b6a9bebaacabcad289a9a8c94aa0c342a94a6a836ac49f9392e0e648c14a5549c6222b11dc5549ce30fc889be9755cc49d85ae4f054eca9989e249531545272a6221dd0d14ca52ad0338e82f9)
(k 0x10544541105a09c654a5af91f229b2738e0a449ff312228681dd3e7194f41445f207eab27c9741453aa53538e62134640a586d062682a8aa8ab294a227191138d45545032a5054b5f38d)))
(b 115
(k 0x3c54b250a588b5d050a12a5de4894a789870d0c36f9ce8f8e72254a86a53191e23b9be819c654542489f60eec537cf13ed722451954be4295e214b35445214a5256b9aa14b2115193a26fd5052986861ca491294b998862a947f24c9139cfb0559ac7f565e273a841a5e2a0952df7c99415719629f286921434294c39aa23197387cdbdf60ab8cb0d0d3e5be2ad13434d512748e42ac9567dbe5e281)
(k 0x24e4eb93eca9304222bd40912a092250aac651865e92e54887234a12649f244a52a4126df6194a4f92298a5265052b064e3b91254a0556d704fbe4a55c91232931445054a4fd2051908c9252609ea727c7714c7f398f641c4d5211229c64e33c4d7029b5cd24cb7d29053529c67c8ee2530d4c4435131924552491fa7cab292a1a4ca6248a526526286a3222277194892628caa4e3b5a0556c5)))
(b 193
(b 88
(b 106
(k 0x737da6c1d4912d8f26283d64a88a32ad314e69f07da7cad2d886628d644ac40bead5097a1037cc95213f5f662a5c3d4d7a3a428c9fa2226b40cad515313f48978849cd7113f4836285d55d5964f11484f13f545739173f44d5eaac9fa8bc9481c85f6ab)
(b 111
(k 0xfd6b98ac3464444e24f98a789fa7383f54944447276b8c58caf4122fb7a9e21417dc94e33c5f239e3246455175788f55d24622ad)
(k 0x1f2fb485195653113e34a3248aa4c130c992848725cd72f418b134d90e4b87da5c7d4c57609f88c4c8725d2224c8724a248f648913245054649b5c90a439aa9f38c47e5e82a4a73935415f6977cab41f725354555c90e12556c4d31488789bf113ed316186a92e5ca42dd172e703d186ba4bbecdf1417dab288bc5f2206739be3bb0cad31632b1)))
(b 74
(k 0x11158b0c99045923135895654b5ce10a95d93255986222c3265625783c562c36bcc45d925564614c541445624d9fa292913c4df54932f91513f58a6ea22494c55451f0b97a9f2509fafb39cea5651229325305752e43f5565cc85313fde241d1344410e26fd122939f690942ab2a5aea5)
(b 112
(b 166
(k 0x4b527494c4ff12782a0e7fd04375eab2aea7fc4412f7da6d8a939d6718a0c4d11558a0c0cfb3fca144d3e134641f72581a0ea8a3e8d9beaca0a2951f8c92546ce388e342ae067f9be988ff49e22828929c6e73151f8c8772eaa5b327da7cc521ca938c89a2282d755147e8249)
(k 0xa588c9d3b514ff4149126c8fa0e8898271b543794a239766e80a8ba9b07e98a32a54f90e3b9af131ae93a22a281264f113d5195281ec449f41d193d5053ee62ab))
(k 0x5ac75629cef91260fd4dc4c899267da0af962aa4067469c5866baac87304af2848c89e3b90e4b898bec773751f4f956bb2067893e738bb499828f90e359126e9ae3eca1224d7558f54647124483a26b922441c7644a3235aad8aa5))))
(b 184
(k 0x9f44d56ad335032a4b90819cd132ad2f5696296be44b50358b0c49d568194290a3e6094e0ceab5ea94bea5a4b5ce11162b8cf940d5a40dbe38cad29c7520c9b27ca540d7abb)
(b 180
(k 0x1fcab167789ce2443d92ac49b35c3c5f2a927ce103cc94715d9c26b838b1471aed56bd2841f2fb594359f6f1314a7225620b6d73c53740d56292fb3c4c55d85d9e45b39c0f939c964355b857aa51135e4d79a852ab35d5b4910f535a4a5aa2896bc56d29535989593d52d49cdf25c61154aca0abc9c2a49ea915164a5049aa5ea495d92a6e98bece1125bcad2f526aa0889da69292c9df2ad)
(k 0x13b41df73109f6a9e217a9165461685412acf137e26acc950309f92962708f1819ae83c852d0fb92a82988bd909ae25f494d43c53b589ce5597a709ae50c860615af55043c692aea8b355642d2b12ade25e9c25093653c8626f9089a452d56a8a15af9a09763bcf9908315225eae4ab2a45f522b69ab96ab66305))))))))⟩⟩,
⟨⟨(b 155
(b 157
(b 173
(b 111
(k 0x1bcbf51cc321c569668a97e5290e7e9866d09aafe2a92966439868124a1272b465294956e8a84a68f015698695)
(k 0x2ec9d30ca52b4c90bf6d84ad3759bf5150e65292a9690aad32487499867f1433f8db5053b2b4fd30c92a2b2f9b849cdca136c6f2ec8731c8513b7ea2b3d8ba9c45d76aca4a8e9faa790e979371b69dafd2f2962a8f1015292a53847d9c4b50c874740fe8531a95421526f659374a459e56bbc2c8547450d9717119bb8c68ea9e6492d4a54f324bb4ad1d26b7))
(b 172
(k 0x2ae5293ae70b4553309584a7e9ea4e095468cb314cc9ec9ee71743c51d3f85a2a7e86da3cbb9b6a72eca126253531a3aae2ebf26a55abea3852add272ae169bb2451ece51a7e4590e5384a9bd254852b22d6e17ea32cc852b49a90aab938c728485294ab36c5595a42a6a51d352956e750db98a6a9ea2a56aa436d4e4795650afe2f3b)
(k 0x47926a9295094842fd524aaacb30ad2dd2742527230b329c9520c4f22ca321eae13d59a4e4e3053d4b56e3b8296a296a5cbf55c2c4bd5a3052129493489669e92d12469224b32944c66693cf55209eaae66a91b23798691a9d7f170ad96a626190e599355f92d485471673c9665fd251d16724d6e0f76724d565fcae16262a91bc9721c8f324499529dacc47afc484cb9d9929e92696ade46ff)))
(b 172
(b 121
(k 0x94a8ea90a755a8e9bcec970855baee9aa86498fd056da6525b9fa1270d46d2b5911565cd66e0959dda5774ac29e865f9566dc553f28e8f030935490e9d96e568bf2b49d0a9478a3a8d92930db5497e6592290a9e6e2a4cb274ad10a4a93a48a425f972a725e8717)
(k 0x1fcc940c81adcbf14a5fa2e4092eab0fd8d8a72dc910a3a5ae65ba6ac9214ad8ba4e07f86b06ad3f57d4d5155045ba6b1715a5baee949023ba374781864d9c872b4b702b52ea92fcab8b96f731525b8ff254bf0955496ec921e2e55d9485a8e8aad67ea6e9ac0e569326a26aa951d2b095a568e5bb26162b30b53d5f54d4b4a53f50c7f4dc57e6f35094ab5159ba6a9f855da47f36c852de57478192eb1))
(b 132
k0
(b 178
(k 0x40dcaad2fcb34ccc904f5b80a9a89125990f03acad72945d5a5f82ae068aab55b4cc9d2cc9ea5ea6a2e93a9f0b95a4cd104dd5b299180ff3754ab49d2fcab3242cf6599b45ee4ac246e556cdd3f59cacc54c32ae061572b12b72d5cbf206a4a3292a6696d9d215de1693ac41caad284c32ac9d2ce5209bd652650ab4bf275217ba3a93a2ebb)
(b 115
(k 0xacab4d1454c92fd2742454864ccd2750d2b294c78a94749d3768bdc28f43b49fa9fa56918ab4dc1b64f4993a55839527674ad1e2b0329627a7e103a3d65212fd0f4fe5627b03103a3aad215dcbfa785590a4f0a324c837b8ee42d1cd925ecf0b)
(k 0x48a7698a5a81ab440d295c9fe4f4ff5494a4ea127b9a2246ff45d2d1fe8ac0d5a5f854bf4bf1528197e50c55334a4ab3fc9d344164ff4890a6392a969472ae06ad95a4c286065f849a526d90aa1c0d4e8ba127f93a3fcf73943968e8ac0d5abb))))))
(b 131
(b 157
(b 191
(k 0x95424cd0875a9525b9662cc9d50cdb2a4ab4a845a4cdb2d50b16aab52c04126b54e96627b3354849c8cab4a84856a59a4d132acbf3354afd)
(b 179
(k 0x2468f049a551e5f8fea751c8725c4391eb512e47902539264aa06b303f4a8ae9b90548c953bd1ea9095959123d90abdaa681aac5f848e02793bd728190e5490a9f)
(b 195
(k 0x23c11efd448a53fd0540d0b5c90a66a9c8725c9d14f85a8e8a9fe8191eb514a918a5a95fa3c90e8e92a7f93781acc2fe262cc8937a621157ea3cb525d1942dde24d314aaa4113037e94a988eeab)
(k 0x26a9897d4a4ff4a90a4d5de9f81fd355494a2e53f6b4ecab7ec4c0955391e4fae66a4296655a8e50c952cd6f03022d4eb92acce428425533551cab609670b16612aa94990643893484db2156e5d9012549353833a4c8f214a54581267989ae42154a65add3f23))))
(b 181
(b 183
(k 0x4ac04a525c0fe95659124e9a2a937c1fd464b82985e9710db1a8d31658892349d255beb30a380aac14afd5c97e0aafd4c5665590b304b48c2918dab92140d3632aaccab51a4c859565294e2247942cfd5f9be77854a1644a8c953f47f8f2529fa3294d4ac04ef5c9a29f1661d49550c9d1ecb305faa4953f93a2e747185264ba1aa380840d4e950fa4e8ea429034aa8d96bb)
(b 199
(k 0x4aa9c9faac7722c246b3809a277a7e3b88b17c77518fd559ec404a5454fd29d035c81dd7ea33f5524293a1468b17503599569325681a7e3b83bc047f4fd46bb262518498da3eae4a91d509294cd9a8fe458fd24d15345b26f93a28c22e16ef42845c2c47ace9f9170134646b11012a4cb848f24059a0c315345214c41e66b015287f29cfd42c951468a9fa91a4c0ee95809fe4547f48c775190b77d1d729f)
(b 191
(k 0x5c96665a8d310a3ac92e9892a85a7e2e53f1d4a93345ad72954c66a27a49acc45ac4a92ec2e67a4a94a9f91c05031265c9625294f0a2c154aa7dad33336022cc52a7ab12ac9785854ac5a2fd)
(k 0x13c7b56d2324d570fd99a7e82a46ab9fc11e49ae602a794e8184acd4ff415092a48ac0d63471673d814b35b3c0562ab0adc04ae6f861e022c936b92acb155cdf3f8b592eb955cab4984eac4a915d278feb93048553848d73014a4a94c4a3414a7a0652a0b1537cefa3a7c126a9b38b924ca5478be538cb29aa737c9d1479f91681accde1de4ad5d3548c212ff3cd1d621dcb3274a51eccb1fa9555cbcbb))))
(b 121
(k 0x2d492923159919b73780a7e428950955ca1a36cdd965ac0d053b4ef08aae49376842acc3dd2a6c97e48c35374959695a324dc39a46296936c69e4ba3d2b0499b44f5493e13aa929d2b6b1b63b92aa5a1aa31524384e9d4ff36cb329d465b873484cb36d47244774ad0e0317)
(b 115
(b 179
(k 0x51c9f0113551e0298a4b6140c2d61a859be4993a81891af64f2a4a54fcab49d3740e033d12a4989e9388093d0318cdf24d1e112b52749524d574f28e5494a4290126ea3c552740c55cbe55a24df4ac641570b81aae2aea92756a6fcac86a529aa8e275be428449274f4dd2b216169182a49dada869593d2324c911e475296029f)
(k 0x4de32a72d53f08f464ab275a26fa5612b3fa949d5a891a74b5214a593bdd0125276880a54cd48cb593a2a1478ca4b352150d049cadb69e94ea390a97c8e6f0308b92a4e51d0949cb74fe564fa6655d0d09354adc44891c353d2960327a788ebb525089848892fcb340495a7852bb64b3523286a5f23059a94a9768ee4e89d4992ad908cd3c76c95123c9ca84a166f0b))
(b 103
(b 199
(k 0x42ca2529dea91035194e7ea16439de1e47f2749352afc4a83da54a58b90a4891229557859be77adc3b6069499640cff4f4fd574b7295271947f92a32c5e0240414aed4993a3fa8c2b55c53859deb9)
(k 0x76c555212349a7a93a42b929505809bf0f344809260934a8f215c057245501539be688a503da5602d1214893b4b937d6f173bc49956202c124cd18ba4e819ee32c4ecfe1e4958ba7e93a07013dc3cc2d72438cb2a48915cdf40cf742d6f2b))
(b 193
(k 0x2de5eb5274214894ba4e4e91e4aaccc12fc918ce93a5e5a9568a84aacc3f0a55b9725497e84cbcc149e16454b309580a5e93a16abaa4970a9478beb510140aae1e12f010950bcee3f91e919fea91faab20254adc870a5a548b8096e85ace2e93)
(k 0x54aa63b2ccab02fcc2775192a4e94e529661faa929cb70b7348aea3275165590b0b16e7e85fa8cb3214b72aca57683ba8c951ec6d2ac0da8f1ecc1549567329453966528da3b93a54986031711e19ca91238ca8cfd1a5729793a4f5233f495599562329550c4052a52966a34bd6f03)))))))
(b 179
(b 115
(b 152
(b 98
(k 0x2b3032820fe93a165ea7a165050990a0610a9aa9e8933557194ac97127a3a5698a824ba420abb3cdd2109fb3a434f40d2b9ac0440e527fa3a19abec05253bd093fe6b13)
(b 103
(k 0x1427f1d49d09aa84fe5a92eef4c4bf2442333525c655090a7913a4482fa9cf742d0542ab4a3)
(k 0x8f2ad3528d2b077d3d429720654a142071356c531ed2b509669888ea25524f30c42e56227354bcd51aaa93dd0b29ccdb39de47ab6a7880c54ef5350b93844a864297d4f40ca904b8fe892a67e81c4d27a398c9ba120ff3753d126a81e98f351f4ad4345d1949d15ab527e449de85508d51acef30cad14f558d69887f7789ec65869595a895484293b3751d4d2d53130c3aab59a77)))
(b 173
(k 0x7ea24a995a95872da6272948c948559274f3363291a4b0b1472950d72aa292a825f84f8fe8cd9d1314f8cd1c51e2737119a7a1a92a82ab44c5426f0b3f52724d15ac8939572b5a84aa2b4f334ff294c72153f9a844eea55cd537a385f13d93acf4f36cd551e4701)
(b 194
(k 0x3f456a26a79fa8ca6e7fca54707d5c95a5495b4654f27cef44ad42b5525393a5c92a3f4db3b489c149544c54999df0b)
(k 0x1d69e86c54b912591a6a5cc0417d2647824e465f4f9de438ee5594f0a53fcf52731c2f9562790e4985095b674fcfe6d2e417d7721ccd3f8a193972a798c609125095a428fa9fad850a7d63153272e487a1ad4436b695844c350524425e2684aa442626489b654a9c2132b27d6786a9e5cad65224a5f2a413c9f4651295d3cd549e1757))))
(b 157
(k 0x80afd5721c5fa2a43a5661a046fa54ad0a7c057e6195a439dc2d4856095a9f12622abf2b4958b93e43a4a2b49552a9f03)
(k 0x2043b0df4a94e0dc81254a75493cad04ac65868a95b030ad1fc959d8999de5a406060eec12248f5a85a9b495405154cd2d49cac0ee9d9da8e968ad1dcc36f8df0ed2b2fc568db0349c4c30602859be4a8ad92ca542d47569262df0142ccb15a3fad4932a49595852afc4292aa39263d8ea52ab6269f)))
(b 157
(b 173
(k 0xa1cfd053b55f59c2168682a1c829da0ba7a5c824efe5f51956a7)
(b 172
(k 0x4ba55432b4b929c18c9f4b90a2b8c158d4ea9091a793e51952a18a553cec24e7a449225995a46853ddaa1a84c12b58e21c9124c9f2b4a72a4ab42890a852adf)
(k 0x4a51948429e7b6f843a7eaeed28629d65549b6ab90e26a59986ed255be90a77094b427d4a5c92a5696612ec1224692cc932ac9554bf496a3212edf95a8e9da62aba8613ba1aae91dfd4e0a58ca87574752d4ee7e06d50b7d2d2aca716196a129ca62abaa4b92969f05)))
(b 103
(k 0x32cdf143808ee9ba7f470ae4390d9592f0b06e399014b88e659b290a162ba4cc580da42a566a308e7013b84052a2fd0d2ed10858088092c8b2145b60976ab880a4489304a5124a910d4045690912529b282a14254563cae686a7)
(k 0xa580cec2154246922619364a95adf4b46f952a7a028186195656b7d0e0d2c1254a34b51b23651a5f035394f4bc8732cb340495054d452e4a84aa850edf95a4c4aa2a2a53f21c9780848a07291530132d4ebb)))))),
(b 115
(b 106
(b 167
(b 172
(k 0x2a2889ce8fc75771518ea3e2bad391be413fb5b34a93d63a3fcd35ad455a4f57ccec2d6fd4f952a2a822a5ce6384ae0f3520e7ec8e922d751505f234d6713ea9952468f7513e54514524952e731e228f8359c7113157764c1a47b1b93ea39576b5067727)
(k 0xa8c9cc3114841a642515413fd514d57988932d713b49e22598b28d2891d6430d09dc45357a87f9d682599e226b0f444612cd3749ca1416a2acbe40f35d889ea544f5484919dea2a269dc449f30893c4d1d789116b888d4486a4ed311169c84f53ad247aa1e82a426ba2686a221213cb34d33e4a93d4693a9e331))
(b 111
(k 0x358de894c54939cf94342a626f11fe27e6f4862282a1ed7086c9cfe54893c44a9359fe449ea90833c449120c863a96a14398c1c13e25d6d433f98a348ea0ce34d6d435ac9c2d5062d8be224d63acad9b01)
(k 0xcd484f513b5ca8a66c04b335c19aa9809ce7a9ae2a51f39e261278cb9c3cbc4a723ed719211f5c9fcb54ee4e48c06425b2242259a5994e739ae314e72227fb5c832d65e7886f08945b14f127e2639c893154923ef10de2ab8d516224f8ead713e8e99219ab54ec611ac7593c06426919a7384864ed3789216b96741c5f4ec3d45391a7cc92dc2196a738d6293230922a8f23096a648be20b34f93fc9e02a1)))
(b 116
(b 166
(k 0x13a34d9cb739c49dbe2822e9651f4eaa23091a9712673a1e4eae47ea1a46a62f11276f882268f54b51d4a5514c47d95642a63270f63f90ab72e80fd1642c9cab1bcb724cf54c89dbfd134450f31a949e26fc9cf520cd2c5)
(k 0x83b14e738d5d11162aa294a0a8d3c407f6fb9d8a71a3e788419fc671ac4d1068932448592f1055b16ba89845becab93b7d1a274719062cb9cd519cc912764bc412773a5eba499f65bb7cd30d))
(b 126
(b 142
(k 0x1313d5211073fc8e16e93a5cff88a1b412649d9fe89922a893224f133f5ea49c7744d3b24c85484ab13b7fa4e87a42969a622c50ff89a1a83a1e9384ba23134bc931ad3548dea49d1113588a3e539a56918642d507ac4e5a878753fe1a1a4f5544a0bfd0d1aa89a6b2d8883ab1486a22968963a9bea398a7da1e7e9a64289)
(b 167
(k 0x19a6988a3adf38c993d48e86725d2744e2271b1cff11198854e232d4864e1d4cd9d9214ece74b50731d130d0ea23af534d315caa28887ad9d3b34d3144493a235143d8af9)
(b 152
(k 0x87bf51d25cb948493834a2697d0416626a8a5ec5889ee87b1d493fc879354b4693fd1d89a62f908188844e22774bd4b62834c3d9a7fa4319)
(k 0x895aa7693c34f93d51912786a5e113212648d464f95388949c7d1321abc9fe3d5219491148547475193fc88a1ac9ca48a4bd134843d95689c3676232ab3e53144446502468d298c861e7e812c753b9129390a48c644450ac703b8c48d7fa1e93be6a2c525a0eb2d3e63263a1e0c726cb489574ef43d45544e38895d3353f18a4498e4c8eaa0a6252e272d43e1ae7))))
(b 130
(k 0x2de22df2d4d739cfb0df669127aa0a07f25d43417c9c6872021a4775a5453e58a969de71a44448d25451126e4fc85278f9ea127869a4593e5512841fe262aa693e6224fbd5ae24469104f91642530534a3af5435450753492242a1a2cc858a28a3fa8469159348bbc7d234d427d4f3b48a8a8ec8602d5)
(b 120
(k 0x2467762be42b3237fa0a93c052123246932839fe11d50b34939020ef272246f46c84f980b24fb)
(b 134
(k 0xdf55a64f11ce439924496a629e20df8e9e299274b555c64d5047d3e93a75073491f27c996aa628e98a7d84ebecb5093a74d24cb7cc5559cf0d09fc1d2b8ea1e16d3f96a8d1747503bad53a699383fc7d4548411a429f475076a844c3d1f48ca14741a4ee44c85070694e9561dc3f2ad6a5852b485054647b3fc9d9301)
(k 0x404f124424e818091a4b9aea083c93313475e20ea411549924512ab08d5393214c1b1ad65214a747c9f1dd2324daed5)))))))
(b 127
(b 111
(b 106
(b 65
(k 0xa49a6e68c91286a6283121349128c81c60234b364eb506f3eccd236e6988a8ab7274fcff44c758c9272f44055b93a26cd434f54860f110cd128a204b273ece28982899d123aa7c24e4b80a1e89986f9)
(k 0xcab50f93792c5d10c404e2699f27a94e449cc1fc791bc963997c751f27a9c64487a9a4e3104892ea0c4052298a327a9120491fc9c41e025e99a6baa28c9124b20c753d6221c6cd5a9277c9ac4763698a96979ea44a261c72f4754751521544f58887322444a0d4b2d4959ae767c8146436509c6f1051d25ea4a76fb53d0d1d454496ad8be9d88d41c4541b364e67))
(b 166
(k 0xf269944389d4d70e68da2235e4eaea1e6903b9ce5a86aba44dea31b2d93a1e88a648da5aa59f649a1e13a5d4ec8d1a50f4d85d4348312fb3a621ea266f1ad1d939eab3)
(b 142
(k 0x19c452230714c40a7c88a4298ace879a4839fa909fe8692f2356788b0c9d29288a269da62cb)
(b 178
(k 0x1023396a46873cb4eac3404df2740999fb7d218e9220ee992045d1052198844702cd08a4c9ce4093e48b7d074864ecb1ce16a731fc931bc24a0c32c8a671751ab3)
(b 172
(k 0x1552653147449d3baa8533790649893b7d11989274c51d26c8340834c4531474712eaf4aa8de5b50219a9f2e932468a1a227139d3b8e926049bec453b11138a7624932cd48662cb)
(k 0x13ecd544df12d66996753c4e70b48a6aeb2e2290aa2788aea4f1146d214750f6fa34bd034b3455144591c6aa1be6f24d213fd1a5e86930c44586899967fa426f1129312d88a4e52d27299c7313a893b7d21111719126993e41af49b12f888ce0853b937116fb0d0319))))))
(b 116
(b 166
(k 0x23eff4c50d13223e9d41cfd474d298a1b2f43c1a52e8f8ba7a85d1a46f4dc4ca5093d162296a3aa4a621352da8c140ca99459ea24e7b3d46920c6b4bc234b83da6473174631bd6e0fc692767b2946f099294132f4dbec54696398be5b81cd6e5d4e9fa878c68fcf72754b3d53693)
(k 0x1846924d0513649a3a5d3c41f71d6f9e249a0a8d32c19d7aa3a3ea896a0cf2714cf565832dcf1147c1f9ce46a0e34ad662a51ce20c47d276fa5a9d906339ecb50df45b9d321063f24ccb0cbaea4eb50fb4d916298ce0a73f65b7d1b0d))
(b 117
(k 0x7149c04cd1f682a862ea1ac70fb398ee3e8e209b49a65315c922f932c2a2f55c8cd27cf92429da627ca224c8fdf612788bed2f35d194c412333a0c9726c7593c84f93fcd21f2ff335261a521224f507334897418d6458614341748cfe1f6411d4ada7e3ab348b3d4cf273fd96a51ae40a5e13699445211a4891dc674987abe48d1a51f204c71330d1ddf6c3)
(b 132
k0
(b 119
(k 0x1be76c72e44bdea3c9051f49b5c9224cbe41f69f244f91f848b1cd247cf9498fea50d77d8c6498774c90a0d739964911d47da5e3992e4b3483ad44712f4612247f2454ac3)
(k 0x2228cb0c6f40531204338adc44f563a6249b549f12e48844536791274b9361172788893a5d3e3f7d912067889e49f49848a9c6f24c4ed36830f55399c19d1229a7cd2a527480986499024d849a350131c2431d80b553e4e8751cc115ea930777d9361367143d269f7c8a8a3b213fcf53e42a31d4c64269883a7e027a9353d51d7cbec3e53613f0155d517aa1e71a4d4ab9))))))
(b 130
(b 119
(b 106
(k 0x1fe027aa8450b5c1a6028193e8c9eabd224b50a296e22b4a0a9da064f96a8693244aa27c8972025e9131d525eafb034a454e8f816d23011a51147d7a122694484b9a43f21d6b21)
(k 0x37ddc9710c82ad47f26a4ba1afb1968385162f5537d431be2207baac5df603dcbe2f118f9aeef0258de8fa1aa7978875083490e37a9c34ad47f1ee4222e8fbd5117db0c8081d5eaa11c4910b57a9be8f9f6694b8df252829f696bd572f9))
(b 117
(k 0xfb2952730c276a57d87e20b4711d1f987073e42254a4edc67a9f2fb25a9c12df63edf21eafb6187d87e82a964e971076199607ecb26e4e669de7ca1c1029b8e8cd4890e3e92e6582262280a4e9daa2fb3d43d50244b2d4a9f)
(b 120
(k 0x101529be61a5c4087ca02a11aa52c1494a3ea8a4252a02fb25833ca4c337cd54051f2944bd2d46d1f7abe4dea71127aa0277840bed014d9be0fb47dea6f8ee7317c9b7c8f50a19094f013e51944c791854a9f)
(k 0x489ec0de693bd361fc1fe228090e3492c1a602166226f6a8c6a744c9f10520701464379ea80a3ecb1457d837b2c5d19c7993a7e6ac452e1217dc0c0967f408d3115382d943213d48944c24489888a1808e2475eafb0aadae4e8294f8c9ea1263a80b2d3ea5))))
(b 142
(b 122
(b 106
(k 0x1e64e8293e34cc48908ba7e6295a0e46d179aa3ef53fc4d5929895616b4f3ed074c50593c0433a56109eac2ae61e481839120f2b7204893d85aadca73ecab1bd1f349ce06250c9cf522415980bee4e2de62a49249dad67da468b9a53f2115693a2690a8a1e6920e30598883a2e3f2ad021357d8df6b45d794c4d311)
(k 0x1125bc5c1a5461a5112255638942d50d26a9420a6d522467559365aa1c7b0b59df274b9923d864add27244fb8b9369f))
(k 0x24a7e427aa947f87f9eca32249964a6234adc91029643275aaac225925a8809fe889eafb529364888ba027c9fe3e62287a94f155aa5130933d54a2248709334c5cb54449707ca4cfb7a87f9a62223e6953d2b41e42a55b85b9a49910e7e9fe86896a6622891137ca427f8555f6f55454548622a555b0cd5))
(b 111
(k 0xe3011d49932c891ac6f464a10de38d4f1bd3b28e020a9bedc6a5c453b98af50d06f4657a899fa939e27ca02d310119d554c57b21)
(k 0x20293b356a20a7dad49344662869867f1bc2fa1a3481be4e5f47d030379f71198acc1c6fb25822b565a5c5e9520bebd2e4a93e5f6a70fb29a8a908fb4864e7c87dc9d313e57277a262072149c40df60677dd751725e4f013bc1b45393cc57a9f10150a32989315144457a9dc0541434b37d9774c5175547b1fd19434b325e42b7))))))⟩,
⟨(b 147
(b 103
(b 156
(k 0x84c4c2e4ad4ad3d89996a0c0c532f505484236ad89a425a90e5ea0a65a2492a4285a0a98935486862e521414ad426461095c97b3549531486269b0a55f84952a912fd622fd7a12553a4247a124497b470898c8ca9097b3542d72db)
(b 176
(k 0x2ec4d4b148d2b5060290912a12d49aa82919da8993692a42b90529cd42989da428fa48876a2719285122854b4dc893b622ad01c526a12f84a936933b572438a23e836a6ca156912cb)
(b 146
(k 0x444a52253153cb14d52529e0918ca2250a9d018b88744cbd449622881355e8fd255650b8c9850114f1152afc97292968284ba44afd51254bd26e3265947254912f49b42e42b9)
(k 0xbf3b5212f4cb4c4524bb2c54a8b84554288a9517225da928a76599a28a4f5315140f34568913355292f014b52510352a5a448bd29489a5c455a222892ec0cb374454e5ea46a55f80caa726d4aac99b0124523225254b422522acc857313))))
(b 73
(b 116
(b 180
(k 0x4bc4cad12e2f8a624a8f25e2684d2caea66ad98652e1225a91485094ce26a0a2428e8389af30317a98a5a288be448ed2949799842da64a25aed4c5792862edb24aa4a0650a1252d33335255050995852a848913541ab4910612f6922f55a80a5ecf27)
(k 0x17b21424093c3cd602989b672c9d053b40a1ac9972384a0a08744c8d4730d27908485b74749c36dca849da65c8cc3a4a44489729884bc8d174d489a628ba25daa0a4f2d09297d5d4b890b9531605254b51210f2124dc620284a144252e569c680a4e4eb51139aa9a93a8a8ba829294b44d454ad41494b6cbd2784a5b03))
(b 156
(k 0x47ae4bd2244ba064198666a225a912a524c40c8949abc4491e488e32e503424411c6911a479122848abcd52149d658ca252ab1113889461c693144296e349a07191c699a23054aab421eeb2d53344898a45231a5095650f3ad3d24ccb495c6099c6572eb444bd091c869288962916d897c25454f5014354132e06a7)
(b 112
(k 0x16750c44912d531103244978084aa5c8929c9991241a061794ea588c4c2254e5c9dac332c1c6eb499da50a264060614e932147d254693352265850b448929ccd49e2309)
(k 0x20d4b13081a1d4a3ae12213236dac44ba86bb1195e8db25d0953a2e212912f4b54495e12f4936c89aba4cd76bc88984a2ea09871150bb42054e24aeb444a3212a15da5a81b2c405425d82454ec39099676890cb5013ad038989125c488a4a4642a728d033aca5285b6294912851532c89053cdea697bac36ea280c0e12b9))))
(b 93
(b 91
(k 0x9152a8c2d4ed424cb4883f5448d1241b5ca91484691f471164815fa9cd12549b00a54ee372a4e299a2223134d868bad030a49132e12ad0a2c445f5f95a84a4e90a82719962892ea10da98a028b9da28a2244536a08a6818db2b4ed20527285055282f26d2d36c5311380c0d2e12382b953532d21719492b6b7abb113ac97c0e12b3)
(k 0xd2ad2fccb3b50930c295b671865c24ed484a25f94b53c5122216a6c2b59684c9e4a9b888a6cdb40c82c9d412fe02b31092bcc324417db661afd4e4a8ea5a844d2e4f1c47f10380a4e858ed285b69b8b57197c91109818ae90a4e8292289a2252a6e3f59a4c1b653b948fa782b63295938db0914254e892049789842c0511204913b43b5124ba1280c4d66b1))
(b 88
(b 91
(k 0xeb48429e36a4a42484e35bca74cd6a9397ee53b4cb056a94974962290a825f99649d33574e3484db72820d5b490b34495b11456132b036976a75fa2256850d2ea0c44e33b56616b590b5a99671b0ad41c9d1109b5a95f2172844cd531504eb2856f456124f0a7c65b676a222cce3224ad5749b456622ab1184c5c44d7e59a5e9ea92a0a1226b114bd3d505cb03)
(b 181
(k 0x445216dafca33949b136ad30ca12bc4ba565c9114862e66a122238f81acc167274b8be4d88353aec72a428892e539061069723c9395a12425154b5254f606b1)
(k 0x14f49c4455b094c458a4e4da56e52fc13d1753a4295aec24ea4acd2e47836d032fe9e4b5394605f92db6a72bcad0be93a6276a2284a2e81acd263f093c45665298684826cdeb32bc8f28c2ce7a44ac5ca5097e510a7a9db625c6da9d4130ccd2fc8928caf2b49b729da75)))
(b 98
(b 115
(k 0x244db11356acc7521cbb050c9d6653e26928916dc04c30eb809224496a88856c4c87406066dc242d491b394b22527246a64049121cad21248a24759588c972db24d4b0892b66aa6c4e06e5)
(k 0x14edb2f472936ad02fc9e2284a42969d6b330c2969280936399869690620d11424671bd6640c7f1d681c2483568ea932d45a888a852532d212444adc68b91281c256653882a9445d0389c44929c681b94446269794265c255a8720248942a0a429696a88884a0d11244a159849a842128575922a72e47f28c9b1d596bb))
(b 112
(k 0x126bf3b41373525e270132c3ae025f9973114e4b9264493624d1926d0d81b9429dd65a9266693606f4da4c873360709)
(k 0x2454ebd09153ac4b51225d91e2a68d40c44d1222e6120c4b2c46f1d4931f429f799aa25b71911289bb444cc2399864397672a62915396abf26c11e51b6e3284962808b54d996909121744b2243f0cb48912809bc4865a6594a44a0248925406069353ae448a0a988525726f21e4258844d724bd243791a8297e58a4602112bf2d50526c13d0e89cb5da123493ac8926c58a5f0350612b3)))))))
(b 132
(b 107
(b 73
(b 96
(k 0x1151116da125a97cd11171e852329a26d2126da268a97a56a5c4b56689084c0d4282a5a68840c85096d8db45509404cab913182a028491a5da4a50a5ae3)
(k 0xbb71a260be3692ebb38a54242e336d7681a04ef3b48912d38a22818c2262e344489c0d02b30db45e2290a66a09c6449dea11ca369c677ab408192bd5761032d48d216da021eab5415015cd65525333ad1340dcab90895c95a28ea9c952f45d311cdd659856cdd212cc898886da03694552511a5995b5181a6648443c8d0343d2f4cd6b09))
(b 91
(k 0x10920473759125fd4c7f0fe1cb25425314bd13758966d16a3697e0ba38afd12769420dab584898d4d432fca1425232b50b7193c91084bacda50a5a7689e2fe4617e23172a608587bac2b4b4bf13c25a268bc44a9ad4be212b52cc6944c932046dafced2b4da8b10248a2e8496a212914c4b5505172f4bf3682d9b4e544d129f)
(b 103
(k 0x5f2242564a80ae429eb792872c953526d7239a02db142369228b880a557240aec1b6460db2345e0290851eaa4b435319280f4be91284234be50aec899bc24244da24517569425e9122441b64b9a936279c5231ea90a044d9fc4d496919cd7313)
(b 121
(k 0x262e31bc6905ac06a64057951d4381c240e69381ae42e8de9110384972768e2598ba5f836d7e7140c496070945ced468931bc5d45d13489b42225fa99d68ba061b52119e2681)
(k 0x25adc9b0912fe4a80a4281b94495722063f2fcbd40a02db12581a2e8896b090daef1c60e28b24a5997a81a6e8110136a442fe9ea4a5a9bae5b60be45afc92bac48e0303485ca2cc911724d94f9296703446121b43b3ac8b4b5112442b5225fc5c97836c066a88a5a92c0e2693)))))
(b 103
(k 0x84ad4b9284bd2ec39936338425226726c4da7a4e0a197ebf094c52345d0b3b50e5d8555cac58a15dd1d2721d0b24d2eb7)
(k 0xb32d4be288da44a1cb943c40e1210e8124d6a5f821e0ae512e9b3447d2855a12631a5c8f09380c0c40820577494952e4595a3fad4eb12e2a65f09c630a28b4fd6a8b9d650a1d66e328c08b48d25112d536519034bd2536d263a92e424a15d8932845f2ec0cf4f59a5ca33bcc62564bc24612441ca631b56a889228b9de11775a549122d2b26c7d84ab456e12424895e51788a850eb7)))
(b 137
(b 120
(k 0x75a3d4ae3126b726d130f54869ea48d23d525123216d93680891af67598c25ea5a8a030345e1209aa9607014b48148626a710644c6d2255149d2125522968fa27848c850913cf56d96ab1)
(b 112
(k 0xc6a521d312449b3acb727c5de027a90227a068b8b4c5d3f88911088a0e6aa513c953346d205631338c12f16d064998c811b56275854606634052545c9f44c44d369bc454e719013b53544c4dd4e89c44116ebbda5681cbd0f09)
(k 0x404892dd4e899b64448127c53d154c54a08943c0c9f84a45624d97a61bb48484050953a948949d215ba265e9c6444911112549f809eaa538ccd13c2470181a2240c2562a1)))
(b 146
(b 107
(b 172
(k 0x1031064fa4a096a545cbb27c8988a84e5050c8e9288a4a8b88892e6322d669105d4594a359762450b45c40e7aaec8cdabf)
(b 182
(k 0x5254244c444b63290ae531135529724d491495174453e29f3552559087acc85654c4a49131145d02bf)
(k 0x105a4a4573214641c6320db79465223a90a59b94a12268ba4659a42f54c41226d999ea06d43cd53d51ca110e4f916a58c848a426d13c8b3d49f4c64abf0651a4611d4c65f93e266352949740c44445227598644850c45669692d11396c844fa2628eeb53cc7193b57206d1fc65513d4ed22d11119279da88c4c1b491909ea04f44cd4c327c8b8ca22875fc2d09)))
(k 0x2c4bf27d212dc499724f96e4bc2c750635b9224f9765f818c9388a8418d2e4a8ea9127cbf22250a328297e8958c0411972a22a3438915b9722ccb74b9364084649130a22a53b497080a5d6e5fa8481224339d67aae53ebd))
(b 172
(k 0xa152a1c2e51256942e3052c4cb9819c6448b972a6206d89a4aa0c0cb5524eb59a9c08389ab4952d54a1fd7636831ae5ca227032844494311214eb59ac4226ad5890e5d97a3897209aa2626b9729369f)
(k 0x16ab390ae4515135e912589deed049ae6928c92e88919225624845b2153321c9f0a7319624493e43c145c90238a4a4390b3d5a848a9c873ad1127d7ae54244b49f7684cd2725cc643ac4a726d09889c6ad)))))),
(b 181
(b 195
(b 168
(k 0x33566549023bcccd74244f5065f9b6e93d51537c2b676889be989ae7c97e9e9b73915e8896635c8116c93548b36f859c346724ced4653137d06d1)
(k 0x7499aad30d47274cb45487204166463b95e8a90e0cb472cc775d9068c95221ad11dc8156bb4db27213986cc53f3c952152598ae40ce55a33e2a61bcc6590e5f8245be5fb5d86039b2d9a6f97f0d56bfc619ae7f97a549b64396656be414b47919b632d0e98a2a6195a0daa51d481689d2f5))
(b 163
(k 0xcf214671779da7f1b0e63699a2a59eab91665c74b10549ce8667a2a4599aab9629d054bf69e9ea2a6595a3f4a56690d454a93f59e5da04888810da46bbc3fd0d9cab59608377c347c90286ce4ad224a9679fab3)
(b 187
(k 0xad4142255a8a92330d472bd31454435a2ad84a3aed28e59bc42374f399764695a1cd0223755287392b4b14761aef27e8a95a758ad58a422b6365e9e2479b70123a68a028d986439626d91e9e976f515b2c884a73232b53333cef30d629085c99ea69ccb321cad8d83d586d122d3915a599ae6d36eaef9)
(b 159
(k 0xcf42672ad30cf93d4102ad419865d90e1075f21c732ed6f037b3e72b7902af9eaad159274345430e727490280a2a424ef3e4c33d501456be67056b3e120b37795a45b3ccbb790e7aa2b1b1122cc59568ee549ae8a986439b6b1)
(k 0x2bf313bcff3d4c3081b79e2869fe36a0a9f9ea1d3053fcf53455b5721c1cd5faba62b1a9acf98f43a9e3fd86272ed3fcd1404f55686fc04ff0df80a0e7f430f2789d27f9ea1dab343972548df3b4f56185b51cdf205de8f)))))
(b 187
(b 121
(b 165
(k 0x756ccc4873e4ef554cd0713b517435b2c3)
(b 95
(k 0x590cf7da027ccc4a93d42baa9679da6ca1a789b60ba31acdf27ac8c33c631d703150435999636859c345986754a2acf51cc6ef02cb3e123c9326c8da7aa1ac3)
(k 0x51c3e68e6c9ea4e89f2330c76902869be828df809266c9ea2034721d15435053d437e02829ea7315d0c29a5918dd661911455e619f1d2b4b34550d7d9ea364652ccf52a4db1b4777ccbc4052261972659321f2808c6cf434db1b5664147936cf54250d1eb150f984b0db24947936d5b14b82a127a9b7234346dbbca3c5502670d9668b3364ad809ea6d9f2869864c51d4548151cd9153012759ee3)))
(b 161
(b 73
(k 0x12273205092342cde633c9d2bcb38495a16667464ad2747386d0cf9067bad3a40a3ab10b346833cd2332bcb330e126d856e32a937e1a7a962139afa8ecf2e5f28f11565a32999ea909f2f7)
(k 0x264811cc771b46782765984b3cd7434e6a3c6c40ac43e58635a228aae614739b5c2b6f99ca8eb9a2a8cb3c667a8da6d9028f22a658e6f7073599ea56a2a8c8a4acc7723239a04ad849b63691d27440acccf2b4f7081599ae6d99e569ce1b43))
(b 91
(k 0x162b32b4d923cdb3c539454e31660a7ac53b50da2b34e51b465da718ad1650d2c49d20519759b247c244f4ad59bd4bf1c65fafe8d8a7a37431d6a7b8d662cd6247a3208571accb118d5b011868e97e56bdc33cdf579866d9b21b7015f9a27a868b7cf556824e66cf46c6b56c6d3641b28516cca718b99275120c8b56c5b6891e590f76884eb44d9589b647871b3cdb9798d66f9)
(b 81
(b 112
(k 0xf98da2ca96793268b1621280b3cb33e5c6331a2244833449930cb2279b236903433dc224d150c566581b9f491225c67b9b263)
(k 0x474c336c8a870d25157d9d679b3d1b079c54e1679868683461280bb4fb3d4f7067689ee7ab0e9e6d9148097e6786d99f23549c218d0d3dd8719080accdb9899e202b3424d736c2a5f680b3e46112549e6cf345013d4bd3ddc2619a4165725f966318da0b28f2652f06c689164798c7521a2ca5e6c97e36a4e460af84952cf7085cc24b31b586f9))
(b 201
(k 0x13c0f26730c1f08c3627a0d5b0cc8f109a19861528f08c372cc66569ac5689e3385fdb2672b4b32242cd5ae346d2f454294d608a3c668b1621c6568cf01414b1a39f261a5e11b093e49ca6671c8d3f212c30b138d66adbf87cabd1e63)
(k 0x7c98cbb23025c6731acda2e110959ab41a32f70a969f92f91a028da86cf0cf475f67c83e51646912409c6cf599866d9ea03b7d9eac32b5b236ce346d438082948984bb4db24658a36f96883e5a2b31acad044b661ac3205ee37))))))
(b 163
(b 136
(b 185
(k 0x21a339ccdf4e5012a4eb454152ef405154654f399f373043692731dd5a34a76468d6a7d0c2ae023e4fd405153990293)
(b 195
(k 0x2a517286126b309ece5665495aa19cd21b1859ab4a92067610ab32a48127577111fa1673d3665a2ee42569be176e10a939ab4812fe730d05495a73204bbb1a8f15)
(k 0x12d445571cce358d0113982a03211c71d0817795a8a947398bea78893bc834ed624584561b774ed4f51dc64b9760cc110a988a7a7c9cd0d4651517c5fd66a3bbc4057e54a5a71d3c205529ca028aaeccf232760bbb18ad21ab9868a8214e73923686919df17)))
(b 144
(k 0x1e42f662ab4bd232c4b93f4b72b42fe4615a85294bf1568d988ad1ac8d0668b27a5f91a56a1a639dacc33856c351d4665e7e9ea21ab31cca53d4b72e4b12b646558599ccb94ecab8dbe42771950d3d7f88d2cc44cb41dcce7cbfccd869560e69eddd3b434672ae36048cedfe7318e2ec31111f9ee09ec7d8c3b4d66197259932468f55299e4671833c349137d173f45e90a5b91a568ea52c465ebb)
(b 132
(k 0x18c27b1d888a7cbe1a80a2e0832ec04ed434318d68d06341916ad9dacd1511d86ad6888ce10d599ff43474338dbbc1574ec7e918b8ff4351d2047719d150813e8b2428ef1197a46bb)
(k 0x912a423662bf2940ae8d1cdbe769fac32e47e97e7d9be3f6368bbbc4a491152fd5f87fc05724052f27280c6cc36fbe4275764c825e778e95699244c36f912263395692313b8da5efd4842b4633b48b9d83195b3b989c31147566cd))))
(b 183
(b 205
(b 121
(k 0xa2a12988eb11139829ee8aa025b8e1405fe365ea9136ccf1da809ae7fa1aa590935d6e6d9eaeb1da86a02748455db05679eaa9)
(b 81
(k 0x1dacf434ff3dc212cf769c2869e27a9ef4f36c405662053d2cdda709725f86bb7cc31d4bfa79b65708780a465b9c267a7e619a436d7e5c99e1c22b5496f192626c9867b886974d1404e184842c059ead)
(b 91
(k 0x849e256c344e5663b9128a96e56986ed38436e1aff2fcf5122358121b6b32bd4f2fcad0b841b2c6336c57010af6f97ef7)
(k 0x464831fe5b98c4f02ba44c66b0a9244c66f8ae21848c24bf33cd74f0369021b358a953cbf4ec9736ccf1f46d99e619fe7ba342b5da869c2808eda7a44c6454e13b50d36c599b661d3ccf498dc2781b4273494a4985c2b0564f0ad7fabe3f1bd062b85fb5cd92b4b333c6da2a81358eeab))))
(b 229
(k 0x1728f3dc2a4c3479ee3c90e5b97f192b4243633bcb37da128d8ef7f9e232dee7ab840b231b3dde569b28e9ea1534f4ecad3bcbb22a8ca9f2f1de4885db0d112a4b26f906409168f848df244bb2a4bf7bbb41c27347a3aa7966559b643843a4c73364ab0f2cf2b63637d092edef01)
(k 0x31e7306c2ae36b1a4c874bcef16eb18e61f82cd0f3b384db4c42ce1a6195e5cbbd1e4365e630910fe1a92a327690d244b9364ed2cc8c9daa9479d67aaec849d22ae3f3c430d52979bf097697e23b25152849b25999619ead6f97f0d7d8bb809ea15186d5c4899e5598643a4cbf4ee3677861a1b094c4bf49519385010e654aae3aaedef4f)))
(b 167
(b 178
(b 195
(k 0xee6722c30db21667d4c4a92b4df679316d96e630b36c9525b99e930a9679be65aec30db26d8ae7c95a112bf06767accad32ca936e9e35815c116795a8b1ac6c95a2b91e639d844b3cdf424cb36cc33e4be0df31b2cfd444ad1025990a4eb3d775b)
(k 0x4471f630e3c7a72abaed770cb17ec6103315595a0cf7ca3cf719dde1b6fd5ad573dd775b12d7b9665887bca552bf8e35f9f2262bb9fa6da44f92fc1ce52a9ab87ecb43f6ae54accf90d9198c6bf33d3c122cf95d5723cc611f8f5d8478663191633e3cad2ec18d669ca2a6c9175fad8989ccbb1dd9322c6303359aaea696ead889319166708b1bac69f3b))
(k 0xaf48c24df2f4cb2fd1d445152122a5094553f4bd9e6597ea7b8433e428e85dadcef88884ca51d06359c4676242cf274d91398291636abf670c77f47646165733fc262dbadc446d53d2197be42de2290a3a5d888adcab5dcbb5ac8fb987ca4c83918455b66324a58a3b4f5ac8f2ec27e793382f6c62bcc4ad2ec8371dce7701))
(b 195
(k 0x19b4f424ff46531494bba8ef93d41b2f949849a642a5265fa626ba32949befd3849c9b259be4f5a7a7606fd3d194548376c243650e1b30924c6d06ce6f9b9c6cbb10d8e94a1af154654f2b60cebf2a557a7c35862e44b522568349ccadb9854a954d2bd2d21e9eed046acd2253cad54c36121316bc251d3f4e13fc4258656996599530d5d8593f4993fd192fd0d212a7a3686ab65bb65f2f7)
(k 0x5fd3db30d054c65312fd5f495fa7ba0a88a129dae64c4399525f90ea4d0c33276af9577319e49ae6339534f8083f59f4f57d475fd737cc6c58d4317e19ea9264670a999accbf7e9e34f21e1a9da8e19e5997d3b21c1215cb4585849666da0a8c9ea8ed3cbf7cc8c0f968cc52677839c25193bd2535c688e6679def9b9856a0aed35d113d4ff06fa341ccb2ad466fe71c3686eb)))))))⟩⟩⟩,
⟨⟨⟨(b 142
(b 111
(b 88
(k 0x5f95ac126cf1194af0ad60a5a0fd77b04991757e892940ef216190e5798256890a251d17ef141d172946fc54ae10d6fab5213e539404f6a122e4497e7e87ec9c932b4df4e51d3b5154064a0896cc84ad4054abd0938b9e27e8f65150152aa422e87ab61a7e93922e929e290a5a4110d9ca2290a2a54dae2624286afd494b5111e2a92443032549af64e4850d3f58621f113f4a920d014854ad3)
(b 78
(k 0xd307ba4d12df3b4a51314494a809bebd1fa6f97a809a6a127420e92509da5e83ae62ff4550d699132a2a089b2f48998a4f0f455471153fe62f7275be7cab445d829089cc34fd405a6202915e8734351d194f7405395084c5be9ca430d384f741c5ec04f109ad3d4d879ee435139ca02fd4b512bf)
(b 68
(b 106
(k 0x202bd3fc22315569fea0a02d34842857a5b95a28489444ad8abb43de6a98a028aa4288a264e888b4cbd2a4ff45656fd)
(k 0x15c83284c12a44c9425484c5fefd4851d404df5f888abcff569693b443d7efd305011013657f210af7ea627ba5a8081ae7ebf8eb7e9e8911d4c9226f9a6508df434ff56a5c11ac3698915e87fa1d424e9524c86fc34a1405073657e10f69c34a10af69c554510f889da8aaf489a76ff56c5c7e95244cff4a5315a4a95257e0f943afc8d475391ed427690f285392755af1))
(k 0xa195c2fc4b17d425393a48952608df1721c54932569312749930ca9698fa7691b090c6c96bf19cad3dd42f10d621a691143f57e8d3ec9656843dbead234c111d8da1e9591d60afcae0ae2b1acd93dc41ab50e8925cb791a4c9366097a21e93a2686b7d11274eb569527b))))
(b 119
(k 0xa10a75c94211ab95a95a1b2ad25d5209992a2f0d6fbbc93121639fa6f9b21e31137cd93fd5a5e91b2a4bd4b4df13a639323e87d4994f215cbe4224ed8e98e4c8a7265b269b0c809fa6c97a8e8f2a0a9298a2a4c95a3a9d66981531d7fa0ad9455313b44563b0134c2b4d993c4410750c049d7ca3a449d676a222d5b269c84c61158ebb4ad34c9d12e4ebf4242f94551b5153b50c04b2a5)
(b 107
(b 166
(k 0x1cd5aa93c4a117c809fe88a42a52fc25307549be41e027e89b4e48190ae487)
(b 161
(k 0x2fe268fa3a8ad1d0f21e48ca560a76a7ad697bec8702fcdec115c83b9a5e1fb1615b3b1735f9526fa3ec131a27170b25a90257942489525699669851e2eff4357f07)
(k 0x8b449224e93252a6ca1304b52a4cb17e9295e54870ab4bf4497a4b939455074b4ff5c8569026f51d1d43c9d21c485727e9a656c1d360ad75890bae0f0f2751d4454b130572257e7693153d630fd3b26c3b5d71356c8da0e0bf3297c9b33a4e1e0918a97294cc45ebb4ad058e63158bb7cfd7b8a52e49b090c34ff5fa25b2c3)))
(k 0x26e270f274bf2d43ca0276a3e889021117ec9c9b6c8206232b3bda624e931f217afd484f9939dea55c93a136bd284f902ca94915e9824dc9d6a41ce11e49b0fd83be4d31327e9f64e8e631bbd135490e222bd3649b34c7ea844c49b444a55e9fe1b291549431307da6ca12a6720f6df2f4a987a0e164bd224a12d51f37db2ef17a6f9fe89a2226b074351154be55a97))))
(b 112
(b 134
(b 111
(k 0x364871cd0f44d2b3dc8ba628995c8691349db29ca56419d64450d4e9ee7b1daa4a767e96a4e9223c4fd599ee21ef13f424f513da868d982449a70d6f9b43ddfa88926599b282893294f14151537e7a127153c63227b1146515768df3ed15111598df4453d6c907273de1a20ceb056cf7153ec9388a7621a5724dbe5ac3c5750d889fa29a8e2ea7a76accaea7a3a9065e9265ab666259)
(b 107
(k 0x45c87444106fb3990e8f93675cc443dfa86a329da3e43a2ac3039d5c5751c4f0fc879ca0e1d7078788f9d73941d6713)
(b 99
(k 0x4451747d3f16b070b1c45c6fb0814d9064c5112a4d331817a4cfb47cb211fa496b0d292fd1261268b15b8f9ec532c9f61170d2f4f1384c71159c9cdf0a68b82f24ccb4f64e83a2a56d4313d1755c6f8fc4c89a3e3f814ee71f8b8f68783647f5b4351318d4315b52d432750f88c7e4e152cb4560e0c68fb650f029692d988a1e919edf6ef)
(k 0x2225324c888592d4fd0464e7f846b330c4c5669b1cc8f9825a9363a9226183da6c73274811e286accc775a1cef))))
(b 140
(b 111
(b 68
(k 0x2228d22e405153dabaaf2fc9d1b49738c389364091248888b8d26bd06d576628ba765fbfc89a228087bb7d014eceb11a4095f1144e62f11228795d2cd2920d153fd1343d1a5f8da07b40ce41edf694acc939bed93dcfb0d13175a9288a7a8993a7ba1a8c82be224921c7b4eceb092888f6aeab278bfe02a5)
(k 0x8307b179d61888a4688541822a152331046c04d944dbe419ef0d2742348580a1e77a1a93a264eafc24f117897a03d3ec35414f449274bd6f85ebc50d2157e1ec6b384a54887b3c50d2748aa95068121a7fa56899e2027a386c879d87fc050d495293851544d2222b313c4b31229dc05d609c95e1e59c35133d475a77014657e22a7fa2687cc5194943ed0f8b9e280c35be6d))
(b 161
(k 0x1fd4714737a0e892cc07e59bee2289a3286a1ea52e431972369021f85759a8e222a53fd194953d6ca1f170d94150d43e4e21a31e5d738b9112cd0f4346d2060e574a5c5c93c351943e3e14a9890292c450d43c93a1a87a468f9edf697)
(k 0x232a97ba23455a48708caa52e43c3cc121e06f5490a3a90243ce4a50fd071130f5393a6cc4c164474148326d265288526ca53acff43843c34ff1119c93654bc41fe574da945f9e28287388839c5c2149e3fc4676e3538df3c414a5998c452741421d229394a54c356e06d4d8bc8747d0543cae90a5ec4417a70c44b29e9be05e5911a368c6a986c9d2eb3)))
(b 144
(b 111
(k 0x224df1b25ce3131435be48906449da7b049d116faf4f6719065294e44a04b31fe5e88994c754b926a08bd3fd3d4348724d1249dc61667f8fb0d2845530c509ea7f9d437ece8089b524e325e6276af4f659)
(b 119
(k 0x2964e2b90e49893a74852461ab307d7f9be1cc8724ca937d2e0baa12a47d52be43a8de3b90e06f4d92e090cc873691652814afb56e232f15d54c1cc6ef)
(b 107
(k 0x14aa94c44f62e769ea7ea4a8ca3e86b0c152753990746d7286a4a428a91cc9b5290ef9052c465e8d9734bcff4f51b8b8a9444ed41531464f94960eef)
(k 0x56d672726cbd30cff0b35aa1c7724e49c6b488822a8b2434fb3fcef0fb419fe899dea5508ee448551d4ef1fe913b444ca6319f67c8fd4464e80a95522f4a917a899f27fa1b29404839de98a4efb0ba15d027f92786893c4d0d4acfb45cdedf4d842d74fb49c2c8ba3690a4c46d3b45d3d926bd2a4f91053f50654a6a44d2722e2247df2a50fb52a26ff2268b9f637c22d1a31d74a593a0e7fc356697))))
(k 0x21e97304f51521029153c4d3b4c4b70812dc872a62e50810672a92852e3dbbc21e7f96ee39da2649a4e278e67583ade28507f52a264898c935382dde2eb2d49120c5310a7f94ae3438f6091ae96a41c34f1404ff16ab73d4318b23d88389902a2a631110d319e27faa4e307b20622272411ee1a36c9d2eb3))))
(b 130
(k 0x66a95b2598ee75ad41b248a3e3d626444f547e4ebd52848536d9454873d4895a9be0fb93c448ba0e43821e227f89a1a1ed1141d0d1ac10d025aa3e8793b2d667ca5c06d37a25365c92e1bef921d3a21d013ed4216a871b4913e54a04b889427dc5c992e4b5086bc48b438c62d5274b9dab365adcaf)
(b 124
(b 131
(k 0x91af49b04dc04e324d7a15d2545c93235be52aac872e4236ab448da919728f86b21cc32a4893bc638ba9c1ac5720c7f21d4a5086f0c63f840c4cde49d1c0c73f87bac3fcba889828c822cae5d7a91a29f1b3dd1254c5d4ecb)
(b 111
(b 140
(b 162
(k 0xb32745743d3124d8549c1bd12264813594e29d0e43d13435254993b4b5254352145caf4f12d4c5667b8e290a92808aeca52552531405214b4da0969d15cee485314b43fc9d028d0d6b7a2e80a3689833c4d267da232b)
(k 0x1ee89369c70d3843fe2e49a2292af4812944961e408de4994a9588d8b825c9d314952b83bec4c61a21a8d92a428c9eeaea827f9433fd193de2edf1c6224a50da529128d41c81088c1d024294abd3fe6301))
(k 0xdf29c3f5072faf4fb2cca909340a4e909667f952e31523f5073b501464872ca4a20ebd37d0d40a24a5))
(b 107
(b 140
(k 0x18d1b171f4a50632f95236887a22f1405c73b41c45de212f7da770d3f5b229f177ba8e8f8e306ca3a4d5b2a61ec314187a2297a8e1125751e0e8c88fa5e6337d6b46d0751e2eef28e02e9d204b33c440d1c3f34a1e166f1204894694783a3313)
(k 0x70bd48903d4c74f41e3a43a948d23a5c8de2760e40897c749d09cd8d82bf8ae40a3a6341d478bbbc1f2792faae39a9e989fa279de0caa7912a55ac9b17c61b8cb97d8fe43844a76a7b0c9b515312943fe5eb9a36ef8b92d3ed310ad99d1636c7454be420512369967d94a5ebbe0ed9))
(k 0x252b0a4d0740566d330cf92d42051f404df599b25aa1ccb))))
(k 0x95a3e59902a3bb43fdf678a2a368a4a74f748853cc5155c855c9d13304b92cc8740a32d30b2223275996a8e8b32228a9feb51ed192e59220eb544c20e8b76902b353b2cfd))))),
(b 83
(b 136
(b 161
(k 0x26423e4f5f93223e758896a8d9ee9d51c8d20c733a446cf699a7e938e67da3e1331f3ec897b9d29709ec34fb425113e6be18d154450951d132ed1913388932a3be63e8f)
(b 168
(k 0x1194bd454051513d8c9c327071a4d2bbba1aa1a769f9459383b2acb54069f1b145435339ba9e979c293866c365684bec8aa36236717b90280915544cd464bf4465686bcc516568aaaa74a0313)
(k 0x3dc4692640c04754650d0663aa771f2c5130e2a28e65dac6223639594789a1af324e9b9f60eaf74063e0f793b7de66b08a9d52e25e02589d22a2754e8e612ef72c4e92648299a9d2ee1aad04cc25f61514cbee1a5fa3211e9937cbf7c88cc341161a8ea64df3e4697b9d2c311f84a0a4ad0d475051c4f95a5457990d424831c4592fdf64548ad453916c9d1c5eee1)))
(b 146
(k 0x4e91eb92c51f099479fb0d3a4bf2043ed6e9f9fa40a3e5fc04c3)
(k 0x8c877a64892ae1a34986df0f74b9024eab4709568989d1ccab779fa4089123c794457611f47a6586ed066918d67e8888f2fd406262fcb71e43c844d1f2f24d3739bf5f2102791ac44d2b49de69b9f6fd424e1558fd404ed444711e4811ee7e9f65bb7d761da8f0f744b7c811c4991139cbf49d09cbcd1955afdded710d4c9c68f9ae2329723c7b50cad212ed2fc2b6be399e6a7c35decb)))
(b 88
(b 115
(k 0xf73b44d070fd8697e8c9d278a0a20ee380a127ab6cdf037bf4ef23c8a279c23851337c831e6ef2ccf68088f1fc672ac0cf131da0c4f18e0ecf)
(b 95
(k 0x498dc7ec4c7baecf50e1938ce7885dc25da7ba02839b619f3b1e4b330cdb41c6e2133b4651136c6f99e889b6598ddde7ac7c4c9073f4bb679729d8fd80a127aa32e3)
(b 111
(k 0xe1435fb273ac679f684aaea2c1c23b017da32898832cc99445193b4d72fcef83cfc515fa419153f5be8088a9c44f139389666b0679fa4e3589f8ee0e8337d9ef31fa27eb380a0a86986849a2203154352d4750930c1d8fe6189e3d8ce244d694c1d9e7aa32e3)
(k 0x41ccf24433532f335c3704b60e8ab3d32569be6b91c3be0e0e2cf4ecd78f849e2aa5264bb7984f0ef6799d2b419c6b501b59e6b41c9e226171fd277982cdb667a2a359763b71906226831076d9865d99a6b33cce41c99055632f47e9c28a98683bcc083076da2a709091c4df464db2fd865ec7c2fd0d405b621afd67b8c8e93))))
(b 78
(b 136
(b 172
(k 0x999f69323c38d263594a8f977152c48f92e58820a0cb32c43323d4a5fc1c5892e4988f25c939e88db8db620c9723d4a4ee1afd0a2489131545990689a94df0fb6fc352e4e976ad)
(b 168
(k 0x714c8e136d194f5154ad12528caaa9d34111949afc19b1934824e66e319cb125d324191e12babc34e11a5071d51274d4414b272fc8f9ea522649720cb129419a3c5fa261ab3)
(b 178
(k 0x4bb348f554d11e6ac92e56883464499e64b95acd3a48f44d4483a2a77810a4c9902f4bab53b0aed5d2e74914db44d04df141465de798f649a0ecb0834996277afc12e993591e9496223cb14e4358f6977789c8a297294992255ab3)
(k 0xa094327aa08f6f32ec2cf2738e7a52c652b024c67819e8ea589c31f7bc55131ee949da3863a4e94a6597e74849cb18aa8af74745fba63259c1c4e6826184cd04bf8395a70a32f91497b894bccb147d072b4a5599c223c993cc85224db4fce924c1675d456ce779c26da5e8305))))
(k 0x3e4993b4ab294911e4892b45cc04df01fd330d7e87f20c7da5c7b8090725cad294ab76acc04b4bacc99869c28c8895449923c47b0c91085839fa25cad2ee1ab376b34f52fc9ea261414b56699868b37aa522e6328f8935f83c9f24c922869fa22eb741c7952acc0e29383afe02db0a583a022027b07986a027fab5660935ba468fc05b620e1b8d28f0ed839fe7483daccdb8693252a5ddecb))
(b 68
(b 99
(b 136
(k 0x990f956a8a809337e9b63b41ce1111689d236ca580a5a399c2710fb68ac6559322b44353351384fd7b91ecd1327c9114a4f91ae0e82a02469653e4617087b5681ecca9936c15114e11c4a5235fab310d599d265a0e7b9277e9133cec621b09464fda681867a8facdf212d3f67a94accf745532ef)
(b 146
(k 0x7eca5078694a34acccb4e4b9424f547d19089d051f5c844d4a88c9d294e52f47d66f93a49987ebec3ee9307599ff01)
(k 0x11f889faf9404ab42484a1a83a26244693fd133bd7244845532ef4251144dda80b5c529fa0ef4ea65dacd08f5289c904a5779d280b2c1a4e63f4e1938823f6267692746d233f5137c95616356c3507384690e6b19de899570908d8694afd056ca51f77bb59a4042128da6c3483bb596b3)))
(b 95
(b 155
(k 0x1070e6fd49cc31e51f59b6d1932c66a0e80986404436564885333335072cdfacf)
(k 0x86ced2741d2b1bc6324c4653b2dee6498333e6562649349e0e7319e839b67c9aebb1861226f264cf235fa498f313061934cd7684cb0d151f2e153507679b6809ea6585d86e6b385275547944cc35988c9a46f3b5072ec8d2cc2cd9ef9041659da7c93213bc0bb44ed330936c7cc45196799cf577c7c67a766d966b191f1f229a6e838fe3db3ddeb1))
(b 97
(b 119
(k 0x101435668da128cb6cb14bcd749cf3)
(b 77
(k 0x67aad273447309cbba9e5da127c8de938959facf55b8cb34bc2ace246976328927f8599fe4524e7ea4667a8a999c28a99a4bdfe333991267)
(k 0x71a8a669e6cf0a2c04ed599f27fa32849725f87fafccb10d849b65f9f2b327c1c0dd226796244c3899a59bcc2459e7ca023897ee32c45e44c22b1346edeabbcd3749c46cd149d665c97e6688688749454914bd9ee31d8939c4b10cf6b966f3073599565da4e3a99a4553346d2349d9e5fb8c8efd0f3939627c83dce67cc7d633f458e227b97620a9af32c59ee1)))
(k 0x59c9c674688e719866d82cde6cf4c826496db3cced35d6e2750d3f4913dcdb19c10d79acd32cf35d767f035d2246c9dfa1667b8385f9da9929519234d79f82cdfa992446f295192fc2bafd42519455324494a4291acf7189935cbf23519224f5404669325991acf79aac44d7e1b6bf30cef20e4891ab3166cf2b4fe13b689de912fcd7214f6b1))))
(b 99
(b 161
(k 0x82cf32c70a1a76a0e7cacc14b113b5667b9d28c9f26b9c433c823c8d2449ae1cc411a5967aa74a79e676a327cbf41971f8691f41c105670d679fa5c9eadb)
(b 191
(k 0x4894ad7444db0414e9f20d67120d072b4d2749192b51f4348341d12cf10729482569a2aa90957468bf5c220ecf2b410492fd868cf434db3f5297caccf5)
(k 0x27f010ad41d06215f2b33a4202b3435f62324b434db8b9fa0b370b3de763101599f256a0e749fa083a3e4159c050d6d82cc8245435013a4ad20e7dbf4434f956889708fb7e83a904fb4fe0e2367d3c2b59e3c82a5ba0e6da7e23e76acd0903b7b89fb848e478b383b3c825e891bcd0747df273)))
(b 115
(k 0x13b36c84ac6a79fa4e9b63fa76b330cbf12f3ed1f41c963d8469d815a8525a94c341b3c8f1be23e692256320cf741d9e7e95a74820e7b1f53acf599ea3c97eef)
(b 95
(k 0x41ce6cf36cb92dd3b30ccb16633a76489867a91230c473e52f454df399965d80b84acf32c4130c88a1a599f33b20e7cb6ddf1f10d7ea52669724492212b7da0efd47cc367996e3)
(k 0x234672ec9d4fcb71277b9662cd767796ef320e5bb8c7b1c6799f60882cde6cf93a0c730cf7b82e3583dcd2e10f97bb0d152925c9da65c1c8e978515eeb1a5ecf41c1fa4767a0e61c9de6112398bc209e67c8712cc89a791c833396e3e4db095ade0291a4e52acc245fa8696680a3ecf2fdc693))))))))⟩,
⟨(b 107
(b 73
(b 155
(k 0xfb14b7da8e97a2e45d0745686878c5bed0743cbf53e4615a7f0bc4f43cbfb19cc455725298660891c450d43d015f97c2c6bf8ba1c4851f4e62e379f27e86c967112fd394a4f9485f696a3b3b)
(b 183
(k 0x227394eca92e4c32b42fdf6909bea3a1e96d8c2b4e121e727790da5a3a90a2a10d2fbecad46551456c72f1c2869b234a7a1c4bf2e6420e6ad8ad0c86a4687a2a90921a1886bbd01a5a3a21e868d27dafc404be8d45405f0d39ab6c6c111577a26a18a5bbd5275aaf07)
(k 0x2a55a732d47f2ccc31525ac1c5f0674bcc1405f691a2610eb583d3cab8120e689aa515838ce5aa5c90a96839a61828934cb316707aea325686cab51d43c77c1d194055216b0743c674be2aa51014551343e8e202d375897a24a934cb340487c560eb927287854d3df660a2a91854acd1544d1d2d60ecd)))
(b 97
(k 0x11359cbc0ad86cbe7254a2a71a471710f2f9d68d856b8d2f5ad1b44d4f8b9dcab15d559123acab2b5153ed2f528b36685f3ed155c880c6d611a4195673d2a5150e159a351911b39956879326cab62e15b171bd47056d0d638b9cd193e54f1237da8e8a97c45636a3aadc65909b1f89e5790e5f8b9759f20af8b972571a467234cd3e448df6e3454be22ae32255681)
(b 91
(k 0x286a0a1eab0ea2cc1c1960e699160b2ab8aa9450e22878fe55a2a4560e60b34287294ed3d55996b9a2aad8fe91a5e8fb8c15ab5cef16b1982102c12948b38c4333515b9871c049d364812cd1f0af3491a1655b3905939c568717)
(b 79
(k 0x2fc7da3633071a2ebf4e95b4344c5482fcca8922a54a949738e3a112ad4349119441e2a8ba3690a96025c85ca24ad0893a92e66972a96c96423a86a257e066b538d528a851e2ab55299a28f074052122619c54fd3e57281)
(b 181
(k 0x97264cd224771d48b966ad12132a2aa5112485395c94a5799a8a95681)
(b 217
(k 0x674d8be4bbec2fcb9294974dc1ccd19a52aac045f6528be8b3ac26ce37d9d63055622a5f2ac8938e0e81)
(k 0x3995ee319c85334b90e38b8ce759568fa9429e737d8be4d9568a91d4560e5a9828111641ceb2ad12718be1df0758c58ce7173acab40840a255722d175ad3b1dc05f1747d07398bee3c58cc405568f871cec9b2771f474ab7d9de8a856a5e730ad17a6cab0fce330d153be2e1127353c8b115528362d51540a6ccd38e0f73)))))))
(b 111
(b 88
(k 0x13d21e9496654a728928410d61c854209d88b05a614b4554b5ce30a5549429ca2e2fda68e912113074c4fd34e4301096a25825995225a8983926112c13d90d41d452a52d475c68bbec4fe8269a1a25b31434fb24c878b9f2df02bc458235888ad552989126490725c1c56ab9a94af0836b9926f9ee8207b60d1c959926b3ec751bc871fc5724e2e07b4b53a3ab047f24dc715)
(b 78
(b 116
(k 0xf64395b013ecdf1019895b3d3e42356a3c9be358b537d0f1d3f4224df4c8df3d82ba84b55699b0d)
(k 0x8d30e42891314693a43a2a1371756932df2943dd4a86a765fa02499d617e8541519454e144936d31be4c96a8aa022027f5293a3a90d504974e5214544355a83c5c80a2a56a94ae0759cab51511d6bb7cf6a10809fd4a4c93a6f8d21fab537d15498f6a908d2b4fb5a9425493208943ad491284992a4933262a044cc49387b0cad01e53b5156a3b0d265becd))
(b 68
(b 134
(k 0x92a530cad14a378ae438f7568ad499323dc5448515989174ee1a24f0d4ad21295157e898ab49349d0745475474a588bec879425793256926df)
(k 0x1a6bf2b4b54b44694256986df24ca910e498aea4d1a24d52509126b8ea56a5d150509667b35c75809126081a74725a3487059a349b25e626ba1a7b305be136af3050d2cd5a1529d9ec4b7d85995adf454a949c5c1ec8921c6b1d45495e93456020f6b31d493454897d8af1d55ae30875a856a4301508e244444a1ea2c0519485a664887ad55220269ab4932d48932438aa62aa5))
(k 0x15a2fa84c121ca909d69a2a56b8c972d43f65a7090e869864c90a3a95a2031b3dcc12ba24025a262a8d5a8ae43cf7435be37a8e19df62d4fb15d5acd09d2b62e5099a37ca119489334d721915224cd1da6ba622264fa3a1adf2b8d72a487a2499135211015793a86a1edf334d637d3b3352b2a5f67b))))
(b 99
(b 116
(b 167
(b 85
(k 0x35aa454a3a8792ce30f9a59cd1120c52e2e91a1e88bbc1c71145cfd4146ba588892eb61f24b2a46b20ed72718e4288a529029b)
(k 0x26c1b19c4d8ce609c75b20c6f9f28f9c67e94b2b20e549c6448d645c6d484455acfd4698e16a549b4594454a114893049b45d0f4e4e34092c45e9621a3f979128eb266685ab34f917c8314aa983856be4fd0ad86a7a8ec44a97198c5ae4e7ea1a8fa2e2b7113f65e9184695a9e8e71145d1f4adc693))
(b 175
(k 0x13f3fc04a922424f5138e22cb4b4a1aae77a3612c634ae1e968a1d3d8b3bc409de4b202449311fd36879f825dad410fc63096ada8620c3b31ca4cd32e4eb5)
(b 191
(k 0x21af92a40fc87b5a3687a3a3bcfd434932b652b50875aa1e56c93256569648188b2c2b52d89a1e8ba628e94b03f5698e4383fd2d5b3dd744987e3dd3e1adf111719ee2834327f535dd5b21ae327877b7ce110d31a5289ab47f1f)
(k 0x4fd014351f3dcfd4145f44c47dee89ad70f0df8987e2596a499ee959c63bc530538798c93204f738e3f571de2c9c256a02126ad54a5a157988d71121f0d4051d1394295a86a4dbe30e2f14b77a43573dc98b8e3f17))))
(b 117
(b 191
(k 0x37c84df504c15ac43d1a3a8da34a820fdaea64c61de993784f498295eeae98cd90fc9356aa420e5952852ab515434c677926a11073f51a2ea82638a5274c750cde0a120c1cc64994314a7ea228698c935685920c9b2b44ea250ecd)
(k 0x2b50d4e4f747521414fd0f74d856a6eaebbad6a1a567f304a113d47c3f51b2f3e4c7258c62e72f18e56a7926fb089508e28a90f3bd524190e14f9090e2599a7bcfc4a6a6a7a370f057878e266cad3707))
(b 112
(b 110
(k 0x24ef73647310d39bed0f14a6ba1a27927274ef3f4a511152a1b0f3f92747c730e70d7d98c7da1a23e3b1cc9b53dee37e023bdb26f22e05e551b477080c5eee3b1ace606ee143ca54364e93)
(k 0x14b11224224da2c91a4eb7c3aa1aab8ee38a9248a224e90141c5941b4c0637d9d4ba1c6758f9ae4051f1fd4a4988fa4e8344497b7e1aa107ec44ea2c92612788b649d43df6454c74448ba4e4ea730d6f8465ef2755d17127458b3113ed132728d87e878b27bc363ecd))
(k 0xd6778e67b1bca54051f08aa05a64d835cf6fb0b27e9069354ae47f))))
(b 131
(k 0x98c5d0e2b952b31bc8311540415c4f3da8266b7d5e3791252a6c8a9525f822d0e31c5c7f196e137c813f566930de0cc6f4c91a4d92606f27c9ce15c942222e126c40a74fd2bca1669d64f43dd12a3952809bc5712146a4e8ca027f28e8c87e5acfe9594245c554ab5)
(k 0x1dd1f66abc0b24b8a97e8f94549d5aa917c1a6fb889f24355a27b1143d277eacc22a9357986639024e94a0a92cc4452bf44fcf640c049d5991520c9343ca943447cdacd2cd5a9b1a64d8a18090275888a4dbe6b887a6c21e754d90686b8c20e2a869d6cd56837cf68fa6cad32c196932b6225f9f210d56c9c56c5d3f8fb8d6608fd7566a537c4364e8da1e13b3f26e2283b356a87))))),
(b 121
(b 98
(b 178
(k 0x1665d28c1964ea5a2a20a06bc9668120a14d9a91121a58f1ac959a0a9a8aa3a1cecd24ef11b52545692a129280a0a1068d444912d4a5b351598942ad24e1519f96e98a3515928ca263116294d48d372b2a88cb3178829c9d3f4c47b66b7c8aa2ea5aae93851c8d5740d274b820d66aac9cf7628b745cad284eb4ecf729)
(b 196
(k 0x445563a99a711840eb21a226faaca7389e251a528d2cc296f1416d21dce33c4a314d2346a82668ca8122a71aae5aa7652d157883d3c43b9c6a69e2b51d51a48d074459a7f915535273fc16b27b6b8e0aad)
(b 88
(k 0x2eadb11415290b527c91909be2ab2744e5217ca728d791ee22c72760c6d06b3274fd174a521246aa8a91aa28ea1358ba5662ced07292a0ab2a299b27456db0147448d3f38e7693a26246a349cad55ce38885668ea4af2b4c449f3acc98384d60f013c523066de67edf4a6061bf2744e2a4a52344d07455eb25)
(k 0x66c9cf54a43162253d1351652c714549d5a7aa926fa53250df34894a47054d51b495170694b8f662c458e7f8a49a4a1244754a603550df93834ca4a1234b380972111a48cc8324b2956a3a93))))
(b 88
(b 107
(k 0x78c450143507485311172ea2686ce422e9717d0d314b98d9ee7710a8b92e8e98e5c98af505fcc4a38ba269fa6e17b31474b93d6364f535505374745fcc60f1504f91a26948ce8aa3a2ad4627b255051d83c0c8d94656a068a888af5314760ee3)
(b 104
(k 0x214dd3accd3c4a31dc1da22719572d440ca6418ea1d56a3ea3b27279be0a6838ce86a3b1104183c0cdf2fa5c7890e2aa2e668da0a69724c6d2d60e6ea7c24b454f60e8a95a28aa3788df86840ed3258e9deab)
(k 0x7786ab428d3ac92fcc72ac668ee0e31538d3f1ec97097494be3dc1cef55af451846e22a3a468ba0e530fef540ce308e2c906074c513d0721cad1236397a86c4ca72708548e2281867839c65697d2e75992b3)))
(b 103
(k 0x2fc1c53a4885d5c9e23e98a43a9c3b4b2488dab73340692fa146d25ccd768ea5f8711449733522bd04891a5daaa020da8d21491091b34aac8af288a82b0a52ac974c7868fa0c75ca34bd1b47d21d7ea1)
(b 83
(k 0x146bf3b5564292e49af417f1748891469462e90aa73344350a3a9310bb0d1d59a5fab45b91a28b1140d250faad474ba8085bc052616e8ba34c72449da928e9ba752b61a51d1738c235e271aacdd2e57ea1)
(b 78
(k 0x1013b5030534696f0d2acbf0bd768192d92eacc832461a5fa7425e1a25e6276922103869daa4a5d663590e388fa3c4751230d5b97ead086d558e4e515769269881950e86a457e1df392dcb338d150cb3146898a153b40c91414d9524ed2fd5aa71015b9265255a14f154047525c9c966ad41e1a22aa741cdd24d7ea1)
(k 0x16e71a34bd2b4690ad889ea768ed8196e851c566971077695a41d6e5c9ee718f666a74bf32419317768e23e93a5c95a3a91a5f922a310e4689622eb725d07869c65697ea10a320d3a638e63892e2464bb1ccd38d225682e62ebf41d3d494ad4c4a3274fa081bc57ea355d4f4942f335072dcc525c6717e8eb8d1aa7))))))
(b 112
(b 116
(b 196
(k 0xdacd1fe49ad43d3ac91097488d69d9d6445e29e90671a345a9228b8da898b586a7a7f9e2235d68507f4b9c6539fe444ff43516828f1434daa90e38892e2a58a11ab79290ea88b7234a986886ad4a9789fe95)
(b 178
(k 0x14b89a2f2946d3740d2516e2de924a9522a4b71b47b94aa33b029b369292922a8846d24d9889d65486d45cab2d47f15182b165327)
(k 0xa4a769ea4e8ba6af51458ba362065d52d3d3c4c74fe4aa48f1255350959aa7a812a4eb5248b1254aa4e4f010839d96a549de759224a837c0d0f414286974192313639ff29092a5cb690655af292b14e34a90a7f8c722c49d564590e8992e639e2953fcef378b6a5549498489e28516992adaa49ea951274b94e82af2c740c4420e265aa069e952ed)))
(b 161
(k 0x5a9533d245155249527a9d99a5aaba7f923312fc14ec74c62e12a9766898a548531cab62c445ba7220a6209582cc58a088ced6f052a62e5253b15193a6311669430d)
(b 111
(k 0x7d40a26f13050d0f18081a4da8344e1a3e9dacd2dca73fc105827f8710a66083a94cfa9f25c8d244a71fe3da1a7766cc44a5ea40d29147a6bd64a24a8d3d515088df4f1b392701414d94a64e24f2952551868e30de7191a4fa2a7106f718446d2e3455065b92603db4905d6093c147e412dc775a93e5d2b69da26315114ed3e11bb4a1ec55a94e6295)
(k 0xa927c8531c871fc1b29894cf54f9253d50d4ba541b58e5490a4a9497a99aa7))))
(b 124
(b 111
(k 0x448cc7512d2b39c1cee337a44a10bd44a1c1e2791989643a347898218a83548ba4893a3e97a50837d52a31747d2842e8338b4e2228d276922bd44a7c455258e98a53cd9494df5e5311d44ec35127181462d53943151d5e220e8ac9438a24872d441d2635a72738de43b8c115264fbc4ef5ea04389425aaba1231727c8728449517409be809424f12244ad57a1427386823662df56487285e26d)
(b 131
(k 0x20f1d1e413f2346844a4a571fc9310ce33c57a40a8c6d1f43c50749946469123f9390b938c750d4547d4c46d4f9dea91232757a4684e922c11f44557a6d41ca31c4a93662e22a339468bc7491c35071b51228e91a2a83c74695c91527c891b2919be90a6237e2a8d2e5e2a7)
(k 0x2f62ea322a8b8ca194c75c831d3e2b4846d44a9c5e93741d114346d53c469223ea3a5c93144539434d317083c751246b154eef)))
(b 131
k0
(b 130
(b 116
(k 0x2548d18c73095489be779ec5d30417e4e4090e448951ec915ba8cb5314929e28b9ea5c98a718809bc8b11a5098d6e20a897783d5128145cc589a9c4882f92d574fd0d88891d2d0f435be81880c8d11222a49bf55123889065a98b43091a492322c956fa225098b0d09540522819166f057482b6c450d91a9281a0e555295052149507414836ea064e97)
(k 0x284952f4a31eced225174348730488939087506226fa2aa1524ed5b97211148adc8aae54e62bbcb5))
(b 116
(k 0x954c4854343d8da539161a4a942926ed111298fa0a693a5ce3404f54a8da6691653a046ca02a4a529e9be5b95205ac3eba974f4f12aca923a6fa56622d414d2a98b64eb2dca9093d85494aaa202f3ca5ca998894c3d3b49d11544a7779275bb7e1a8d)
(k 0x4352e3e83aa5c8e90a697692aa91061e50d034a75de3cbb46b105015499a1c4754c4df0e46f262949a412729b7d1d868d294a024350f36444ca6498ce379c6628d1258aa3a1c54f3c5651bce798844cc51d129448cf271de1a814aaacb9)))))))⟩⟩,
⟨⟨(b 106
(b 188
(b 105
(k 0x16b17c753d4b7184378c226ae747cf134a9e7d2442dc5a91a969ca9e938ff39c751fca671101188c24882da447f0e2930fc835f9721ce371fc3d5254f349940ec534e51f009ce232cb3dd1f24c5a891359da46a7a0655a6277a26225968f92efb)
(b 119
(k 0x632446f25c9321c8908b96d223e87e2ef1d4990e053508b52e7123e3487e2d8977d9267b)
(k 0x2d8f6710694e9567d8ce4b8fe5328434a6c810b633a2448ca67d9fa838530bccd55c4729e9613d88c4e7228f114ee060a3c94d27f1b4672e53618c5b1ec404d22d9946707f34a6c2ad022d833b15164d8f65f0e23f81a489023a9164b89d1ec811fc9122c2e5393b4c2b942239164d89c9c47e2f8b626cce224a147cf67b95b16b919fc3f4ed2725d1f45c5b12e2db9cab3dca687)))
(b 168
(k 0x7aa025fb24ab3b41a7179ebbcfb1ea779f69fa1e5fcc4249ea448493bd0f1c45f335564f46b8ff01524f52d5421079ac450545d3d3d5317dc9c13156d14927fad2272fb46531494ed5f8a4cd53916940cf519698ad3edeb13)
(b 198
(b 181
(k 0x2068394643bfd3914d87a8a9fa0e77c65312d251a969390e83a06a28b4ab5de98a7e1f7072ac32a447103b8b8ca389fca319da711)
(k 0x16e2ed64f52b44962293a06879e28e9fe21e66c9e02a14c4d3066c9e0277a7205f93b4d3121c5d3be227a9fe2770124e448aa3e94311465033fd5aab22287a7283a32819ea7f881a0ca78bf0f3d4ff51b2c5ae46989ea28e3a8f9e2879de20f6b3351d15b3145cb713156ad6a4aaaef889fefb))
(b 88
(k 0x44c449e89eb1e22a4a32808e298a1c0a6294c60292912156895151388a322629ec155d1da2dc95eaad02fc9e02899e281a1e4ee321de93aac6952c4f55aa2c4c0dd162d9564b8fe33bee22d3)
(b 78
(k 0x3c4769eaa4a767ba0f2522687c648cae2a4bfd5d2d22fa1e15a83a29ea6994e7f8e30116eaeb0214ad25089ea92ad4c53b21d5d7a8e265c145fb0280892b497238942a89eb1d)
(b 208
(k 0x1a6288cabf2e4148faad0832ea843ed5a699fe5094e91069bbe22c0a3292a3a50856c44d39c911495ea4451d4e5fe69111149f689a0a989961f6d20ca912fccba883eab4a720cff32dea1f4910fb88a027fa067a9a4cb699141fe5d4957e0eaad194b721e023e845afcad15a7d1d4652dc8728622404ff3c525069899de93892658ea32c45a631)
(k 0x127224b73fcf51a40e34f80a227a8d244a8c495113fd5689b4c3787aa8cfa49d03224f534ab47a8699a4b721cad24e89809de1da891a5012b54582877afc3beaa9ea6269184ed21c27a891f46177ab622127a8c14476d2349a656c04611f4378ce3e9273bcad308ca1f6a310193b4d3934c44635d)))))))
(b 121
(b 88
(k 0x779a67a9fa6722291a622e8a17e98a6994c2432792a0669a2ef70da4d8a681a4e7a8a21eb3f17d2714d2e3d58a14d0349c5d34d9b07)
(k 0xc52dc9d0b25396e852848728c9099a80898a14d328d263ea3e549427517425d424885bd5ca38fa02c70496428531ce2308ba175427e88a0b7909de97314cd4885f2846d3142dcc590a727a8a278a14911de14d07438bacd34bb441d3a3b8be899fa3e883aa4f71fc918b877194691b4a93f5e2bf))
(b 161
(b 124
(k 0x76c95213f4fb44c548a2838be4495717)
(b 142
(k 0x12144a62ed25c929da8ec1cfd15990a62489274852e2c858542695c93b4b53d43d1d2a2b8a432544c14ff0a5bd551838b6909f62e7474c51f39d213ecb929890ced4b15d82a1ea5d1d4f121a7aaa9ea92fb47cf717)
(k 0x4449b2e4a121c7d33416d72438fa8f9228907d55a0a2d9ea7d91934c14cb64b912aec4416e8ef5409074a4ff3f50f12e1478995e4b11a187ac5c9aa2e4babb114663e2530754451e26a8a7af53ecfd0f5928cd25c7b246ba7ec45da0693f9b4559363f89ac9c6d3f55d29b354f0feb910f49ed6970419524d8feae55d515751f39cfb2987ddd5473b53d544f547c7f3dc5e62ad)))
(b 131
(k 0xe2a3131349b4b708fa156e489fa54903171167e8ba2f9062790e564fd444834745f51a240bb075582fa44169524e832349062fbc49a9062f96b53c5f879fa30a6947642895194ebf334b9)
(b 111
(b 112
(k 0x89037a466a41d027ede4f519a3e9124188951cf52fa1f430fd44bb416d1229829dacbe3bafc1645d1bc7f1d4811f686112831462997c775f82fc15116bc9c298b20e4530f4452f814cbe29334df3a8418be5d4083ed9a6f8a26294c8307a17c5537d0f2c8d2409eca33e90b31)
(k 0x334391764e6946490bb4349fa8390627a3a7a9368113117d223490a4088ea852e2058a21f2548488c75173fd3b44b5c49898b4e2e439468e81a64e852a4813f51d78893936d314c850a6418e24d903071dd8a1470f19c5341c4954683ad7210f151ad27e9fe43c4c2f90e388ba879fe26a594854640c7512bf))
(k 0x24abf24e149a3c9cdf3d4933b4be34c739f67697cbf164a68187a9ec53081889eadf1fcee4d5255a52d3fd12ad050ae4ba142b949487174bf8395298876a44a12146d06d429723d8b2d75b840b140dd02314ed2fc45cae83a05163d8298f7473ecc54889aa4ad3125a3a529ebd45cad27a8b226a596fcc4da24d031d45b3b4bf204fead19e269b)))))),
(b 127
(b 161
(k 0x1212fc9920ca52ec7d2241478abdddabd11d4c9ee94a324ea720e70d5f912a906520e361f8ee318b63386f96c732251e096a761299224bf434435027ca220b71147ce41413ba662a9497e7cbdd52cf3d4c7094c35475f87ca3d474a5153ed72504a751cc7272888ea436aa94a2e3ca8e8f2259edb1221524cc35be10e8322499294bb2a40cd6a5d932319068f6797a1329d4e4244ee838fa7db1d5acd)
(b 91
(k 0x7a9068aa1244b44848ee7896a7094a5d91e83847b3cd12ed13295dacd2fc809d67a9b217e6536e0e688df2ed1e3e4bf8d9eea7)
(b 112
(k 0x4050924e49d9a1cd1353a940dc831019a9eabd425a253952f907b9f48968a2a11c4b25c7f1dc5b14c1bf773b8b6f71be1b92e2690641d4e7354868c1ceb46d9acf)
(b 154
(k 0xb90731f55e419126690749d3b1cced41483111aebe41cea2f754b3cf532cbd)
(k 0x712024c8fa449a27d9eecf334bd36c33e8a1b97a33d4e908a91725497ea714ce6259066684091c7d2f45e93265972a75dc1c5da46529727c97a6c9a26d86ca950929cf9344bf839741cdf276847bec773dcf9679ea1f3315c97e4494a06eb953cf92fcdb047c259f13115679726c9966d8db5f9cc22a5b4e8ce5c9b23b9ea479eebb5386da1307455132eccd37d5279)))))
(b 167
(b 136
(b 161
(k 0x222c115bd1a2e86a3d3b48453c9786a2e5ca22848a1398ada77094443857257c5d1f390a9849f2509b65292ea499a98a428b8cd54539454972852142622d9029ab4b5296229d912a7a4215a533062e5cb1c1a773224a9a0a9214244ab75759e72908c3d05235cd5d45d7b8aa6ef7)
(b 112
(k 0x4145062a80d148955cc131d3114170c24df3344168a8495e3ea4a66a7a63882c5d092e488b34b3710689f54a82972639be13aa51f61241d3b66d245890629936668959cc4d3347d2254f29e0e29e892a4852746d1f52760d7484aae8b92e448a94244b34d151f5276094e13a95d35be52d7f3452b4ed9b0d)
(b 140
(k 0x11eb937d2120c9729c0ae712d54a5494e126495c9be9b3042e51e7b9be16a8f6695b6092f272c433844ac4c14acc63b907304a619d074d926398b937cc17bd3c4ad724e94a2b9125396a12b2dae48f6081be1d6268cec15cbf3687526d72548fe6f82f4b82162295a3d1d6694ebb)
(k 0x1d5175c96a3729c14f3b8ba42bb0bb50952f725c67136a79125397e548539cc63a569b334835c92e2a4cd2849729d770714a57a225f9768ea027b98258844ae4a12c4c133646868a52ec84ae4bf25c892c60e10766abc29c713351eb9304972c62a7907129e2a60836a24b945d05455521a3312e4a927499224b52c49d8ae47b0612425276688ba6cbf2c642e1))))
(b 154
(k 0xb5090d05a660a627aa3a8097ea52e438be4a084da9ccd5ca424c8fa449ea15e9b274a7304b52b47d2566893a3067692a3aa52a4b169c241b5219c9092745cce6478fa5797e4e9233941d211295061aa4a42f709d84a5248a2f1d6998eef)
(b 142
(k 0x2bcad20e1574c9cd3756d5a5fa02f9053c2572588515a3094c55a5e890c9d4f4c53b106909a258a3b0969a94849be5f957514df484eb454d35c868c255a3aa6c22aa16597e24283a85092a5722e5be284530e252a3c972c4f705b529425ca9c42572df69aec286760a0bdd7e56c3531294b941d21698a0ab4b93e5b21179ca6b0d6f9412b4af264a9284b936612ef)
(k 0x50b2c792e43695e548a29d5725397a4b883a9c53a3c7f14c972c54ad3098a9cdb7b962a28f660a761766d9ee93c949b071699b277a94b983afcad1012e5b6569ea849be9197af9344cd0bb4362a91880a8450ae60e6099a6f82950693b44cd5681f55acd2e4bf485dec7))))
(b 159
(b 161
(k 0x223073d4b134c2257e839f2d7424cd034d1e54c25114e94e7c9070a5478eea1c251ba385353a5695f090b13b91e57a2e5395b0d9cb3c1433bc455a0b52259a6d91f0d45ca56797a5c97e7c9eac7)
(b 175
(k 0x4252d2128db3e830d75d9b6849a626ca91b4a5344836797f451766384dabc9d2e4bb2a423ab48967b342e5874d90e6882e59e9b36c732c48747a9f21087679125f9f26d85fd2d3622ab936ccd42576a7)
(b 140
(k 0x29d4a6bc0493a4a40a9e8b97237ccdae83a9b6b92bcd190a3a08f52973212a44d1c4df29cc12254f52e02404ad344a929cb52bc12d5e608a640b34b10da54c7413a6926d72439825896aa5a3e12cf)
(k 0x16acb294c7334424cd46d9eaf14ebf043b3d1e5fa362ed9a6398258cc409ea148487334995d8f68d982589b7150cd6781b6ee7cb3e72a583459f0593a627aa2a27450e1ad11cd013e43069a368ae3986695f432948568b3e12ad))))
(b 175
(b 191
k0
(b 161
(k 0xa6a122467a3a7b91ea936c8e9726ba12768b9224a52ed436999e1cc2a612909b75b5ed6f45419d1284d0d1705fd04ce18e2f4b6c81d572ed424ad4a45c8c65db64bf1c2d336c7694a8aa1250a968bb3e8ea7334c7)
(k 0x84b44832a4db090b5d42bb34c94a3a22f214b5151b6b95d9c23351d04f0dd214490e8a9365d843d3cd166b3c67a8e6593a5d99a4d90e2474f21da28ec25da2b4bf0ad6b9b6a52f4cf10954929425b650ae5f2a7)))
k0))))⟩,
⟨(b 127
(b 101
(b 76
(k 0x4052918525274385053990252916ad25a7ca4a3c91adf10520e026f9674152d555f2fd)
(k 0x8d26480a6292ab4f92041cdc61b839974be1f295cbcde15b513d822f2babd254b49d234ec7b0831ceaf631f29d8965dcbc7efb06f91d323da143e6024c9be1cd1a25883d250221a730598892207e73419746b2028ba0a07b2f16453889d6899bc8156aac308a24694a524df4a5594048a4e9013e5fa40846b7c612040ba7f11a0e4a93))
(b 110
(k 0xe6fb134631a4851ec6b22610f3fab4fd8281f19c7b7dac42147b20d2f569053f4d24694a294690e6831bc8d1edf6971277188988d061a451184fd7ca4c11141a35be4c90d2646912c937e9c248873c35014fd02ab)
(b 155
(k 0x1272c48b2ac2b49112d1649c4b49891204ad558cf112ec15afb415160beb9499220de533f5565dbe43490a2033b2edf6978ad4ed11205253850d5592683)
(b 74
(k 0x1f645a0c7b11c7f21420e627ca4cbb0f97e92240a52ab17296a9270a1a5590148849a64ab45d136f837a45890c451504617cd2c7c8d26f8628986fa5d0a20c614a4df499223e4512044be1adf55d74525292e63e15681489fa3c53559491144617c8ab3f455a26f93ec58df655c35bf27)
(k 0x4143d03f8fd6237a44692ac930f94b9564c8d2df099268d25599c15a7da44671a52e6fa264285299d264715649848ab5165d97c3f84bab48b1ece12648d2060a41849cb26fa5c2c95a6fa2c83348990835dab4e12050a4052912786a3634a2287b7c4ee4e445276fa5a44d0687ab55653)))))
(b 115
(b 112
(k 0xde368be3f8f47b020a971d8bf6992a443fa2655a0e878294973c47af92ac3c47adf1aa55a464e532222850d11341c45053e64aa0892be5052ac834b92544d294ed413e5e20ab80a0a3d17c8b24dab030f17d8fe4b8da348f91b47b82aa44c5f29493b2860228f01504a3c7d0348e0a23e3d24c3f8deab1a48b05f4b9563f916fb28622e3)
(b 167
(k 0x1f2b90fe458ce7094a1ec9452a4a1ea6270bc47ca4a3d97252814b112471b2537cb9a5a422c2a4ab2a8c9541094d561a929f2f1939944ee1a1414ee429ada551524df7ca02282dd44d294455915197a82123354bed2a4c9d230739fc76359173b92c0c11adf78aa41ed3a459265593b1c246a22408eca51745297cfee3)
(b 172
(k 0x9bc8d4b4fd072ad0f1e26aa3e86a4a7c80bedd7cd753b90994256ab6a9473553b90a969fc0ca910f3f94243d0347d2686b8c0f4fe3c8f6358c27887899c6b1847f2443f8f4df29486444970fe498c35d304a52c897484f10c2c12ba6eafb0537825cfe78a846939c93306460fe55c446740ca92446137e1b27)
(k 0x24a81889fe7e9213fd0f3f5230c250903117c848c94971c6618694ae710540a06123253f448526b9445f27f93252b742232720d23929c22426f819521431140cb4a4e5ca0637c852d5453121e89a469bbf5f22267f2ac24dfa308d72786bc4469132ac6926437c0e4a43c1be4aa0c4df21fcab093b3bc61adf))))
(b 112
(b 111
(k 0x98b8c971ac1aca671a1c3326c1f32751c8337cf72986b14d3f17c833ed3622298a523d20dc6759254a5130f1a1acf27819bc789322e8924190a93)
(k 0x4bdf69b2a41f888b845f1845d415267f2848514cc11ec3c459499061e9822982fa4c3d20dc642922870e7419274bc3d3850aac92711193a82f9434e3508496cf015050d4c42a50671a072902998e4e3d9767c9071f8281f8f40fce6458465dc0c6b20c7b24a418d29b07b8694a37aa425367a2a6286a8207e8392b8df697))
(k 0x49bf5ce6f029be4935087a549c27f1e20badd2f5011014949a813848d1a52e8694a498934949b1267e87ea514c85102258461f9064d94a973faecab)))),
⟨(b 181
(b 112
(k 0x8543c499524494a14a98aa4ae81a7c21e7f4044aa4d0b4f9dc8181de12c721495499722594a2a503212429125c9dca53785ca362b214a505c84b053ea72328682a49e89394b3829358198612942a2535254b38484a8da3bb1d59434754cca519a9ea9a84aba5494a1266d1fc914acd420d4a449665392a3ba128527602b1)
(b 126
(k 0x216954b503474a54353d)
(b 161
(k 0x86aa459859c15352549d5897e5db7d47084a1415269278ee3354f4250a892fc9d58c2c215092e5625da2e52894ac50b2953ea7)
(k 0x4d5565393f0115b538b36f85ca7cb32ad96135beac4a743d0d19a86cc5690935c96655976176b95394f4cd35425634d80a550540c598c71a48d1be1286842c256940cbb4c4a92fdbe0b159a2d6745c9f8585cc3c4a92666aba24d4a86b2437a1a3a98ea72142249527a664e8ea334959a94a294a129c7742ac602a3))))
(b 172
(b 193
(b 115
(k 0x63a24650d606da796d0f21d263ba542deb29e97682a4298d1cab15b50871a852a66a6252cd49296e45a825494a44a6266a66851520da3aa84a91dd5a5c91ea6992b5)
(b 91
(k 0x24dc74d2dc5d9265288b9c70d24ca55ba62850855996e3693e55a664499a38c9350d334c48d3355a5f85bc1473214912fcab52d6424d6ea19765f94a56a633514d4fe0a49a422751e55996b5)
(k 0x2b46720c9b15c8f204b51fcc9054afe625c8ee559255b90a56856d5959956951e49893693956ad042d3e16485514968e8baddc65aa4c2a55b42cb50d11fe86499dc5756849a96ad4fca92acbb4a91e0ceafb445724d3f2956e9f)))
(b 115
(k 0x4954351e536928e49487325479b96e9088c89ead24b35485471219a90a9ea96b7a796b0b4c459d5321e52989920c79acc521a195614d9aa1cab56c8527c27e873140e9f0f2a654cb74c6869ba6a2142168e9a96e51d354a96a9f06d42ce32aeb29a96b53ada0727)
(k 0xc91dd274c4870c94a97255a9e43c5d0322e71a4e43a9ead0953b9464383dc5d0b24cc129d5a29f254fc4fc6d24c733b90e3fc5d212e41de7f271262634749d5a8297e53982908875ac3e869f049d66529a851a14952de4aa381c6874a8cf530cd439564aa8f3f2d49f93851a4cad2dc7f08549a1c25493a191e51a0a9fa9e2ebb)))
(b 178
(b 121
(k 0x142e5494a7424cd2cd2745cdf5f56b2744950945d0e255839f99245d4ecb12b66a369f99281ad4c3)
(b 115
(k 0x1dea52b45698695a8249dde8910310fbba56a7881cdd2b4954f42d64ef4bd274255a2b4590cd5693a2e90e895aca44169e9792f414ef938cd95a6e92a06df02a34b77cde4a5a98630d5b718932541de89255ca9c9be59a15210ef4e51290ad44ab0e9f0b)
(k 0x192854a8e6b32fcab14e12a8543a4e55ab41de9e85b0c12aab568ce3b91e15b515fd4f1dd6e14a59add920a55bb44cb54529274df12aa89666f91261a6265ab4bf06d599225689ea154a65ad50f2b14e608774ad5b42d5f206a724d6e55830a7e87daca7089a78c265d64345ee54a128794e53d0965a155a2b51b49d0f11247cad0b3bd6a9f)))
(b 115
(k 0xff15b4dd0350d274adc65ca4a25eef43cab4ad2741666ad27429ef79e9fe84895cc4ad105569de8999a06b50a7cf47b1dd057b9fe61a4a0794a9872f43d274861281b7c3bd099ba56718ef4ae6624495284a52a49d0ef9e9864aa24bfa7a430b)
(k 0xb2ad49b2aca137c415ca98ab49d2fc42d695c853c0d0961a622128729ce54c55a1565b9ef4f38c3955a559930b95a1e930ef92a0695a82ada12879034154763d095bd0f0a55bad4b9a1881d0c9356d314250f3be9e9f09f9a6527fa0a98a129097ebb))))),
(b 136
(b 107
(k 0x1093f423ddb03037c268eef172103092e50540d013351f1f4fcf30b977a06eb1c284a2a7595779a0a749de808319da89c25033ace921d054051f17)
(b 117
(k 0x998a9fa8ca0684aaef751c8ca2284bbc709df373cc279de3b92e4384cdef153e44be128aa225cbbc9747c7c1338aa068ca631f7b9d27c8f37ec9c47a569fa5e819deeb)
(k 0xfd2cc266fd809c2508f24b97e4d96693264af04b8f27524ceb5091a3f9225f8f7093a85ee88a1a4db340ef1f3ad3243943094045f57b7c55dde4546da32868bef709ef33ac25e1aef50972cb1518a9055997e6583d9e48f21e02909fa06543acd15047ace3e9bbbd2f38ceb3f61a70837d0ea12a43fbbc3cd01508a93f8df153f5029d)))
(b 172
(b 183
(k 0x132b72bc7f29c871363d92643942bf14e0fe3da94a75ea2a5c91e22aa72467f24c3fadd5243b64b302057a4c9b48f538875096e3a8499673d23c4f4450d3a4a72fd1f22a814e8599fc9b29c8f1433f94e479ad4acb)
(k 0xa18a966732be3e8f4fc6f40d4f3cc7f0b781891a945f798de0f67923c732be3e70d1d1305bb8cb92a47b19d26439320e3035ac3895e549ecdf14d432ccfe21ca9274992e4b30b97f966a52bd1f3716e1c6b729656989e69b90e5994e21e26eb))
(b 154
(k 0x132a72f4fd0a77bae4f127449dfa76a8e84898a12909e69b965e2b308abdc8d2f54e4d87b9ea7fc5c45dfe81a1a6d2e53a23c653d4bd1fe6d49c22ef7538f64ba6e9393613788bfcf53b54749d1e595287f11e4b90f173dd373cc2e672869da799e27b83b67b1723d378196e5949d66cb)
(b 163
(k 0x8fa65214644ebf44457a8f9ee5abb4475327b9028989d869fadf0df8689d2949337ca7598529fd525f9722f96e14f252fc7f96e7e902888c6a55eb641fd32598812d52524cb73fc7fafc2b67b4396f0d50845e8ef719ceb53849c5c599fe7a8813de2a7f49d4acb)
(b 160
(b 183
(k 0x166f11724c5093dd9a899e25494aa73bcbf2bc77a2a4c9ee89af4b70f5438851f53f1ef154c40da6559a1d4e2571544531495135296ecb)
(k 0xfd2f4cb29d4737d09222bba8e11f15466ce43afea1a9eef2dc1e4872decf0314e8a9267e97a454d93f90f130a79f93119b152be268ea565e96eeb0a398d4e4992e43812ecb779325350ca39ec8713f8a9def73f819b4784cc444d1126596ef2a4a10af44d9a52c551f1f))
(k 0x3c5312e48f3d4a12744ea4e7b9c6fd21c47ace548de2e4b593a6e5f94a21298acc790599b53a23d4e43c8c4256688bbe3ed93acb7))))))⟩⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x260000200000080000000000000000000000000, 0x40000000000000000000000000000800028ca908420004000000000000000000000000) ∧
    ClosedState 279 (0x260000200000000000000000000000000000000, 0x40000000000000000000000000000000028ca108420084000000000000000000000000) ∧
    ClosedState 279 (0x4060000200000000000000000000000000000000, 0x40000000000000000000000000000002028ca108420000000000000000000000000000) ∧
    ClosedState 279 (0x80060000200000004000000000000000000000000, 0x40000000000000000000000000000042028ca108420000000000000000000000000000) ∧
    ClosedState 279 (0x80060200200000080000000000000000000000000, 0x40000000000000000000000000000042028ca108420004000000000000000000000000) ∧
    ClosedState 279 (0x80061000200000080000000000000000000000000, 0x4000000000000000000000000000004202aca108420004000000000000000000000000) :=
⟨(b 179
worker1.2.2.2.1
(b 187
worker2.2.2.1.2
worker0.1.1.2.2)),
(b 127
(b 107
(b 175
worker1.2.2.1.1
worker2.1.2.2.2)
(b 110
worker2.2.1.1.2
(b 116
(b 93
worker0.2.2.2.1
worker0.1.1.2.1)
worker0.2.1.2.2)))
(b 115
(b 136
(b 167
worker1.2.1.2.1
worker1.2.1.1.2)
worker1.1.2.1.1)
(b 121
(b 131
worker2.2.2.2.2.2
(b 155
worker1.2.2.1.2
worker1.1.1.2.1))
(b 163
(b 136
worker2.2.1.2.1
worker2.2.1.1.1)
(b 175
worker1.1.2.2.2
worker0.2.1.2.1))))),
(b 163
(b 136
worker0.1.1.1.1
(b 132
worker2.2.1.2.2
worker1.1.1.1.1))
(b 127
(b 175
(b 103
worker0.2.2.2.2.1
worker0.1.1.1.2)
(b 160
worker0.2.2.1.1
(b 178
worker0.2.2.1.2
worker1.1.2.1.2)))
(b 136
(b 175
worker2.1.1.1.2
(b 159
worker2.2.2.2.2.1
worker2.1.2.1.1))
(b 157
worker2.1.1.2.1
(b 130
(b 175
worker2.1.2.2.1
worker0.2.1.1.1)
(b 160
worker1.2.1.2.2
worker0.1.2.1.2)))))),
(b 136
(b 116
worker0.2.1.1.2
(b 172
worker1.1.2.2.1
(b 144
worker1.2.2.2.2.2
(b 130
worker1.2.2.2.2.1
worker2.1.1.1.1))))
(b 144
(b 112
worker0.1.2.2.1
worker2.1.2.1.2)
(b 132
(b 121
worker1.2.1.1.1
worker0.1.2.2.2)
(b 140
(b 116
worker2.2.2.2.1
worker2.1.1.2.2)
(b 142
worker0.2.2.2.2.2
worker1.1.1.1.2))))),
worker1.1.1.2.2,
(b 122
worker2.2.2.1.1
worker0.1.2.1.1)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1.result
