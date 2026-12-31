import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

-- Step Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1
-- Credit: @AlexZander-666
-- H1 := ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 113) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →     r (Fin.ofNat 217 106) = false →     r (Fin.ofNat 217 94) = false →     r (Fin.ofNat 217 100) = false →     r (Fin.ofNat 217 97) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b34e0f08c31ae9c6040a1185bc835dc62aa559ea/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.lean
-- Checker and generalized closed_to bridge from the H3 proof by @minimumnz.
-- The lane checker and its soundness proof originate with Michael Siebert.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b34e0f08c31ae9c6040a1185bc835dc62aa559ea/proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.lean
-- New root and certificate for red 97. Extend at index 217 by blue.

namespace OMA.W315Red97

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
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
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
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
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR : Nat := 0x21002000000000000000000000000
def rootB : Nat := 0x200000000000000000000000001e410400000000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 115
(br 134
(br 74
(br 76
(k 8 12 0x4bdff4d0ff27f5990c144fd1597a4a83ca449c7d15f455496a31c87d44a2bdcac838accf9a2abd091ec0484a4e2d6362d4fe20f211530f46d16d720a4690215305909451f6025085d15e45bfd627507ca2d6221e8dc8c44636f90e645c1c7b5488f55a0c3f441916a9088a0d52c72f81c4aa3690a849ec7e95273538458bf2f08d54c7c4064640c3d0e116a92022032f7f8f940ad4fe49c8d11aa912144552222fb41e862ac8d286c22d127978a98d923226874b4242351643ac55ebb)
(br 71
(k 7 13 0x13b2b03e24b131231f84aacb1a3e3a51189a2c2369e979fe455251f3118991122aff11707b1abc1c5133f5117c96615f151622bdfa88be43d838ac4fd7dacce60b57cabcfe4a4b32c47c93b45d63251ec57a5a1f6b13e64a88aad2f2711a3ed62444b159b1c13538ab2b325e0a10b290ab59ac5fa83c3c5396a4ec9dc160e8a8a12442bcc6418af3ad1ca68b542cadf31b)
(br 66
(k 8 12 0x48c6449c893292720c49d2f7ba36918c9a450883a430f1ee8da455241c38ad490a2248aa4d30514206f1b63610f617ea84ba1c511244d2f90f91b5562450e06f418fcab1590f0b33e52287bdc1f4b52f8e936c6c41a2d5241c1bc735392c43aec8db5ce20f78f97687d0d2f0877cc6c978bb22e7e21c8b8da1f0731ac4509350a19abf447cff5da1f078490f35d3a4fd292227ca45ee1173dcd51117648be63681)
(br 61
(k 7 11 0x28450a044b67e938917bca454a37050b312eab4084da5a911d2a11428d16624556819484ea049110e25c5d9dc4d3a902a17cbf435c7faec8b9fa1e4848b2ec23f595dc6c566870f8284b5525aa5d1b109314fd5096a54aedf30712149d765999a12eab29d3a28a3ec0453556bb0da25c6e83a449797e25d363e9a42ec312a843aece93ea355311)
(k 8 13 0x2527522225d42810fa8087d30882c056a2bd428d0fa418ea5597d157351c83ad145790e3aa44439f55220eaf2ec43a0e9731841d5e834ad1ab120a2cc488fba1166af1b5078881c8838646d5490731cb44b8632ac31a0c4b9d68e95c649a9ae3ea3562166b1415425d06d286244a6971519aa25fe446022975b4fc44c6e0a1627515e6b2025dcec5891a6d12b58a2211b5120484daca6176b107540a7487abc26c57aee6a88dbc4d69a5bd2791cee869713548c6b3a8871cc972229d4090f58acc1d5761563adaca612f2b1521d542912ee864b46528636f97e86f10922d629746caf04265290a5e7ed708b9687ca5c37a2e7e3e6369127e2bc50cfcea2127fcfd1a0d46d0a1dbc7fcfe12975887f9532d04b93709589943f52ea17c858917b1cb622bb24a48e5225f6b26d1b82c3e0e71)))))
(br 78
(br 136
(k 8 13 0xfd1fa5908f50c7ebfe5620a44adc7da268fa5abc96845c752d25a92da52e2729ac75f222c9a9362dc99a588badace5e1f7394b62e2db4b20c97a463ef7152578831a497add363e4b72bd1e09ba5bdcaf2a5124744ae72489c47ba8b2510548e5f0159b1c3de9a43963101a1ded562cc549667b1fea7ac62ce5eabad8132b77bc942ad662c9c43de4a898992ace29113247c0696334b312e3fd9a406275b1ff4d07f20c935f93589be6572723e10af729c5495f5b44862a8a08593d14c54d47b6910a9abc49acb5f20fbaaa4478c76471b)
(br 131
(k 7 12 0x829632520b217d9050ca7fac536153053d882932fb23b3b57820d2527a5c829bc5486f58d6d173f14e918acc1497c8d1648c53a8705475370f0509d48522c5b49e48d342350a7ed656228e51672b17ca3a2dc6d2725661ea922e0b1b)
(br 126
(k 7 10 0x75214c51064e519a28514e30924719b285f2be7112e83429515664ab10ca46de207158d1478c965a4e42c65649e3691d1542f9202389091ed4210e91bc42d6756568a84a85f251c3abfc4188f34cad621548508d38942ab2127521d0335)
(br 91
(k 8 12 0x47d2b256414eb4b12b07535c8d13a5abc52cbdc96260f99ca4412250ce6969dc763e13b8ecfca92b647539a5ace5ef70f98fa460ff1f2972f7bb1c7f89dbdcff588c71026305542502759a847a6492a5e0e339494ea1ad328131e3a4ad474e49595b4ae4a47539b898cada969594b4ac7e23b4b4acc74d05a95e399ae56997cc9c1331d9f95211d31932a6a25ee1ec22656a982848c74489632b1224e51d20a5fcac97690b1478a6944995fc9df31b)
(k 8 13 0x12731c931278e845bfe9a890f7a59215498a4064eb324e5887bb15279c8fb3dc93d24a1a9e4256ca778cfc3c4809ff0fa18598d74b3ee4f23059d2c4bd670f828fb20a78acd6223f4b15e5a94535d63277c8f114e47bec416a67d8f12461ada55318efba19fc82838c15564756ac5036bc4b2a3a39a38d131c3ecb6b3498a3bc4f940c9d332508114244c143f90ef954850be5623dcf91f2a90f1918f721df28153882a2458ad2135afa3f052fc38936b1258bf425f60b226a5c44ea2d1cc64dac4bf93be51e10536cfc40a24939f6b58bf1748740854a12fb15e4797f2749be429642c74b17891d7cc8d331b)))))
(br 90
(br 76
(k 8 13 0x24a757bca4839671d1298f94d9583aa0277938bf27e2248ea029b7b9dc45498ac5368b97822ce2adcfe0eff09b2fd5225caf5992746cff3b90746c87a365dd44c545c8c25e3d808c505c329126297c548ee315171309b82c04ce15e62936b3097628fe7722ca93aa4c4490a1fcbb3686b1cc4bc7f2fccf1b3b952b70752081699c755f8bb84925524652842ecd6719493d33420343449fc7c9257bb14808718d90192c9c2097e20e6b2feda2edfe3e50195ade3a81)
(k 8 15 0x3ec2c5058f9f6971f212144e1296a5c9a9f284abd023e5632716640c3c12f3ba2c93548772fd420f6469dd362c419cee414b13e5169b1f2898e2a147c6c2cdee1596ba56f1213011167bca51a1368b08b5087747a5c948a178c8d6224c9744c56d2e598b19fcb454850936719fc6e0ae910a2252e5254226c22a2426cfab1085a6a84da1769b17e5d87139a84ee1d4b124238a84589ee44e721629dc9e4a974084057e7f24c971ee2ec3b9d60a7c902a154adc474e226c7fa5c4587f9d53647d2f6f5d81dcea46a6c5b440aec74d6cd7949f21ecff2ecd782a3a97126af1054a4e251c8ea529b23a474e35fada2e7e11ea6ac51d13f4d8a95b850c7527058d849c161f07))
(br 98
(br 76
(k 8 13 0x91b2a9a4a54d2690a139beacb111514fe4e87ca47b6917e4c5f24e6221f2f72fefa65049c6ea241e4241e2305094a06a21eeff9883dd128a9741fd523bbfc32a065e04865697829748192890aec47d06f719aa8877235ef2788aac134851ee9110f439ee3db48871ee3aa1e38db497d6c7ed247ba3a878f73a8811c523913293f23a88bdd0f82acc102bb0bb32a564adff27a8840aec979f85d923058d87c98c32a0424536b37badc0ee4099c734292e20d160677fa043fd0245a5d76a1)
(k 8 14 0x733c482adc8f0811d9165b91e0ba6724a8c9d566970f720abb0ff7ba5d6e9b0ea8787b23e22ab0d622d5e1ee52e2625a93d147bc76b6970714291249cf74d11d7bcc5568d20a18dee11e879347b87582a5d6644410f97a1c9da3705839c440adc41e0a3fcea4451d40a3d5e911f251c8990648ce425e679ca56155231b12b246261b50727116bb1021ee696883c4f7459745285888910e33110e81043d6c4d90a8398be44288510242d6cbe122f733446dae48a1ce2061a69a48141c45fa2365d9ec8508b2ec873d90a2149b5b1f288a0a21ccd416fe2533f46eb67183aa421d7e3e5132bd1e1741b477a490541d344150689c8412cc61551d409053b9c56e46c1f3458d84795e91c6eb671838870e39525e5f9d45595e5f8bfa68a3bdce243be5faa1))
(br 102
(k 8 12 0x4148907525705389fa972fc4d90646ceea71164ba2a1072726da21d5254444bc14e2ab0f60f69b4ba2a1330f25da223d1611e1fd0a2ec144da641c4d246d327753a441775b44d0a0878abf6522142290e38ba42aa12fd9a8851fa3f50b294c82667f1b11b8c9370782a841c51e1324f51e7126e22143274adfa142fd07126d32143354a5fa6d9f89911e11e7738a144cbdc50bf66214253bf6464144b91b3b8a145c6429ca1428eafd09fa5cee1f49145a6e0eb102062afd22a999489145e220ff44502e93f66a2368791b0ff9fa373943ce30710f94841cfe422726d20e551d4e220f113ea660aa9)
(br 70
(k 8 14 0x21c5f405491d27ba0c8892944722a49112633580afc4a46a13b9abdc94afcca22221c6c48bdd0aa71365384194e714284589731d1f5b0e9848fa98a0ceab10ea20ca742841e33650a34514f310a2369d56221220ca9488831c4eb650979f491a690f1594885514550538245fca453ac66210680d6cab849b47b83210e94aa48b9888522e127b9aa844b87ba142e9fc975384ae365d1ad6e06ae9164a72221dd22970a70c88b3e8bb46c8b48c1d6246c23b2197adc8dba422e36878851ee772368b9f9ec57a242ecee5255b45c1d4246c41922b73a4485ee8792b10f59d5f95d653b8d8e916e7490f8dd34174938d96f219f9ec3a468c4490a221ed64aa444fa8916e888ee1ec96ba54e44a5c486aa29d765649387c1d5305)
(k 8 11 0x47c944992e47a0ca71664794e29de28c8d44790f5393442429e9a11e75b2d16327111e495e28c843d66f722d263dd0f539f44d89b49cc71070f17e3ed8e87cfcce535113e49b24c4f5e288a62998d9194d4444f948d55ee2cc599dc870ca196b65f0524d8fa710a216cbe8345aa498a8a4c9453dc877ca522c461425459a8979bd233fcadbe4409f24247d58d94a2a1206d58cc509adcd4e2132e915638bdc9196331df21052e58c7136ac50621eb11663ba6484a054ea1)))))))
(br 126
(br 124
(br 74
(k 8 12 0x8aa372b47c28a5d294818a9552eab6aab4188850c563e081b6ca60ec509a9355fc9e36838a52852d20a22d422965ba70bb50927599351222ecb54a7312e5d92db494b93d3cb6a1248bde3f491419a8e63cdee29eb126a52a8499a4e1cdae2842ce44a19cd77090d7998875bcc8ccd77078f8155a694b4c9cdff2b0f22ed512574baac7e2215f399f4a08e62ee9f2729e31a4eff0bb50b222968b2ee9e1e48b1591f54ac139c7e2a20e8320e1ee2abb91cf43c92b829665588d9ae95c153a10a499e42963683d050223683d04aca82a54885dc1c5994a8a9338394b8d9cc5550e2ce9641e7b23236a3bdd8221d074245eeb2555695e612646372d23e7b935294f79d907a7c156325)
(br 98
(k 8 13 0x3fd235fa0b2b0f7888f78dcc44a67a0ff4cc751b98863d3f98c6c9e879408992a6631fb697c82af24160e4467a2fb1109350c6e622752b13a4ad431d1025990554855c753a415431f13154849cc5431bb6846d7e82cac3de724e6c31f23e88cf6fe7122221d119191113a54afc8dc16561337b9dc3b9162fd52282f752c447b97f1b988a1223550fa2854b3d0f78887f8dcc44e5ee54d2b4ee4e9f92913b4ff0f318ddb443a0a4f5397bdfe3e832b252a521431f14b958f798bfe3a0af5094b2b05fc74a550c7e2a0a15fa0b2b142528a593cc637490f220a79788b3408ab2cc83a0483cc53241481049d5f1b41ca34120e8dbc53b25)
(k 7 11 0xb0c251b2368388fa569ec1479b08f7608b6bcd394ad629d28a1631f13999c1cb48912c49fa9c9623eb72c64f1b4e91b237050f27bb048112b8d93b82ac54a11b536aab1083cf4f24451b7b8798eb2d58a96627d093afd0520b1b95a3e47d239e836a0c2bd074914e41836a6283526c62f14eb352884897829637ba0c2c656a71ee11f1bad88dbdd4f3113f41829722838f8bb9183ca0ca78acf50aa1)))
(br 99
(br 74
(br 145
(k 7 10 0xaf29e59cacbb12b3490f0ae7b5290f2ed1a2debb9d887a36523f0f62c57629e93cf525878a9c46028708fc25d22833b15e58ca64a29aa5809d442515748285168daec456363da0e7a2a7419287d057878ff534ae0299)
(br 57
(k 7 11 0xa5ca4608fb578a0a52fb11f3b84c9c465e687cbc41845d2e1e5dc7c4f5252aa9ea2afb9388ad2c5a64a96d0e1e22abb43e3f350a52bd19052a3c777dc264e22abb8f943169a0a2b4b87d241054d6aeaf8a880d3e2253497d1ca7c44578af2a69b157991128f4b223278f809347abd2d829114cd3c578ea4cc9e1f2b)
(br 123
(k 5 7 0x4449290679a931b0f71f14a22e120f71f4b4a1941a5c969f0f)
(br 46
(k 8 11 0x404455773b10f1e719589334d0a93893d2654305256455e64fd2b8d9091032787d048f92f809274beba95c448794346e4a545112ee3e4048aa36f3978a1a3f2d4961210152a9b2f1628a89952d04ae94195c464e109ac8bea056ba0bcd2b9de9c7d88f22b350835791ef3938a09d42a6929fbcc579354464f2b8d859a2b2517709256a5c9e1f7b10195a5e52d2b2832f15e44656fb8a94b27e80cb426b4b59a872526a4c91582cae1e43d0520a265059ec463f4f)
(k 7 11 0x1154ecfb12b5791e1dc454d68f7dc9c4c9253a8afd2445cfde61061d2e6571b0bb8492d07b25406b22877f14b35a3e4f0f1e680a5e9382cd172b4bc95bee2a20b2d297290ea96c04478f6504aacd4ea505114ccaca58a6cd64e2ee5a8088f13fa5acc9ad0e4a1acb9958c61e26a52c15151765cc4422a7525705b0894c3e5aa38c4959618a8b98886e3f4f)))))
(br 80
(k 8 12 0xad8ca5260a6d11f82a5c2a49a26507150ea0659a8c5822e43069a1c4b932cd420eaa752c6418e3053688b21c8e91d4f69a4388726d24828c11d251a68c143a0e2a8d058cd64e4d4ca23b491278ec04ea2a449916b311d43e568fa5e0a9d04f9791d2046d3791e0721b5621bd02b325d721e2b30b240a5c9aa36829b4e20b29711a2e9ee459b5068513230a49cad1f82845bce7a46e5e26ca6a5c935c8bb22ca68f3979ac79932793de02a5)
(k 8 13 0x971052152e20af120447e0a4ba4698c45528d0bb3f8851dc8fa5a84c14794b897c7446cfa35d348da1f0549a9419c95c45013f841ac420d6220e23054b91d53487c15261ac405f635cd54943a743a8809f5324047d458670de8103ad349991a1e9311f194be8b1251d56227e8fc660a974e83e9d2ad97c5493a71095c3d264b95f4753ab90930fa99588f12e54a2053b2542acc238529de462ec54ba5150444a55cc764610abb1d6723f8f84cd05150a92e4f629e7b43846ae4ce1f0b9406222583d95d4a3f87935052c948eae6473f1013484f68f438cc3c20a658c840a142c9067b5c8a974c7cbe1052063280aa4349052050ab910a0ea653da94fe9b07dabd824650120a1c519404f2b32bd3a1024166b2512e25d0ae91194e966989f56217c36840ac4be7d21e13a6535c054a8f)))
(br 89
(br 149
(k 7 10 0x1152229ac7c4469e8f93593915127059f87d9033f2969cc7d569723e1ec8f998416d61f54b1509953d1d8ac8c48ed640c7e7e8b1154448acfd16415291273988f1bec715445f6132bf26b2f1168acfe46af10563d26172958884a97d4a13a73097a54be37a2ec60de9525225e9ab916225e972314a287055ccd69e12f4b14a2966b3d9394323c2bd4a26aa53ccf44c9114d50a2ba9ad454b2f2c6630f)
(br 154
(k 7 10 0x5263ea1087cb573111723cd0f60a044267a9298247ac480887bdd23849d456cea14f0f0ce6f408a8c440baab87a05721d4815482551625c8f558ab53c3d62850a18f89eae5018882e67a92c3d6228525404ea0a0cf612a11e655a221cd2384a5443e124be3b0140a74214738789d215ee23d5e1e69525e878f647c0516a5)
(br 159
(k 8 12 0x913bc7c1d54124b05aa9e62e460c963b0920ab19414c6722ba8548c102853d9375b8ec642e84aa44f3588932dc3b92b233a88a89b8ec8cbe2c5051d491c74f337899aac4e5224153979beca78a7c1479ac4b699cec9191d1af4f8291d4162b4b8fa5c20a971ae762723a93282a5c20b392da4df6af0476332f7b86ba7325129bdcce0e41482a3a40a5cbf26d4b8f91d91a2c5391d4b9ee12340a5d3624697033a5ca72865f408a752aac4a4a7c96a641e6691a2ef622c459bca1879298dea71562055979882a468e96caba1a5e970f)
(k 7 11 0x5b9264748cc1487a4cea9122a5f61e21e9709a918ea048f9278a89387a642671947c52d262e6b30f82880a4a494c5408d447e97692e4808932dcea4bcf740c9e3a9d16dbe887df4ea2a243d423cc87a3f59489760a2964dc3cc515e39a044161e49d2579a3e5d4ca5423e761228f7d8a71bc7387882c7c1ecde52d052551f0f45897a2d3b25e0ca8f93bed5ea5))))
(br 84
(br 154
(k 8 12 0x7888d3c503152626685f8b135d4f3146882a6d4b1b29206a8d11b056683d88aa9c8a8e6e24548594a3662a10878d90246e222fce93291b1753f2229782843e629f99c5967e3c511988f1206471b42821e1ef112f0512f114e8e911b88c154ab922224f310f3989942865e7b843a8443ae4f70f0d315468b926d4b0122a48e364044057252ba4ba20a4f622971b4e21b50a07b917494a51a3aa8452a2b0112e20c5ca2b0f9e8593ee02b9c44f695)
(br 149
(br 78
(k 6 9 0x1073f5fc65634d1628d8b18cd044f4422fd2f1e695a78b12fe4f110fa46c5bcfcf6172ff47c7fc65114b888ae54b05)
(br 56
(k 6 9 0x4652ab2ac4465623fc4fe33234aca40a2cd628974ac447f91b22c45cfcf643c1633f87a3eff24ca7c452f05)
(br 166
(k 8 12 0x4cc5da1f6308c90d2e28278975233fcfc52888c158a2c43d8c52b2d22227693c55e619e1e12e46af1ae173119383da3e1fe7f19a285f8ba8598c6c1270fb1821a5c3c5412e9419c9fe7e1337fc451f43e5a4648abcd0f5784298a2fcc4252a15b8a149a231510a2652a82ad6414cd2fcce7b8d8bc5b97e24e5e878830f63bcb4675d90f21f2d0a09754b87cfc126092ec6cfe0ce83095799fd5e0fa3b8a128c54429234a97c3b8fa20d3242a943142ea54ee5f9ed160310a12e4d13f4bae5013e878c14e92e44595e17ce64fe46bf4182e60a8d07320cb98da154e25a57c8c74932a525c8088b889ed2a45)
(k 7 10 0x18a6bcc5324c5e71122a5254f5152f050a2c54b129ef182893abd3f0999fc3c266631ba090522de41fe1e1fcf616f2944662292a13c45bca42e99b118a8b70b947c62219fc1fd2aaf5283f9ec2de5288cc424d42788afade5231457a5623150b79689557a945e2328fa2b0526280a0b112227fca48b63))))
(k 8 13 0x3a4f14e44e5d2a4ac2255227888dcbd3b988c503b9a632953c69aa514a7492a28b232468fcee32b10a4a0ec58a87d05d8aa36c59888ca556226c1d2d73e90f4d97c3dd8a3dcb78c845c651b74a0c8aa329552d041ecf78c8c55961e4c4952fe2a48cab20e50d238cded4b246b2c6e9a1634531428441d8b613a9629538ca48ca3e41c2e9ef190ff1f16e49d55220a1a4c7de62c69dc667253d5947c2c5feaccf61f05)))
(br 145
(k 6 11 0x444af222a099b0f22b3f10fa69d4928e9a6ca457a642969a9492987bfc052a2d9b3fa6919265354a62b4515e4567f3b)
(br 57
(k 8 12 0x5f91ea1132a71622e41ed73112c53a4590f4455e2234b223271730fb4a5c154fe5789395e87d8c5e2282a95e1545f63116ee43c264fe5522287abc8d853aecaa1330f46d5e191111ede64c9169aa50b1a76a512d40541528c1c9d634d2ae99ca63226aa691f4bd76a5d1451e824b4939ac9e360bef3265632969ed34809724514e409629d88b04232a56095e26aa120249a9493a76afb1849d431b14e1f51f52b048da1eaf178c1182af23246846c066a4d53d88a948b15)
(k 8 14 0xa513d3a64ea5b047b4548a99a3049d1c46b9ffa30e8ff35a2c8a8f6879febb13214a508e247d0fd0d849982858c9ca5852a0aff49e9a1bc9724d01bbc3cb5c6e825053d4648c8ff9e965018884cbfc097c0a86921ff891a6c30509e905265fe93d353f8796b8dd0496a9a3890fb188b304bba5dfe2334d5064f11d390f111b6a8a445197fa2c889761d2a53064eaf162a08ff82a2a49c82bfe1e2162297bd9749f9334b976294bb182af26682a52978889fa94972ec4fe9ab18aaa2de6af8a8888a59aabc7f87b888ea2e60a971055788f4588a982af3597231282589414d4ea163414c941829761f4f)))))))
(br 102
(br 84
(br 136
(k 7 11 0x13343c558ce45d22083b1aac1c46e9094aff95ba44a9fe3460a4550528282a1e95b14ce1fe9c93187b447da0b210d182cad061078aba495b15229923663a262fcff1fe5fce50612b1748850d2e1dc7f93bfc68a3305958ff0fa41e86d146531879ec14a3dae735b080e297c2c7c3ed1f4b91f43d4a7f6888b21c93a5c458992952aaf26e49d2b57a3e7f749454d4529154cb149aa6e62f3)
(k 8 11 0x1353fd070a211b7d9ff350ff144eb4152c6448850a04102af9dcae6a20c4feaa9cd0532315fe45c25c4b87fa2ceed152d343dca60e12b1718a4ad042551a52457a0d033513f5354a94c1c2354226d8a4a53598c3de7152aa95a1e106a58d83ba948a94b1b628449744b87f44cd496a94505152e8899067f1dd4a14a1fd12d11c66ac50532ac29957592e8346da22a87629766aa179851516f343c68850bcc91a4d6446672ff132244973da960f05))
(br 99
(k 7 11 0x8d2662afb4247993305222799054c882a6482bcd422324248cc45f69747ac422a8d22a5d1c5424452a454448fb8aa3429a55d21e61f68d1e68150c551e444426867f115509154a9128d07f799157dc9d32af1a250822cfe8908184a541dda20fef34ac44f626c1dc9b8da8489428458bb448f31e52a7f07f5d91b1e4ea9b4c868bcc44c94951123ed094a895b1864899192692a2f1e63ce1282a751ea5)
(br 74
(k 8 14 0x2868220ca19aa9445df725123505137f82065b2983c848792d26f257988da4ef31d69a0a52ac57d1d06e915f1b08da4a7b52bce6a3ce5205aa4af3112e948e6a811e629af31062873f79ba66a8d29a83a4a9990849eb29684ba7e8104bcfd5650a34a68d1285d2a59abce2f090915644fd0268a43357d9198393514b0711a1d335408489431752bccf60e99aa042be4225a8bbce6a8d1073fd8a468fe1fc3222ef33fc5ea5478419210ff1750576fb11f90a0eff1414a502f34cc54558ab5788fa5c4592e3fa95e62948abfc52bce1e3ecf712e25c7f52bcc25d253dd570f12e8f94a46df6bb8b8e92043d26a40cb4478879e637c1c8f2667a3cdd225c79c555653a36422ac18c8da6a5c9683dd35564ca9425d23908af0f7358a8a545636fb07f5292157bce5711)
(br 69
(k 8 17 0x20c4c91c829e63d932c51073a4f35088541a349b136971221648328a0a3a84be0a88b149b799322341916cf62349b429dc79889bcc991edee7f107416b222284bcd0596a3c8c8f79a8ff1d4f38491b222f312f2b82ac4164515294238883a374d1c51e4cabc23f33425e647c494a525e664751f9fbce0a11d84ba433a33117faac44c4ea2b117982c48daeeda9b050ca5e2c54660e12b5265e495190f68d1624d9de7f1b176177113cd2e46ca8a6af39f850a3c998ac7c554d126ea24bd8a8cc1e0a20e74a84749fc74cd474c65ff2108f099aac47a958b117984f21c5a83d9327723d4ac514a5dc660e4d43d91e2ed8d47d32c50912ee231918a9f95b8dc960a314a114f8982855652ba6b68dc748dce5ef17)
(br 64
(k 7 12 0x9d0ce47a84878ea8aa640df3f10a773f89914c8d1fc3f8f69b4b95e1062f47a949292524b297988f21c92bce22b11117f9e23c6722125791c7d9d278ce54a1330f4267e44488bee2aab093c961e2c5258384baac8ea95d22c447ad2ab099344ee47a9622047a95a212e8f50bcc11f35528ab11ea58eba61211b9ca565dbec13246b15560fe47b14895288f50bce2b17)
(br 87
(k 6 11 0x2229d02ca2424e517da76558892ea0d4ae90ab2c8fb222ff20a7d9b65641d1b06b83dec8a89d7d9337fcac9e284b131a3c414ce3a8433f8f11f6671d64e99)
(k 8 13 0xf71dc7f0ee04e6d0445e6f74c9dcfe9b04e93d062f90f3fa3c2d8992148f7d8f704d3b9073f43cf620c7716c7b3f87b23d1a0f6594da5c8da0e23d4a41d2e11f1b41c4ba1e25d1ef384843bdc36a468399c4ac52c6d1e499cc7da5623d369788ac42330547883a352b13683136914b8fe4651b2768dce4379d24ca45ee27e7b24a7f9154fe0b2b10a4ca0a2650539911223317bc6c4285b1fd329b87a9c888478f6a5798a522299b2911083478f6a5bd87fc747fcac20c77528f6f32e8fb9c84551e671254ca224c48fcfde63c49fa22f39c9fe1e0ee8f3149b26a889fe710828e4e21d5d23cd7f0ceff43e223a42f95b38c46f63113229499828ff7483ca2b0f256ff3ee234f111799f67fce52eab)))))))
(br 90
(br 124
(br 146
(k 8 15 0x11e814c4147909d5334d059958f1205e69d07b4cc7498a420b74d52d348632116d4c69af12ba813689bd0cb316e3dcc63a154690f328c845fa04b6895e04d252a3af14ea24939079886520e52a62899682fe4f1741d3a4cc5fc9e3b011820c6b12e85530439902f34053a040ac5e680c9c9b96a54215263ed2e25440a5c25cf647a758a22e8991545e5a5794d276368f0953f847a74952ab041fd5e12a732bc7f4792ef3938a5226828f347505404c63cd029d24e975b84b8ea69090a0a58cfcce6f08dac68a8f11e429fd367d)
(k 8 13 0x26e84d345b9f45f8520af8dadca2a6e271d06da693a09a5fd362a5155516e305ee171b6ade0a3b0778dc4e3a1152e8612c4810ba4b96bcc1fe9abb4ad244ee9a23699c7d297996d536562b3375267205dc6c5052af32ed3495849e269b255e67d8a8f30d20a18abcc8ac6cbb4d25644de69d9a8a4a268123e2dc299b822c979189a842aa618988d91b2f9de6f218eb148d94d4e49c9f65a1074497c8dc4c89913d5984314286bf138d96d44e0e778ecc43cd0790a2e1274cde64e6da7d8a8c12562be424ed377b8b79982be429993bcd078e90748c2a60e79975392424ab065b01))
(br 84
(k 8 14 0x10794bc42dc87cd6032d049ae4a11161d52648532c5061a08f3284c552642952263a5078b8bb43e3e41ca58dcf43883d8fef34acb4ba101499744994424c89b695425493629a459a94da404405d283874c04eeb90f64053274a544b5d2894683fbcc22cba7f90a3fca54bc1c9e9e69ca3e25b1b095a0c7e568bba446e5690adcfb050821fdd226487acca112e469f4ba5f8a113226cf479905749f44aa343b827d241d5d25b97d2e3f90c948b75ed3516e41dd36d2f9074169220e74aee6e679f84a9423a4a08809de0b079e974294ee42852c15d21fde67d12a8d458971021fe02f310544adc98ba65a4f462bc4368faa106292a7f49bec3a51f9fc1e3715)
(br 89
(k 8 12 0x1423c8f134c145093a414e94b9d44b95e6089779a0484892c265208157c063a1a42ad2e1e721256b25d828808da424c14ea5a812021e7091e70140c743aa121747b4ade62671774c166a7120e08ec3d02f33ee2a788935649ca1e43d1da89c44953a3ccfaf121e8389d475332182b1414b2526a79c55f612590bc61e22a9921ea508f79847b04999793592c76022fd0f1f673092cd50249532494f38e98c4c92996880c94a5bce3a7184c9c82a0e1d25f7b8749d43a4ce27ef311e6f8fc152e10547a2c3a95350e0a1268f4c99c11f7991e6f82a5e1e9b)
(br 74
(k 8 13 0x4c962253434d65b090f34c90f03b348faf346c548a9030129208db6a92f38f88f2650f0a1cd4d258bce4a21f2526412eac976862dea1c966af39fa2a1ae4cb148090124e8a7fa345d8ff4ba6e0f0501828d94bee2a11546cd60222b01097a08f32654226642c5090a829711b3d8975924cffa68acd2cbb9fd0c44879a3f2d43d2e8acd60b2b0fb92893bccbb8489980846cc14b4bb350e93ecfe1e73d62a64878819486092179a5e6a8d8a88d9ec92a5c8490a4b08aa3e36236d7405d33507f87a4e0b17)
(k 8 13 0x2844bae425de6f74b42a693c3d0792bc43167a5f84c92ec52fa4b1526a12e4ad3347bcd078e8a54753592c043f91e3a43c60e749c4928ea58a3cde1634b44d073a5fe23cbb234234e24f48d4c8713cd253a52e4150a9ba88949d3073dc8d9325ae0f05628e92627118279cdc5591579c4c799830113a41509a6882d34ee2c67b259a8809e28da3c4750578a2422b1b5fa34788f3127078a8bb1d24b2c29382b142fd4252889a566bc14f7405d26083fa25e641438c049592b9ec3c8492b4f60b1b47cd62e8b)))))
(br 98
(br 124
(br 142
(k 8 12 0x17110259a6c5b91e2dd26af1e60ca518888f1eaac4b8971e502136bb2367f11f5da5697318359fcee22ef725697133338ea8b5992545423ccb7d2260f76923e657bc4449ea27bbfd56990496662be37056891b3dc3cc95399890207b7bd5622a508fcfe2a27e57bfe9a4168623ebb0bb3791e8b22a89abde68382bc85ce94c4797e22d1541d5f5b26eaaaf2909a3458da84272f75088d94450a044e4858ddfc96237511fe83a86d21e6a11025091779a4b33143219e97d284ff938388715b57928da49e81c6db39c8996229d)
(br 78
(k 8 13 0x1af070c8cccca1e733a087d0af2ae272b48de31103ee36a6cacba4c87bc7e7a45d1b9c8ac9547d5e64305093c4de618db4847bcc964ae4f138d895893bc4a988fb5d05e669296233502ada23d20e8bbc438c1455a0e72264b72adae17c8f0a20c71341d1b78821cd240bc4511cdb444d1f7b91f41d05999130feab3ee4e46c8bc9f061443e8a5a365f34902f1b693c459274cd56599ec11f3fbdd27558f746d6e24f110f24494444d072ea055f41799272963ccab9385295f5f8d94b2bf331413f8ab57c9e7a296af2f6a5c9c57c6edb1307fa0a371709ea3de290c165725)
(br 62
(k 7 10 0x2652916f210b790a722a4db4d1338fa72948b790d744de5688889d15e6132528f4889a2659c91fae841a6479acc4aabc4191195a6ea9a6c542367f1dc814c88bbdd6610238a555e15f11116448f2f1204789035d52c94204717991e1eef3598670fe4badd324acd710a831af0754845b5c88a0c5783c9748f45bcd4b3d)
(k 8 13 0x1e69ca845ba241575792cc41fc5d7996e47a943c497578908f38ac14b34a87528282add32257152db05548484ab0512a9bada4844cce420d6e79d84459323cd2b492ac55421d41e68dc1692a12a45482dc5315508a2284ea20a892a4a1144509d4836d15e5582fd1eaf4a87890552690f192cc4db4d1e6282f341e0a3cd6620b393cc18c773f92e5468a98add320831544c454aa2144552a55aca62f326307508851769908b6b8955dc1d5241c8f2dc9388b5d91f41a643f850a555eb388aa22525378ba2e66f3528af2a43484115e4dc82f35090754db48390750cc44592514199c45073d96e47a94db3d))))
(br 130
(br 89
(k 7 12 0x11729294c7d1124a68d547b95ef30f797a664fe0e3ee2f390fb4b8f357cac069255166f26a877981f5174b12545aac2552588cad1e2944489d92c45330f20e8ba5645483abc54bdde60d245254578f47d15e4aa7523591079ca5641cf357cec578994b84cd24e212e990afbf89733a25a208fd25eeb721e9324a23c7b9dc9aa5488b741e431d)
(br 84
(k 7 11 0x4e50f24244e2e4192223e5fcce560fb1f3fd765549fce443aee0e7b0ea0f691122750ee25cf6a53689c8f6a53e915223350979e81dc7b55cce9b2b4e4bae90f743cba4b4ee22496a94fe2368fd6447d3b3f9154b4eea59f844cfe8b1128a8889754aaf958a52b22548b21cb650974529b43494a9d9abcc3a8bb19e7a4a4439074bd04a0a4443ea68ba571111157653213e94144441c853a99)
(br 74
(k 8 14 0x2646b9dc3d9bc8f10f2e8e67b8834c9127f11e910f7284f647a5c7489143d1eaf21e1e687a2a3b1e72d4590f4baac1d24c91ea5a582654a3dd657608fd354a8f87857d2cbb0bb3d9590da7d5286d2752f81091748af79d76660714492eaf1d288aac22c971cd1ea59692d236d10fe53d164b45e9bc442e8a78bd1eaf02f4de22ab15979932a18acac5587f2654a0a0a953274986ba07b2648f45a9488aae2a2952b43d2e284449571126577170559774d177073d883abc4ba2aab4793321)
(k 8 15 0x5fa84928e99a89d2349988aac0ee3fc443712544cb3073d90723e0ed253220c95c3c789064ba751ea50a13d844aac7547888aad332109b265ee454fe2aa9111f9fc741dcad2e1ccf711e23cc22374d16c9e2448926c4d96cf73b9fc4944c8c67e11e5ba4a91968997ba5c11a37936b646e9225e4a46d061fd4f475630c8185e64c97417cfa7b2d88e9321bc7f799766e8b5288d2948ea24978614ad1d8fa2647e7e454a587a2c11552c75d207ba7a96229755809d3f95a3a930ea970894196e0bd1ea50835ba844783eadc8f3a824d2b7491f2d34a455ed1))))
(br 138
(k 8 12 0x2a45354a2428b2ce228f0ab2a49529ee914a8d9773d8b8ad92792ba4458aac9caad3d5e95959134fc4aaa69787da5acc989539ec5e1ef309ba4a42a0652152a9c86224eca945d135284a67e4e62e912ec5da364dd5b9fc75d22544aaa411ea50874aaed171779c1c19d5e2a479a54ba12b3d117becb40f77d3e9110ce4fcf77d96ca42846d9e95996cd50215ea1135444da444fa2eba446cfe4b9ed4a1d2a5284444ab256af748f695468242bba08bba69744b8d13f966549f48d4cbec83a222bd2107f4ccbd072c657c45a22ec9aa43111225dc1d52ff)
(br 136
(br 154
(k 8 17 0x2ae7a93acc3494a8f127559520bb2bcd36d2e51d1d2a5d351224ee9087a37755151a8ca5a9511b3f8a957d6c7494d4b52b695285594ad12a6622970f08b95abd66f312a29aab0f6b34e8f35481b536a91123cd669511243d669d3489ea5a93acc275671d4093143d212dcaf4684753d8c91af32dc4ba3a1fde67b52bdc23c9d4b65614a57d352912e5793aab688276b698aad2925b4d54bfc2bcbb9692f20dee11752d1636fb)
(k 8 13 0x5349941bdc2cd3a294b345bcc2668b799ff1d0d77d8a6a0def2d1274ea0e08b3ed060fe45a95e6f79e90f116a5bdcfb96d4c2870f475ee7d8ff3ec87a3643e4af112520c9ebfc8dbee82990f74592a8da6843d0e20d32f725afb9188b2bc28663578af4b55245aec92c3e0f212429e82569a98c3c2ef63a0ccc57a4293c743d8379ed2b2d7f8b30b38ee5c2ccaaa555e457980f357a96373d12e2369a14ba7abde63dcb5f72b1ee4594a21e9092136d44f7a692b43d3a0a929636fb14a21d768d93187bccb78ab4c61e46d9146672f79e92f43c838a92edf67bd843f8a52cd1e4c53d87bce5b17))
(k 7 10 0x46cd42bd2145c7452a4214a94c9c2454b458cbec2a52d24296cd63225c9b09fccd2eab099a5e7ea5022491a6c9d4aaf8ebfc8b84caee4216690ca65a15ed145c8bc6c5995f218ec1c4954a11392a9410aa99ea5a1532d3a91b2983847a53250a6c952711b31798af2cca547cd61ef1)))))
(br 130
(br 70
(br 84
(br 116
(k 7 12 0x13f2568b89fae44595ea523e2562f4d23f6d9a93b2ab5d8c87fcae7b332b2564fa1132b788f313d95d66224ccaf8083291fb6d24aa8fb4d48c544fd3527e91aa9354dc52cede609fded072b9ec6c41972545112447d7994927e1fd1f4fda3592b311959114d6032d)
(k 8 14 0x87c44344b93485c94a350591f6d6242959a9a69a34519406225d04a8869a2e85444253c974d1766a1fe49d342ec9110eb21215caecf3ba89096448a1f1fc49760e50c96dac7d9353ce8667554878fb1f6da516aad125a41e5e95844ad6a8d0e67010838da67190a5535a22b2bb43e2e4544aa948dae66a2742e4d1acd36573d889ec4dd1320eaa3c5724a6322565dd644f5760978fa6b499591580e24ba405190b90cea12887dac93c90a02bf2c4808b9286da28501202b9aa9593e924525211aa7a2eeb25da691b0fa1eece4f1767731c339625fcae22b70912c83ba95073c41dcf6915c8770913bc7cfb14d7b90e4f4ba596881763609eb73ce7e7b13d464aa48c542ec1d42850fa1fc6511c194d2489dc7da0c4b9f5a2485015648aa0eff1a280c452a99))
(br 99
(k 7 13 0x579749314274cd446d1f50adc10f42ae5364e9ec26d722ae47c44f35891327e4ce221769b1f5ba5c4c8a4ab25d1d236cd5195792108a90d744fe3f4d23e8990cada5e6d5bc54232f7428b93ed19173352a24b6c20d63eb44b93485cd2551464a25d2143583992c7f1793a8f798a8a3c7b089cce6ad10853ce6ab9133a2c66221f423de61663a48b448e9e6b911e4da856ea5)
(br 74
(k 7 11 0x3daac1bde63da943d88b23c89529fc29cde52871838899e72d4cdd241c41e1f3388a5c14315119a2ccde62335d0af50c544596257cb5d225caf07b9ac3c1ad4a5ca872d29f158889ba941cd4a2bd134b0a514aaf50c544caee372b11e3a47f4982ee3f072131bac8294b14592ee99a8a507b52a2c99a0e9714a4caee23171321428b2ecf60def34b82e66af39f8f38a81b542af162970f64caee0f21)
(k 8 13 0xf34fcf68a94528b1983a841f54a5f85267e8d91f83d6446d3f74cd543171e2398a57b907878a120e23d4a7320e52c3c16e6d9f91b2328fbcc9143d4af7428ab0f65b95699042a0c8f9e8c2358449d2538b71b1acee1ef4d0738d8b77b96c9ea53f93f16f83ac42d8e64d5e21fc399dde60ec7d122789dcf6159509bc288b27742a951644488a9cb70a7216661bc87c45e623f3f5ba0eb92228392b0c8b716ef341d7243e12b10f614d96c1c43e5b112c424666e9a78e93988ca3eb77ba952ed1))))
(br 78
(br 84
(k 7 12 0x46c5bd043ac8444de241c445b8b7498853aa84878e22e44b5732b5b9334911bbda8646d4211b50ce5061335cc4452c6e5612a041decf6b9a6c449908fd667f0787cf4a684bd559ac85e643e0e1ed215b83293397cd499c5c578ff99a1f2b88c048396e7b91120eb9a7f5d20f3d22241e7b134ee662950714a838ed3f27b3b44e3719)
(br 74
(k 7 12 0x8915e7f1014bc644f49ea18e607d348bb3d243114b8af464879f688a5e0e710872cc0fec09c4ba34a9ce61565ccd487973070fb5c82f34c452e7b0ba58892a229734859a967325c5992e1667b12e691ae87ac4e735388a73f84cd667306f99a5e328f14d21e26c431121e79895ccd072ac83a9e4a8c9c4d207f10c4431a84ba20c3ce7a714656285)
(br 69
(k 7 11 0x80a94429622946f598a531c52acebe9b084c4434ab2849115592b589c64a21f59226f3112559662ceb71180855bcd43350e62be8da3e7242925215090f859bcd07a98b145c79a0eb39e9450892fe273346e2319)
(k 8 13 0xb70e26522683c041013fa96861c4406a68f9a83f9ae1fe564b5bc94588f1388a54760241c8eadd433d2a604b539574326eb24049284fe4b1b2be564b0fe4751f5091380cf56e069424e3252569ea85019a98c444b78f895bcc8c8714dc1c4d91d8fa56b79f91f41e6625ef32643da3e2728e97c52e3a4f97addee4ed2b1e7351e647c655e12b25c84930da90c443cc84c44e3350de479351bc47d052e9b87acc8091b445362568f26c8f9594748ed7c962c67a7d227011332c91fa488dcfef646c95a9b1fafae4598fa2790a4ba856e565091362cc97194f22bcb338c043fa1e4b90a0e34d3cc8fade9e14a6b22efb2ce72b90755b89779a866a2945c8fa7b15f4fd7211e5b9f49f9ed661f47b52ce41e7454756652a149087b99a5e32c7))))
(br 74
(br 62
(k 8 12 0x399ee8520e59a96af1429707ba36993a47ba5c79529fc4843dd0490a5cbf1a21d25748d64ba1ec80a64e91e6405d2971328352896ba49f90190c1dfe2ec911e648a5cbf23e42962832421fcaf4197e21ef30ed2f7b2b241caa5f92f4388aa46392e4587925c361ec54a142da65ee9b1fe50479aaab59bca59d9073cc79d849fba511a292122a3791552cec45e6e9590790d169a15e6f24299c1ce9444909eeff0af99c4eba44422cf73d91f0110abb09768bce7b19)
(br 150
(k 8 12 0x1012247cd0d4a7f2925263e59a22a91523f8b915e7f0ea3292e2829712e7755aa4bae91ae749075788b3a55621c6ba126d5890f4044a5598f9f644602a4bcc80891ac8f3889623aba552711d2aea2a1a52e2229722d563449127e95d0c36c444ba6d4a26c5d5c880d3432c44e9176564c2d35e6202b33ee220fef32ec5daaca29726518e9fa5dd25d29a8387d95622749b5527b16215e5597453d5e25ce6b1388534ba30a94fe8f)
(br 54
(k 7 11 0x163091d24c9eea9111529fc444753d87ba95329b0f92e9621e65521f0924458cd4e2294fe46c992ac287114b932b10f6a54d8bf8e99a97446c3e30a944cd3f639072570f579117bd3c88a0e74bfd534d1e658843e13433883c932a53f84c91f87d3c0c29952bdd362ec578a6a2a7b2ac445d95f0705d89c6d533d)
(k 8 14 0xb358a3c853dc5d8f731c6457972529fc45899215ee9b22a10f79a362375915e8dbe4e6a1236b923679a0319318af2ac8c8f92ccaaa1388a71d27990150d323a4f3379153cc8f26506424f74ba94fe1e7074650110f1f15e2bca6b322299ba41ec99ba41ee6657c450e1d28b3dceeab10188a36bf11f8385921eb32331f79843ccdd2970978fa2a22a90d65e61ec8b838438ee7b8da85520b32a90a8da84b9055509c46b8de57879977432128311e25e8661529727f22a346864cc79bde0319202045964b3998b34cc048aaec3dc3e222ed0f8d850aed0f83aa67a5d))))
(br 84
(k 7 10 0x2443ba24534827b13d45926808e921479a5d721223514c49cb442cf5661dc3b8f63f8d43c4fe1fde65bcb5125d1664fcb374893226770fe428973da6c46e5696a0da26d0e61767f1ed124d89b9665d45880b4457a243fa6c7993f3d90a8b2d8798b7130670107a2cae49b4b89722cb926d067d)
(br 63
(k 8 13 0x3dc1ec3ddec73066361ac7b7bd3410a3dbdd2e134834896c3989ba243ee6e830ba1cc5d4c94e5b26e3627a990ba3ea15ee7711e23e863dd360f3446865be24c20fb2b15677174179ad326d11b2d8b18999bb45013688f1767bbccb70fa25a3e96da31b3bbe423e749ec99448ab4786d1f44891d788479a43cc8f96a266a185158c975a22247d1ec9923df28b16e4c90a132b73e93925c7d865358bd1e1ec80bdd394d8852dd72c7)
(k 8 13 0x5998f35164d127210a8acd48a90ad12ecf463a9268c742bd661668b24d8e0c239a2a8b245a222a8d8d157975d222cc718e591220fb1545b44f6166af0fa578fb39b1c8b4791c9591f4889fa45ee2248f0da835783e883a3e7d9d96c4fcf7208f7279ed2e27a8509eaf0f695a5c56cd715e4bc7541688832562f4dd426d0a122576777c87b0a18fa5c47c3690a6b17a3d8e1227b11e7b8a124496cae3ec759adc1e6777b84321ef74b8770ee8523d1610a4bd1e8b598bb11e8b22624b2d3de3e977c825cbb8f9f4498793ea643c9ec7b87d9ca144590fa790f44d1b9ca3d8e9b))))))
(br 82
(br 142
(br 89
(k 6 11 0x12f5791e9912f6395e7bbcc7bba45788b25e83ba4ba24e2235b7bcbd0f3d845ba51e4bc56e6af720ee92ac644f52f639eeb705f0beb77b83a8854cbdc444be796388523d169b)
(br 139
(k 7 10 0x1dc2032f63a3c7b98e4263e8788b44ce947850a2cd11447bd043b98e43d4e47a04ab191e224ee984884a2ac714323e5e74c9e021943e9e5137c93b3e4b910263916897b9fc43e5e89893c25d23dd8e2327d16d47c1948a4f3ba8516172853043fa7e83a02277352033d7bba5028d)
(k 8 13 0x12747d0f0af22e9a9c93388bfc8493f87bcc4d6864c9358a9e678a0221e7f256af133808609334b2d8f14ea2cd72f0939fe361cc9749e1213f91a5caf12e0be53a5d1b332964d84b8ee57277f93f46e0ee912e1ed2f2dc4ca5f0199a36304a5a9e4cbc61f1313224b2f44c5251b150f289c443cc25e64d54953426d327912b3c893c6417512144a59ad1e7f97bcc60932455e713808116a179899879253ce12136b9226235d01ac5d328f6f316e7544875116f350cd5eec72861131198888a264a3044da66024947d13380d5449e02651e6bc9079ba849389b2c8f341c83cdd421e71510179a4b273e9e67a46d512361ad1b4cadc1fc8f1e6369b898358c74cadc1f43bcc4a5a4f01449fc142f346d0a5b86d0fe7d4ca6deef9)))
(br 70
(k 7 12 0x608a1306925363288bec609d2888f34465a29e97bcce90c2c10d2acd7d19a6c043e93140513073578fee9448e90af74cd4405d23ecf395c452aa92224a9e24bd13182508526e2c1a6a229579b1c6094d809370f64789549d3560c065e18288a54425428886b1028497388a566af31276087b21e5b459029bc067a0ef0725c9784f4bcee4ac5396d2f332223ec9ecce6b1b080a54fe478954bc9dd317)
(br 62
(k 7 11 0x44cae88da2d3d3a69ad108f3b8896392f44ce968879a0c611e60a4b699246794a84065e74b449507db05a3418c9fc0ee7f25c7f91e8b688956387f22d132544c9e5f29b0899d4837f92b8096644d2b6388314b898a59e622f37cadc4588b4dd012d8a998f413e6262227b2652a44441e9af1465d2a9)
(br 150
(k 7 11 0x5ba24136f911e4d98e658085bbe511688f33d1fe08f6385d26cd60231c4518e8ba04791019a91954975120ab9ac05a32f26a23c0f33f9ad6e47a258e16f3568c4cac8548a9a69a4f98087f2a622213612329126aa6c041dd524dc1c548c74dc44f631c184e6af080cd4bb1902f46522409fd1e47cfb48c47a3e734646ba3e3ec809e6d747e4e47cfb8c9758295)
(k 8 13 0x44c839325ba842653654a543ed099aba41fca9ac822e022a60ef10fb4a96ea1153197481dc4494553070d768bfc548a19a9190b6a945863c6583019791b142993cc688a94d6032f0b31fe4e41cb35b93615483abd52e936d348c8f968937508852849e11e408b34cc0445932d108b4c87342a84d62ccb72a42a5f611740a8603351a34d445d223c990fe7b0835793654d3c5351960897a37274cc8c3f87f4796d1fd19609cd2a4046122f411e4183374a8791cc8dcdce9508266829513260b44ff2718e405a29a893a0c646396611f0168adc599112652aa92e83ca54e924a9aa9aa087c9fed11e63c932953fc9c7987f31c561fc87b1cf61ace9428e91166b47a6c16663a848335edeb71f2afa4e25682132953a4ca28aa4db3d)))))
(k 0 0 0x0))))))))
(br 121
(br 135
(br 154
(br 152
(br 82
(k 7 12 0x890d6655545cbc431e2a7aa8468aaa2e4893c9e2454f550894668cdc284f92ecd858a8c2c6393ecd3dec61ca215eb2f2aef713e2351ecd8dc5c4fa2a32c9f172c709731d7211a4dae4a1539e67a23a469431722a2ccf2a72c24dcf2c7978b30a18b92e9f12597b1d9a197170cb62c64b4a23257bd0c232e53f5ee454fd899114559aa9)
(br 76
(k 7 12 0xca134269d46509693a2653a745997653a15a2345431a2418a7a1a1542fd18e12eab0838aa8457a253e54b344ea2e25c85041a0b345594ea14f853a15662346554bd4116ab22420c5da362f152cd3ec5)
(k 8 14 0x3f50a4f58a0ab44bdc52dee9eb14fd4e81ee9f62a244f92e7b99aa914b6293d112f7336820c668bdc41b163239438b34f29d2ec445d862985425c8a11a2609ea3f5425ca76821ca9d2e6b23142a542fd33652751a21ee5397c894f869464c16384bb444ba2c4dcbe4ba7c2253eaf0973c53aa707ba9da217c2e6ae7bcfc66cdd3e22a66abc8aa9d8f85053c6eaea786322c5ca7e6f9b338629129f09f62ae4668cd3dc2e6ae9fb1aac236e54ea9e2e05f4f890a24c14baac658c5224a14fabc4ea9c27c88b1dfa27d8ab9a1855a5ea109f50cfc88a7e891114494e9718e4b94e10ea144cf545450b370aa89ed528d)))
(br 138
(k 8 12 0x14b5d12afd12e7d8c789a3425e3f6d0416db4f8fa4e8bb142862e156cd2e493981508fda0a56b20e554c9e96176566d69f0c12d67da54b9aca5c59c9e3e1cb270874794f21d42c789d24978cd908a796ab3938fd2868d638cd4fcc18b9271115053f176282d4ce9f25ca709759c9c1828da1c5c59b1d7217bb1a96b315e4bd3e19b1f29e43570fd4a833a059a52890a552f3051ac728620d4999c5d433d0a5a5eae31e2719)
(br 159
(br 99
(k 7 12 0x284b344ca1a9e9bbd48da973d19a728f753e0a484968a550ce5ea1121ad02a10849747135a342ec89295422ed1a8f1f61c5769711db4296b2112972ee124f45dc4d371054b91a45ca952e66a244c4b4c17adb672650f5a78184bb4592ea123e261666f17254c469f9b8fd1faa992d04479662a5764f492a3e3612a8f0cdb89214aacdf67b)
(k 8 15 0x4f1a2a508352912a916b528b520d529b089928e545d8aab143a5acc2e6c1cf62e8f08d972b39e88b1526d0cd62942559720a17ac850554846aa51246d66679b937494cd16a50cf48927a3f8dc7a8cd628f55093d4bd722e5123ed1b5999e2e4944251d14ad19b8e592dac4a51d9bd2dee9f0c5224be4193d658e52a44799e8eaf1059ba2612b430fdaca3b1f19a2ccf77287bdae0b370cb8f8a950c4da25548ea0b3702ec16b31f23a8fc4d72214b32845c90568e149497f8ed6490a3b4323a286cb84c5e7a0e21d536ab2123c4336db219bd0c89aa51792896dc4c1081b09712554260ce4a5a2682d448f8ce96a2f410632ccb92a502828b31c47f2a5321ca4aabc8eae4a946c85ea97))
(br 166
(br 82
(k 7 12 0x1ea8c959095a4bf4a49eb090957ac66e222f3d3dea2812aa8290592a3249512255055c841bdc3dd3e8d464cb23d8b110cd2ee4a2b3055c88b9ef4f49d8af11724ab0425c5da9d3e4148286f1cd2aa76390925e4abd62ea1)
(br 70
(k 7 12 0x9ba2e9f1cac715e212f54fd5c7aa9c09f62c466e25632ff10e6389f33a2e2bc5da7eae23caf1769f7f8f55390c4f98e2beae27dfe5397c4244251166cf52a8c8812a5ea49c953d5055ca5c72b042e5f62227ea0a959ea321437115266a05ea7b)
(k 8 13 0x2e44ab344eb943dcff44b1449d8a66a32969749e8a17a91f2cc5ca247a9ec1213a54c94c5062dc53a428a94aae622254b92847a972509214a9ec508a14a93d2e4e2b30e2908f550a26b22a4f513ab92429507f4295225c6292af731c9e53acc14e4ba7572153114852a7b13a3fd8a166f71ec5654f4ea9e4a7aa24d3050fe279213fcd2173213c42cd562752aa1ac8e5314cd3f6527509d10927ad64a3f519508e55c92d1259092d88b347f98efd4a8cd0fb42d42957a88717462a7478b344b9535790925ca14f9494641b5709d72a9c88a324b5eaff448449424857184a22cd1e2c5272f50cd4f87f27d6a27acd4b83f8ce9f2bc45df64da5c475713a284b97d887255eaa7598e5059a552f9686321632f52d5821174bc242867a9284ac9622224a178b3431d2afd0b592972e510a668a14abd4f681)))
(br 96
(k 8 11 0xb32552eb5046c8459c75a212f1d5c8a5c7632e52825e4538c793dbd2da492d8f8a725cc718e3b12a52d667afd0af0b28fa5dca4a840a9c8fa9697598a1166810a14ba958ef5025aa652a7446479408c725c1c72a814e94b1d7a8975a8812742e52e8d0a111d654bb1c4eacdfb85050dec1951a4ab44345ef1f11a1ee65a04994a94b3d7e91911a4f2325291a9719644a15ca2849d03ca5dca0459e52e4712b654e58ea50b38ea65eb69)
(br 180
(br 89
(k 7 11 0x47b153a4ab3492a3e2767b0524a4a8892558e0f21e5124a9fd4e0f6c70fea7428459bcab47a947b84ec9442a4b0909592c459a3dcfb24ef16285092af725a8e925acce4a094b50d4e2b33daba7dfa811fa3d6c23f5a24dd2513a8f1ee8275033a7cf28289f7b8d121c8ed24f523a7acf6e21422b2d192bf5059793d1ee4fbf52a99)
(k 8 15 0x46b447a8710ea9b68a743d536a90fb408e5428f54151ab923e2233744d9a828e50fd5ca34cda48fd414cd0cd7ea844751f7eae6aa274a120a7eae67a184a17adc429da22249b1ca8ba9d3a22466b44a8bd5527f0ea4691750d3a549eb1924a0f22bd032588840c4c96c9c25ad12e503597e9ea11154c7c3444e88d0e0a9514268854a874b51c8ed562204f195a250a5c8ba7c7e27c408de4dd3e8ba5ca62ac9526c4b59a19a9d3dc4aa2d52728b98ba5c12e6372a2ea712a11d1650cfb53b1cf650cc52bc68942970c68ba9c4a8fd50b1d3208679066b45364e57250a5c286794f88d8ba9c3351229d42c74289714e93d64465136387db1e4f2d14e24acd1ea9563d0c4a89d66c5d1ea5))
(k 8 12 0x5045cd3c4e97266d64f53444b9372ad9aa10c55c99b1108966a7a6892d3353d38896b144ab3622690853c8de13a66a24c52e45c98a21788459a4669ee89215a20f28922c4f94e851ed42a50cdb089d23f056887acb51d509d462a3a157256684ea5ab504aa850a92b36121e296a3ac512a54b362248495087a5a431d4b4285f631c96cd7a8a13d442ae49c89d25d3e23ea17baac3dd3a549fc42d1b57abe584a1a4a55fa81)))))))
(br 82
(br 139
(k 8 17 0x3e98a59c6cab0859e48a92a8d45b1c3599a558cb399194581ceb288bec8ca161552aa119aa492a8d63a3c418cd3fd421724aa34a120c421eb2f24acd3dca21f65a906ff3492f08d8d8b94dd777119a7fa72929463a50c4c5ea8a99a4ac2ca9ac9372e495172791ee83888892848331cf74288d1cc2865e8b4783ca672f65a7c2357250847632b90f52171d8ca847da168f588a166839525a1b2cab7b911232e5232968b192bd42f96f4785f23d03154aa5c3ece632cbb318b13c47db9497962f58c9190b1a6bd41ca8598898bdcb1a6c7497c551a3d47d046deb4d4551a395561767d3d4f32f16f27df68da5455bdcfea7)
(br 99
(k 8 15 0x83a547d976244e6a70891f4a611b53a348da24c611abb0a12352afb39891112a10da1c922222958aa34d69f04aa3576232a10e62da5616284a70be957da5c26e4be26a11118ca248e224254dea13582fc7432a2afd0be37c2d668b07d1e5f60b629cc6fb0a13c86f2529696d2b0b4b8329843f4ca971422352b1545b0423459889359be2a10526a844497d3e2847d4b8259bc7d9cd4e8510b5790b458689f4a14ba641cd1a12a92d34aa2353a284968fa8d8d94949449d4753a4ab124acd0aa12d1a957d87ac4d25254898b166d431f6968dc651610597d249792fa4c940e72d5086f284aa46a56168f07d165724cc4b85f23e8f438c85f4684aa5c2569a7aa9d7649d4712557e8e5642a93d46d34a489572ca64f6308f9fd4c4b91f437d8854648d2a6367b)
(br 114
(k 8 12 0x7910b309525d1fc44c89a255f271194492a1666b22c854f846d06d115220d0a892228ca54fef7085378f618c52e62a693a6f23683278659bc8357822566ab26c98a324a4f24dc792352afb1052369a2cd0b1b3f84abecac8f649c63659e48339a9cac91d8991d0832d588c121494a5a6086398a9c8293a8f12715331a58593ee6e2a67e836891d1070b2521e6625388fcf4accc506fd2a410a5b278429836945a6d72137aec749bca4608fe1fe32f725226f2947662889e468c14fa2228cc9cac89f82a3288cb4444c1aa8fd305724fca52a97)
(k 7 12 0x3362a8284e9f0fd24af13fbdc4d8cb3e8fd44d055c83dac52a971167d849485a59fdee49c3ed5f070fb1ea44aac7b3fa9e92b309742eb242e5212e7b897a9da53d12e4f969a9cb6227888f11e27c8fa9c458a12ecd24ab10976684bc6563110cd4b94ef18e89ba2c92acc22c9fa15ee1968b83a7c8f166a727e2a516214a91fc9b0c854937331ef3f20f432d87f13e8513ecb9ba5e0ad1))))
(br 136
(br 114
(k 7 12 0xb31eec51824b51d5984f90eab2cd8b3707eb06964dcb4d2e3b192b28e89b10a3e91945d2c4e9630b13a589e41b51dc2aad668a8a72a4b113a2a4fe2a5122c4a94aa5c1453a0d2a94a8f762aae9b250a93e8894e8a92e855a149712ea90a1d753a089b1aad525d13355897538891122554a35ee2a47e914a0d341535d8c8fd1f4a94395915743304f25d1ee62a863e88925d528da5893a4a53b456331)
(k 8 15 0x20a8d12742a0a9d3341532566a0a4b527465fa9508f6688aa349d5c85ca163223293bf454c15154ad74272b312ac108d08d5c89b53a16aa62cc5fa3163a5053d82847d2afd41424e857e89b274a96689f62acc22e0b0725a4ab06a6262b2a1495054c1d2a1527f12eab2564acd24a50e0e3356705aeb442cc4deda4e686b928650eb24dca950d2b258294309583b448394d13a54acce2162b32a4549fcfa0d32d4ac959b2104869a8acf531156598b33f855a5e4e1969713eab54c959a1562ccab3fbdc5356627299cf6624f62a4c5154181766d9ecc44b67b1546a7d8b17))
(br 127
(k 8 13 0xaf13796a2a9f25c62a3a4c431663412aa62c75fa23a94cfe0ad10aaae65296894a547b2269a1ef4b14b8ea247b2522c4a996a5e7e3d5292cea1c7582474c14a44bdea9ed062a0c555972304a92e65275152628f7a08f725c7babca78ea344794e3f49bc74a75c853c75eab198b94b38be479ee5ac8f4ba5e13f7b84bae5163d5055ddac25e7f539b89bc147a93f89a637b5489badea5b944fe3a26ca958bd49ba9b05a884c5eab18c811afba6a62e514b31aa71593c848c93f9ea5a1a25352b3d6693162850e7aab13d55c74b7a4f217289889ecb5314851b4108ca2e62538a912aa0a352eb11314f8f24fe42117311433891a9729d631d7a9211eaa18485eaaba4b342bf532eb432665fe8699a08ab8ecf62b17)
(br 163
(br 148
(k 6 9 0x2d4c518a66c949289ec9d9a2ccaf62c2429b3d9388d8489eb044f583134c632e5065956af2cea712a2551a4c973425594088fae4de977283067a8caea95172e54958efd)
(br 88
(br 166
(k 7 11 0x2cc45922af29c29c8f469420f6f541b1c418fb0e23957220d2a4f1094a9725f4b8e508c9157892e0c910fb4b98e7b4789691ae50958c8c73951af55397445d2a4264a4259a2329fb1dfa2429512eb972896a5c9695f5712e59a9c399253ed2e1f68d639edea81)
(k 8 15 0x3949896627582f51a27292afd1ca2ccc17a9257ed4c2ccc163895394fd539075792c1214aa5e7e59a0e242f560a04728c17a84aa5cc17e8688715592a9741c7aaccc1be883abc7e9caa7259214b44b5fb691eab341cc14091449cfd638c141d5e494929eb2d409d4849ca0a4a5eaf0b7a92d30472cc5fa5d19a2e559173097286592b550d12567f2524a4952ae57e86394b72cc420d8e2554ec112a396623f48d9f8234ba5acfd029715d42d8e11c8fa325d4bacdeb4112e969253c59a18f257e92118e3dcc4c114eb37a8a713a46b4490a5a95728831ea7ea2c458cb30506af08d7a9faa70f53943ed8e7b98a0e08d668f2593d4941a30992b344c612e52624853146a32f51259fbf4bb65))
(k 6 11 0x68a7b21729252bc9b315ea24b3f30463cc5fa424c518b2d26290a12e50c7396622425c976b0b1c98a4296a5e7ef50e531d820a9a49cb559892d9fbf51b41)))
(br 64
(br 172
(k 8 11 0x4252519b151a2fd0f5849fa41e4a0b593cf492b34fd8a9743d53a66831d2b49345fa7504ba552527a92b36123452172863d3490a5ac114eb32425364a42c72d34556173f96a5dea25b4d3043cacc9292da68d12aa95a0a5dfab1092c54fa1f53d728d1284f124b156691f4f41ca9731d2ab9167257eca44942cd72857e8aa84cd262aa13447ec959a494f122f155a89fb44b4c945ccf5ca085cdd334b939c2b042850a304fa45d6b1527a4296a9ca934d0fe9b90b638b122e1c4a69eb047f4bcfdeb1d)
(br 181
(k 8 13 0x6698e72c254f1254bbd418ca925a8f1564599d2e242f546582838fd2a4839258aa7c4ba1c629fa549073050e18a7f2553e151fa9285498ecd8a97419b0b3f55e5489fc96be41c7ac553e754c9192127acb442666969093d6429f0e59988a9eb3f908fd424f5969bd1b4113a11a977a88aae4f54f850d37a0bd4c522625d57251414b583197293f41da25a4532bc9b8974e5fa3d4fd2151b7114e57b058f1d16a66a3a1a292b361231dfa31d218a94b26ea6a7e971a214ba0aa31d8cb0489c55cb29)
(br 199
(k 8 12 0x19a2e5ca7ec9c4b58e6696a0b54acf52572c2417b27a5cf64951953bd4ae9433453f28721aa89ea3f3f41ea2287272872d4de92149c5aec9fa0ecb2931b292a19153ed2e5e545092a3870f5a88f5a4b048ba7e96917a19fc9e93d64d8252ed283c66be3dd07107bda6c26f7f233254bca230521544fb4b0fd63aeea6545491fa545197ab1c9e9ee29d968d8a75dc5c3dd9650e964f612e504fad4a19ec869b1d)
(k 8 15 0xcd232fd1215cb944265a25e9bb1e32f51ca7aa3219dfa549071eb714647ea547ab04ae2e48f43859c9d1314b60966f597872c850913f7e9eb250fa3159a314f5b0913154c8e5172a799b1519af522a4250713e8bc56c21ea254fe66a5c7aa9c45519938c77acbc8488acfdea9fa69742e4e58ab046892a31deafd46d044ddca334c525af518b69598e51eab32435513d729417ae15696088599c3691b59c5c0fb4b4fbdc9b8d12e5fa1732f3051ac713d728fd7a87abf44e234fd42ca616a92c24e53f556555691eab31f58242cf711e59c5cfe979fa0e242f53144e6822aac14e642b98ac741673d6291727d253361213eb9314cd8a927296a6a5c3163a496133f1724f63a545558cb0492a268cc55ca24ae50c792cfc24e4fb152559d25fb29))))
(br 55
(br 70
(k 8 13 0x27ee531cd115196cbc3d4c572857a74a7638c568dc47a8714f8c5728b93058e315a230460e14689ca29d8e26ea625d3e671a262cb74218ae531c53b44465ca638a7689147a90a38a7f12391163d58e728f54c5074548a9ca68d848a8f5639cb4d2e8d17e872abc9d2d5834123a5c8c5488a718ab9338cd464d13165a304fb290b58e85cad62a7a85cad5051414bbd516454a6983414152a29da21829712e7babc25d3aa7728829eab914e57e1c4e9055c9a496a4214ea12e6823891e9514b57b058f6b)
(br 130
(k 8 12 0x23e92bf45a9ca5cc2c68b147e98a166c7172979fa2a83895314e527e33ae74239089b6a2a3152225cb92744ba444b65fa11c8950fab9949d413e4bacce55a8d15c8e53c5214e9225110b5a8b94e90b4a84dd2eb97282aca14bcfd076881f52e57c2d8f6b12e3953a2542452a9d09f9f52e8a92514566b97e8d116a7f1a23449f558b33f92a7509f0fa975a9213953a694d88fa5c2ce4ac712e31c9759cde1759)
(k 8 14 0x149b7a5a2936f4b65e27c8d99625d366716b2d12260919306be5554997e2472484d112d27292e5262898d1668c77bd7caaa962976fa4cbc9089d2e5a225d8353289391cb250d14ebf41f53ac1a090b10e224c17b8b54bb944489d2ed2e83b447eb1ed63d44bb9483d7c3366e4b8532629bb058f0b0d14ebf42858e2e5663050768c9eb218a5cad4314ab0fab972a441f5ca7ea546898e314af136b92d5cb6b16a26ee5336161a25cb964e7ed665275)))
(br 172
(br 37
(k 7 10 0xab1668f0fd4c8a13f5162c5060f683ac4217733cacd1ec716631dea2a4b35088b2a5120e649e42c711593c1d2aaf01f4fd94a147a8ab8ea7450a55320fd4abd420d0ae5588a120c7f18e5718e59d7e0aa7)
(k 8 13 0x1ea25cff430b53089d2d5ca25d730b16a4953d72c9c4e972fd20e4592a689391734b1214b94eab598e52d455a964869a1a3219fa2b433f8b32542452a9d1254e566b97e83d5425596a6139409d2facc8fcfd2eb98589fc8496b4412b159982e70f4d9084852b4d96d24a484ec8572a9c95530524a1cb0b7a84aa4f3d24254b362a2cc92b44729f441a55fa54d374e53d10b4f63e3d54990cfc54c1d15828d1166f51a29e89f0fda0a5deb3f11729dea9ec5466c1c668f59ecc63a99095336122544a98c579252e52f0b2a5ca25c9524ac70b3638c12543a91c714bc2dea0f241b1caf07d3ca9c24a96b95ea5c9414aa5dfab1))
(k 8 11 0x125336423d525639254c5cb4d1ea3d64a1ca7d18ecd8a9254cd317e925092b1ebf0b2a46394e2552efd58890bd46693363a4315097455ea84853a1cb198b951b4124217325424f54b8c715e89125848c77aa5e7e1251532d45d3e0e31c953162b05172137a1a35ea11af545844cdc27e7e60bdc2269a98a2aa717227d9611e8d043449fd5620c8f45a5dca13798a0e9f1caa7689250b99ba4b0b09b9fb417a8f5c38b960a358f1d)))))))))
(br 75
(br 127
(br 149
(br 159
(k 6 9 0x3eceea91ca5b8c3847ac54155d2e4f091623d4fda089ed2454d654182c4c35da22e4394ee890d1479127f066c15a2715592d1723ba344fbf5171d)
(br 147
(k 6 10 0x153695344c612e5212cd17b21895284e9484e64851dd38cd266b5ac8b91faa6a54de7b159484a6af8af19b5f218fd4de66152225ca7719a548de43046c851e3794e96ab)
(k 8 13 0x2632d1a24a9529699b110f58c953210829531925b1d2d36f6b9194b57f23c4c6223f63277a387eada89a43051417a8210eed77ec66ee294b10c6832ee470c61699aa33092f9352131923e3c779ba2c16461a48f2278714dc4f12a450e52a447bba6f493b83f5ca0da8d4a974426eea3a3c3aa0a2d53e4a9c4be2229691990a342fa624b5ae710fdbbd0c47298790e290ab23f49527e5a5f095389bc11b19bb8e929e6e7f2188f08e771fa11c3f3897c1bd1e5dc3f2f90c5dd371e4ee1345aac4de3a26f05888d73049b8453b91f4dcf84452b2d4149e02755377ac89537c14ac89537cb4f64b50520b350f5414ee222336b87aa0a5f20a4344a348e9ae37bf422f493baa55733)))
(br 139
(k 8 15 0x11e8acccf746447ac23de860f59fc4d31968b58ca2c448f54051e0f55ba866e23e9bbd49b89f5309f331ca55d3f7ac4e5a25ab5242f58caec23c484b547a559a2548fc862a7285392a4789e44ccdea0815aa3c7aa2493a9cfe095669dd5211225446952f5adccc255cb3f9b8e9254276623d4b574a242366689a3e5a127b996b1d25af58caac6692146a3258e6a26ae51723b91ef51352a50227a952e51b1513d07aa5653433b9633d66f9f9f94711f3f58c254cd8ad0e4efb)
(br 144
(br 147
(k 6 8 0x579828d4ac5416a955d8404ead123e955589a92b09405157db344fe6e5a8772c256696566c73f455f6e5)
(br 153
(k 7 10 0x9fadcf49e9158f84d5162dd3f3d5ad048e9eb3723a16e9ac24f523b015a888aa53566cb45c9792a63ba848f808a6d5c236a25bc1eaa40454d6c95a484dd6c5b88da8d541deb64aa866e2daa4e2c549365bdae3f05)
(k 8 15 0x74cb4cd4542a4b7688b7346c2286aa1728d15295a4c147aa325dc728ef5317713ea6bb2ac9aa622a5198aa2e964d412af55ad042d4f5396f72d9fc4c17d3e459592236b26353050dcc66a26b698a7cb5a2eae474729dc72d4c5b5859aa328b20a8e89d419595d9357d84260a7296cab3b85c9530503fc24e5298e531aec1cab923aad3f5b13572cc6961ca4f9375b7b8224a117d762828eb94f50bbadc15361362645d7dc15536d113729ea2b2d1152f552d5382d44c291d336b2548a915182d4df633505a5cd67f370fba98fb2aeae2d61fc5f4f831a242e5ca5a91c3fa6ea75702197c5b8e53f8de534f917635d9ef1f)))
(k 8 13 0x474239ae8b2aec7aacab85ca2b9b998828952865b575d9f71f080d2e3a7b8a52ac47d2a50aecfb96cdc938cd49e2a8c933286456664cf16ab24efb8f82de9b91c77459574b8987a949a5cb47d9366b8143498296cf53bc567ea908b748e9559278c88fa3a9389fa4e849de6eab09ac264efb669132628f8bb13a5d9574b93c65fa47c2868d8c94b4fe3b0915b8c96b8fbdc089add4c26c44dae6f3f8e8a4b349513655a263f3382b449a94b4c65a1369abdc5d8bb0d13b88946936abadcfc56c94c248b11253aae874b8e8a19774b02551b4b9faac9a9592c7a33b8772b3632b34b13d94d0e7efb0a1cb662296ab9bc4452e6e9ec744f52b1593894c14475ee4767f371167b915b7889ab89b55ca59dc8f9f8f726b4b4fe6f2d8981373bbdd176b20a28258c14a9c4e5abb29a8abee3ee5))))
(br 143
(br 123
(k 8 18 0x11916f050bbd9e0b3319aa0a264b62e27af954c4faa7338292d12a5cc144d52182ccf16ab11988a261a3451cb1d153598285660b3304b4dee512af92d95999d4c9e1772d86fa9c4e7e4dc0df055dece0f9d5c16bf330ae514890b52945e6faf83fcb9454648f5306982852c148cc468b43458b52a616a52953537ccb5198bb2cb18e62be144565f0b94f8de3193c02756735389fa549a431b5e0a88d64143057e9356b8b32d2e58cc7496a6f134588ecfc38850c9e273186f214568b1372b82fc167e0fe2facc5b49182cfc676301a33534891b8c1490c46b28eccd3612a3bc4c1c49bac8acc94959685cd65530555dac41d6a13c4a967318d11fc95a983956e7d2b2254a650e047c92b6f9f96c0f99993ece214b79fa6c15295a99671bd779f9ee0b3b)
(br 87
(br 140
(k 6 11 0x1c485912832724e54795a6a4164295105445122ecfbb992185d14396da65cc4888e5969354162a21735059c56770590d8c4a83e93a8ec151144ccc959112a4505f6e91fb3d728e52c64327)
(br 150
(k 7 16 0xa185b5176b85cfc90a1763095ba4b5d260b331f226a60e7e2dd12f527f4517627f6d5847cd24e23a45299b49549fa5bd660a395218982954505d829fb594ad243894a2e88b4187cc143e6729fd66da39626f585d5c17345db5eaa48b6a4a43a2ec62636b58e7f470aca26fd27e5cc92ad6b2f9858a927af98ac9c41482aa67e2d44aa4b059084ea3b052d5f307)
(k 8 13 0x44d0702db967e394f993c2c9390b4551146952ab13e4ee4204a9969f2ce7715b18a11112e2a19aa57152927ac86ae2776b56454ab2571fa6f1ca54adc14b711769550a7c16dca49642b516e11a562a48d8a9ca899f8712343d431cae869511250888d5e8616f41446561c48d2de429f0957e96ef924a2548928b2b45956284e92aa892232565aa6670524e242cd859fa16d110e69f22283a4e6fb782d4cd9094d275cb0b23459942fd2884564e8d105496424964f0b256415cafd3e8254b65d102891ccb189e59a1c50a7d52fb)))
(k 8 14 0x1352235750c3bd8c08b96e0e167dcfd3325a8985d05b9da56135389fa5d13e3c45a769f8288aa948cbf4b593815260cb5f3151fb1199b5c42d1310b454b7415a87eb2c474832856289c2d2b9687f2d414c83158b70b1ca2751544a6e0a4449fb2d2b0e94ad6a44e5b0b938d116a4b5fa8889d20c96a7e0acb1fa415f29b998e52d496a261fce53460b3f2725a905465424498c16a52cb5f288c5c448464a66f50a7d76b708bc554a22ea6c551111d8acb59a2432d093c86828ec544864af95a92102dd676bb682b96f6ba18aca56162a62a0cda4d642d5362e6166f28ab790cfc3468a26c26ed665aa4b7ac951344f99dcce0b07)))
(br 159
(br 139
(k 8 13 0x23b131672528e3a56f072622cc777baacad9760b742e26a58e8e9098c1e16a58a82ce630b66bc4bda4e9a8b12a4e52947f17685a7cee4d44c4e95bb2cab0529f6270b2f88b42c5dadd1e2d57d16b4711ea52b6455964faa445596b71422cd6a162cd296630b83cb40ee9f849565dc2d917830953a4b75b8593322d9737216294b9a19438385997ca985bb1cdcfe0e99abd429a5a9ed653e51c8110217c839aa7c9efb)
(br 131
(k 8 13 0x3e4d12169f0f77ccb42865bc861224f497c85349f54bc4514954d8fb54be64a1425cc844dbe63ab52524b63a0a596ac54d28a85a4b2978892bec8e9363eccb24b3b9388ea96872d84b341d2811671d9688d2426f11d9091a3351354a04b75a8953c450840a352b2d12a4b616266f1a6a52a952c544688b54921476162a446c7525af90b2a4ae16613b215cc2c52642a9ac825b594aaaaa123ae907d90ae45c89512b590674591eb51724a8da50a25669b16a57a34de1f26312a50a6c68a344faa54a2cc299d24744ec85730b0be47aec7ca6d6f05)
(br 123
(k 6 9 0x49492c849b89b287054b64a4b4a1c16420b35a8b3559974b4ee4f0909ac951d23b415a872a424d63a6f52e6e3e4295f31d335e22c446d051d0b52a5d250cd65b13)
(br 107
(k 7 11 0x135116ac88d3f54a90cac9a84fcd64a11d566867e9748e9ea7ea0656166b593c24415591f6810fda68525f6952284abedeaa59583e5069523c9a8953a54a3f57e4f150988f73b52905ac87e8a92ed6482893be4a92e96aa50896895335af9392d68f13)
(br 99
(k 8 14 0xdf513f535052bf51690cac448832e53e50d35929331fa46a2e5619a7e87f334fd28929a1bec4a87120c4694a95b29132d93c241fa5494c831ec415fa8b958a51f32d166334b99dcde2cd1efb93c5482a5a2ce2f17e762dc9a96e4690c3f96d7612d5297d5654b4ae72fd20a96cd517131673785f0d8408fa5f15898972392a42e4890775c8e4be4c42fadd1e1b042a92f51f6206929522482ae4be26f8f378aca611e22ab92fd2c0424fae4892f8f52245f4786c59840ae4892f8acc65053714a2f14a770a54a9fc58896a952a4497cb61fa66bc4509722947d4ac14388b11c4ee46cb5170b)
(k 7 11 0xb396c2513282859f21670942d139691332d0b78a3c505ca85a26226fd78d9c85a2616cb34ad0b44cdf37095ab21665ba1d2d6a3344492ae509572a34254bafd7d87e96af923a40ace5a0fd98a92fb0748ee0b90ef72b85826ae53e696b511a528fd7cbc4549cb2d89816e5b4187e91a5b17dfc5b853468c68f1633f4631f29aaa4408a93c54b77138890a25d304f12aebe304468c65d379de2aaf))))))
(br 87
(br 147
(k 8 14 0x4496665957091667cc5492c2c2d5f216d66f116215da59d27bb9622444a5ace3b1910b72989217257ca6a83812b4b176e988b968655c4491e21aae572d03e4b396d2eb24aca516a3950252be67639472a0472a94f9a69014b4336c6ab8669dcb3a5c2c2cec60a6219deaf159abec8a88c9f7850fb74d3463176658cb2ee3214d5677728fb2036718c5d88f559ddf2565414d4e53e44a99a17c54a6a8319276465ca2272d1d31954b2c50c8fa58711bc86ab958cd0409c6128aad41765a66cec4a45acd4fd84843aa62afb59dfc7c9962ce1625429a3d562ac6305b7eaa485acde23e423e165d98c89d4c158e72b2ce5a16c39cac729f2408de4f7ddbc8a92d1569d1424f5254c65aa50c6b57c88cd9c4798c44e5a8c9ddca095ac9cc2b1194a91947506cb2ae5610c2b1199d96d675f)
(k 7 10 0x4649f22227b7f59e3af920b2126a08cc75ca51af92db784f2ce5b9d80fb197296c949f232d4b98a2e8f1327626705216b57c84b616cd28e7b8a3ca559ab882d5f1e47478cf4319662d5172db7d0c82a3241446a12b545846a0acd5dcce4307))
(br 79
(k 8 12 0x2023a49584ad44b66a7d88ee3c48cb617052233317216f92c25117d95f2ae19a5348d2c4244acb64a2dcb98edbe16c731e1078f1058c9735f27a8255bdc05e73105334c6bb3ed8e7b90b58c63919a4a42466aebb3de6e454389118c855cef2d19ca62235731aec5d91545d7e862329d12545552a2a328b1214660a8a91945aec8c99a7c8a15d854b35177f99c1c9686694ec62ec2f9068b639532adee3d4669ee8907d66bc66654d6319a5d88345b1c969594a90166ccc99956f7af81765396dfc9cd9c459f72b090bd5f642d1610e630fe4a94d77371e222cfa22ccb50ccedf17)
(br 71
(k 8 15 0x1133f4afa328992157e174b109afccc318e618c362c6322ce2a2c419a7fb193aa53d87b5d858cf614d772d2168abeede039cacbb84a2a78858a96327b25b0baf855bf402f8aa565a4ea944251595ad5ae3945ecc69b2ec7885dac4e996dbc455134d9775f5bc9c232495197db951593844bd6664cc29aed6e162fb2ec2ee4f830a645c4d8e1193e5ca8ac9c8a9eb33176b705dbe458c2e5a42e32c7af8f514a3edcb2722a7accc0da969cd965dadc12b5894a732567b2168b0fe3d916bb9687b13df6c7b7c5c8b88a8bb1eec73b23b4363852b1c7ca6c7cc2cbb9383365a8ed0c19a2de0b210cd96a0b1da1aec58e1650df65dc9c49cf6458f94dccedf07)
(br 63
(k 8 12 0x12d0e5538b66352ef61af7b1574ba9bdc26d668ca125040c6b5bdaa7358982ccb63dbf4858ee12a7b95a9459a56b56b84ecbb848a58a85b85cb42763a52c658e2562f1d289cdd6f2716353855976a79384ac2c7b2ed8e14e59aa6ab7bc5c167052543e4a99090b294defb02965a95859210cdc7c95f65b2ed8e13b2d8f65dcb43e4a5c78f9294defb13a3a496a554a2cd6a454b50f33d3a513afb5c2d66eb793858df6a70b3858f67889916654a051105f4aa95f6c70b67daee2f6f)
(k 7 10 0x42d13059c2d8f3723a8a9639bc1c26afd8985a96f0714a5aa6e4c498d9c5acde671d13752e3b137c8b8aa31d11d52cc4f972bdc968d1396264062a29cb52dc2d62b354683962b3b1cb0b0cd639a2455cb4d25a898c78acd54a3343e9d2e50a57499ad119a1e502b38e85d1cd4b12d2d44954b018e8b584bdc4e9421f4a15ac4c7e8b5425ee83a55f327))))))))
(br 87
(br 125
(br 147
(br 154
(k 7 11 0x27e52a628ab9459d2a2567af911580963ac867406fa456be96acc52892c2501599f2294b58a92522a8714244b344683baa54ae901e2427452a3c599124aa66168d82358e11ae972a2480a942671eb384d5458d5727ee924b4b859012029520252ce9d4dc6123a55f1d31f0cdbfa9b4916b3d8acec27e59c956a224b33c436967096689ead62b21)
(k 8 15 0xa10c163915305ca3143f52ac194a347289562be48387ea5582394339bc394ba47ac47e9ca99a085252afd3148a8a760b965214192b944969a94ad41c52ac57c8c141c16a4798315a68e531676f9c7a042e9022547d7289fc559a42ca901569aa11c52ac507f4aad5f21fa9510b72be5075882d4e526cb418b15409f425676fd94d645059a4fcc19584cc5552255312242aa909dd2b1572bfc8ca5e095224ba2551e112771fa8fbb89c31c8e33478942224a25d23cef5f1092e9bc31d1e31c7e29c39b1ebe12a5d12a63b04df3b16672cbeb24548c860c56aa7708d749fa4c612e507f1dcba47acc5099a23284a34609bd2ac7a6823e92b314e8ab1c74919163554ed2ae59493b4f496a7a952c5f2a5))
(br 131
(k 7 11 0xa946643531f25dc4459a82a1e435722a968859f32dabcec2deae9ce2a22acd2d505252ace7ca6a8231d1f6f90d0d2f0c5338bd91a6f298a941454c942525b548cd90d0c4859a525218284aab65b19c998ac2cee23458c970b47882dec5496d073f)
(k 8 15 0xbdc2456697150a696295a4a56988b113b27e9295949494c6430b08aa635f4695919a679a9350b33f82dd7cee41c15522548f20c5669a3ec541fd2aa97ec6c4fc20a77abc664229454cfc909522a60a72a9e56ff28aac96d9588299b21b18b9b4f059f8f93951b1225988d20d436d091628b342d421ca1755305335134911b2590628b2b3e4e60e6c9cd4455424184f394ff2e0c14692cfe1828acacf91433919a89182234cd4480f1221699aa9191fe3c9067f27f0b90a56ae2cc23d4c9a9394a88923d9c3e69f1b098c84f964f2e394f9b388a8bb7c97414c988eec65da26a60867105738a163b59d5d0f1f)))
(br 140
(br 154
(k 7 10 0x42465909ada94c146caf852aa501a3c4c2a69651e56ff10bb1abe14a46a0af5476967b957077a3aae7baaca0921a388927def4b7fcbc609215d87aa3a5d2767255e2a51d332be27d2155d5cf7a18ff4565a13a4c51546a245588144506a52cd531f)
(k 8 14 0x4094afd25e8e8f7829744bd2708393cecb62274b4592f1058392fa5a2c4165f0bae9050a16089dc1e0a7aa349d93bbf94b9387ed0cc123645a3e5ea5a4b1c18247a951a2945fe96418c155c450509555a0b2f252ababe14b29a3c4dee2943dc5f888859dcf75289560a2a8d2d4459ee2becb16f3b99a0e3e25aa927452e22bba9444888d2c6f4ab051514952a2a2128ad2c8fd4d96213779da0cb5262225828aaae4ee511bafa96a392d7f90528e4b4e65ba0c22aa93baac2a505afc6cb396f338f81d90655a544751159888d552a23aa558d2c2ce3a7f8a52ce22e9131306231393cac728a2d34c18a92d09560bd56247c97a56ff0b79da5e14f2f7fc5447cdeb325ea2c1e0b21))
(br 120
(k 8 13 0xcd19a224858b6a152c4c2854a41caca78fe9e92180a22112cd23a1164ec958af948626f7242284a7216890a71fa1de16a14c90b089c2c8e8b47a958f2f10b4ec285498590b45b1c28a8b3ea5af909f5ac844bec67b844aa4cb9f93f17b42e8b470c785cbd16274f94396ee616625c2c7cb2c97865dc4a19fa2c9de6cde44c63cec3361632daf2d8286d70b45cfd07071313e87ea62a52d5421fa8ea847d10750b14ee4944e88719c8f145563fb1502085a6512cd1129d8a4a861695a958e0fae944c7c94afd0772e8f95092b488831fc874eb155220e85dcc958691fe3685d7c4549294f1108f80c2c9624aa53344053a7f2dd2d6727)
(br 130
(br 131
(k 7 11 0x4ee5af9276c725f2112a2dd424693f8599642c9dbe4c7399630712644f7b1f2cb4593f2c70b32c4b50b32d4a8b16e87b996c6396612af96584cdf2c54592131c2cd8a74cfe1642c59ac62dcec62a168bb99bc4ed6e32c8b54874cfe1683)
(br 143
(k 8 13 0xc52269289886b991c2a450c84ba454f94f827d212e9331512d27d212eaa512ab04ab14a519a39a84ba3e48938a0c29a7cbf443ab92b18e7e5dd3f156f99995f8dd9c2a6d6486aa3954a050b14c35d09925499a2d9653e362549f9d9cc0ff4f5595f1c506a97c966f72ae74941909ca2b3493940434fa42ab11b4fa0cba4cd5e2a54d670e21425b2ce6f0956293a42eee832ed64a7a7626741b38ab19685a3683abcd5f259a1c9f873958fe5c53f0e72b31838b143f45db88fea53b89fa3dca0732eccb19d7c65a8a3f8bbb99bc4fe369988d8ee2a284e6834f88928413374a351250a0d52b7)
(k 8 12 0x47a9e4b8da174b089a5430a2d425b053115184ba38a55426f0509bd1623c2a52aa18d80765daf96e6d95a0c1faa18a8a159829b2da4a843e9429911a8f528abdcc404a15294f59d2e6b2f11355cee4ad135b94915590cbc0ecb799cac5b85bcae4289cfd124fc89d5c95adc2edcaa7529434853d27a53cbc72c4e2aff1334be3a1f33329b2f908aa9434f167498d818af999a5f1d1671b9e85fc957ca6b4b059da57f7cd3c7c98e256bf334be4af7)))
(br 90
(k 8 12 0x5bbfc1f3334be3a8d85b66a94be626f724244c4a51e2ae864494b097284e9213e98b252f2b3c05f21014e96c42c8e8f59c9c42e3e338237137cc7d6e2cc2766a44e4af97b88aa127bc8484982e529a44d8a8094d0479462680a764af9023d2c963face4e5245262a92c842dd06f983d042171fa3850a427293f1f5b9132275d0e5898b33e60261166cd7b90b52430aba50d0b66c8485be60e394274b647acc7b90b4ad074aa0240447d2ab192be64f2d)
(br 85
(k 8 11 0x121a5a7e19a54c868e1ea97c551326b21ab9dc535214fc88acf333b9574cd0f1f0e58ea423e5218987cb163e97bdc3f67e13f8ab3642111aacc489089a4a7747e7f1554888a353f11b1513d8aa55ca3149d13a4491e4adbd217cc9c44d35115a1a26272273f3b8199170b02ea2e165f2164fcfc9a9627c91521a1e3e26295c451fa395b23b7f07988d3c98a9f134bd1f7b86f155a59dc4fca57ea224fd2b8aaa44551a223314951244447c552ae513a2de8f4abe64f2d)
(br 65
(k 6 10 0x14b2716e3de6a9f07aab63d51a899aa52a90c17e845c4dea11a893d62ac709acfdeb211394d52724f155288fbdd3d7e885c7deaf9)
(k 8 13 0x6396615877b1c2c7caec8f98222a40c2e5e8b07ca3cc627cc7398255132ec2cee3e43b8e7711135291ac156c42d1563889c6ccb9acbc8f5f0a5808b729c777f9ee21c959f2739391321c9098e43a9c7c98e8f04b859dc6624ef92267fa5f150a97fbd411e818a871598452054acd3148f4b14a3141759a62a04a5448cd1ea7144c2259aa94689cb04838812c5079c9ee71085c7cc77a9fa5d4a90763c90883a55f27720e57e1645696c73989aaa47abe444d1ba792f10ceec7438cd44c629c47cb2c234e22ea54858f5389972f0c2c14596c4e87aa56523d4c520f5b18b2f19aad89d3165e4acd419d9a6292b294084c4897ac84939ea6689fbd62ac74692b16e3f53d22a9fbd4bac72cd4a1ee2562aa53d49ebf5f26f))))))))
(br 99
(br 130
(br 151
(k 8 14 0x2e44a942b309d539720e29d254a1598a713a50acc737109d28529599fa751721ea85176cd5087ea32b489672acc42e72b94e944899fa203678c967216162cc85a2cb621654ce45ca031549455e568095319af87f2ba9f9bc05daecb6168c9341fd7633b990b405191fa1fc473ea0254cae964644592339494538fe392a2536337124a0ef0b1fcfa54a14999b823e02968fdb88912143ea167ea3ca2949bc7e87d8c859976167908b1729f25a80a3e1610a4a9f632a1be93b46c9fc2c458fe5b1fa5154985a337310b808fd25b0b92856e3b5d404a98cd2c496a23de324650a4ccdf1ea51734fcf62e4b691a66855334daa18a91544c251a22348aa2c8f50cb4a9226a6850cb62b01528a12be2e4a158c80d14df3953d6735)
(br 159
(k 8 14 0x5ba144d5f67b0f24690b2340b9b93511a85a94b68b16e831ae12aa95d8992956e14a245f6650cd4e92a79599fc548a92e44189e6a2e435a848d87f35a0d6e2545c92a7907d23642b5c4294cc62dcd6a152a7c5d85296f339596385a3611a7d5652b42c52850ce56f1324aac890a2a25add5995a16216a52ec61eb296ade2633a58bb16650d65351a242c955088dd251aa57d88d8d6b741a3c12a83ae53e1fa850431b5412ea342719a2cd0a532554208547adc66885334ba4847128672b34e8910915b8351224597485468b33fb440c63b4f91e23c4e05542a7c26a3ca6235590c28f4aa854a6f)
(k 8 14 0x3f48acd40855994b494adfb1b14a27725466be4e452d66a4c94a5cf69e14e5ba940cc46d25466be6f52a7caf906234b737d3e66f70a70df4f1257ba2a57ccd53cf996a7c96a3e764648c96ed7a0e6707045a951a20d6e22735106b70509074a90aa54588d21471538852168ca2d675f3784d53aa72a42348b35cfa22d2a11a4b2ecfb53a9445a167d854c6e9e4751910a54c6ebeb33f83fa547d1ea5c92a3c4fa8d2368ca84398289226308d959f6731d9775b1518da4a4cd1b8cddc5c91913d378c69150adc1e4fa232859cc530918d98d428526a5b9520fea7216a152be423aafd6d769d9f685c1d3f37)))
(br 140
(k 8 14 0x45c12a899bcfb52c9c728f709e9ef1d3d51a3d5433752a2a26e8aa960e46d071ca2223de3a7aa347b9eaa152cdf1e9f1fa4c51e395153d56e0c14688150a54f752896a54e5274275ca8aa344aa7a7ba966a2743d53e5093d4ea3480884a867a213337ba963a49cf12622675d2ee2ef514a59bf5635f0aea6b2d0b94591efd1255a46888f40d36020fa817ec754a1667ea2a81045d2d373b846cba42a9c084512e8289765a8b37823885318f528a6a41e3a5d4f873073218851ccaa6b02e8c7013791323a2d1ea5508e514a96a26f515d1cb41be90b5354a294f19ac549687adf515305025268e29ca58954ac7adf6be78987a4d34a4ca4a5a5a29787684fb1d52bf51b2f)
(br 125
(k 8 15 0x9ba1c83014a957ec9c3f64f1b41c2564f155387ea168ac9c8ac1d6649c8322246d424ea1e9e6f0c646dfa254a5378a114a5f3b9073f13112b1546845d9a4aa95761f288a743d52940a229503f668939ed2aa5599254441be2b271213d6a23964f1716346e12039a55fb0911a74c564e11a953a62f5f539fc808e22551a7a9fa1e511264444993c907444de9d5988bbd442a969092a9d53893c251111a166959393f858818bb94469174fe16f50acc6e7efd58949495010851cd1ab11fa45c1feb3273f4ca5091acd2222496208ac2ce6555086d1ccde1027f22a94a12889cd1a9552a3c468a10ba8d4a84563685cfc2e49d296133703588d594086d2266a52c5dea4d50b13a92a3685cdc14b0bac8892966a4191b177284acfdfa9f)
(br 120
(k 8 13 0x3792f98c2d1127e0faa145c4c8992f44e623d853ae49786b36a862a8d11248942598a158b344b61689a0213e47cb54242d3544847c9c495f2404b9acc4d117e8938f717942e273f4bf0e6f24a49c9aa8a2de66f707b2657695cbe022c6175f2162dc596bb0b8994d06b4ae5e8f24eafa5e9980d2c5343fa64b780a2613eb98888b1a2449fc66a7e17378e9251350d28b809749284c6168f9f93f4bc9fa5f0b45c4e2aa5)
(k 8 12 0x2354e235166f2162665d80a129f1012ec8d294de294a94fb3446c8dc249fc4c8e90f0b37890a37010238ba37092370b4fbd4234ba14e8d9a8a75282756e858b71ccbb46bd414e2b938e65dbf41c566cd08d88d5d9754e1ac8591a7e97516a53782ea340d53d4085bc5d0b469f2f527e7cbf41ccd63c86f16e7ed4d3d2a284a34baa54f83e53a1ccbb2242dcdb1546bd47cbf446962cd29a4561604687e966b36852e164b12f8082ac552a4be966b399130958ac2cfd45a951f2d)))))
(br 123
(br 85
(br 63
(k 8 13 0x39431462d6e3b3f0c544a7cb5a2ca587cd2cee1ca7ca6c338ee474aecb5ca5b12d26b2554d2e7e1f283096238ee8945c4c4fc77449314fd8a1ca52cc4444a233b15f209bb1501a9d3d190f93f67f135494f22280a33632228cd2d672704f917374b505135598b590c063a1667fcb4485fea924259c06332f22688a823148982862a82f928813a9c99a7145dad1396862a0a8c8892ced689a2c8c8713151982d8d531f1122cd6a66888c9535628628e588d4c223254069f6314e4c6a77b16644892acc7720d8b5ba08b316681166b53942268d449665dc8d1ed4ac58c8728a5446322228d62d4c29c862255d2dd6e5b17)
(k 8 12 0x22610545acd5b9793c54bfc5991f7c91111f4bc9efd54889d7cff14a46af64f459dc4e882d352a24f0944c88d3c3b84e9c48545c7df26f0ce279170e97299dfe1fa4169ef90763394b297274cd2f27b94dea720a8992744df2059b9632fd26b05978a945d312a6f91f28b96c4d60a8b917c58b3b590c2cc7e1f2c53348e8b8fa1c8ea2e9b90945e4a8f862bfc84a2e80cd472c466241421c5c1ac871f59850884a044ac45320c592cd50a2aec538ccc2148620ca145c7df214c549ac6f18a22ec52ba2d129f))
(br 90
(k 8 13 0x27e8b2a413f254e223a2cbeb304f3e9124fd1f3187d728a13942151b8fbe44fdf25499d06b71ca49478902c57c8e518a44be53252889548808b67b1013c48da4f4b2d884c9cd63da7442502955982cce29d2954b10125566cd22e20566495f2528894cbc45985d5287d7c8a541aa5162a493be4426c613c952dcfc414d23a8809ed4ab308295269338691d4e2335328b4d9fc41d09b18279bc839984f3e48ccbe9623e2fccc3e8e26f0e28307c9f4de672f6426c67f4d91d4149aa2ea50a1a4925a0a2e2a602f98d90752d1b14a395f209f3383a0c529334bcf12160e7c9bd169f)
(br 130
(br 55
(k 7 12 0x27446a7c68c1c41d3f3e5424944d89baf98ce54e89b1ad3eb729a7c9721f285508e5121496668dbe53aa70d64596e42827a0e3d93e8b29a2d91f2dd192e8f6910d65392d195165b88b3d9fc27b1b47d1a47d6e27ab7ac8fa856885bc1c9f81375f31adc53a7e671d27292a6f1b1a2508b748c7df22e4369731f2a28ea373d465caa5)
(br 65
(k 7 10 0x68c654a9fd2c52da244a3a90d6c9d892a94b79fc1c7fa7e1724f10a9b145464139754a5ca2d3f330b72245388527a953e2dca91355496ef926a2027d315f2a53fc6c10f536589aa9449552a7be63605896ea6872dc2e49e9f073549fe771f)
(k 8 13 0x22c8ecfd2f0a526a9d8d9fc43a7e2965e2945289d59d7d2f3f96c18c774d89b5383b1ac9b4f89b46cfe26ca714e7125eb325e8fdcc8e11b599fc278feb71364596e1f24d93d0e294ff731fe274a5184cd3fe1cb60a522d3f332022cca58ccbc5287f16c2da2d660b3a79fc9f405f31ba589f13f3f41c2650e274953f93eb32c47c92a26d3aa711926d4e2cc8b1017ca64fe22c4d912854fa966e7927e5288526e872dc21e6e3f8f890aa48fa9490cfdfe0d6730e64f459c64d645d2c6694a4ec4d54b1b26c3f374fa842d8a91531907f21c9f54cdc3953a21c8da428c8cc1f8fe4754d35122dc4fc445ba3b2183846e963fc8b4ed1b56c859ba7c5ba3e2de322dc7b8892d23e2a55d8cd342f94e1ac8b4dd3f112e83fc648d9338cd2c4d96e3f96c8da3247d19a6a0f3742b4427e228f93347632e55291f4867e8d)))
(k 8 15 0x1012b71709d5c9524444fc5c548a96889d40cd54ac53f4538a53f8a54a42dd4b118f84dd1d63d1f88a953ee52128088b27e2e44481236b70a5a5b110ff3552b444f92752c5d8a1527b305fa083aba3a93a9531304263334754a60e3c548830fb1d52c7c549822554afd1353fc4dca8d074a029f9a83f9f449cfb257c95b097d36031b8b83fa743fa949f02de7e26ca53793ef992c1c06f92a74a3aa5f21fcb71179ccb54b13049c89add3a5494af912541c5e9e0838dcd5174fc458a18a4490a9f11145cfe4d53eb32c59af105396e6f7c91f59835a444dcba8b4f845d3f0926a9bbe58a1bc4d462c74849e28552a7d9a2541828da0b447c9661f259c9c734e8b31cc89ce5164d4f954cb5faa1))))
(br 93
(br 91
(k 8 13 0xe5112a90c51e67a90a7c4f98a09fbfe4284a7dea01b6429f46bd447df222e3ccf53ea522e898f2c5968a9242748f29f8ca848bbc409f46d6c549caa51214fcfe6e13e9fcf4484a54f89f9fcde6613f2d09f9bcccf94841833bcdd3e47cfe0e14a89a4b730516929fab89f1dcff5f068a269a64d6b9fcde3f051f21bd1222e6b09b8df3d408828ed0aa14f883c8452b940d26f3690af94d86f1f2e50e545d3237a0447c47afa964fd1537a7d1eb5)
(br 83
(k 7 11 0x5bc7d9fc0fcde24e730fb939bece3b23a1fc6f54e960fbc79fe6e0cf05998a101be971572bee4e632624d54ab184565a3c9fc3fd8c8edbe5e10533cdcab1375088e669f097bec1574fa36433782c1c13efb4aa5e2ac3fcde3a11a9b8a523e5a235118caac5c92a12af9264ca4b4f246bedca2329ba845091eab1674a852a35359e8ff90bedeb17)
(br 79
(k 8 14 0x14f99aac9983e25a90a244d52144d2cfe52c1fe435b0baa524331ab88ea626d2b88ea626d0234cdadc164226a3151aa18ea328933cdc9f89d99c8fd5c52d7c8e19d1f00ce8d90bfc50a960a14a9b1026b5acfdf60774ccceaba92315054967ed10238a8aaa50d6cfb33bfd1a2a28d668aba7eff2828ea056b219bc1c46478d65029a86e29452a6acd2380ef154ab149092af50da2967a2965a7922a4d5ca27b3f224ff7a88acf48552a344d4a51fa3e2e4a1254c63e48127f35294d6b57d88fd8c47d6c314a15249a8092f5c94421ab24b622f92029a8b1a6698a7f414b5fe4b4fb484cd889b44aa5e4948abed197292d3fdea89558175113194a1122999e7f5b2222d5fe52b3635ccc336be9795f99842922a58d855c24295417abee7e7722227f637dc7e6f17)
(k 6 10 0x13f08cce16a7d8cf3f9381ba845091c47d3344e5a49e32ab1024a9274fcda284cd44bee2e13f8b9171b8f923d7c415421f33f233175abee0e8f))))
(br 69
(br 159
(br 79
(k 7 10 0x20a8ecdc4166e25b1f05d2960b1b418f915c4158a4551a5f55b5c26b838584de364857b85ad47cbc5061fe7c93c309024c57b50e6b0b55c5c1426bb58b532c163c4828cd1532d416677b066aa56b6b1025292d456d70b41833c148591a415f2a50a8af69b1730b90ad4df07)
(k 8 16 0x2ac84d1d170711675f4daf64561612182a2baf5ed070700bc9d899658dbf5e2226a582947089ad65a78c5c1e29d082b160e3c626a52f85a953133fd7c1fd6a82e1c82c6c0baa5789fe0b54091a9d294be414a9152b546cff4b2d811a992956a08d4e94b057897c5a9e21e31b2d9fe6e0623faa407d7cd2d1b899d2a508db454b0511ea11e28d88d87fa5cd64254ad50620c389065993c22b2f45d3922e5d22f7b2787b282fd243057f9dc5289cb452a44cf945d8a2d47ea547890525a74e22265ecf12eb45174697c0bb0907195a27056284aa262f12a717ea3d56d7))
(br 141
(k 7 13 0x1127f1e28314a5a943370a0a0d6b572423f812b82e3dfa85d3c7a9fb47059d252ba7e6cde0bed790590d5c4863f4710509e928bd3d060f1414142fd42cdeb3a48b2bf6574f29a16ede5fc7ebc453d4b05278a10be11a4f4f91eaf2fa589d06e33a9e6f0b3548a5788b345e9e7f16a53c5f33826a8d52966f10a55356aa93fe3c828a93f82160a43d347acc53f571119087320a308e76f222a99ac7e6ed7)
(k 8 11 0x22209f358b8a53e48383a3ca79312966e464cd4bc65cdc658f290a0c4c52d466ae22b11222f98faae2e55c1f5ac4e99a4656a20ac57c9bc4151922b6bab882d1482c649e8383a7c8f89f25e8b89a9753ea525ea9468a925ea5788fd12a8d0874faa47f93e23ef90dcde47a95421527e90921d8b3115245d11629faf91fe1e25d2f8de096279dd1ea51524bdfa2568b9747ea3d4a47d2f62c555622e26eff9096c8aa0f1f1fe484be1352ec55074fd5d6ad7)))
(br 63
(br 141
(k 8 14 0xfb166315e22956b3712a26a4dc553e45c7b27e9b0892993545d064da7d4a16d1511f4dd4a4e9bc8289283ec967e9bc14e952bc45294f49cde0ac8096c78a4e179b8331354e92a5ba5ad5661faf124280a26b510efb54b5c5a66a4aede9382cda30520b2ba784ddd2a51d29e854d64a51d33572854d64a508d1950a23553357abee2ea708d2e8f211b27a5863224275053cacc6614e633783153f1f15235e0a411055287898d3223f054f9743954a16a634c8b54f9e5062d44f16a6884f112b520d531314f5283bcdc6f14a54a0e3f051e23954a4e9e49611a0838fa460aa518a4850559a7462a64b6b7)
(k 8 12 0x9520c8a91572bec4498a334fd6888372aaca9202728994aad47d93a254899f24ad7d175293f3e490aa4b54d8465fa9d14a15f35d2e162749584ad566d71124e93b4ad4a11ed11caa9418a918a92906225f242dd23e50b89a942cdfa444f945d8a9d788e523af91ca0f289404a5b15f29d1137c9caa50834688d44aa56ab704ac5c3ee7af91f655acc2ccf93c8f174c754a2828c8d17faac8a96303ccf48adcebe486c643043b9ac6294da235327b8bbedca3ec77055dde972b2cdfaa7))
(k 8 14 0x3d5f72f23c1d8f219a3b5096a1529aa226314df69f22e16a95882a149d689be9e26aa6a25310b343882acd373797827a6c8f9fb5c41842b445ac9cde03c9be6e9b16a4d8de839f85ac853eb70a9042e5ab529ef141854be4a514a29476779b8a51c452a347c94aa97da7e2e2429f04b41a3c16a27c4fa6e2782dc4c1b7850a2a4ac2754a0c1d82d4be0b9b9051e5069fabc7d6e45c4a84693d520957d8bf5753cbc20b2143c7c988b51bd154aa3c6297213d3a1e22b3ecda61c2b52cfb45c5095247d6b358aa7dae0775092b548314e59b8a98cd2c0fd4b2b7f8e9294de26e1be331f43adc4e9623c519232395f6ff1f307528e51156ba0e955aa3c7f87c9198aa9452a32fd5084ebf495a95e23fc264b12951e12b0912b157fb94fd7da9e4e73)))))))))
(br 124
(br 126
(br 95
(br 74
(k 8 13 0x95cfd0b2164795757bfc1edae0561fa2c5b28e1a47545a3ccb1220fa75508e5212ac9049158cfd2e11e7711e65a5c22a8765d8c25c876595642657575784d6beb39291ce8e7726a85845d5cafa3a1e371f162264b78a92849aac6aa7b2ac88896d5525588489d542cb29a89a2244532444a1106b165d2e3e123392ac99272b784520a84aceaa7b9190d4a4b5929a3c942464a496974526a4cc4e36f72ae48e369ea4a2bd3215e3fc2c3f95e6b92d1e097508b196a3f121428fa1371153c8a7a86ac5111322172b26d0486c8ede4ad0b2571b2364b8fe8f2646f27)
(br 78
(k 8 14 0x236899d421d233ca82e512720d56475594e527d08ab0eb05b088e848c9efa651624c956791ef2311b3acb662152d746de24ac8b16e3a9322569fd1e4e8fc6c0c77b4ae4f0b11b7b8918fc14fb2504cd265682889843795264a106791ee44ea693df48592b89872c9e374109f4cc8e625f5230b29199448dee93d06221564ae168dc9de24444ba4f7d15665132559e427e623dd5620c9f4cc8c534ab93bc47ba7b0538b144952288a46b4845cfc5593585854d1e37277883aa442c50e3a9f65b0d11623c8b3188fcf60a49d0e415625251d154c529248e7b052888711f13063a49c4eaa1)
(k 7 11 0x46c7fa36899558f89123f1b929f4b11ee43819e167124a47e7e959ed2e1d446dee671e2829c51608dd04cef72563d93f85a5c8d95631911549fc85891cc446ccb118f9472368fc448e93f237ba2d3222c2172b4b87b9751611f45cad2726d2442493c2d1b9593941445845dae0b498f85d23e8ddad1d236f148e6271085cc438cac3a9b52e21d520ce9945c4d42c5)))
(br 130
(br 143
(k 8 14 0x6b9627112513f3d20e6bd44a9388a491ea50e69d48891abc2beab2558a541ae4faac9ea746b9324f53b5138b144c8b762825c6f39abcb12ad2ad106fb5a4644ccb5291d0a2c52ee16796d263a2cc7b5f6a6a52569489f2467a898296a9a965b4950c31cf7a5a573f8e94ee227a37a6a851c44c84b8de5d42aec95adc9fa264b47d41a95ae10eaf116a58c242952f75587344c4fa1c6591e9713eaaa770713b4fbdc2952e295ee5db5d2aa1)
(k 8 14 0x2722763aa1899395551b928710a52de4a9d6bcfc4a9a25096154429ee2a112ad1a2a7624427eb19dce458c7450d3b4f94f27c91aaa3b1b0955895568cce4af70a91a2adac42c891e2d79ad9ae5e4d738a746b93958a964a1771b2871d23a25b4f4ee3785196899942ec65a7e473d25291818f3d4fc8ca1a7b2909de06931da29ae852a69ea75421579cc8c9eadb291a20b2f1344d2ad89fa95af252a24e5431d6285265296c6d1311b27373378a534415e93aaac5062666f2952f250af9e8af4884194e48abe725d828471579775729c914fc8d2b07))
(br 120
(k 8 12 0x508a758952262509d54b1326210e92d1d1d8d89713b398989cc4d8e274b14f45063614b0b2ae722bf7b46e571357c9c2949d478710fe9d938a1116a915719d52c51253e8b6264c5286f2a50ab4b88f45a767ed71524e88da8b472ec478979fb5ca389da3d3f6bcc4a784ba742952e45cc485c9e7e29416eb69d57ce62622c89a46a113e4c542c51236282bcd2c52c2229f64a9d9e85150a2aac1a7b5b27b45929f41f441d150a52a856307)
(br 85
(k 8 11 0x55d77132ae4f4959393e2ed4e18b132552eff0c526c55e6a244ca954b82552ecb0774b90f5757c7c0a725c753a1c4ff22225ed65327242892a7d335724a419ed8a5847b1c47293e272711ec776f2a52a2631d067b79531350bdc4b89fc4c1766b89abe4e45435e86959272767a791392853a25d8b13111a58cb48e7a48c3daa626957f93124e9ec444e87fb5d396292b137bd041fe4750d7bd14688f786cd435d238fa17254e865bdd3d52857c9ca49119e8a725c9ac9e1aff03dccc3dc9e1af715e0eb6d162a8d6491868f72957115e7bac4d184c7d2b2d)
(br 80
(k 8 14 0x27b1523e474c79fa3623b557bdc42654e5b90f5b1094fd2e8d93f46d8e4d49dd55ee5313e7f8839bc45bfe263fd0731c8b4fe7a1feb12cc8d8f6a77bd1441d319e8972dc21ede54abe2608343adca97bb147baf22529dac453bdc4ca1713988bb5e4b39ea9431c914e51da2863d149caea18e57c4e8b713a9614c49ca1b272573d9d95f0ceaf47d0e9d15e4f94a216ff29caf0fe523fc79454af27cea0faaf07d579769f4c9073dc8ac7d0e95141a284898c87505094d48e89a38944ca2e345127b6cc5493a88e841adccb2d966f723620cfab11974924647e133d528d741c588914270b1f109236f7838a53dc8da13754d63f491029a89320f1b1223ea131f3ad5484894c7d0952cf41451f6e2632e240a1cba13baae44aa8fa41cff3de8b713ac352b2d)
(br 150
(k 7 11 0x4443ec9486883928fa0c62a676f721cca1f4589c4ea9d07598a942b28f35e4e13b91c445493b93c35ee4f4608a9af8b13aa530d7f8c109158aa35f1621d6ab714a45b5ae52dfe4945655e8f93c2c0eaaf6088f252ff3dd62535a3098f86095510f3d30623e772520e443ba8a304bb27e7a2ec5eeb2c1929c4a6a521af2785a87490d72291fa6b460e95)
(k 8 12 0x1552741e4c2a50f759859d150a136e54e8438af26e271f27b071362769b89bdcfb251694ec342985b93471a28b12cc41add324f495cd413e2c9e68a8524aa08f2609d42654e654eb442656e41e7a15f1f27b07438b727e27298d5d5f1f24e5dc1c54931294ea0bf3f4cbfe264ec5068a8b26c1d48352883549edeec509f8394b4fe3e1edee3046f27c69294b0a4a2c616598651e4e21b948cb49c1e5553dbfc1de4a2aa7b89bdcaaa1a1ec7792c1cea42c85c7c1bc8a1762beaa451e8cb0707a32bdd0e95)))))))
(br 78
(br 131
(br 130
(k 8 13 0x4cd39264851334790a6f0478fb2d8589135d36b710d999526291d35c80aa49998e9b0fd4c5994e18e7b0de479121bc8fb4c6d6e3dc256362375f48c9f390f722c699c9aef10e235de250a1536023d7e725b8b72953f1b0a19c90ac7202224a125672af858d7474225e238943396292c4aa1a929259094514b638dbec57e7e9182a64a48e72c716eaf9693b4fca2a732327f1f2031d7b925047d6d6ea1c04aca2e91ce6673d)
(k 8 12 0x12d1f64c4b7295ae3ec974f8d713e2dca56bbc45789f35e42fb9287fadc3da4e50c8e3ac52669392724e95b49330c193c754213950ac44e64f3d7d84acf423d8e57ac42c49dbde4a2a53935c9f4a893ac4ea970950e275a3a72a19688512762848d344fa72a3d6c51d52d792bdc488d26ba1c1664a3eac5e30d1533ee8e254ad8c5a0a47131328bc867249d21808919e29cac4f78689ca3c3ed2e9b2dc588f780c9e5a276f72432720298cb4609215bcde3ab5))
(br 96
(k 7 11 0x12d2662c65a227239e91f3fc4fcba3acb41b56f375095625cab2867f2129b18f0b7dbd492887b48ff5591f3fca5c6d420a18ba55f63d4a5a1c3d52e55ac47f8a1404d74f54e9596c34339424a87ac84b12551e49c3d90620e4e9b07d8e9fdee0fa9b0fa36a3d6eb5)
(br 136
(k 8 12 0x26423e772d1437f92d3d90aab112f11364487d8090922f45928654742de3e2be4e2368bc06828f5f87b028a647b44c94328f70155b942648f1a4622ac0957e99389634949b93792b941feab9ba471d1375e63a47d271ca4f937bdbde4b69288990f6fb132ab08123c9ca657e1edf6151477b85fcae4e51c25e9699cae7a1a45972946824c4988bfb6cd40999bbdd5604ba2ce2995fc744b8830e31d7bcf4ca14b6d0af27e8e45e57251137bcf5e2c511e4c91f918c547434a3c993ec8da668f85fa3b4593c8ed20bdc4e9f3310a4766b1b23a1074d628f725761929811a452cfe55c766b2712b4e58a92c5de22d74f2d6ff2dc639fe2c45d8ba3e5b0d)
(br 141
(br 66
(k 7 11 0x93c34df2326209f7bc5d356291d45c258631fe4ef786bc41e3173dd1f9288f0e31747dea0a953c5c58942c70b192a1af7bf8b10f278c5d1fb49cb050692044167ea914a7f5390d14f08e7272c158efb)
(br 71
(k 7 12 0x92c142c486a4a3d82ce42dd0b3960a7d812d6e333eede2d424ce582a0c086b72782ca4cfe45afcfb9c845afd691069097e4b3ede3170e5284fb4e58e1fd3909f258bf415ca735bc7c4a9a20f2731bc968b7a5abd6a2dc2c61a89abde221ac715f4b7d84c8d22b3ac9285980848c95018698ab302866b0d3146e43a541fc7313cb3af84056f418bb957f27)
(k 8 13 0xf1495611e2b898c5a8929457e58d34509620e62d9fc935fc5c47e9609f86bdd1f378f75a89f0a2f713f9c953175f81c61a9f0f72fe1b1778863ce48283cafe2e9308bbc41f4a30586a44538712a57e7fb492c5054d2890e48c1febf37809412a44c67f398b89b5a8a94e60ae511d2728e94f258698a2249b5a8c54d4628f43795f45508434e64950d48cfe434e510b3f9273fa6944398650ba4d0912d896794fcff170729ce2e875fc9c29ce541882a9caf7d8b31277ba256a1630d13e4b163171ee14e5ac355f277887f21af729c62878d861b69038a2c7adc48b902459fc4f8f672435317891f40441b14406faf522f0d5492c8bbec26aa92058a07f53cfd1386c9d7e99)))
(br 91
(br 146
(k 8 13 0x10128d7c4f91f599129908975c5c80880cf5eb2d086a274b4ac35e9662c2e4e0d74b7b8f721a85c9dd6bf06bb162615b99bdc8e9d7172929c9176b8a5a4e3b2786bc486a264253347ca0a3b1331832afc8f10231a25322570d0a091f2795c2e9a0974797f273dceb8bad48fa7e45c9195f99bdeb64e4f1245013f9ae4dc44d8e4fc9f0f7177bd6c1e2799b8b63797e314bfb48279e2791ee6f2ff2a7f35c964ac45d237bd6c95a724b68278a027f35e7b05)
(k 8 16 0x25a202ff86c8c9ea1b1f0eb9390d27a5fc75fe49c62c250d8f85fc748686917e7f84c7ebe6310b599120319e4e30942cf54357e2fc26a028f202895a9e299080c9d1f86a168724e435ee63a5631e171711713e72c7d2e7589f3948bc05ef05043b154226ea0b157e22e35cc54d64f0d7888ea42c511da9a4e72cc423e5fa5c356a12b9bc5d1f0911327186a0369394285494de3e4248f4fe2f3d82d347a917628f59694b10d95a17273dd7e4b44390b96bd445e4644d179bb15423149892745d8a49e6b0d7895307d9bb942fa274b226a9ccc89a3eaf12e42e6e42d218090d89c9d6a4dd131494dd8e95c5c4f52145e66202ad9361669fa863a31e8b3d91bde0b39))
(br 71
(k 7 12 0x8b0b17db1e1618b3f89b5c8684f54ba3b9451d355f880cd45f98f47a5c35f615e15f4b86bec3ed4b9092a25562b509ca02b53197b959011270d31566bf8594b216bf28ef189c9c474a5d1d2e255532c44bace4e1f67592a9721d5e1f70b20a7f63c7c1f6404e54bc2d8e75858cb429d9310d2e4b4e52d4e7471625aa4c58a964f17)
(k 8 14 0x539664162ef720ac70f7538629529722dae1c4a963cfc2964e49ca90fb93a9dae283172261e262c8d16286a548e2f5f0914264657e262162f3f7b8415f6a7639fc4ba668598e28f218b905156a7244a3c5c29c91828c58b8a724613237ba7c598c65498e3ed131f68999c5ad5e4eaf16a828af7d84b93ef7112af348af0a57bb14d13f852c15ae25cd70c57ba7caf55c7c8f845c8c459ac8f98dee205235b47bcd444d17a0b150b0a3d2e1a1074162c9c3ed2e0cb4b41438cd4c57bdaca621247e0b3510680c9c22f414188b3dd3ec5ab84fbac6b8ea49cb529d02319527f0711955278a2c3a88b6ba5e8635c2a4b591bdc09c31a1e6a21a973c541a3c9ccebf)))))))
(br 90
(br 142
(br 131
(k 6 9 0x23c7b889286421ee65919219b844db43e9423b9ee0ab724289898bdcb69ff219b8a10df2182b142ed6e4786111ebb09f5d89eb60972ccf64fd277f8b4459054b86f27dee7da28a1162289f5829b)
(br 146
(k 6 11 0x3c5331b1059b87f3056f1f112809013f8429e27f182974d93312c265013284d93c973eda4e55b91362bdc2c4f11d64c637375b98b170aca930d3044793301a596945de327)
(k 8 14 0x47c7f88ba5deec511f25dee9b07b8688343459e965fcadfe5264e1633308386bc4285ea98cb62e4ac5b4bf5096d58dc4989027f8f91f14b4b8a193afc95ac66eb7102136b13e9ea50b045f8b160880c9c1fe6e2143ba656226eeb49d7eff26678a6f1716214d96a86e2608c13fc7d6f430bf8fa2e3acaf7f9214347aa1aaf60886a63171138bdb49ba3f150ca448a52c4fa13191a6f212fdea86bfd6f39090a62c54c94d07f3ba656e2bc9f05b98239b68ca194c15347b4b26207f1fa661af10c626d4f3f93e857b89f50c509212fe6ec52662c50195a720852c5070d78850ac65a112529fc50a425fa7e6eb78b94b0bf8acdcc5091adcf72fd070d04db04997b8995fc064f1b)))
(br 150
(k 8 13 0x23e8497680a544aa6c4da964055215285ac419d4245d1b0ea41bdd528b24d7e106a12548aa721dd153952a44c2c7f5788fd5c86cfc17dee3dd7e204e51d63ea912a495ee9b1ee7f4bb2c4b9477fa2e42d470859e6962556240480a0485ac57f2724f179287712a5887f42d7f2745e362c482a4251c295311f5073958c2c25cbb82a429b83a3c404ca4051208350bd49ac04809050bb20d09a2c5d43752e87d1313e912f520a5f8f52ea869a1172ecc50120281137404baa11312ec83508fab11013ec167221a28a2e65121bc84f944b198a027d0409b6423dd0580a264ab70a1909014a84ba66f543490c051e1cca2a2c9b1014aa420d2834da5e0e0958dc9c58901909011c84a9632731c2c3fe02908814a9fd5e2844dac48090150c856ec1)
(br 134
(k 8 14 0x2c41f6679fa121628999d5f2713f5fc5c2fc7ba394b80bdca394d4243c5324250258abe4e8ba3c1dc9fc5d275f88992b275789f7b891a0a7ba7d0a2fc5fd1c5890b2575f077398fb33d1d7f270731fd7f1747c6c42c30afd2e8b8eb23f4745dfe0a95fc7d1b2668da2e226f10c23bd2ceb472622368b9de4b017bb2c1dd01a5880a55134b94d2973947c5892b4069691c9d5e4d54724a9ac05eec111b7b89f26244e6642d4d9cc5ca691329a839cc9de249d1b129aa97695ac5139184e656b1273130fe5f90946cc158c7c318ca18c4b8734ca0e562a529212b15dc9ca6a8e1ff4d4fbde9627e4ad9525ad23ac3d94595c6d333bc5c50c7e0ab715e4fa465147d15efb075a397652531b3c8d622765168f2549dee2ec5b8b73dce60b07)
(br 62
(br 166
(k 7 9 0xb72a4752045792b5f9964856ec516e0bab795a730523e998a92fe2a0b74dd071f17e4553f178dbd42063e858f71f7218388b98c8b9ec5f8bf8b921839d68e27e691444c5213487740adc4aa3d3e17e5b8af2de172720a2c527acc5e5725)
(k 8 13 0x4e40ffa5c86024e6634503ca825d25701b0c14608909742dd0339628a2c9e0315106809211ca44cfef7040a2c2e9029754a16bf072a543b9ca9785abd9625c5290b58abc2c52a3f8e557c7c4b93f171398d89f6291b4da4f0747825ebe25c951f68f9dc9c44d218586725d370712a49cfe14a9b4bbdd8227ca98b69b98c58a83172c298ca480c156f250406470545ec24292115f0520ae59c9212622a4ea4093151c242f74bc04bb612aa851137aa0b3965889917909cb0122a45e42f5609391139cc060e273050a92bd962170729727478759ef175bd6c3dcf1484621d4988b7809e4a242d1758d143dd961452122e7bc056e7f16220463528930fe973a87b98d290af858fe75b6b064b5d))
(k 8 14 0x90c1465c541d4f2408ca11e816284851e7544c94144790bb3aa248ba0f0192cc482a94456168982ae27217f81fcba82c963e4545dc862ef51962bd051caf70692088bdb50940afe4a242659d441cd65fa044084490792c8505c0954495ee5f9a4a59077b97f31628658b732d7e84c54adada84c1542424416921cb0992ac447d96309a52a59c690a0ade3f052967599620531928b716f3745e36bf7a8989ee9f1a40fe414b828adc2f9068f4fa047b99683aa4496b624325414fe3483f9219c90469b6852e4361a290b0bba0c966299121859098a85b93456caaacb160aa10af959ca24249e2b61143451969cdb6368385522b5920a72c269213e7b9ca992a484a9641c5952e4222e83e0682811763951742cc654ac64a95139396363044fa6492932bf03fc6d7e5060ab78f91b2fc2860a58ade2e7fbd4bb4d)))))
(br 82
(br 142
(br 130
(k 8 14 0x22e7ba871b1ea9b892c6dee8984bd0e3e56cf70de31cbb3bc6e0e14396c1c8388fb4483a3ea10cd8c47cf246e9641cdeb327e8fbd48da0e8fcded604bcb60e92883a86a12dde48f89f1fdeeb33d4959d63963737919455454327a854e4515498d899cf4516369fd26864f6724e64b5f25683a862492b4f4f542a7292d662eb70b12264a1ae8b1fd32236a11e343428854e450e3e8db4450bd44787f23d3301368a10fe991eb39163253ea6c4948da65a2107ae9329c97542c5)
(k 8 14 0xf718a9b9ea79182659d4628c54dcf59e915898629dc8b7ba641b4f558818e23017bcb44cd097f982588b72147bb04658b749d823dd32af1ee9f8d8315ef09073214ef1b2767b963278382bd6e83dc4c13dc45d6eb10af5b8af62c4e721fe49e36c108dc5d6e18e93c5d079cac418ef298a72f796889a6cc518a2368532d36751071f9133dc2f7f8b757a6646a1080c453260927298446b2f765a862227944c629253dbde46222f796aac03f9de37139891b688f745c7b9795bc4e4af1))
(br 150
(k 8 14 0xa483cc9d1b80b044ee2222f111e4fa0631750185a2ec14452a97182196f74c622ab0d7808af35d42658c14956e3fcd724e08f31a8450eaa977f893a563b9f67f6bb047fb2c10b31b048fa2f1ba484ad1e0729760c9d1792d652a3048f0b8ade7260a8457aac6b927478a96593b47d1760a546099622ea15b9e67b1518255860add422360ead78589b9eb04f245c45d03250d71ae638590b23e8ba5cfe4db04cb4a84db0411e31c2c9b6096e9728562f50890b76b9b5a22931f0a18fb2c8f9ef1b11f91a164a91f9e86f80c1c2a60e06f48b44f520f011498f8d14060f7f07f449dd6e3d450a3f2b40597752e842d1f0722ecb05d9e88dd8e027aade722a435d362770745e168f12b58a02cb065489121661ea247d3c848acd4323eb62028909e975a244a44fe6bade4b05)
(br 158
(k 8 13 0x26d3927283b1493a3e1174fd85969cc548899683865c5462c450716860ce52541e520a94ac545bbd46583ca0d6ec58b8729f45d0c59b9ea791caf74c8197312eb142dccb8b8b71969cbfcaf4cc554323196125579ae6b22265a562a45c65983157a8cb1524d8957298a5b196f522260a4a3fdeb4106bc9532608972bd973736aac8091e45c8aa3e9b163277378ac9d8226450eaa4d68223f5515f414a93526cf3158887b83bec405ee09742ccd2b8ba3e166f7167179c84cd1e22ceb4fc5c4ad427288b2c2af4fc7d9621299b447ba2f01929395151f494628afbd8266034fa8a3e4e62e92cce0f05)
(k 8 13 0x3451313642e0e2725335d6e41c6ba6539aa85ba4492b5da305113659138a90732c83974919618bce60a2a47ba04988b7789e64ac5196a18a1829254e626f52228586bc54e5899ee2261cc5542304b17d823d8b257887ace413bb0d05298fb2c94a72217296893962c1c4c8d758c960a3c44464a5090b0993047a50bec95a4a79a5860a73553c627153949591f2372b23e99a0830b44351ae999495535d0111ef109f52de35d92c16da7d))))
(br 98
(br 80
(br 141
(k 7 10 0x2ed3e5797e5316d208bb10c3b887152aa54579f64557f4509fb69ea15f052fca623c23cbb6d4a9b45fa469c8bf1ee48d5e5fe74a620e9f23c7da46afad85fbed23a29051772305fc26923ec3d87b599ce447de052b0d1762fca622e91aec83a2a91abcbfad88aabd2309945afe8b1d)
(k 8 12 0x4749f1d9748ecdc19e3a4f9c42683cc8ce2bb0f7a487fc766e78a148290a2fd753388e88329a8a972ee7e23a9bc7d5f4d23e8baea06e5d22e4af3a530bb719f875974989b5ee58c8ba4645e0b3f5d90d2047bc8c3ae7f374286d24e8110e435137ba3e5d57ce47b833909419b48fa7d2e5591f12e9f549230819ea3b372428ebdc43a464e47a476e24142ecf491c352a15c4e506f7272144e28755c7d5ecb11f48559a689c9542ad14919973112a57a6f0912313ecb989b67a12748e8a48cf7416b67120a91b2c2ee4e4ce0a4cd2791a561a4847b97657c8c57cde3b07))
(br 84
(k 7 11 0x1411d53d5f97440a630d0f71ee6bc7d2e0973ae7e415ef1f5f9f47b91553498c357e106f742c6c2fc972834d2e88dafcfa46c9f3ed238690d4dcfb0f73f93ef1428919e2f727a86872c7cfabf3dc44418995583baac8b57847d5eab4f84ac8c90c1482c5c729e282bdd2ecb0fb3292141425457d1672751217d91f1ef0d38b5c1e3213dec248cfb8fa7d2f07)
(br 74
(k 6 10 0x27e0a3c9070c238c15960e240a4e1d5278d840a0e22bf47abc23cc2829410e30524a8887b7d838a7e0b6d3e91141c4ba0a5d9e90586acc32c2be228282ed43aac467a69369110cb38c161aab)
(br 76
(k 8 14 0x21d051c45da5622e5f0ba3eb947f408f74f8858ce812169f0eb3192b454611e48d8b6758f4ee7f5f879256505214f9a20ce6327f0e9704d0d1186fe424f79e9747d3182aa128b91b3ea0d3e22e8fc6cee7f82adc1ee671d57e428416da710b741cfb3724e7b91747c5f87dbf9c495d270e5308599d7e3ee0e3ec7d9c48f8f74f97f3788dc424e7b99c755fd152eb307ba5c89a2e44e63250671fe25cca3f7b83dbde465fc463a3dc88898c947bc46fa5112e6599491c161aab)
(k 8 13 0x11d2dc5fa3c5b99641c82ce5110f76590583836a1e23871e85b96424cda45105368ee5d2983b9741de0e75a2819d6f3721a445234163a710fa0ce72974479d68a3fc9566971055d9454b90d24a7d59a6c7b9f605d5b996af22c5baee0a20ef121cf701d9756e65c152e0f77881a2553f92e5d82add0622d7e9f1575f836abe4e8b8f12048f08510a3d28c7422cd24ccf72887b78c362250d171174b8f43dcea3c505a69b596ab)))))
(br 74
(br 134
(br 80
(k 7 10 0x116ff3dc47d5e7b8e335030a5ceaa915f0b2161354327b399390b50e4642d2750e5ac10772a57e27d0b17ea98b838cd4a97b8f72469dabc4cafe4f1b1224f840a5c96bec4fc8d7625a9192d41aec4b5235dd164e2bc9c88f2be5a91c6d278583d8af389d55307)
(k 8 14 0x11b083cb55ecb1f646e0a1ae48d265a8f12d515097b92d564f58f8459973f3ad1b8588dbec2bc59a5d1f2d9398c41d2e46d097d865aac11ebb8884ec771ee4ed70a3c2545a18631ee4e7583a5e5a35e0a7112e7d8439763fcea970654452e7b32e5a1764bc1e0a9b03d902711e94345c939363fa9cb33288145d67296b30bb938c685abc22241e4f0b3182447b169953641c939172e87abb38ac65a3fc85840cf52593aaa3d10735e76948af418ff20f3b2862c48183ca5174bcb41767142d1e13685cb5274b850dfe4fcff1af173fd9c838488de7193cf54e59995f6c11114c8973ec65932bf12e7d8a6aa1169727e2a8bb1fe36fb0b11d491658830eef72028b4cafcca26c3d8348ba488ea714bc1c4b956418eacb96838a72b117641d23514060aa9))
(k 8 14 0x3a9027f94e1497fc2c858de8fc9d5f2d0939367fc54a6a021c47f9ec5d4e0419fe2b2712f0b57bec3067a42c0bb4985a5c4962e46c57c96168f11f1196ac40521ed3465cb64a23e898bf8bb2e7aa906d2cf4126e26afb22e5fcde36a1a68cb1172864645df6c19e885a851709715e7385c941d52b58b2c539ae5788fa16d745c5789b58bfd2e23e31cd447d5f0b50b065af501ccdeb1928a715e6f11b9a91b236bf23e83abe16a12a415f0b50925548b12bc48df47f26cde26c7f2a46b9ee83dac496db7d498b12fc8f16d8fb2c2fe3e7bc6e6a6d1074582fe1654a8468d64ba0cb508eb5f5630b26cde136b1285267da68345ee84a647ba2e72857c7d174fb2c48d5212e9b0baa999c1e7a216b110e8bc6c4b8a725d5216680a86a12c448d2548a02a938858c2d1f0724a27da227d395093958b2e5b05))
(br 114
(k 7 12 0x166f54044d1d51d0f747d66579f43ecb496845d4e799e82be7a7d14e8590bec215fe13d939b49980aac26d2b8ea5a5f88509b4c9826d7d892a371d10b08e71073176172546d1f2d092cf5f6857aac45f88fafc80bde5a4f50a1254cbec41a4a2628b244105164890c98c7d962456ebf010e7f173dc98c7d9645c899ec998893108a2ea0b1f5ba5cfaa9)
(k 8 12 0x5796f2315efb2962193612e438b9fe0f619cd240a5d6e1026541532a90d75491d24c8f458cb1433995325152b78284db044dc6df6b105163646e6e45c41c7e5ac70ce20c679fa5c4b6164de362c5fe236838fabd6e11357c2c9b09945e42438476728dcde26b760a8435d175994e14e4ce6eff5583ccf48da87217d8d709a86897a19c48dc2c23c6f0c659a5e0ab7588a8c34588e27d10545e36fb2ad5219c75cfd0927e56e872314535e7e639d73723e7f91faba8642df63fc9c9be6ec1042ca68fc1482a3b376388e89196f0d4760a90a7c8f8bc6d4285))))))))
(br 127
(br 139
(br 91
(br 93
(k 7 14 0x4cd0791a34849378394a7aa84918b531502889e43892e4e511418d116a8147ac47aa32106a4a5e5a16b394466e3948aa0ec53d647210f5ab8b599c4c4fd334691325a9fa0ca7548adcdd234f89186799a128d18a14a469cd425a93347e6e2247d4ba7c20da2e503fa354e41aa69a266aba0c99a5c2b68347ec73788844ad45aa7c80b967305)
(k 8 13 0x4051d99a5c2fdca47474c36332704bc144ce0a86aa4818094d8e84bafc4ce0286c144198a5fc8dcaf71195fab64144655ba6c75397bb2c13f05ac9121622d48c93d96a950656c7b5f9cc3947b5fa5e4f2b1ca27b5b1cb5f1338696c72cdc13a52a049f8e93795c6474a9a72c8d1a48c4ea04a914a9f508a98abdc55b998cb24c56dca8faf91c469424996c274f64ad97234dd6a21b2b4e41d32b0e3538c8c50e6a19bc744eaa426e96d34e22952d0fb055c90547b943194244a7d2eeb))
(br 131
(k 8 12 0x8ec8490a5a2a5439ca8e0c54657b968a93162b63cfbecafa6e4653750c4663b134b996232474d782c8537ada2c4160248d130978285ca7cd74692335c969629754ded17332a62c73920a719f8a120d520ce910ce828cd8cc751a1ec9683c5490d2129162d1c9baa620d53390c59b858cdeb64646293ea71d4b89fcb4c527e25ea71d097a9ce51e12a4f33452a5c4fd3382aa466882bee7e3ec98a7297a9c653eeb10166891a561a1639ba7f214b4ada0212a4491e97b1cce0a0b63188e47a5c40880b35054aa9ebe1219fa6f5b48c9b92d7d937add8e3220c82a7c07b0ccce8d82a9d5214cd10a529a549f823a5e66142713584649fbee429bd6c4de4282cccce9f0950f6a14ba3d8abb)
(br 96
(br 71
(k 7 10 0x3d449c749ea7f8e874b951aab07d235ca11a958a893a361afb0f2102f516a2868146c35621eb4d132468b5235630d4ac3c8aa1a288a55851f10f4b9768da888f915a4cccac89c9c56274cac21a99d867f139a898a1ab11ca5aba64f2d162529024a829c84d35d289a963a11a952124e88d4aac61a25b3f1622c4a54ac3deb19)
(k 8 14 0x44aac4a92b49817d21879ec5a9426745b5c49d593d94358893cb488a3b0f3c89107f72a14a521a3dd029d558f523a4552aa550a9c409629c94d468fb2ecc63945c942998b9558f55dcd52708b5a9eb190f713d025885aba4c62e45aa251b7f3391344438a4e436333908da795b58cfb3b81dc34e55383c16a7d2551a8f8ad9ee93c74ee4f12a25ae5539fc4a9ee25b331ef273b8409623b5cce211f49e665ca551b7f21a748a73f84cd2a77938256530d1d29cc7633a73d84b642e512790c548c88fa672d2429d9abd6ae0e540a22469ec48cfb728b523b379991d93ba44348d4aac44363291bde8697))
(br 136
(br 98
(k 7 9 0x2ac9f23cce22a52bec47aacff0f0729ec9f07bad9fd56f72328289692d999ee567d83b99d2708599a7ce511e23e2a98c3d56971563f8892143390a8d4f8529374fa644a94a7b4b893a1e47e6698a2a58d2141519adaad1ebb)
(br 138
(k 7 11 0xa54588b25d57330cd4a97247d434dccd1414dd1684cf54a0a7b1b34952e44de9a9699a56d439ea94fe1099e9334dd3d80a942ec42cce0ab946cd4a0a63270cd25cce17f012e50249d9620a5fc0472b44954c89ec150aa9)
(br 134
(k 6 12 0x51453d439ace45d96225c5f92e7b549630bba293a25cf647d6e6a5347b91e97a1ccca9a8a514a1ce5ee12a8393c649a9514aa8afb1631c5524e89d14e3949547ac5d6396632d)
(br 102
(k 7 10 0x21e7da9c22d52bf0d14660a4288f176a74aaac16255bee6a749511f611ed1a0cd67a1625592b54c57750b13c95e32eb152809223466a23c548f74cb4447c660a29ce90f743eeb194288f29cbb11953956712a41c5568113e4f4da8d4aa5c0f69727d2a097469643eede950e946a7d4e21f191013faac3f90a9713e43cda4050f99a351ea5)
(k 8 14 0x3dc54ccc891ee25c8b4647f5c8bf3a48925d534d2561fe7a8cbac5c90f344bb5485caec9990f344bba6aa512095589526d21e9917650e562276d256e9406d226a80922e923c80d0eb7334b8b9176a975a34a69d612b9aa874d4a84d6574d3dca1ab623c4b91f5b9acce028ca7422c8325c25d2a749b69a0b7415cd379ea5a11e4fc053a2ae13d95c3d1f3521f433f92d2033315d2ba42d36674310f3a44267a74a54da3a434912731d25ca14bb418851ec4ea3e673546a3220351196428cb41a7c10a5d52a525a2352e08da6ccd274b5524ad374154a4dc1ee296668db682a57733a6c1426b6d95c3da22670543c2a3339aa6e2670543e9a8921e93a6a9715b9a8e943c99a6b05b69334dc99c1447a570fa6a960223c46ba44eafd372563dcb1a1c3c589131d27b54cb662e5)))))
(br 101
(k 8 12 0x475390a9a9a864d55b50d134d1164756a54d437acc4b3a621e498a2a8b2ae8650c1b9a49591c3c56d437b84ea4ce7272567b8f73b822a5115285a1c3c4888ea35d6772d83459a4ebac4e902549270f338a6c7420a5fce4d197f4d8784ac364f2b0a5288712a50a2630d14b057b90d4564f4339a9c25b6721b5f56d43938409637b14a4552a7327a2c4b5388b14f6328b09539850d5d9ecd51945cae1e1175314293cad7324e19c8c92d86c9e56832f2545059ca9a4149aa0b39536cea7c3dd68f1725088d338792ceabaac9aa0b7b2632b172234aba188723139c59059588da192b8ca2e1e4649c99a54a84a3a1e54482cae468d082a75521430552a0dd69f)
(br 147
(k 6 8 0x17e2fd2ee54749ea9a102a58ec644e50d91a5a14b1d8cbac14ee590846a7b3533602fb15b344a523b4d0bfbfa86714b8a09013ed32b509772875a72715aac48ca951f2b)
(br 153
(k 8 13 0x284f653afc2bead93cf63394eab152bf8a93d82156a8310a10b1d4e49eab47bac112b53388e8a920a7144d0c1524848f5b7b85c99a8d122a12a49e7b5f850c145f921215566347a2c7a8d18285a92b2d08b5a92b4052b05090aad9a5a94d575014e60a4765a639a886aac436c691105ad88f17fa0cd49ba0b4355c742b6b5458671ec8f55c045a8b92266a0d182cd4b1d7da73d85896b592251e256872b4682b11655d0c2ae567a85f5a99c69c4fe0b43a49054b4bfb19ed52474a3a3aeb25a3345768296a063aab25a528955a83b9d496a3c4c4ee6755cad8a97)
(br 159
(k 7 11 0x53eae0fea73daac4748f8ca0a4845b48c72d0c9b937a1dec3151d8c8e58298f9bd6d5623c8cce5211062f91e05793218b6e50b1968abcd642253439b94353e7df6971635382bab866abaa6c753958c396ba66a72fb2322f35b2e642d8eba466728347bac1ae7b55c9aa3e26a188f7583ba5c4bc4c4de732312e6b9ec89a9f571ae7bd0c1219cc4d2e8fbd8829569b99c47937a1c756328690b5eb68b)
(k 8 15 0x72a3ac5559623952d4e56a46455b1462a332d4e6fe6728e95abab18a9908a3ca47996882aa5199c87dd1c90d3f4e18a8ccac948ab3ccb48e8b1cad538cce6fe7b13520a66c667251c98b9613571ca48d414d5198489a9c65a908a12d42366ab933a7c26ae53348cdfcce53d2323b533da9c2c68325e5623b534ad630e383038a356a1c48d58d748ea6acd968254b51fec7350aa12f6395aa7199c8cd3143969eab90a3c29b57918abcc6a624751a191911d8c87996d4c96abeabc8dd612f094c5211313dafc51e6b192421ea9f26a9e93590b951723ad91326248547a0d6ca89390cd9cdfebe39539abc8d56f7)))))))))
(br 79
(br 76
(br 75
(k 8 15 0x11f27e19b3584c8c84a17211d67b8891aea18488e875c24f78f98c076513b8be730bd0c5d9f6828ab2ee3a4dd2948616486562350b1a2a99199c918ab2ec48d8a2d6176b55e42142b50e2030d2cbe771c55647d76c5848897b94c18ae9448cd3161e4dd1f4ce0a5f86317caf1f42760a728ab629c411238aacc61dce617a187d07117d561f576c520a57a24bf339053ec408c53b8748ba5f07ba76966344aac23e87b14fa0e2c544aeca7110fa42c829a2ab0535d91685a869214395c145dae61dc8ce22a506fd1639f86707d8294c20ac54498d76106e92bc4dca639506106bf0dd2e162247117c5acac7375adc9f88a82bca76390cfdf60edd60473394c5098d761154ce0ad12470d07dab73f82a4607d18d8abb159b1bee6f21cf90b3ec4850a8fc170707)
(br 135
(k 7 13 0xfb7acc4578b545a171513657848deb490b585c06ae1eb310e54d617159b99c0674dad4bef707d97605d563c9fc731424d90d3d5059599f1e3ec9bb9a9c4a94251cf710aa70a1a4885539b6620ab26cce3987b99c532fa9e465245d923c3a9e2afd095c05d629c335a219d8b378a8fd0f7296a1cde6a95b1663111d64542be2a579b8868f50facd2551a10c633c9fd4ecb)
(br 117
(k 7 14 0x8f20c5b9eeab9011212a50b74b35151528596f0d1b85ac751506746a165bc36aabf09d202e5558e92856b4110786a2afb0fe2d4e615853b34ce45424367729dcf797996274b55bc8c4ad4253511475d212ba19534b22a91a429590c4696a4ecd60220d4311141e528eccc578cb5384eafd6f2b14e143455bc8e1b05)
(br 123
(k 6 9 0x21aab4dc2d6969b883116bf2fcc420e0a22d7e14c504a2186032f55a240ce9b08bada972f3f60a1d27ecd612156c51519785aa6d6f210b7749fa19d0197cd63b23)
(k 8 15 0x35c8f19d562fd1548dfa0bfadc54adc8d4735e5e2d60e20c86a0a33aac4dcce9785f4de0eb59fa2c16f4b1112af1541e664569705239151ac4d5218ac452f0a0d5d3f90a670725e8399a7920e1e53641d2ab5048512675ba0e0ce39adc4fd3d90c1c999358a84bcce8d90a243ea19b81c479318fea72620ff2f149416ae9bcce2a675589bc4453cbc29a4a61a26e0b2112962c567f077d92f0a79fafeab89bc14669423f874ad5373597899a9dfa670225a221261629ad1a26d6a1e412f4699d12369ac46a12369cd42b721a414fd338416a321abc1e46bb1961ea8d334b55084aa34b51a23e885c8542518a9050e2ab0b5408f53e8611d51aa1196066a367e5332cee953688296b3710590835aec8b99c8c47e2a4267efb8382e8d69d1dc4dd9aa119a3f84cd2b5dc15230bafb33a3512af)))))
(br 130
(br 131
(k 7 13 0x4dd43b19f65dc5456d162468fa35495dccc62854cdc8b0629be6e8fb2ea623ecbab92358d76172548a9a9bedd622c5496eeb16e2a50abb038c056a5da6e67211965d894bec977582a69e968379077794bac9b097adaee670d05ba6f298aa66106eb08b42c55522722a6c7290a1d86c72d4ce1a22c2c936bb06f7da72549c44badc464a9458b7758ad8f2fb5da16433f)
(br 101
(k 8 11 0x1164d5eb232464ad1529e2a697233fa9c25b7b52e5658c8b2929ad0e2a2572f15d4b3712b4248fc86aa6890f12d9ba1f3529620d6e2224e67b0f5366f2b5280bb19a59dca5adc223639a8bbd8ea644422d4a4ab442228d21c8697378a8a90d65dd06b743c50995808a5255a24de435791abc515294b49cc8421a9da88a52760290cd64655d212329197e46642b79785ccd457aa45f94a46adc19d42548bf4e86749a9e56eb)
(br 126
(k 7 12 0x2ad2f232528885be6d4b4be2a266f722c4e65ea1aac18ab929e8626d6f4b0ce5baee473d14a17253dc4a594b978aaa3b4d1c67ed191c6422c97a59762e4172f72deba5f12a4ce931514b5da669768899aac2852ebb9ac7c25e5da9cb7918a735c5dadd4a19c338a6999334fd162ad3f6bd0c5dadd2f2b)
(br 91
(k 8 13 0x4fd1a1e4a19187f41bdc1fc73284e50ba3188e17a9506af05f2128319ec639889274a512c25e43630ee4e66f3f5785dd3f44841a953f35abe672b14a0f8a52786b0852f8d64f10a67919069b14d9993352423d6a5f14246a9e964541cd2242cf442ad425b11529e4ad94b8a89999c730a6338e65d145999ae9a45452e6a95a96228d9b8405126b1cc4dad42d6429b937749e490a6e4dc8528850e054507f0e635e84a21ac7f44d669a8d9181e4c6a10c617d8a894baec4d62a9091d466c6a189aa4319a589784d88a748ca844262229cda2863a57a34b517254884a3484a156a1cd3abf0a1e3c5fddcc612dc7afce69795823572234a19e8a92d4a186d2c224c64344351aa139afc39a5e660b9469ac5a93a1c5215089d539cc235725390d2a4b550a4e46eb)
(k 7 12 0x17c832574d1ee50e1e99cdd4ad113a50dd64bc3426d4a4e52b75c644597611975a754e22d4a8f09eaee468e8418a94dd565dc8e7e25c2874ba6868a83358c8a5a7f438ecdc529434b88ed0e7f2b050e9b3f4b9772384895aec4d5764aed29725219d772312e44850c8ec2a0cfe5a15e338e74323c27a71a1a5c8c94d2144b94e710ae862842e4e2b533c8c9a855d8d3f247573bcbdd6e9)))))
(br 148
(br 82
(k 7 10 0x23b3f2168cbf4918af50906232fd3add220c96cdcf22c6833ac9b7badc548f220c2350649106535785741c3c9d24945b2c989ca5092f7a9111967ea859a26c68c44b77b93f4644fe328ebaca19a2f71fa7db95d285053a0e5bd344ac2dd641d168f)
(br 58
(k 8 12 0x1767b8673dcbf2316a7b9766d0a116a5585671a18b51765aa84ce9719a5abac98a1a5c8af1066d2165da5c909ee5faa4b97a886c8c579ace92fd8a1d6bf3dc790a186ba56ab70cd688c53346698ae916b159092106974ad45ab349586c1c338952ac669455e4545f878cd75b2c4090d488810954ba458a2344dbdc23596cd0659f4519892217c33a5ce2bf5483de1a959442bd0623d2a6d0bf256165da5d42fd)
(br 64
(k 8 17 0x2841a8923897250a348507d5cb94508d65fb140f2bb3acbeb508aae51a29d420cef73352efd24627e2e4e515c2cfb02347ca6bb4b8cd395d6e921e75b2c2344aa5c368954ba84b5868cd68854b342ec5da5d1a50b142e62a23ccd2561ab590c1c19ae921efd5096a3f43c8d65dade2a0cd36a8421509908fb86ad60e2dca921495334792845bad5d616a4352a2d50b070fa3890afd0c53e92a1f495215423949531572e90b5759761cc6296a8385add2e1b03896e7d214b91333dd0aa97a814dd25b93d12e85ba4b736ae5ca2159a22a91c3c0e307468fd50aec3f5422dccd3a51aaf16e668b75f92d485d2976289999b0d0bf14ce2b75a9448a8cd3150a2ecf710a7292aeb02fa358a14d2a9774896c343157214d2a97232a1862a5ca627a46ae4a733c8c9a8cd86c55fa2bd96ab)
(br 70
(k 8 15 0x5aa5a35c8475afc5abdc75890afe2b2f17e358e57bd0c5489a9c57214ef514e8550bf44d95e4fc9fc2c8cbed2e334e52d5d6e90a78795e22cbe14e8ab35d6cb1a2176c519ae91f715908629ace91429586c1ca592e4c4eb978f51424918a7a890ad5ca71a684bafcf71e50a1e42f87135b14cd8390d15ef56580e2bb3599a5fb16222bceb15e75cb4314a3ad642759cb3f14266bddd21197aaa4429ea48e563d51586a8450a2ab97e9442fd8a668c54787bc8c62838c857214d2a971ca579068ebadd20719aae44d57242aa42ec7a9441ace24b36a85fa22a6711528abd96ab05db14a9428f710d4767e6d04d66f4b969ee0a6952e67e971ca5abadd21724b44ac3e7e6d0955ca5c50cce47c55fa13729e1f153ad964850d0e29727f194dc75bee0e63)
(k 6 10 0x2328522ac50cd68a1a6290d53462df4a23165a31632a92e48687123e5a2e4f213566bac18d0d3f50a38a5e3295)))))
(br 85
(br 136
(k 8 15 0xe522b2112b0d0e5368a9428cd4a884a153b650cd3165690921728fb13a4ac661b4d08554838a5c23d9aeb0f3154a8538e2854ecd4465416280c25dc76828cb143cb96b618ae92142258a4a89542d6d2e10acd152e575886a74e521a26a89a090f8cb166210aa910ac525a958a97423c7f2a4bb628999eec5396b61c414c909758a14d2ae90534aa152e29c9512acd152e57584a98a8f2162a810fe5555e5d83babcbbad89d2140f73f984bb448f736b16620af053124ee3897d8ae92152e2548f19a857585c88f62cd44dc9762c862a8d)
(k 8 14 0x121969cb091eb191153386722a7757b2c32cf729c978792325e328abf41fc3fabd1218a7111948e1296d0c388448c3094b6865318a5c99d2e1c4af20dd622c389b44aa5d157e8808791c4be1c450d04693699c0e26d3b8389b4ceaf658bb176314fe45a2418a5d2f94b0be2ba192d1dc84a5a4667f432988cb14b933a5c66bac48cce2255ecb017479539b6462e429a552e5062afd40cd42ec2ea5c896290a3142fae47ba84ea1eaa12e44295e09a7726f430389a24d3b8be674bb151a33433563a1a4667163142679b830a2a893babd961c49d2844e838cd57251cd725cd1394a2286828d0a791a2a2e4714ba05fb1d))
(br 58
(br 193
(k 8 14 0x4b96b1924425e66cde2ad122a87b944b44bbf63287cacb08973add243dfa32d152026d3ae5e3f49b8eecb29696a6e52d2d4dc8ab7ac8f74845fcbc09521a6ac21512e5f8b45cba48686699e1e8ab2c68bf4d232c66c651f26f150a17e8e44b49d809a269528830f27ba5c759eebf0fb2864243632e923e3ae322e61ecb3f503350a55089a829c25a2a58c97e2850f09752c6495afdfa11657d1c57cdd9612f3f4b418b219fcde0f1d)
(br 184
(k 8 13 0x1091eef52e466ba45c8eecb12e50bf45a92225f156890f455ca097285fb1943e5612efd454969ea2caa3c650f7ecac4bccd8ab445b88fc25d2e5a0850cbc8fbdc8c91966ba475a1e50b2c87942fd9aa945085d5a8b57b8eb5f8f50715d936b513abf9787596b2f1d6bfa18b516b21142f70b575afe722743e98aa512e4187ba5e92a17e840a946294a16ea58ca5c5cafc4fcf77a8f752a85d22dc749425fcdd96434bb16aeb0cd8c8b590cfe0f1d)
(k 8 13 0x2848f2128ca422991ee90c2489a23f468895210894bba4a2b70fd688f53f656cb12d7b8eb5f91f748d14c5fa1c4a1658e91a2cb04a2d6427e8b9748d1658542d6427e901658b5748b4d2284276332116af71d6bf07a8c942e917e50b2c4b942fd40cd4479fa0af35a845abdd6e2bceb43c9515ea16593f3ac25c3a669fb0941c3f6131f1a21fa8b95a6b1974a943dcbf3884b942a52e450aedd2142d1435964c4d1285fa07786a8486c043352e50b4450a0e28442e1ab55bc850218aaf2ec5dae43355e5d8bb5cdac7e96e315764865a9743c4c4714e972bf10d7aa8425d4298ad6b20bb969d6e90fd74b442e4bf5b88d74b942173f83c86831d)))
(br 49
(br 184
(k 7 12 0x196429f63ac4ac3cfb418275ca66bac42a257e2145ca743ecbb29a552e1cb0f18afb1227293a4acb4428f762c644c4af4e972792ec448a8fb11247c3dca1378ca0c4296e9708b8aa85a2050cfdfa75c647ec3c3f63287d043ac74a5e324b5375096b1d23225e1e7dc46560a18cba49f8f250b2c8e887a85fa43c7926ea165850ad49e93b195bd04309a2691554652b4cc79878852dd2e7dc466aa5)
(k 8 13 0x1d67d83359642aa4958787299aeb10a45a257e2145ca743890a954b8bb14e1fd728308554972bf0957490a972ec448ca1a848893ad15658a17e84ba2afd13787b2eb243c5c921a599ae932cd21d687b2c629eae912e729a2fd17e8792d74a0e7ed663a0f50daa733bf44ae323963a2d48fb9642e90674655e19c254fea7879d6cba08e90834cd5253afc7b935969fb19176fb1224e8bb628cb215530f88a343a5ca19a272eb8ea2b193eda21ea7e8d72f33475ba656464475d2e522a7d857c5632d125e3d596748a5c650f7ecae820e93f6963a66e7dc650f0af3ac47a2e3232e1e8316e42a5c74ad4d24ad3512b75a0c7b895b2c8f41c3c7490a973ee22a5))
(k 8 13 0xc511f72bd446643151ea351ca491218ac1c19b218a9eacb066c858a7a90972ba472915c8915a4996fd1ca21619d76972fd8a3d59612ec52d60e1729712e68a85fa26f3f16aeb1ea8ab2c484f7629cae910a7a9ca68bf51b1d03d6e2a0a0e328a884b347599647c7422e5e66c55a212e5aadc17244c26462363ae97287a91943dfa3f4d72f10f3f596cd1197eba656a510f62866cac57bec72a430f418f73f52b18b0d0cd95a430f12143d8a8abed1a256c53943946745bdc215a2cd21e96c852e21ec5053a153a62c344e8a962c844e82de963a6af1f54b957f11)))))))
(br 84
(br 130
(br 91
(k 8 13 0x2e28cab7232bc48cf6eb12341aec7aa4286875c8d3380846a85764bd13121202f711abb3d9263fc8ece4f1d64551f728486968f92123f2d99a0d763dc75ce44de96bbb3896a4337176358bb25cf733bd98c11aa11ac46b2d5e0c62354b0124488a2a91b95d6770f64de3248d157284b9ec35d2ceb9c87f07f46a9c5a94a4b50746833dad1356c764ccc6835dcfc22286b94235433f0f6564a5398fe9d75896889286467b29c5367e2953f27e291632d1fa3e835d8a12464488952a0d5e23f4d2c658cfc394e6224c6eb28a4e867276669f9ed2f2b)
(br 75
(k 8 13 0x256c521e72b441dc0443e568f843e868fd5c99e1c87bdc7613a4aa6c48c7eb27b05d91913149869379ec8e7e1393dcac72858b968b237591f2228690d4469a222c50be95389ea0ce9f9ef0e9bcae6612b2571fa693391dacaba471313958a833f96ba444c4e99e7e19d234b43d8c555a973d879290e99ec8c1dc7dca1859f9eca5b1a1dc388ce3ba2c3b9ee7f7727e4ccf78795bf43b9152662c65a7b9f886a332117b286fb96919526433f9ca0307)
(br 83
(k 7 11 0x17707099758eb10a69399293dc4ac5b4a9330f3dafc4d4594a89d428a23f49549a844c87e9b489339331772b3a47bbf4f63349d83a0c21506174f6bf8eb1ee99c447b9d6cb3a4318eec686320c579ee77a588adbd219aa660244c75c4488c55ca1ec2974d31b2c52ece4d4d1a1c444fe7afd8783dc3c48e1e75b2c2667ba69d71121e1b67e91bf6568d)
(k 8 14 0x22c8d2ac5588d56d1220dd6cb11f4193718b2f47d57110d13951647d234191f55bf4959d648dee1cb2322488932eb3b9370e53bbac759967ebdd06287232468a9133306e29b23ab848dfae5999dcab957758894cccf3721e18c99bac898891948dfaf745afc898991966d919532fe2a11acb44811275975d23acd14ccbc3f4999f99c48d21a592328a90cadd6cb2027a8eb3887e9c499978ab33850e470165d5cee4544a97f2f11a4cd4a4667e75ba42963ae6a6322e1e0a587d352307741bae56cb9b843c4051b2f7590f287013454acb25e435d652a65ee4e4bb28422d7680a34658e28fa0e0eaf))))
(br 136
(br 85
(k 7 12 0x1352269bb94454329ecce10f2037b999edee1ca777584566667097d1d37999dc101999eefaf745afc4e8632c72b659153388324f2b3f897bdd160e216d3225638ba472a668617095d2d0680b2c4699ceeaf0fda0a5a19d761dc677b88a99e1ed71ae4889b2e4c5338e53147f1ca1f9dc4a98a711ca6299dd20ce629dd322e438a429512d99887cccc69b0e5588c5309dcf697)
(br 148
(k 7 10 0x52d2c729317ea2d2b26a49e1a95c647ea1a2bc3ad3195a9c4cb5e1e8d27a958c5338c54c8f627b0d4ae321213958a86dec388e53da2e5a971214b61a2bc9762bec232cd132c59a91914d87a96fd316561194abac4aa5d3186896c349bcc5cabf)
(k 8 13 0x8aa62408d75287ecac66cd6327da0c19ca1a627b878fd8c8fd0e59898a7d9ecb796a5c628cd316564b5ca26a72a2c66bac7e9ca973483352ec525ae545502bf18a6692a3f54a408294eba59a47e2952b434a21ec6b9a4758f635d4a35d02630a7959ca51879351ee93c343d94afd1ae0bb3d98d4e242cb57c3d1a19c95a627b2569a847d2b2b7ea1a19c7b62c646287b4a9d23f4a3a869b98e6a908c5394a53f6572d4b85063225c7a690fd308d71fa909cb5707b7ea2b3d10a344b6666288b116eb1ec97348a0e5c5f4550212a6162c72a43570857ea2b3d4698c4f58a3164252e1a3141351ae9435ca515fd344c672959228084ad2ec54566e4ac4a98b35a0898a9cd722abf11580a6242d2b62a5c668d1729014c62a8d8789ab3490c349a8d190c55f699)))
(br 148
(br 126
(k 8 14 0x12a979690f7b94757893c6452e63474e4ee51c7ba970f31dec43e628390f91d9c358ea588756683abd45fc551a244a12c52a3dc7742a2c96838ac4adcc64612d4aa5e1648ca5cf4a68e33187b944ce1a85845aece591850c8c50c34ab8e5a5a173187843e470d96cd412a3ed841ca714bac45792f0b9690d27b39918af22cf712ea5d1cd78c858e5a5091b61196a5cf44be9685cc4658e31987cfc1633f91825e473f8594b15e2c49548d2f3f8c83694b2f07f468da3da9c1c467b58713da5e1f2b)
(k 8 12 0x43c878a4a54b17d9b67e43e630d10d5fc54579ee29697c3c4ad0629af745afcaf12a508f546a9e1a4345794f0f0a7484fa86ce62acb09ca5713465ea13172bac262e55fa437b14290cfe2a4b44bcfcf708d25d7ee512b65895a32975f8bb2727550ad61ab70cda48fb90862c845392e95272cd9f86b162b51ae1c52e57a54b189fcbe2a2c6bb93c645dc8c05ab55885d9af6116a25d2a7112b393a89546cb61b07))
(br 154
(br 76
(k 8 12 0x2fcaa4e98a43cbfb78e942c3409d97cc551868971237b8d70f2fdfa404fd49c62862cc4f591c351f0a58083157f2f98c56fa6519a1069d8084a8da4bccb3d25e9cb362a26220e1e97136ab226e917e957ed0489a022028b4fe2a584749022dccb4e4e35111525c82a2c042c4bf3de5f3186ad44343568841ad448da24bbf490a021ae30a0ca79892ef54549a10f98bd448dfad10e90bf35bd6626113d7ac04ca3f4cb0f686a2a3a6036f1ac7a99674c852a8d)
(br 126
(k 7 10 0x50a3444d15a090f4b69a528a4a5c50c3d0263113434508dd2e4c54d272958951ba5ca191852b5c52abc3d8ce1ec6e97878ac99541284918469647198ac57e7516928452d24344a14696331878194f5b49433914a296e51ee4bc3d1b3191971058ba6f36196895c9c1ed2b0f14a1b8f735c4c50c5682ab)
(k 8 14 0x13f5648ca948ca0221a8cd0c8c9ec8cdc48c9434d4086b214ac92140d351a632021eca134486e255912b669cb41468f511b0d58862a24a550c7b92e2b12e672023dd7e4b9ed02ab11a2668d4b50d6b834686a6c34809193890d27e589c6862c4f637103214b8831dc8b12e3391a635f9d468a1e3d6022354a43d010a187d64692035f232418eb808f5b8823632f521e958dacac3501a6a0441a94c64048d0897bafc4488d3f8c0a7f4b0ee40a2480a2aa541abd5605527439bdd060c689d248345afc93901454bf2028d3b8ce10141a946e22c86a2b3914b0135abceacb17668861344d21ee695284491550ad48520272a744ba94c6404e51197ba42142af2ec85a569796bd452c547b82aa044bac56a284bf4ec34eab7)))
(br 160
(k 8 12 0x74b34e546483c5443e5a24f452563243e2afd0e9669ca32e2a107a29f4e528a8ca55157ed344b4e5748e922672cc4122650d7453a92b19455faab27a12b65b34e5809132722eb2c57e26b78a83a6260d774aae6243c55cbca5c9d238ccfc938a5aae268788b17148e7eaf276332b7ea9416e13ad12552e5f90f1459fc66be7509b4b9d225d2aab7eac429b2b48e1e0fa274ca1f54a24f0b17f1313a9fc3d8b317e897cad3d908ab3ec66a5c6898b2125ee504b9f4fb68a6262cfe2a99)
(k 8 14 0x2443b912518ca02404fd19a107197491925b3f83a5cf6040ae47d3fbf50a1dc730f53f656ab077959a240434a9617262591fa0d961ee9122a3463245468c64a28d1ee971ea8aad56e0e972c341ca6ba5e462a298b14f58790d5f8a29a30d456d2512022d67ec3486a2b214dd7e484a29ea729014ac342bce580c56461f44560290a561e8d0246e9254e3514c61a8a94b2624ba46254bf32e1f0d45642b54cd3415f74cfd210cb87cc5ea3a507025d6a15be8fb1aeafc8c97c3d1a99075a5b2374996ab04bcb5d2838fb43c2de7e83cb40a2dd7613f43cf665a0e40d7c74aae4675868394a33901d61ee5b49231eb0f46cc43944352f3f3a8e92550d12f3f55cb5fa232f5149a1c3429632fd21a13148ec21b7070d6584b646c1c35d21d33925a48c971dc65fa7512d0954bc8e1a2bd964b5391364ae47197eaaecab1))))))
(br 114
(br 91
(br 130
(k 8 12 0x4ba441644f5152e7509b23d2e57a3411ab191ad41066d0b28d588999f499a362220d22a52462473f11f2b4b85dc740be835dc8c41c543e8c64fd7620c3e8ee56974c9234dd2b2349f93f95a5d4ad112d5293a25e99a962a0fa9d2d6420bf27d9d2b15e7791c0420caf9189f9052e12b46bac2ecaf8e9224e5073f12b9fa5d6211a9b12e4751ab109b38a656a2672b25ea494f3f4ec3413a797584fe473d47dee23e6314f9e8831f49b9bcfc75921a5cad2eb9)
(k 8 13 0x3d9d49eb129446836cfc9fa42755887d52a6c9b8ea3dc9b46b14074cfe526d409624f4b123ef752ae45889d2c4ea0f741a949d26e9a1827ba6caf1ea49dd268a965220c6d1d6579dd320c54c89b2794d1367518a75a64775314b26d3d5c85cc2cbb26e923d474d24a5ae69e0629d31dbdaed0b9bcfca589141840a658a52d732b4bc8c4c93a23a25271469029711d38a740ba814b9063acee996289585d92f0dad97c3ad3a18d2e7117685a0c29aadc74be2570b41a034114a434b12da80c852f2d4783e8f2a523a6d14a0fc754693f21a7558826f3f94a34589d642971294b61a0c2831c63af74dad4434b9075ca5629153835bdd232563194eeb4e82053a6326f530aaa6e5ba989d11d4ecdcc6eb0869d6a647d6a7b03b938b52744453a6316a7b75cad2ebf))
(br 136
(br 85
(k 8 14 0x49e964beb68692f52e262af3349c4ba6a93d2e6235c29e9727a192713142a752d1322258242cd42752e8a983219b899a4f0d4c43065a23cbf93c046294a25d32225822fce912e33b150b37bd98c338eb5397e5788788d7599cf72622b70b276032727d9c5883acfe57cbe0a12e3692a52c04314c1468e952cc6824c4b1202a508d8089aa3512c19684e4853fbdc14d12608e94c899adabc4d69625b4bc792d4844751ac118a99143a5a16f6979b9dc5f8a547847a949d44825da2770679aa0c58a86954683b9ee890ee8f3f9132550d7e9012bc4aa5c96a1e8f85a2c808a7202475d2a5137b1a1ea5a5ed224214f414dec6bb0974789babe5f4b1ae9bccd27ad84bc3d330976284ab5ca7a7ace1ec96a564f6308f4de962ee6629e1e5fa685fd344b90a3da76632b)
(k 8 12 0x294c50955284aa358b4d1d262ca47b92a116f707d6091e954b88f4194b4ac534c649d2f4ad33010634ecc54e12b3725a18cf7a68794cc04539437b9294ae5f3152846b4475a65630f1431ae96958eb29c759fa53d353a4353158afc29699a354e104551fa36abd3243495a1aa74e92911b2b25696ba489a575b10d46bad6226c26cda2765e99a567b26615e8d20c5e4ea3c29a99a368610699a366ad112b848a799ba54b05))
(br 126
(br 130
(k 7 10 0x37d2c89a473f38a5c25d624f522a50e2898bb0ee97559134754e042d464628b09116568fa5d62d1048a94a729a979582da943893b3f89812e9152d363e2bc5467af72863c9d24f5a29791a5435ca73d94a01c96c459c50a4a9394eac42e92a3ea452eb9)
(br 95
(k 6 8 0x13a7521a8d0f5948e93a91d44eb622c7b21a751eb290f54693a4aaae4607b1d1d25caac3c87a9e50a46ca4389d662b1)
(br 135
(k 8 12 0x2940fa17e968b26d4ad723c2973f4c83ea94c6a71275787b538479ae29e62f52e44b51e9552a0c23dea535294a962578632654e8d0859195e182674782946145d754b14a856b84ad3fc799ca1a567f14b9f94b3196d4eab246246ab0715ca2e6228647aae562acb94a453a644e9eaa59e9310a5a1cb5291295cc8dee1499693f98c7447cd62625aa50a59ea57294a84ae52711134794ef508ea64988d275b8956d11312155694ae494a556297)
(k 8 12 0x958afa1a4f0b14b4cd27a18b10a5a4906e9958a1d2c539ef3398c741d3430c1749632b2961174b2ee67318e82e63b310bac11724aa9626262b1868b10939ef5315358d2e3e0b955ba43a8ab7aac6571d0254eb59588f729e5ae634b0f647cfe3a9ac4c9f8a52ac86d652a52d3f8985d52d3f2e50d58c2d2f2d17216c8b8991a3149510d3ba355e0ea4c8750be993bac426626af226ab156c50a52deb13a8c4ac6520b67744d569b0c1528711ed620a2a53de9a10ab114340c747491d98a95562ae4fe86e942652b903f1ecea559434ac42bd45f65a46c350994a552f23))))
(br 96
(br 70
(k 8 12 0xab033bdc8b4d886a6d621dc5d98c4d92b4d4a54ad7086d7d1d4d89b3a5124a91d20274a6c8ea527d0618aa554a434a48ea9558826a6b1d0811e5a2434ca9b1433a66a50c9b8ea2556970fb43e1a3ec2552f0f5291d13236c35015a8269010bcca6709a958c6404a5a024d1d26527a5c909d644d2e7755a3c80957899623ec3b8caab748eb07e23f292991e971323a9dd2a25474a028acd42650f2ea6274c7512af)
(k 8 12 0x14a93823deb494c6871d162538a78aa4f2d14e578ea22b270af9791f0b5290d588136b186ca4ca1f4949632d3cbec265361015290d4ca6dae2640fe31a530d4ca555e21e4e6ae6721ed70fe4d9dc2530d4aa032747ad419d36265121fc8b07f4ca255e2643fa441fd324887b132674d9b44ac773f8774da154e2bc162f596d5c4d90144cfe770a53fa9c53a032747aac45521a088ad05295b4fa057975ea75242748eb2921642e86137152530b4a93589a9455c7126deab1968b112a1367d409332986852d0442d57234b45289b7b8852d6434d1319b84c47b69506462c49b89ba5c4d6a2d647d2c9acfce92c65b3914e4dd5627f3713f49d4a55c8c948eb2d7487129c9b58d0e3a97))
(br 76
(k 8 13 0x3f8fa6898a44a5cb11215361617452959534e73d23612fb26625d5e25c9b2662bc91a5e7e8d588849239f9fc9b52c1482a429e89ac8d2929a68c851a48e1a4cca49072b2870518a29897338629dca714b68a268737090a252f238eaac84a422428f94a8f9e890a540f27147cf4da0aaa5d2784cd52909fcd6da5bd09a6c851a09390d341ea8f4bca5231299fa670586ad45582d5128b24c4599c776b8770feab0eb2945591a533ba540ee7f55895916471614041d868da775a8399dc9d46a255e127a5ad4809214568235d2182aac456ae1cdae54e4f0f0bb6b8ee13f869de4efb4784567a4ecd49f89d44a2a8d25652ca6cad1b0f0bb46a4e0bb44a7e634ac773faac8693f87bed4f2f)
(br 82
(k 7 12 0x4bcfd134c425e9a93a270127a25cb5a693509a9b6aa1a481a093124d4346d3423e9ab5938468f62ed3647090fa4692b1373d4ce3e0954893646a5e47050d1245d60fe792128da183d2e48d143234a2790f223c7a1351a81a08d728626cea1727f2349ba689b55a5e462444b90a4ccf6478a4b4541a1a3458a6e0b1d)
(br 88
(k 8 12 0x20a12332a5b1d3a842a4c9511d9487b1268582852d7f1d12b0d3aa5e86139514eb1d0978eca64e7103aca42552f23868ab8ec2c4b8939294b67e970939ed2f238689f8ee9722e3a0ea670e27b36a6c3d90d0f6b60ee4fcf6976b89ac25132461235996c3457877458eb1950a27e7b1dd2f1d5584d80fe7e7b6ba5c9511d4be0ca591d4290d11f1d4baacea04bcfc4bc8dea1343dd8d0b48c3425c9fcdd2d5594349d7f1d948af08f3391d53bac48e7e4b5224752384a5e0a8d)
(k 8 12 0x2350915e53c1417f1d4085105f94e3b4d12e39ca51a12e40c74952262433584840912af102851373ba564dc95a6f6b50e7e978ea3556c509a89f92d4fe8290b163a814b82147b40a5d362260bf368fa978ea054eb9086a5e423c88f8f680a5c1a513350a0cfd2e579fc2e4ea9b828a0a0a2122408934db4aaa9b2990a622430b416826111211f41558692252e5125204d34cd43e9ea1f46990a63294b8158da974d9c51ab5))))))))
(br 134
(br 69
(br 75
(k 8 14 0x7d2c45d932cd04d9446982826b01209c50b4c838a164d1366d1d562b509b58a54589015aa343a4478c31d4089d2556221e7b6b97613ce9136b104e96b35879d31333b049189d0ca1768550a6457a366a304a19492910f7a90f4299c254e2234957aaec256522149d4ca0ca991a12da39dc4aa36fa2548a7558bf41069526441ab7055884aa3d5e19a8f2242c9769555c44a3923999294b49ca3b059f94351c4a5054d91b330cd2565a35d1d82cfd6a1373346499c8d76077388774a9d4bb1fa85a0d5e1398299c831334251e4a9d4859294b4a9a5b059f896ca50599ad412a5aa3cea41abc4a51148d0599aec9f07)
(k 8 12 0x286ab0750366755cfc1063aa54996594b1fabf09eab47abc28596304cb3b90f20c65ad46703ad2c6f5a9192232d559dd1e4b4448cb4e6630f196eb133989d6775fd1c5a84dc144aad4de0a9d7d63194cc99c7d06082a851a9109548b366f2662a73f8ca0a832672357c1c50c46ccdd628689b2c1647d5891350bf66211a7309cc7d96eb0b54ca255e2d44eaacfef7099c1c9d21e43d2a4c57e995a89542c44ba4d10857ea7556d7))
(br 74
(br 130
(k 7 11 0x35c57a9c4867ef712e4fc979193f61c9a91a58a9e6607f2ed4e4bc8c50895a35633f96ba44e899a74f74b84b895ccd4e9da689d1354eccdd71112f7b90f918f704ecae1ea775b2c2c6c6162d74e6423149b998b52669729dd64644a51975a448357825ef73309b316428ccfd7707)
(br 136
(k 6 10 0x264892344ea9b5525623642fb1d615e978397b05dded2f073065249d572d15e0832ee4e31abc2453aa7a68c530466a9cb19494356c93bad5719)
(br 148
(k 8 15 0x15665897608b148947047cb667075d9070fe57091cb5d21c4a12be0e973a8cb3f451d967ea347b94e99296a39fa591273da0e2bd3229d1abb0c27da444b8975787ba5d42753183ee0eaf20e7b8eb57d1c57883942af3a962913bdec5da1e3a47b9187dabc5d87d9b55f27838579af0f244234a196aed83672327d94e55850abcea58824f074b94e4647f11e4bc9c4f635d92f29699cb51909691e53aee0e97bee8e0b583858a4582fb2c2245820afb0a84ea0ea7158cb67216a5da5efb1d3230ea1d225d829b58cb5ae2462c696fd23225d6a27271588a14c91ac109ea848d53b2e1f3f1824fceb0c1579de8e11ab12adae0bb91bf42848d75b2c8c942c15388d27f234645f90afd0b1a1b052f2b)
(k 8 15 0x564aa84a3c4795e4e7b87bc84814197621f592fdaeb5075a02bb21e734783d831c9ce6bb2154e1dd070e63bb043d4e246a3e406126d57a848a8b5608c123c60b2c13a972fca15396a7baf8c118319182b50bb8492ea1a6850bf4cb5588f3a4cb3a8405d2b5284204c6c146860d548d161408cb206a212757a8b2f80891d150960ad429ce61ccaf404752ecda43d82a14ccd42851e3a43dc1c25ae93dd7d2e07b74a0e9710720e7757e0d1a20e1dcf6974d8969b457c8c25a8ccfd2e758234f629a5e46e90f64b896cfc539434bc8e6afd5587321447aec919d6af0b542c8d758bb2be4660cd532b1))))
(br 59
(br 90
(k 8 15 0x101749c434b0455a0419b074b92641d420af5592f2b0e941d2e3fb5d1a1d230c844b897469c449a045fa0e1f5d2a13aca441d4241d2e55893136b741cea52d130891572f60bdcbf46c741d28d5593640438bacd70690d3513884dcfd3390c1d2e2dc7b92e2e345999f67550c144988f2855e305ee26c4d57f3889b8992341ba494929858f60ea4349d334dc1d2eb10eb2350680880c9c4066a50a5e468295132d21084c06473526b1312f8ebdc19cc241ceb25cea285214282671d4e6a2711ef0112f211e95140483c849b052087513f97c74fb25e4863a1c47f9cc159a20c48d073891a9706747abc4da0af7588b70c646a5c94996f70961d661204c6115979d30146abd7e99)
(k 8 12 0x4b94ea12c4162c14b8c12c5ee129409234ca84848bf7b8832848c9c52eb17ea142bcab6083d98335257295088310648a1449d5e2b689d1d2b4b9d5622143a86bccd0a4adfa97074a255ea17a8f71ee41d2eb10e619cf742a860a8d105348fb083388ff050ea829155fabc3447182aad321d7192bc8ea52810fb414ce2150699509053f4389fb3f0995787108338bed0b4bc1d62cd09907150bac829fd6e3ac7ba567f04d7b927339fa975581d60e97038c1d2e8d06d25ce241a849490720d4982a455ec5))
(br 64
(br 159
(k 8 12 0x5542149762a84b52be4b55fb281d5fb552d43a8fd42d9556b11967ba869c93997943036aadee2754ecb14e7a846d456ac1878cb3a55f0b73a69a7514e29d8274aac315563a4c14b9425aa66462ec2d582a88f73a6be6330268983589d4428b15a98aab8cc741ee9d5396a20cd75b87aac319a68b5112a111e658d75bd7c748b565d34ea1628f12e53a74e91138789d96bf4939677b8852754ecb5589d156b7b346519a32d54978af919f6a11398999ab54ccd426ab1428af12eb17a84b88aa11562856e579ad8a1fa90c3c4b95e489632d668486b68f12db68a11562beb68f589ee7103aac4cd83a0c8396e7bb2d6b29)
(br 149
(k 7 10 0x5f8fb3fc9cbb13b0f2324445fadce9a6a242256e29c2bd6f4b5d852d962c5faa787c8c275562751a23c23d56b15ab041628f938a12fc485425fb14b55b94eeb15e558af7a89d07144d5657b162244c4d646cd12991ac5fa0b54793c11aab47ac442ba4b58f617d1f13608a5afc758eba5c8c2ee9650e4f190eaafcb56e97)
(br 49
(k 8 13 0x93d0c2d64e5d85ac9cf7ada24275562751a3dd6ac141c49d114d69643f2e18b1d13b35a49f6eb06b2feaa3d5422fd6a0e94ba0f3d24e14ef716ac1a5cbc29675add2f5fa1f338e835d568525e99a5ac58892f56d4325b3316e538b7b39494bdee29b675646b214a69835593d2e6b8f1fa2fc979c91d12f294d52d8989cc2d5b14d4466b4b9393911a5f3ec7dc9c4b9d62bc9716a8f93c2e8e23b351832d0bf428cd0ea9daaa2a2fd6b2741e8616ea5afc3dd830f06a2ed1a9a8c588cb6677b0bfaa8f5508bf5a84e52fa5afc2d5830f139a48f797c663a3ac2d696304609d783879f6990eb56c46b069216e5b8a9f75f10f93a3e43e334d9a87ba5f1925ebf3ee2353)
(k 8 14 0xbb4d9bc758eb17adc918ab20dd6bf123428c13ddeaa71562d532af0cb2bd264d85d9ed422dc7b41c362742fe52a1288f71af2311ec1106578fe47bad5610616f27509b4196af23e4f071629abacea1d68f2fc49abc1f57e47a5c58a6c25cb25da842c52e50838a5ca15a86c2667bad511a689b21e2dcce5da86525109c8cb9ad2d43878d7918cd0b13089735d1afd4466632f1107133922fd07f23d82cb93aac3d4b59c8b79984bad43692e7da86520fb4ba844ba766a2ac8f05f4794210ca138a5d6275bd93c539395a8a129c65ad462c469a13b3522a515546299425f356698aa112f32d7e3153566ad42be1e7d8af5f8cd2fd6a3b4c82dd768324c23ac55b8bf41d6a58a5c20e975a907126b7314f5509074e84652ea19a82d9063aebe975893ceb53))))
(k 8 13 0x14d50a1e991655089723c718787544632b128a21562888a1304988971d8c6999a8ab535118c84c87f25d5735878a71ee559ac2ec85539333dd6e5d20e889071d31d4b8973dc4b88a1942ac442825e6790adc99c1d767ba860a8d23a8294e10a970eaaaa0aaf0a21fc6d1d6aa82aad321352a87ea9d0a82a654224d070994187142a9c3a90727a3c23282c1ce20e2851d5fa9758b347e91e23c7f222975588f20e9120e895784fd32a127e84a34908634fc9fc749fcae6705105508be4fcf73f51141c656ec50ea25d3221e4d4ba8d21e995389aa34138da1fcaf25c6d9584bcd4fb31a6511558659562346d4c9944b89727a14478d725e560e241bf4cb279d5629d)))))
(br 104
(br 130
(br 82
(k 8 12 0x10757ccc4bd23809aef70d7458b7579ee18aaf18a469337488d83a5c4047b21622749fc5792b4badc3363055cbd351325bc8d5e04752ee99fc8e123146f1231f1015bc8dee0f6972dc4b9168d0b7578bc1ed1141d2e578975b866674d12f1965bd2d5e2de7e0b748a3b238484069b231ae48cbdee22283a5c4d4aa3b88ed16f626e7eb7998cb099c567b118796c1cd5e50d2e998579744fcf74bb1443e22979fc9b4c8e92566ba1f1141d0a43c8cabd96196af08ed2d2b57c244dccd6f37)
(br 70
(k 8 12 0xab041cfe0e41d115392b20f3f5b9118491f4ac53c8d077eaec9593f4193f4d8488f6a153895a253f41d1e45ccc14e6d7e8659faa791c3c0f67f24488996244ee855383da45015bbdca194e1cd2358a7e42513474911378eac4a7998bb43d1d087cfe46232451c656a712ba686d1731d26646ab2128c90f2471d2d8516128ccad1d38ac5fa485134ac47855decce5da033318a5384ccd53311f2b58da448480ccd564ad4f4d889214cc5da9e0e28a9b2c61ec5b55b5169e9b8e9773f07b5c8534ccad6e97)
(k 8 12 0x24628a0c971d2a70ba4dae4419265388f96c22e56714bac43691f48d2e41f4a20c8f2dec62ed090fa8ba6a844fd264787141c1c4ea1c50afd4b84860f1903ba9cf616d6228bf5421072566953bf52221f11032e2aaf21eaba19fc95887c5497889492576d5565f3523a4548acd6922669796c4bcae8212f2b88bf532cd12e1d44865693579115587e9073f4eaaf4886691d7483bc8dfa97123225767b8454c6bb3dcf227ebb4ad2eb74c80ce975d88325c8f57bf444d375dc1c12c7e98412cdb3d5d88f1fa835791d1853d4badd42c51ee57a322ed8a2ace220cfe4044cc44cb05f8a8f65d9e91122309244488ea4c855a6cd34d0c512f438888365cf4da099368991de0e4babcb9136b13e8f710a36cfc5d95f2311f6b8af21f3f53c542bd165dc1c38a86156911f4d223c5595e713aa5dfa95)))
(br 126
(br 145
(k 7 12 0x5ba142748d2c52f1d0952151a234a34d0cd27495107388772544a9c49d3dd7d6228458a14a6a356e12f4ec7425d3a4a84ba7495afac55e7509d244959384e99c95aed4e12ab113fc3a4f1d2625d89d338953acd52eab10a46847656bb3dc959430f538a72ac4aa855e13b4153466a8b392831523e49e9658c745350a468834ecd52e99)
(k 8 11 0x4c44e531acc4c31662938791824bdbd4395c44a689ac4d3a3042399675262654687b25d8b1d18a1973d4ac544e94e2569a24f4355855b14a2a3444d422aca1468af4e9d63a25c2052e46d343298a4aaae22214ab0f62ecb72be0e12b434b9d5631923a25d621a460a2a8104ecd502262a746d7cc625625e3aaf1192573f4c52eb13a84e9221828d4799cb2a969c97b4e6628ab5c2349d9a92a8aa9c669622548992a9d9ca5d564540bb414d62b3d26a4d5829fcac558ab4192f3de92156d72829acf48d898971941ce6a9d0459a9428553cc5330f))
(br 138
(k 8 11 0x32c479966d12e889967d22220d6e0c6914452b3d06b9751615e45cf51d9a86bd0e7e2bc8b14d8cd4c43d5e41d173f50cbc43eba0ab97cd67a5b4cb2dc50cbd078ec4c534a692f2308352c656e5351d83857bec9e89990aae22c50a58881a52952c645590243d3552c451e0ee23d0620d0f4a88350abc1cd42a7658fb21ea10ce32e4eab2229703baacfe4bc91c750f938a1143351423ccfe16af08318e4e047a191f0f3fa9d32cd)
(br 98
(k 7 11 0xab0f75288d0a6c9d06a59e841bdd219ac6413252cfd2e11a4dc57a0d4b278c89b9379989ba36429755c747ba7a2329e848d2eab46cd42454a09b9d52ea59188913f4ba35571d7489bc760f0910647529938af485f608325d32a52be1e1768f12a2251eaf127bd8ee26642274cd4753d95a5d5711)
(br 102
(k 8 12 0x55c748c94d9ea3aa51238ec1c29d1a4d53224453a3451cd21ee75a09274ae522ce9fa144fe52919e8459643ac9341bde6aa58c81d499a433555a641ec979aa84458a79fa66232af93a963ae91062341271948d0650e56a59a850d568ca46a58e8a50ea4dc49a9c20d5f2752c744a542558af23c55d0e1f356592314b3783c247da1e11a9527287a9632107414649ec3e3a3ec94943939574a4abb3aa719a280ee93aac9d4791953bac2ac53a34b213422d57411f68d1d71941a944c81ec8f46964835288d11f7bc650a2ec834aa5e6b11)
(k 7 13 0x579164cce69c92e15f4593ba44cc53bad3925dd28989c84da5caf99ba513a0aac24c24dd297a58af25c5d9f8e90834e5d33741c8f13774a9c22c95a6f0974a5dd632c176cb2f2c424497a98aa21283ae89125c832ba8daa8419f68ae993c6493899a5c4bb048b748136752ac55cdd4d4bba61323022d572f2c6230f))))))
(br 74
(br 149
(br 126
(k 8 12 0x2fc20cc12264e6473f5789fabe8e770fe5d887a9441956775797f27023516a12761e0f6ab9f9820f6478de8b1fc31e4f459770f52b5c5f932284a548e1e10f1bef6631cc529823b1824b57879234fe2467b12d214f6ab0f68d5da9c1d4ab2eeee4e496aac736b8ab43c7321ebb0de43d271ddfca6184b10ec5f06e71162850731d8634cd56170b242cab4894e8617f2714a18c252c9063aa2cbb27296aad1e246ab13b05081969825bce211b0f7a93b490754e9e42fe528290f889294174e1cc1da7f33a1914f697)
(k 8 13 0x8d12312e8d74aac0a553d0d9614b271012333552abc4654a969199aa5dd214a80897748cb12457a6643596c34d14a5593725c3999675cb425cd3398ccd43ecfe52d411fe6a3ac75a9c97a1cf622cd24e2955e25319213354b5d233432c9987cf48499a9ed6c46a3209787a674115e8d9e8a52b2630af25ec6ab96d3622c51214b5d20753f84e66aa6cb4c6a512eb121e90a65820eeaf0ab12d1ea765bd4485d611f0f6b94e4fd1f11b190ee4ba46506674d0d72be6ba5e3e1ae9791cb5d257448576316675b11950d874b880d0d1953bac3d91e4cc4ec852d628af8c92da1d362218a3aabc628ea44475759dc3f83990b351d63af2f4387a9d9705))
(k 8 14 0x2ad290832ee1280a34b1047cb4d71d6524c9964a42e45cd55064b5773574846d349988d11b4d4ba0f3d046aee0f2d88b144f532b093da692748d2983840abcab26a4d532bb12e7574a0225abb09720eaf5db14a3a7287846a9cff3d88b34579022ed0f468ab4c9110c588a3c43d1acb17e5593f538508eb0f2ed5e99668c530417729839828d09b95e1e5da02995ac545da2a87929a88b18c847a32e912387b2c3a932c19abd45347aa028d9a8d752501a887d629374e50f6591f23e9bcd45363e9bb1622143551430108f5db149f8af0c6839c8af80847a3577190999ec854ba6e0f05))
(k 8 12 0x136b90ce3b9ee3dd968387bb2d0757a849e8a131a322e5362c4fa1433532c55942e946bd45599608997aad321eab12ac808b965a23351ee83c660a9d2621369ac76027a8b9535012031d0994da32f51378e91b156086723d3f132af09942bdd9610146cb5d22e4af1063791e20a4f44d2e4a49fc7505a8a6c2ed3f82c649fc2e0eb5082c1ccb3a5423ad7e3a52e2acaf3f865a84f51564dd135a87115625cc68123542e99a82fd6a20d42e94061604bad450abe0f0508325d1e65ac632cd))))))))
(br 130
(br 91
(br 123
(br 79
(k 8 16 0xbf5b49e2cf232feae2bc731fcbf23e3c48383925345126fa0883274418863fc8c24b579193c8e8b38ca5e29a3fcec5ca772f8fd06966b12dad894d7e869d84c91abf1bc2850a1aca74690c4e68290a4a5d21a92886ca5418ca442fcc79ceb6a2cec8e8a0974914e6335f99939031d9e76978b85a97c2ccbf17474c39bc11a3797c2f8cd2e5e1194051a44d5c284bf488289213ea749aa954e732ae2f94e9391bac18c93278b341e825152f14a59d9d0753871142839ccbf089af8e54d507399bc14e7352912830a1428aca7767ab85093552a149d5389d9cc39a4d23231d88d14146d545554e5fd6c20e3e20ca79aa2ea5143afc1c9611a5f41c9790daf9bc5bd4e49c8c1428521a9139afdd71b083508a53c8670791c51a4f5a8c50ce8d48872c6c9316a5f0a12d4c62d4bf4b0b52f8b5284cf2320d0a9b)
(br 114
(k 8 14 0x26c52b2ca2d2426d66528a1d154b32c9b4bae42cd1f166854a52212eb088da3e79166914e88ba5d4a5da08418cb4ba6445d2e46d06a568cf4978b9cbe4204693abfb38c6eb0b89be9e3fa5ea52ce36106a51439aa5e2e0995367a9cd6417e4fb3a2f3b91c041c53a4bc9da5e6f589521224eafcb3ccd177593322f434e452d4f2f9f89d5993f27f3b50c47d3f9da87174bc342d4fa0fabf234a5a752212e7d0b32ea757211a7d5287d028ae4712e94b48a74a59434bad448cde5797748e3e50e7ea5a29391c4918b997a463b19)
(br 84
(k 7 10 0xaf56c9da36919fc9f95e46cff950f521ee22feb63fdeca48418fb4d21d1a5283ad721ed068d296c691132085410c75c974994e84cc347d5a91b2bc6883f96535b393c22497a7c5d1a20c7f12f1fea3170b8c8d12235073552c041424310650bf50a0bf1499c46d725d16280850ae4eb2d4e88ba0d4b39)
(k 8 14 0x266630ff3f09dc7c7f9fa2e24ac511947e7e8d14d46a96aa9112318c1f52e48896c6d1931d9c3fc5d4b0110620e9d2957225f1d173392474b14a6b25e214938394b1b508488509731d4694a4f2b68d8a599a7e8f97d36c7053c651f0fd68c967e18afd125399e29da4878c961a11ba4a2ebf12e7fb18509ea852363da744b932c51625c8967514f9f853e365b25cfe48c7121b255fa46721622e5422c4a17aa145f9193d5627892545c4bc5f929e4bf258a5a369306ba587f8d97413d263c9d5723c460542a09e25d9ea7425e4226522c503ad42591426d9f83f96e2ea58e88d87b46e465f93d1e65e9d29602b3))))
(br 139
(br 117
(k 8 12 0x2473f1199790d1e54e4354f1738ca1b5f21a3a55995a5d1e2743fa5d72e50fe10a3fcfc3fcdc23cf250d7c1c51e978ea724dc27475244fe1c58347a5e56b30e557c1dd4f230a77297e7e284b92567297e5e176a72e4f11ca973faa448490d6e9e2329ea74a1126b50a13992b4cc5f358fe8d11e29421ad4793195713cd647af849a9ccb1339ea3295ae45287d4e9e4b521a4e67a53e562673f1e4468c632a19182e4a11fcf2930fa508be2756673139b38b3bf81e4e25cd9c5c97e562cc899998d2e9f)
(br 93
(k 8 13 0xc727c4fcdd13048a3a5d2b34d5084fcdd134cb444fe464b9070d0a10f68986ad4a189ba7d42a512f23c775094a0ef374ed3ec505d1524fa656a089549fc50a3c45489a68a2ab28ea266e0ff599192e9f468639fc23497a68631ac99d651d0feaca3a774ee6e9f52c0447c8f50847a36a1638235127f2431f54846a24235123302ea354a236a69dc8d86b0ce369769a8d44cdc2568929d1a1ac7350c8c404c544a5d3ef5)
(br 99
(k 7 11 0x3aac495a6499a2a1064566f1d3967625d094cd1595a34172a2c2c42e0f634f89bd352f8e88f166b913ea152bc425cfa1f53211ea124299a5d3a07b3452e7d2cc4ba3c478faa152c0485a3626ea1282a525ec62c497a34a50a6d25623a52f50cb52110650c6e3a46e0211f4924aa6d050946e56f5)
(k 8 14 0x272729ea394f525a8e9cb5b3d820e0e8697b2836350dea11a891f4671fcb3135b1a0dd29f11ee5858cb106564f72b0f6f113f0199a5c11a9f2cd3a5a84f91e9d2957b05d4e88f52d442cc919665d4e87952e34b211aa513e48cb3397025f89f46a74455072953e72ad6c227cbf2be9793bc38dc489524e88f5293c2349d80d5de204f52a7c142bf42acc52aa5ea344789e424c831991d7a87b27cfc454b39bcbca785cdc47a978b511a5ad86027a82b11a5a8ee469f3382ca7cb3152a192c8e8ee20852b5d1ad104b4f9599cb144fd3b6ba722763b0d29e4dcb4cecb489f5cd3dae57c4e964858ec942cd3a3454a46859a740f74f9189d44967a32c81129f46ae44fad459a745988d20da211b3720dcaa5b0c044c96620c29452904334192d3e4ad0154bd4ff1b))))
(br 143
(br 122
(k 7 11 0x504b309f9fa56c705054385a7e7e16395a7d5e2849f142a95d8959c41d4714bac450545a6a5ea163cb42a4f627d2b528a1598c727c38b5ca5cac5498ebb94b9daee7f1b05c5776b4ec2eed7431766bc967f21)
(br 126
(k 8 12 0x9c4d656d72969dcbede2ee2462b2b256a9346ae26b1113f549ca9108d4c952d13fc6c0ed13508a5728a154891234aba853ebb0bb7289112b419762bf498aa853e20c9493aa154abc27e761165642d2b256bbab89da5ad107d4f848ae566e5029b2cdf2ba58a927c4dacd2b998a93944ee3a47566345ca3950695d3c5c9a2106e54ad522452559c8c286169f9fa5c2649708392f494c84ba569f5ca35a22748d12b5991e9717283588d1083958794fae6220658ea34a514c9687647446a7d72898aa9444ba15074529294cbc25c76475720a28d41c6542c7)
(k 8 14 0x1326111eaf0834c93647aec50656a59292974185a46b585b1729ba78714dc26cb948c2c50e93238ea5c58c91d2d2e4f5760ea52aec52cbb4f94b958a6ad49f1498e945a6c8e7e977291d244e50e61b52ea525627e7e8d6891d1b43989b4ba358f092560b74d4de7e1a309394264a925e564fd8c4aec672d5c4dd3e488a9132c568cfd76062d26565ad3b9fb4452848cad1aa91961cb2fa588357d2f9584651141d8d4b1073f9da7d5e2e44652f50a358f150971d5622827d5485493ebb09f48e8a1c4fe975a8d16293f1fc65a56af091d2e5ec746cb45a9a24fe1a26dca41c4dd19b59459dcfc45519afcad5e23a9b2ec5d94a6318b2b12d95aa52e1e41cc972a6d62a53548c8ad7c7a2a6323951d97a358f33)))
(br 131
(br 99
(k 7 10 0x1533f1542863a4f9e44946da688f2465a13e79143490b12863a25d3f3f7e9334b4534992689712e8f2ed2602a505ca6ca2c2d634f841a857645426e66b1a449da7c286ba4b8b8a862b1d7488dced2f0f35d11d9da5f490611428525e3a4ed0b4fcfdfa8d13ea49234dc4dccc0ea3dce496174999ed245cc86029d)
(k 8 15 0x29e9b11d3c86d2c46f9684be67194753aeb0de4e8284854fa9448e7a9d39c6c5293a16d371bc9d428f10fd3aa6c13e6f5cc2d2e0bb50a3446d76048a349d8ca4aebc6964b11191225b4ddd68554cfc1bd222a51a3f50a13e4fb389f20c50b149991e1cc4f4fa7e8d5d81e50b330f6235773f4b9371e2892449989f085a36894fcb5e20df6780a955ed129e05ca7e173f4b84fe168da7d5e2b2c50d1a2a3576474a90a2a86325c93a9f75899a7c5ca744bd524bd1b24697ccd3e8d80c844eebe2369e4fd2e46d5e2449da8ab52764bc96ccd3fa291b4feb28d5d93f0775dccc8d748bb11d4eacc2937757a661be7e770851ac73379522856a4ea7dd70d))
(br 151
(br 137
(k 6 10 0x46c5a91b7acfc1374c94a7f8d89ba955e1424cb1491a7e8d5db440f6bf1229b87b5f9fe362349aa855e10f234dd76a91424e8bb9399f933b99bd3752846a84a54de2a26cbb4fe46c7)
(br 133
(k 8 12 0x1010852d5577ac8c4393ebf13e3b9cb370a7c8c6f23ece45456c77234f8771e46f599cc869fa294b38089f2cdea7f202489192e5ca1ca1fe6e791424e9bc9ca02bf59890d3c5263292d2c2b7199f86e2d4cebf22a3baae244a1398b91425149c8d3eeb22a395d6122a9397460e5b69c4489ca2455791d267e58e562c74d1631ac73c39bc232eb17eda46557a4a4b4b1964ad4fabc8c6892b5054a26b4b3c62a46e47374fabc9ba1a8092b3c6761259689f8da944e51b37acdeac7)
(br 141
(br 122
(k 7 11 0xada24a49af2316b428fe57cfc2fe6a57c4d6af2327839a74869fd4e1dc759cc5a95e80d7c52cde569f1519f9323a83fd546313c91a9d3e16602404b1112b506d2bceea195aa4509523f89d2141750a4ea857211d5fac4246a742952a19eacc508f6172a1599012349aa854ac7)
(br 128
(k 7 12 0x990de7d1214353e5c891a65a21d61cc5d4fa577754a3427a560bf95bad3e10d9eced664ad5f08f75a7ca497262e76b3b792317e4f542b39c9e24342c9135518d529d1ca0ff77548a4a7254cad234553eb511e998992d499a3439a725d9bc78b46ce2ccb3a9f4d0a7b3a9e5b1677298e27d675f1d68ec8c4ee9b37a4868c75492722869b5f073b39421bc7359cde56a5)
(k 8 12 0x4d4a90c52965a8eb4448da29acf44884cd35552735f8ec34505ca908e5468a92f2a0a7e9a13e851caa94e8c561d3f173350b3a4ada9a9492937150632e59e842a2a318e69f2cc2745a93a734f87f54966bf13a1f5722e48d508b97284896b4d5483fa4d675f9583fcac9109d5cb940ee73b789d3385c8712467a9d294feb39bbac72872d3cde1aeb30b339a7ce55f94f918aaa9a9f95f52e933b8c8b92dea7d2424e925269f5f03792cfe1f4e52a5152cc5292ce6474549cd774b0a93d966153150ceb3398a93fafe56fd)))
(k 7 11 0x95a7e7d1dcb90eebf14a4d539486ce3949ea33392ee7e1ca5793b5d17e5a9434d2729fcf656a907f155286021fd965ca342a51a52854cad3a89358912a49d0dd55122b9242a1398794fc95a424851949696429444847946c45269f))))
(br 155
(k 8 13 0x14a959ca2949d13d4e96d660a53face9e11a319fc294feb33d67e20c17272d3441cf71e9d98c1e33f25617e3eee4b246734fc6c5892b4fc6d4e87713a94cac4acff3f5489f13e8d27e59bae16899232849a88d3ba575544c3d50627af59ca573f0fa29c3ea757248cd780b949f891d54e69f01fe7e914ad114e89d405cab38dafc3463a1e2b9918a11428ca2b7f08d5bd4a6b4f8a15791d554a51428cbd67e514a4bc4f59ca4a2744d9223fa94232a152bd63648c8da2a91d3c9c88d74cfe26c7)
(k 8 12 0x59a162cc9f9193c243234fd5c5093a72842b440b93da14894eaccde6714a295ca958394732e8ea0ca38974752d886cf4f69d1e248912a55988315b4194bbb92d3e7f0345e3232464197c41afc295a205d9ea75661065112d3e264e50bf4eacc9f7e8b37a9fc29a8d689cabb8d88ea562572d9cbd4b1bf4688faaca322568ca862a24d254ec92a574f5669627d2b5485da726f0b13787150d7c8ea72474bb3295f95d2c548da837ac6c9c89588f509730b1621b49750a75fa1c5d22b6a12160f92511f3937a949da16977ac4d8f3f)))))))
(br 131
(br 82
(br 139
(k 7 12 0x23e4fcbe8b132464f6c725e4bc5f46a9c3a441a3a5f9f8fb8fa5c3c516475d6152731ae8b8d91b2993325c099965068b16145a5e9a4ebad960aaeb1a2348d1ac8ab0b1a246c68d65428d1a244aa50a9f0c78d92d758c711d26baee63ac85a32c77d8eb2168b4187b3ec254c59ca3b2d0809de168b10145a752e8f)
(br 104
(k 8 12 0x24c78906af10a9f11f3d83d96477668fb3a443cf62ca0c77368c747cfa9713e4b81bde28b0958f86bbdcde973d88fa5d3225cf147b1446e76085b1bdc418f646d1f016684ddee99d4d3f26635c857bd744ed378a8857bd34fa8ec6426563475495784ed8e8f9693b2ea78a5a0e66f3a63b498d8c72bc4291657a7c8ad548ac767f0b08b2e8a725c43d2ef7658309297889143cf163a2ca721e27f4d3a6be1117b9646137a5cf618e730c22c9f6974784ba449ba169f43c8d8aed15ef1908cd15ee87c450a8d)
(k 8 12 0xfb4784f4f837a7a8f45c6c13d3e1bc4ac651eeb2364f94e47c3c48952474ba47d3247abc29c8f0ddd63f4d72d86f35d160ba9123c489321747c6f5791f2724953947c4ac3cf64ca5c8f89147cba3c50a9f54cfc24ca91f6323f454bc57226ca91524dd260225c6f1fa4d8fd3785dac51b4d0f2464deb30a98096d2a1e22c952b90b7944b21ef6f27a7d36a850a152a4c0442cfd0c69242c9b36a843f4f210fa4bf542954c82c4b3192542729585a8405e85d2542f112db1a3e13e96d8e7e13b498dbec4d88dc650ba4c051ec7)))
(br 136
(br 70
(k 7 11 0x2ddb552b91337bc644cdd22a5723de33531628c95d9693b2ed0199858a2ccb25b0187b440a974d465a8a92d5d92d758215d69f08f75aec47c066717054cee3e4bcf73ae8a1529f35c47aee5a27c9d8a975aee670d00e76d153b6a5ce2b91525cd8c54d553e50c2a5a359137287595cbc44be86eb8790d3144deb22e68afb1435cbad7721)
(k 8 11 0x80a1eaf12eb10bb4e5631905dc35629b15e21ab126436b1c1a596af4186d07b48ac4808c7879752ea92324d886a9c9b1eeae9338b84fbde1b1948886a6d3213e878c717602972326889dce61a80a0d52cd10f31c8f5990d588aaa1f252730d404226aa4050f27cc689ded520f30f4e44893f0d45e8608fd750da2bdca09225167280cce329d1ae24d0d578a92bd1715efb3284f834a7d2a4e922af378910cb23cfa8927414cd73ec4ebde42485334e61a5d10f8f87be1d665da652ec5))
(br 73
(br 70
(br 145
(k 6 8 0x2769fabb1c476d6526765153b6891d90bdc31ce625ec7459970f10f2a58e2d45ca76f12a53e1c55f1b)
(k 8 14 0x284b17e9eec734434692276c7435177490f14ed143517388c72bd1f2d18e31d0b3acb62bc9da16c73dee645df687cbc2148dba58e4062e3dd1b68cdc9f92f4dc54cfeda27c9bc069e22aa0aaab8a7c5c6c2a6c068a18aeb12e8ac063b2121e25cf746da20a922dd70f25e9bc0468c764243c8f25c47ad4a91d647636a7868d743ca8a768dbdcb1a2a2a636e906f6b8252a1a4ae61e28434692b98ebf58f6b10a13e7bc647e8a974874ca5735d2362a44a542b91731d7e91546dd349638fb1fa8b1e22771d7eb1cf70a9216924767f1b688a8d752f13e47a1f2d0eb1d76396854bae7e87ca61a063c766e9f88f1c44f8f27e315199b9bc25cfb20d1d9fc2c2e6e23ae0287858bae3b2f90e841fac74e9360bf1b2431525c8ea36909bc9b0e24bb1d3e1a23a58eb90e2a153837b155e1d2671ec538e94fa155359))
(k 8 13 0xd159ae42cc6d3467eb108b788c727d06a913e0999fa1e975989726d522443ece20ead1489bd5ec50a7096c2ce60e243d327d36b1c6ba2d421fa7b42c58a166d1ae4fa1458a2c2c46138abcde214a91622e91eaf418b931457a647e9d4f2950b33dcde4767e10d34962a9878995785792180a1e9510f80acd1e2324d9e419d368510f338e68f4fad48c89192981516420af48c9480c86d63f50118b21ac863a2e4623c9f09547ac443d1eb5162638c727e3675abc964349fb1cb52bc628c74d8f73ae32494b5a373f237497eacc7b89734885ac901a2aa67a1661bd0f45b5c4fe4210b1d1bd0f5987154a5c8c8e2584919f9fa9f058ce40f6b1286733f05150d25fa80b1d7223d7d0e73b08f8dd144f92ed70519096248d55f69d))
(br 145
(br 144
(k 6 11 0x25e850f71517bd165e21e9731e9e7b1395555e14963adeaf2870fac90f3ec66a16a1c069f5728a23a1f65dabd0fbda3480a1a9ba8a322ec9f5654f47686a7)
(br 139
(k 5 8 0x47ca2aae31454a8662d3c4dd39aca8b5f8da669f)
(br 134
(k 5 7 0x2a34f9e89fa1c6c4f5598784698b1b6b85654546a6576f1085abe6f0a94696a9f8d8a7d5666e9)
(br 99
(k 8 14 0x4cc4ce328e8fd57e5b3b152136f71e4aba2d4214e613ec42a7c8ca4425cf6a91a24be4a996687127c549ec5487baa4f6750a13ea652a3dc9e9192a4f64cc053a1433d25a0fa48a867b51132b0aaa5867b292ae7ba671946d744649d9b69a1321ecbaa99e8549ec2a4ba71968751665096319106404fb3daa59a2a5192aa57e72fb1391c6d29ec053a2a35d09b50b34a91458d94f96bec5092d545aef127a96a3ae946d24bd92fad8af10f5cd7c5465e27e7a5ee72fd1622bef7194588cd145ee8aaaa72fd7d94547c4ccce45a7c6684ed46024f5397ec3d3753)
(k 7 11 0xa916c9b15e8b3ec5855f7b0a799c214e2734f86f57c6c4e50109fa2a9e9ba893b8ccccac9434754f8dc3c47e5aa292d1fa96abeae06b4fced457ba1e4657b2331f23243dee859993b47453e672914f998b94a4b1476862bcb0a7e772db38a290b2a4bb2d0a7284b18c9013ed52cd1e2152f7ae8f78ca3a28a42eb3612bea7a3b4d3a65a8da4851652f725f0f125ac847e3355a2ccea6d1)))))
(br 55
(br 172
(k 7 13 0x8d21643a744052e9521612f6d38a7c4e8fd11b0b4fb1c244e24ab443c48690c895093a28b0d31cae8359c4cb50a54cd2761604bcb52ad17e92d3dc8ea533f27f0d13e23b6d38c858aaf1d290887a861a10aa1688f725c9d94d4fe36c727e9dc36be2349d25447b45fa43536a7202174b94a89f92c42ae53a255fa2541c52e47a75361d41d6974493b1d0e944858e7efb4ba7d8ab3)
(br 190
(k 8 14 0x1f486bacfb1a3012bc388389f6027dacc8e87d8f6a118e59a9e72b110d21a831429f75834a7cfa1425c974349f6029515d7588ebad01a491b3ecf76382ab3fa29d75390a74869a20ca712bc8e906b1508b34344fd661de1a970a49d2719fa4209eeb3a61a9f5a91b13b6387157bec8dc049f92f9089ccfd3b86bad2a12e428c71ce0c639953b0b06699e36878879c44e8f15aa3c9f9f843d3980a4ab512e45a743888fa1e973da564207158b34c28973e9ee74ad61a9b0714e91946d422c278a741731d3393e214a23aa8423a979cac67e08333a8423aa136897a86de85139c2844d1bbca86929d172b785cce450d265a95638a12de8525a9568bf443ea22769f788651ec9507157a861a25c4f92a50abda2c5)
(k 8 12 0x9d13658a3c970e2af15e18aeb8787b23e029507ba1c8f116951ee87a5d623dd0f1d2908ee23e7f1b538a110143ce29507148b155ed112226dae1ccd11dc4aa2d1e42c9b2743ae3a48a341c4e9969d6954b8459d62561e9703ba6c25c7b38a2deed75a8469369123668c744dc3d4f0d1e23ecf14792d1f52e3ec7b20d0f10b1d5395e11b4591eb11f645636a7af84e92eb111a4a93aaf21e284284ba8d2763aa77e89711eb10e2af85b1c13ac75cc22e7e977e84debe978cd9fc64c57593b46dae3ad5f2bc9bc2c45a6e02b3)))
(br 172
(br 37
(k 8 11 0x8563a744e90f4689c9ed2a9b1223c98a3f4834e8eb086759cc1dc863153af11971546a7c136c70c71dc9546a3d421e48791b2166e31ebe23efb10b378ba353ebb21e09e9b42d8e43c7b90b759e53e3ec951324e92a7947acc508789a50a1f66520dfa0fb639944ea0d3613e4799c31e1e264671c4774fa449d0f61ec8f688ee344e90eea14fa151aa712d49443b089fbf50b638952cc8b121a188b20ea7a708b9bac2431fa85b1c7e22c22e6e4326e99b1c4a9214e91f12afd4c88b2530d31d1a27bb90d11afd3141c6428fd0c658c5235f75313f7d84331e6e4fd1f41c2d3eaf)
(k 8 14 0x45cd14344a8c586ce468a1a7e8b32be172d19a7e98b2513a15f374b51a53d3f2ccb8a72af8584b87e46cfc4fcdd8b211a28691743672434d122e68cde3a27e5793ea922e2a5a28d2765a2734f0a7868f73eedb3f18a176c5b6cde423ec4eae439abc2564a4b67e68bf4495211f93739b144f89f2ed0d14ed19693727f0b90a36c24e43cc940cb33c6d0f4f95f371014e69e2355e87cceee430af8589754857bec244bb7daa43465a3464afd4a8a94e82a67a8ecdca88a12a5e21edee15253b45fa2e44faa5d32d10da8a17211d243eda3a6a33346b1c27cd762886abd1a0cb46c3d520b925d669112d46b446388d68d45fa4f4548af4692b49091b1a7c45e7e3f51ebb7d8bb2e44b95e5daa425d3e5789f54a344fb15d31f1720b948accd17e875a841dd4268a9c50a4268ae51a31c87a9c46a7d5285))
(k 7 12 0x5da3c5791e0c639a9c871454aa3d766bbec9098e538a78e88e976a72f88718f1d1a290aed5f3715e4a847a9caf68a1a2ed7757c5395efd63a0c4fcc7549664795e119459d6b30a17eb1e3a2cdae1fac711b0d5da5c4698a50d0118a2e51aeb4a8a786854dfaaf11a7ea9da257c97bf58e25a47c8546a1c46abc18e7b46a9c2a74f3ae4253e3e63a5d530f)))))))
(br 136
(br 139
(br 98
(k 6 11 0x992ec4ba362345667b2b4fba41b4ab2fcf610d1f5122891a5290c3491a1a5254e88b25d4b3547bc43f9812967243d962a459a7d0f21a9ace532f7)
(br 140
(k 6 9 0x919d74509720d0a478eb0cd75aae5e50d7f39196294552251e0cb50d7e4fd15ee4edd212e954bc47833d153d4283491a8597a7dd733)
(br 84
(k 8 13 0xa6d0d351947d25a2fd9a4ec945f880a5d3a29cb946cf453a2619aa711a89d3cfe2aca731e5e344638799c75ae61670f3885fce4e523ebb868bb9291b15c8da1e6d17e87a0c4ed135fa1f3380d444b8a72fe3650cab2961e07118e1a9f75844afc8f91f52a5deecb0b1494fa435254a859c9447e1a9298d1338899a376d12225ce35163452859a9b814a859a8a2aa749538cd459b1e024d4c716781101a7a3e4fbec43d2e4689719891a34cef768a645f8fa3ac48a0cf1469a24cc34cd43ad774529a75ce61a46c87a72f714e4fbae7a0eb59a870f92a1427aa54f98e968bf9984fb442829aa353d9ba9636e9)
(br 154
(k 8 15 0x334558429757217687a5ceb0fb4b89d6295172214f128a84d35122870d10da2a134d2027bd6d2e203454256643d25434b975a743dcbb5398e225093ae1e3de3e0f2cb106854f93343cc72cc9d47a944950d21e996681b61e6bac52a25ceb14e7b12e2693e59a3c5f8eb55827d5653c3490a1f25ba90d12f019988793f25789a475ac45160248487b364a273693361a994e9c42e52a29cb32e45ca1453a3c86a0212e8f369252564fc35e2694e8cd1014354e9d4c93b2e46885d27513751b45349d5cbc4448794a88dcf4cd68a641f683688835ca1468a028f09f35e36e9529fc5d906176890d2974c99a0a74fc34a6c053a3a5211acb7ddc930e98499a971d286bad622ec89177153ac27dd2f104e9ee02405d275ccd723dc4bb2c8f1e2b90857bb44998976584b93b0f47c044f8adcdc9bcf63699ba54a8d)
(k 8 12 0x2730d4044e61a990fb80891c6e1a4046d3c5661670f55a74b09d61b44bcb375a564a1ca4aa648da3e0212b1b74a94419327d9ee266e535c4f63699a95d248cf713752c6c52a0c9910f27c8f52cce024ccbf31c2fe6696a9c164323e922b186a3458823d2e45ac52a43c87a6423d66916689f23e4bd0f538994f9e48da1e43d2e8f4e84b8faa51094e847a5c42a6e611d279529b443c8b4e86d52bc4176854254e5584a9e4ab1a29752a64fe0a54fc6cb0c3c689620b3013454af7068a15ee1a2858d95621f2325d6227d015da641ae7bae516f11a23a51fac8e984872bdc9b92f01a2ccd1b43)))))
(br 143
(br 125
(k 6 9 0x10a57aa4152774a84693a7b5cb1c5f9072b115ae87bd4d55438b306f4babcc795a440974ab46a625e562a4730a52ed4d2363aec4288ab45323dcbb9780e24191d5f778d91e9f)
(br 116
(k 7 10 0x50dca95abca8b1c234ae937bba944aeee6584bd8d1f4d57821d06152a9a552f4d1cb2363ccc4f9a2958e526f3d6bc6c62865d0e566392b0a972db435e56a9d0e9aa2835d4a36d3435d4b3d14a30a366b15)
(br 126
(k 8 11 0x2a4529535d1151570227d7350ca952cd4849af2b2ba2a441859d152aa57293b95c64a293ba6a2a48c97a149da5e7bae891cf45753d91ca4a7a774d958bcc54a796346f02bcd348a8d7a197f61083a6d566ab914f4ed2e2ac9f6bb14379560a97293ef70a92269946b1c5492a2ad32af918638ab6ba562a4acb959822b4b9da674d2a6b3a67451324a91a246bb22a9f35ea65649fb3a573d054da4994cd1a4acd52ed1)
(k 8 13 0x1535146454cd45f91b43027d3a0dab89e48a9435c9d94ed62cc4da5c8da18a58d8b5aac4d706a5053b585727e8697278ab0e541956a5ab90d395234d055ebb43689cb230a99aa1a53499dde1e05d54a5c4ba95cacb059c352224325242c526ad1878b12cc9aa95ae1975d4d459c35ca9927699a1e1caacafc489ca972a69da0e9a91845933b593332ea62a66f9dd349dc8d621559d9211af0da9d35235590f097495aed1232e531d4a46c35ce54aa36bf2ad667b))))
(br 135
(br 128
(k 8 13 0x234892945492f52b94d113a23552a72ce48c2966a3ecaeee97122689ca31c63a94256977592ba7ddc295376d548a9396a24bc29c87368a52bd8472a6e862c7430a795a86eb1522a435e5ab94a93a181a68df535dd4b4f9a9ec4a91a394234ab351a34f5492b2cc9a88325c234d0a1b46a6959434bc8ad3e6b3d52897b9439697432a452cd53a990a696753528e5a892b066d8ecf2f14f14e4bcad2fb093753a181fc72a5cc7a693a25dd66ba966a8f)
(br 146
(k 7 11 0x14b2a4529234bd0c41952c71265482a52b774be665352fa1cd42f64f97f6fa6c842cc2cd4ad7b185498b2b099a977759a9b35143a6c869ef115212a97bde8655c578b253aa6560fe1e2579a43596699388a755d729d14e44a9450c50d4a6da6847dde7a0da694ea566aeb)
(k 8 14 0x1f4536aa9d26a20eda8d09f2cc78d0c4eaa52e53bac58d2da188a94d456a6274bfbbd3e6a2722ce6b4f426aa2674db6bf425c53961a7c8d15a1a965e42653342acc28695b0c566a58c53ace82d11971324531a37ddc4ad5ca0c252e06f25d4a956b80b8abd234f952cb2ae9e9735de2c504d69a8509fa7b15e337091a5f717e8bb0f74f54897bf6ba2475d2464bea6fd4a94d2cc0baa54a9736306292ab3bbc24ac98af114e25ca713e9195727d234ba5686eb9594f2ef0925ef72564aeee3de5eeb14d5de12a794f7889729dd6b912f7bb166a2da5ca1497977a7c5446cafc091529d721ec23495b3a9eb32308da5ea5bb97b54d4391bdda33d)))
(br 123
(br 151
(k 7 11 0x2e4438de3f8b935d174f21a4cea64fcec54e021f75331cf64c8639cb5d2024f9f735bb95313f3509f80a32e5ada94488fb2ba9ad2c3ecf649533691ae35c5f1fe9f5b3c8b1a9e7b2642952da7d6d56b31539ec8c548a9a988d08daea94a0a76329089f0df251524cc044fbec27d2a4949959aae6aeb)
(k 8 12 0xd74e6b7214a453e42a6a145788cb9459cdd7e202e52b66293996c3521a7863c9adbe964d442a0eae9f099a5aaeaf2522b70d2ccc79cd3eee2ce63d3c2c4a9b3afc578c64fa244f5374193e2a54313f017289f4de6aa527a1062aaa927d7f67037a549f4f86bae771b2ee8d8eb0faa5ab88d2ae8325c75875aaccf53bf846e029bb2c4f6ce9ba655e54c3ae1a9ece42a61ae52368cc04929194f543395d649513574dd7e167294f42cd0ae540426b6780cecbf8bf3d90165d4e9f330918d925212a28c54ccdeae214468f3571674da9c294abab922e5bf8e555c50e0299579014857e0d131e02992fc4950a4052529c914ca7edf23))
(k 8 13 0x12314395a7221a8314afb2fed614a4f90d599fcc79d858a43512434391c6c998669dc4faeeaba42871212de77b3aaf237592313d9abac9aacc2a5d67722aa7099a6aa92c5ca90a57578d8a5157573ec2cd7e91c6dae1668aa326f101478211166f59a2b4b48c478b6266e64045b5ceee5455791c4d8f2f0fb978950d13f915468bb9ea94539725886f25e9f2ec29e25ba4fb4f9fd4a850fe26b3d2365e4fa66362132309ac552374c6ca69234551a2423fd3c2cd0eaf1a24a93a9f4c8599522f8df4f2369f42bed8e3149a8a972ba50144d7f37)))))
(br 126
(br 123
(br 145
(k 7 11 0x1c44ee4a4e51d8cac4516329ea844be325667b530a8a467a18148d1632e5232172711194954eb12ae53a858e565522869f2322e75192c7424573592aa9ea334559cfc2125667271929433515e53935396765e4a1a7ae55568a27d534fc5cb96322af1f12f4311a3d859a449f42d541629592c3e12d1)
(k 8 16 0xd19ea32a72ac2463e8caa41a222e861a2a718eb12a6972587a3a4d46f8f84290f53b1cd11258785d4d63ea93dcfc293258783cb44a58a63da463e2c68ec6452c42afe33331ca1cafb2fd4ba4c6c9292d728215433d29f2d6ba3a2933d8c8e51431da8c7c4961e15bafc9636264688d12e523498fd64ba42405f92e1eb1929c410a993cb448d9498fa866a52c96d4c2334b9f8a5c65427dcbc24a5f9f749a7896d2535afa5f1b49acc8ca3a564a5ca4558a9b59964d4b3999354fc4d6d29fd7e8725878b3232a8b9452567590b12bed665858dadca6f12a1ed4968943358fa5c3da1e21f3d46525978b9a98914649cae5ca2c494ae49e8daa1119588a91524ba5522509ec15325a0942999f86b93ea121e65c966aa5))
(br 143
(br 99
(k 8 11 0x9ea5aa14244e879235a24b44bcfc6b8858eacc59a7a9dc5543492762ce7f510b3388b3688a69519f9c459b44bb5912ba2ab22cc3ddbe763344b557a4d341ecaf3f0afa4c569e0acd4d0baba5c26543154fcd40e625cf6b912e955896f1f412e3b256929923d42a50b32a5a22cca938889a554227f0b4aca62ab455647295c5c92e41895a0cb950a7c2e49aaeeb22e25dd844cd568a3f256394834b90e42d3e53ab84b552d105150941a549e1e44aa0cbeb13d91323b254665f23)
(br 107
(k 7 12 0x773d92ea139422abb55b448aa7e8d89d8cacc4591b2ec974548daccba1a2a12cce62745365ad11a246d42b3be9bc2e5220baab25cb368d64494b93888d1569516699688b31769fd14536920e68b46ae5433501bd164bd254f116b30858d92e9f5083da544ab944aacd22a5)
(br 75
(k 8 13 0x2b33f4f49fcb496a6a48e7b5112d42559b085ccfd8a5667b2926a14f96d4e9a0bb6b9fd2499a7e32e922d65126a4fed6a916b9fca459d469e244d1ac9252b33d84ddc4b6d69a9234fd2d94aa289896c8ca58485c9c4a92a691b46b35711e2b3352b2a7cf61e1154fa56cb23e6627c50a6487dac959ca4fd0caca9e8f9f89193f3f264632561a24a9bc639fdac91a5699b2c9fab28fb388f257330a60e5bb9751f3fc392b395591ca9592b8593aa5286959493eed6334b128616346b22c2e95268b35092a2c530d1959ca42d3e2b388a115250b459723ababc43dca59814e9f770a4aa243a795e7e091a4aceb243c87cac3d93e1ca7bbb8fb4ac9fabcfe462baa8d3d330b97293f3f19a4fd335ca8a43c61acd9c9299a525615c93fa289facd5e6abf)
(k 7 11 0x1ec59a473313f3d84f9c5671b0a9246e545d5cb582565e532648f528489c5669193526aacc54256a1a68e52648f85a94688a913e7338c8eaeaf1159a85666b57919591bc37a46e52ae55e361ed670f68ad5e1f355f8d10cd659b432c9ad249aa475768c54394ca285221c45494295b3acd5e87))))
(br 135
(br 158
(k 8 12 0x1ae15cad4b10995d0ccb25a456575308b6b94e8dcbc18515b190a28541898c784a9495a361425cacce6129b3a7c68a5694d7c534974fcce1672b5fdde125dc28656cb898296a3254a69f352662ae9fc6c8a9254bcceee25aa1accc58b09a38b96cfd15a9d649fac217f7729c9faa4c79c8d131ea22ced11733f12e1673f5398f2919627f718d868a9e8751a79552feb31a25cd9c32d2a1a27b1ca915c8689f4b3bba5c1f4b39f8d11a279b3a9c1767d2ccf68db1eb323)
(br 146
(k 8 11 0x3453524c57926a9126b11e2688a22554358ae429cd79595123cd7638d71534acfac7bba942be4bac52a4765e16295c28713441e2514e89152e15ae524668b93369e2c6133525e6ba940a968cd468d06962e49799d66eeb31524f94f426560f73526a4d57297bb814e959c89116253a56124a69f2b2a2629512a359a1b46ae272954bd8f2309aafd5248d3e11e712ccb90b93893b574b8a18e2d10fa9f2a423c7d388a94ed5d4e1729a94ab36b8a927447692a0cbc4eb5c6b858a552f59ca431ea56b87d4ad458f3f)
(k 8 15 0x91a5c50a9d35172e50e225f3f4549aa2a11b514e647555089aa5a975bc42c5572c71334d62a1b44b6b29a9c67e2f261561a8cd646d1085a9aa5a087b2a447a95225fd0b4bc29cd78a9664be3c53d2e0f68d9f86ba5466b1e2b6b226b1abe5984d66a13350994a8a710ac7b58c7534b31970bc2a948a9634fd3911b1549a4648c59b3491c266b555092d454a0a2a9f9bc9fc8c454b30b14291a671a702285495559a1a4b12cc14e95bcc8e133568893047a952ad7095174932729499723216a51a884c8c32e16a530a5d8a16652a5a1ce2b494a429515a4a536d16f456924fe7258d6d948aeca52d9196f2c296ce472ca4bca2a52967499ad3c2f315a492d1c437a5e9d9cc4c48d69526de5d93f94858d5442c5592b7991966d19ac25732b)))
(br 151
(k 7 11 0x2267714eb192344eaeaf4cc48dca9a93f1bd3548cee22a91d15132469a99c72a1eae5ac5ae56a913539a7ce553c6c5bcfb5d92b27e52bec0e6b3b585268a739aafe36d72be91923276b19be4a14b3b35c524de53e473d2d6149a7dad35af8b293e934d6972b8d859539be9bc9c89ca84df1514247939264b6a50de143392ee2a2ec50a329ece54b7307f5d82ed4339ab90b9fc8e26c7)
(k 8 12 0x49535a1c2c9593b4ae2a17f590bfb5a522564a959bd6612a7f31c48b9412b413fad72b52c6c8aabe9d915b582d883c99ec2567a5667295dac95aaa9ca2a39539a8d5e463a5550e552efe5b25a91845a5d239c845c8e5671039475bba5c7e5fc4b895a773915a3cde9d8985cac672ca45cd5448e72344b98ec4c4b8a12e54a0eea12e48eb46d6584b0aab5791cae163951d1a35911d92a329323a5ae56cd0b913e95a55a227d1d23259cad431514a68aa229e2853ea51ca9da3b233e86d10b47942a51ca8eacd26acd2c20ca110650d553e95aa6362ee8f5ac456d6970a55dc91728e59c8a56384ed5c8f45c4c17ea1294ae22afb129564feb287f22d3f4bbb826cfe831064d44fa94ff4b9dc6daf3f)))))
(br 101
(br 123
(br 82
(k 6 10 0x97a1f010a946506d123e8e89522632e510f68901465caa7232404a0c7dca464b0c7d0f6893b50c2b29aa4a4ad36870f13b2a34372c7e2e97)
(k 8 13 0x49ac4ab08b12e6a25431a2cbaa91ca43c8d2fd52559fc12a5d55a1c979432b6a1cd4938b95326b1799a9c336e2ac8af254aaa7620eb2a9908287019a98e2e2e4a1c05ca2342a47f468df0120da22fc5f8fe1172fb597497880cbcfe202592857f351a26fada2429e1e8692f25b0f7285a95e8b11ae52a4728855492eb212f46a1aa11ca21b19316fa9537887a9c20d527f498729048c85faa4af29e1e2a6727112143d2f54c043d55211a594a90f86ac66aeb116728f214da1a1b0f26e2e63ee5b589c87671404a7a2f5b1e3690ca5acda13a7129c4a93aa92d4d24050f0e22c90f53d351a2708d22ce587845c044651f4eb949a3c9766a03bd8ebf0d1254744aa2e9699c3c9291d172e5a6c7cde0d28b45d2697))
(br 143
(k 6 9 0x38a5c8d474e545a36bf0d1729332664fddd4a13e72b462a27d1543852cac52a9696a2ae514aa5a5a8aa7d2eaf)
(br 139
(k 8 12 0x11522a23eaf3530323046a96029f0a908b276033548d7e4ac2e445a34a59ac053e9711e115469348f45848d1aa922a1e6462848d52a2d3e2fc27e466753c6c0f6974788d1e44866a8cae4504a18c9230c28b25d1aa517f41942234833194152aa53eeb08fa1a462a54e2432325e8b4f89188da89c43148d30d05214b89aad4a929541152a1152468f252c8c4a91a54a9c48d2b46863295529f7589729c9187d4cd434ba7c2a4d22fe5e8b27a584aed0c469534d9a8396573526a25c5ba1c8d574f09cc2c864ac529a425d15b088b14a9da6dc427d2eab9ad66030f)
(br 135
(br 83
(k 7 11 0x3e9cc44ceb9a9fc1cb35389360f64bd35153ad5257133a892b4dd679a9bcb386f958f552846ece4f1269f07f24d3e1c48d4a8854e52954cadd64346904b6028d2e8de7f2569690d7aa569b5f02a65686bd69a4762b2f0b225485688935485faa47652c1633550dd695296a99589308d4e87ac6d526708d1e53a549fd3f23)
(br 75
(br 155
(k 5 7 0x95d34126a995868dad358abc416352aa478cd65607299c57a1a2ed6eb)
(br 171
(k 7 12 0x12a57014b01729a3232b89aaa4d1bd93c394d14849aa523d643713492a8b24a8095fa18a7cd42eea7d54a19aa5b0118a68c944069e22cabacd0e469f149a7828602570c546955315729f9a8eb2fe4fd3d59a182bb949504d29515bd853e6af1b1a7e160d17895ed65ec52b144aa730b12a68aaa6294335bb8d150d3914a5a89ac04f1548a1aab354e6e26909d395527f0f547a56bf2b)
(k 8 11 0x12b13595ce45293596d0c126294e72ba1c2c969352949aa9696d8457ce6564d51d4b54bb5bac57c85a956b96a9612a50d3d592b214a72953019ac2c22de36b95d3499a9a1a28ecf686264e5344ca15c54d7c2a6bf591bc0e2afa55d6998ec348573d52a8b3d96b50c549a4950f19a8790f27ba1bac48686a69139cd2e57232662e8e52970d25291dc4d22beeb4a8692821565a9fec2e53444a56a1bd427aa544066ab594a48ca50fa4eae53d92852abe72a99581fe032513d8aa4b3348c29552628f10c54eae4a6a4b3d1d63c69a8d9acad3f77)))
(k 7 11 0x95a2a91aa4bf0555d7359592b45616545390a7e4e029588d346aa2028d50cd45083c943015469e3345c95679346b34391a7c5289ac55e222c8d394ac8c59acad6b4bdd61d6a9394549ca675f92b3942732ba0a9449c553f37)))
(k 7 10 0x181b7bac27d2b758458fee991c6c405525793e4ce2648c4fcd637571ca89a1627c7588b2bc7f91d9e36872662ab5b26b1548e36a712b4a92b20d52274a9485ca89a16394959ca48ce92846f812461d759959ca15258bac78a266b5544e3737)))))
(br 116
(br 143
(br 99
(k 7 11 0x15e8d12e2451aa911a2569713e8d5482555f2451b1525d644ad629981a52a2c51a2ea5c4bcce9a0b972d3c5092e9f9f8d18acd4588912c4589529707554a850d1364ad532d4a8912853512e9789717cf6b12a51b23)
(br 87
(k 8 13 0x3942ec4b9f8a19232b8ad64394bb1a34d44a2b3509f509a21458aa134d3d4a64c8e547a94b589510d09236b5cfd1242447cccbba7f1b52d9c8da66314e5286accd42985368a66a5a686f2865de369f11d39512a589f39552579f8a926aa10e51ca8e9ded62c32f46d4a9ab441bed6232d15284ab466a5315252a6a998acdc3ecbb425332e9333784aaec6f395358aa1c9693218a9aa7ca926ae52e89f264a510e1cd3e5d0e21cb3f454ba2ba189f94b594d5772ef430de18a896895206f15becbb72daca62ec18d4a9ab942ed152e872a2d4b5f03ea95357295d1e97)
(k 7 12 0xab42c8b05285e8604fa18beab3d891b952b247431a226e472d2571504d89ba5dac7e12bb18feee4ac2ea46ab4fcfd2e21b3f1cb1914a7f14a4ca6d765645dcd427d6b15058922e5b6891116d10fe9f9ea9636d71238b8ae984a99692b8a8aba7d0d2a445aee0f6a92bdac7da173507b42f2613f2b45c8d2e4748e9cb6b22f2b16b4d65697998a91ae8b09aa34a950c5636bf)))
(br 139
(br 99
(k 7 9 0x1728d13e0973fa444fa34baa909554a320f6974551a9303fa7ea94652a1fc45aae2a6369f46c8c8da662e4968dab17284b8a936d342c4e254cb44b86150c352a1ec9725435cdaa127e25dea84ac495aa4979ae454974fae51b35)
(br 153
(k 6 9 0xbeeb28652c744294a9aa3d2f0e545891396122a50a04fcb844d5d1e9fa2c458aca3e56979a84d4fe46bf)
(br 141
(k 8 14 0x47ad4b308b9f93f9bcd5230831e22367e4d4993fcdd16a509caa4fe0b12846f811428f0a16ba3b3f45afc5484aa34b52a5d62d4a98a8c510c85598a927a9ca5b150857d9394b6beeb258425d62d5168f16a5c9e49b9514de7a86cfc549122b34934446a862a11a4aae4a97592e6a1530d1513c8a96887f3ac8b9fcf42a5a32d0d19a952628541fc3f91a795a8c54b5724f47f2e2d15492e46284d10a2215155a885599e43148d5aa3d261419b8285ea1fcd12866f3546db47a88d22c4e5063b88329891429fe6f3d08d22c2151a7f9b8c541c754a9f033c8d1a0832861b3524675a350a56472b444f891a3539394cf3f548831528d11aada122350a4b13954c8c4350a4a844b451b350689379aa0e7a8e89abd48a90b3746a94fea7)
(k 8 12 0x3ec2b2fb72cd5231ca08d9ab951d558e53d5f6a7031d0cba529390b91dc5cd3eaf35286a585858cee17c77ab975569f1599ca3a4b44f686bd846bc4b909e47a86b73508d2873578a95ae4b44b11a4f44ba34bb35143bda73230a1a1a5e11aa14291ea54fa2c5494a247195095b1a43e91a509c572294488d2558915c4e2b90e29515885a32a12e4ce22a7903bcfdf6a508e9594f466c67d8a7a4b6355cd65e2344b24c4b51a2125d9a9190c28d49ad48c8fb3191aa5479350ab91f5b16254cee6ae52331d11e1227f52ce54eeb))))
(br 107
(k 8 15 0x7f12363cbc9a92f2d92312f45cd4e24d445a3425757529fe6f3f1352aee54f89bc569f0b116294955989d935bba4628696cd4967f31c9ddbc455162e4b31018a9e2454a61ca2b42a94fe63e3d3e1169f5f86f5dc9daef4b13b09b2367b23a4813f3d46c8e1b5112372a574308adb4529631d7282951b6d1171d68859ce61b0ba784e61b0b46459a3245463accdf6b17e1433925b4b598f18acd44748c91a5bcde22b574fcdd16a510d85a6a8cc8e5e2a211b37bb8bb5927a24b3da18b54f48da8c8c1a28d458a894416da27d247433fa945f88b27c4fa2b779b85fac445a4ab58684deb36b2a3099ecd67f1b)
(k 8 12 0x4fc6c4b51b4fc8c2d69acfd238d82e637351524fc8dd612b27e6a49c6ca6aee7aa8b23ab9dc42ce51f627e473575854b950d1eaa2cd42aaa972d5e368707d10b3f13e8d27ee58da9c455390ee45a5e9a29ca19ea3a12b9f9cb4d1caa8a7f3d548b79dcb9235351524f8a95fcce1dca910945a7e873f858aacd4ac846d566a09f91cf67ea916b9e92d1333d62acc4f88d11b3f55552e58dcdcac8b10fe368fa4d65a9525a25e9a8d9188ad641b6fe47cd44d9764b6af238987d26a5c962e51592a61a9523a2d8a11edea214e28d8d854854a548d9ac549aa7a4f51b232ee24d1929f358aa47130a99a854dac93095a3543358a96615546cf51d91c6e6e4d42366b1516f96a329ac8c2a66a1bcf625a95152a113550a362a26ae51425a51596a556625b515151d91c6e5ec7))))
(br 76
(br 146
(br 82
(k 7 10 0x4bd24a91612684daa4fa2cd12f11529104a9530f9583cb1c952a62e1544a9b445dee154b51764b9344a895109b61f3d053a2566639529d9ac0448e1e8d91d1ae6b1ae5d11ea1b35e21dcb319410b3d6ba0c458cd3da5deed1)
(br 73
(k 7 12 0x2cd3f8dcdc4fd5212ea9ab89faa497acc3d67e4d4a725dd75327f3d9bc3c3f880cd445a14478c59faccb15f8cd2542f886bae1ea953c5c4b84eace1ed70a94e8579c5e2c716266884acd3a13b3542412e1e6bac6863f8850cab33445a90695548b331c3b97c5a9fd36f7)
(br 145
(k 8 13 0xd71af0947462a1a9ca3a23ac53bbac12b4d435aefb22e63859c3c59b5cf626a39954cd53862bae57611522fcda13ea7252556a2a93e8639167f42d3a1173eaa4b31776162a448d8b32561e94a1212b097d83699b3526c9caa5eeb134468a1a2cd3d2d443e1acd9a8b513aa71162ed3e893f895a74b3345521523dad443e1acd4dbc41b4154f536a1a3eaa52a063dad811e4967dcd429d3e459fc7dc2c434b30bf38886d61f6aaa94e85f9ae7aa3a7b04ed5c9787cad6b01)
(br 154
(br 46
(k 7 10 0x4f9ae7122e314a77b878cac68a9e9a2ac9c9c4d113af19fa248b84fccd177b8f1152a7a68891093eea2909c48bbc67e97095ad453a74e26881e8974f9ae7134423ce24ac04d27aacc5388699a717b847d5d37a98959c5017d8f713f9cc5ceeeb)
(br 28
(k 6 9 0x43438a743461e5db343ecf51eb0f35ce26d21a4ea120ce7166a5c4290136a1a4e8879f67184878a75eab319a166714e8714061aeb)
(k 8 13 0x29c548b6830956bad45499abf1335397e2fd391569f7b901203571ec689e32b1094ea9e9a891e24e4650fea7388b503de43093d53e9d16a5fb3512274cd45d1b0a1c3ed6adbdc54bd49c9aefb3dcfc3450a1e26b8d284ad4f536878a02acad4298da69868a79c438d643c69e406b2690f144bd41cce3094eacc1de6e17f3729e1e08699b95878cd9c9c44ec05ee0ee7da7c3f8cd21e9d38a9e2eeb04b92b599c56a07a950f1074bbb6ad61a4047dac4808f1389120e33fc088934a12b53687127c1e67e75912550bb4488b27c9a27c7ab50f144863cac63c3ce26d668bf18c1fc9af51e2808539ec83549941553e2acb331a24c51123d88918aebab92184909368f721ef14067a212b3212c70d24be569f7d9c53a27)))
(k 8 11 0xa72fc90ad429e2e9ba6643e5645c2fd164f9a2f7ada24216a6c3e027d89b27287aa49c93ec57bacc15f372a6a78788dc35217b89f21761122858bbac345563346a334853b9f6237171a2f7ad91724286bdc54901959234d4b8f747c29b0f809f70b1f668aa44e5eec55984352bbf8a9a9c3c4fac242c5dd627f0d344c70894592a688f743d091667ac7ce3431d65a88fa6f1b59c2c2fdd6273212d4b37bb144a92b245015984860248bdc5790e5390b0f758671d4914baa6d65d)))))
(br 151
(br 82
(k 6 10 0x4fc4ac5ce5126d1089284b3878f53b86892b532368fcd5eeaf02acc278a3c36a166297d1631576d70bb3d8ee398ab1e4fe4da9c0e67d8089b13685c05424d42a3531de6e35d0b89b448ec05e2c7)
(br 145
(k 8 13 0x10f06ba54b387ac48dbeca2a3af726aeb1f62929bafdd629dee34487bd66a8581edea21dd6bf35cf762c84639520cd50a42f59a850bd6165843349d7aa3b2162ce48e9551cb3d2374f7d93775d44a2a9a5463a4d44ad439aa36c226a95a7ca97a80ce3e9b53ea115f4d6d2476a2d19e89fcd5450cd639af694861af104e922bf287024d421d2b55454d731e9e4f51526aa8c3e264ad213029e8c0abd3d4689f2cc78d4c29e429ce353d4ecd5ea50c31d3a5ad463b01)
(br 73
(k 7 13 0x2263894f0d344fb0548fc5f1fe1a9ebdc3dd36143399abd41e2bf4589ebd61e6383fbedee2d4458febf1f631e2e21aa926cc58ddf45096a5fcd69a7b045afd6a42d5e8918e2d8f716a3d9c95231ca91ae63a6d0ab3136549e31510e1e4a91fdeeeb)
(br 154
(br 46
(k 6 10 0x13950bd47a901b693940656514f55387baac8d9177ba9c6baeeb6435139fa242c74543d1380c54b689c9aef7a78869c49f96aa1a2901285eab30bf628909d5397a84f90f0f3de02eb)
(k 8 16 0x2030d0b320315a7a26292809019e9b41eea6a2489c560275a3480c36da550893153a53d139e901868758db4d1d662a744569e89cf70248501b69a40f73fa25a24542ad36024e84a8d2a72027b0d147deeb34fe1b451494e61a2a48536822ca93dd3490a833f202a6bad1a0b09c4da44cfc23d3eeb0d7588a980acd3af51ea514f50bb8b97f5b4489cc35139f88f315d68ab34336724e61a1ea71368436da22e90bde9e5504ac061b45121269214e8daf55989ec062a3dc9c96abf758e4257633d61e2df1b5f88090186d1480db480bd42dabb6b9172d5ee5fd6d121770f2fcfb0f186913508f727c89ce5ea6d0f186a26899f84e5015ac343de9e1630da29ea9d59844e7a15ea11a51b018a82cdee3390f2fd3ef508d276428ac04878675fb15d627))
(k 6 11 0x11655bdcbf1ae7b853a84954298e236d7156f744cfc0e57dbde423de3e4dcfb8d85fc6c90a3af731eb63de7eb30b35f91d10a4053f08edaa0c85eeeb14f15)))))
(br 82
(k 6 8 0x10911c771eb1f13612a7faf90f12a7f8ba9c21f35578bdb9468cd43450a9ac5cfef715240536404f23dca2a6c9cc2d42c70a7878c542cbe1e28b479013948088568a2e8318a4a9e4fed7)
(br 73
(k 6 9 0x91c84b30b343843a555e2cca91529553c3cc7101458fe22c879fe7e2551e10f9faa54e2a58f17246395629a95243d3612b233acfef7)
(br 145
(k 8 13 0x4f490d551d15290bd50114fa489f2bda25094f47602254e508d2a5a23f8a94ad55399fb1c5397e14e48a7e9e0ff5107fa8e043faec9ece429cfe5dbd43f976f19fb5c54863c051d5789ccd4c78af215f901136268eb26cf2949a2a71a2914fbdc27321a49491e3514cc546b335869398089535c63cafb3adfaf1ee344b36b98e7b1ae9112a4393ea79ec3c31ca79f9012bec715f53d8e2344d55d4e9508329e7e21ca7a1b5e1e4042ec4b4688354a9c8095262c5446a453e27e8b5f83c98ea70bf9faa4628952fcf68aad4ff17)
(br 154
(br 46
(k 6 11 0x1ea710a77aa84578f19590d3ecf55382353f1722e7ba9cbfad886becf59fa2427d42689e31516b6ba8a4e495515f6275e2284f17aacc0e2bf628f17a843ea2713c61aeb)
(k 8 14 0xf50d74e5ea711e227deaa110fbb845bdebe3dcbf8b878c347ace67e7b0f1b68bb2fcf63c6563dc345ee5fc5d4e0959cb5f5397f1711753bdeb621afb0a790bd67e8927a509a278c5414e95878a921aa78b87abecc5435eeeb13a4e5f6435397a8f51ea713684a89b6bcf4a28a1344ea878bf6bc3566214f18a89d334c510f38a547b8a8a561f0d758e428afb9f89b8bb7dcfdae1f69f7b93715efb8f8eb2de2ccced713775a561e4fd1f1379f9d70f06d9e8c51eeb58699a5718e43d7e2cdae224b33ac2fd1275967a30e8f711259b5ede2fd1f90e3c35e3e26eeb87a1ed61d6f717f1f23e2cd154f89f5fcde761f68f1f629cd79bcfc5489d538eb3dd2a1a2f16bc3c1fe1e6bafe2e27))
(k 8 13 0x4598f1f1ef3329f3911f5fcac5f83fa9cbf7d94357deb3f0d18e92199a724e65626ed71765397f1714ef7ad88ba87212be436a2fb9fa243c446c062e31e3f1514e5f90d7b8734561227c25552a742bac5d846aee5619a5d9a284a354e29cbf22eafbee7e07f469aebb11a3fa9eb611eb529ca90a739c2486a15d61f678a031747e2a1dd1f1ae729373bc2c4e5eec518a9f9a2a959941514579763deb61de7e893ad15095449d608d68a24eb3fd4435cc79c8af2d472ace6f0b16a5d966c51e221ea71d6954696a5faa6d65d)))))))
(br 71
(br 146
(k 8 16 0xa7254638c75387d8f6c759a741ae394a966b521e21b0f75b144a97e25dae5398e25cbf12ed729c85b1efa6f2b66b8b529cf6274c516695348b531459a74ea0b585c3d1f378b347c688953467a9cc5c4e89d4a96a0970f4251f38d0c242715a8b34ec2cc52ed643d4848e45988da4361a6a1b591019e8fb1c83ae1eb0a033daca74e218e4fa74f207b8bacc21ecd78b15121e24ab143cad4598fb38a74ea21e2ae2ef1254879013c62e0f675c3c4bc5d4e40453acd5e9d3483358e9d19a4ed3429a737a9f69707aa5e1e19d8e43e2eb358cd40809e5669d166b1638b16b83c97e9d254b529c59ac62e9307acf4d12022ccfea787878b449f6b885a32b110185a3291638162fb85cb42acc725de33f12a4fbac27a9d9582266b2b3acfe6297f1564bda6170f26a7d96a2741a53f0b41c6e2ea5)
(br 139
(k 8 14 0x7b22c4faec3d93a4fad44e8bf3ed2ab31f63f8833ed43149b7aae9690199d7d1aa7212286af98aa15d8511d49d0ba2551a42e2a9f5a87f0855090f4ea354e4b09f629a213a7b2244face1a2d48692aa7758468bb2ea7c274952c4f229cb1469430f1d683166bf7a8b120ca12d44299a436727113a7f1061a289a49574ff469090a2d47716a3b9753e8d7dcd4598b1398235d6b50ceb34f98e2c5430859aa354e931ea8098e1ea8d5393d07897e9218e8d1fd4e4abd49e9599cc061e0e6638ff351ea8d7d8c542c2853e4abd506a5)
(k 8 14 0x13b5ac5089f64ccd143392ecdf5f13a589662854f52d2c4e9622c4f6831353795146433cd6ee252a29f42452b59d66befb1422566a3792626aeb1ed0e24c4fcd6ae22a59a166f0a511b4d0de3ecfebe29ea5a5bd58f2f2b64ae2a0de8b5285093e894557e295f6097591bc22d6a5381bd6a8b4aeb68914f1525620c6f4598ea5a790d0fe45d2c4fafc529352242358ea5a587b5fbd419cbf9a94a139353d4712b89aa9ca51064daec67bb89a99e5efb9fb5c5794a2d4a129516224a54f8a7598639ec6386f24ed627d399a88b0cd4e962c73d9133f13e06d9c90aa163a946394eb37a846a74a10af4e9428909cd7d0bacacc1675f3f868a2dae26d8ea58085aa7c4d6ce57e86aba1c4a85892b3512a8d1febea775c3c5f90e13ea52cd8e0d157d5ca78accad35afb1df71f)))
(br 123
(br 145
(k 7 13 0x32a7287aac4a17d8589e33511953c84e5c6a749289ccd51726b817a8234a99ab44f5496b227c92afe7635d39a2d3431c7dace922362e4e50f2ae2349b53a7e6acd31e9d943878d1729195469228a9dd462e3c4acaab8152cacdbc6ba77519acf423692526a31d)
(k 8 14 0x266a7c3c4f48648d2cfb09ea72a9ac93d9a974949299e89eca5397288313ea74956f106a90d19289f53d0e6a1229f29c2ccb6419fe2ea514f3f83a89ea11e4b5978284eb5f45d7e4f9190e58c95954dac7293f352e89f4d43189d2e4fe565525d0e23f9bd1227227e865484ed7eb33515fa8c5d4b5b0d14a86f24d625a95917493548b50e5afa2e68a4d664d43189d2e4fe54974539bc5cad668a4d124dc589120fb418fb46a7c2e91ad768cd4e51254f6a29cc5d4b4d0933950d13927e5f218c8a5a1850a42284c65d24ca55489d13b210951bd4e2748d1546f5fac66aeb))
(br 117
(k 7 9 0x548be871421c487c2c8d5a8a1528a154c5c4e49f13a529fe6a5487f12a588a53fcd4509ca8d26e1579a93cafcfed6a987a9c2d6a927d4e247434385d242486461ee6a872469ad5e5e1644aaccb527e1ca87458e51cc8c548b34893f5097450895599be6ebf)
(br 120
(k 8 13 0x16a59a6e6716687046aa446a954214a351dd6717246b3a569f843489afa5f3f0f55ec9e564f59fc8d5211252a3b2f2af234f8871c4a91523fd7d661a26904ec3e7ea91a222b5948cce8d0d252825a34a52790e7f8ba9c2955916a524d1529fc1632386a36a23444e9743c89b0b63d9fe7e68c8c369a2a5a1852b445dd5113691cf61e286a8ddc274ff179facc508b94e82ea354a8b02254a832d62e45ce645a7e6ad706959a2a2849d1fc4f93aa92e8b326f0b1fcde166711fd26bf)
(br 125
(k 8 14 0xa9449665d1232324ca52a2909a454afa24646529441750d1c66a3f8509073d4355246d64c6a565458d4ad39a28529529f08d5c94a7faca9c2ec294ae8b9fe7e26e9e2468726e5e22ab514a294b58b9fd3ed715f8f8abd7e5e234a90de2e29c3954e59e5cd7338254b390a745391743aa4febf03454a91c649b13d9a87b2cea2293154a551afd642c6be1a35f3f8a514b5f48d3ea99f9771bc48d0f4f1599f8de545393fd7c5494a4571e9f9b9514d44d5152e850a953f5f8f8599073f046aa4a51fa7c548962a6462743451b3f27e6a529fe2ec7)
(k 7 13 0x55c6ba9e46448538ee89a89c426cd70de41a1ea72fc24d6a549b46b86f53a267e2e5660f6abafcd7152a791c842ce1a15787a3b231bc41a4d7e166956b8712a41dc54c8e1a8d53ac413f352584f98c8d2e85fcd4de2fc43d4e2e8df4d3d84194e9f448750b98ca166f0a75c975662431708d2a61ea70951761ebf12a4fb5e4631d17117468639373dcc9b49e89b368c746cd54aa1)))))))))))))
(br 133
(br 99
(br 120
(k 7 11 0x40a84b10b15363a2e45d4fa344bd52588b322643d66a12e489aa42cdea44d4243d72b1428a92c4839131c4daa104c56f3f8e843a161e2dd3eb946bf41f4a121a83a25320e283a85661137ea0ea158b3444d425c91583a224e496c0435a7c2e53e80bf51527e29b372273f3aa2f1d5b826b277ec042fac49ca963788b11648cfd2f134788e91d80c4c1f4a1988a18e9e48e93643d4244b3532a5)
(br 125
(br 131
(k 5 11 0x4fd171d4c12642953efd1530d59c27e8f25aaac9d2a7eac44446b93e9586c84868ce26d22cd)
(k 8 14 0x48a02a512e2744ec3c598e65352f2d7a8b325e1ab11626690d328cd3ca649488f5984b94d4a09f46ae42e51aa91354692d548a120472a65674b438992e4a9149408b6d253226602a51522656652d9c5c881265661ca7529250a029952d2d2a14246cd4338a157a6442a959a2644c8eeaf12b2f9478f84c65a92d0e1e9706f1f8a68706f2ea4ca5ca5728a52bc992573f16db888d4ac7cea12e52a561e8f58bf424afda08a0bf6524fc7526422a7e9d54a45533410ea408a1c54fd52ca41fa86ca52e0fd37671fa2bd3215d92873a4bf6520e74310fa18a69726cb2a72525011fb1f45ce68f52d652a3943c95e990af72ca64247cab850c577511b494aa5c257257e89723e8791c45e5a7e9cdea0df4786a3d62c116305490e4f94ed647d2d4719a5662b438784a922991575cbf63e0954cb366f11))
(br 122
(k 8 12 0x29692851132c54a2e62a44c8744adc226a52c5822c56e2a44aac42c47e39453ab8598e55cd2cb1a1b042348bc4d4a282a4b940e6758fbf41cb173a9af2558a3c1cb1f43881234599d562b796a5c479155b91d609150e212aa547bf41b65e5ec272759fd2e26b722644d3a4bc3aa6b130729552b065a13f1d112535295282ecbcda5351546e3ab715e0b99792a6f52b066ea109fc18b325ea5b688d2c44b8af4685365697589c414b513993e2549d14aa19ca15fa26a4aa948e852962fd0ea24b411e89b27c76961131d429e423a8714a952c6869760846abc2341c9d52aa517b46e921ac5d1cd2a214731ca9792ac51f0f)
(br 128
(k 6 10 0x9d4cacca50308e6995997212a9952bf4cd02ce6afd40923435321134be832b0ea4ccd489c74cd52a844c89ca4e4fc8c5ba6e4f8a547cb6de12a66a9447c76be03aa554ac11ca9923e1e97)
(k 8 13 0x19441cc1899d454a96369829a91d328872c4379521b697133aa343051a40935554ea4fa5427c4fadd724bd132534ba4a94254872c6be2963e9f8b3089b0572a50389b5722047123d2ab17287d1630d16252a84296922c4e21627322d1e953a93e9712f1524389b4cc4da216254c352a22c43c749f5c80b172d5e3f251578fa7e9b0b195925728874fae42a4b18691f92a552e4752b262711093a93e9525e52e3a4fae40cf55a08af988579d51d4383b916af4cc4d4323129b68955248d6892921c4f90e8d0e626a87a1a5d72295552ce66cd542505350e211e45a652ad152450d621be5eb9958d11c4469434914a0ca8d388b12472926a8742ae6622835f0ca958cd1f495a0a64a0a97290b9a58a62c4e52e686254b147a5e4b0f)))))
(br 135
(br 75
(br 126
(k 8 15 0xa5ab2812b252d031d126aca642fc28f2dbd93c4c8ce634e95e28e67099aa9734312b5745837819501c1dde968f0ab138b1334204b14a99a27bb90906d5888129a54cd43d5c5c8889735708b27d9d0f435988ed0c2568741169a0d1c425594399a166406cf0923f5915e948ea43d3d2b574fcd4235965c8174c28f12d48c7f4311f771294a8b958d5d660abce445ca63f4f25af525232d9a58cc5533f0c13a89f4c94a4a5720d792d0d5629253e4b575ac405410365594eaf4b4385047dd665aa512d80c449f8a5a4a4b294a89511d4a50ab909b2e5566082fd5c8f5752b2558b945362258449d571114b09a088d18c29a8f809d445aae6a948254566589547dec09ee22234f4a9ae29e9523eee8b5f83396b10757578fb12a8d9fdec55d5e5061273668505eb2528455ae407f67ab83ad3c73a18f526b2547a55632b)
(k 8 14 0x90b944994a50459ac5caf5054a1c7972c040b332cd541121166bf9adb53a2d487166bf2c69a2a59afb1ca2c4b305665a4ed5d0958b95ea0b34ea64a5808a52420632ea134d1ae7158b947289e159a6ac4a5958b12962e95135bb8174817aac6ae2640c639d5deab1a3acdf68f046cd455d66cd455f60816293f350ab62c85e202cedb35628cd19b2b19b2192becf110f014c8c509580b951f110814c8814689f2a57e59c7d14a8f4a81a48d4466acd22b2117ea9788b50434fa2ecd0a6b966b2180b2c286e58e83eb941f5cb4b43830a2c30acc0752cd063a50420cea55ecf4996b956206320e2ea508f9682e93638cb5cab14a87aacc4a64218b2ae2c24d47d665af558b9496925465ca2d445eb2a58a8959d5172324e88120e5ab17aa55f639472a1d210a588a5602c1))
(br 79
(br 139
(k 6 10 0x23a9bbc4468bf8e94af516a808737d82fe3a52bd452c06368f046bd4e5b088abc498a3af5428f584a8e455011e2262397ac6c505ea80c966a991eacb)
(k 8 15 0x928e52d6027582ad1b350a4c8d254da822366a11a50cd4ba143353ca65eb2f156464fd3d5965a51192a02cd08e94b1b051a6845d0d5711429214799617e8dbac7e99aa5d5c399214595f4119a914c8fd1d735167110bf7e8894c4eb1fa65a066a752ae32eda55d6d3485f99b6d55d0261d198e89098e234d1d648c91a6acb46a3a274cd31622ab07ed25014965e1ca505ea7ecbcf21e3351534124448dcd7e4959a9933d1c7889abc62211a8e9fc2a57e6706744a2af16586299b2b1eb3f0daa0923311f71502868268cc49799b155796647115989317a85066af55f88da3498bc59a674ccdc4bdca9aa62223575994f2474724618a9159d9cce046b166af11ca55e6af523a2af252566afd045b149555953114289a99c75922ab2cd1e4d41f4959b9d64488e254d6af0338e3355f87341aa45f8fd50acd3287))
(br 87
(k 8 12 0x688f52647abf5533f0e52a47e2b855ddc570b854d8e5f2b07e1fa730f25f1151ccf28f9799ab312a4887aa551e24c7ea3e7e4844c91f4b458eb3043d6f62a6c6c5cfc478f539532b333d1c2f7579592b394cd88a36116d12cc8e22b2b2cc959fc933393f0a9aacac22552f1658b315c7ace51560cdc609e27e8fd19647a947eb06f6073cbcbc158c639a3c266e625e8f2184cc04fdbd8b9a8f2f3999d661cacb17e8f19a44642570de18259deeae334b10fda6aa6c66795c9c3d66e486363ac6095775d251e2544d5428108675142673044aa3c4a9ca995988d3c4a90c2c112a72a651687)
(br 95
(k 8 12 0x225150ab4c9fc22a85244374387ea144858a9924412f5adcd324bd474ea3cce2229d3facc4be4e8b96645466c04588cb469154cbd419e8efd4187aa2a991414566afd43aa4808894990e23c4564210d668775840532b513243aa423d023aaccfe951e24d4b3167177aa223c50113a35c30a1d6627f2f46e2ef54c8b9accd711522b2546dea80c5d1e27e5f11554819d332f59b5cac9153068a92ab39aa1dfa8b)
(k 8 13 0x529332525a2c51972822e7f4aa962ac118b111374bdca2962e12a43a8458a366a4749787545d2aa51ca33ac582304a518c529568b12b2b04186145516a54a9622c49292a55942a597c5d1e24ab32a459952b14bc91a62599cc23d2a2a50e11b3197a2c4a94a549fd32f516a24c30a728b52a222d422d2aa54789d046cd6ee2cd5d91941a6b94495ca5062e2848d9abd533012ce14b314a516728a1d7c731298d9bc7f59915304a1956b30ab2a6f646d1623a9aa14e559d2d0e0deb3099174fe22d1ea5096b954a8a9492ad675908acd51628294d2450cd5674b4a84391eb28e7670be292a57289ccc5a28b0992ac87306204a5a59bd16494a497398d9c45d0cceb32c605f54a4cb33989514a792ac508d6670b3499bc8f45cae5efd)))))
(br 87
(br 147
(br 128
(k 8 14 0x23d56972548883a5fa979a94aa913a41d2a52b444dd8221a72a3d2e839351964b51ee55283951ea5047b949596a6ec141c838e916a83a551e97c798c2dc9ad2455d155716f3712a3995747b790718c15e4683a6491aaefe5051daf823d2e23c97af98c5293160e6a8e9d4295960cc296234b47aac7ea628393552d2121b2f91a671e484d11f6446b644421c99aacbe46e5d19dc44e5a8ea224d489a228ecb53723b694b939988e52229560896b2c3f52a8f2dd4b2b11e25e9d7e85a9c48f0e22d51e48582758e8632fe22528a0a745ab945f89525eb59ac34255d226aa1978955fbf441d4246d075a9474ec7532b3)
(br 120
(k 7 12 0x349569720e4b98c26b394ba0e1068925d4291cfc2ac55a3d2e445132b03152243838a6a3a99314cd4483a932cb1568f41d2e770671d5322528162895a653a4b44b52295c544d5d295c754ad11fa6294a0c52967f63488264a598bf46596e44c368e22444dfb57086a5d3a2271162b2e56a90ce265fa8d87f296924748e99c999b8315024c9233913288cac5ac74e2b3)
(br 125
(k 8 14 0xe921a3f4e99fa3c43532274a54790d0a98a90786cfec691045489468b34cba4bdc84ce4355709496284a56b2fd1662549a94b493b894a42814d49a9b45ee9a4cc267ee90ee588b39ac951e0675aa64a54fc3393f295d22951e1030d495327797b9453582345254793514b25748d113526b5dd19dc7498a48d3568856cb72f54cfc0eb354088f528979cd32b37e81c6fa1254ac1eb2b10256db07306fa2549fa5cb3acca497b073586ce421299ac8fd1774cba66a484c13f492a2a26f3b9a82962b592fe346ef35a6ba6ae0fd0af4d74a943f6838f22a455d2163574264b592b214b3b1fa9974cd51f2b)
(k 7 13 0xd18e96b3726a898a3b4662335139588d08f4ba2a1114ba3e569528e1973125e6a88aa44cacc4b9314542c74798cfd2b5487526567415f90d13f9ac4c19e724a4a548cbc44e7e60847a554aab10747cb11350728f86a3e4e60e95ac89cc3488a6ae52bf2b89a5c2a4ce9884fd2b0d2a52e59afe5a41d35434689ca51d7d63e1a771313892ab32aa556f686cfe46fd))))
(br 131
(k 8 13 0x252f10fd4fbec62847a962aeb0cd47e5a8a9fb5713a2848ea27155288eba52f59d2451c99c79113ecfd3a53e04cd6e5ef14583a67612ae9a1c644a93947c256234758cb5d61e291878c8eb2b1476370d0e9a3899a19393a5019790145832c6f97bc48fbed3e4649d23ac57594153ca0a9ed7a0ca0c8e3631488a5292a5acd456af21090a1aa3aab45253717889c9d72d4647596a0912b69f50ba63255453e5339789bc3ae5a252e98c8fd434eb0e28b78a0f0e4649496289bf4456822c65a2c6422c652f14b819aa18e9298aba496a2af19b823d075515b97860a544352ab1182a537ce4b584abf6f63a43a6524353321b1a7df73f)
(br 143
(k 8 14 0x3a425e3a25c25d6a9972859a5c574346c396ae8f26a588e50e54b8ae864e65e10f358d84ba128da3450d2eb13893721c4ac729c68697609250e54fe6e27ce54b89f424297235ab942f432732f46d3213f7490f190b523296a5dca4b6575712b5991b86858d4b22ceeb5272a0a3296a5dcb47478e5129264b1728a154cfc4b6c72b0d62350974a7d6ef527e5992e14765a5cb708649443cbc13e5f2652e2b45897cace75791822ca1ab92f5bce42ace2262b132e8e2856ea9092ac513aba5e5afd0574b81ce57579789712e07352a549795839a5c8759d5d1efb)
(k 8 13 0x147404266733f1255a89ab34b574acd2b21a458eb598478f5659d43d5634d0cb3aaac1eaa94696a3c4cb21a7ac6cea48a642349108daa51afd0f55993f48cf186a64ee2046d2cd1e670f55989945a1e8e1e280cd52b9b8958a572889549151753ef519662c8c2a491a024d66e9f7a83bc8dfaa113214b2911e99728a14f87727e02b51d6c190d4c8f53f4629fad1d188695ba387748d2c3b9139cc8e7e2436314a90a1a6f06f628c5434e34b06b1469a1ad33230aad5d152666b374fbc56f2f))))
(br 147
(br 95
(k 8 14 0x4fd0124647942770a2265e28090ea904cb1476b30b34e823499449673524b1d5a8cb66894a65f613f4a532b5152445669d78809916f6348cfd2b8a830a028d2465ba64daa904eaaceab37e9fc80a22494b328f0d748772845aaa44453554c0423552fd6586709140b14474ce3aa745996b0103e96d3a1fd66fd5b85306599d175aa042c5fa80a540d86347c56b347a5c4d566988748998d91e838682656696cd5212369289d888b524a9d9ac3602eb)
(k 8 13 0x4550d7895f4fd0d5abac254b5868fb1f6a5688a5202f114a25672fb599cc4e91d64d83074c74df7b23ea99f9394051d9088896a09e9d588a912d4aac523552225a8712b2955884a90e5496359489d3394761a9711e978284ee284b137a4c30486b95f6133011ca28e83a652afb5aa3ce621a2ce430747c2c4ee404a7bedca156fd16a55c0431a9efb4aa3d2e11e9711d6093218c4b9dd1747ad4fd052a3d2a49642fb3fb5c296979cc97c0480bac2c5139f8c1cfc58acd2b8f9d680a5e5a1dc3fd3c7290117283932fdb3cbc7ecfc4bdfa16637cbce675a84202e51fcb3a794f9fa5e461d3071ca21a994848bd3cfe4b51e0df4120e4cc8e5f015a849bac33a5cb39a247566166979f9bc2ce8ba4ce6344df2f0b3378b33993f0a529c5c4eacd2e8f1661528d15259a75fa2cd154754a0e99aa3b0d5a9fde2b7))
(br 141
(br 95
(k 8 12 0x8710f4711e27cb33b90f2f27e11d9f86e7759cdc869660ee8f03b438993bacc4860219a3b14ece21a7aa643d532a69de8e9f978f11ea13ef59faa44f8ee13ea0bc66a9face6e67023e77868f18ba656a0b740a22b34e845e5224659b5d399abd42ce3e97a7efd549fc7e91180888c049f4387509186a029908d3a9013d532671ea3d5327ea1e8e5547a9fb4713ea3a1e3e2050d0aaa6567352422661b0121a4be6afd6b91d1e254cfc48c74a7dea26459a1c74d05e3359b8854c48ec552d0b1474ba10e69428a12c51e19b314348e93ef54cbc4585094cc062e8b)
(br 91
(k 7 11 0xe52cd17a7a3ea5a1c83a0243441c5de3211672ce3e7e9e23391775ac4a4a0235c43aa4e527c394f54cc045cbf6460679a9170cf354389958bd4338b940646fd508a52c40fa47b9683015a88888ad65313bc34628fed10b92952280aa426e4b1721dd42479ccba3ca7de32f)
(k 8 13 0x19c4696a379592c4e62d46f45d7c3c5198688d5281cd2b17242b4a2d6a8327e378a50e2429bc52a0c9e133210a92cea5418f12348712e464f091ace9248e4357398e90a574b450d11a2356a5cc851628421a8d91aa4869d24059b2032390ad4ce20284a5ab52522648611574a9499b0bc4809d29684750a4c66a436fe4c498a1b879fba52178a0c474a57a8e98091d126294e633bd484c05424bc8e932cd09aa963ae978cde2e9f25e4d8f51d2a91fd3e162f540410aa91caa57aa028d8c859a2ef5404fd1ea3d66e11ea596a2c599239791e675084c646a588eb04b1728b14761a4de2ef52928b852b952da0852edb218ec056ad7)))
(br 117
(k 8 13 0x1eaf10cd7a89ac256a5242d51e2e53997cc423e6b0d7888ea942a5021068f4bd4b7d27e4feae97cd632e925b2514323c47a876d2561a2e66a9292548612202a89199f935314b559ba66e28ef50f53bcfca3a0251c8716b01548669dc88d1d3f3519a80c865ebf16627250acc5ab94286461533f4d57e9f048e6af54fbc4234b59a9ca90c065e09cbc69e2ddccb783ca9a9cbc69e9708ea72f125cbe272f13fcde2eb709bcfd26438c6bc438c7c22d4a5a835ad4e35f14a23aa53352d5090d7892f4fc8ec356a6f0cd5488a99a78a154a2556a834f878d3c92c7c4e96a4054b5f0f1b7a7e6f1194a9194554a25458c5d6a8347829e9f8ac5c206be9da3e78847a3eb196c34a3915a7a3296c852f07)
(br 159
(br 69
(k 7 11 0x52a144ba6f3578ba44344368e771224fc5de226a994349ab1423b358b89f33a5ecd08aaa66e2a51f4b8970f1a1c762ef574851d2e8f15b89a4622643647473bcbdfabf094c662a25b3914a2949e8378858982418cf2d7e9291c499232788a54645c8d7378aba494a5afd4f8fd21a294b196bc47e8b514af1d7a0c8c87520de27ea5d1f07)
(k 8 14 0x14315259adc4d53e54b2c16d969596616acb5552b54bc474848ddc4c95c65b0e9f11da59964351f477e85f9632d172a0a6e4a6322e646282a3c8c94cb562e52562ce964753526414a50b2cb974d342d996257615cca6461cb1d4d5835345897f2996bf56f1f1961358cd5d4309acb6f62fc86cb4f88f47cbf0e94f93572c6474a3a2c5cb3729a23e9bd356289cb56e09a94ec74311ebf305f623c29329466ae9f046cd5d208d2948374a7ec64d50d5368e10da7a6f4d50e3a172c54750d9cadde3170aca565213994db642183290acce6521e533213362a47419b1d50852ca5f64a63315748b319b2d2522d6420b590a7ec6296ab15435e2273290acce652fb13994894c356289cb5fb07))
(k 7 11 0x5f92d4d5212427da2653ab92512d3bd7c5a9630d16a5fc851e1f6c13f44aa3d2308ea74c17e839a7dca474fb90d0e9e1d260cd43a53ee59bb5c06f45ba4c1162b77291d1822cd6e3a4b391b942868b2729d4b57f0d7e89f0fc8f525f71f))))))))
(br 136
(br 126
(br 135
(br 149
(k 8 16 0x4aacc71424809432fed60793695ea797cc44e6a72718e6b81a4a5a7a4e9724e2a5ae8d4a89712a8d668b90954ba7c5c8971ed526915257a357e294c124e955882a5194bb34599ca2e552bf288bf14e234974f96226aa93148f9ca4fd5d7e2029735eef310952cc8a98c9cc74d0f2468c68c83c91b0911ab6d3d7235c976284b97e6bae49ad3c5383954e7d2a49b4b18a162b91f51b4d98ca49185cafd094589fb18b10f2abc8c9ea97094b8599ca235a3314254e0bba1d4c5b516b1cbdae454c2e4441a03654e64eab29a8a8c52c462afe6218a2fe0297a9862cc64603ea7cd15398f31978af27c849a280b1c23da280a9c62a022feef272a9e21c4a70b3bb88da6a55ae99)
(br 154
(k 8 17 0xa0a944551aa0b344ca3e13e38a36534f16694c249e88d13a2a51aa7988c118259dfc11b4398a9d0e27b7f0a5a36653346b8ca8d21662a74c84ac7d3d1973155b4452c6d469e223f554c6d64f6a614e25c831b6e28a8d7a6982451947888d1ee6260863cc4ca9d12f2c49d63836a34bf548d754d2f59a14aa8d73d982954385f8f31f14d3051b3d09310636a7ca946cc65222b1f4f427d1a42cc556b925e04a97287a6cb69e05c956c1a5d564e14b54a342669629f715564e9d0ab5351aa0a966301)
(br 114
(k 7 11 0x99a52c511a2ad55132a9d3d33052e86ab91c9d2fa0963287271ee5f90f4f96c0450e5eb692d8e84aca4b325ec193c645f8696285de9f1b52d0e52d4d94827d4e65b44c513a468cb01558912a44895245534ba92daca9a5d0ab26901328af6092d535528d0a797a96e214bb3a9f6b152a694b6d0977b87d5fb2ca5883234bfa68f71955701bd880a3429e52a52c6bb31)
(k 8 13 0x52995010ce3292952854a2a874a50ab92724f652232b11728d4391540532950e227432a960211a48d0b554549c93d5293d8ad341b44bcf77552a2b295c835cda970da57a3448d759eca4598de1627b419431ae7b4b8c168d192e51a872aa8a92780a652b530853166260966274c51728513d919829512329eaa6288307b22a5d2b952d67de0d0e29c8d14e852544b966c54c843a349e906c512791a55564c57527a16246a1c99aaa144f6c715093a12ab266468aa56ba4b457b0422d2eb3153152728a9825984ba74c5214469571ee4660a549ec550f711f68f9152b3239ea644693d20d8a23f234a89549d1f8aaaea6d1))))
(br 143
(br 125
(k 6 8 0x131abd4c8aa7c1de3613357177aba5d5f2b12a5ccd44a823d2a8d5d8b922a52a54529e45ca5d3e26487043a55531923621c5f3dae506c7)
(br 140
(k 8 13 0x162c129495a1a728a5c29442747ba95ca48c2bd2a2eb061a7d03f21c6290a409464612a4eb1cf64ad4aa912a31d2b3945c9967b988e547498a8b4d15da2ca53b91832e1a275a34515ee5024a1d5e5ca558212a1f49daa6eb2b1294ed2ae552a344ced64cd962c656335339d8f714a48b34a204fa0d6f4b12ad113a6692b0d19a4acacfa3949dae695256b90f757b2e86394b5a564ce763b16f7335d529724e29a9127dee6b89535da20c598d5d2735e56ab1964e44b967274a859931237834388d94aa421ee29d728a9535232cc4a8939169a94a5e56bf)
(k 8 14 0x5a44c45bb9b952b12ab345454895c9c2b2a9b5c6e9a5c4873144c88772a6b312a6a592752e574d4b82ad728d8a9675517616e55d3ed17b886a555e34427ca91f8c11ed0e3450d4ca5453529a989f2aa8322a5293f1dae92995ae58e262ac93e59a574b21b330d14c5caf72ae2ed0dac8b737abcac82ed5943a551309cd752b9d95943ae6de155a693194ae6aec74b80955dd5d3368a1aaf5584e98b310e599c34a5cad7f23)))
(br 123
(br 154
(k 6 8 0x13b27c86c9c9d90db4c4c25f31808a92950d96aac2945394b80cc65efb0a6932972cd3a13a590b34e9961a127a6a52972cd2abf)
(k 8 14 0x55aab23043c4d52265415349b13e979184a967232ab2f558919669d5fc0429a55afc59937235492f2fc4daaaa6c8d3a529232fcfa25b4d13aab1758b311274b98f4be6252825ee2af4bd0e49d313044aa965203d9a58abf2bc6292b2f55c645793b808a9a1ca7cee2627d53998e51328b27c405324c44c4a2832653e8d9189709757a5e8724657d36324044a90aa2abaa0a7c405665793e256bb2f25b1b7db444fafe0594fcf427d7331246578af4765f1946880abc53a7d1b7db1c514a28a72bd2ac10679c956b3978263479989728f8f93abc468c5166a955cbe322774f062ade76af15393da44b893ab2b4cbd56b328e234b17298b31969330c53ed2d18a969f6673dcc4988a6b2e4e4a54d99a5c93acd7f0d))
(k 8 16 0x954f97f1b17f13086a56fb28ebf8dd3cc390d1a24349563a664678923454b32625d2c583263711595164652e630d263350b395ca44c5524a8a7a8b234c61a9aa657e31d730c74cc8c31e46f12ae99aac3950d8da46bf8992b1823890e55d5c9a90a2558252c6c958b328a98966992632b4d636bf7dcbc6383467767578e525f0d21ac70ee63abc5899a57c651a0b15b95f0d78854b951515258a6a13c7786873959ec4ca1a4d65eb35f852a5e25d5f1915e52bc41ed2b4bafc869a2464f117665c8d5e17723304976387b2a6975f86395e9718af12ff2a2fcc10c75da5f06870af4684b8f6a92557e78a645f8467374755c97d9d2b1ca48a5e23d775357aae2727))))
(br 125
(br 98
(br 76
(k 7 14 0x243254d52e4bc86a44135929347314b8f98d2e9f598d712e9f090a7d17bd98d560fed72454af70d19ea1a8a87bafd6652c6c26a68aa4a54b84ba95ae295072aeb317533c542da67b991335a784eace130f1021079ec3d2f6b897044c5e3684a353ebb)
(k 8 13 0x4b4a913eb313d4b48d90c3c18c4261e8d4faec43c9f9694d4a52d1765b53e8d908b1a7c9491a912ee1aaf1063389783854c6d7e27611b095152e25e8fc849da3e97cd49dc5cfe9f25a917b89f25a5d9075305d2128d4f91f5dc841439dbdd3e2a5773523f2b57ba45495613a84acd7e26a9d4253e27c21d1759afe3627d7648cb92a4438913f9172c6ab4facdee1a286868a74a932df446d2b29f0f59831a253e3dd0f54bc46b84fbdd1ba2a77192e8bb29e0bb3d336c626b4f4ec3c454acacd7f1b1235584fd64344cf4f59bdd02084a1d3ebb1eeada464262aab46a14122a95f8830bf48acc918d721ac6ab1066ba95ee7b))
(br 134
(k 8 11 0x1768505512d92994f6a90ba1751e0bb1926c2ed150a0a950cbb2d92a4424af7b489a9c5e299099a7935bb8bf4b535a384cc6c488a714e89a993e2ad66f7979354b44d5674514e4fbac59a724d52596b1c3191e546ea2cc44aa68a4bc47cb66b1b8b87bcec7bd1c96a8a911523aca2bdd0a92a7c3dd0a4868b3983a742a6361531ba7863085a7a1c997b88db5c5991960bde5e27d4528692a5e53e7214f94dfd43a8bdc1d663ca4f631d1f2d1521532d419352a4ca27d1b1b8b850e729294597bdca195215e4fd0d2f46c84548af4888d5d93e3d88d6094325f1947cb60e95)
(br 102
(br 154
(k 7 13 0x4eacca91023c887accc74e8c74c91954c9431cbf95976e916d4deea4c83b41859c3c2661e837b88317187db48797614a9b4c89741cdd8e23c3ba655ed108dc657e17e20a438b1b44094a8f264215ee0c74d45c9939834c66724b14f1ed1a5a64a2357758e32598783d932a92ac47abd0631c43c62398699ca9c8fabd7695)
(k 8 14 0x96c3d1f12d87d954f5747b852cb51587b44344599564c8d146a561f2104b62e91405d22fc7b97f2f22a3de4a6d14787c1c31e1e833d88da954511b150e925683254c9452541b507a795e5fba443d1b52a8a17f1b8a92b0bf3e92b4192a66f6a910112b469322568da6814f1741d1e4ca370b3d4a8e94068a0aeb318e9d0a763a644ca544ca429b0f73a6825ae5aa992d4425e4ba561e1760e72587a56422fc5faa47b88f5d90a958b839abca7a1e9b23c578bb24446a0e8ac3e7a809172049992a558e21487a951521e991158791f070953f94538abda34315d639a21a34d063a6e1487b0a8d4a94d4ec87b4414f3187c5d4a58d3b18f8511e2eeea8d039d8d3187887c04832551ea596854e1f4d4ec968a1d8e1f1725a534bcd8e1f2b9291f23f5d15e8fb44638bb8f8955fc5e8b19))
(k 6 9 0xf6951e4e923f5d3449687b254e9b6aa487894932956389eb1ea643e562348d8f33d13ee98bd0c45dd2404951744d1334114f23d2a74a367b35))))
(br 120
(br 98
(br 134
(k 7 12 0x2cc35c9f2168a1c4aaa91075345593f3913e5d906da154651ee8a8905524c9f3887b8b2850f6719281c566228bf9599c8ba4683a7d3a0da5364aa910eaf24a21c5b38acd222aca2e5495c956b25e5f98c5fa3d13449a45dd8d14d2ac94e25ad1320c9f17f2b4e856d4d2b689ce72a6924e5dd138ba0f6d448af44d251131ee57b2eee39de49c841adcafa696449d971948a0427e8a3484fadc83abd228d)
(k 8 14 0x2a49d13f4d4b44f90a27d3a27d533d133a687d9ea5a810a2cf53e8d25a13b4fd1e4b171172a5062a5ae4ec6926f4525cb32763196ea54fcd49e89f2a454c549d3345493b3d438b32a45da669fa6892d352d13e9d12ea94085d8c6163adcce9a1c6529f46827eb68b0974f91ebb8bc1c53cb34092f54823e9abf8a8d79e8a1d34a095650e9b2529f3d0938a1a5763559af4d9288f8aa045b69a0b94fd3e7a8d9088f0a1a5eab4ad0b258b84fa2a49d6669166cd2e44fb2c4091513ab33499a13ecd52a3e6b0f))
(br 82
(k 5 8 0x9b93b92a7e6a83ba43a6762ad6629a92a24b9638892e49f0a6c95125cb1e1f1d24a3a60f15)
(k 8 13 0x4753b21cb12640bfa6c6e2e8389f4ed2f16e8cce5ee25e9f0b3939ef1db2889afd2f13910727a6bdc93c1eaa850aa348fa2a4aba3857c9d17958448d23eaa2a90d2b74f92d25a99adc8bd0c41cb22fcb159c9d2216ef717e5ecb37bc9e3b25054afc5f855549671b938a79176d0aa8327c598449329ddbeb71d7b847a0c9f0bf3191ec09549586323d3e698bcd48ca2e8691716223d670d4891d2aca2a3a91145274b319058ce6322c6a21233db29270baf709f26d4e992c68b0d4283ad3a1d69938c34758977bba66a2ba42a1a651367d02c70faec65278b838d8e561617ba5b2722e7bad34386a448b8908ca34902b33889591f4d3e91d24455a2c3e8e28126a9f86a742bc4ba46f71a87ba7c40c9c9b3e84da2cc706d539148b8a7639165538a664acd)))
(br 128
(br 102
(k 8 14 0x1a29d11a17f3b2aee6a90da31c7bc35410a6c3d662ac22acebb192e8654089f11941b44164d18c88ab31a23daac8112d2e9a53a60463266bf0718c90f968bf25ccaab055d0d0d6588690c8c964f6690451e86332a05532525618e29cab8bc9f0a07b34b449b863c3e5a5ad1b2b0fa3d8973291b1754c5443c5521e5f8ab191564b97ea93d8af1549282bd074d2ac651e1525f86f55994958bf11e43e0f4d4b90f1168f55c64e217e7f0af4b90f55d0c136ab969174345795765928af2ac23ecb25c287b15e55a3e2b27408539ec83a3c43c57c9d3dc290f49e2b2b051632a72a6ef1746a54548839392f43cf613d87c64969192ae3b27478465237b84baae1e7b21e8f10fa6b1ea614e156a73d8a698cab47c3cc795829c8c166539fe468c8b329e1e7b32c5589787a3e2ea5)
(br 82
(k 8 13 0x93aac55aa697d04157553ccd493a6f450b66893a2245b1139da8a7d2267b8ab97a76322832f4c43c84cbdc794ecd61f6d07bd062e2bc5454b7ba5c27caf7ba36464cc4cd1b1b2632307a4ccc123d1a9587d3424f2f8785bbdd134b90f52c48d6ef7a68578f791a342dc7b7ba5e7635c4795249e5f0f059cbcf6f755cb4a6a564f62e41c749439e9d7234b9352568ba344dcba4ce2f2f29a96835cf64798c9ec5d2e41cd718c9ec5d1a9526e598818b93d4c9e61e1594b52a2a72d978d74de7b0f0e9a6933097459373cc3e7b1755c549393e20e8994d91b451a31c35e5ad14b92f345571d)
(br 78
(k 8 16 0x7f21d5e46cbb8b22190e414cd6e49c8929ab347afc8b88236887b2d5e9713614d121364b8fef73daac232f73f8e24c53354898c94655392f07f559530f3d94d13187a9d1e5d17e8c8bf75854afc93abe4650c691f52e2acac8faa73d83aeea99afd6e810f208512388711348fa5857d754d554b217e57bac99cc45a1b42cabc99adc57a3cd22768babb2313c7348a349b81c47f2a64a9abac38d361e1123e90c50dee93d2c2cd2ec791a64b69329aa5e3ac59a3c999391b0457593524567274beaa1534382fd6d319dbdc34a6249d319d90ebf053eb72f7baae5a2671717e46a3a72c9e470d)
(k 8 13 0x4b8af25c8d91846d44995faa43490f3e90f11334aad1a234ab49c559ec55855cb64e8ca3d2a244991224caac8785d244994b9f48c9664ca544c826912f75588323c7d0ee43a24434aa10e49184fa9557a3582086afc2ba5cf65d26452e1e1a289c5c3d9022ea1c87886994b9f4898ce3a4a6bdd965b92f122bf0c68999c55a2e43d23a6b2c68976b7246514a2a6263263135fa1e7b998cb0aa2fcf7658e93dd6e5f1968921e7b418914dcbba972312a3e9a30f4ca3552e5))))
(br 123
(br 98
(br 85
(br 151
(k 6 13 0xa9ad6a5acc47553086a8a5b2123b359b91d8c8d74661a0fc4e8a945cb27f137428fe9f5994b5b21a5047e4d444b950d46a1f3112a9b931a9a4323)
(br 177
(k 5 7 0x4c498ccc4c53f1711f9a95b90cdc8b9d249d5e135b5d4d178fc642cce54868e53499a9a2f0f)
(k 8 14 0xa3cc45fcc6528bf3d90fc59960f6bf27e2e26f6926f4db5cccab996536d632e1b4b0fe224a526eb3b48b6dad57089a0a64448fe4bb2c419ee9a07b4185d448fc2253e8d98d4c3da264ded644e2e4de43230cb4953a48d3109daaa8325a6821453b599689132b38e94b44ca5a833329647d13a09138c893b951d9bd4caacee6a283354962e4661a4c41ee624c43dc8f1a9d21e24a9d4de46989671d08dc88abc8e6e92d346ba1e59931729332cc98b947e274de4cd534ed3f354343f93f1715e5c938852644c90b57042933535999c4bb2e6e27491dac63928812643f90e4bd6c1ed7f23898a6a63811199987b32e3e6323e93d54adc4c99a969b8abccd37ad945a688fccd676b2b6a69315493f3b9a88fa4f1914f3dcb61a4b44ba9a91b94c093189ce4a9c3e2f7d)))
(k 8 16 0xb70a64296f7f10e2dd354369a24687536feaf21a9aa2f1f13236912919725788d9fccb52c3c5b82bd2f988838faddca27cb72be4210a66a7e2e07e8ba7cb91a227e2ea5196112e54350ea6abe3245c48596af2961e8d29e4f84fc8572098b2e26e55788393350c51a6a768bd3c41922af27d021ec9bcd44fc5d4a16e4594d65abc29b5345d9615353a5c7e3213e8b1ec96d9c3d96609a9d234995b95ee513e57c840e58f9ee7717918428d74ca2c9b2424c898a86a58bb2e1e97112224974088b8a3232250a227354352325d3229ae5244205ca48a5c4ba0cf61ec144a2a1b19428f74d237171168b88bb591d23b0d2687b31a65660a6915789186b5986b16d0223ee54ed2e9d1669909dd563635a7d6ebf))
(br 102
(k 8 14 0x12a8e89541c6452e321329b495194ac3c878a2d2e3353032c65dfe32af233394189712a528a2874b1e594192ea542c653e1f443d0c3da944a87b119429193dca49952cf4a1a524cc961ed1032d2eb1c7c9c9fc2c90a25672bf4889504aaac8b8ca145f8a991a653e14a4652b3d246a1c961f170476faeb4c4ca12e98a66d213e5f957474e65a1a418cba912c45791d42d144e6c61168a958cc345784c4e9228bea95f85fc64d112d868abc7e32839c82c4e2b30b18cc363a17e45254a526e34425c8368a942aa5632851252557e994f84eacc2aaa4266d213ab32a633252528b8b32c446aa446a94f616252c644c54e8d428a714a550793fc9532d10a58f8b3234a5143b594a46bae3214a8cd3434acc296321ed1aeb9e91f0f6b31d63ad173c89f45d2f4392a561f35)
(br 134
(k 8 13 0x234b325428aeb4683d2a48d4aac41a420cb28d75846dd51d5b88dbac93a374d42a74106eb4c51a4d48d4a82c9128d04c8f48d759129509572acd523ad3112775851a68eb6591d5bd54408289034d5b87d1444199533690eb25cb2265128d4ed2c2bc5fbad3146881174bf235522aa3da5c48bad070912bd2e6d11a1ca2fa5eb683aa52a266b707b418b74fa5c97aad3b2d1064bd0a2bd1a1067b0a643a045d106852ea419312ad17c58a72bc8343a3552244c7a5f3111fa9a5f1d04f906a72bee2872729a8bf47d0b4d11f27e661d69f4b8cb5f91f41c5c262baa14e52e92f2a6a5e049989cd4d4bcb8859798c4be4f55bc8e50895f8838f91d97a16baab4e86345c4e5298fb948397e5ac65d2d438fa449f147aa83491a8727459b05ca54458e536513a305025452d58d5523270911a53a5549158d152b19)
(br 114
(br 140
(k 8 14 0xa7117204fa2bc44aad1ac1122348692b71725c26e5a4b502833e93145c45eda22e94cc6bb632da32e5b3725a9a8b7578672dc7b41a1d1aa912f5589a96e2e3e84192f1715651e2e1123ec5c8a23f172aef245c7b1122629accc8fa0c9a4adc6c68dae8bca6eaf16698a5e7b106468fab7968214cba588da9a2410b0f4bd12ab8ea9454e624c6aa44c41cc66a4bc9cd4e3a1ad1f0ca44cc454e0d0e5d429c894697f3314e32d4a838b8add541e54f3128e29e5e7b09f449361255995d98a24a240a15569d)
(br 152
(k 7 12 0x4b50699aa4af5bc57c9d430afb7a3e2bc46aa43d8faa596a5c11258a743d8d27d41844b2d1a51c32c7b5292e2151aa9b6865d1d2f2ae4e9131b08d688a698c8744d2e6a534ae91a4bc5e870f044e5a5d3e86326e7d0834ccc6894684ecc694a3562196892da8b9f53abf0a59a88d4b5520fe35a3426cd21b43f98d963da744be4e9aa943fa5a2e830ba47b46aa512ab)
(k 8 14 0x12a2555f2d2fcab11f75896a448f90b1d4b91f4be468d025cba919690a137a692748f02224abb695426a5a914684bcb4faa9137a684dd352e11a8ecdd56a525e50e3e2bca1c7c32e6e53c74abe272d4b9352529aa5b3787b4410a995995d45e861669d9a94b4cd1748d060fa4a9369ad2c27d474ca2f4328a8e85b9534b5142568351a6a2e50d512867baec8c1226d5887d54cb52e23a8525a174faa912a44aaa2889a8ebbd98c35a7e768ba757e1b4a924e4d9529d3a4599374e8aa4d82ea446954a555725)))
(k 5 8 0xfeab2769f1352e50a4c84288cd353baeae45ba251ac7)))))
(k 8 12 0x26295cd428648455d2e6a9d92857d0d4b2c662e5043d633172c5c495ca2942368e2fc92c3d2ee5a1c7c15eb1868912a4a566897c9cc718e436663164f194685da3ac528a49e3acd08b4ac340bb9eb342ed2b0d99c648b9520913889b4091a954559a45c2ee428ba058b2d4b91748427d3a2352b0d1629789f13e830854fa3e9704293b8fa7d2f17668aaa744cd3b5793e950b14291d27d3a27c4e98c57aa52a9708f5889dabc57aec9f4aa361b1914a50c9cd4d9a25acd90c3dd707))))))
(br 139
(br 82
(br 128
(br 142
(k 7 12 0x41c83a6493c943dce93faac097dc56f517b897d7e3623d2f9389715f97a644badd8e125151ada66beb9cbc99ba66af1182a184565e60b1e6a092a13454faec97c6d335bcdc3de4aa698220e63b3513478f74f860ccc63c9e5f19)
(br 154
(k 7 13 0x45ba4f73d47496e7aa851924e4c8ab0f51926e24e835aa64748b69b9e5ca3a459ad5378a9ea49cf523246502e51d272a13152692728250bd43a47911eb5318c13fb9448d337490f65c54db3d13374899ba6da3dc3de9acb7a865d344ab043ecf13fa66e98aa3493a5e7b84794e25d3ecb246b7728659574c9830f13260ccdea9d)
(br 166
(k 7 11 0xb727225cab16e519eda41aeab21e97548835bd0474844bdce998a344cd43468e54246095223686959e85ba8623c7d46bc4af96ea114eab979d31516e08b78c6d33142c72666b97850a64c14a8a923446c8cf116f4125f197bbd41fd394245d4cdd221e9765892a5c8d4651ecd)
(k 8 15 0x3dd251ea50e2a74a349ca5e7a86156af792a742a4bb8d8479664e2dd610fa9924ee907d4c93325d2774e94176c21fca91f5329d16e74cddca234b77a8b74dc2ce4f61237251521e56e2ce4e998acf410c7d92ec7928464a921c959624e4308f27d669bcf5d2cd0b32751e304cd183151824ec961e3ec4e99b0f13a60b1c8f2a87488a598f531d09a183a6825ab94f5a88e54942d96727213432681e5cb271f6c73ecf42373d4c93d7aa4a9d12774b34fe16131e46424c72675f9bcf42056a78a756e05b3d67b1522a0b627eef15748609d315b090c5b91e455d260c251b59))))
(br 125
(k 8 14 0x13d2ba49e7b410f719b3f9a8505d65064e2c7413ed744b93e4793f49d4f3d7289c9fc46d6a9f29e4ae919a4bc8f9684fbdc4ecbc47ac427dd2c511262889505225db364af105d8ff352a48f92853b942868514cfe4ba7dd212faea9b196088cb0425c7f9a9524658227497c644a9fd1f2587859d6297b065a13af126a7f162a94b43dc47ac69a2928da1896d65521ee58a7411a857ba5f4d0a974cf66b310514c8469529f09f749fd0a31c7f47ca636f508d60850922a6d249941d250a1a3692c1268609347d11e50d828d408478e5244fea708394ec67583fa36369f749251e4608b39ca540fee553850d0b1b4fba43050746a72748e910ce535d3446d1e4c9276088f264a1a4ec1c18c1265373c8d74127e2048da7dd3359e84b94e990a79592287a3d9b15)
(br 123
(k 7 13 0x851dc5e7aba4a78ee54b2ca72dc4185e2d8b73953a1d31d7a8b516ef1a797c4b63b1f0f5749822ae723d4c13a4f65b9fc9883e92ec18c82354f31262b0931a194ecb07f29e6299097318fec17a8a715753d43929fc46e622867f5a64a9978c3c56e8e48d432153e12e53c663a1431d6091f2863152f0f659234b4eb32d6f09)
(br 122
(k 8 12 0x6291a8f286cb14146d3207d46a7d9629cc714e7f609e48d88ca059632c1f52e7f60a548c846942c729c5087346a3e3612a971ae8312f6512e5dc658265ac43051b459353148d47846a368f6384aa4a8f23246b2d3e1e31b4ad192344d485958609e4f18d9fd4f2f1962dcd627a8f32c25cfec14a8659830f095a6997192347297620506b75881194bcad1e25cfeeb11972a9c48c4bcfe820a642a3519408632dc25d6e6d235429f74c243952e5d8bb5b895cbc4bc958f13)
(k 8 11 0x19b3598a4b1d0b1cacb193a8db34b192a3c1e64a23a63cc4478c744c959a991621d31d1d28d0e513f8cc75d27f5388cb2c11b4d9193d1064bc7632e94f88f0a78ca6ee925a55d4d8ca6f3d5bc246283ca84c50d18cac63a047a5d8a4bd6f2d4de2a464cd13e0979c8aea0d379fbae331d18227d43157488c98b29119638c74798b2d27e8996262891225293159b250856b93f11b1b4f85dd0c759775f97c55e307)))))
(br 88
(br 122
(br 91
(k 7 11 0x13f46c6bae7354bca289dc7535097c76b6f73ae7f190eb2ee7e2933f2fe372311e12ee94be7e5d89f9768d9a8ada5cbb94cb4234b54292e28497278f72471b5f93f3944ecac50aee3e2fc4b9772d1d65dc651f091ee6397713)
(br 84
(k 7 12 0x23448e7a86cd45994e8110d53a529309acfdf60fa66d954d13a78cd61e4fc6b886994f12354f0f116bf8d8bf1eceb3c478a4e5e9923e4b4ea27f2d72a56236a8cd49ee048ca5a6312d1f51ab2846a069a4b4d79acfe1a29e26e921e2468326a4ccf691c3d7ecb)
(br 70
(k 7 12 0x393d9d7352625a8c72fd1622c84cc52308153bad0a2271d4acafa124765a3ee7ee54bba47291629c8f49845c3c42bee6a11e5d14e47a049305f88153a161f3f0a72edca458c75652614f0f9acc4f6033a050aa7758a713f6bc3c1ca7b42afc5f9af4307ba157e53d7e471b2465bc91a161a2148f29e1ecb)
(k 8 15 0x9727e90835ce65da3e36fb0973052a45925285313046588f608e68e304972850226292da4a149c3c3950f4b91b6b8d71970f5fc8c3c8ca1343065b0d4a87b8399947987c94cb1ca9915696b053a25c4cb343052e25c99788b350a14478cb5f91b3058e9d12e4f6821835d25cbb96a54ba26435cbf4c8b350a143058e9d1ae2cceb3061e5da54720f6a10f192a3c3c50ae91d6cb08ec3e822565ac1408fb0954e89d3c874982e52547b692367492ea106ba55d265895275832d38cd42ee7e242c72edf6059a76cb3516660df747878459f44596b5d135869354fe3a851f63aa5651d3f8ea5dd243424e1f4d13a55c743ee1e8e88ea3c4d51f0fd2a5c2063a31d1f1f73fa386bcfe464fc97c4e6b5d2ed824750f04a9ed235f94f5d3359719))))
(br 114
(k 6 10 0x236a72dc96846d645f94eb7869311523051b0d87bdc2b2812a65a2b32d09793d34ba29b273694711e60a044a4d223e62a19c4a918214d5d50b598da361a16a6897335038a664a60c9c68a3642fb)
(k 8 14 0x4ba5b07084a1535469352fcb79685fb2c2fcc64e44bc767eb78cbdc24e46b5c8310740a4675b2834c6e6a92bec5091d28446952508fb7542823eb6a4ade6a49c3eaa42cade4af111f91a3229caf8938cc1dd627e65d1c4d6724fe8f191262133530aa646c3dee26b2d0faa14644964e24e8cd944964e41e325da390730496c95029a98c8caa42ec47b04a90c139953753ea35f69520e7b8f7928535d224ca93ec95e22ecf724ee9023e0e818c9ef1d8481028f2dd2d83bac5b84c93a836b88d9ec45cfd7e125a69dc4687da6a051ef117e2fd2e4d49312677097208fa8147bec495315357e204ea4c424e9a7b25e1e46497236bf8ebde1ab505acd4a94b453c65ee17725053c6d25939536513246d2547cd5f629b2508f46e8e40a6b0d20f1978a12cd)))
(br 142
(br 70
(k 8 17 0x23250adce921e5ac6c4c4b58d81ed0a29e6b2f11397ad61af11d275a662672f27ee97885a93a2ed4205d2fd42284f73f14f313ad0a0baa3a1453cd5331b286978d6119a1a5d7ecb8793f0c79fcbe26f51e2608c5848a123e3faae263ac89b34c1ba85cb0487b2c13f40d4cf186ade9a2a6cb0527033f49ebe4d5575b0539175f132abadbc49a982759970f9785ba74b521a3d9d610aa8d645acd66260c3e36f716a57d27258e9408b55b8a75f45aa4c1c56ab71ee0e941bc5378de8cb233427b378dad61208aa7e67432a2608bb98a2b2f9ac048c98a4b46299b1919a97ad5d609f84ad45ac6e0307)
(br 76
(k 8 13 0x3fbdd094043dd13809eab51ee1278dad602bf0e9839ea10750e129aad603371471d453b1c851562724513e5527e8553cd61a16e1317bc952f9ac042dc7f42897bdcbf9ac356a26a98c048da4e16e894295b2a292a5e9cc9c9fa4f7325e3348dd4547448cd38da66b0d4e89d04c67f0d44d6e8513b357abc48d88525f35053c366a2d33592b349788926a7192a62b57888dad44356351e3625f3d99cd463ca9d1d0a236659a9ca84b15ee1122baa3c853162a14999311773fa18793c4a18dcd5eb0f)
(br 64
(k 8 13 0x2369d236b516a628b74be3274c1c968c19984bc9499a5b2f9f8eb1d297cce1a25c2d4a142c6c55848686ab4bb042fc9f97e97a188599b2e1ef50c574a1215650ba509968cb3049fa9a979d227eeb13f65ccca6d6d6e12e8510655a74b560c343167e0c1428e94bcfe4a32cbf9cc4e323ad4d13d46666cb11b42897a7353273338c8b3cce6ac187bdc2859a4e88da0eba975255a822b1b4cd6ab73a66e05dcbd25ada0eb58cc04494ab93889adc7d025ce30d9ab35420e2a10970bf8ca7e4a8f17e4791329af74b9154fadd6a2cca70f79d9d623699c045f92f0d1a82fe7f0d93add3af1)
(br 73
(k 6 8 0xc50b744ad4628c55c8855aa7c7a8bf25d66203411547f5a880afcb53c56e9d0b33d53a1ef354256a3d58aa1)
(k 8 15 0x43d013c4710b54b942424c74ec9c84a0e41e6ec511e2cd27315420fed72fc5998f274e92c4ba1e7885aa5ca10bf7b860aaca12a872a74e251266879397bd063216a9728478a029d9385996a971ea3a5ee9f20ea1628bf43cf116a2d53e2d5423dcf14ec645a9423c53b270f54f90750b14720b35a98aa117e43cf78c8bf23e4e9d25d1c5a92d2d4b94e89d2d4c55085aa741c53a5a98aa10c12d52e3053a13a5a98cc550826e20d162a248d8b9659829d1eaa1a085aa5c5aa7c3c927388f15ca74789722cd0d4e96a62a86b22d42156a9f21a3dcf5599729d0c57b8b37aa02a11c8b52fc2cd1e658b560a747497e63a84973507ba458a5a8c7226853141ede2b5508852e4e520ec520220deeb54f82861af74044bbd486bc53ab7)))))
(br 148
(br 70
(k 8 16 0x27b1b096b35158d88f2828ca7c9306698aa196d6427d6ab70c58491f86d1dd70713e62891a6ae91274b5d3197285c92a2429f74ad45f88da7dd25660ec58a825e43d865a8ac1cc186bec12ac08fae9038ad5d25b98319728a6aa43950f65ad44fa561af708f3edd204fc8d47a2c1d0f6688dba48a85f1c53e50c1d0f62bc47b9d613e0a1338acad51e9f7589f12ab5285ee142b963bec3888550c3491c4dd216a53942314a913ea1025a7cbf4bd425ca9d0a2851e2144f67f4713e0969fb08bb2189f3950b2314225553354cbec2fe63098d827e91cc5530d44d960bb50d5b48e7e8a8e94be5b0d13d75a868dc245dc4d6ef5)
(br 76
(k 7 11 0x8da9aa95abd43edd24262a1d255244f7425ca26afb237092424d5099f8548a19abee373d7a9b429b157d8fb728314a97dcf5ea7d29a4fc74ccdea83812a7b5498299aa6f78789518a4a8957b9315fc944fd2a8ac1c4e5ee878b3938216b3692b3394085ac9c2d64e7349cbdf70d1d226b0d7ba12484a14dd417a8631fde2cd)
(br 64
(k 8 14 0x12ab586cd4b704ba2ac596a6e8c8c5335d30710a25c25cdab32add217e6d0c19097e7d5a85c92a172e93049b2d0a727d725a92196a7a6d0a7608a7749f5ca12d5d895062a567f3d75c1c53b061afb10a29d8210d1b47d53b044b6421f632b90cb86aa5ca46509043cf697658eb4b56f0d5a896c350966bdc17f25428fb9a891ae8a93ea5a24a7d5a823e4b0f41d9af10254c54565ab92428686d334459a825d4e7d8ca85d202869a6d42bed098d84fae44bad404f92ee58ccfd2d5461aa9658970bf4f863a3e7d4baa43ad3e32d2b3ad2eb5089cf4da3ad2b8691331d1f3ea856ef5)
(k 8 12 0x1eabf35cc720e39522a918a548bf32d569518a41cc15987d5a952971eaae8fa41e1aa1074b165a3a61a32ce966884cb484a8a7ab343d59625aeb83896a85d30da38285d2659832d0f73d59674c3454b366a3917e1969524556548c718e3ecf586a3d424b0fa196609f4478c542a7d6a20e60a5c3c97e95598f510d8cad4368b586b15420da86c1c21af73352ecb54a4c848f1628788eb74c1d091ca46d3ef75a83c526484e54baa427f0d4295f23e833ea85eab7))))
(br 154
(br 70
(br 128
(k 7 10 0xc11d260ae474c243de9a4ce86534c1112609a65e27b432628a9832f246e95a8e94ac34989a2465122249d112990e849dd241cc44194d659d2a90d24cd6e9d2684565e993a43dd56c132b940a795c3e62152bb5b82de864cd72970bf25c6387aa596f5)
(br 125
(k 8 15 0x4fc9f10f7a8f572c842b6f19fa8b0d03d72678a2a973ae7e3c81b67ef57b83d5d61b58e670792873f7abdec63141d7515065af50973de7f19a39279584bb1425e42b529c5b662409a2a972ba4548e55383967ef51526296af10f29fc553e10e5fc344e8a912a44aee1a3c4a14c62a9f1e227e952ec549769f7a844aedcb214c8a92840a798a7ef58797672c84538a77b8a72ed0e4fd7f0d1d2989e250c550a2541026d22542bb0857a93a2559aa70674fad51f1b)
(k 8 16 0xa72e56f4d0b54fba429e1e204b75ac6c6694e25c42a0572112c75086d07f9fafc173714f9ae5dc8e3617f811d68f05fc6d0a4bcfc50aed6e3aca1c8429acd538a15d8a11519b9d691c844e9521b53750cc50a0aba9d3e54cc45497e4c54f214cc6c50d2e0f29f12aab262a738811f4d55952970a93383c99ca197d2e9f29d02cb8791b13e5593a71236558cb4bcbf4e952810958da5a9185da9cb73d8e920d12a186825d8ee94be26f51ea2a4ac8f266952a713f9894f218d9432bf1b11b2ed6e21c7ad6c5da9d332f112478c722c042a74caa5eae986bc42d4be0a97493d7e2dc2dc979f97c86afcea0ab6693f2dd8a4b4855aba446d3225ca75b89da36f12772d74c353e4657f7284f64214e6314ed1868a714f2114958d43989d70d42c6c22c8e4cca1a4d4e10d2d50a3d643434bb2c86b061ef7)))
(br 76
(br 120
(k 8 11 0xa11313a5530d02cc989b4e244a1f25a69250b7b68ca2dcd6f70a3b5ed2134d216669acba4449d251474db5064c6021fc694c64abf86ad47b91280880afc4fbdeda348fb98899c0492da443dee35e423dd218da5efb7a898a3627c8929ebe28f75566d2f71313293144afcac835eeb3f49c5d67f6998cbe1a9d0c792829e5f3114e2d4d127cfe3455725878d131c17eb62ae4a1b54e6304feb6a7979694e45dd464a7f1565d831e1e1b577890bb2d92f6f539c61acd)
(br 125
(k 8 13 0x27e42b516a6d1ca5a98b3d22aa3b342753e2542fd0a31495be994b08cd12a669c6a22fe62b50cd2561e479392249c9b53ea1868bf14e5fa14254bf86898cfe7a9f8a866a84e916ae590c6c5658a44893ad53d335d22429d1941ca4f9fd2e66d05ea2d412338ad6b3510ca2d4cd38cc61a13ae50f7868554c53ab580c940899298a16ac505a9c6db254eb96424acb9c3c35d2b98d1429d9a54cfdea29ae58093909d32da4b0a0228a328e36d27662b519a5d9a29ca861b2f)
(k 8 13 0x3145da1f0d010ecd74a7e1272a462b29d4f460c24558713453a2ad2a12ec508dcc4c14eda4ca23655b34c5508559849fcf56b0d87bdc21e5bd258228697c349d98838a741b61e5bb06d22fd231214c53a6683fcc4c1b4c3cf221a9f05d8cd1166d8da7e133706d6b8834aa5e60c3d420a166860d1ce5ab8f72ee8709262306d219b255765699855a5c40976cd14f2f304fe62c3e82f50d2869ca2a491b94196977a9e44f52e72d053a24a32d2e609094949a25f3126341b69315053722a4d5bcf49393748dca9d1154c6563de8644cbb91c356b01)))
(br 96
(k 5 7 0x4192b12aa727a9d4b92110f42a9d56f506d7284aa9a4ec3dea20c5984eccd5627e975ac3e1af7)
(k 8 14 0x1523c90d0c70950bd43d45ac361ef7027d43217a8652d45393ea1868a12d4436b3398abec9b9ea35c17ef54e96a66bee4a8a8a92d43d54e5f93ea186bc42ae1e3d5014a92717e27d9b0d090db44bb35e219b514fe1afb4056a1ea9510d3153eb510d455f67aa86368f10d5486d4354210aa727c42aa5ca27c0754bcfdf6a966827d2e5ccb44bc343ed2e50956cd4a80eaa94b94346d3efb1215492a27ef55653e2ae26f762ba42fd6a17f274ea124e434b144fad4e57b88aa1ab521a72a76021b4a910d3c4849b5428510a89b143d8bf27ea19e8bf72a75eab71ca5a90d19a3351986ce4e514f16a53c268627ea6c26670f7b84fae4464aba1a740a94bb967f131515865b0d18a9194e21b194b55225c2552e9f5cc3dea0d61e68648dea86a748c91391ad602cb))))
(br 76
(br 160
(k 7 11 0x1474258b3d0a9335f62429d3a431e4ecd788435649d80c944f55214e3a49511e16ddd56fb9083a52f4d0d19e85bb1eb3238085bb150184b945aa1224e54cf4a690f46d079eb145595229cc78db35f67893d27aa913111a5bc267ab580c54879095597632c80a54e504bc25d3471616591547e5f4346827d2f090973dd56cb2628acbd8a454395967b87bad5d62429f5dc2495c7d6ef5)
(br 120
(k 7 10 0x98a14b090a7bc94838f72fcacba61a3dcbf1ee5f90c43d0d5f9ee892eee992ad421f4321f2792b345496e0ee2055243bb874ab23a646a91528d262929593a62ab5b092f10f97c542a6365bcc41f5525bc950af5)
(k 8 13 0x86a628d2dc27dd68d9499f9315d898c6c3a67f431d25fade12f541c51deaf70b74e9423d44561a7ad850946c042d4eb115a1874ad4a15bbd61211ae50a18d85fc6e66f580cdc8689ec36d246d2111b42c356a46cf7584c705f134175a855915b49448aad50a639fe863a451525256d22fd422fc4a97e7b17f2b5ac342852a6684b2058e29cb53f8915fc564e52515494939615461a8a85dc5642b50bf86a2aa16290128b0d1ca8da0e60c5490a025144a97f1b41e1a17f271d663cae2a4b0bf2625d86a034724280887254bf8693f46cc18ac8d1afb21a2d49291aa712b5a8469225da3892d45394088f49c349089560c55f6494c51592b24dcb9514e67f0d425ee08aa352b0d13a46952e5808a93156921a8a87b27b2b9887184ad462a8440531af8854268650cba46e8e29ccb91a35eb0f)))
(k 8 12 0x74c248c874bdceb8487482e53f07b0bc4185d30996b1480a12659094f5d2cd0c5514c11d260c85f63a612262e95854509a54a134d80b94040aee7ab5838585215ac1de241cc17d8b533423c9796d375ad840bf8da3d9b4d80c54485767b9155d5619785a94309a687b9214b52ec529c25d5196ae463a84284e608b2adee63a7d9a2d44fae466a04614bc25137494d21e9894d80a2b771234c51944c99c052e8ad8596f5)))))))
(br 131
(br 128
(k 7 12 0x33475a4e57a94970e24bd8249c9b4cad42959a2365dd54a51d693c651a0814e88d4954acd44d2ed1049d378ab341e536455163f54d24e4bd2796a3c318eac126692a550889a94a1aa691b352ec71452859a5556d60c9ba656b21)
(br 126
(k 8 13 0x2c61e8311f4c87558a5c44ca7264ca3aa841d4994b91350b142c493c3d0615e53dfd531cc58c9d420df132c52e9d05bc9e3246e4616229ebe63176872661e2832725d1948c91a3265a28bb24e8dc8d0f3aa349f95f514ca524ea4e949528a54b9134fd4319a8dd7cb58b92d749a1cbc284a68ad432877b458b94dd4e1e2748524e274aea850a810b750a8a0ca286aa8142a3408b9fd6ebe50c92af69b0b35ba98bb33453a26a119a979da96320eaadd549d8d14c95f1a2990af7ba273b0a598a324ed7245c785dd7c509a299bc85cbdccda6d745c8a143d7b4594d265375391b1c9195348c37a477b4d8cd48e3621e296ba1031943e7eb911b9fa9cb5a7696a1f495081033f43ea643e4625b3fb5a2c3a858cecde1bd0291a6d2eb3)
(k 8 13 0x9bb5a36b5294c508bb599689ab69dcfc4593e2e2a69328b099458854da369f62c848c8b716ea118242a354ac7058d7d365ba4e6683ed1c9357c9b49cb75a8b327eb5629472dc9313f2d6529785756b0f25d176b0ce498af4584298b8524d02cb26c17daf95e819385bad75f97d6e330d0b55bd0aae919232b5a48b16884ded6a3c3d2d9085ba844bd8ad118b218a8c5234a1ad629ea64fd5329e1c11b7d57d595ae877108d4288d2bd6ac10c5438874682753e53cfdee668a289722d0a6f166534ea2050a9d05a4e4ea5ad16b558c661aeb24e2151522aaf468651d49391546a865a24e4ca84a49a290a36468c820499235a2234add1d2390a5d8a57c8d917372474916e2369d9be4e27e26e751f68a2c51f9cbac1ce76adc9e3291b454ae9)))
(br 123
(br 134
(br 140
(k 7 12 0x13d40c7c51d03271479496b8f840a14588ad9ed02b593b0498a96ad93f51d5b54cadace4eb714227e9d4089d58855a147aa6a9d0fab16085fdac5aee20eabfafccc51eb63035f4fea7275bce4214216ab755756220d42235ca6688d106a12c4cd8fa4ee91662d48d6096e2c446b04275425aadcfa32c449661428d60d2d272f)
(br 135
(k 7 13 0xb139421d4e5aa36bf313ac5a96262d3431726bf89b4cebe2d3512d2f1b591361ca79fd6b51e362375910249ada9b27e98cd42accec597a645a8b54685398d320c5b3a9a9728eeb17e0f637ab35f51d2e0a737d2c59d5653d7cfe1fe5f3f4084fd6a7f15f2f45b2c2d50210e2d52699085274a2814d840aaa50a741c48940ad66a112b531c2bce244b951ac1)
(br 120
(k 7 12 0x9eadc7d0f644a3454d6e3e8a692e8546ac43a88193935215422156226a49eb69711b9acc44d54e5091229ce33f4cb341ee4e113275b8b726a5bccc4096e4cc9e4a2bc4f91a4092693a6a9913eb79793509b3dd34b30b74c845d7e27318dad4449662c45387f3d8afa9d2e816588da7c429672711baca72988b34c6964bc4bcce499c45fa26d3354c84da2497244489ec2c4c64cacc224b38da7d6e9d)
(k 8 14 0xfecb13eb718259c6d4d0b7af9319acbc5b88d29280cd65e92a362c457a668f8af8da5e9932e64939494c498c044064e9a872c10fecb978c10e63783071285965b860cbd1b0e51a13c6309b609967722d6216b9290113f98a035997a364b0fe932dc259265b8af8d8af2de5e650a66596e8da5e394cdb42989adadd216698a1459a62998d8b5236a8a34988fe46a3699cd43ad3fafa8f276582154e18d06b112250a7c244b132942b324e8994dc3893bad4d2cee211a9d2d4fe815b8eb534509272459ae91264b9221fd16127afd342d4ff3f40b2c14d3da056a494a39234d4eadeaabf))))
(br 99
(k 8 12 0x892e43a4b97ec4d09042bf53a1ec8b58821e4614f4b14e4dd6e5efd46c644bc26e5eb75299a27f252de26f116e27e89304cd748af8d86084c91960cd54a66cbe0247e120b7a5c7c406972f052966b7a5852c4e732d097ba51613c43a7d368dc8dfaa10a54d8d75351a0a53ca6c8d728a528472a3424e5f190853c91a236979e4a152a6d823c452a848d112668a152a6d320854e94e4dbd42bb254c9f443936b90f61f4b98da0c29dea4c4fa305728d0939792f214d6166674bd164d84d663498da85fb0f)
(br 89
(br 128
(k 6 10 0x75236f50eacd2b24c8998dad45ac84998a19794b2a652c97afccd2f296adc9dfa1fcb6a645b47b0aa894cc956a1ecb716a3a49955cbd4b35)
(k 8 15 0x5244e893588999a850a8a4cd7e92bf0b7af83d96f5f91a4e8fa5e56c72885ad9c460c943d47129d252cac49796e50a942d89f0fe4fcb5562dd2e819f8b72d71f4bca9a5e4b63e81a4c649a84d98b492bf357a8589e5ca246671367b1af1b24a628a131492a6deb2f4c8971424e8ff350f626b4b97c64409329b13252c0e244a1c7f9ac6c4ca332f3c87f5592ee5608918872aca77f053c8d53d39ec9fa924d53f4cd53558a8a93251271914e4e8e5526db3124a4c4526ff25acaaca4a86972f0a5d652f48e629297e0c1af97f259a8979435fa4c6dfb0f172206325b82d7374cb14a5748529331c6a691cfcb5896d2e931f7e85bd2d330bfa5a6687d1c4d88bb597fa58b1294815598154533230a8a7b4bb595191d24919020e2b56086558cd64b09))
(br 79
(k 7 11 0x67141bf96f2309b5b8a71f4bd1b04c54e9d12e26cceb9295fa28255b15330f142628a57a9ca23e62dac988ff1b14f2f4c8b7282e98485aa644ccbca2ba6020817a853c8e029d2624ba842c942a57ecd41d5ea7293726f1b4ca1213a714bc992d60321)
(br 114
(br 135
(k 8 14 0x15f4cc9ea62b893155d2c44941112b54d91ac10a7b389b8fa9ea0a9252572283236292d28e99b044ceba304a5a5cfe3228e35ade5ee9a1eaabc99ec1f4a7226b9528a5a5e8ecb98bf44cc8c9834b0974c6977b3185f94f4b16216349be8a8a063285098b2ebe13662b2e96544b5d0646979f9230f69932d172527a15645dac9f9174b6b89962843849a9e7e32d174b48e632f14a19c4f22c4c9cede29c9993c6322d0a2636725e6ba2e971b)
(k 8 13 0xf6bf3158afc2acc1488710e6914e8c124660aac4fcafad855cfcaf9193f8fa5d024c4558ab5fc8c91a5c559363eb051a29c9b2522892659122244b2208cb289234bd26e9093609024be62b908b1eebe20e527d52c64918af27ea2996a58c8c148ca78fe11ac12255eab1214666a5a5239b8a72e4b196a5ed652d3f4b5234a49f8c1578a2b054b19bf931091a58628c5add45314bcb49faa298c8c2975f51e66294a72f2ab9fc65fa0b13a45c93152b2e5a0eb3f8ca5c4b69e2241dd12cb579232fe6596d4b9faac58996bf9c84c93165ad42ac3dd7cee1625a9ed162bf49157519fc8c2bd8251c32ebe55cfd03199281175f98afe3713))
(k 5 8 0x3a49915646d1a588ab4ecd48dd444065e3c636b50ab748cb8782fe6691cde12c5))))))
(br 128
(k 8 13 0x51d3e6884ecd52126a995bcbcaf9d2a1a5e16a4ec9411e9d928cd2765eb35fc9c908b58685ac34d1b58d11369f9d8d1434a4a428b31e8e18f431a2908bb638b35fade6e13e95a1a436be8d256fd0b34856d4d9fad72da5250daf9fac70d13d51a27c5faccf14e8a13c459a56795290d5aade5e1d27e932a522a66afc4789918ccd578995fad41e4cd2dc4cafebf2b050acd3a132bf5ac345b94a335e2d11453a99a265710c13c99b4952b1e4f1b2369b85fc6d331825da364cca55bb443c5194dd2350b1e5f13)
(br 126
(br 143
(br 135
(k 7 13 0x9f528173313d52ea5196af8984eabd7e07ba8bd449d2eb958b942ac87a3a4e247474f94b13f4e557136b83a935468a1b0499a5a1c394c5b389c9eccba3c4c9fa125d95ecd09e394753dac52ed11ae35c52a4f4323e96b303f26c12eb9589eed607b5ca4ab1335135d826d3226dae608a76b272a4d0c2eaa6a3a3e96c7)
(k 8 13 0x212a14c4b14d4b3029e5d5896e97729674b13f5782de7eaf688a5cc4972859912e50ba58e31c9fce62a1333f51c6889fb2ecea3abc9985fa5caf9fadca18b94967617292ac4cd9fb1e1323068d2468d551a6294a35c306ce6b96ed10b8d2cbb5087521d2ec789cb415f3f9182bc7f3ea5ab735d4a2dcbf3345bd2d334b841a9452d2d2f13e2949d4693f17296d2d2eb70cb52a5eaf11abf728b907f468b14badc4b89d65a92af68858a5c7104096f4b4b95e93d245bae56609d40d2cb111a25e3b50d244685ba5c60a5e5ba36962ed62b916e3d88d275022748558a0d8f19))
(br 135
(br 99
(k 8 14 0x11b52c4bca6d45395cd0c6094b43a5f4912fa489b2ed4e4d452cbcb5976b15c8bb08529542cd8d821cb13dae466962a79192f17297a945c6df230c1266d6918b99a8b914eb107e545c4d7116991164db06d629d1f7b25f47a5cc44d8a54c57626cbba985ca5e9325eb2e3c29d1f47a5c642e66a2e43dac6a611f4b2971914e52cf32f0539e6962c52ec1af8979b44ba74cd0f1979627d4c8b114ab994c949caa646c9b9784dbd4d125e29f6b4bdea4ea847a9a22ed43833a82eb052322b4f177530c15898c9b438e50a57911b311ae2c4fad125e5788543a853313)
(br 89
(k 7 11 0x2369901fc7ba196ebe4cd4b97aac54e925c8a1aa749042d0d62b94b83047f48c536c72f98c6ca193191a5eab53d9c0b65583f96c2e43d2e862fd4ba9845686a9aac1750a5958345516274e74b16798c6e5ed71620a797e3e9628699d2e4b27)
(k 8 13 0x12513197bd4538a55c89726252a9deb670ab9f8995054398d1c6294f50ca5a874104cb066a97d25ea28e6b9132fcb14bcfca0c8c3a8a73eb064a51ca50a735d4a44cbf4bcfc116a529c55a2643a5e96c18c8c12bc3d53a8d1ae538a725d822ac5392e7d898a797a9449431a9dea29c1e6ce55a5d72b198b949fa2aa3855cfd156b9234554e135afa8f3f45404e29dc4c12aecec2c8d2e25e999d42c52e6b846b94c55583ed1ceb3f8c8751564ba74286e529f53a3c8c206864c985a38558ea9d265af3f928af28472a743a87572ac46b98a9914e3a825c594e84d4ca9c6b9d44b9966a194a714eb172a3662d1)))
(k 8 12 0x176d19884ca9cb963cbd2735c59a5e21ce94bdae53d274fd2f63831e6b3191a84689664acb70cda096ed19394b052d2dd243cd44ee96b303aa4a794eb45aef122a075aa98b314565e2632f9a88d0a748e623a52593ac5ca2653f05897e625bc85336ce275af2f1491624cc96be91c9d66bf11ba397921cc55b9314bd3f12e99a5e28e979fc649fcb446e5e04ecd5568b132979fb45ae2629c87acb5232722c4a578e0cea51d234c91b16c5b91e8d847bc44b51ea1a592ef51234292e9d9dcfc5da32788ada6c46942bb2573f91cbd8f13)))
(br 122
(br 137
(k 7 11 0x306370f29623246d1ea70a8cfe8e978784fe8e8f5fb94748c115f539831b879230a4d7d4e29d7e3c56f3f97c3487825e6a234978ca84b174892a944d4ea24a8dd2c979dcfc52c551e14aa11fc4ed4a9b1624be77196091b23f6b4bd3b4a48f93b9f91b9788fa6d3b4bcb43a492cee7e97bc405dd6e5b3b9fc656ec7)
(br 135
(br 76
(k 7 11 0x97a6e65cd435e5e8db142348ae54aba491554e6e65d0c608c1c18f1328a11acf62749b538eb1af831ae6593148e5e650bf2c66a7b45c349e8a7978a722d6212ecb14f1b08d9aa932f908c10a198d2f25a0b9419541a4897236d7928afc6d4e2934725d8a12f9299d36b31379f9d61668726337c18bf26c4dc968225f378a83c4739aa754e9f)
(k 8 13 0xd727431c8197a946b8e235d3617719639192ad66b10b15398e31429d1abf0e546ac45f9623fa68a6cbc5888b26d4ac727cc618e4f14290db42358e6b9ecea166a11728117250a3429d1ab1438d714b31dc45fd34a6a96a7a1c5094d27e93c3d1c3169a51cbe21cd73889890f3553cbc14287b88c70af46a9e5e3fd7d1f1b12f10a79af84b9746b1e4c609d1fc46a72863ca5d561191e572851f49d43855a36791ae53cbc4d65e04b91d36633cb1d4a3944b9fc638fe439314e65e50d372e6433512f59c64ea0b5869ca8f09d2c84ea3c40a9ce3352a245897d2d8e25d67190a722e965d840a74a54ba6d62c10a726e12f4355c846b12e156814e8815cafdca2fc97055a74b140a9e1a4844b912ab1562354e9d07f9b92eb92953ecb))
(k 7 12 0x48c4e932bf0bb5884e976b1789235a8b6a6a995fcfc2d51a2fca3a76f148d6e62d3dae10e62962b70a75ba8410ab10f64fa756ef116eb514e14f5f46853dbc556925399c2cd3a7f5b8a5d258abf97c6c103199c84db04e9999334e46096f1948c2bcb78c93391dfce23a416e818cce5071f)))
(br 120
(br 135
(k 8 14 0x24e43562cd16649e1ab514d639664d6d293a9444c9a96b3d50813aa79aa7c2259ac79884c66acd295a2038cfcaa4294b2ad3aa744e1a25e38cd47f25e58c9c4bd8e4f8e21419aa4eeb48d3168b3417e7159838b5c59c9e1ab502ecbd122469b0cda1d4d2768966a592a6410ea722e1a35d6613646c352114f354f87f10e53cd458a34578af68897cd53ecd0b39b90d2cdaeb51a2a54c8cd0992359a3454aa713d4c55197b5c4d65f4747c6c5553513ece318a79f80ab354ca9c4fd32af68844943354f89715e9393f4b9170d5a84c523578154719aa654ed123244a7ca69562be4e2342ae463ad7e815387f0e2ab4bc353acb)
(k 7 12 0x29ab50b5a6a74e916a2ad3b252bc264b19f93ab71552cf5f14f3527c65ad56e2cc449669d0ee59ad44e9fc272cd1329d408cd3b89159abc56e5e598770eebf5aade4e2649f26c588875b8b1478872c5329d6bc6c2348d8b74ecfdae0b79f8b78dd7e5f13))
(k 7 12 0xc57294ae9535251871fd7f6bd5f18a5a94b6f3997118b210b17298a52e045396f6f42a2b1b26e14aa7a191914e9bd0d964dc9ea6e2948bc09cc539433167a9ba163654d3705f957514c9834792c3c4952e16a9bd0c2356262ba5255f80d19bc654a3448d62ba4628c5a3c944b84ba2d3f142d19bb2d5f1f)))))))))))))))

end OMA.W315Red97

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro r h108 hp hmid e1 e2 e3 e4 h3 h15
  exact OMA.W315Red97.closed_to 113 (by decide) [97] [106, 94, 100] (by decide)
    OMA.W315Red97.r_bits OMA.W315Red97.b_bits OMA.W315Red97.closed r h108 hp hmid
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl
      exact e4)
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3) h3 h15
