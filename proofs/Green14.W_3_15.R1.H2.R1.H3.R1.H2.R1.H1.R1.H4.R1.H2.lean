import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

-- Step Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2: hypothesis H2 of reduction Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1
-- Credit: @AlexZander-666
-- H2 := ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 113) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →     r (Fin.ofNat 217 106) = false →     r (Fin.ofNat 217 94) = false →     r (Fin.ofNat 217 100) = false →     r (Fin.ofNat 217 97) = false →     r (Fin.ofNat 217 115) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d00ec8953c16ef8abab5d24651ecd255e223f5e/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.lean
-- Generalized bridge from minimumnz; the lane checker and its soundness proof
-- are due to Michael Siebert. Source: https://github.com/lefttosolve2/open-math-agents/blob/9d00ec8953c16ef8abab5d24651ecd255e223f5e/proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.lean
-- New certificate for the branch with 108, 113, 115 red. Extend by blue at 217.

namespace OMA.W315Endpoint115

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

def rootR : Nat := 0xa1000000000000000000000000000
def rootB : Nat := 0x200000000000000000000000001e412400000000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 82
(br 142
(br 104
(br 81
(br 89
(k 7 13 0x2295f1aa04891f223e06788f434ab426ce64384da244f86b4ea069214c4497457a74ad928ec414f39e90b5ce6225af33c44da17059b874bcd0309917889a6c16921bc4260a78d342129b27c9d40840e0b43489322f20a81cce4a4d0b7449361cc6143ae415632495492b6162828f4d83ce4e8f13caf2d87d1124ec956a13b192164be4e552dc4be0685a6cdf01)
(br 92
(k 7 10 0xef1de8c8f46995a1352e7b1267f0fe4b93e8306b8898246c77c45011ea048c98e69a74778a5a064b20cfe1def327d8e525ae1741ac611e9052eaac3f9111e8ba655ba2493a3225a3293f2048923c2c8591b849e2ef6380de498287e9720a895b8638978ba7f053bda67d)
(br 91
(k 8 14 0x1ac27cd2489043599427cd62b964264d6264d2328ef489342c83b4c93e5d1d22acf3349222ca344087f4c89924e4d489dc3d87f1dcd22c94d14cef359394956a42c7f0ef229ac7b32821dc43994c2cbbd061fc770ef3d9940fef14b4d2328e683268771de7b1fc359945793e3fa0cba0c2a6b125d212e916d3a5e71146a240de55035024481bc464ee822662a811ec89269113a51a9b08ac0d01a6889c6d3b23644732652020cb6388db484ba5e6089a0a3220e9a490b2449744249fbd8ee20e7ee98283f8f480c15327d)
(k 8 14 0x11905121e12ef1def113f85a3305035995de0a2ef4051e1f259404fa088cc4ef4690e6f1de3bcc23486b489ec3484fa2c8f1ecc2359f55ac70154886f2266b46869be479a6e4d2063e4819d3754540a34d191dc4c9387f5798f013e8f92062ae168bc051e28220632551270bde629a516b9fcee1bc9fbe41a4fe47b5c478feab20eaf41b0426d158183b8ed13828590fac113b2580897c043492c404fe494d68f077c9cb26b9dd5611722eef414fe379f477a3da60ef1ea04778b26b84b4e82addf254e47a8914d2890b829f55eb5))))
(br 116
(k 8 13 0x4492d0f49c43e3285a4eff2ff0704bc14ff0fe2748b798975260b0f455564442255f2890f2743c25a230711e454819ec155ec513925e1e43d4e4fd192bc538d4772360e1dc4de4eaf07f3b84f25d1aab7fb0427d2b699821f411a3b85bc5092162849f8ec7d0d709445e678c9cfe4ad0710b788d47fc453d49d5e4249592b0cd8c84a0e26cab0193349c41a4b453c4334d084bcc7b48e7e5796d2eb71271ce1e43c4f8d5276991913c4dbc50734c734e8f143c52cad25a23075782ec1cf31e2350a284a2a9984d94559879dc4e5e73d44516b3)
(br 130
(br 76
(k 6 8 0x1f43eadc39acc6687581a363b204495161ae8b245665393307f18cfc20cfe63c6d6e7703d6290f4bcf36c5661348a9f4799b43f9756f3d)
(br 71
(k 7 13 0x832024065e42e36838a19e6b746c5aa3477ba9741d47d2346a29d011e20963c81e848fd641aa7a3bd04ba52d337988d83897cf47742e374d10346481adcc51fcba21d4d668859ac2cd2244859d74ca789742db346a287032bd092134b46cc207fa1adc45accc72821cd36cf85d013b8b3232a8afa4654930887105026d1a67b25)
(k 8 13 0x2374d49429d6a629666f1a71f1721245c892390da2d47229cb30491b2372b4cc99e6c5acbee2210912249a4cc6b59a68a8dfc599dcb92137d16646c7a66d664a080cfe17591675113d314b3458e62cd8f4d11b85a3262c94baf31370d77f3084f9127d5c9510af44985405235907f246868dd042bd122cc3fa9d0148a0e09139cde36123514f65f892e8a09d46111222466359340e4b28d0c213661a29727d0fa20c720fa1a9ac4bae43ecf68249142488a1244509220963f1214925a026108d8f4fe8920c3f9013c46a91ac8890f11aa46825da684d8f4bf8ee9122446d024492e47cb3c288d8f489ac8ec81919be881881d8c251ba4a5f434064ab7)))
(br 67
(k 8 15 0x7f09363ae443d16b329c2ce1e2cd8e40e0e07f818d358cc74b8e6b931418516b3889ec8086d1fe5a848506228b063a2c77abc62249f4668195f32f13703639b48d2c81f5164bb1cb324e9eabd420dec716655c9c22d8e8d48ab433466bbd5e1df2515b3bcda48ab58e1366d156912bd668f02911545c452763885b1d5e5392f1cc32a4485abc85881ab6229ea2d669907d4583dc444243d97d1f03097c4d3750a5a25d1af902e9f4fe1ccab016388793c7b21f091438888b4565e89bfc14942f90ff010da4951e5081f259279a66d244aa2024311f0946c0d5621e550da424731be06d30a1699fd4e1171149c1f54296be459cda3ec055ec1)
(br 137
(k 8 13 0x13a3149da7ce43793663945b989bafcbd250d39c846cf52597ccc5b9325fc77509595fc775a8f346c6c2acba31d320c246b1c26cfe4bae55a2f2859ac42e72236f979933594b56ef1272989392722dc9779bf8b7304ee081a85333946e7b150af838c12662e499bc9ac5b9f4d797c043a84f28f8d26d4b558c718f414c91925e2bcb73ad7c5b87ba0a642deba404f99aa968faae6657cafd063630485aac57e96a7bce5b11)
(br 102
(k 6 10 0x20622c92c0cff88aac29cf33d853c6d0f24a2254f094551eb50f31329b3f8495e284dfd3d444f624a2576326eff0b44516c7050cca758481fd3418516757f9e21d4ff3c51e216f144532af)
(k 8 14 0x7d5bd351b0ad9ca370326611b4b2da8cccd1b7985598f332972b46e071116a46d6e88863b05112b6062b4a6addfe3048dd353f60c4b9ede70917f1e93908a8350811d571150d1af917226d66212f32656e0f434aa2c0c6425d6e8d0bab5d884fe4b034244ad6e8ccceea3cda52464cd734d275830114e59975838a7496067f837adcc724b0f3e5e24d49ec0cf90b6d2cee9ecc62a3bc8c9d422c8d60a06ab2662208e47aac5b8dea593b52cb63fc0c609668b05125a9e93b1e024ac81de53d0c781a4e27b454d49a40c81a353d49cbf4924eef0b581a0f251314664a5cbc47ca621333177c547fa0640e4a3fd722addf111825b8c12ce06136b34589b638a5c1d2357c04d72f)))))))
(br 99
(br 92
(k 8 13 0x5187cc4aaa62f1028bf6e240c04102b782a0221caed36224e505404fb4121e2060a0f62b5de8cdc60244c4ade67bc4411cb779a9b011012c9030537903079778755bc0480885408630530ccc799824d4504826d0c5e28288125787256f712679a473f30602404188932dcc53ca36f32830529887bc50110b4648e27b015656e62bcc262517ecec51a0278c14de0a33110305103013c4fb251ee2266d568d3518f728cc12ed0b143369827f808a091f85a32a382c5c8f976aea0613f0323277c7eea26d3b7b8808e42c75fa1d04c2a9b1118288a067a1428dd060b09)
(br 86
(br 128
(k 8 14 0x4f42156e4d9faf744c1e601c389e871822be792629ea64c1b682cde72b45c9e2d34b1371312593cf70a52cf71419591c2b0f245c9e349fc97a7e9bb89b4496b2baaa212299d288515492cf551b4893aec59c0c222a26d1275d89981956fa1e436cf493a677d5087f20699dd5814544ceeaa8a2a370da2a9acca143b29f53396be4979091b4458c4f222d0943845cbc3dd165121ebe27b3329725142c126743798bb216974ce2f3520624f177991797a9a49d092b2a5bf54dbb90960927147092668749)
(br 164
(k 7 10 0x1463049ec5c9987bcc8bc0c668a34894254491305e63348dcf52581c2421ca30316694661a08616641da8c8d9894306f5ecf250d9a22e5e3b5084710e4ac769ba2d092829dc9582fd072b689e9ed6d60a6245c8b9e445a352d4888ab049245d092131522f711df8112f9391a914c4caf9)
(br 146
(k 7 13 0x424fd262030cc533915e5e22836988a1249d850f388cad3f45f326d2623287d0c299685e21bd5188a122d331544258fd073694e4c2f12624c6de10497de4b6cc4a23352fa1c450936898945091ee10bc4d15e6a6c44b35d26233251b4a8284845944652aaf388cd430465aa9311174453120923910fb693c8792658509b899f54345de2f9)
(k 8 11 0x311164e54288be41f288d0dde0cb113f4f99bde41ef1f2f83da1ccd07ba1a471f4adde42ca6a824cc4416489518a1668f37bc266e0f9a7a2c990f9a791291cbc4cdf31b0f325d16224414cc4627550892be87a59117b8793dc3e5ee3e50e8d5a4788877c936b611b0b26b1145d1522242c8fa1e9642d116691b7b97c7c8f988a2a4d9b8f32a236bc446d1af915d4c9e64b4caccc4627311398184393303132a7bce2213750af24dcb3852224dd4335848790f24cc443c91ac11ee2e9159b89aa2c9b89a85f33d))))
(br 89
(br 128
(k 8 13 0x24a939540ba47478d6ef11e3dadc0bc612664a8b96c49505238a3778394d94442b0a42d2228d052750222c369844164a8ba04b618422d4639a4681378fd0fd0bb45ce8d53d2a2d681ecbf3f2bf0a369f3253c96423c2ba8c35cbc8e22f35204aa4d92522f1907e579549b2d8af174873783f70a1d0d4233272bde68bc94f2891367e8790797e9646db88992750520bad5c4505fa5b16e6f408ef7c9f42db2f4c86f45d097992f26d6ea1)
(k 8 14 0x2dc47a5e82c94444f2308ec7e8ee88a7a8297c1448751a7aef11553d174942051692bf47788192c44f62456e1ee2ea2c6f15e56dee2e9851e4448895d3e722411f244453790f34547bdc48a206797ccc4828829349d408817cd2532c50ef8c83ddfb1908182c968214520b7914a33257886124a36bc43b94612c7728cf205f3b8b35d5c4c2fd24a8bbe6627d1112223b9b888cbdde0f45190b3e8bb7e8fd264b714cdc445365b9344450e4443e9e48899546ef98879853370f385865baa5eef8c8ef1d4911e60f44dc0c5343d643f55b2987981d2c84845246170ee3245e06f707d989177c89ad7e232f92a2498882d245da1f2f4c877a1c7722e9ea325d087378ee99798979dd6ea1))
(br 93
(k 8 12 0x424b72462dccb0116e21d327d04950248c145d1e56e21c45ade4968622e5a771f4f621c79414409f532c51252dde6428c5045358ee7b10218a641acbb4b438fd1029917485669271fc8b0533f9ec3fa1426d0e992de5e5248193401bbc4249a4cddf1910e4445d1f4f22dc940fc4f9793f0151a249793d4f92e07979cf4406664de13054bd6e1cc9707f2a9378dc5c7d26e455e68da2d0a0a611d166f1cc1b4419e8fd22d09668533c9fd32a1)
(br 87
(k 8 11 0x43be445bf4b7093bf42cbe5825b9f450e4a3e8614590b0ea6b5b91b22c4585b7987e472365327613e47154a22dc553a9ad462635519a0ba47499463d08b239d5328902f12e561274cbccb78589f122c13583b44cef2263587d438f2c126516a12021cde682a121cc406d69d9ac4ee329ea0309276ad8816284996d0b448590d64d1b603253090b12689285320370b10280880a4c798fc511e83f1a4b25b3e82d8b2f31d43cd4d0c8b68592d168f)
(k 8 14 0x1dc2827d829ec0ef13cde814e92e6b13b0f73096c24a91184a6c7e0b0b3981f50130903053d840b141648195a170135a3c58d379589bc147985880ccc4b9f482c24d6a101dc2ce613f3b111998ef14e4a84bcc519d4d63da248283a8f46da08f6277411317ea02751429288fa0c14fa405051463aa0b4145612204a48bc1885b2070b48d02369d5329b06b369f245c6d12e610f6518d6439bc89a2cb21fb19206555f217dfb250da7cc04fa0f94b9266f1841d5fa454b5a574f4cde68b1117988ba487ca2cf72688b2f825dfb5f5364a7707b97d257e83c92c21e4a1e72241171aa8f2597c9f492a2621dfa7b93b1d5f28f62843c2c4b1e6405134b901479ac4bcde3f90906d1d4f3378a29d4fe3b9b91722f4512d0b1ae0245e26931138a88992c910599b88f89df48dd15f225e3b7e88a92c9125f7d1fb4580a2d42c1))))))
(br 89
(br 98
(k 8 13 0x1660a2335d0de4cd25fa0f745976fd30d044ea2a116288949d749322da53e928197cb93bdfa0aa0f72526c142653a0ebf6a209d9296f050e6524aa1cd3ae920a2bcea4f90fa4a5677bf682811ee1e4af7e8893e53503e9e8ee79208f31164be9234c8afd099df4f2aabe4c33113221d2d3088f1cc569855e266655052d0819692d99932250872f8999b90f77a4a61458991332f1f29abdc5d3a53b111ee1e4451643c85b9660a74d247ea7e811864a10ead0f23b9ec1de0a3aa3d162b447c1429916e98b82f9e4438872dee24503b8bcf22a88722d247783a0be774e882d24e926a053291)
(br 93
(k 8 14 0x15140c9ea4af91339787c8e72f3795f010a310e099a86922883ba50536874cd42264a810f66d2ac643e888dad079e843c465e41df278a0a4fc9fc1cf174b4c1b481428d33792f17c4cd13257c893a643d9461eca71e8ba350f63a64e5c946650e9a18b7d4541408c32510e74817a1e4e51ab69222c5d15a9c8adac8ad97a1c81a8ce99a8af296e941656fd13e1ec37a2c9f3c85522ca79796f1024c9bd46ef03a6f67cbcca39f32f3797b277033e50e1e64062a749dc3ca6a7ca1d0a0793a5166f10f3ca1d5a0f38f9dc8f8791f43e4e47d9f8f3096872027d939bd469b)
(k 7 14 0x2744150a438b72dc0c9f86b1ed6e10243c95337ea8c4e4f9989075088f14e9a8465494ea047607624666811eeb2a1ba44288f48ab4398f6a106d42a764c8ea829f56e22229d420fa6f51a1451a6c7e8ba174f64bd1141c8785e8ccd44465eef1e283c5d0a45d2f136ef51a1d72d3)))
(br 79
(br 93
(k 8 14 0x1725d146610c21bd124885d0ed24509e68b8a0a84e9249726d0b965c2209aa12e6e2504448890e828a84da112e69210549102b90ec1b47b5098acd0ee44a8c4266ae9b18647485198474a9c74946762e474c8d077989dc0c9dcae0a4248527af38b8b926c8d244829013a62a1f4be6d12e2851a0452349a6828ebe5145c5b4e98fa2ef30b93160a47de68b9ec5d67a2854917cb9828a1a859a519d33bb18bc81a021ec44947434b6c628c80cac62c0e9a13b9aba48c93b5ca8ca21e4cd28c2e4e6579362231b47ef2b1cd5e63cc790f350b3446512a38b9142159a06e895187ec6c7ecec7e9d414309446368fbce6a1d31b20ab79588099af309d9fc7744a8e2f371361eca35c85d4498a0c246a25f210a519f46b818234c52ebcc3f88d18512a32162e87)
(k 8 14 0x12b2568d8a1399473b10b748f795a06751d30526246d42b50765381e70b3fd4629a2474a84508a1445fa85ab44c5465555a50bbc28428516e92e808a2d3356cad5ecd07b4e92b4d41ec869ac0cfe52c1fc86a5a672b15b034b80116e5924a5acd446cff1751ae440cf61428b25d5a2066f06f39a4420e4a7f07bcacf98287e975b8e96980c211195a0e663b0c250a2cbaf30813e8f7415061bca1184d6b70a25086b30ab55ec5))
(br 119
(br 98
(k 7 9 0x1594590257b343b9253f96e55cbc3f69e53d814ca2e5351b3f682292771562dcee9998c541fa61176309de621165d96f2f117135084cd4502f915646ca0d454522a8da1e7a24aab2de5e156b4a8b0346e2711)
(k 8 13 0x1564b1d47b226ad28c15aa7426227e9641119ec24fd42a0498853cbd425cad44483ce6aa48612c88f40a2422e8278ab4479061e63b13251458d6a157b341f53212ef35c8b923e1e63305cda3bd8c215723e9140db113e9118facf373c81ec997e885839510f74922b3179a849a935b49352147b3b902892aa496d29e949454f136ab59a136b704d508faa716a2e9fc2dd8f22a6e14363142454dcf266a04798be359360f6a11f54e206ff07d2ed8c9b3fa2c5091658d122be8b837cd92c448e64fc7e37bcc93aad0a49cf65b9de5e06f3ea6c229372791f23e35cdc453fa241f64e428799cc799563dc9d1206cf34d9dd46bb))
(br 124
(br 98
(k 7 11 0x2722acc3310fa2d29eab41655e7d3c897d7c30d251ac10fa644ca2ac55ccd1b1115aae8617024bd745691fc28ab1ecd3b7ccc764996311e3086eab34e2ea109ebcd055b8f70f74ca4a7f274a4a5c7b92f0f65f13c8f998f74ba2d5612fadccc60c5c3050f255d9dc0f317468b21550527444a92fd236a21568d8892726452476fd23446e054281)
(k 8 12 0x20556a12621d542b51ae2dcfd2da7ee44824e4b73f4b2164519f42acee45a3ca78083faacaf2a2495fa1e424d250146a2d5a4f4aaac6450931d8d6213554d557370b7116c64f44f72280d25819b8443f9322dcfd53852c30d8dee7f559dc2ad1a1572f41da67e88710ea72ac2227ad34d4fda2a2d42c110e26536132b72344ca6c833285b21c3c86b2872b888d793cbc16c4da1cf2aacf41ac8a1e44b1323cc44135223ca344c4f33d43a2d5a13292c045193380a4a4cd252287b28d0e7706b97a2d1227a4104ccf52f3c93d828429e502174609e52f3b882c24699b481bc8bc80856de422cba35c0555979913225271e6b10a176c6799e91542bb))
(br 129
(br 69
(k 7 11 0x50b4c6b8a315821d42ab46a1623c2ca9c8994e1e556ad27a539567ea12a169b04899115685f0f23d9327725c12a2e8f55936c525e105c8c941bd9a1326f1dc3b4919a414924bde26d0de1b4978469219a6885264929ac265ae4458a50a32cd07d80a9292cbc8a0fa1fccc26d5a26cfa35cbd0ebb)
(br 64
(k 7 11 0x3dc4542d42b728653cb51364d808a3202d712584a366b4484d89943c944d90944c65013e84c899c791420cee198f266d8d42bb0f78cb04888fe29d6e222aa9646b2850a4144da8c21cd61ad42855d9050875da143fadc7f8fea36b8a72dc8d10e9f9ff090e6fd60ae44956e13b514c8399e45464a95c14cd7e8fd27b398a8aa8ca991573349622c5)
(k 8 15 0x1ecb708f5694228450dbc764bd05a18f753499414fa15697156348823c4c250a14979ec3a956b75c8a4a12a15ab4c1ee02127116987905d3c9432f7e8612b47e9a6a71fa1ec56a1d0b088928f5584c9f56ec13343f92e4444bcd49b3c85b1051507fa1a37114384db5c6b14e3fa851966829d0f3526c2e4fe6b1393f96ea116a9c88721860a149b24a4351eba7d9787d021adc859ea32a182aec3fd3f51880c644794d2654e55bf45096a8d1561564f898f251add826689ec943a87f4da65170f21660ab735d8a1275589650ede7f12751a7a06d5bc14cd24ea3a6882adcc1b1cfc33505a6842d0d2743c3c4385ca14c110a43dac962348555853d8c4fe03273dcbd7677)))
(k 7 12 0x4c4a134c8d90f0fea10fea728de626b1511b3380b046088ac3cf741556c5149143093c5e60c55a69236a64858285527e4bcde1fa34439fe02bb07b20e835c89721c7f0875c982d751822cf7505d20a6e923e13a660ac50fe424f7405d279ae441972425eec1558215a6b90fa3cc8cbdc8f74b054e119849e2f3172284d3315328384f6e2b942c144be4e11299214fe143b146c057681))))))))
(br 130
(br 102
(k 8 13 0x54a6c2458e8f1ec4c88fa645d28cee478f3494a735c3b88d6ba8c27c7b91e321451a85588a3092d24c22ca6c4951eab1368391ea75a88da7c8126423836a0d522562f1065b3fa3d5ed109b29dae13211ea6c952f3f952d157879136426870345c48c6576892561dd8e689520c31308345889bcc7563887c9495a4a8da0da2af079a0d256887b9fc54abcc21fc7996d16ab478282fd9f9ee20e06ab25e21c6b269032f906bb3d87726c8883ac5d034087f2668b25da2ab292113174098ebb4cb144dcaf639a213e8314e2f15e8747895aecb53d93504daee37551066b84cd3f1b41d7655c650a22c97c0c13437cdd76c712fa0b4532a1)
(br 99
(br 157
(k 8 16 0x12d40d6e971135b8810e6b12ce4a8f051ae4a18981cd5e58a3cb3282c52e64a0aec268b1f0d10fb5b1e87d4ac952da384b64a8f24afd22a2c67247e82b7959d48c85049bc24a0c0e324247f5163f4d5b807bb1cf6127dc7ca392b7da83197e82bd2a35a8c3f4de8f0fa2b640c95e1eae9bdfd6f859ee8fade4a2969cadc1ad6e9b11e1f4af4e4d643a8c525523c8de7b8da7c46d2524a2392d32acda205fa686f9693a8f2658a12d92a3d2a166b750a441fa548fa9f8ca2a5245f212fd34e264e72f27f258f925166a38b91f2ceb189b438a39ba7d398daec2bc9cd7d3785897cf45dcfe4ac96362924af22a13c62a23c8aa12969cc478579f48fbc8b9aaa8e2611e97868b1258d24776f048c2515a69257e94499aa4456a6959f632f3)
(br 137
(k 7 11 0x7d10f79a84a30478c8f185a3c4b8adcbd1f518f321f772375b42ae446d1e46d0a47c3ea3d461a35d09d0f6033d4caa4345320c32522c234e6951f5014788b2731b7c8285e65197469a662aaf26e096c96ae8f47e162e54611e1f6727513a85c04f33583ece497c0536b7)
(k 8 14 0x1ee4afd0fb9681bd3b2bbb87dcb425c857d9e72ba6c449690a51c5c429fa929412233343e9a13eb79fc7c99a5e202f342e2a3ed2b4dc9bc2e321413e8d69523ca18d84e51116f2b42d374fa7f1910a7ea7e15d33a6c7c4f911285f62dca3a08a4a1c46d8c9fdde671b047e9a7b888999f497acc4fbed1f51c5d73450a3d244fa7ea3cf6361771b236f38c879c3cfb9691b4b457d910f6b9889a65bcf519998b7222599629527e4ce224b5465bae63e46cbb1363cda205e27aec8dabd2a222fd26d72a30bb206922ed42991198581f62a5da7e36b79b87d2749126685a36f326647d372164fae96f4d423f8bb5d749bddcc3be4e642d2f47096a3c7b688fa2cc57a3c5d2652b0f26e1f473c5aee4daee4b09)))
(br 93
(br 132
(k 7 13 0x4294733232ff1111767a50d3d4949ed35697e829c979b1433b46c6c21e4b0f2661597ea5a9aa7f2587806bf53f8facc8d824414d027b7e9329527aa18fbe4534277374cd6e9f8c88cd353d13ba693b9ecde362a37f137bf9112ecf47d92c0c469459e856cf22650f4acf62317)
(br 157
(k 8 11 0x96be42a5fe819013e503979014f65a2365715166818a8c0ef20fd2e65703a084f88113eb13ec0e4a0f3033ce671924aa58fa46951495fa5acb527f418a8f94fc2a8b769d543f5755353e3f5676399c7c7c853a1c9b8b0cdd4e21e6692cd53e24a9b96baf9fc439419ba7c5aa6f2f8189f40c4189e8180e7f1b0316c32d0473f4f89fd865e29b338f93d1e51527b1b4284faa483a342566e2a4faa19ae8f9fd464f44ac944ab148faa43686d429158f9fd3317)
(br 127
(k 7 9 0x59e0315464266a33a6a625a80cccf647cb510a3da2c51bed533507d2e88fbf5322232d1f4f614d80a5a7b4f88f88b3da5e7f27c8cadd532b062ccc9c88b99cf62a00345d34458f3119585ba8245cdc5b8a222cfa54cae3303)
(br 107
(br 162
(k 5 10 0x4ad1b22ef91011bcb2429322d539819177ca2c83a2e8facc96a3e9588fbf48d34f2295)
(k 8 16 0x1532dc9e9173e64a1e656991354ae1e8fa7e7b20e2848b7c895c3d6641c45cdab3202f9c891c9b83a4628b1b606282d35989abc429c39c4933491325092341147114a8c5285017c845ec2bca83251f32d07b87a7f2b2d61334352ec250ea71fbd8b312bb0a2295202f91b7225d13745895d2445d06060de9b59ad4466068b88dc5cf99785b93341466561468d9a87d28cb796a248d84cc7df22ba5ac7d660f64667f2b46e060fc979bc28d53b585d284811b4953d9fe2f6313f8d9255249fcd462234fd4b5f246d171323d9072662e313e516265494d4f924afd11f7ca6d661ec7d2228d3f410b511f67a43dfb392ba469fa892d50247c538fa7b23e99256b79073a4998792d46e3e5793f1ac2d14248c7d77c892b2569925aa314e459eef65d0a73d9464ca252b59))
(k 7 9 0x41c9ea0f2f1fb2b2565bc644ac4422d424ac871d29f4ac6c4d4fe9f8fd2235d1fa43cd549598469642343b354f87b0fe2347d3d9d27311a7e9a65d4a8469548dc7c80cfc8d9a68fa1c46a7c0a3118d9fd52b9)))))
(br 98
(br 137
(k 7 10 0xf71141c3dae52ed313aad88b5b49d74896c94e94791f2753279aac495f24543e91a537483e89353d2a8acac236f320cb64393af947abc24b591f50226ebd93ca5841cde3699cada25647d24a6d1224bb4606b7)
(k 8 13 0x1a625ca6e91567b12eb704b93a9f3d8858f31e65f9f842d3d8ba3e1e8b10f479329755824a8b95a7cf911641d250d219b0a5d225a27ca3d5e0893db4495835c6d07689f2af1064dc0d6ed723216e9f9a827e22a493d27b4197c5434e2a7bc7d19688a4c55198191112e0a9a0a661e8c87f4b49d88aac878a62551eaf0fa4cda281ade56ff1033d81f5d29f25cb96984cd4273044a0da234468c6d19494a6e90d195a3d5e40d2d45c549ae4192547bf41a2af418eae91527e9066ba655611e7309112245e721fb78e913f9f1ba7ed304894dd241d0b47abd6649499a4a8108c91f2d8ec164b74d42e7e246064b4f795b443c64a496062c7419587314d358827f06b17a5c9168a7c48acd6f3b))
(br 105
(br 92
(k 7 12 0x10aa72d47d14628e161f4419aea32150f1712e20e0e04f6ba2441a5d6e0fa25c8b93c5996a36d75188db5d2b1ae3b21e444bb3d11b444b240a343dd2e7d42b441124e9ec97a1dae3445acb47d274ea21c439ec445ae0ae128587acc398ba3f46bbc4d13d82ea2e4952ed751a543990608f95cfa4ea0d2e07d3ace489c3d0ea9)
(br 90
(k 7 12 0x3c8c221562505132507dae86da68791267a35c9b58ba4aea9a117a8a146107da0a931511247e965262a30cb447c0dae2373d11b1f13d8492d6bc953e1362f41c83a12b32130b878459123eba423512b70a7495ae4551f9da3e56d1)
(k 8 14 0x898a94320695a5f4d3685f3e80f7434bd0a57c3c29e8592c0e7a23ea396b5c4cdd227a6d4b64b0923e5186d4f50342dd226635c4b36d3481cf52d92cec1233b5995228c9123f3b42435c6b944da9684fcecd70b816e772b35c85a7cbe8f0de3985b4889f3fa9c2673d4953e234536367fb5d679f8d78193b95a0da21ec92c2d0709f096b21fa46c2c6b289528f0b655a9c959021b53d235a21a30b47d3e54a0dd24acd729c8193b277414ce57192824ac6bd75412c6064ec9dcacf94f91159c941edae9d8a90b75b2f851b5e260e99dcad3341b44fa47c4ae6a8d15b5b6827d1063e90b2e85d42cb3b08b38892ba6cb44465e27e3e4542a6bb1335e56e912b4f95259c641070b4f91f62d662ccf95561289c9512b7)))
(br 104
(br 91
(br 150
(k 8 12 0x3e56d2046d1f4425f223f331f6b20494061659a2489a46825d0b94fd467b9078982e60f671f63609b4106a4249a8112b15f71166827d2489112246ece3ed64b3967488fb412ed84072bcd04fa4551b2027d2e8d71af1f1ad3446cf65592f25eb4c4d07ae8adc4e6a29eadc4cd795c442cd1227c5993cac8d7a49419fa8d2227c4fa8caf25c2be66a6a244f9692793b44d46911e8830591cd353329a892e8a3c251335cdb25)
(br 158
(k 7 12 0x1463f95e10697264b647c7f2be6e1bd66811339f9332a8f3848835642ddbd438d826cf695d8c84d34b37ba143de02959130c309406b24ec79c2501289137c8830ee3d405325d1134fc559989f3cd1f84897c651f7b881b5c2ea9b490e651ccc1767e4fa0e368d13e2234523eff4edee4ed1b2373347e121acf744c4dd3f1b579f47b87b40caf6b87f3dc97798af15f1b23679ccc28c947fcad066d)
(k 8 13 0x35c44d652b277412831f0ee0e8514049b15028c4ea08e5224250b1911b6b91f0c4af1e71b3de764cc28ab34784c9441e764ad474be328892b2d33b44e8225d6f1699da265121343928af58d4f119b4afe2444b1844f3b13f3ba22ff2760c2512c64a8aa2309a69b48491923f094468a232f72be824ec8087ba14e98c91b88d144dd2f8d96246d3741b691505d8aabc8cbdc40d1f9ba6709256418af136418a39fa07094ee6e446b62a489215731ba69f48890907b7fa12f78c8510a15ad2b44e3735266222732925d8d8ff7bc66da47c7b87347d2b8dcd48184fa145d8d92b7bc64424d78dc469a8d)))
(k 8 12 0x85a2c96869176861766a23d1aa30fe06136c951e46c6b3a50a0ff1b24a9bc7d469b2361766a176864d51616c5d3d91b1138da1e8b08b184ba7b468330e93691a854da9c8593d10f9ea35d224b0944de623d46ab07d5192b4781b64a8f28e16af12e46c46e6e43a322365d9a9fd4605541cfe7b1ae2e85d13c3d9648146a154e12e4cd4d889ec1767a0ff0135e5aa355ae43dcda0859d974aa4b451cfd0f27e4253b15f4d368fa392765585896d14245014790f3b5481bd46812141bd461aea31ecb44588f1ee129d9b41bc979366e43d3b809f536b3))
(k 6 11 0x56c7ba49f64fd2e236fb2d5461e27b27e9795a7c0a4ce4f14fc6d0f3fc5c10b0f2dacc27f179a83cc44e90f6b79587ea7b3f059a0a764a50cb729c51cfc4d46b1ecfe1ac78a748751a7e3703)))))))
(br 138
(br 154
(br 86
(br 150
(k 6 10 0x9bde44a8cd4bc60a56f2d12261f6b3b352f88a736107911a5d0f2751de7fd848d9130cde67c9fe65609a3491663ecb35d9133328943d8e1948d1de46a3d8301)
(br 160
(k 7 12 0x7d8d1bca0cb588b49adf3716c988a23352631e024dc6694466a4c68c06e27511bb1a72288fd3ec609eeb2224bb34602314c149880a24793044996450b446dca877b04d11446298293176689fb01b8a1c979039ea6e778c5288b3256b21b468b04b3498ef34602ab03fc04ef5d98a4be6e31cd342e0717)
(br 80
(k 8 15 0x1333447da4c74c5d010d64cc68a4d17a4849d3c899888b27ac73060226649a2f490754988d40e2f310da6098f01108d12724c607171169340473711d222c46e849edc581999a20c245cccd1b79268b840e5e66cdc9793466a0d1398840ee268ba474a27499c82bd16bb2262eb1e02510c145a1222665045a225f794e60234526f918a0657669884a1749405de7c865226809090e9f26b2025d86b2164393516279bd8e184378f21d18ef94f86f1f2bb34d6759)
(k 7 11 0x9f4c488b3440d11288538445180aec77898de4959df4f2071745b049983d19aa5ada79749171e6c245c429f65168861093c09fe8959434aca22d12512f245cb34493e7998da44f98e3149b88e44b1c638c459308c7314188b231ede5125e22d8a63c5c93888fb22e020d6189848b82ea8caf22e7f1e4c224a5420cca47c55a2f370d7a7c0cc22ad5920717404f21ac6528a2d828d))))
(br 158
(br 126
(k 6 9 0xaf504c10a911454d0576639948091ab4ba440901205765058e0a3309168d505829513e988668c33318233476a7b7853b04b34985babc8b2e2c131e02a1)
(br 102
(k 5 8 0xd105aa3e3614251aecb579924478af3151a3cc444f8af3ccbb7d8a10f33144606e9)
(br 70
(k 7 11 0x9f3a4b511126dae1144dbcca32c96140484c452a40c3cd0a6b2554232aecb09d223cb750881c5e625b54f22f313fe22c518a4085bbcd4288b1c8b901478b796f45a2ef329a458d78bc0d8a40c89a1ec70bb8198e7ca2d421e4610f36ba2c6bc5c3e54247c252ac1)
(k 8 13 0x2dc4dd1663b04e91a28c880c64b59d8e9207412d62e232c50c11488b5aa32d1559e6690e901128b456a0d228b44e98c85bde481a464c5a693d6479be54285081b0484a0717146aba08f940462bcc8f50860e25418ca543be02404b33288b0b393aec7cb4d42284939dcb3629e4748a13a56e2368525eb314d144ab41911408809450ab76890125446602889a444682288ca3a6328105d0f6e92debe2dd0145e56a15d880c646508554cb779a858e4d1317483e5af6f2a56e0fb748f350dc48bcc5414458a3fca70795b90b033bc7daa47990b172622a493d245acc5d288c05762dc988b73e54234902f310198c458e6d))))
(br 98
(k 7 12 0x23249babcc78ba478878cbc3c676e9448aca852a4bc87bc51136d3489aba2c35d536deac9130ed59379131e75d18e57ae22510360d642da17e9f6b79a4d1624ce91edf63a4bb26225f31819dec18ba349ca62889110972bcbb7da065374879a22ab2a4f62350f40cff47b347d866cae222c2788cd88bcd1e4cd6e3bcff2167fa35832d)
(br 74
(k 7 11 0xa11fa4ace6b2a3c77a8c508536026b51840a32f31fb0143d1e0ba51bec4b60287a3d52c7084bce323f602b31278093b3346d2025d748e908d2ea22749fb01464f6046c5ca701156446128ba04f151aec3a408c06b20e6321a28cbbc69a3e525ae052d747cc2464b25d9684acf950a834911653c05fa17687113809d2f32335d0f22b8f34592d1e719404c33311979a03090bb809068fc5d1ac1)
(k 8 15 0x3a4465463fe5e74b44809791051309cadd125d68cb42dc809d34d509b468931345123a4f350b343a4892154231c52464a16882ddd2148e9aea84da304bb1825dde463976291768b8bb5396a894682d56174a8450a24205f67fb459a1d044bc60250901639a6202849aebaa96a34bce96890108b5dba4870b52edd35d369613c42de5e16a89222815191363c045b859c04d727281202779e28951b465a3a4b51119882a4ba88a249b8085d50aec7891198835bcd42c7469311393bd46d11614c5e6a126240d7610654bed5ee96693474a224e4276f92ede54931279854842a33ce72346221ae5d60c04624ba4e6ce54e264fe5f19968baaec2845dbaa22c722e4051e0e6c72323a6fa12431b6a2d42c14687916f24e5e146bb2dd13310874595e29c8b29eef60857a2cfb63c04598a9305167dba5fa65)))))
(br 160
(br 102
(k 6 10 0xaf1175d93e56c24222ab2228dabda224425532bb1a24b52aad63856b1c2658abb8bbec4e52f689deff04cbbd175d844c952f5ac0c57856abcbb778958190f0a357949acab4a92ed8efd)
(br 158
(br 96
(k 7 10 0x3e55924e46d07779577c8b7819f44a93b7ca06263033ea5a18b3b4c43bcfa4dd8b715fe2ebb22e59c9bc5c22da6877c9fa0d35aa3c4ddfb4f81b5c40cfa6390307d7eb1c21e26ef2c8870f6c710e8b7c8ef2067d68856476968d316cec1fcca154b28729a9ba07174aab431dfa24b1311968cc6070f)
(k 8 14 0x10313ea12b450ad407d579ad137fa0624f2d0d6af8092522caf277011a7033ed662dd0f08192c04ff5ab444260e9285195a2a69a51054cc4fa569274c602990b24452a53aadde25f3b4c428d0228ca2438a7a36fd4c9f499880cbd259da1298d6421ca34d8b2a981828e5a8125aad2842ce4a49e5f017c846e067cb4c97c9c8092aa98baec4452f7fa925c62e17656c9ca589fb5a27070f6534995d956ff77850ab42ed3b176b8ccd277f8bb91bf43487d309025d8bb2b6ff2525e22cab45daf117cb148484aa654288a624c4a120640cc24dd1350dc424f2f444a17c91b7edfc4a92f1d91b3e850be6b3555688745c285763f6e2aaced314f91729696c9d1342602444fd40e1ec7))
(br 86
(br 137
(k 6 7 0x9ba16d116321dde15693565f2c51277ca0606681a1d0b77b049db1e3e451bbd27439033c5019ba16c7)
(k 8 15 0x25a4e12d270ed246289a4dbe4858328663bed6531df0746d8a5d92d2776b2369b40d8e31cef18e444ab77dac77c0d8241c83d24598b34cd25b5936ef24a3c58a60be460c0cf34b0aac24fd639a23f43b1a71724d2d608888f93be02bb12d9da4ec70d31d8779d48796926c1a59274fc93be5173bc579329d8892653b198614db1c6386543a2ec1aca54858d23e88ba5477b4481d2d590d34a903a5895acd94779759b89a471de3e4ef579a649cd3bf9ae5d4e582097779643be9e2e8893fa557647d312ae8d8d198860c95371fb6b9ddd4406625247edae7693d2c45d2a7cd658ea31256b9017f89bd7481d3d6598891dc49298d989b44ee02d110156676f90f96b87ecfd179ddfc4edf27e8c5cee07692585d0c53caba592767f8ba6d182953088bb5c4c8ef43a6eff2bb31888d324afd3bd4649492a6e4f2f))
(br 150
(k 7 12 0x3b8c5aca549dcbd1318a18f674a8c549cff97c4457a5e1ad135a8c4c949cabca96391341c35e0ef113eff62a3c1f4a90652a90154acda241c2adde93c040fb1154cc44064f255d84149480a5480901b597485925409014d9f58ea318a4948faac759790131cef8981f2d1404332d4ca5d107689a64d2029d881288ea7d51adc26887bbcf9688d743c489277d9f2d11cb124c487c2c4ed2afb3fd8ac1)
(br 126
(k 8 12 0x1229934c50b04638f95d8c7478638f949b14989f582263030ca7b10f3e87d92a02c73043e5769c9aec5aca1c4ec629be669185dc044098e8f1ae1d85dc94fa49b06961bc4c8c6906fba4c9d231326ba1e80c96b2950c72a454dd63249cbb808bb106778815c6eb1924e5dc04fa1069bc9c9da6ebac65014a94f4c48092e2ecf93ed2c5da029cd664aa31de9ba0228d0321ec73048793b0eea7404b8bbcc75d9f42eddec59882257680bbc87b1e3221f3f40e4b2f)
(k 8 12 0x232d7206bb0688d1c4d8443c666662d551773729c87c4e628fc1c41da2aaa323fc98c0d7640c68a661f2f12faa8ef1828710f77d7d17176a998c4434454cc532131629745da660e346226d18a40d3260891b050718e629014c9834b4a84067693b4480ace344528ca5468c9546183191fe87b15250c780a06959786293249492a652b4b1325b8b718a615a67693cbcda40463a3cc105dc7d8283925132608f4a1a5a5410ba2a77378c9014969635c2e33b9bc6501baa8c7783b9aed13bdfe878b7152bb31e0281cbcfb4d))))))
(br 136
(br 158
(br 70
(k 7 14 0x26cf2548d75c48a590f67d8090908ba7d0210a8c77873409527b4a815f374585b4a9e55abb07d8095a40da6b715a3b8bb15e611e52a40b044dcb27c857b347991f77c252ac715e3e5034583cdae7fbe50399843be46bc0c66cadf607b5d93ed74c62ec5)
(k 8 15 0x3bd16998871e6372ccd38bb14848c57990ec72dc778f94ad176b8591a66284b0412a2cc6b9b4953e6da25759c4ab45c46d256bebd831b692bc49f57612b7e96ed715a3f6e3316099a2547796ead1744ab04d33374a7925e918b77484c852bb3052a314e92554f20218aef439d33118a5bbfc5bc24da0438a5a24a95468b143145225109779f3591a2930c568aba51568d32dc2bc294a90ec515e32aa45b8fb6295284dec23f094c582599761a3313fd8a54bbc43843b452b28e24fb5512f77a563ec7db447fbe47fbbd0e256c5262518f2b726de64dc97bbcd10d63cdae66cad562a43cd8a69b5c77ad7314262f2d))
(br 156
(k 7 11 0x153206a9cc4ff2aa2b624aa662a2d6495895adcfd80881d3c62c5e6e0a9ab95b6d3f52d2e831460dc4fb6d03db4bf47fcb50f2f0590faa998825a656bcdc8368868d9d5345e02a30a96281eda52d3fda2cd)
(br 162
(k 8 13 0x33454e971f2ae3453eb2c6c3f6024196d4a90140cfd576b212b6d29c63bcc54c069621303749690caa9234fd66ccc1067d68a0218b1b4cd2a3e4346db712ac569463447a469e34d5969615f56a9b03748ff2370318a316071766cdcae925779017c8ad68901ac8d145d9a74c9c3be9640c8baa440d766bd74ba1de81a373122f37b281a2adaed2d532066395e312ba40f02b09769e315550668da66bb1fb0139a472f)
(br 166
(k 7 12 0x4a98af392c9d093fc95a4a495011692bcc831de7271e84ad9a7d9fec52dcd396852d2a66b145bba460c051a49de3331fe9385dddf091df270ad849ff674a834577aac252725a4b5a3750aab46127fd9d4653c5dc25277484af32af42415a93578f474a3456cb59b37)
(k 8 14 0x19a5658b272dc405521575357d8a5bcb4aaa5e1de609e463da4979d3552a41527d2b57663a36ba2346098f5d7e83eaa493a8e5a2b462dd4ccc952d66cc480a1e668ae8f2b49e327426660f36d18a316ea66880acc62c0cc7369552cdc4264fbb695b66aa427d5a66857db5251eaaad11a627c95aecc13c854e642d18e3bce9b6a123d0ef5d9e6d2126ad18230477b69527daa8bb304c746d766249c98d740bb79c964e2ee12ef0559e72792aaaf902cab477c050e55b443ce4a688c13ca6215ef366cae5b4b2da668952b6aa54c27ea76d18a54d17b68e92659a18ead2c88b71171569ae5b47a1d2b6ab6aad108db68c566aa66235d1724ec712577a2ebb3346392a31c689fe1df535aee28718aaba58ff978af3fd9aad0ab57d4697adc263530af93d2eca3e411d5a6ba8c49ee2b39273aa552faab065b37)))))
(br 124
(br 158
(k 8 14 0x1fa51d65769524e9d8955544cacc5935e5e26e7249c5664eb39284b65e8bc9d8f01097a72ad2644c926fd0f32dcba45c89a2c9f56e4443a6e45d064ad858a2dcad24e569e69cc5c9395f97a73015d91312756cbc97a4ef33f58ea1226266468b859cb64a24ead0a156b1449c7a50accb797b44176951ade649cd797820576958b8d311a97dc54948c4b42349250e45714a98f599d89911f4be5611f39a56b33b1169792b24f2f4c823e734ad667619b18d30af6296ef34bcfd12b4cd8a5b82652ad32de5e929fb7922644e5e256776323e45e7234e5e7ee94b614597aad3b2026bdf45189dc0d6f97dc66e5c4a797bc4d4ca79275dab72f0d78b97122ebb2ae5f7d0a72bd2a3b8951992f81839a54c540d645792724ef31772f198fd5e5029bc8d0ec1)
(br 150
(k 7 11 0x5c48bd7d1a69b0431c3fddec13c6e249cc724e23493bcd1b24b04f1a4ab44e443a769cdb5832509cab696518ad4e555978954ec308cb550f22deab712a7494e58263c049c91709bb5ced4649d2a5b5274ee5ed1)
(k 8 14 0x565062b2c12ddae7990101690f3bacac2c13c6da7d18a4dde2b490924c7daa9a12276127759b6831526d10efaab04b4bc6baad2b2979ae9dbf479a9645ca1142f32c22e89dbecb560db51a4cd272462ce569981dd65019dbcc9da2e2a69345f1b251179dadacec6d5a26e9296b12cec575259dd64937ed246084bd8b613064a689424ad25062b06e2b4ced17169a5a563cd6a404e72fb684bebb61055d554208ba796b2f8092f25ec5ae92b1011f69e5acbd3bb6b051a5b5614dcacd24a592260c95fb4503050e59d64ff9da2e2848989b3ab4454c065e25ea17e8c51fa6bd6445c80cec963fea72f0a16296f1328d5b39)))
(br 172
(br 84
(k 7 11 0xa4b14b48ee17dadcf5493291ae91d3610895258a235d23a6c29122e6387eaedd24b46ba2c85a0e7d62bc49d8af669a61765d3f48d16a3f4c248b35123f478a2669244aa8ca996286544c832263484cc4ccb5516642d4b1fb3bc6aaaf10964f984fb31)
(br 74
(k 8 14 0x132a13bc9fa7624ef3848a13c41f5e6a6a8c4f4ba4064a7ea3c16de628485c3c89c047a10a655e2c30906f30932f1212329e30156b1c1fa55ced17a4a5a48ec20a69dbccef3f52226493cf41fde74924ee95093b292fd43de24bc8d11784bbc3bd5efd1253ce7a2bdfa46c9e02bb1fa4688f488a6a16f3509d23f483cb54978b143ee5692a8a0fb3293d50bcc96849e9af348c6296312cedf72b095896770311a42e76106fb93c5e920a752e7663bf4ef1639e9fb278084f64ef340493a16ef2668f879cf53bb9a463be5b1740e12c1)
(br 64
(k 7 12 0x80a464cd2da587ec04c19dc94336c2335d22033b18ecd4b75b390cd50b5a2c2a18480e6c19dc0c0b68d60c5cb374850a14a30567d234fd0fa469fb7124e213039da47ad226c780cf44fd2b4960624afd176608958e2843c87afd59874cac24b1362cb4fd8583bc9b3d234cd918a10c574a352d20614299495765ab362f49)
(br 164
(k 8 13 0x2ed0329a858c181815a8daf9a6bb15ac18ba2c3a576136a12459a9f091122870ba795dacc46d423f5120ca7b56879a84ad6691f42c8fcee26c7066aee2e91a1642e0642d4d183031de6090b6296b1745881adc45e1245e76bb33444b153e3f4494ba26aec2ee4ec5599146299a819230ab62c2c62c0c48d3135d820f2ab62c5d1640cb5122cd11248b153e18246d1aa111a05d459bd5a66a445196e56a258e1d)
(k 8 12 0x12b17644cee4c5010d39899a8b7789b122c534d663347ea074f20281ccd8f2f080a1d3f638d3959df23099aecb5316063145f29d015993d17d1363cec2ecc749d1a29da6535314f5de2624d20cef62c5c535e229c1f6f3454f5257492b27cb51d2174993f5de22ef39290389b1481a2e1def314e9145b043ce2692b1e623a459adc5087eacc9ec5c9f91641c393f5672f98aec8193d0ef97a173122ee945b04635d)))))
(br 128
(k 7 13 0x9daa49b1366f2ac07d57a133d3593b40d46b70993e8a19e8b77490e464da215193f489284b21e68d2068b9077fa8aef27657bf48492551c652a276e92349524499146f112361a48f322c578d73c517332771726552bb0ef3b87fbbcb222cefa492d27a51adc2e82be5e4bd467d1d4a21cc65a207fcb55e53bbc4ed42fd12b212bb0b221c4c652ac125e45e12c7)
(br 120
(k 5 9 0x93d848590f6b848952c53464e2570b41e76e9119629454660e87cbc45dae8ca921f5fa4b616a3)
(br 96
(k 7 12 0x1ca54d115a494e9ae8519f49107a96942ad689611a677d548d08bbbcf3b0b02392aa994ac241e6934b5614a83fc8bae92d84a541ae932eb4418479ec52a12b49975a221c48c525e596c42067fb5d2b3e90ad128c64628b23a4a308cdf6770313797bfda339276968fd086e24c8c7164d107edc4124ca5405a61b89337551971046c5d1668945d204207a5d4ca32950c224e95b89032128b28a367b49)
(br 72
(k 7 13 0xd110768a4ca945c628c507a99625a254ce4668e912ac5336e20a914d552d68955063aa4c5109327edc589088ff1764fe4ee912d086e24cb36c349096a54978e469b08ff0c5334427ebec66a9ee2107549b52d0af10527890e42c608975566968c648b917b898e25ab731da309)
(br 80
(k 8 15 0x3443cd674a88b9af6174d25194e41ac613e9268b8629ecad06292459bc8ea3b0ea49c8724a4c2b4e924c5e9221cf31d4bc8ea3b095309127d166938c86b1d41d4763ecd13e927190c34928a106d13e90b391c8531b433632590da31ceaa28ec0c53691249586921b4d39cc5c4ade63a8b29310dc431cda2c8cd9eaaaa2881adc7ddb42dcfa391a745688cd19b7911efb574479d23a4fa3a90ad18c93d15e4fb46122dc68e642dd0649191cca34870ea27c3ab456e5dba6925119a8387f8bb4a90f3d1999dba4498bb8bb369227b710baa29063ab46722ec36949b09561299)
(k 8 14 0x66d54b52ab0702dca21e874c08e4d22c8c204d624d2b54b45bdc42d59a3fc853ed553e1a4498308e42524c53550732d56c244c8e9288cd246b7907548c26d2de3d146aa04d749d4895a90b3ee5b491521c842124a2c49321ae9dc2cc57d90b08669a373b8188fa5eb77fce4b88a29c851adca72cd3e6b9064947dba50728c28d667d15e75214b2335073fc7f8ff2d8753082427f3b819fe428ea515485bc8c5d07e918fb9fa06d71d212ae97d9df2b1f67f87e3aa7cd319)))))))))))
(br 126
(br 154
(br 96
(k 8 13 0xed014ec45a4a50d76699d453bcc53cab11f592633d93884ae44aa5ea10b2458af91ab6364ed258f90914f014c6220bb8dc2527087286136514e93c8c2557653d3e1eef050afea0cf52593a4625e4ad7b2568f9cd2a5955b492564ed5b258d89542622f910e11e9ec9d2d27b1b84850c2480cc5162b501043c3d013096984d7c56cee4ac715753e4a404989732f49e22287335ac939272edeca4a0365057c95a0a1e4a95d3e1e2636b24f410b4ceeca39c963703)
(br 102
(k 7 11 0x41a86792155a870a1939312b4898da1e10a1a87f9ea84894f87da8292c6d0f818a714656903b78ec77d6448e120f6a18dd0d2abb11e568f30de2561299c6c88cac569ae4ac953e0adb08bb1b2570f778950a28b54abc0ff811e2bb928a08f6bb2a52a4dd494f49550898ab249d111f8ec9b8a148e1292d0c2bf41929455ac7)
(br 93
(k 8 12 0x49e96978ad5a54198ac22b49515a55cac7f9518f94f2bf313e65e8d9ec4429e6224a2ccd72f1e63fd1692a5453916873d8b322280a54b125e7994e45a1d5a263015644467a98a4ad342c3c27c5c9be66515f61e64ce77635e48a2d6fb2d67512faba4a53bcc1d64b3b9b84cd733d29295a68651ed3b0b9379165393c3dc7c54a0d0f1b2022545269658cc4988b154531bc8f3506233d27a4aba6360f695297313a6464c541203592625058e7c9673d3a64e5a64b09)
(k 8 13 0xe92041469a102226b23b4b48d8fc84a4a519d83b0f76f4b4ea9f13b85a468fa22b33e48d8de40d4e1471b42df609f8da3ef19293114c9da9c8da042b54e84bbc92a542850a215ae95acda6b90ad5c50e40495a228f959ae846e6f5f21e833145856941a5c9c2e6571129288c7c0a179d264e2e5494de631b7d8971ee1ec39bdd5980c8c50602276f343e7b2746e1221f3110b57a372742498931a09e223645c3d0943887cc4eb5f07ccc4ca1ed2bb49e2f30f24c6d278cee4ac7))))
(br 124
(k 8 13 0x21d5a28b3d9c93714ebb34e6227ed7263830bb98860c9f2f6ba1c25f416b8bb17662d2e62990a0ab23b629773b9289725ac12e22668b43a764f532bb8fc1c0fab152e622ac6155a79b1c2c662254a19eaee4e2ea4ab044f8835dcc424ead638ad1439da8e7b195773d8f891b044ee5b4716293bcc60943328c108760a548996aee4b0918e1a484b04c70a36b95e48d7525e919e655cb41850e55a3576959e81ea5a46aec2edde9bb1c96b0a4dd8ead1f66253c24f4f9c8d79e9949ba72f12ce7b8ef4de4e262c1a1c9991877cbc55a56574162c441794cb164e28b4984927968bb079b4a8f090875d86396c62a768f2728e62a3e304f32ed0e4ecee4a3dd7124a84bcc92a6e9f12579a56c534c4583b2eb630caf34486562aee631b)
(br 160
(br 99
(br 157
(k 5 7 0x1232564ae4b0b1492936326371569495dc6c9191b48d3e2c4309027b28d7719)
(br 76
(k 7 12 0x12524e84d247798a92cc4a124e5152598a124c449d2b1132b0b24f0917c0452e4a152f728e624061249509c4898a4a7d19ac5236a11b84c6032321f2549ede699d444a1e14344cc63627a1eecb2748e12bb09b24a7bb7ab207b18d24a392f93a1250d9a6d3c836d7493d25714394542492beca7a3d2aad)
(k 8 13 0x1df3140423e627db144be4e66d94b89534524ea4c949c8a9232afa28479b48913e8da1e7d9886f1f64e24648eeaa2a54809f61228a65662809f42e9ee66b14a34d216989272631b43cfa2631b445f642c88cdc814587bc3d2746e1244431622cd10f9690188c9c4dd2a49e02a4c243beba1467d54a9331c18951452a4fb3112a54c043362287b169a40527131609313dc3c98c6ee2752ba5844dec7194e4a4881cac959a28456b15450809e55a9b203370da46ee2a49bcafbec85a32136ef40e1e7d4966214c1ed365d93785a328d9f423e168d9766f2362bebaa4bee4e25491dd54510f91a4f5d236ef236b2d261287)))
(br 149
(k 8 14 0x8127641a7cb31672d1d24bdde598ab4a814cdc8315eef2544aaccfa2623ccf42051e953de5a13b59c94a58b2950ab9ea5eefa189dba4858434189987aacd72cd52c527aa792d7f8749dc2665f3d9892d938ff07d4c93135cbcb10b25693295889271a6b712774a5e7b8c9271317486c4bdae98dac4ca9a7b8daec58866b5919aeae24090fa1a5a46488a33754945395693119baa4b4381857a767d07f1ec2dcb5435d89721640a6e6b4ed5e7514b92a652ac104f8b55e5881ee36b1aecb0abcb1a1842d167baac4c91eaf2c552cd)
(k 8 15 0x1197d95b12792d4e1ebb0b4c9442d8192cc61ec520e85869cec8ca4b3149d8a22c5594c8c9667b1ee98a645589957962cd54cfc2dc4cacc398b7449112ecbc928b3848b24953256a540ea7d5bac4929fe2621f6cb0993927263718da8d76277714c49fc94a593d98c3c49e7a4c6929fc6ca5a7a49ea64becf1162812e767349c8889512a7d8ca3646c39a056bbf850c6f1ab8aec9292d8da1288ab48c925838ab2c68193a4747232969492936b988ab1568193c3d8223284825143718d91bac909a1aec87887c944c6eb098da32af66bbc3788c9e44a1d8e9ac89bc6511494fa66854cc429d3e4ecb728e6e99c644da921a659d0e1e8cc952724a466ca52498d8d4744858e6f314953f1b5d836aeb3114e2cb471570f2e94739c6410ba7a55ae25455c9d3187c958303)))
(br 136
(br 149
(k 8 12 0x4bcb88b154cc5512720fab342e635d19b4d29649cc1953312e5632d2623fcaecc523d284cebeb5cc52396cf429d826385ce0c63bcd62254107315692b5d5359a2b44a9724cedad70c7328a73e89f19a650455a162a75ccc4144ab46a5aff9ee145892fb69274be32568b1b5cff0ff29daeb99ea036529a4dd4d8ca022c6d73fc7fae5019e8793342c4fa5c5726d232465261d4fb5d19aa998dd4d68ba1323b1328366a7a53496bec35e5b332652ac5)
(k 8 14 0x2b70a6d2a44d97693856995577dae44b54598a4f011322472d4ddf64b53d84a544492349c1633191bed720f32664697cf52b5d1820ea79cb576297314bc182a5c8d2f989ff4f45826c418ea65c88879f489b4cc53208caeb23b5b0aa2a9e7fb0497aed4e51496ae4133775363e96cf45d82c8575f15c6d5c98544cc612ef28e2ae6e2be57e8ad721f3199979043a7c8f4dede77cc63607d9cc45947baa7b4fb8862a2d5243c1dd4f6f5e6bb319785d860cc5014cd3c4e99a97cce4f03))
(br 172
(k 8 15 0x2132725a19456e14c598c7c4890f12f878c663251722730b629ae314668c5938c58dcc52d54cfc4e492a54a985901079c2e4a8fa46955c61242d2f09592bcc2869592a7a998782c4819cc9414b97c94a998c3c938c192c26ba1f62b63e91ce52d2625cc3d0146c80a7b099f898c3c449831b5344961e8dcbc2b582496373b03ca648b98a8a21ec105e34c3b3192c2e92c72d23165a1f48fa5b0f4068e0a4ab68a92859a3e4e83c2429c4fcce622933d8497f92c6e7651d012665ae631b47e5e20e4f6a32d19a80c944b6f20830fae90f46d533191bbc266164ee362630f122af8c1558d7404f20c122ebe652aefa21f5d1011ea56d30b1829ca02182650f37d838d78dcee4b03)
(br 166
(br 140
(k 8 11 0x145256978c73be47311d2254211458266bfc4a89516f033bcd213bc29b4955893164c66cacf71764d96e74dd6e22544fdfe5c662ef2cc60c0ef20b2392c45890e799f42bc9e95aea9c49d8e2c65658463cc52791857a5460c0cb31e64fd3ec79da5efb14669a7e12abb56c9391b49d82f305d983674a89523e7a2ed9b3b77971404bb0fa3052a598bb237832795112ac12deae304f6f312e939494f87b5dced8f09)
(k 8 15 0x284e940479a663bd493fe3e3bd692864e80cf4206e922491860bbcc75c9d33d0c26085118371229030a258b1cb2549f51a19a97bbd0317531463a073d3593d0ef28afb853159a332c2a14616e23aadd626d0cd27a510b736ac70a59276116c597d25422172b32aae87d18acd059c2e56e9c29b42ed168daa54978cc4588a95764627b2727a8092378858dac5da06ff48d2f50cae1e838b495d525430b41e3f3911b5ca027b854a1f01202216b1958c12967fa8ddf313e9091094ee470103063e8ddc6eb494a90f25e9cbec83ccd8b2d))
(k 6 9 0x24f3d11b5ccb487ce44b6764270a0f309aec9410a7d28576608a71255dcee064ec81b043aaee561259dacc77a8427e127dae58f19)))))))
(br 102
(br 136
(br 154
(k 8 12 0xf71ee2a91a31ca747946b1075106fb3fd1eaf0816891e53840a6c7f1369f5dba41b89f0c4d10c20eaab1783fbccab2d90e8f0f34f9a2a35787f11a1e2e94083fa3519494c2a32324651a3f9ed769515e9eac222f1329e62144790c7348a713f6f13f4345cf27f079639629bb490912a4fbfc3f9316396303a08a29a47f913799563eeb60d13f9a69b6196ab4b08d11851a15755976692a43fcf35788b2057653748c70f7309a235c3f45aac45925799e27fabd1e1177ba4e81aac8b88b819febb3d84f9566910e515044f89f34cb55ac5)
(br 146
(k 7 11 0x1093c44a891628fef312a15f4349c4ca9a9b42d5b5d0b17981fcb16395ef7162f3aeb442653647a1e136875898a25e3b0992a9568489b3cd0d7703113177272a8fb116f3127368794aaecfe31c87895a6a62ab0994a902bb62c5c18b4b15f3309363957277996d7d82ac45d35765895455b16072b)
(br 158
(k 7 13 0x7f56bdcf303cf23234aa275d15a418a08a34d265ee47dfe2c5e631c7bc647bd0479a6291cb6a62b479ac48c8d72b5f67fabebad118e1769546856cb58a31d1b7d9d20c556b1def1710a8d8bb2a4c5466662ee5e2b4b1162a9314548b153ab74313f1998c0c628c52a666968c50a947d7d4328650d1a2ac991ed53334b5fe55c4c51b3346de6144548c53a4512ad1b4d4c6072b)
(k 8 12 0x2b4291e713232950958cd74256322ecab23c2cab58b1704aa3e3227c4093e8f6287f49c7dd947dcc42cb155b2b10631cf620d1e0fe69568a910e56abca77b8b10775495ac721eab79b4479899147194a9430874ac6531ae8fb3cc7dc6c56cb41fd5a11ec54655e53bdc56853bdd6210693aa47f57d744195b5b58a46a4e15afb96823cfeaf29def53688d129c4d956c51223455a58b1c46d3e2eaee066441fcab62855b14b1b6b4456881aa58b3118a5dc662f45))))
(br 132
(k 8 13 0xa124e3bc74c9d1908f77c6e7607b47bbc0f68f77a93277990f2ecad15b6b5f62f4d09599a8e34468d364e3a4638e902c9c255de83c6e76177273be2f5922e5894245dd2056a1dde8f8dd049385acc44f94727cad5798ed128e4f9e656ac69a54c559ee83b4487a0e2d69a0d157d0e16204959dbbd03acc94062892c434856b1de692a0ed1a6877d84b1056b1de683b46b2a0cb42850b3bcf78b8fb4c6464c4116ad63d5c3086120576559ede622e1e68687ab456a262e898d5de67dabc5195a2b68220440abea13daec5d95a4393a162ad23e067da9e3622ea70fe569194fabc107312848181aedd209d94eef5798ed10b531ca33114e56ac64b35)
(k 8 13 0xdeaf2ed1740c688d12a55e40d77450d15797640c4aabcbba2d346884ad06fb28aff5789f141819fea15dcd4878af141115799ac4dee45df643c87931345ae55ad44ee368caee0725057c1da208b27d76e915f0b15e42c3e6a26cef23614956dfc3f98ad78b89fa32989b4c4d261e4bc56e14465a2511462257653c5e0f4d22e61495a4c49ea6a4a57432364ea9a4c64631f1f1787844a04bca54d117977dac35d6a58e3e0741112b68bb3d93112a931ef174790a254c5176e981cd64a504315a23162e1debb1141a55ed1a69630715d22e68bcd4356841b4468ab4f3578af55c2e5af1)))
(br 98
(br 124
(k 8 13 0xa147cb5899688adad8f341879c9ddf171e6468af2e93241d2f5691f15a4bd3279d8cada1e73131fe4e54b3fe3e2ab3952e6297836933552568ba36061af3917595d04899170c371ba95ba2a3667110a08fb29653deef321d1b6d0ba36ab42366681cf62228237ccc46cd393a720fead3cc60896de2acf32664b8ec60896b23cd1b49b444e503ae91a4b8b7aae668b89cd4255b10932d93ad1898ad27622226c14c4608da54c9cb06ba7d22640e2268ab444c824c4c11ad60d74fa087368aa415655a3daa92f47c40c5c2b49eb041ea74d64ada71312b3e89d2062e88bdc304ad274fb1ba082ea868b98457422eba8f579f422e114ed332e8fa2dd02276f744cd29d07d1bc9f3f844ea73145ab5e21e63ea7a24c7d2d87d35c9b2050e4ec4c2b6622b6b23cd264c45b55af1504fb071661329d40a6e81c5cf325)
(br 136
(br 158
(br 150
(k 5 10 0x7d9e63cd8f5314b21ebe1cc4955e8dd2cbb799feef1314e5e67fcac9897244de6839f717)
(k 8 13 0x3dc97c0cef13318555ce4da2a68b170bb274ad818819266d156652067d2669e3fd3110e7be0481d144c6067b9e63d0af34877cc4ff368a5a2095cde36d73fdf75515299824eeb2b1375d6569accdfe8393551c8d9fe9f2630f7bd048187b8f721d075b2e66245c55c0cd73ce2643dfe21c419733120679c4c81bfc2ce2e4e5e61e68b23d56690f3a2a54ba35c952724e4daa2d4c5d69b030bb98a27173e90315679c4d454ec642bc7325e8a31d35a59231fed12af1787863898aee2ef30bb6bbee3618d28d34a6aad4f131a79718989f6bc5cfb81835d8235de6305f67f9b49d2261e66d56517379175113a1845d9b47993a31d0312dbcb6a27171093144c898d72263bb79138b9b49db8dd48d849b891740d2a2c6ad35cf368d16668d))
(br 150
(k 8 14 0x752ad171e649d0746c7789483a36171de68a6a5356898bbcff4793107e7790747aa48113135de67db46b23ecff97a1c116ad14b5798f0b778d12dc9b1cc1032577abd1b0e649916c7798a97fc4c5b89bcc69a44c44c45984695691ed1a99330f368d6d194dcfb9a91317161662ad11322d568f8bbdc3ed27639ae41d2f5d8fb22cd1558ff3ec52e4aef34444de67db1ca5aed822a47b883438ea495e6af1eeaa8f3b48a91869aab27c2572593acd1e95)
(k 8 12 0x788a9a07451b6aa1ea559907bc668a688ef2aa954c478a564a9a2e913187a06f736d343a64e899134081ef55504a28cc9d4568a7493a267b9030823d10e49def55505a2ad117449824c4951175c9b45209345c4375636f23a412dd460d15a20de8f08393bdc6896979c4d2f2f2117469e36d496ea0f6f73ec346da8d3c4bb8d4e9691516651a5d1a2e91f6328b694411b48ffa09b4308fb3483ecfe69b491b455691746c2a64e8d893a352b4b18d8d85e4db251e7379388ba36627fbdc40c46c9cff24ea92e4daa2ba69b35)))
(k 8 13 0x1f64ec9c7fd6d069bb443ed7f41a6e8bd042633d13e8d136ea16e46c4ebaa2cd4938d18789ac4dee4ad3542d177d85155443d552893b8cd342ee6260cd607252ba4a89dba606878b72468bbcd1b2b74108744c43a9689a3de6273135b88b127a08d1aca1c68a8279c4d5b0b13b02c8f4a8f31e761248d14fe7218457443a3522d15688b9de87a684eb5c9f534bf91323e2e9fce40db79346feada0c1e5a25e74c5d1b0a8cc5ee262b37481dca331ae8989d251a4c3c2bda240c5bb465f0709d14c368fa4ea3c21d2f44e9268ab61e4fd1783d0493ada4bc1566da6cc4d74786d11659a3cb781cd64af1)))
(br 146
(br 86
(br 132
(k 8 12 0x7f0ff4d18ef744c4ed35349333d18e1ee899a4616895380d645887d126557c9139a81d2871112a50e9689cd6ba2c43493560962f908568d66fa56460a55490f74a9b4bc8d158ab285a68f7182931f43dcc0d76227ca54524aa346fb591ed54162f79a8a1c4457e6ab15d6ba62460943a8b13590b31113b3e6b231e233d6372249d4748cae8b1368d2c292680cd4ae95dc49492ad66fa652065c975111a5ab35d2773d095166f940e239126b7d5d91316b0ee2289ab35d4f41235dac93d574878b1aeb1b4388e444c5019adf58e79159688acb469656457eb2c734e4e2b29552449d0ef95d9492477d07bd8549689df4d18e52562608798b7aaa3d1f68d647205988a02ef0b2f9057c62792e62258a02c734f132d)
(br 128
(k 7 12 0x49c2dc3f91d73430b4a164eb3011d37431f668d157242d5112d79a1e85d2c1562f3d29654d5b87a2f2f9387be14b69278bbe421f75a0cd662c71273ee7a45c3bcf224f174ae5e9ec473222f432dc57a2f274edf21e449d0e4bd066a09bd0cfe4d9acfb4aaec2ed0e9b8f91278ba0f7d21e939e493cb4fe10f2705143a3c7c9f5de49c3450e1ad8e57d2c2bd2a9aa8e16c1)
(br 124
(k 7 10 0x7f264ab1e65b4dc5b936b31173692a26c952d88a2066d11b4a9167f2464c5114594381a6d0e20e9b3bd66bb276296819fc96c9e224ec9692f3fc9e2e24e5b1de2653693a1e26c71174e50e9b91b277430a321d798b88789c9cfe45c43c4c55a268bc9ddec1)
(br 136
(br 104
(k 6 10 0x1a45596bcc439722e4a24c83d24f550e86d557125566a8bbdcc487b945c8946d20c498bdeaa1fc604da4bb0459a2e8303)
(k 8 15 0x15f69c5d2b2d20a94183889d067aa6c0c43e0677893c0dee35e7a31c4518e8742e26187799f653e56c71a693c5c89bbf326d20621d7615ebb598b94f8489bc609ac2465aaad448a2060bcc4c2c9d13182244821bc7a40cb726cef3cda43e8379047a304a3550b31df914b576127a2bcd8e5ce243de4e49cb1aad44b249c9988720da4264223de4f792f2b907bb1d03a1cc49888bbded214477841cc527c89e422789721d0f7938ef554b23cc6baab0327d73511275d913639035ce24db5d0fe40c798fb95a067f26cef5d87787f5cd1426d0e85c4c2a90b578ef3c65b276390b1fc2a83147a3eef60a547bb5a127a6a630318120946de13eb949a8625f033cc1e92f3dcf258cc4d708a3dc27b1d0f13b4820c9ee04b12a9691638d4f4db033ee8335))
(k 7 11 0xb335da71713b0b336e3693073dd0f09daecf78b94910398d2c5dcbe0e25f995754987d344e52ba5962978bb4e62e18e87898d10c3830a25265a3ed2c47d772f44c5c977771a23e91ea7838309135ca6cef17263c9e1f41)))))
(k 8 15 0x12743c13ad189bdc29b494d5a65d94d0da5d90662116a726cbb5888f1f53d16e772825b9b58227b5921e0da59be83696489c68699ed045f5ae8bd35a3033ec40cfe20413aa383d35356885c8bb4d06da69f576f108ba75a225abb0a34ea7ad11a2971f68225ed13045585dd45810d74ea6e7f3be2f3d9ac044e8bb11251e7a54e5ad1526b209fd1d3e2c4749d44d9a4163693693b8928624e7e77d45e6d140e9a0f714ef3689765d0a6a15a21d269268db3d1721475729c7b68a766b091661626d1745bcdcb396857a3c7b1e6a34e87522f01609174b459847a75a2449d48ba1245da29f69976f9))
(k 6 9 0x1e627cf38bb4420487b057244891a0e9f26a2e839176c22c4f7a6982f368c245d86bc4d0f9c92f12f328b946b45823444ee0e5b9742dca36897739a09f301))))))))
(br 70
(br 130
(br 131
(br 93
(k 7 12 0x5347988cd3676af232ff132444a1974851ed72284c52222e6b2a2a7d9a4fca918c4b27e2589ba64c74b13e404d29788f9eca34accdfe4dd791555098a8b8ec84909ae484b53163af913b4c84aad4c56b92f52c9dcb5fe29d5d2d4c58ec342a43fa3f893e4508a93fa3e85152992c21727f42a06d627c5c93e855849da671f19a9d9ae8119a28aafa84a73d86ba84cd4292eb20875490ab935e2317)
(k 8 13 0xd11a24592287a9c0834593f2150abc117473fd3e538a39fe7d102d721e909f29b29c8088ea061a405f2af6989f14647a9d9ab507d458d64d9a60a69f2548f12d476da35df64756a47c348e933389e6f957b1429da60f61ecb2a735da21f65d1c43db4c29e596893ea790869a9cd78bae4474539dc4761a80be45c9fe89aa5a623a1271d2e53f2111b8e9aef96293b1733f25a4f830962d79fa8c9494b3fe4253cd7297134765ad30f61ec9f4b9473313ba593b6b8d713e7313e539fd7289c6da2b7))
(br 138
(br 98
(k 7 13 0xff15e5a9331b09d91d4fcac3c49189b1d5ee90d74753e585f2226af6382567da79f6af2d47c9565ae852627a3ea3af90999cd4f57b1ed616a3c47157b5d1311f4fb366af319a1a49b937b1a5a26516cd55935334ff57c44578815a9218e89f13e6f2652213657b1c771218e9ae7fa7cfab7)
(br 102
(k 5 8 0x2c2350af1adb4650351955e5dbcc31ccafd2064793244de6979377ed5448871478937ea5f19)
(k 8 17 0x3c48ca03450f1639015fc4c8c85fcbe0288bfc475494f6367e9d22bc7f138e9227352dc8606bcfcce84a8c8b9531b3d86bc0ca32bca9448d71ff33039d356e979d3031fc7eabc44c89e852623b5f42eb21f3095bc6f0e0e70328c28dae8e95ee923a4d5fe57bf41566a7f96f2f1099a8735b89149c6c3e5351d12afd2dc40d176b95ee926657c0435e124d4b280a3b3dd2846eb2859fb1d44c2653607d33dd6264dc9120c40f031d3ce12b707d99aa48da5e3f84e2568cc4c84c2cfb2173f2267dccc97c3c862e2e9116fd264a2265131e7092451d2139123b7136abd8e4742673b4f952ff2131f27e29d6e16f5f4ccbc5b8856b89f94d25db53d26f616461226eb714da4d7e3b1b0b78e93f84bcca28fb1f3454edae267037f84c94f498ebf576a116174838d863697884d243e9e701225760818da55013a57eb5)))
(br 124
(k 8 14 0xbb509015ac745f9e299c4cd715e6b913226691165dc745791334d4c899af3b2b8af1af6b15e35cd35322644cd22ee3a34ed644c899a6a65722652cbb15e53e6e3a63a382ee7a90d449eb4c5db145791324244ea76b348406a2b68bb2fcf76b8ed1cde991133458e2671d44d8a4bd76f326e0b1bcc34a1a28af17e6898b37049dc450d265e95c363a0bf9b935a4a84d1848d1292869a2c723abc8a18496a47932bf08f57b16271b12b1718ea6abf31c00a95c6c84c7d7e2131f5dd254202ee4543099ebf44cd0d8d94b046328f71f1a25261b1b40c31dee43636af236d28a63690d4e8a729ebf0bad131d42918e8b5cacf31771f435ae17e2db45475a31b09150c7c4cd1f50cf61218e4ac9126e062ac6b99cbc5f9354bda262897b444cb163a4e847547a2cbd3586c6e26b7)
(br 75
(br 159
(k 7 13 0x20217c5c8beff42e57211264cc2fc0da23698f1d0ff68c643461213e6b175731f035a7c6d6288ebfda25dd0c4d5ae7f9094756e69857c758a638af3fd1d091a7b4c17cfac723ed75cba4102a909595a06d734d725b82fae49b63bf44049dcad0b9084996f2b3de3a23b3d878205364d4816b84dae56ed12ee3ef3)
(br 173
(k 7 11 0x4daac43e5295b5c47556c505b54b1c409036b9036987d63ae414755c3da22e65627d4757d0f63bcc40d7229eb163976fd0856893510f539a75f2568bbc446443cf6d1559a7335c82659a5caad8a21ed726d7711047bfc3dc4cfa1a30331d36113b38faa1b4572b7)
(br 166
(k 8 14 0x1730905cd0e2e554f743e3f354b434443e3f631734f6690f6b8a78b9aac3d037fcac3348f90ab995a7a0f6b98090f2f32b2573d17301d78256ff3dae4cd2bf22287210c57fcac5cc7df73323e27cab4758a4758e16aab26ad7222952a4c75cba42e63e548228b14a952b99582290ab92558e81bf447c8fa6a37926b568855a7c95b5c8fb457247c99a1f215d8fb4ad0f63bcc4ada2638ff18f1f0d17f95f2b0da256ff425a263db4e2122ff0c75563e8cc24665a31da489f8093311f848fac70baa91331e92247e223fc558511e9acb11a8b142b4572b7)
(k 8 15 0x68bfc81c650b292345722e53f1f0a3c269627b0343e561ff3d18f1d99933266b94266a474d710d54d1da4a6b13173173fc2267bb5887b4489d75362e55940657af29251ca3b1caccce3e7fa2f9196ba45d99a54a564ad1347d0f6892b44d0f63bcc19b19a2a5657433562d10d1b6b147bc36522db333dd0d3a4c516e62ebc44e67195566a267132267f8ff4f9a72b14f45943b59764051395ebc25733a7a8ea1e465b1104ee9e4fc7d8e476063a48b176a726656fd))))
(br 68
(br 159
(k 7 13 0x23b490cda49bc57a8e475473784ac85ff2f1a635d765f99a2fcaf1d45b2a636a31096886bb466a2bcb5628a32bc7d5fba426b615c903232a11857efd1ae1356299a9f2a55e0ea9f2a576f32921a2275c468d663a40c9f8485ab4cbe47d0913a345331d2a851b444faed362669f2a55e47c15ee9aca031d216a6c64518a7278c25d953213e87f11b29cab3fb448cc0ca188f975a23eaa572b7)
(k 8 15 0x564ff47462cbd2b0671ae7f1cd7e3149d5b8b7434e95a8a15d8285771d2ab090fd23d425ab34db030ff0ce2eabc9b5d844606bf4e8524a75d97ea16687f1563e9f6af11d9baed8a2ba9a99c5d93af30feb75ca7c09f1eae4455b98a26546668b734c69aac8d9d2a716e4d4b76b9e6a35ab441ff215a8aa2d46916aff2beb20f368ad612176085fa671ed72951760352883d2ad642ee227d7f8513ccfd1ee3cda269d3c12bacc44f67ebfd72142bf242af66aa44c8873f8f221e67135a6a8c40cf628d367fa9c51aac1fd56c514ecd04d8de87cb5d226e36d35a878854aac9b889ec87bcd7212c564971d15468a6c4b480c75a27d0d354855b44fe4eae56e28c66972a911b54cac35d467bc5c548fe20c3b51927035f91b1fea926e4dd338c9338ec0c223036b8797fcac88c5c9798a43dfe4bd3b8ec35775b))
(br 61
(br 159
(k 8 13 0x2ec558bfb596e17e4d84a4431d5281976b912f3f63295b342fd09488fd66d3c2fcd15085fa842ecbf50c252216e2feee29cbf9d8b729e9ea92757229c53caca38bf253912e9ef196692c2ad094881d4fab724c3f9095b9fa79aac9d29d7229cd109990a2efb0a97ec659a5f020d42d15b98a05954b44bb314fa1428cc0cfd3a57266bfc142958b89181a1a08b2f8fab5314b96888b9172d8bf4597687aac78a1ea122ea3b184f08b2f94e5bbc445b345196f0338853c0d0d4eb5c1791b2066baac81adcce06f5396ed151842ad4ab6983ed0a78ae58e9b)
(k 8 13 0x4188b5d97ea12745bb145f9764b462976b2870c58198e9b0819c5a214e40ce22066750b456e236b72ad8a10b1b5f881a2ea12d576d71a24348e87bcad5250b456e12b485173307d54bdd7e1a31d1f49162886a641492ea2d42fd11f3e98b112dd76ff038b456a47c3f944bf206bb5093b091561e6ab629422ec5398ed10ab38906c595863952bf314bb8cb345d96a34da216f1b07f53c3c5bb4c438f39d9117faed52126d116e7d10949a7453cbe87a6d8eb9))
(k 8 12 0x13ed726c2863b7516d66868a9ca16b9374d14ba4a42474cd3788edb68e142bb7f8bb15e3f1366f0d12b84aa2c772e850c750937d1e36990116d753b44c55a85bcc2af2a58e47450b5caf5fba41163fb45562aa62b355e12aaf6391d5dbcc232a4a859a232cd0a71ae1f50c75095fbf446d0d6b88db5f022d4869a2551a25f1a29b142af8e90316a63a6caf8484c9a2d712b86bfc4d90d4e8a750c745086a34519aac2522b7)))))))
(br 138
(br 102
(br 136
(k 7 11 0x4fa8d2e05267264da1f4f6bb1324acf6bf26a585fa7d86ba7c7a0c49f48cb2af085c0c81cad7e5dcc40852a0d74ad168daa4913ed7e254346369f74f4abcc85c1d5ee912a3ec40df64cdd44b8c32d09f999337d85f81a2d560faf32567fa0f3324263bed5ec5)
(br 142
(k 6 11 0x103aaa6442e4248ba42bdd215f073a64241ca48de9998922c504cc0c81c6c32bf4e95f8a29fa354c44c8a22ad54651e73d5d8419fac70fd3fc769f149c28caef579492424d97e55a658aa1)
(k 8 14 0xc0a56121fe6d5c491d8692a1091afcc574a447da5e43c315febb29e0f21055b15d27e85a9d29516a2e9d2c5b083f57ee93152220ec525681a0ee9908538c3710a23f51748a4c6287e8ba6154a9359989313a45f86d1f49557ac69929c4c5fa27eaf2ee0e7fa2c0f78712b1169b3f818fd3a66e2fc8b17eaa9f50333107a4841eb3492b299989d31703dd86ab0950ca46287dbcf1240ca33f6b28c93d0f3a49c4fd0af62952e90fb1f6f33f69222dd36140845ba48b847d35f674bce420716153d81ba429c6a30912a91e65aa2ec5988819095d9033ed1f1b252b8a424c571ba8352622132a814a6c2f327a0a5614f66294bf4538bf1087e9f6bf036ac2f37dabee290ba54335)))
(br 90
(br 142
(k 7 13 0x6081f5366b9210753d5f982711665e1373d0ba1ae815d9827d05dc49660f0117e4c9822fcc198a2417ef93191712c80982389f469a6caf458bf4fab4524a4be5176088dc0cef9893d13eb715e4dcbc9b9de81c1e42c5)
(br 124
(k 6 11 0x4042558256abc8da6c808631013ca54a757880aecc54d89b0cd1415aaf26d8a869a42052162856c4c102957995a22c9580abd827d2922b58309)
(br 154
(k 8 16 0x38c5cfb3c6366998234cc12f89f39b5c8d94674a6c3a53e77abc28c78944c11827315a2b6b23052a5f6b8714dd14808449444d1d228d824f13eb71827897c609e2809cdae1e536202c13a55e40460b5c2558256abc9ba28c10ad8d9835909ae91d2405a65da6cff988b4b090d78856c6ce998826e067fcc5a649c81b5c5bbfd7631582690bfa2428ce65795fabafcf38084fab458e0240d575fba66240456bbc11ea325dae7fc0d8309)
(k 7 15 0x2470910da28d321304f10569c4c1107699166097c519cdae1266b28d0d4d95e1fe45d82788c13c4be39b5c90a6e8a434ad2362058a56d24293a44ad14182ff0d6b71d27318a74ac26092dae0c3034dcc45a4c4989076ba2f03262ff2ec97883c366215f61409e2c5304d245c40c3531848ad3a4afc0c97bfc2430786854ab662bb081818e95754d90a2ec5121578957495a98b04fb29))))
(br 98
(br 76
(k 6 12 0x12123ef92841164f667117cab4568732b4fb132662b4ab7c8bf3b92a1538896ebb2ac63623750632dcfb3f10ed34fbfc5596e2552110e5109aa15da6c3897e2530d568792fd6e91)
(br 125
(k 7 12 0x28455a6c5d8bf17e13ce29ba2c9b8e29f5684ae671155b5c909218384f9337ca6abb88bfc2ac4ad34a6c6d8214560a92957987499c0713eb04a14abcc939f295c6c90c1e523a42e2e9409a5459a89ea569aa5490a66ff1220e2f9484523cd213ed1622af)
(br 139
(k 6 8 0xab13346eb2f942d070c7568bf126acab49f8ea4446cf95f84897e8b5681843545ab53e099a2df3113cd56d7)
(br 153
(k 7 11 0x207595142bd9b13f59168af34be435d5612af33fd075795b111213bdfe2dc888f33067aaaabdf2306071d0730bf94a454227c31e3a871a49156895c449b8bb4ade689be460bfd07579bc23eab2edf22ed034882b5f283a1e261e62faac5fc0c9510e9f6b92d257112568d8692263bb788d895079134744ac1acbe50757a2c7986b5b840e225911363be55a3fc3ccad9584f5e69525cb627d16f941d5e7d)
(k 8 12 0x2dcf35da7c2ecc72c93ead20e13e1cc5b77c2d079492b07312a5b8589f5dbbe225351126df2af0c16b8c15652998860abcad15af93e891ab486abc9f489032462daa160a072f3a49f8ab18e43879137cbcc3bd5e56c1e3a40c4889b4faec9a879a6c63a1e3a12f439e6c734e2621cf36bab4878f38e8f36baac5fa5e22691be58243dd242c8ea52ef4360e48c4454dcdcb43a4793892a9310627c86222ef3e4be7d79abe9e8b)))))
(br 86
(br 99
(k 8 14 0x60be491afc25ab2a33a486a3a3047116df3131f23062e3e4fa1448f88660a851608f88be53246c3596b999f49923a3ce161f2c12866a8b8989f4c4f31f228cde0d67145b04459120de45be582a104aa648b1889512b3d4c4e260c4612870ba23cb6052fb0ce8ead67d0163e443239bd4612b889f3331e618c7d1423ebe4f38dc240c29f5180aaa19daaa431450e4abed063c42a855378caa102b21862710f938825195424ab043ab0e28cbfa99353bd066145abc5561a4aa3a10e8b3edf2284213613888b50a1c959196e4c41454298a2c425424de62fb9a90315e424c2fb1469792a09518c24e28b12a9988a6c2a5e27d90b25ea94347491b54a9286c8cb79484c83b490ba42646598e89196420cfa37a84bc91b08732c25134591f4cd24266769f9279796f0d7c95d3a457aa4313e62291)
(br 96
(k 8 14 0x4d42266b0945c3e8bf2bc5fdec8e091379f6bb2fcba28437aecaf91be421e2e3cc50bbd039490325e2bdde8bc44620bf0323e35d1f8b84ce9f094760687212af9a911047497593ff2247101888419446b1888f4f10e5187d9c47d5797e28c6a1febf2ecca5d1494893d8995547c7d84bbc3e848d25fe137aed263afd17e2f8ac8b5094395f357ca2c22c712530327b1784a8a126bf2f8612a86f22cfb0fb848f2f93bd5e17e23e35aecaf38a2d0e95)
(br 95
(k 8 14 0x2630311b16bec4ac2450871138752890b3da2c474a225ef950828cde225507ea2e620c28b2a47f8897c4283392a632226baa5762a484c042542184c44fe46c2995f84a27571118d9fc3c90380888e1c35db4e25f1a12af6d47e3644d173be667b08ecbd1b9a9317f83cc74998891144ea622f3346e3e5145a1c1068b7c8ff476624bd372124261aef1c54227c8b02fc0d17459de5907145be457c614b5fea9889f4848a30bb8898dde0fa835487102d426228917d2a2850116f3889c889110c7a30e9591de4aeaf114c6aa43061aa83a5f0ea27b11405de14b9ec45017c94516af1fe8e81572355525f28887b12f7c92c8ea4cae9f3111f2ff2267f87ca931d8d93788bbc2c9f21f22d1950e38bf48d8aec44ff81a2e1fb2986c2d163fc262831fc5199c61218832f8673dca44a54280be421e5a8d88357c455291)
(k 8 14 0x3eba45d1269f122123090baff51884cb5171f4f22448885d9e90d979e44889b4bcd63cc4890a713c8a72031d223090a7afa447d8de550f6652150ef9318ff0ded72bc6b937979ac0ea1a26df218c4b42857944439b9e43d92e12e719a8594d49acbe068690125e991fe47e3a44612711fa917ca1d1610c29c6a7f1ec0fa676b922a303ea25ae4d4251d55e4d4914049e93d81a6b117fa1d523cc84a246b9ec15e7ebee6a4cc042aa52f10e253d23a28aa8a418a64aa0a44ba9d1715e99348ef02ea5e7a7184c452abb))))
(k 8 14 0x101226c72fc9784c9cc7d5d90963a8429dae5789abfc4a6621f445a6c9135cbc39899132f9514aa3ea5458cce25636a35d83a53228d769b13626d0b0e961e3b6b53d3223a511f5160ab350fb297dabd8e1af310999466a265f2550f97f9f435cff2be529110a2469a8873290a8b266ba15ea71f27d129127870d92927a3e8ba78439d2bcc053199c757e2360a32f1fc8545b5c4c88725516ff053cbcba5652aaf11198826afb22e62d72bc5a0af988c311284fa1428ca922c73186ca486be49ba031148afc3e4fa4cb1d521296b9337f9338e8c75b87d1f2d70f95fa4576a126a7c91940881b5d2a63a8c2fd2243aacaa89acecbab084aa645557e4aa2dde06f3ecf4998991f52a45a85f212b3ed3c255e642ce6255169912b94a22fb63abd82fd)))))
(br 98
(br 134
(br 72
(k 6 9 0xa24c68aad2dc3bc40cf72f568793456e25b2f83ca42075d568b7688f78b85fa8aad12fa197eb74cc744c9457d845ab62e2deea1fefb08b56c5c4b11)
(br 142
(k 7 11 0x4843dd0f43936852742b60f5d12e3d838d155d5b92f44c832074556b443c97e136d1978909c481d0c399366b95f2f5b83c9ee9b2be362bc3895a791ae0eb50f95754556a0e6bc5c859761a2b71f244aacd20bf2f8e7033e5ae17d1303b9466216f31909a2794d868a8aad2850e99)
(br 52
(k 6 10 0x13e569115584cc0d6ed70b55f8671f277931a1ab4a79a27dc45560b5265ee81cacd75bbfc559475b818cf23e6265f20d5a9b038adcad5a841ab5f6af)
(k 8 12 0xd70f656bec6bc5c990689c55b7f88dcd53d6b93d4bd1b89a142066a94932b516e2be2294cb4889f291ac62d4991f23d132750fb5d8f7b1a1dfe51d3629a97cd4f91f64f4899c5a227cab309274cc45ae21c7fc8435e9a236ad2de464bcd457889a5c569c5a21ecad2bcc210ead4cc445ba224adee1ee5ba648bc464e2be36f916d148885da1d328b9a22ac4b0d69b17e872bc420e28b2d44d97e9935213e8eb1e45213a856d6a8ba7c17c9b21e26d1061265ae1ad363e55e8b56889cad0f093be5564f91122e711f27910a992f89f25ce6d70f9569fe3c5ae8715d568715aabc0a264448ab5253d16f1335845c4d495fb5c16d8797c4ca1f1335a6c5d8711174911688a371356a1c5b31))))
(br 124
(br 142
(k 8 17 0x31c40ebaad25c9489f5d9a65f94f2d41e556d11a327077b596af70b77b819c615595af744e224f68697cccd21234ca52b734cfaff085569765b82ae7b174464e4dcad9e455c4d2f99b5c4447ba2e9e14b8da431314b8dc1d6a25669c442ae2297bfe66af2369e91b899fe1a2a497c7fcdc5596f133582075d68ab49087f9445b9866240da2993ca6c53d5e55856b442ada3111433beb31793888a9a4c8fb4f45e422b42b4f64b8d85d957591568dc4c11f5f4bc4b5595a5dc44345565dbfe6687)
(k 7 12 0x5d4bae5440cf1ae9f43c6268bd14a5a067883fce35107bde6a2789a6b252cfa35c60cd357c8c6bcbe8b11083abc9b5d93e13ebb2dc3227c5160e88abcfb211237793388a068b903057d5e4e78bcc5696f0716d8194599c46273112708756c6e261f71146c5596b130f35257d1e76d89a06888b68a1e75d12788a36d1226b59885795b998d77d8f724eab2b5a3110ab688ad26cff5a8ab46d1199c4cd335))
(br 136
(br 154
(k 7 12 0x35c6886434556cd1f6b922e40cd18e8fb45d721fe7baeb811f6b9a6a24b6a322da6b9c4ef0c853c68a1d56579c59a1fe27df73345d725846b936191a227d5e5db34818ff40e6668c748bae6b62320c8f7669038ecced297095274ad12a6122e6603d9ff1d5150eab2dda231cab2b62ec109b819ee0d69b028a27813a50aa2ab4778cd93aada22e493a067baac6bab62f31)
(br 142
(k 6 10 0x1fe55c842eddea28450bb90a7d32206c29641d3073055f21205174f13e4dcff908adcf56d4c607331de2066b21e8a25a6b13d6e24e90bfc87bcc66a6260c0d56d1)
(k 8 13 0x1175c5610e28cac29520e20f4f3eec3211163d92ed112a1eeaf107a6a7e420f35dabcad778f320f21226ef4ad162ec8b055d352a799e32b05355e55a55fe7bc86662e414da5c1d3e1729f30577210f34ab0a0ab4ad656319a5dd3e9a55e472b7d89f0fe959f677aac4b88726e266bab5a21d2b9274262f36684bde5726baac44ca2966e21f4d768ab62f2d1fe266ab668fa5c87d0955595ecd35c99a2eb921e789139690345e662dcb92be575b4b8909aeaf0ad7ba071307d79a06b9608f71734f0af7d85dc5de7451177bc4e4614545aec4d8e229699bfcf15d96e9f19a5cc0c2dc8b2669eef04a972bb4fc5e0e2bf330c32d6344ad03998bb21e7ba06ab8b9b405d36639ae264d73fc9b5b84dc0cf355b46633d)))
(k 8 13 0xff55b347d0af7f903669035c857ea427dfe83ae4cd96ca440d9a5c87dabcab51d063fd3720640ae4cd4fcd47d9a28b8ab1fe2beb6834de7a11268b3468a2f319ac6426caeab44490249a2eab266af878bfaac2758291a62c72428b2924c62e44e430f7b8988b790a64133214ba664cc50e7e60c3d56d17f899129a79328b1215bb451783c742be0e16ed104fe1e36b506d9891b918af4bc3c15b5d4591b575215ac1e7a15ad145c4f88b5796f079684d972e92dc1727523dd22be36172e9b891ba3a56334af4652d79c2c478cd4c51979c3e6af1))))
(br 102
(br 136
(br 154
(k 7 12 0x4f49098e2fce268a549d22e379a20a94aa8ac7a789b39ae40f642ae4711723adb46a2e2b91a2859e8a34643dae4a9176548af1a5722114f5d98e713452a162d13a6d23444fae4a90353adb4588b922cf427d7695ada5c20ca71a9a23dc4bb456245c51df68b915793441d0a93993e0edb427d4b8da1e13ea77e94f45d0981cf57331)
(br 162
(k 7 11 0x8c9a2710c75c8740dec75c8af9647f92eb168cf56d048c7b6393eb90639ed722e454962c735f0ad11a8bb17717484d13e9d48b845d19639a2b9918d12e4af8385897f0301ec8afb1bd72c70ab418ab799aed1989942bde64c89eabc1c5195d97235838fb14f23177073d8908f348c5dc5cc7c2cf5193452e95)
(k 8 12 0x45d2131c5fba43eae468c74fd1722ec574f15cd7c0a783c0cd131d73439e9fa0da3518e650b9b88b936902097af8aab968cf6ea852320b91a919a6ad29748d07968a91b42a8c238d3491a0e0e2bb368b6e0551a688491a0e48d0736a9b719e84babcd11d2b925640e0e918909536d2524a6135f0e284d0e9b3db2849e9b1902c91938d34f651cb945cd18388cd4455d3c5c98f431a25c893d35693486f7fd1d2f2d087d8cff9087395845aecc72bc5dd6d2e1e687d0cfd1fb5944e462a226e5a45c84389432cabcb983cf70a95)))
(br 126
(k 8 14 0x10aa2cc4172851d5599888551632b1142525324654e3be123a51904281186661433d1d6ca0b1bc6328599d0329299246a72174f0a98caa281cce8b2905c857bbcc78cd14ca051ac643a85de14ea12e606650a8aecbf508a1749722e4b228502851d6ab1d05165542262b93a50a0b1538b17dae48a2c423cda44a8424698a126d1ed42851d6aa13e1c41c4da3dc6d4e46e12b906723cda18e819b47b42a867a2b24aea2710af25e463d891cf549a8ac2812e23a64621291aecf6a111653bc52b35)
(br 132
(br 154
(k 8 12 0x35c9f0740eae4a10bf2a898c0c9f5c84fc8453afad15ad543d89f5a9733d09fc855e63972951722e4aa5a8b9428b574844956d1274a110a084e9216aa1aae6da2ec5c8e45d94468ca42d5a2172d1a685ab46b6971721d2813d9173a6be7bcfc5ccc67a172e91565cb449e8b6d0dd21d2346db430f61ed1f3da6a47212852af327e28ce9988109b50a4c4d11d28917642a84b1029312c4508843d112750e6851a8adcc5211767b09f44a8c68a3c409313456a50ba49185da84b9a68b574a16aa172732d4344f68ccfcbc88f9486d58cc67a14628cf74d0da27af3a6819da2b574cfc79c8d2b1b)
(k 7 11 0xf62d60e952143456a41ca13450a484d12d69aacac4369277b91e4fd02346fa4c43da3cf7a39310d198a3e360afb08855cc853112a50a3c4ad7e0f290fa3460e1232ad6a63b449ec1e532d050cf450dd50a18ee90b9689d42f321509725fa16aa1219eaaab92923ce7a20ea72ac6b95621aab456b1d))
(k 8 13 0x26d5f073fc49d6b3d041cc6062bdf62bc4fd3157c2de7352649e8fb0b4c0d1b484a210aa71c542bf1424852aaf9ac6418e3aa6b1729d72143355797f1d28a16a4668b214b5622c4baa540b2aec0dd235c49dd30f44da24aad4b2cb428e064c50b7984a94eb52324ce46acaec77abe0f45948638e93ad94819e7452b298838b467ab58e890a32e914d538e94de2f1b2620b6a7428bb1a33d4c5e70f26212a45abdd28dc2e6af1))))
(br 126
(br 74
(br 92
(k 7 11 0x31abcef27c15e79d3443bbd038892b2233d3a5459484acb8dd6c274ca4b1999f4338bacf65225c9ed746f888f3081b0ca4a6983117793d24eef1029f24e399122fd3e530e91433d63901779be6b090c710250d24ae843a868a9dc6652464b1cad03888a6c44b12230152440ba66afb)
(br 95
(k 7 11 0x1f535132ac911348fb552aa264889f58246df3450898da3e8687cc4535b7888d3c889f5451a6aa4fb5c2c61a8c85161a9929d33b782669e99954435f2889f469aa93eff246a58c15d8b13e559444609f345142434c62ecd720c694395735b78a32853e11230c444c94d5195ac1181165f2a12c6ab09)
(k 8 13 0x132309542469b21a8704393e6a891ece309080cd512839f26928a4d5ae80a22a90d73d9293684369aa29548f8675791f064351ec8fd24e7097ca844355e116af0995789df208a1d461bc80c90e4dc34e28cc252e36ac458888a9239a06d7518870993ed452a8fad70a13994f07f9e92728e927315a877cc2576029267025513b94a227d08f2861245929424b13ebbc49e122847d8da22f957b042641cd827d1a4565f6304fa34c9c549621f583455783ce520bc833cce648c919cd2757b0460a8a21c49d0ec19a8c188ab45788b36861644713a4ad465829f87123e734bac612c7)))
(br 66
(k 8 14 0x14d58c643be1225d23889333d1220aa8b4cc48afcb77f82fd430d8488dbbd03206fb1bd095cca45c8b9c285c9b4813295b1d1097ca1a81848cbcad152a3152872c57612f3ed5a5ba6d8e3bcff4750923a848246e22cab4a99897c2463a6d2227b5f836d34c714f77a06262c740df684c44111c8afdde63c75735521a2853e0912ecbca321a77ab45090e51aa486942b15d845aa4b1087568ef21aff4750928c8c778ff549ed7e11d3ed5a5ba6d8e0a73bbbcc710914e777798f7105310e446baa77798e5922246c81c454ea95cd1428dae398474fb56a6d8e4cd091469b35c26e7a18e3fe7a7143946ad1166baa484ac5760f6a12c41434d918f648cd2ff0fb548da3db5c348da4243597c6d918a947cf6875f9012ca53c974fcda40821da66d7785dc6d52a71235494540c888a4369bd8efb23646d7e5dc257335)
(br 58
(br 154
(k 7 10 0xa109f6bab4652aa4068a404e98e9bc4d8af162bb15ec756843bfc60952d70a2af5f8404ba81662202798eab6ba3042aa3aad3a6668b0ad988a9578aeabd8e21a4d95f3151576fb13e14658bbd8246c50dd455d0dbaac456e46f712d24e4eb7ba58e142a31a67fac57709)
(br 162
(k 7 11 0xb1ae91118c8a7cb040eea12b456a1e5e1f2a927d4646458ce2419df0d111869dead0eea158aec26e1a0b2a19533110e182afc88f3112c51d569093044c92384be542c715d3bd2b98a3286855aa427d5b295344355a54c8cbe2224507357b1d820fab0bbd0d31cf62aa7d0b13bd06a4c35f2bf)
(k 8 13 0x103448fa2fc5f9b54254cc48483ebbca998a5ab12921b42657e51e449d2b5de182451b42fd5b98dd606212a10af4ca9f3163c741f57e4c477e455a4e8da2c895b22ad1625d4b12b69731466ba224579aebf31d521dec09f49186c442a5462b562524a16088b26491a37096393711156a1a262ad4369e8b11198891cc50db5877cc69e995fbe40e258983290a9889191655d1df0d94ea40afa7c34e994a33813e85da6ca79197f87d93afc4ccfaa14885da8cb10838e250ac5770d12986b1e12202c12b45f96494d746d14756aba31e121423c9d2b74cd263b65)))
(br 154
(br 50
(k 8 13 0x975c9feef1770313d405ae6115e0e2ad284bddc50e2b4bb306522ede60c785a1e1769b3fc5b3108750c76ba1a443aec60afe668b152405ae13122916af638a9262a15d91b07b5f9d2a92ba3a48a14b1d72fb1a62e46923aa321d762deff152af0bb77952b95fa9c1dd7e21cbb093aad0e20546c105d90f5f4a63693afdde28435c6be05424eafc0928b56b05f22b441ba4f71825ca1c5c8fb1ccaf3192743d0f5f1ee9ebcc4f64e4c6468dced8f09)
(br 42
(k 8 15 0xaf08781afc4daec2bd7e15ea15d8bb27d035c843afcb917250aee9ea70a13f8f211b5f98258a84b903de468da856e27d7258dbce628448d425891d55abe43afcb927a2af1b77b06960ee21ddebf2e45c94246dd2acb1e4e2247c97e9ea8448d7eb90a177b0426d425cac5770927aa48a329abf34c4f5274a612c17788917ea1246b92b53e35c5cc4480c7607330772969f1425cc0d7e206891b5762ec7315a9b24eaf0bf8486d148ad22ae58efb)
(k 8 11 0x10e2c8c2ad087569061fe31e62a2ab45a10e79ab49d8ed3c56a8a2b63a1769717e9f5c856b5d45474c240474c7517330875688e854aeedeaf5f96e2fc4e92f030da3daa49f5ca9c31ca9177451681455ebf9885dc6c1cd7e5daa42ed7e9f11b56c4e44531a291b81b1d72fb1d21de896088931cc14e821d825d9fe4185f146af18287279c4a29566b9855a1ff4b2233d13d2feb660a8ac729648ce64f52e5da7d7309)))
(k 8 14 0x11d838f7031f6c729e50972107569ecc18ed244598e4e82fa46ad88c345b98e8691d09986a3b4f2628da3b33091dd662b0c2542f9073698a35d96e0e731225235f843aec36912bf2de0642412c6198ab49d08b3694913512a1638b71528912777a1a15a5ca1cf7639a72318e1b42bd7eef1f6c75c83194f8584cd3e6ebf54cc417f31206e215e36cf519ae927424b9638b888a36cc606c1888639a410f314c9441454b40d1610e8b3bd76910a721c53d244dd7f09c889323a2f0e68184b3718e8798a1a9ea845faa44f452a4942c17c90722c979235f976ef142c71722fd1610f5d0c114e775c95a450f156942597791b085ae662bf28d532913d4c57e22c4c6122beba456082a57f3181854a46bf868aaa1c77973713cc6453756cc4c163c4414948afcc705fa4662a98692346ca4c744a6630950be68a65)))))
(br 134
(br 90
(br 93
(k 7 12 0x7887b5196f2f1f678a3a58c6c51c1c97907948898ea9a550a92651241c4860eff1323e4712c60f094a9cc25c5714f079490110280c2497bfe3a7d12a3bd3d2c4a30f91d53f435b818cb71de4e96be423a715b9b41bd325ba265e3ec429b44aa241c8a3539a6f98d858a3a6b8e41c94eb71574fa1f2311d389622564296bfe0e9b)
(k 8 14 0xad13e27cee449037f9cc4756d38a0216c389cc7b9edfe57d1d899f48e88e9d49f3894728e711ee5897eb64762647481cbe029b0e95691211f031d258a5d36ab1d22b4f926ae913b42a06792c4164dea34da9c98931a6815e36fb40446d465b44b85b5974bc66a2b32f41c4c51b78a06ad0a751d363a43c25dd284bfc22dd283c0cfb94b5c9190735d2ba6840e36225015b92429d6e8da14524f7226ff98aa22be02ad091c2602e99a842aab1b0b757cad017c889c3c3dab45bb5d0907b56a1ef7286ff3e4849036ba1f07948819ee711f2398a37f95e13ea59e4a356d0c53840da331569472f131779f2214b735842be5471b1362633d3c91b51a43078eb4c24cf95191623b2740c4fa03093992d29b1b3fc4ae364096303405ae1ec5885693f3115d7c8195c909031d3e844a8c2254647c6cad3a55ebf))
(br 74
(k 7 14 0x7ca0ed70557c8da99106539ec2e30945e8a4242469b21e128bd152e36809e8af91b532b10af4c8ff3d8daa12ba222ff26c148c3812a8f152449e2221c3297088bfd0e7ba283aa1caf09758c1c38c6e12ad1124b8fa23625d62ad84884a5c7b4d8ad1b420d5a8957b1c508b10ffae9f66701b5434d7fc85034c8579231b532b1286362243dc8c21cc2f90997cac6220af3ee467cc444395951623012c55abf)
(br 86
(br 93
(k 7 11 0x1f2779069128416ddeb11f6475118390129280c743bd4e4be9e8bc44f63bc46d163bd8f1d32d1463a5a222971ee8a24745328a71f6af1f29b11144a1cab3508b4d88b43858a6a63d14e2152a3222bf4190928a518f29b0895fabdde7509631cf92a522116791ad360e31d203a11175347d0e85)
(br 95
(k 7 12 0x11b779f7230d754be43bc80885c04d788cc4be2a454a4f11474f621c6397cb101ecb311779f7234fccb4508b2fa260f50e1bd5e1ec84cb4ca1526bbfc7dabc50a025345222a12872acd43bcfa17828cc5522228981899227112c6aa3ed2d9a88889f9897c44e222a50e6b9ee8a7511b14e45cc4be3bc8735cf685)
(k 8 14 0x29c41a7c1235b2f94e23a5b0d61ae22589968a2029b35e6a35c74aa43d8f27f212898b1094794d8d2973a893126358f6d70f29b2529142b44133113ee469f848d74972a5f2113949f425d832227b1953657cc425e79ae89945cd12ac748e888c7509ae909344c0c44aa96d54ea4444191d3bcbf2309b88878cfd238e9ec89ab23bd2f46e3a3c5318899478891c4c3bcf29b2be224c96275a28e91172ac742c60693c24939f645abc4b91368861344a1849f69b9a825d171325eae91112ee91eda27da6c107033de5225e2e7da450ac7)))
(k 6 10 0x16c7b6b9fe4da9c849224256e54927222fb2655ec70a12a84c84cc74cb554d49aa267e46ce92dc46d0645a664613250c04591d444546223274c96e652c22beb723cba4744588cd5f2bf))))
(br 142
(br 90
(br 120
(k 6 11 0xb73ce2610b5ba46a69c45596ead3584fb5c7d2e90107645a6c7d51b448193d0e4a34d9012b572bb)
(k 8 13 0x4f9834938ab411baaa148bd450240d8229c5dc1c3bd024fbcc40b0642b90b74b85ad56f32de7e608f30a49c56f4d156c10839deb7389826b1fe398fa5d908839c41aadb4b2073d3c893cdc6b9567129c39bbc4fc973067a4fe0f0351b4418e921f450d1b5f9a651186620f22e8e6ff13e52cff44d6e7d016e067928d5a9b68be452c93ab5a21aed122d8214656b44918fabb0a368916c1b591304daac439ea266b3dc16c8b60a8f121f47cab4c10da98a466093f182b92469b35cf426d760d69b2bd6e156b92bd83211a21ae4f6095aa3a18d71030a39fa479d3889b56b44b907d1aca34d9aebb0bf5c9f235da22b46bcd457d7d16c1979452933d28c978c17c86bcfcd368cb469ae210abb7985caee2e2253321075988bb9782074a5b27ed2a8a711829d9dc0e0f01))
(br 66
(k 6 10 0x2063050e4da2c9f10399a2ec70c14593e3a58f5d202989014b8c7608acc044f98ee94448a18ee904cd4263113a57e5c8ae90e8b45d8e592023199110e84c8c43a2d764446f45c9b2458ef9)
(br 154
(k 7 11 0xef45c5d52e51b444b4a15d98e8b172509246889b639766126230897185a21d3311114593f012224fd56ba202689c45d9844914625cbe1250e57b065a5244beb3014468a4505cb46da1171198898c4543809019683068701a2aea1832d749d46b8ff2be6e438b7304305a226d8f4b30826e128bb1c63855a1cd760a46d19387cafcc718ec1818f931c7ca2d7655)
(k 8 13 0x83adc79a26c71a218f71284d11ac24688ef18ed196851b4431cc23bc63913a6bb11054517035f94b2229726698a7b036389117e8b31d76f90c70991158e5dd74d198851da2968b942d4d50ebb318883bc8a688b9128d13cd76021a2250d1789552d748c13dca3182425764ceba968bb5745da5255344c1ba8c112be4848d1be8612e65a1a2be8ca3114661ae868932449735d4b44b110f36383089460955a2e9aa9d46887d1884a18ef3043b45731110179cfd2e0f377c46462ec779a3014460e142304608c603490d648d8e4250160b44aa1a349103998ae9a391aac44f11de3bc5f8c6ba1ac87688d13044a1795cb44313cc04eb45))))
(k 7 12 0x4ab04d11ff3529a748e94a8e98b85a5d224e27cfc8fa6bcda20f35d9729545ca189fbccfba58f76846d57e4ed1948c1242b91dead2965b98252d131134ba6c44dae7379b446081eca2d75f5a258ba66b09055b69234bc7792ac13a57209790a1f3f1e7230516892177b0613010bb83814b80d15830757856a03077f8c112779b442ecb7a6cc468ab612f9))))))))
(br 76
(br 102
(br 130
(br 98
(k 7 11 0x6f11b8392e9f1064469a4447d1762a4452ea915222ca92867e1161f55c1fcaaa14483f99ca0aa4b58aafc0fe3aa250225c25c4b934837da04ca8833cdf6a9a2d420de7fad2351fa79d4c0765d44a0e6112e4964286c453ebb111219361492687f7d8ee813fe7e0feff4ec958dc6926c5263e4466e8997c0dd1195a267b8a91335c204e2478ef253f4358dca087790a6622b21436227e97d2eab)
(k 8 13 0x13f1fa57a5d07151156f122e81c283dc0c58b1e9218e7b136a1cfc45c1e42711025a89f5794e103433f49b10740d65475da24484da2a52e29c53abcbb838b516b5b01c9029b15ea7368f73f14e5a89b2a48b57c1ce20769f92e1d5164fabc36a16bf095c7d02486a24daed130d117486721563a03fe2a6dd4816da2429b50c6a20e3ecda5a881a19fc8198e9b1152fe0663bf49a3fc23f6d4da1626d0b204ff4fc84958896b93e22a36cdd770326e1768124e2a2ed2ec7aa815f0b8d8388815dd0e5f3f09f579770786a8423d2645497888d729c3a9529741d621f71b0bb25152972367d89b1372f495124bcfc446be4444fd7d5285c5427e4225e4bc034b0c671a189f22d524a48aa24a185c1d5ed1))
(br 136
(br 60
(k 7 13 0xad1a3451a28510a22c94578af22868d14ea42d6c568d1428b11a221aad1c9fa75a2aea1ee7f1d243536434d138d0d0b928436d2be8b4248f75687b6513e750bf569767b1361c55e50d275d9b52b230390898e55b0d0d12f8bb3f45b453a8a2ae29f3a4d1428664aa229b45895ed124e81c364b311034d94e1364768703287175d90d57c1c4a89b5d8fb59c7e8f3d2cad5f15)
(br 120
(k 6 10 0x5457725085895a89eec75693d50c1c61b515d8959165b1455f2321a0e293c368a0afa19c47f0af388d64a42a5c4d84fa6c19d2b5122d763a49292a45892d2cde4bc355f07)
(br 160
(k 8 13 0x952b44aaeca2945688a93d92536cc45bd5e12a6d378e94ac5d9ed0723093b468a0c4d14858a15a453ecf792a5c4aa125591b12a9f485763455f150fa0ab40e8a75688d1ae857c94da22f453152512a92925379b6460c568c84314579d5a2430ad2bda26d8a8af15aa891424ed13a68a7515f151565497522cf73a8fac54b8a4a287568868c94da14f174ad2127a494de6d9187bc94fd5143167a7ea4b231765f98b313d868d1454b143448a7d9ef254b931152c513154ab47db462a1506d242af2fe4a5e415afb57b462a45d2124240aacad03b9768a2067a8aaa58a51)
(k 8 15 0x9291d496623692b15e84cc457c545d843526af2ecb6559b45598e425767b1561f55e84a5c6e0a6af2c45d8d14355e5b2ac2ad8a425765f9ec57ace2ee1a2ee2e63a5ede494a298a928555b455bdd093d8db3109b7b9fb2307d3a8f792a5c5d92b57a13154f88baec86abe0e1273f61a434d1a2a14368fa2a44de9a6d205d204dab5f67fabda31508b389032a8814357e2b5533452b57c94228454749a4288ecc54d2a88e9348512e8399c86956a231cab2a5ee12b4baacbf4eb14a369))))
(br 142
(br 90
(k 7 12 0x485de3bc7ba4a84485433d4941df1f2d230d75715692112f554f54240c819df312072544bc40e6aa9e8ef2626d5691208fa05232295b3d2372725ebf1e6ab62c543c64641ece24831a24409c4a109f289435d957033dcf613f90cbca32a290c1dfe50c0e35178c96570d)
(br 98
(k 7 9 0x7b46d15062fd0614353e2061aa7a8b5f8f708afd1033c9430d4558ead0de21a511e58e21a794594920457e7a93c5441839779ff0d508868d43a4a2435426121a42cf53ebb1261a2e91d33f1fa86a04f613ee93dcfd4b9173f5033fe2aab)
(k 8 14 0xc323b48f19ea4e08391bc45122c944c5453c92721b45555e275142284ba52646acc54104a0ab4989c44f5275681ea2546551e22261aae8d64a28c0ce413d88b36a847886727d4253a250a1211c512a30a3c9c35788e2ad3a8a313136ab43f4558fca72a88aa13a62abf028c3424355288f2e90814f612485d220c3bc825148a3bc5f6320e9cc861aa14282f9469b2fc4fa24711fa1e4c293ab4ea5059528c86936535de7e9bc388a32a90a811022e8713c8535910d779fa83d1c56a1a95c8e4a1de35141aa9d298a8d3d0a177c9e2abb08b0f25d0da569a293204a08d1749e21dea74ae1a550ef1e32b86a121e25d24dd235928d1102284ba4d242008d2688943fc22504a12e83cb446d568d420477d05425266242d27908ef41da2558a898ab41c4727fc34436864990d93b44eaaf)))
(br 148
(br 138
(k 8 15 0x9515677083509a24aa8c505fa79c9c4e51b85a122acaf15a849d5e62d4c723644dde1225f62afca7818a4d05fa2175746d2f1a297aa65fc62c4c731a8bf30947030a128bf46298e23d5ef3c7a4c20d76578afd890d2bcc53e886aecb58b886bbc86bf57e24ec505577939868fd938ab3ba849fa2ee93450242448a1f0329efd0a998bcd277d0a198877a84625861a3164254877a8442d4248c349512f86a0f21379610f22a4a230cc428a8486c85261e4b5524aaba4838ab3ba4ea140d6429f0b435de435fb2321a0d55a0a177d250d7e8aacdca79a30d9782133377a42bb10b688c251abe0eff)
(br 134
(k 7 13 0x3a4ef142fd125779ee7eda41a36342eea1fb8fb2a4a3f43153b0c9ef631fb0b4852e18aa12cb513442e75d426c268d8cb28fdb4c2c629df213dcfc7b82e93da7b15fa156c52d4b296a6d18a0a7b1d65265f4de7b979472b3915a4b592cc449dd213725779690ad9896279285fb2308b4ee7e2d5365194e31458ed22ed1c9dbfc255422d87f26d4630a05235d87fd542856536a5453c94a1ad55f07)
(k 8 12 0xff40ca68c5288faa1c1c7fa065b4c583cf418b0f42de621ed08b5accc53f81c94988899ee0626e0e28491ba531858a6abe77a4f0f2ca9fa9b031214d9df079e91341d431a2988bb83a06ef1136852643e469b92bc45096a2caa69ec5ac1d2a123aecc4812b416d3dd85029592c24b6a929e8a6a84da4f4f652474a16ca03cad3a5491d2851e2284f695a28791265fa844fe1f4f0f33318e54a464b931858409ed238dd058a1750ef98a4c57a075a450f1204fa6297435f1eacd964afd)))
(br 160
(br 138
(k 8 14 0x4dc9bc6c8d98e12f534855f252aa2544ac9d3d5d8a156c243455a1524c696bacfc93c5e362bc93c5c419772192bec55dde1df7d9b83445d9f655b2d549fc3e4a26ea916b568a7285315dbbe5f030d1568bb65c4f57653bbd2797bfc24b2790a2e15f254c56b85898bbd1784812a5563c9ca931410ec72b2ef93c26ee1deaf212bb3988bb1454b1c77a7ebb2161368124d2377abe1ef329298846cde52696bf0509b45127c3ce4e9799ec62b3498d916bb1121425d799954dabdde27c98d8c254de7fd545dc36a5f63339334593d8daee0618a5108192a242541540d2436927311492a655368834081b4aa858efd)
(k 8 15 0x2466292b4fc89a5c85c8e8ae922e08995aaa4c54d24f2b35f429314d77dae0612351e9e98bbc1dd3db2921a6a6c4c5a149a8f27878951792eacaf329ef70d71afa149ad7033ec79c2c4b8a722881b282b21e6ba4c87c8e9a2110b48e9a17681486ca29cab20cbb2e8f444a460fb44956ca40e9b5574c942b52e24e624ac246295587891857c9e1e1b49348e3648c27d531ba29d42c72748e1e52636c5988ad0f456bbd6505d94277d36aa95848438ad22903990c52e8c522d243da542282ecc53fa49024ac6c6b5024ac2e4afd))
(k 8 14 0x10d0a11761b0b3f450ad455131215552d61a84c94508aec95fa292908fb2527aa1848d12b4f10ef509a2852923c9e27586d942fab69c5495a83da842da710619fa560e81ad68a2d523217457888bbec42c9ddacde2d5270307f8b8de1af1749877c5d2351e0e12649e5f215761ef192842a841f419cfa44a16aaa284ee92a162cc5fa1421c4a12b56a10790ad483a852b3d0a3cc6421e9035aad216aaa8aa9eed66f51e7691c961229210b5b67274abda2488d128da4a4856abc1e9d42fa755798b39585a219cbb2160c57655cfc1f72b4e475578a4748fa36946435512aa484aaecbf17f3f12a19d7e27aef315768b12b4a93e3aabe42b5236b195a1542abf49ba49494a87b526c22556127b392c22b4c236d26e21b463ce4e96890b3a52f0bb77a170790a862b4d))))))
(br 98
(br 127
(br 93
(k 8 12 0x21c34c4dc84d643e1421c71ada936f10643afc1f4d61fd07304f25fbbc2a27ea1a91a0d7e1742e99cfe12f21d4c8a95186a426343aa4c6855123033bca97e9290ea5502194a0b5910554a461a3bc43aa4fa2bab72d49ea92839fa41e1b231ec3f5f2ab8ea04908894560a091cf6a26b2a233afc86a1dfa4149092121cfc9099dd221c4de0a4dc1721ec66726e1125d134ce224ab5110e82b4e222427799c99890cccce21d441f6433f83a7c31a3ac147c88783cf4ba17e9f3e8a1223510f6d30f98f93667305fa21c94842c69548285a284aa3cd645ad161a95)
(k 8 13 0x21d5a5aa5c2b6069b13e26c43a1642d3e4dc452f548ef13f3d1364fc54fd56b4c216a9418b612b5485f4f841aa4867b16deebf07f1f5063046739841a5c1e4e9818d11de4e7385848a04631d23c8ea732aa40c97858850fa9748e56832d81dce72713e1f4919ce569dbdc868f71fd3e0ce3b05a9f3ea5cd61a28a9134296b0309f42922f74dadc4287ebe447955a62b67144c1e5fa8897d2e2dd0f13f2f9820f6b08b443216066710620c42c74430ee4a9ecc1338b6f70ce4453e13afd3bb4c38911899d2828833591f2a50d2e886a3ed11dcf27f3488f13ed312a3dc699dc755a83bb4cf227a1e4a2f9077819ee7b4299c5b1131efa30677bdae3a2261e27cd6114269dc813c9fd36ab))
(br 137
(k 8 12 0x8d8b781c440c68b8181dcad6e69890a2cd355be45aa3687c1421a5b42c8d87ca5d16ad63856c3422d8e8dbe44e553055fa1c829115f82fa2c8aafc975684362a6089749e162b5ba445f88da0d8e07b4bb4c20b1141afd520d13fd7d2f0f93bcbf4187f49832a4c831dc6c4b927399070b0fe46c76408c66b5b9f45693d051b4a0b0d22291ab58e06748c857c98c48a047c82fbdd058fa5e1cd1ec75b8a9222549027f2dd569b)
(br 107
(k 8 13 0x17695177254753303ea633d90835cf52112595afe3b0324e48e422b66212f99dac99df63a2ae4b172622db4b0e24ac7c5bc95f24f4948658ea36bf24a958185bafc609131b12b0f42e56fd0fa569312a454a542672f8fbe438a5e5052b2b7e849df24fafc7ecbc81c863a2064848bd6c475f260cdc5ba0f22650a7afc87418f99b83e8f52b55266152bb7d91b799fb419ec445a94d93891ad454c46362444bd4487cc446e6311535fa26285ad4288cb110f24ee0e2ecf64bca42f97f56cca1e4f695c7606494888d31f040e4576496964e67a97c9df30d11d458206370710337a6cbf23a975a94d1a6554747cbf44bc3d561cc3fc1c26df3035b88eadd4712e2d61a2262e3f5217ca0417502225561f255105428b10243d5650a557705)
(br 77
(br 142
(br 146
(k 6 9 0x2cc82b44829d22058e68d74599ee858b72cdfa07ab382d243c868acc89828f788c0c988770a311345a64c47bc44f6f91761687a1ee31acc88a0b6d1c873222ab31cf634a4c472f70bba8c15230d)
(k 8 15 0x155236a18b3978f9438f9575417bcc45448214459905ee2dc493c90f0d08f885348f71edc4879ef2f59849c7a7320ac706933bdd6e434988d47cc9c90cf490c45760ee7f5582d0f71ee62f927ad110d828bb439d34d1ee4c50b3c9243c8795d9ee4598eb65f0ee2acfd0f2ad1944bcf39b18e204b63bd64a21e4b733840d3148adc7e85a8148e862cd26434fd1fa82ba47e8b31e9231bd5a7903d59a1c760b32ddfb692461e56e559dc2cdfa978bb43915829ef1f0f7599561e56e8dc349b490d63e5150d6d20ad7cc567a31e4e1ee22e9ef9346223e4fd176870c71e93d3ec14764c482d247ba0ac7484888615094991915ae89fa7be409f3bc560a79b449a0ad8abe4a5a5efd18ebfa7b0510559bdcbf3701c88788b1c74aed5a1eee94147c8be795b8f71fd5683))
(k 8 12 0x88be47cadcbb0f988ab4282b6df4fb151f2446da1ee43c45150f9b69f5073d0ea8190327f5b1665056e91d748a11485a2ab30753bca54da48873dd5210f0716e3bc6c638f648d1ba0ad7117cbf42d4be2d64a5742ce5ea98ee9ebf4f93c844493639115dbf50e2b692a37117bc344f454a9b1556859c942ce7e7c9e7153e90307f81952ab2ec8a895338f29f9eeb32227492a4c4f29f89786f413ee36c77e8c740c262fd3c92a0f632e45f288924a792f7d8f788843c94954547b7c8bc198ad438d63dc9512a4d2b56a50d361b27))
(br 72
(k 8 18 0x444182bf3a60620cbb5490210f4f23cbf14b49a470f47c3dd5240c4566fd0fbbea9a09d4d568a92965369295a7eb37ec543cb222edde4bdf6286794b812e412889792da6222939110a41a6c341bc3e3a62230861444d6434e24c4bf8d13bc145748a524c18aa1a3f5154344f2311e10e770ca611494797f272681c85e4b934134f6351dc7b881a93917e9d25122a74a1a652d209d034bc2d8fa5321cef052f949564bf77a0417c63da46a1c45f3b90f3f5033be4e93256778ef3a5021ee2885139da61b11598693a4348fd5fd042227d59843aec7b55541639443f5112295d0c391869940d61a0be3549c868e6462d28b379e55a20c25e0a20d7e74882a5c3ba0c40e0a749cc370b11e4b840afd06344ef4984297cbf17e47cac4bced665b20a74aed6f1d)
(k 7 12 0x12727c3ce4e9d83627da6276673ccd60e601c44f618581090d06228295b25d333299d16b307f18e8b1421f26517516198a88b1ef450f2a28fec74bab4978f91f2f33790d20f235644bdf2829bcafa5e60a067a43d0d1fb1f1a4c222ef93f64e2aaf9436221bc7c8f337cf4a0c9c145f3115688287f40cf428a0a61133495f286c453ebb))))))
(br 90
(br 96
(k 6 9 0xa6a54f9404458aa8088b3fcf911fa492180c24e61b4b322d5e4852510b59a070144c740baaf9e85d2bc16a263b15)
(br 93
(k 8 15 0x22a714f4fe9520227d87514ba1e83d449671d1de276813f93e5b83e5027f3a4b11e8f92cc890ec344c62a8289f1fc10784c35153fa5421e849fe1a8939bfc5992a2a27f2dde284a02485430ff0da7f4a912d32de0a29a7fa54812da2467f2169a58aa444adca694d2122aca60680c9e1a17c4064e69acc28cbf38871405420b783a8701285128132a2b56969a2e3ad70da1bcb7568349fe6d8290505bc9cd20caf91d34d989b4202794592aad9284ee4220e9522c41d2a5195cfe2768fc1d3eff1fe58441d2a4587f84e9522ef74d3e4fe10b4d0e984d0d3f2313e3686d44adc7c8da0e235043e5e1fb6d4c8d92f77cf516212e9415126f86830a244f8721de895b882a7a8b379ac5093f07c7fcf51627c379b4fe7928e3a9b)
(br 95
(k 7 11 0x13927cad2267541419d1256c742ce067d895808ad1123fc832124af12064c4d3292c61a13a40e9a892cca196f3f8283d9fc3da8c3791b85a2e3ad707cce4869f2f150cfe4a4358a14086b31be4809469511e359f691ace4e484909439f92593acc449154592a28c37c9c80d2d670d8591d23a4351d51ce48aa3b1b09549875458631262d22b093fc95deaf)
(k 8 14 0xa6ba4484579353b010af599362cd1b41d2a80cf44a89f1019dcf4da4c50720a0f66f415d280acc9098d2e8551067aaea54ad6b84860a80a549f3bc27d2a80be55e14759a473b21243d1212703415d238880e04839019dc267a2022dae9b498a02ad4dc9498880c24e62122ed348087fa6a0b3d14177ab55e20b7d20aff48c848d26d079256823fe52ad4dc548290703c9b436486da92a6c077908da9b3fc2f8394b929c6024041e6127f9cc8d876358ef4786b3fabc808f71e83ca4cff36a6d4240caf16641e0709262a48af36c555b1d))))
(br 78
(br 130
(k 7 11 0x89a3ae901f1dcaf8ea261dc1ad66369f4e96bc9492a5690c043ba1222dae3e95e2077747c22e06d703e9af2581c248585678952af5985b8a48487d2456e7e9c42a4fb0d243017c8871ae3e843c7c6f8ebc48990e35dd22de1b0320290a1a8544afc2a5f216e7d22701434971ed1e20684a441595242d2651abd66c7)
(br 134
(k 8 15 0xf142ca921e16d1e4b8df2715285b5caa969554ea52c979ac3b49d0b92abc88923aa8b31662cc7b2740c52567911dec28af2862dcda44c767e49e4755328f10888f6d3450779956636d54ea19c8b11651074c05aeb30fa2ab21097c06aa78c75ae8942832d243c64f4d0b716ed778c742be9a8904ecb67b947271461d69a3ec752222dae2171d2171157acc46d0b230650f222391328ae4e1e89c8a4890d23ed85e2f992afca490115b819ef5d4268a4291110b2f40e4a0cb2510e9721491b0a7c94b40c979290ba53c91129a889a23a4ea42d14acc945482aa447d9290a5108a3a90a79b4848dde7ed941d47da464e4ee134d29a48c778cb2757a2711065909224bc85c9d09808552448781c76aac7)
(k 8 14 0xbf17e5b9b44458ed10b3688b32bac72dc93966d132d146b832914d1a29113c6aa750da07d54512919144755d818af80a126d12732d246b8fe46dde2270346d6e0fe93156b751c3f95e63084abd26b393be57e27a49df2d70f2af6891d23f1345c10e6f2de4f0111f8e87b44c3d49d2257c443c951292f91b4cb0963c945195e216b340cf96b9fe236b284064e6d8ea222ce8a65202749d4809528523acc881d442460741a48f115f1b425f3255f9010f91488244a032560888ab4aa9551590e21d2f0923a1d488a4a3b1f2598ae4e54abd8efd)))
(br 86
(br 146
(br 93
(k 8 13 0x3ea6e7517e4523f4921225d5e4dc34d2927979620f671535ae0be7f5792f20d360fe7ec8ca1c450ef90450f30d3e8b110d328ea794b879127489276bafcf614338974329bca48b4d351d86d155f093a5c8b1143acc4446107f5fc24588406b27b5fa5f27489592b31b08a7ea4f1d10d3c91d32c250e0e5111fc2ccaa329e536c70ea0878ea8af11948a1bd0945692424af0af1381f4f4defd25e7e9de88a469b7c8550f29b06f7ca52fd23aef86a2c1d4f24446b2227997879195624041e47ecbcbf598757ccc55e1bcb744459abc2c547378d38896e9b93911075889e4328b79383ad747899e232f28ebf0809c4f221de23c48a404cb3d8e9171367eacc378be9bd7e5267b03127444e243be5ae6d09199479222aa8ca8784880c24a289c515e25d21a1e61249e8b115783f97484aa269c8c3fa4e434f255c45ae95)
(br 99
(k 8 12 0xb1162bf0f6f712741c4c4453d3dc7a0e25886eaac44ca08b1cbc5031a23d9149390b19e22246392b9963a08594cbf88e3e86a2e26872263dc7910d30c7485c4c1592f21cf7272a83dc44610563dc9c41c4caac248a20c21c2b59c2c41bec186268b32a4412a891128f2d85b113111271c5f687598f11113f92aef2720a89ebc53937bf41e4c244489d062b0b45abc5054d8091d196122a68487d3d3ec3dcc2426a62031d9e9f6391ee29a09a991d44e7a7d89e460fa9107d36922f70c6328ea795b94307f7b9ec3198b5ac7e3dcbc105ee1ed2a2b286256aa18527a387bcc44ac9e0357018c43819b47f43889c0c653c88ac25134a99e229b)
(k 8 11 0x1eeaf1036b95ed308788c2c456624548a826a611d4595e551167a40c4588a6c1ee6b26d0e24443c45593cc9c07c97a267bc9d226b83ca6c3c8fe6b578899f4d70fb5d5240ca3ea3d226bacc6b95e9f1034052257b45a6b7087338339ec8f7b84986f33c0c51e4e1ed6623e06f73683cd3c3be231d44c8191b273038ea268708199cde3ed261670385b5d1627e8490981be421de280909819de6d22640d0e1273f40dae8b2121edae953f849cef368752126d17c894aa4c2d856448ea24f0b438fb42d1eb31157e91b8590d77a2d5ebf)))
(br 138
(br 95
(k 8 13 0xb31277c8da7f31c152835dbfc8d9263dc4c939d249e222a6505527eaec5492f81a668b7f88b0bb3d49e2650425574445fa1fe4ef911f919fe6d8ea1c8690d12afb3bcba24ef93bdfe256a91de95a5446cfd8ea1293be6220a921d151d116ef2a643c9d0b918f90da4a967272568dbbd0b49abc3bd164e50d3c4da6392f3e46d0db6d0e41fd5e45aa6ba2dce9116b0aa50d3e6521b54e21a8b10645aa46d29caa1113f5f28b05741916a924e49e3a6d3288b10b4598e3125e116ef42e464996e6d2467f98e21d5e45aa44a91)
(br 99
(k 8 12 0x116af09fc9ca9488d357886a02a4c8c41a03114dba4ac89b1c50b5b9011f32f3ce464ddd20c67d12e48a0c859228b2ec4c3c4651bd160fb4a4eaa689c418cb114da54116ef42e822bc4a95341286b23f50b252458ca2252b59378a124f4124f4d0db1d0fd0ff29b28a9a683e9534d0b44a3285446e4e24f1d7ea166f11b93952858af7890b50976461de197331d0f98ea4f1b0a659abc12b4d1747a32c262287)
(k 8 13 0x11122248d232711124688a2c914dc748590b2e90742d2641cfb8892742e46af0d642c1fcd67d7f855cbce923713489034d9133a43c9d29b14d3182d4f87f1d9ad5e1e4404c61d9524fabc216ff2831368909369527d69adc57857cf527a094215e36be436a124d8f6b30654da2c9b86745d017ca1a1f2af2dcdb2f3583111136acc28a02f943459888abcff2e82cd367f9b479be63b3d166206b2cc48eae30136848d373d7c92986cbcf208b57936b3222a940dd23e47fd7c7caca8ebf4252632cdf32715e418a0bfcaf28aa459917369232b69ea5f273f5f20e2515489491a3a49c45bfdf2869950e088a6cff27282406463e47988abc47e2238bfd2abb)))
(br 142
(k 8 12 0x59bf459d745d9b488b442de7a40e22f9116689fa2228736d943447b748939b4f95f8f924ebb3450e471222fcc70c8c7308d12dd2e1b4f95dc8ca8897c9ca4911a8a4463986ba5445ddac93b45092a88731c78afcd136c343c46986b691e31117e979ef27578939035bb44979d2bb11640c8649cdea5afdae1e4b70ca3a5e20f3112de06c71d23a46a93a22bb4d937284f118f13086aedae31c59aed36e90fa5783f916d706aaf788cabfaa9d483850c048a31d51188a4acd232224d92759aeca3880bc69a5250159889d3e46c7869070f391b1c3ca06405039e90393acda215163a44491492fd6626c5ba7e972a2a4accadc8d8f0d1665b8c712eb78889731c81ace4ed1328bf0bf80831748bf22701ae914598c74d95e18e3526e03491165d8af10159a469b63c342dde28d8c29e4e99380e46a6530a7988b44eb45)
(br 134
(k 8 13 0x18d2235d06b459540683dca914344aa4247da1351222fd22868ca484be45b7d12754652a4d942d395229693c6ca2e8bb176512ca793d8793ecf1918bb839771c4a72a25112725ebb286c7a78d78bbc463a869a344c70715992763d94388af2a56e4c57e0c8adf653ccc4b363c44cb45093b52a19495d18e44dae2ed5e790c793976a13c662226552a43fcb177ea458c2469aa8d72124d95e17eaf35de34d2262a4ca15ec72fde20bbaea2f312c659da4f13cc468a7507f2088ba2a1222d0e44459d1509578d24a43f62278d55750f2aac2443aca2872f2d291c9e2222271a6d157622684a1c918aec9d1388a6d8e95)
(k 7 12 0x11446c5f87e6210f46e4f314e6822ba245f254afe22446ca223653a4548f15f884afc91b1e8210ec7889168a65127579ae2a6f917e46c8dafcc7988c72c61341077abd7e58c46aa0c7c8a0d010f198a022fc635d0ff5faa4284ab54e6349a29d488929113ad22291e54a2822623554072abeafc2255e2239584b1c8a4a410509a0d5431d49948b388d14ea95)))))
(br 74
(br 134
(k 8 16 0x12715e43bf51b0633395e20d16b1075b090e116754055e1a5057f8a32227fbe46d48daea90ca51d23088d547a32c9c246f917cfe439235f95632d155e087aa8f4f10f12f9f2832ac94995ae11190c15fe10e5b2ac27f232f9f2830fa292469d88326daef1137052122fc877c8da655894d1ec6d123598ac8f4f709091a527b849f40c7273bcfd598daaf50aec57894bf4439161d65282abd664441f475598da1d4ca5fabc36c4d5222c6d0fd1b5430944d62c7)
(br 126
(k 8 13 0x11b252d71e6af3fc2be561f2af9e90992ac448d2779894c7dae4543e9b4a68678f9edfe3bc9ebe612a106248c95952b3095acd4258cec1663d1d4b61b56250c9d5e091d3505bdacc0bb438e77b59a7eb184b1ca091f6b95e42484c956248c59d1485a36d709f8abfc3693d52501a68bb82c2542bf24ab683e559a4bcd018a9762567d17488db43a9e680c54bba293d27a792843c8979d50fb6aa6c72161cc49cacf9158731d8d66f2c64e29aa1039dd4aaa2d248f8bb11404398021d4de8fc95ae504818f98ad25fe101aaa4a3d057d25013a994948a4d05293a848e6f5518e7ccf501a6a8612c1)
(k 7 11 0x284d1216524ff549a220345176ff44ca13467a5d22651cd73ff1a3fc4226c43aa45db4f022ec5db5cff2366b9ff81a68d11a38101a96d533d34859ac4bf849b45487ba28b184a2634c2d88096c837faa4a15d87faa57e44da27d)))
(k 7 13 0x1f2d73fc869f23be12424fa40c8fbe46d6b836a6eff48c814daec20446e2ab74db1c1edfe4750e6b8b71eeff424dabf07d5f843542bb020c8e1a77afe1207d5da8491afdfeb114e4d90d3a63620d1607b0a4f1196627d3a501166a6b5c45bfd7e19cf749d8ea9)))))))
(br 88
(br 102
(br 131
(k 8 13 0x8525c42c8f8d9cc6b088b460a849053fd118c952a307128c25c829c51e519dca98690f1be064fa6c4352e28492c0dfa13eb91163193ea18c95727c3a88717cfd3895a51c3410f2f1f93f034d838a6ca307fa15424da7c4969a496b24a502485fe9777aec888ef24a86952fd3381d5a2830a9344b941a5c8b08b869dea105d872516ae8b909570fb829fa812a61a1d48177a6ce24143bc45cfc9e1cdb440994ff0a1909a25108b16506355183e9428b1363ed5245c343191154890c1632d1092a0e765365279bbd1eaf047abc2e8de1fa9f25876730ef25a8e36119419dc8290541aa5f628c3e90356877c9505419c536139229f4478db051de850d23c8fd3bd0a9f0fa9104b9164a246ef42ab516a7)
(br 75
(br 126
(k 6 9 0x539e436ae428ab431d722e4da2455a0b92e9e46b250e3051565388ca2d0929dde4f82bd2c43a568b63a142ae47c64e2286c72ad5a75)
(k 8 13 0x49e6a9489abecef9fa630d1294fe1a5c8674ce33051552143ee4e95cd52925229e6b3f4c61a1de299a27d94f0d10a28491a14779f6759ac2686ad2261df273ee1a18efb3be1247c214e24dc14f1129849e2ef5190f26a45dee7d88bbecef98c34214c6af9562b67694c24214409099aa335b534e2345370547c9431936214b54b494ab23470659442d36db25848d12a492972346b626ca99fa04389529382bcc2158e4955a49c18f1f5ca14275318687510b1949da28f1e6ad3188f0ead143552125479e651b4423e2685a6291c35214d850e5b0d214569193a90b3523e57c943468a256791a26592bcc7990d558ad53bdc1573568919adbfc968f78c9359291913b250169a43c68ccc6d09341a9cd7adc14e311))
(br 145
(k 7 12 0x3ecf142449612f324a1bc53bbcff3c61aad21a24c45ab44350aa16383eae4a157bf431d7226ce21fa77ae4495725d1367179829cfa9f2ed0a27c388fa8b1fa1377ea169f27516c735cbb5697c26e4a3a82aa4b353893d136778b92e89b38c95e6424869d4446caa687ebc5412284dd94cb251166393ebd8c78484586cd55a0a14f926c7142bb1ee11c84c6d2f45a9d0a6d)
(k 8 12 0x13ea124ca708557c4d93f2584842871a4a8455b460af31425ca1a5485f2e53e11982919a0a858e20aa126d5e495050834589e8553bf492827e3735496120854faac45b1dfa1639488da0e9365129c0885a8cd61aad0fb0719ac951e56851ecaa6c95e63bc938af7d9de3bcfb92a3c93ab61a21b254d48510a18d8e57bdc49eba59656f388892ae2494b20eaad9aa7c0d4753ca330d2a5fa09f77a9c10b439aa4aad04dd1d295364af31261c5259a851e4f6504550cd55b0d02a8ba795064a02108655439e43d9a88bc95e65949127a9ac650b110de49941928ea43429cf2509c4458a7a3845a7d56ad13e4aca714e6f17542859abf4db31))))
(br 90
(br 134
(k 8 12 0x479464ba7c1d271479469b0839f4e22162909d3197c839c51eaf03ac940e9c51eab11e3fc91cd4e23fd524da9c7f92323ca36b87d1426735e562044dbdc958ee9ec6ca325d3e12e9b1cceab71ae5347335d3e48dd21f29f0d71f2734fa1484a4d6e1f47527d463fc7f9d498c3c077829f536d783b4c84848e36939cc6b5b923748929f4af47afc4a87105f4fa54bf84883a7ca31072fc954f947093e8976b80964fc1ce28b1e41c494a6291adcda16e570e29f839f536bb)
(br 150
(k 7 13 0x1130e9b692145c368d7a5952d12ee0e26c26c9ad14bc144ec69c1d5e7fbe4254f913ed12fc9accd5e879073e5a612338b45310fa799af55084752e26997e26c8f6b83e546d1798ea73a58950da23d3a40b452e13f23de687b4479c5e4e2543a52a5d04dcc495909f57709)
(k 8 13 0x4a9d21d242b5cafa6aba6d1a68386bd34aeca5410d721642484d7a6c1cf9689f4085b6ac616ed1849fe6d9f89b1b4428d7136f32dcdad14bcf4828c135d0a4252a10a4a8f92147539c24458eaaf097849d33d2e8d11d23a55584a4e3cd169513e4a9a213f093c5ae8502da164d906db5d1d2254d2545413c4e9b68f33a468884345023ce36133d368bf0f94797e69abc47847b44bf849e282b5c519031af091e6f968a6d3a16ed72bcf921e6bc24458ea4858d243558495e1cdaebf0c181903849078283aa6c957cb4c4a9ae4844320a6d4daecfb25)))
(br 86
(br 146
(br 132
(br 150
(k 7 10 0xd118f5d2222ac650c648d0e55916fa24e49c96f34ecba49c21ccabb31ceaf90195f260a1ce2304a495421ce23e84f0fb572445224ef932916fa1f45be849d8d75bbe4bb591f2688617b82ae717cde589a595d1f31112a712ba574f934707691577cd6485d24534d)
(k 8 13 0x1c841268b930a144a8c235c912e50a6f26ac89a2690c77ca1a7d097b68973bcfd699d49e9316881ccc6ba51ca3bbc9b7c868e26521aed10ab77936f9292c1ac87cb5c9b17942859c0dae87976879a88728f27087a4bbc3aa6c22838914c114793936f9be84ebe5072ed6443903858f9182875593711206428f94357668ca722114438f93e8d11b50a3e45a22df44c622575f2750f9438f98989b7bab335aa99431cba0f9639a25d087aecd74a3e41a31148d0e348543e58e689745d9365ccd6fa4f549136f93447c9a210ef9ca8b424516479742ed0f352a82bb44688d10adf45ccd50a10ef909aacda21169b28d766384dbe487cd6de3b068a6d2e2ed0e4799c6b887889459495d292f94d74a137111a735b4d0cea79))
(br 137
(k 7 12 0x12726af73bc6ba630318e16eb62e60e31e46f1025cca3adb55712f7796e7d2364bdde5ba458e4c493a4493926459f4d75f85511653a36ef07d8f9af2760be455c24f577ca467d14642e2e54652916390311b7796ef948d7f0d)
(k 8 14 0xb722cead11f288957223413a8f932aec878957e8ab2933b45c788f14292b4d14959a6359868599ee5912f819e75d01d069bc50b6159a630d12e40d829588911222ab1472dcda4aafcada0697b1c269173286f3caedf20a1c44f93a8aa5bb4440cfb869fa1bdf2bb4dc9c45e06838fb0a897f3750545c187d5154f9ec0cf38885bbc44a44a6ca9cdf4ca53511789314a5113cc0e1a2629740cb70a393b048bafc4b8a3428ea1c53543aedf2d709741c83d06068793503ca152e51b1c20d2b1558e9f252957e8639364f9b43dcf12fc8c819a3071e23c50e31d03328d140d0a42c9b4aa5e22b9)))
(br 134
(k 8 14 0x5da6c8b068cb4e250a1c063beacb5148909274914385d85b7d1776517639694fa0d4345063e883ca9144258e599743ca6245d95228c72ec4419d1335e2e2dda253d968a1769b35cad97e0e309639315da1e6a6510b689235f8d32fcbb142556fa2869b090509b6ca31e4631df3133e81e4e25daccbf176ff1163bcae788da5fc4d0e1de59afc554ff36966bb1176991789b1d222067109369adc38aecbf6ba1417d0a47820d6ed10ff12f1f9bd167daed363fc38c5cd10bb4d8c738cc41bc8b5d98f094381fe8525d6ed131cbf34863a8c8b274312724b6120c296c24d744f121072d7ed543bd66839112caa1389fb453e9d4459fa6b88b1c8c61c422da677a458e24425a712095548bec14a2c0a48d996aa4a5712ea1d6e2f926ba196c257695)
(k 8 13 0x103439156513618e87348c207da12871eda47fcb4e217618f272ee124da1cb92acd442652aaaca14555ae8515f4aa8f15cd94da555f257c6d2ec4f8bf43bfc638c73cae66a8505ce165aa09294b4388aaa4e5cc44362153e4b5ef9528a42474d168278eb48a0c7791c493cf463976e91762fcbb43bfc4250e9b0de12e8796ae66a9507d207315d87793e43ccc4f9f440d7640d7e304bb3e8f940d368b7f9350c7143379acc42ed0e3a6863e8f926201968286e99aa82bb1493550d561275)))
(br 126
(br 66
(k 8 12 0xb30a221d2a74afc46c4eeab0d3e9071467313e7d3a4698faa113eb690f1f4736984fcd5d24650548a55764d50d0831065186c8c3bd223ec919d2afa2cf74f9b43ed3e5dacd7f0913b3e849bdc2866a6d117235f86d13f230da1b4faa10fa25d1641433a5c3584a5576ff085d3d3b4b83ba4487cd448933338fb2b598b31570f2120fb19b2a529177887906a727f25818ef10649d31819de6d5f837ccc6d2460ce9759cac4b8de11c5d848faef29e7dc0d761270f13a126151f4f1598794b8db2509741bed8eb9)
(br 74
(br 92
(k 7 11 0x9fa5caf212c720ebb1335165220e6a788bb252c7968949258c9e2c7799742ed3e414bf2ec566988ca46bb2fc2cd765f9f44b97e6f9984aec3053cd292562cda62cd8f3b51527928a9a7ec707da68baef0e950a5a82cd61267)
(br 127
(k 6 11 0x1c49e942aabe44b8a626c439275ae1299be48490943a532310e948877c91977c1cce19c8484bc261af907b071073e8e6a1464e2bb25629c9d90f411a624545a0ca632c1)
(k 8 15 0x2569294ef910612e2e9c4f3459073eaec79b1c41d0b92a7a48c1ae9a94cacc78cb041065f9184ae467d5d87cc9495c651b42d833b14e9e8d32bdde2335504896e964bc3cf35986d05f458da1b50e21c6d08391abc9f5d2ba574da0f3418eb5d609667321e42da64589f47d0b55d0f39a5d8e1847304f434828cd543986d63a7c398afaea96915f9072465d02b4cd664ba3647c3a66a8697c08b6f86a5c69be6464b53b4a494a82ef142644a169be60e673cc27945748751f3714465a2527d1cd428c9c48794f175de47c96c95f2c15dc243a5223786b07d3ed0646cdf2b3e55e0e3230e60567341b0446555495e63a443d549d93daaa4af341a1f09638731835501d0db554198111160d5656af2aa2ad455563251e4a915f90d2467d3ec2e829a0c9760a444b8ce9b23230491c34c7aa82ed664a9ac257727)))
(k 6 9 0x1033eae4233253e92e272a157909119369099ac9572c721224c839381d64e915983ac34424fb257c8489d45c8913adc4424559a9273ad3646bf24a7492520c939273e8e6b323e12465fec1)))
(br 130
(k 8 13 0x2327f9ae1a6b339a9e8523c122972cc2ce6a3799da631d1e7990918e8f18e71029ae52e31c84c3d1759ba47b2d10a1a67fa157663c3457883106355d899c2424d0ab9598bf7c9f4212710b313e711561289ba48563842b5c26dd2ff5d97e6d044e4aa09f5ae25438a5c3894627c7d81a1eb300d69ac5d0a6f10a7d5992ad35c846d42f90de489263b8712dd2eb910e285f3132767c848ace0621d2f09639090d7409c4b710348892addaeb321a1c64a35d095bbe57e9d)
(k 8 11 0x3a87cb5e4a7d28a3e9036b90784b447c8929f4fb598a2922f925e264943ac9d031de8712559a461208f3abe52357b1c92925338848933ec956e1d5352dca9212b347883106510f16bacd0abf0d759a467c877c8cf98d9192a50b116272cd1e44c425668f2267ba0640ce254ba58e0322083d849098ca5c21df23699457a840b67da783e95ef192891a5b0740e12e91a60f4656b9077f83e4bf1b2523bc71208acced4d5c68b0784a157695))))))
(br 91
(br 90
(br 130
(br 64
(k 8 13 0x1a286c1c8d8d1113257c92f090aa559760e24e9544f8a19e8c26d04e9ece2208be899f8346133d20668c762a474476370d4860ed710144849a7c8eda48aa6a41e1b3d13e616286d11e5d21b6123ab490d51a7a710e24491f2568abc3da2a21b0710d80a533f1018392e5d101b4897519c6ea44c4a49e339dc6120e4062b3d0ad97c9ec4da24861a4b4d32ee023509762859344bb808ea5d25ab48975184bb4468c05099e9c6c225c772265dc0438913226493bc344f907869533d9c89f212bf2ee4a7d)
(br 58
(k 7 12 0xf63ca7c5161a252713eb44a91360e657a84ab27e81a6da21f552145868fad12a6d24b0d12a54d3e8929a27d8e8412ecbfa29843e93ea3041428a128d122ed3634450c548991e4d9ec5f10d51a24fa77)
(k 8 13 0xf6c54363a84a6c23a89688daaf21a274428b68a25c5da7c9320889243072a8970715f9a29f2ee121ec1ed121b54221546d11dc38841e367334d1e21220cf50a9f6b81ed0a96934225ae89c346d1256b93ec5084a7d0a44aed3627c3f8f244b44d357880c4d090c2a09427c9b492a42509017c921869dc41d253c82f8c23cc950d908ff2ee0221484aed429f0419b85f248ff4dd6d0972cc4dd209f4062a9b15e4af22973890935c27b091fce23d05f13712389650142b44fa511035092e206a18a84f946d17c91d47c9723a97a73151a3077f8819c45091b1a2798aa0e8f0a6c255968a15ae095a3da24f9e55e1a25107f405a29f1013da84308613d90144d5253a3c4acaf4f889944f21094fb44b250a4c1858a54a5cfa5d)))
(br 124
(br 77
(k 7 10 0xad4352d25b650ad42cd41f5ee51d3429b1d44818e5f0d42914a69e63c87b21b354288ed3489ab49b8efa6ac2393e9a44d62626a791655a21af74f90d4c430a7256c748a0ce35c4c429e449513428faf734b14348694bd120c6853c946bb)
(k 8 13 0x21a629dca7127146621268568ab4258633d8c5559768929aa594d28697abe4869a6329a86ca6562428927d761e62dd2c9290d4f851b44898ec6c50aee1273094c750d21a8525286a5a73959590b34d21a1ee97d355f9598c95ca4f615b2543446e6e2053a6315a24e3a0ca429bca446e3a92bce2653456953535a24758269868ab4f32dd2c8fa1a92929569e61a36d24a5d1e6818ec6e127d02d9aca31134d288b8a4c7331844e36958d67d948256598ea028955879089b462a456432b03e9e6d293c6c47879c4c7609679176362d9cc4bd5a4f88f14497d35298d91d43513959ac4992e23a9325d1247aad8a24c4a502a108180a3ca690155a25a60b23cd8a7d089cacfa9720240a3d82af))
(br 64
(k 8 14 0x2730d1a4819014e8da1e29193fb69543585a558c6690e6224d214628c7f3b2ac835986b5c1b62a4041acab1d51250b446b8f793a7ac586abc3cc6d8a8c14e8d196891c951b86c2441e02778bf27d013bc5a46cc6284ea28c9f344c17989757c19e1aab17e224eaaf9cdfe1ac8f0ea20f019dc0c1c5463153a4291f0d11b358f69f6b8a70895093b5f14b28cbf7fa120b63de1289a4ebe751258090189883c057120f753052584cec2dad14861289bccfa4044f8f786b14af9273a90b24b013be7610b454d68955b44c157c745787d11d81b14358a125e2651b45258a83e9430327a3ea5ad1849211467144ca71873489f6b8fa1c52184c0c9fbde1b29)
(k 8 14 0x206206ad92bc4226d1568fa96c244c4da24c40cfb210fa5d13f41cfae91ada226c7fb4cd12fd3e1f5531509322674b4451a7c777f8d728cbf1aed31362853e790f251c26063fc4ac849ee9a4267e53662d134def0d24a5689b26e779364b9f4ad14e4b8d624c451f5468968826e5ea6b4448463a68bb55bbc1d8c5ac81acc4c54992109b1f8c6d13ec0cf38a881b45e24c41df4d13f312088978afc98b143ca265344bd46892b4798187178b461a34c5dbc5010891cdfe275ae4d8892264e946d713a509f49b3bc0c1e5360ee3ca6c9790946146ff5f98aef0522f8af1f4a10e2bf901938ee6b08f50974609e64215a4055e931033ca6ca19789326d7f29278a02611367789b445f83ec84f7308bf3b8bf51a7ceb1d))))
(br 78
(br 83
(k 7 11 0x3e43bcd27cc741e3350da4fc0c44bbc2257e60c44d247492afcc17c88526ac140bf43e48198ce65581748b25154ab0812ae3a7cb5c4adf291c4da70d1125985197481236d715228ae4156911f5f283c4da6025c6df2732ad7f05)
(br 62
(br 130
(k 8 13 0x18f0110192a44a113d89a1235c445226bc0cda4acc504f69946d7425661fc5c913809235d16428de6809226f0965c98c7b638908fda09012447992b5c2464a9e98f090c5258f6ff0809fa88dc48a494bf316bab94f944819660f67708fc75225cacca9698b926d3f0918ea12b325d8e35d7e751660e2b32257e35da6227331af611f34113625e26c727ebf34e7a40c62bfd098885b0be89afc99b4c89b1cee81)
(k 8 11 0x1fa4ec6386c041658ac10c72123218ee962a04b88b2244c11825911914771aaa4a817e850c8450c2525869d4928892cd7e6087ba326d62832ab8946be79b15021272bd1386c9459afcc13ac44608a214d28a130da286515a44cca3c9148121a237417e85a15b3d1e6ca510d65f8c89461b4d0d67ebce4a18292a82692048e88aa0dc4408f72d8ca3cbcd4d2f29ea421ae7b0b4a08f3653cc41e834d929458af9))
(br 55
(k 8 14 0x1a5554d43ce6a2022447bc9d1baaa8b1d444eafd02ce6b1134859bcd02113799a5f2c51128da063155e4d8c719463b152231c9ac454d1665d1d5730518a798c51de434869169a3f18af321a628fd79a04304c77e90186941a69e6758e8af24e5126af32569aa041c69a2e55a7588840daec50d72892735de30d11141d8af37c89ddbd3f1079da272d3dd03112244ba18f3b35ca231ceba50e2898776b8914d8b35c8e46b86bab2812a8812bc9b8e8b313e515ccf48e8d31ae5f97c29489b60b251f212e6b2cc7b8e840cf988a0f4d222f34ed8a13b819f31d0d2b91027cb5c25cd67cabdfa31cc50f7131664f889288eab918aaf82ccc888b92fe3a31c754442869ab8be4817e84767631afe1a12ec7122858f98dafe0b09)
(k 7 10 0x755991305216536060f2fd4364e07b778be9b4bb1c1fe3a444f97e8489031d24a9abe61a2068912540accf982afc599f2c10bf7c89f24ec735e3a1de31d023ac75110895f982f97e8971a448be492901156818e9357cafe1a2cc449667cafc0ea9b4bb1e0a37))))
(br 86
(br 124
(br 46
(k 7 10 0x1c49291448b444897e1fe2a629f4a711e12ec53e94e511ee5f83e97e6b1ae48cbcc607d2ac953507d7fc54a34d05d9e67a7b83b46c6b89bcc0e2d11f58a4bc819764b2135308d9c6269bc9e2a0d74b4acbb0aa3289178913a0d4c57cf64b29)
(k 8 15 0x99b144ccfa1e5a253c5426e4e6ba26245564c51394c94629226b89721441abcd7688489aef31ee0f25518e91c2a5a5fca4de3dcbb5381e64a7eb1418e267bb1c2dafcfb6515e236af2ee5e2147fb15ee0da8aa457f4d06392ed129d361066f4955f3518a076c53897d4766e1ec55cdc9e0a285122428cb2508ed550a9ab1c2bd1e1440cca27d4db15ee1f45513e7f25c4b8d1aa87d32a14d61665dc94c51a2ab10a0b65dc972a2d0b628655455a26388f62c744b9fe09a319e655b44a74dcd4f20fa630511964a912a57e6908f9c64a25d8a6392512ec531c9e5344890b25136c707d4b942c57b8af1f41f48568a4c3890a9b0c64d8853ea84d61f42066d558ca912a57e45))
(br 58
(br 136
(k 7 12 0x10d0f64991f1321a26cc78988f979ac3fafc578289266d1074991d1c52ed131e261f44953e59b144db1c2d29b868554a29b92b45ee5f90415ed118e8f0d63ea5e26152689f4b97b97e2509b9a8968971492d32cd431de72b8e8a92ec84a6c7d8a826deed186ba4688afbc86d31e165986b58d371070b2cd3e2bd2e12f4a64a6112e4d5458681b566f7928af8ab44d72ed3679)
(k 8 15 0x42457c04f13440e968d2539bf8f1b489b5c89cdfc4cd43692e69a425317985cc950111568d2468ce509c48e4508809844b9f66644c3cdfc3fdd2a5c9cb9688e90f2d1849010fa23caf1f4c3334243c68625e26979d2d1048b915e4b98474c24359d2d110dc4928424f232cd4424f30d8087902e3cc2531689a492a5aa184d612c72cc83b45d20965cb4481a02c78997f41093579723a457c546bbf46b86d8a827daf0378c94c22e44b9645c9b457973330b9217133df0a5fc94de44c8994330cc51d1262a457a369389c5444e628ec343dd2e6b9fee968868ba415e931ac46e0677c4ce968c542ed42988a9072a1145a292c34fa276495a269bdc79a4a86c4e1329))
(br 52
(br 142
(k 8 11 0x88904889226398af71a28aba48a903449225f9d222a3112e8924489bcc2b41055954e2244d14d448892948d62a44448ba58a0aa710e91ac544572274b145207d629653500cb421a97689663448097225c7e44cf7798c6313e84961a7d29d0a24ed12cd226516610a9f25cb30e861188bb12255368ab18c4d94e2468618e02550b3478b34b994c56884294e49c7e16cecab06d4d832c94c54896c68c2c558c649d09a189194ace1a79)
(k 8 12 0x214434aa4290394c94215a2c521a10398954859298aab08509b3cc547b8b33c8e3256895205568d15253161a24b0d2a462dc4928d11e66249479b4ca4599a2abbe8b44f58a12e42b464a7e8869acbf3a46290d92df453933629fb713192507d4967a7eeb5e64510a2572d4550d749450d196a1ac5059c9e1b257b848b15255fd34555ee9797e2ad125483d18a89109068c362651b48a725ed11fb09aaa14824943150b555067a455d22144555e8f1256897659a2a9b15eb1a1659a5cf335))
(k 0 0 0x0))))
(br 98
(br 62
(k 8 12 0x12712b1029119e0ab90f3609117783b1ad12075889f2ef222b94b883216c73bd22af020a5130a226b24d5e0972f9de512fdfe102e912174c74908fe4bc441cd021fca241871222511251d8f6814bc15721732b40c5ca07113a52506f2797e7520a2ece92fc56222512b62e61659c14f68148a7c8196616c333dc3da0c7498e81c4d0220a28934ea414795043b028be45a417323dc772518e25c79028f70cc411dc4d129b)
(br 55
(k 8 11 0x96a6225e3a34a243da4e42c899ac8ea0d5e454974da8440881194758e87582a4417689176915783a9acbb2066b97639a440eb5d4486d40ae53e23a2ec889b431882758691d0ce6d2ee06910bb7492212d88a0ae9454da894dc944165a444da0d61b5726ba7c1a31d3a841369fa9b448d10da7b97e9f26d2222a829b42bcd131e0a7c9748e891be6de2457efd50d041ec4155e6ba244760a5fa453e598b906b2ed5ef91d41ad5e5cc154333)
(k 8 13 0xc10fd04b57a0cbf44a7c41859558f627c8eaecab4490a970af9745db5c338a2af7c87c93eaf2e60aa125a1d2818e89692b7fa3a9f2be0a9106d1553e5584ba7c44c49be4da20d3e63abd124141d58eaf0d73da160f6f735d7e4ba7d2220a8ea0425c6d4f86d25c174a21b5065da7d5e3f4349726d21536890ef969021fa63a6caf829491faa0a22811a63a91304c32512b4dd0510a83a045d1d40f6f9428989b51d3fb5c1ac974091e0ba7907b95672814147541abc214457c84d4351d4089cc34ea9b5088e9cc3f93e55b5c828da1b65aae869444f903adb4ab05868611a455954889d4414a141840a3d5641467499763aaf0af0e91e9d63a20aaf0972f8f2752228586834be50536a6d1221a750f3748f20f326ba5023a4eb1d04b8e69b25a611dc9a26c4bc9496984da2bca0d3494c34948778da671d3ac1522d1)))
(k 6 10 0x3fcbaf91d4811ae4147cb5cc2174fb331ae7c8d740a9c29c51205f23a8145f2a31f3055d97f091299a8da40cc714f113483794e84acc29cf68385f1bd66d70dec740ae482a7e7b9053de662fd4ea9)))))
(br 85
(br 64
(br 102
(br 138
(k 7 12 0x96a22e9079abd0347833a5c9b7d8e93ce2e4144f4e988a526545b145d8af3ec8290c7b9c82abedd21fc8b04b1fd1684abc3f93ebb799352665055e5da2dfaa1085ba57e9126a3a5113286723cf23f44d26a7eaecc54b89708a29aecbf3da544a8d19c8a92c29579a4ab5)
(k 8 13 0x435250c57f9ef1d18a5c9773521e24ebb849e2117593ed2582bcc8e94327a255d292cd529848b52fe1a4bc38925d689ca982a8c8e93349572fd26a315394960a2e6122bc40d719aa3ab97e9b4889254f8c526c88ce41fde651ad49f688fb06427495889fac51faaf08ea3e4ab58689f11e8b2d4479d279b465605b5aa3c50e12f31f621e535cba43ed723dcfb62c462e0ce950fd4452986aec7491122d521a3114ab1427e6a3a62e68ae4218950b28f928d1212b9255e6b5b487dc942ca163460a50d2535cfb84bcc3153a5c85304d299a2952a66a2545194ba43ed72628b98591d38bf67e97))
(br 90
(k 7 12 0x5b42c8e8f1338414836d474eac510562a2ad71f26890d23ad144882b4cbb6b8d2415720d123d128ab5c44da2af112b99791d22b0b44c454e2d72ec4b88925e3a96ae64aa309fc74e285915628474ba36c54f9578404bb3d1de1a2713160a2d69a9c4ef84c7572f318a23ad123a8aa24c5579351e692c7572c1)
(br 74
(k 6 9 0x3e4bf0773e5469d0b38889ab482cda6e928e5a089b4a5c99b4c9289f849f6d77eae428e5ad10c225c4e9ec8ca16222e4968fb82a75d2214ac9a29d4b5e61f235cb99998412e4514e5288bedfac5)
(k 8 15 0x284369ae4b82ec3c77b4d66b908c8bb1d1b50e4b50d1f645bf47e91722eda410ba5665a869548c8e2798fb22dfa6954868aba6d01f92d38b451715f2547c34959fe6b8d78892522df2fd030ce44551f110c2e91d41fd0e29976551686122dfa10545b5c3fa1c23d0e3bd1623c9730abcbb1d448154db3d22a23c2eabc87459a31d0aa2984f952d745bf5424b4fd16135c25e7693ca5fa23ae98b9147ba220794b952e98284149f7ea5cf77d82f90f8ba5c9f9294c13e89bdcff2e2fd8e8136829713e1eee2fd3ce0a615cb143a42bc7cdb4aa2bcd24948afb07f7987fc75d2d113f7990e8b6286bcfc8e9aeb30d756e0a4d489285057ca8c855f80cead8ff279f32725da245a1c2250e48bf5829d))))
(br 124
(br 58
(k 8 16 0x45ab422d5a86b14bf1770915a4163e79a26d712e226ad629a69b18a4eabc56845e05336297e3149d08b5698a4ee248aacaf38e856b04bb8489fa2cc508b8faecb36b862a54b52755e103569e6c534d364b1fa22d5a4a8ad629665d8c124a44ad47ea549d578448ad68ad4929e6c54d89c5aa722fc4596a68cbc21c81cbd8a5fd0d5a10950a5445ab4a0afcc57e8792149d16aaf08eb4451a2d5a428fd4ea1c9160bfc2069b2bd6a0fb51a74439aead5f9a62d489a3af327e4fe4e26e06ad116fd628c50da68ab479274226512855a3f53a872bc9160a4c2aa5da5445a74d186a2a52c45afc689270f27f154fd43b042550e6baed5a2b49cc351d3f44951d0aa41569643388969d0c8e88756b058b11)
(br 34
(br 73
(k 6 10 0x9d146b514228443cd495206489af2556afcd30e22bc8b12b5791667798449130dcff274fd0356b145693a27489842e0c45bfca78eab50e03fc9cfd92ab5154895ec1)
(k 8 16 0x146952144aabc7e87f5690a9118a9b020d2aad5f8f328cad6b8c54d8fd28cc1579a43888b56982631e618ad744c62c75959787e95b2f3ccbe5785328c51cbc60966f3178bb30492284891fa952744aab485a6a1c5d98a5690a15abf344c53485dab4c6254519826918d5e15ac534d364745697caf1766092430546298bc4255a609474d2663061298898b14bbca913b293322a99c753115a4558a68977959788a88298b14bbc7bcd0e314317321a31f2ff0ad70e2bb982af26c56a1a41095579544ea1b45038a855a42cc40ca715693a2755e2549d6b937091c8ad1466295a5718a274aa2b4be7b12a274a2af1276895a7ea6c4f3516a2d672254bb315fa47486cbc25522a0bf44d63a28335255faa1afcd110e21e5e7eb155a13a5aa5c8522c08b8ecd4c55690a8710a912bd82ff))
(br 52
(br 127
(k 7 13 0x10d45486a2b5f15a31622a198229d097ed64569fa304fd10845d8c7108bb18e290e6caba878f3dca486a5a8a9fb2f21a3458a8a898b1515b585fc44c1212fdac8bf1f6c515ab59788ab14b5a08b4182ad3f62a8691512ad1182fb2d58b4d146425fa1018aab576455823056a3445950c99c444eb058b350bf1825317ea726ad1568424cb353053a22444b458a3056b1d)
(br 73
(k 5 7 0x26cb314621cd756afc4e89d4895ec134c698d36b83fc0cd34d8953f468a3c713055ec5)
(br 136
(k 8 14 0x13392a2aad274798d14d88b6b8c113a431ae5f57b14267255693a274ad2ec4a95ad762df486807abb2a90b2524f155692704d459a6d709d28852af62d3449d5a4362634536176ad116c56b84a8fcc157cd408f216aa32a258a49c93da45d8bb1bc245da9cd15688b194c13153b1d0304aa42c955a4e89d35cad2ed8a2744a8c5a08a42155a7e8f462bc69a2b50d0aac95155693b0909f4352ad70fb62a6c4eabe6a390ad84893b1536214956b89d2555e434fd2b468a6c4eabe6a122ad30445a763a4b04aab5765f84a89a8b62862a549d578608bf53ab49d48868b153615)
(k 7 11 0x68ab469b14bf0c12ed5a4ec242754622d8a59976d70ad62a6c315e67e982af2121092515a216b8ad15a892ccc1a9862a6c7e95ad72be5e1fc4aafc1ec247ba6c5d91562966d70b58a8a386abe9a2752509a4ebcc8f23efd8285dab462a743458a69a6c5a93aaf22a22cc14e90a918e889a8cd32ec3ccfd4a93aaf0850fead23d8a69a6e6a4b))))
(k 7 15 0x3f51612e630f28b5d9a20554566a7f86d1563ac107ea2e06bf0fd45aed0e06329c9cfd0c09fe8b7e9debf0a722dde7eaed224dab4434459f622c8732cd41955a22dfb255f82155a8760a746b842c74d72be4a036a1ce2972822b4f2368e29d0daa10af1ee2279a25a21117fa1c93a6c88abdf64c4a10ff23a7ea3caa890a143a14c2c511d1eef39295a1e5a224da631462b0411351b463a892755eb5))))
(br 58
(br 136
(k 8 14 0xd745afc1171d608b905d3689b22cf7310873ed36b31161ec5a1ee6297548af1af1712d5cbec9887b86847abe3ad124220a71878b23044365a8f3f55e8b44b1421c8b26d8a40cfd0b93f5e66d0c5439ee6211622dd23db152e3a62a27c36ae4bb4890acd13e109825d87ba7c2fd3e598a5f628c499aeb30d70e4ff6297e51a7ca623cef07b4292e28cf75fa7cb330933226c52ec89a9a4d62a1c58a5db342063b3bcb225cf20ef969e2591770d38a1d160e9308da970f2b913625dd297acc4b90313989a5c9343972c168ab4434b92b5765f8696284788b5db340d42da28fb66b14689090e2cd5d81e85b450e2cd62da52e23256aec66861479fac518a415725fa2445807cee8b14d761767f99a8b5f86719b095c9ee9a35cc52e566424a9122bf334d18aa5460a1205956b04cd459252cd0d335a29d)
(br 142
(br 73
(br 160
(k 5 7 0xfd44b14cd24a305124ead45f90f40d16116bf34dde1828735d66335133a5a2ad)
(br 148
(k 7 12 0x96518bf6b93666972ad2445c89b568f2b506d304938976b936b3569222e486ab4609e56b7d15a4361210960972ad245a221aad5abfc2b64a749fa1e3253a4fdc48f71d2bf99c59a3ca3a6856accc197874afe672074328c33903a1946211270b8ad2c8ad4d90b2f2284b982ad2d428c97569225a88440cef569234d13931212c117c972ccc747)
(br 40
(br 127
(k 6 10 0x5ace4fd19a5a8a3458e968866c24b5346ee42474b4451a2e174d15aa79015a88b304e968cbc34509a19fa1d2bf99c3a6125ad0c4dd16a3a68ad53c80ad460b465e450b59c9fa53c80ad48ab465f35)
(br 163
(k 7 10 0x6294c8b1820b8ad2c8e94db4478ad44961681c243f4a60b8b52c8e92d53633612270af338ef518671d25fd0c45a8c421ef131df0f40ed618a53206d12d48b979143c64a9c9fa3f474b3468ae4d72e877c3d2b40ed63146121ab519a8b3465f35)
(br 154
(k 8 14 0x10d1a32524afd3a5431823c67274a4a7ec2c7ea862b77f50cce3bd462cd1f9b14f85a86929d3171d29c94b2027ed254522a3155e66d7616344b6b0ac114b49e1689d6d15cd9434e49294b81a02789fb0b0addfd43338b3478ef51e6eca16a78ce4569d3251de81d0cfdbb9030ac30516a316a8faf9746090d2b4c19c94b44e4a3ddd240dfb6b0b95993f689def318a308ad3345194c618b87f1dd6a2fcb53351613a56c05a32f)
(br 181
(k 6 10 0x18a5320278ad4609a68b206d142414cf3959032d52522e263bc8b8789c66a9e206ad3a5a23056a84dc4314a62cc775aa12334bf459033cda24515a2b5726b90f798c535c913350a4b61317)
(k 8 14 0xfd50d25175893cc7b925346564ae064fc92d2d5b87d343bd0393a6e1de68c9d371387b99ca32285a9649b4242d4b24da12212964da134d1de68bcca1909339095188499ca3a6916ca3f5391ee81d36e39b13a4e74643de6314d7244cd42a12147a321ef318a6b92266a1466c269a4e43050a84d36e3172727ea4a1a2170e968a6c5a964a1c244e19c77a8c24607432289d35cb9286854262e18a6b972594245a8ad929097e9d3ad2e8a318b25212fd3a43442e2d536344b28489c629726b94542a1317c4887accef344909de6889c87a7f1779ddc182ad3164a3c5015a90368881b452521ab5a6862c9489901ada96b5206d1c4842de55d5a477d9d190ad9296a68d343143522e4a4056a40da36522886d7460ad481b46e240da3214f321f5b4ae2f2f)))))
(k 8 16 0xb5634459a2f31a2344da50d2c9b4243465650e1f4d0b9568b95a99b8328649eb640cd1a58c595ddc4254b50e1e52e260a777634f395dac4e56a3cd166887bcdd2d50f3629f1318290c3ed634468c24a13bebe1542d4be244a62a9049ba4e47a8647bbdf435cb24d85cab4b533613470cea18f740e9a19c5aa3d43c18ad99d43bb860ad481b465e202b5103a191f0918274b468e20325206d122d09be98c4e74643de65750a50e1250c406877b1ef2b56e9a24b4552539bb88ca8a8521f5b4ae5e53c9fd0d732929fe2cae882b294fafdeca4d6efa172ad2d4cd316d7171435690160866aaaf7749fa30477ad45fa2c609d2d17f9013044055a52d1560cbc60ce4689092289d2cba4fdbe8129034ae86ad212c11e27bba4fdb5dc4628c513a8b1864a182c5274ad8b83d336120caad225a2262ad28c2b5fe84b056a69))))
(br 127
(k 6 10 0x1fa9f19a5c983091319c9015691560ad42269b23c975a9722b44788756c5509608c574b44344cd21d5a4893a2744eb447ec0d828b)
(br 154
(br 46
(k 5 8 0x1a2ad314799fad713aaf15ab915a4c6baa2b345a9154055a628b33053b41)
(br 19
(k 8 12 0x84ab460ce444ba450bf466972345367b109568c19c8cd7489d7edac5688aa8cc19c856c04f1928cd7e90d3368616a890d14d9aead284339469db58c1334c518243d6677a439b19b171726098a3362e3447bacf378909b5693a2b59a62dac508d7569315191e60d7de6511d2bf9212cd1e3bd0351903a19431832b24b4b56e8e19afd3a460d0e1635e2e3f4b916a9b15acd3d8cd20281ab4c51fa60a76d6344c13143459a6098b950d16698262e2422d9b170569e59a4d9735f0b95693a2b59a62dade741)
(k 7 12 0x1211e33919ae9212fd1823c672225d222dfb890f19c8f7749fb6b09d28c5315a618b8c128d6a22460a3c9d458c168cbc458ad478d13153622d3a690c122516214ad4d874b14c147868ab4c5508b34e9443ddd2275fa3a68610e59a3ca3af874b362e1d22cefe671de59a3c77a8c81d0c335d29cc5c2d51260d1f121de81ab4cd31460a76d6315213bc80b4445acde741)))
(br 163
(k 8 16 0x7eb5c68abcb92447e8b55789d669724889c7e8d1668c1579225c98c3f516335a24268a2b64a3458a3c56a4cd0949468b14495e280ad75a3f445abc4bb34b92444e19aad212e90dafd4f9444298a2e55a4156b2919a568fd6288f5ad04368ef908c5868e9689451a2e9243393f75a1deaf1dc8a1d2b31b45ab0474a727eeb44d8b33051e63c485ac345ac8448b465e1b477c850d15ad11164d93a489142251e4898e9a3f468b048924a74a72b30ef2b50d3164a1ddd27edac2cd1e518ee5d0ee304b34790145cbc22d5e5f8ee224b33051fad0c547a86518fd1a29fa2445b044591eb3c4877abcd72fc77b5881ab49d2469a27288488db31206c116ab394859d0d132bf2b11f4b1df5b27e40d822b56789226305a290a06304e959901146ef22d031eeb313859c94e93f75a14ca322dae824b)
(k 8 17 0x46521243454b4435467e983390fdae90568a4b4916a45672315825688f929d3170af4e95a1233f4559a5a89c18b67a5ab6a78b59c862d3d4b297394b6ca244688bc8ca74874dd2118a5ad0c3f6634bae8ae96462c850da285cab4b51a2c5a4869ab45cad4c58b8cd15a669fb45494809deb50e947942c5d685ac04f33f44eabc4eb34b92444e3444191e6116a4ea8c509dc5698ab94f94416ab916a7711e8b818b5778612d5664043513a772e5a219b0316aef172b315e1a8ee5cb444e2b4ef464fd3175a1dead27469ad487b153f41)))))
(br 130
(k 8 19 0xd244b1415e41b6a12b517212259ae65a8684d145689770d5356a6293ae90d143857aa47f31459a2a4b13b770af5494d628fe224b325866aa466b16ee2719a47ef68c8b362a8753a092d1a2cd16b1fc8b3391e2735d43c66a3ce919a4e8cd479d23349d85e245492a4e8cd479d36b1688a99c8f2594f15f3f454599124b22a870fe6767e8a8cd274964550f6b2ed046693a6918a36a5a2a59a4e8e66a3149fb349d12c9f84b99c8fb58b918b3f2e826d2e36cfcb31c8cd1665dbb93f25d04668b325ca44b4cd3693a1b49669a389fb14d149bcc1a72d5c8b93d92e2256a2445ca1a7b25d9a4ea8c22dfe6b8ff07b4aa85761436d628a93159afd)
(br 127
(k 6 11 0x2d4f70d21b391a63464e778cd9c8fba1866ad4bf1a299cbe2a84ab41a212f93b450ead8ab046692d3364216a7b86ba498a1e21491304334874126287ccd1633612fd)
(br 73
(k 8 13 0x92ad44c5099289b8aab440e2acd02d606d12855a519d30d21a35e823064a315f684bf49692d628898652d613254555a25c79c552d668988c53be5e42686ad3a61a1af5d15b251aefb425fb8f16a2b662212ad18afd1fb1515a3f58a5796b31368d1314b9598ad1d2c54b8ad3f5837d15a2fe1a9699a1f6c52fcc17e8af21a2d67e6d13186a12b31fac12592d33484bf4346624bc34d242484bf4cd24a2fdfa74c36ef470da1a309454e9568e9668c17e8b91a2952a4a11ae306128a9d2ada68c516aaf15acd2e4628b5579095c86d6692c4a8ad669ae5ce547e8cd9c8fd878a156a1cba1d2c524a8aab44ba2acd3f5e735)
(br 163
(k 8 14 0x3de1274ab43452e59a54a909b2bd2e59983891f62d5363459a5c9ec2d6128cbcc2b451cfd5b4b96660884ab44ba54a9a68b515268b34d72e4f77712e304b3479063f462a6cb9242cd3dcec569095159a18a56c9466ba61a35caf26684b35fa33466bc45699a96c243361e84bf45f98a66c34d23f4518fdb4ab69721ab31fac115a968b38699a20d371c5fa2112a4250db185fa54c52d4e2909667b9d8e4478c5208be3f5222555e5c92115a4bd3454cfd9a33466bc50919a62a4a3361e81a12fd09718b317e9d256c36ee0b93dac690cfc7e9d22f92e3f6daa4cc47eb04b39d9744784961afd1fb3f3690f42456c35663f5824b)
(br 46
(k 5 10 0x15a0ccc4411545ac246295ad718aaf212b90b92a46110662789a2cd)
(br 37
(k 6 12 0x1d31524a749fab31fac10fd8a845ab4fd598da2b5834d1154c4da315666090f116af35c8f27e4719a3153c87ad4f7c78b5262cd3162ef3)
(br 19
(k 8 16 0x1ae8b20c60a3c689729518aa12a47e90933410573339473f1e3694b866ba4fd8a8b959983771fa3f5ae344c54d8d166973950f14a833a6cfe0f729d5ca341866a54a147cec3f52a3dd0d454e956868a54a116a5c9ae66ab72a1fa9521a8a9d2ad2a6ef4d15a25572286fb56c93e6c81c2d363459a3f468a6cb915a20a42789a2cdbb8fd1a29b21268b34b99d9ec6284bb352a508cd2e55a172ad3f468b372af3)
(k 8 12 0x2b4fd15a7ecfc78da4335d27ec544255a7eacc6d1fac11fa3f55e3a5362b4a93459a5c8c549c7eabc7eb5c4a95268b34b9bb8b90855aa5aad1a2952a4d211e952a4a11d284ab50f4d16a255ae5c828ab4a9484f13459a2d4c51a2cd35cb9348d11fad7212b926268b36761a2952a4a117e116792888b608e268942ad439ec4555a7e85ccc4f13459a62892ab4fd08b18662689e2cd438952b44555a7e99b5316a345523452a4b5153a55a19a97454b3306a79b1155699a7e88aab4aab34fdcd896ab4fd336162d4cd8be24304d15698a29b5566e3cd2f3))))))))))
(br 130
(br 46
(br 89
(k 5 6 0x274870fd5f9a2d70974496a12ed335d2a21c5392a5ab5d0ab9)
(br 138
(k 7 11 0x2a450857aa57e9504de82fd4e45fc654268b347991e43c79b353b44ce22422bcaa7ed6488ab27e9a468c75122a433552f350879cf41fa446da8b6b8f34f4fd579546ba7a3fdfa694ab14254f69c8d342caf748cd2ede6b5)
(k 8 14 0xc29595a2eb90fd2d52abb12a2e5d2479fac50889fab92ed2a3a4f728d3a2ec27e3a871e6d71fab962a2466952255762ec4e9a45db5d1d0e21c5424eb358a10ad73356a28462aa4d1152999634257635e1e3f5a6955c84d17642c6334c438eea95ca548187f1c5467e90a9d1fe0da69109251faff35eb21422befe611fa778e9113cd72c5448bb152256fd29257b5c74b4d2ab91fe2832b7e91e083592e4cd88b152f4d0a91c447d765ad350d4a93a62869a549d0795cb152e15ec5275120913d90a34d2ab90855092a448d73dafca09fe47d2a3fe06504f154b15fa35c929194952a7eae46b8b992a72b52ec35caf4e95224a955c976890cd5c976975186bb14b523abb04aa7d726b86b9de8e35ccd9a9ec2a5729708eb14855ca25e73f)))
(k 8 16 0x10a74946b5101968da869fa951e69d085799d25191e176d70e2cd12ab90a93b8a35f94f3f3d83dae4bb11674946b54b90959d1c40dfa3148622c87bcc8f59828c51c356a7e8f45a9342fcc53890a9d448f319a4a826ba4a35ac5484acc898a32d4d1315ae43c7bcec4ec255e5ca266a10a22de647acc4783b9e67e9c4a32148fa68a32eeb616a7128c859fa268e4b17e2d5122189d112b59c89512a4ecfc5a98a436b63467e891a297748a914ea89c4549d2917ebfc5a86290af3454da07157b1451ad485448b92d52e43c62bcc8f59a4c454ca369223443d9fe899b41e88b328da896290a14d7eae4d1054d34f643c57bfe2a59b152a42484d6cb3116c53353b11))
(br 136
(br 46
(br 74
(k 6 11 0x10d56aec0f4c216972c51fa12d86ab5765c90d3f58a8904ba7a21629fa1e9592fcb9202fd968629a2ff49e334d0c23ec675c9aeb3084a2c77aecd1568590f422e7a57bc58b15)
(k 8 13 0xbf0f136952b90329725f9c55222aa70ca3da2abf13eb948b3422c12d17391ae79df4ca4346b8528b7883da5c7ea4c3bda229a3cda21cff0413ed2eb917249b050a1ae4c63228cd4a0c5422d52fd0d71af4d78a330d0614364a0caaf458c108f7fabc8b68c7512c50cd1a2870bf8aa62559686bc54adc35e218c66c34d13282ca1a6521a32c941de591debb282c1aec55221650d176551662ce1a13ebf2e4c12acd459845aecb92ac9434d167784790f3527cef5f899a3a872458217e9135d67153c810ebb2e64a5501a876ba282049566a4bcdb1503fcdb35a09e2c544ab4116c5439221fa24e57b448b62a2413da2c12ceb630466a143515e0f6cd4588768b169a9d))
(br 142
(k 6 11 0xd11166524a45a1512c53347b886a146d5990f7786d0a5da66a86c94c227cef2869e87930c0e12042b04b9819b49f538971721a8aa7968ab45990356cc13354e304c52cd169d)
(br 154
(k 7 13 0x6d54b341f61ed31309b47da9a85548f70d742c352d44b143d8f12cc45a334d4b4da4645d94e4b69ab4a5d1508b9695b27cf74ba2a59668b97e859b14cd86a542cc823084118227d9a04946d23dc8714eef1f65fa7c84aceaa194cd4f4e24dcb311335d8a9290459ba51226c4f8da8a982550c6599944fa14f24b489534bf096c554da78848a512bb2cd2aad19a2fccd8485fa1cff458899fac13354e9d)
(k 8 15 0xc519a3156660da4668fd435124356660d6c3455a35c9b22d8b311fa0f2d156c54334bb21ab321a89306b621ac50952ed9a972ccc1b4868ab66207968ab4fd8a854434c55985ca5c869fa89ad8c560835d16c5988ad3362a9304f599214da2cd2a305a3254355a5a5156693a1a2abcb50d21a54cc45cacd153058a3145d8c559983691763150d5983465ac5434fd449835b15a3dd251524d9848b3458b31078a5444cb4cd629fb1516df413e5556886c953a0f736a1aad274cd4281848bbdccd36aa42a8d13dcda8919a3dccd36889869528515e45a758a08b628c512ecd3f682290bf334fd3150e3890617266c947bb14fd3d9664485dcad17091298f7459ec62acc032d12e2e45c8af01a5cb3a28a734466a5c62a25fe1ee30c5cd193c652b4d))))
(br 73
(k 6 11 0xf3045b1582851466084d61ef33a50d629fa89244a08a75f96a0a344afdde194916885fc0cf725d66ad182314b38b8c55a86e315169d)
(k 8 14 0x103404568ad15b152170a6d18a5ab448ac842b57e2b58b0d16a2d64231456e44c89e4f186d640caad3364a3350a6296a154669fb2521a4eb15752d75a15a6515b2519a852d4c522886c9462ba48f172ad3f53f470779a2af35cb9448c53050a1ec4065a8720c8f12e3150e5c9e45c82a4040196a255a18a8908b5f98a3bd5e66cfcb33053b35206808ad15a8a90b85368c52d5a22d64215a913361a4545a98a893046295ab30a2c055a6698ad10895a93b21091598bf315130dac80fe9b23cf2ad1152e8a31b56a56a24628c54d8a35c99a850a356caf31512599829d9a8ad08310b3f569b47490356acc206ad48972c113556a1a4358a28d6a89a392c8a8b5978971a2c5435d21a284ad4c56089113b351b5fa22a86a9cb54245abbc308a72d66280a7c4b9094bce93c91548b455aff)))))))
(br 79
(br 64
(br 90
(br 121
(k 7 10 0x41c973fa16d70761f22fa54e60e3058e935254f11152392b5787b257158dc15aec512d4a9423bcfabb24a4d42eca8a4a5d38a171d84859b14486b2a08a9aea7a7d21662c760ab912a455de4158a4250b6b83b1165d28d5ecd)
(k 8 14 0x8e86a7d1ae5d9c5490af389ded11157fc044f4972ce0ab92524b8f61d43a872ab8f6b325e6a33405d6bcfcf6b9344fe1d5177788297eb325e16424cd47c9440c966b84aabdf21ae3bcfad1212424f6954962a23b0d4f48b8958693f3c63a82b5c4a52a9fb350a35c335175719cf947c6ca398a3149ca66a3ced7216362aed9a27b1f4852524a9ee3c1ec8f62a87476b82ed8b21455fe07d3d8e2d73fc071b0c14a33ea1ad10c52af0d4fdfebb0fe0d196974548b0db642689f60ab908b40ebe5191e2e5432be42b157657b36523bc96bfcaf7c80fb0184aecd10a76899a5c84b9feb929e867f1466899aef057c15a266c2c4959a9086b8a92524a7123e0a7cb163b07))
(br 102
(k 8 15 0x23c17e2e3eb1c2e835a249751890ac63f5473f1fa4760e44c0c1e473819471b3d87e9ac9b10b799fa7b1464149520cf6971361ede62c3251f5fb232258eb910b519d22a4858f6a32167e3a6461d2a91223bcf644a8e2abf087228f162841c2c18506498ec549428b7984a8971d9cc629fa6b3387e89d28cfc889055c92b0745546af06f33921114219179750c4a99c5d74874944f30a225d2a4894213f5c90c5f791055c9424a888ae4950c84317d8c83c84f62850a1125c9446292a3150e9722a41e6ea17e8848d3074548acdc4aa2b21079a555b4b8958acd465477509225cc75de3bc48cd625ceeb90f2952443f47ea2e821ec550f68584829a14f38ba84fe1e536bb)
(br 78
(k 6 12 0x11d4d5111ae145660de7d89d9bdd27999c4191d12182bed113e82b1acb3379a27157b143e435c750957b1c59884c151d748849aeb33e4232d79f8915984f7cc1546bf)
(br 98
(k 8 13 0x1125120c0ad0650bcc7d8de1cde611c517499c11582a6b59228fd134de6887da54fa712520a6a0ba479907579667d4f60a2eb0520b3d07d45df682cb6224b4a125b112561f6971bd6663c15fa1428ca5afd1d2184ba1d36127e74a0f5951cfa2324b64a4fe8eacd85fb059dae423c4297422e366992e872fd52028656fd4360a71579071033f9214b9ecf35cb5c4560a1f51e4285d85d99c8fa09f4578af2ecfa2ecc3337e814ca090e7e4fccebb1124babdd22e4454d6749faaf112115f63e9333ed2e50aee0eff1050fa8726d763cc0d67d7499c3a8ba715783a5a64707bc94a60d4c21cc8f3e9449724a2ccbf3a4f642aec35abd2226c22de6af2fd421e61ee5174d744460e090986827d45dd32d05110f33444fa92bf5731d)
(k 7 11 0xe950aec3887f268fa68879d85114f44965b0b0f612ebb0ba7b3a65a7f2069b5c82ccaf1f6127faec19d66438f3415421354fe12970f620cba4266a88c8d8e4d43f8727b175aeb97e81ee12731faaf2fe1a95)))))
(br 58
(br 136
(br 102
(k 7 12 0x1d91ead1311d23dc6ce63f946b913620cd26881b66e41cc44ac8cf21072b1d3230fe41923315c85f03dbcd0568a0c9754b1c3dc35cc4be0f2ad1445f8a882c5c7b8a32c9f48b3dafc3f49bb1436ae49b488792fd2abb0b912a677984ba541e45f4188b918fd8ab1c41a743de6283ae55a41d46af)
(k 8 13 0xfb07f26d729517e2bcff8688492ec72fe0a9d0d3a584dc95ee22c4b92a40dee74c24504f224a7b7b9d24561221c84bdc78ba63a9b1f64a85f0de3ccc43c4f31da582a6da3913deeaf638d73444c58e7bc95720f63ca2c519ee2763ab914b4cd4622c9d3a6067bbfc3f6362871b51a06d75fab4568711e74b4a87112e63ab4917b87d908ad1a2488deb32ec25aad7babe6221442c84237054844a924e2af206ad6b84ccf6d32fc69ab44ac96d3cfa20f2d7d8416ea672429acb4d399aec17707388fd248e6af7f89705192bdc30ba4bf0f79a9de2ec924661a892463a1b474a4a1b5f72d4747d07b6395e8309579891749bd72c5))
(br 124
(k 7 12 0x12e7bab42bc2ea1c4744da121fb4bdc38952a356b1c434fd4aaec7e88e9fea34e8476067bbfc2068b7eb5d5abf1a63e87d2b5077f842aec47b4d3657ad43dc7726268a431d4d81abf50d086d2d2a90a0b075784a9c490aa4ad2fdae23afd24299c1dfec5)
(br 142
(k 8 15 0x9293998907126b32bd2250b149d10e26dee21c9b7490d3a58a0f3313c59a0c6fd3157ead0a2148bf92905388f250ad41d286a458a5093a19a4db1c405fabf3155a0ce48b149d053345223453ab328419afd454a13c6821e2e91e225cd23cb35a280ab6fe350748395995ec53352209b63966e91254d95e15f3162bdc4588b9a8511c8ba37841c928317d5e6bb355a1ee3dc76ad1c478a0b373bd0119a3e8ef7887bab47186a039523615f056288da3da6136af66dfc82925699762b59b695a98409348b149d5986f19a4349187d22c51224da857606f42c6c6bc1d6a770f1202404720611ccd46f7e8af69b1c1a59a6bafd5a31d3a15acd20235cf659b4cbb5aa8c3d9053a59d024a25e674d54489359a13649c1d6a282f317148ba58a0b566b4498ba41866a5f9a30104c672c72be1677bc55ab9)
(br 130
(br 127
(k 6 9 0x9121ab527409750ad4c55dba422d7e2a4610a0a5444cde9aa124576fd18a5c8c55785b50a3dc857707)
(br 73
(br 52
(k 8 14 0xa7a136155466d142d50a5191f5f0a35784bdb525287554b5af531d235d4647d04969376b8b58499ba71fa66892cfd2bafbcc2d4cd2e68a344629736d24a90d3dae2d4b384d343f65a9094f4264a49480cb539af8832426d2cc97949254b53929e6ba132945f4e484a190992a375f1451675f2130b9fca4f61a241d734526e4069eb1b5ccd16b09a6df45a972112bf2bd9a45c5cd3c4adb5ae2d61335039d155e53dae3459a2d61213a66ae459c24f747)
(br 22
(k 8 11 0x4b474c5d5326e96d34969ec248cd4274e4b496e9ebe1d32b2132d4869b8f27296a422132d484f747109748b3478975186bba48f4fc6bc1c25b4f5c99a849ee8e494b319a4b9675b0ad9018599c3dd7de651cfd159ad0428d5e5c99a1fb0935ccdd3857d8d0f1726299ad72e8d71a2b331c6b8d15998f8379859cfd072126d11b689e3691a315be8578a13685cc2d5f3dcfc9facc4ac566a1473f1730711b9fa0e599ee8f29)
(br 148
(k 7 16 0x35cb933428cc52d4fa36a1a46d9a1b1724256a6698a2715e5c91b668cc3a4fd1b4cdc79092e4cd2126320e34d6a6299a2715e5c99a33c18851c6bfa10594b8fd5990936df47e99b351076b8b384972146cd19b4f1fb092291b53c57b5c59c24b919e9c285ae849725d15e31566f3)
(k 8 12 0x74cac47cb52124296df4748fd96a429be3c6b91ba2a9e48613471ae4de12a789bc254f10b5f54c6653d092292d4dc96a6e332124526e4248b9b2130b25b5fbe8849149fa6e9693f4b5371994f4248b4d25b5fc7e9c248b2308610c249a6885afaa78921266909334362e9093348499a1b21266976ca242a2ae492a56d727f09c18a14dcb51aee918e8f236a3af8cd212e91668f112a3c788f28c4794628ce9138fd31c2c929475311e51e9c479465d13a6689d3344e514c6424cd2126686f4e46d0f23ca3afbce6a28c974fd072ce8f41))))
(br 55
(br 154
(k 8 15 0x46c8dd1450ae2496523a68219d2da3a2f0924a749fa3f4e9a08a1949253f47e9d3410b94a943292e8a11425dbe8cd2e428d9a5c886e2424cd2bcb910a4e944519d3410fd4aca7130b0fd3389b478b951d4c226da2e65674a2a1735d1765943ea62bcb98584ec24b93374e2849d2892d94884a549d0b94a93b0b0af4a93a284952771235ccdd3d4e82f30d184a8a4262e28cfda985ac24b9336161d36f18b2d405e65145c99b0bb88b319a575664bd6c2bcc689bd389bc499de6749473f45682172bf4b6522d1d23f68a45c678487e99c4da3c57a8ea77728a515ae276122259a5c892ad230946b5274b9288a12e6533b)
(br 163
(br 46
(k 6 9 0x2cd0727e83d958f10745ddc839167d85641d3fc7c2c7d97251cec458d7749467e88915f3f1af07168bb1074597753116749fa63bbd0441d8a699fb29)
(k 8 14 0xd33f56d314629a67eddc2d2364794646c8f28c5a2ec9bbb8ccb68e98498c7e91e51842b5cb93345b0b13784a8a6b881cdc7ecaeee12ec8b5ccd424839fa74dc616314839cc7ed745917634c4a2e4e628eba4acb36518a12907398fd2c8fdaee0c7e88f4d9768ddde7651083a6cd3b68c58c8bf7e90720e7e9447ed04479649fa0e3f507b8883a6f1f2943ea657426ccf09514c63f447964599cd0f15e23cb246e1e2cce633447964599cd0fb89071fb2d4fd2bc79447494623ca3c788f28ecb4185869db466c645dbf495a7241c8fa0909614bf948cc19e12630af4597641c8f4dd4eee25b6d19b19142fd0cd8391e518cc3f612631fa83d4c7e92b2c8b339a1f0b0b3479fa34d47412122d65a2cd7f291690720e732325920e2e4cd2c925aed94838a323cb241ebb830fd5d88f4d9f777172c297e96ca67621))
(k 8 15 0xc51a62d1219fa6ea7890cfd3753c5b0b12134612b1a9e1a3095156353c5a35c6b8b62e1fb0935eee3151918e909a22d7983364296cfca2a9f37066c867e5154f9b8b6174d05cc2545ae8cd2e4b224b098782e5235d1ae69a2a592130f16884c9451a0f371fb3319b39bbd4c598629fa671c4a3578b58484d668895ccec9c8e9169390d866a1450bf4e90cd429fa748b69a4b53711b849ae1fb095171e6314f9c9079bc2c698d73193753e17170b98394674d4cb696d25a9b86c9ca6e33c18a7ce4518b339abb378591918a331ae6319a5cc2e2e19b073a4fda98b4437115e3f6126b859b14fd1ae84e9de61426d11e42acc97c1866afd2d08f6b99a5c8d73185a9f4952844e19abf4b4438915e5cbcc5c909c28a1368d18a976164244acb45c96a629f45cafc5a17f45426ee2444a8b5464fdbf895b498459beca32e67729)))
(br 154
(k 8 17 0x519a451db47ed142aada2d68ad705a9ed3ab907eca5414ac24345e6479facd066a16361ae7b22466ce5462e5d27e83edae57d4c8499a5c8b92bea610a224d6459f74dcd859b5d092bcb9c48ada2ad71ccafc7c2c2bebaa495bcd880de5215271e404d1af8315122e5679b1a280d7cc0a42a4e3e9af307db5cafa982756a59b5c68b34b93dddc2e59a4ea1c1556a5155e2d6123459a13b4d2cc895cceca21ae484da2bd2f3f21266c545cace5231466a5c578cd448da35cb93345a1ecfd3a6ef3f0b56bacc4252a66c56825d)
(k 7 13 0x525ae4fe12a7a8b831662be7e83d4c2cc831075f1f78f158731d8a345c2c7b1095d916cd883a2ea624ad7272cd177093dddc12563d3549308b52a5467d8e9224915ccec518f11f62f0b53d9c5219f85cb5c21abe0e2e5672912e1aee928e7e3a5662e60e4e46bba4fd24a35dd247d6c57c1c5a146bb10745d4c41e8a8498c274fd6ba12669eeef41)))))
(k 8 14 0x12517e2fc639f5094a8ff54bf4798bf92a5a2cd4b1527fafc877e88b2430723e1a2e5d2c51ee3a52328e390da4568a21af728e62af07112f6751850985037bc258e2a7233fce9628710e28b2a44c61a1f445bf62aff5f972ad05d9f65a9289a9c4d11732d84857c95e21f4e91febb2127fb4c7fafe2a24a83b5c1c55f1b64a83c24af1d228c74db4e2adbfe1ab515208b68a924d11545cdc5f5a8e95c8848f36893b918459372310d288f3471c879134ba4c42f8f28537ab481a1a7eaa58e15a8b1161acbf310ad7ec8c788549f48b7e9ec2327d5495a5ac557e0c21730b22cbaf308aa6c8b91a8e144f109a9bda43e4b50920f15434c25cab4308ad1460ea3578c50721ed8a4da44b91fa2452e3ca5576cd)))))
(br 124
(br 46
(k 8 13 0x1fc81afcb32aab482942c52147ea444e8d34849eab58a22a92ab49291e23a1c64a88a2d5b0315a7e952a35fb5c495151f4aa0e2a31152a92aad2857e0f648a5576284d1131699a27d5ac2421d5a69895223030a2a35f883a54378fb83a22c55d8145473914f075abfc56835a242aab58e5d81f64af123b0510ea10de4942564a22d4282cf51138bf43f89dbed112234b2673d4390d7bab42563627a88cac41a7e83bec762557623b0521d16f3628fb05177a8c3e95ac534d6aaf)
(k 8 13 0x429030fb28e2a98abc3c8877e95b40d371d63822caa7fa1c5184feee550d516d75fab435e1a2b58e35c8687eb5e4aa29548d9467ec157e9d13610a9b5387907d77a8d5e136428f31b15ea36988510a9b5d97eb515a2b4bb2587ba1489242112b37b87d0e50f314d87daa4ad6b8fd112ad27a7b8f74e952274533444e9f5e25087dbcc8ec1e0a71578378fafd23a09d9e9fb41a69332667b43c4415b3d358bb43c1dfec510a11d213152a89b42ab58e0a3479c50d10525546fd109494aa28d2aad2a57e5d83d0e415a5120839438d62b63a9b0d32fd52d703d3e9f6206bf568955dbfc254de255fa48c4ac95330a2829e2f320a28c1ce21067b9ac8756abd8a2544ab446897e344727d085689763de6215a7d18a858ea6c4555a629a6af0bf56bfd6a69))
(br 130
(br 46
(br 90
(k 8 17 0x212e91aef308db44d3398f34959a0a15da55720479474745ede8fc6d031a2494e2d36b9fe4252142c6ba7234e4aa31434d5aef32124d5ae7fba67e7b10b2ed726281ed72d72ede60e2d751a5c2558a1e5e6518f328dae1467d57acc17f356b8abc2d0f578d72eccd799461a673149ac83c4f636a54859ab5c50b349e9e651abe371503eabe162cd8a0d7689730b15e1ee4259b1466aa68e11d62ae5263442ed8a54c85ff07)
(br 98
(k 7 12 0x22c66bf43e87b5f87b34dfea90ee12b7e9e6896687d0953dcccfb7faecb31123e9f60b4c71bc2269612a2d2434b4b829a24de50c1ce20fe1127f20d644493a691f444c74ff7488910f449bc4ad1283089aca85e6af0a91533f3887d176ff475d21c53f15e5dbcd1227f0325c4e89d289062767e4bb1c224952869abb3d8339d29727479ced1d598f12a4255115d9af17126598bb3dc860eb9)
(k 8 13 0x9e8762687b539375d98ea10b29f87f4b88325e0e1353ce821d146d1179519e7214488f26af3233072da08541a48a72e4af8cbf542284225465391c539257eaec8894625c6340dfa8587b3fae52225ca11e6af29c5087d4fc28e82891b5158ca1abf54b3448a3615f355d98e689114fc48a7e97142b341c30a06106a33ce161ecb341dfa550bf5d8b3578af1097eaed2e6320e1ae89418379ec7eaecc74b9fd72950a7242808389447e914419564a4d4799e837954fd4ab5c334de4e67e1ec451bd2ec75c85c92521a551c5465482a8e2a3ad867202238e2a3214e99fa246bacd7e9d)))
(br 52
(br 90
(k 8 15 0x10d2546687d378cd498951a32142e7e7b1a31506d4352a4b46b9e33f2cd1506d42cd442868a544dcfcf659d1c96025d4e1242efe672062ed72849ec2be2b1b37868c24b949894c3d1f7fba450d0d47c9ece48bba43c5ae5da3b2511b259264963a99cfc1664a42accf62545d9a6e94e62a35d2ea306d4a9163f8cd3c868c2c68a6c4ab14628f2314794a90b35378af49bcc628d71652a429214d8215a30b26c4ab146698a4dd1cde2bcc549921435ff07)
(k 8 13 0x449763c4d148411c3086a7f519110923391c633d9f5720639ed064b9f45554b341ec2fbfd1d5d83699c71578369ec268daaf0558eacd225c81e9c441888bfcb93da0e7d0639fe7b419b552c511206f38abd8a638144ad91c909c5468909ac96126bacd7e112b312e3f9127124226abf44966a30ff31851629fa0ab8510e2f8f16b966539166a23222dc4971e642549ed729d0b31666f5f9a2029a2473579bc836286113a25dd225d117e99c224aaa305d92f2d3f49a3e8fd31cc54e9ed7295))
(br 78
(k 6 13 0x1c4cd023cfa9159888a148f10119a55358e2a344afcc724a242715788f5a952c50d6445fa4d49acfc6741cb351826878bf51118b5d3e8aa28d12451016b87d638c4a93d93520e592a462c44e2b9)
(k 8 12 0xff2dabb2cca91127e8f336889222509b4509070b2fd223195c9f4f6344a908e34488c642c9fcfd155727d51847232bb119b190707c07c9b199b94e3f57ea142b343ec5322286985222a4075fa2ecf64851d0fe3d3891e891fa2e4f647a44aa1fefb45c1c46f22b6d2a99aa10ff26a4a91368590b2711ec5c9710e95ca4a591b4f647a44578bb3d91e893eb1419b35798923ce722edd23fd522e436a1aa1388268c28f109478e94dd1c4d88f1367ba39bc7486897f0b34d4647a4c6988fd0cc574890b154383bfcfa0fa3bb44b91e79d172a39fe49ba423d6642c9383c94f2344a30bf3f1d2b34543461246cd36b883a6d9b4727a34dae1467b66cd41fd423e89ab44bf6b8631fd9a6f0d184a4c7484daeccd83bfd0ab5))))
(br 136
(br 46
(k 8 13 0x5fa746b8318527b46463c8cb35c9092bca912abf34c12b4d5fc8cb34ebf51501e635929e44864a7d5c85c9fd0b0bf3e94e450f65da1515488262bf3e9a31515552cd23a224cd1672d03cafcb998a9a559a94543c6399b2d1a6f10f222486c8d8e263355f9036643ccd4d15c9564a3cc22cf2bf2ccc72ba639a2669de6987d1443ebc55225089638310e2a95f9562a35d0f15e5c9af2d3c45797e59c550d4aab42427d494494fa1bc909f517a7ae44eb348d95a08e4ba2d2b5495ed778861077afc77a5d525c9f42fcd29d0ff3693a17ead8aa4a12543abf3504edb69b213463a7ea247e8610a8b9788ff87a860c49d2c97d1af3d3f47a95a0825c3ccc3454a8f744abc5789a20e7d2266ea927a31cf67eae632c5)
(br 142
(k 7 12 0x1f55e5d9252bcbb48972c51664364a2fcaa29cb34285996422a1a5c5e66f22d8a9d1065545243468d04a2cb442a2b550cd1ee662fcb93e9016894f5f2885122ae9334bf0a22e463cf4f240d9a7497f5f206334c21e5a253a13713184e99a150e41cc946395463a141f4ff28906c54385798e6899a5ccd4a598e3f87d53d5f2b3bde6ad)
(br 154
(k 7 13 0x2e43a48aa62a93690ac5057a2e799bcda0a5fa176974559a86a5417e2fe9685314cd10a12e8566946d21a23148274a148918e31d2a21495448a431d2935cff42946aa19a3a5126d0da25c5295a0862a2462ba48aa54cd96866da418e6d2a90b314545faccf2ad1722e4de6994e3c462bfd091735b44866ad2c734d2e315669d)
(br 34
(br 202
(k 7 14 0x4a886afe4aad1095150a2e52afd454788fd289062cc77a1aaf0e2b9988789c5aec507a31462a4ca231462c951937895b1d0617e2fd0f8b35c628854197e5f21a92944799fb4f24b0924286d16461fc7ea54854b8b91d2af29cbb83a2acd)
(br 190
(br 139
(k 4 6 0x15ac518ab91457887b819457bb3509)
(br 148
(k 8 13 0x20e832fc7925c819f61b63683a1e93071628974a90a4b55b0b0fb496861ff03486667b0916290a33499bfd454a83d18b2d5a55a6315a668cda28ad98a1212e71af8ad33466d14aacc509bb883d0c90ccc486668fddc668b9779a286d7cf619b0d3464615b253ed093461614d07097338a683e3c999ec5c97f0b7fa1c2b5ae2be8a98a12254852b6be2b4cd19b4515b31426ee4850d9184ba54ad85866a54ad12a56ddc5c95b5f0af77a4286c8c5c95a494d14ac2c4e3f)
(k 8 12 0x4e8f4214521eafc4292a9715a6295e5ca0c53d7e152c52b495418954b89c969e214a321e856b1cb941866a14aca8a954552e224909ecb35f83366668a142fc57b5ccdac8d1a2a547fa6668b16e226cd7131a1a3e9985424662848e471152850bf12a29aa899b15454965aadaf98c8c9e21489d1e8ad0e295495154b854b14ad255062e5093357e1ecb30f43352a92a2a9707b62a0c19e463bcf659afc722ecd318a830f6bf7f8cd19a9545441b14668cd4aa2a2fc83628e40a52a3458a42bfee215a1702e83a141cc36a3266496062e5de3361a7b10738907428b35193324b03172ef19b0d3d8e6be87)))
(br 214
(br 139
(k 4 6 0x1250a96292ad70ad62a3254b3509)
(br 121
(k 4 8 0x2e41eea9989aec51faad2744acd162952cd)
(br 148
(k 5 6 0x8c952cd0834a8819ed52434599ccc748b14a287a316aaad)
(br 184
(k 7 10 0x45498a9ec50cd42a2a628cd12e95106c5456a633441b14954564629e98b1441a544e3f19a256fd4aa2a4c44b5fe3de63333ed8a6319a25d2a8a8ad2667b41c67628cd1069545441b14721dec54544b4be4bd6477a3e87a663ddac47d2e4551236d4dfe87)
(k 8 14 0x13c128f4428851487abf19a5055a449724aa0c3350a4652a8aa5c6695a1533135ccd628ad21457dfc4d99c6299b07176a31f6bf8ad15b935fcce456364ce0f23155568c54e9227b3783e8ac74b1444ab49d12d1373162a2b53083568e323138a924aad3f49d10366a7a5fb1526510851e83d5f85ca246d418bb4b85694683176970896293a4a87d5686c4a9d23890956c8c6299a4e92b530b94b90653cd75f9ec4e3f1a63ec9b4197e12a5573f0918b315143eca64cd1f20e0e8dddcc64c51f4ccf623e87dad7f0cd8fa666718a5c8cd4b9070728ea615a456ced1172ef4850d9189d0f456a4a4652a8aa5c3155a83067918ef3d966bf1c8d32fcbf89733a0e12e6741f4e63115448bb4b8db531edfe87)))))
(k 7 11 0xaa86ba1abf92ab45f92a4e972fd4542b68a28b0b3f52a2a881c2d19928a98ab34789fa92895cb4f122e28907630bb8b891289065fd3d9a3c481ab47b6b8bf1a66310687133838a92e4f6517f8fd1449ed0454c645688ba1cbf5491252ec224cb662c5))))
(k 8 16 0x4e95a8507a1ed06698dec50da3360e5990d3352e5f8de41a54550cd2750a8a844a0d8a1e4974ad7c66a4a1fa391c457a0cbf4aa2a21abf20d8a2a91519a336ced122a92c0c315724da12ef2630daf866a144b8e24da5515095869dec5caa1c1bd8a206c56b8a2bdc5d8f30725d1566a13170cd0d64a19a334aaad8a90915266afcc72ed0a224aa8cd8c8668cd14d0466cb51979a2e6f18e4947e8a6823f4668a65a18ecd43632971196687eae4ad639ae28d7e834a8868ffa59d23fd7e4709d3eaf21f70a4947b9271731cef19b8509a5cdc4da0da61548ff86842ab5a251068cb45234632788cd2e45d8bb5c9ae1b8b87d0fb850b9669d26d15ad1434a219b4f5149ee147b99a6d15e95345e66f03ea1c1f5febf3355231cd306d63abd5a1ec715ca0d8b4d)))))
(k 8 14 0x518749b5761b572cd020e825d579762cc3d15e512fc7b9548548972c51017e866ae47eafe4a21abf2bcaa146bf4289162a7402fc8a9d9aa2b013442fe02688a68240468954c5333150719aae201101202559a98a29968869c4629257ea2b3118f010e998aa3551011566a8a98b2d18a08a61155120ab014ed04a2344288c231da2552024c50186a14f2ad04b8f2ad2967d6888590b799f48578828cfad11a2ad3162a3349b1f4c51c466c1c1eed32fe6268ab434dde38a8e1ab5))))))
(br 130
(br 90
(k 7 11 0x2e44ba3ac50ba3fd524d90f66a9c42c95c6c8ec94928ce808fea3216e96888eacc951f25999c68ba44a8754490746d028f62abc28c42d46598e84fe16a33a60207b85a8c853a4eabf23a84887c243f8df0721e404fe8519c3b90117cea8f4d86711531a568f5786f0df4f0894fe168dabd093fd46d3)
(br 98
(k 8 14 0x5753a9f87b2852ec708994c7989789b458ea9038a2dfabf22a2a4a222a830fb5498e44d1d7cbccba46c256826f3ec455a25498ee90f91f325378a93e5f6f33383e4b72b42c20ed71d5124a9228b12e0b44889688d2c6f83b447c87ccac9179889a7f4b46c48a2e0e74c941cd2a5c88abcc50e0e7eb5eb227f073f49fae4cda79fefb3883fd2a4743fe567117d12d118e17d2a449f51eaf27e3f55e6385f8183389529c94799f517878579f45c8749439cd2ca0bcd5e4da24748349c467579369103d9468240c7123cfa1a5168ba763ab3)
(k 8 14 0x2ccba2ccd331d02b9028dae3abf51b5f88f6895215d215465497406835cae35e92a32e8fb3f10135cf61e7210679f97d5e4dc1c1aea30d3519534d2e8817ea248195e45c7e9374f4258eb35ca541ed2a0faaf05d7ea170f40d66097819dca96984f10b3f10f798f69707ed3c9b5c90384acc598b392816d1eb31b4fa84abca963846ca17e90935caf0d7459025151be42bc5640e5e2bd1eb35fa743d92e9fa2e2a43eb1cd72061fd8e53cfc2a54e891521224e9f479a858e6ba5d7212ed11198a890cfc97799faa92755e214389128aa8c8b88144ae41c4a26390922e81b5c31cba915191ea12757ecd)))
(br 124
(br 98
(br 87
(k 8 14 0x3ed0746c83a363c4bb2f0fb8886d8dafc389832110d3fe5652e0e12d1122331476362b45ac75310b53ea3a5122a459a25a9a6e26307d5692a54838bc4b51e4ba23c3eab4b52a4d213f6b9069512538ab4a93192b1f67891b5dc89a5e839bc9b3eab4a928ca498913568fa11692cbdfa1312621f5aab48f1c61a1e4aaab4b58e8ff2b4b51ff6f2825a9744355abf153212569a0f134c343c9fa90c76e21f440a3c479fa952a43890d2e91b5f92789ab6527511e11e892767246c9d8e9155541f6a0c9d1b228ba3d1f68a9fa8d94d46cfdaa94b46cfba094445a36f156a1c46d2728a93a56224943bd6f93a8a8725e449e41e6569185da287ddbe4e958a93d8384ec444953a56cf42046a53c38ab67b1528292c6c16e562045066a6921ca2b7c9e26f3)
(k 6 11 0x15225e3c9d4a969a6cc7040d163fb5c87116fd46d422746b89e6d11718dae439fc22b1711729c0dae43a2d5abf15a31d36b3))
(br 90
(k 8 13 0x1cc428b69b0674dacc24e949d6267b92a3dc3589275254d23bd464a427489a6a52512041e53a7547abc5782274b35892c4e36af0ad15b295355f353189511f3501dcacfb273fb04568ad948ad0869655e7f8ffa69d484c5c579016085b0faaf5698e4e07d2c95a46cea8ba8dde2842c9de0a12892c31ab6127d1161f4ea28abcfebf012e3a7f9f5460214a26d8eca423e5e23c853c9ee754d9071de31c6c224ea94a8d5ed3)
(br 86
(k 8 12 0xaf15f2710e97927378754d55e711ee43a6c4b54b93aaa428d15d53d404539276b92d57bce6a4247f075146d235caf318ff350ce7b92e23687037954a27557947279288512a711fc3ad04a128252d2d57947278a88b0c64a87545abc255252288715f2f3dceab309722a9dfac108b388ef095939de1b8b87f2bc7d0fe1c55e3eca517318630b3939deaf20646dde8b0c12a8ca7f438459c4ef06f92c5c3f9253e8715798c1fa8b8195e10345d2cfb298fd1deaf1fc3f6068b8da1c8a2bc01b939be4b170fe24aaf1ea068712b5789c9fe0663348fd0b308e91652fd3bcdf2506d22c45c75fa1bddf1507d9555e4590d4969a94cd4a226b252226086550c541f66918222c032d1de51578fa4f22649e3a8a92525653e3a88b5c45bfdfb030fa4594613137c94e250bc4eabf)
(k 7 11 0x6ba1225715237270e64ac9fc0e2a88b5c8d83a8f64a9e87550c24ff6088f86a54476228391107d47abca96383eabca10911387789cea24477c74f128a8d7e2bca914249566c1292475094f5424261a92afdfa9d))))
(br 64
(br 142
(k 8 18 0x12529c0be1e778748f2651d460a44195e648a2c778c123e2213cb31fa5d25a715c9227d5793650b140e9848a34592d42125226133f25ca126d721944b22c68ae55ecd04518ad11467d5798207557b443e84b97d82fd1de4d95ec559a74272d18a892c3509819ee28de2146608b280afcd32ce2e23c47a4a6090a496023d115142869e33920f2551859abd1e425824292c5f9077f8ef4057225e9c97525304fa28cc15796483859424fa49460c257266c5c24a5984883c250d7f9ee78ca4a215f251fe4951b84b048531849496af3040aa893057e305a6a3214ea1396296690abc68a9de6b5)
(br 136
(k 7 11 0xd107b2ccadd7c955c89ea329560bf515038c349082ebcdde7d1194a93ad11e648a2d5e1144ac7f9155efb11357a2d521fa65144256af25cfa8b9a32759b148b9a251862aa6d22a43892179abe463ec5781c48aaf1e71722d8aa92fe2acd)
(k 8 14 0x1721ae166c77990eb925a106af29c7a8c8f2c14abf431d525f8a921a371824ab4489a2c2d91960838bf572489f55e24a3ebf48a90ba08798faaf7d874a45a28bc9d66c50488a3155184ba8c9b5c8a31fa5125c9557952cd15e4e4bf66a4a1e683cb5258492d1a262a4e7d3362a0eaa341e1ab504ec241e5094ab043080d849f65547942ae5fa86834cbf849cc8aa4a21a895198279abc96ae56a16aaf1e7133fc9c9ae798f11af0d2745b590b54b49d4355e549a4b96287eae42861254b1c1fab89d487212a1bcc425e67ecfd1212afd918fd3a52e3cc6d12d7daa41e9062fa5431672b58aabc508b3c5d295191e112a33a4ea41afd9b35)))
(br 58
(br 142
(k 8 15 0x31c3eacd820a3a09166f29e7d5f88888f404e96888f5face1a9d122068b1cf69d26d7257b342168924442a6d6624289244a0aba4bd22fd4355e50b1414c4f1fd7e31451893c45413ea2e1bcda31afcd377877abcc50f62830360827b34d72bd12bf458d32266098a4544b8daff05f85bc59aaf688af15ef70bee921603e5145a1c40c36d2d0e74b4421ee952d0ec51161164f5790ebf59ab4224c577889a1286bfcf140418e02c1236456fe3064e30a3da211f2110a793dc8a95aaf1dea36985cc0d1308dc2dde33607151de92c043b8511a4a15690a0743f9ed470d5f8b90af80a122ac9c2bcf30b15e4064297b44c512580afd66b5)
(br 136
(k 8 17 0x1372759a74127484da3ea6b4d0958df253ed2a3cc8f36852d2160a54ef3ecb4c291f0d578f11b43ecdb2d15e428f70d54854cb43ee5a4b68ab926a3a65a81cc474a0677c9d66c51462be3230484accaf4e95223c63a1b2f2a4328fa4ae827dacd8afd4548a8a3137234c5722364bda2c75486d4543891679aa4b92755ecd14628da620ed104c656fb5486511b7d86f7b945a24c433a5c6d86b3450466bed52495de68b14315a2c15788194474a823a4cb15084d2d0e7bc941aefd28b044bd5ec5598435413ea2e59042e96612755eb30af7da2e46d2d148b3329e29508e438cd3f4efc598a0a451166650b55e78a2d7ead)
(k 8 13 0xa28fad73fd096095286a543cd2d5494226dd2060a555e54cbc4a8fb50966bf3a5fa0af93bec2555e59c1d2586b143de121c5258692f3a62a20638c94fd15e2be5e89c34e96282866a15f416892b1531451887d3caf425664abf58209e8b08b81a1c21d16ff0a36093f45b5c1f6b33be2a86abd7e40d72ad0a96382549e3f9ec22ef11174130972ad5f86d06d688d11b48a944c2ad0beb92a55ecd074b44a91dd361132e4f13ecf756b455e2b456a2c775f87da1aaf15e90983092e566b5)))
(br 136
(br 46
(k 8 12 0x1665fa744066a0c659952b931d0a2fca7a12b91350065a51632c14abf51513a0e991b1c63a624ba8ca75c95e26ab90715391eaf54b3425ce2455a20ca715491d09568c95722bc57c55355993527a96c558222a59081bbeba4c54586828a249d9aa2c6b94b57a4e7bacc2bd664488986887206d78aa557ead1231e66f63846ca6335a2c754844d0345afd5a1f444d0454c64455a35f0f1928b92546da087d346be63236938efb18891f6671e2ad9c844b44c722e3a0fa45d0483c961e870fa5f519688f1929f7291166384ad06560ca8b77bcd5e1418aab45664a3e9a21e2ad3ce8a10e79a26621f43cc7a60a249d8eabc4b85b578799bd3a1bcfb33ae566c5)
(br 142
(k 7 14 0x27468b142155a4e856b458bad0a7428d162dc429c60d550a2d2ad92a2a1fcad1549d62914315a218aef868da25636e1456b445698b0d22831606b31b44ea2c62b44a7426e214e68ab49d9ad7c2b5a24de122e4b307168a0677ab4a7af84eabcb329ca09a22fc5200ab69a6319a07d44abd8a2e53a0895fbbc4dacc328653eb455a870c71de45935a0a4aaf26d8a6692b166ef12d38b455af3)
(br 154
(k 7 13 0x1724abf42261a2324aabc3fdf6a936b144a8d15494e2a62a4bb34638b9608cd4b81bc955c95ec559a744e92a2a8c534434d8d62d5460d042fc68d550a1666f226d16290462a833d12ecd1e82cd0a413346b9662cd8a86d544492b2d09744d0452304c518a689044bb34344c14293a44d54164b344d044e8d1669d32d28931314bf0af9298a68acccaad)
(br 166
(k 7 11 0x2742fc5f98f55429194abf5150ef5f8c124f411a22bd2a2acb4ac969428aa3d24e3443a388d75550a2a9464a3062aad12a28892abcda14eb912abf3d8af2152e152af8ab346988788a335a2a96397e20e49c8abed07a9b444588968847a326d4a9532b282145a292916ef4355e1153c55f450ce0db2d57973310e99592545de226e0677c9d66c5)
(br 34
(br 190
(k 8 14 0x8de6d8342c8acbc4dd4d2315a66b445f9fefb15b090651fc83224175681eab4a9428c54550715a892cc56a5ce35f0957ea1a1667121a7799d8a17297669670db0307a32c34ef5684abf4cd454689f6c5b89150c17ea2a66c0c3f58a8abbd210c55699b0dca83196c9715a1dc2ea30fe2b5125992e711036ba1e48a16be8725a3459a7ea1a3446287a20ccab4c0c4dbbd5a12ecd3150d0b38683d818c577ab50e152c509297f691eaaaad2545a4342fe0690bec59c24aa9234355ad131ca414356cf67dc955a2fc97668b362a2b17)
(k 8 14 0x2b4a2bf451646cd49515152569f6a7a8292b14255fa21b2366a2a29e77a1a671c58a49d6724b032d2aac34ef568bf05fa2a5a4bb344abf5150ad689f6c5b8a1c3465a4acfb425fa8695b153234559a21b5521b6956ca4c68b38685fc8d9a2cd8a8ac5c7ea2a2a493acc3a49595abcd762845656af66bcc2fe5ac685545556afcd18685f98e25c5fbbe8a850c791a55fa2bc2a55f6918e4955f2366a2a1f75515b254543d892bbcd1579ae5f9673d068a4b6956c358b95))
(k 8 23 0x155495151a2c50c52c8ef4a9520caad405a241c92da456a253186d7c15a33ac687e05191f65eac8852b646a08d11a2ef2470dbd915436ce909230ada092386dec66a1b6719b21318951a2ef19b670c5449275ed670d4875a41c7da2463a5c87ac645accc1a9832ab4a318249d1e8ddec3161a8a99b6720e4291e56881b4509b392746ef6631de3161a548d72b5a353af8ad21a85255151a2c5b8a1c21aaf2cca9628d166868819aa8f46890d989955b2917566a1a8a8c762c5c4a831a145510a950af305a3153f42557f0d5693a15f5b13d4a8afa290f45cd14364b230a957c559a2542252a17e95778896888986abc2bd0d2c838abda2ad11521b2757a625cacc46cb33eca646caf34da245aa58b95))))))
(k 8 13 0xef31c7490d518855cb345c8e9077c9cb94388b1132cd8341495e68907132a455ec508bbbc315413ea2ec75c90931d5e5c45fc35669d28226aaa89e515057e42444cd466c342470d5f972591015f9b5de1446531422aaf629727d08aabd8a66a45a24ac95a6a631c50b12557a06c521227901579eebf043c055e4bb4566ad0ad60a421df2128c778c64da24799e5a2314790a368851abca77f8d3819e67d2623cd5e59a262a0895f9a2a37889b1fe42c1c8191368aa2ad1a20d844afcd3288cd8ba8e1ab5)))))))))))))

end OMA.W315Endpoint115

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro r h108 h113 hmid h106 h94 h100 h97 h115 h3 h15
  exact OMA.W315Endpoint115.closed_to 113 (by decide) [115] [106, 94, 100, 97] (by decide)
    OMA.W315Endpoint115.r_bits OMA.W315Endpoint115.b_bits OMA.W315Endpoint115.closed r h108 h113 hmid
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl
      exact h115)
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact h106
      · exact h94
      · exact h100
      · exact h97) h3 h15
