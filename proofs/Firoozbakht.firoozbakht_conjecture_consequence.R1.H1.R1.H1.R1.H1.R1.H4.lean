import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Proof of Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1.R1.H1.R1.H4
-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H4

open Real

abbrev Bit (word i : ℕ) := word.testBit i = true

private lemma or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]

private lemma shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i - s) := by
  simp [Bit]

def rep2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let x := rep2 p d
    x ||| (x <<< (p <<< d))

private lemma rep2_bit (p d i : ℕ) :
    Bit (rep2 p d) i ↔ ∃ j < 2 ^ d, i = p * j := by
  induction d generalizing i with
  | zero =>
    simp only [rep2, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      rw [hj0, Nat.mul_zero]
  | succ d ih =>
    rw [rep2, or_bit, shift_bit, ih, ih, Nat.shiftLeft_eq]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨hle, j, hj, hq⟩)
      · exact ⟨j, by rw [Nat.pow_succ]; omega, rfl⟩
      · refine ⟨2 ^ d + j, by rw [Nat.pow_succ]; omega, ?_⟩
        rw [Nat.mul_add]; omega
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j < 2 ^ d
      · exact Or.inl ⟨j, h, rfl⟩
      · right
        have hge : 2 ^ d ≤ j := by omega
        refine ⟨Nat.mul_le_mul_left p hge, j - 2 ^ d, by rw [Nat.pow_succ] at hj; omega, ?_⟩
        rw [Nat.mul_sub]

def markOne (d width p start mask : ℕ) : ℕ :=
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  if s < width then mask ||| (rep2 p d <<< s) else mask

private lemma markOne_preserves {d width p start mask i : ℕ} (h : Bit mask i) :
    Bit (markOne d width p start mask) i := by
  unfold markOne
  dsimp only
  split_ifs <;> first | exact or_bit.mpr (Or.inl h) | exact h

private lemma markOne_hits {d width p start mask i j : ℕ} (hp : 0 < p)
    (hw : width ≤ p * 2 ^ d) (hi : i < width) (hj : start + i = p * p / 2 + p * j) :
    Bit (markOne d width p start mask) i := by
  let i0 := p * p / 2
  let s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  have hrep : ∃ k : ℕ, i = s + p * k := by
    by_cases hle : start ≤ i0
    · refine ⟨j, ?_⟩
      dsimp [s, i0] at *
      rw [if_pos hle]
      omega
    · have hs_eq : s = (p - (start - i0) % p) % p := by dsimp [s]; rw [if_neg hle]
      set r := (start - i0) % p
      set q := (start - i0) / p
      have hdm : p * q + r = start - i0 := Nat.div_add_mod (start - i0) p
      have hrlt : r < p := Nat.mod_lt _ hp
      have hsum : p * q + r + i = p * j := by omega
      by_cases hr0 : r = 0
      · have hs0 : s = 0 := by rw [hs_eq, hr0, Nat.sub_zero, Nat.mod_self]
        have hqj : q ≤ j := Nat.le_of_mul_le_mul_left (by omega : p * q ≤ p * j) hp
        refine ⟨j - q, ?_⟩
        rw [hs0, zero_add, Nat.mul_sub]; omega
      · have hsr : s = p - r := by rw [hs_eq]; exact Nat.mod_eq_of_lt (by omega)
        have hqlt : q < j := Nat.lt_of_mul_lt_mul_left (by omega : p * q < p * j)
        refine ⟨j - q - 1, ?_⟩
        rw [hsr]
        have hmul : p * (j - q - 1) + p * q + p = p * j := by
          calc p * (j - q - 1) + p * q + p = p * (j - q - 1 + q + 1) := by ring
            _ = p * j := by congr 1; omega
        omega
  rcases hrep with ⟨k, hik⟩
  have hs : s < width := by omega
  have hk_lt : k < 2 ^ d := by
    have hpk : p * k < p * 2 ^ d := by omega
    exact Nat.lt_of_mul_lt_mul_left hpk
  unfold markOne
  dsimp only
  change Bit (if s < width then mask ||| (rep2 p d <<< s) else mask) i
  rw [if_pos hs, or_bit]
  right
  rw [shift_bit]
  exact ⟨by omega, (rep2_bit p d (i - s)).mpr ⟨k, hk_lt, by omega⟩⟩

private lemma markOne_only_comp {d width p start mask i : ℕ}
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (h : Bit (markOne d width p start mask) i) :
    Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
  unfold markOne at h
  set i0 := p * p / 2
  set s := if start ≤ i0 then i0 - start else (p - (start - i0) % p) % p
  change Bit (if s < width then mask ||| (rep2 p d <<< s) else mask) i at h
  split_ifs at h with hs
  · rw [or_bit] at h
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [shift_bit] at h
      rcases h with ⟨hle, hrep⟩
      rcases (rep2_bit p d (i - s)).mp hrep with ⟨k, _, hik⟩
      have hi_eq : i = s + p * k := by omega
      have hline : ∃ j : ℕ, start + i = i0 + p * j := by
        by_cases hst : start ≤ i0
        · refine ⟨k, ?_⟩
          have hs_eq : s = i0 - start := if_pos hst
          omega
        · have hs_eq : s = (p - (start - i0) % p) % p := if_neg hst
          set r := (start - i0) % p
          set q := (start - i0) / p
          have hdm : p * q + r = start - i0 := Nat.div_add_mod (start - i0) p
          have hrlt : r < p := Nat.mod_lt _ (by omega)
          by_cases hr0 : r = 0
          · have hs0 : s = 0 := by rw [hs_eq, hr0, Nat.sub_zero, Nat.mod_self]
            refine ⟨q + k, ?_⟩
            rw [Nat.mul_add]; omega
          · have hsr : s = p - r := by rw [hs_eq]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨q + 1 + k, ?_⟩
            have hmul : p * (q + 1 + k) = p * q + p + p * k := by ring
            omega
      rcases hline with ⟨j, hj⟩
      have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
      have hfact : 2 * (start + i) + 1 = p * (p + 2 * j) := by
        have h2i0 : 2 * i0 + 1 = p * p := by dsimp [i0]; omega
        calc 2 * (start + i) + 1 = 2 * (i0 + p * j) + 1 := by rw [hj]
          _ = (2 * i0 + 1) + 2 * (p * j) := by ring
          _ = p * p + 2 * (p * j) := by rw [h2i0]
          _ = p * (p + 2 * j) := by ring
      rw [hfact]
      exact Nat.not_prime_mul (by omega) (by omega)
  · exact Or.inl h

def markBucket (d width : ℕ) (ps : List ℕ) (start mask : ℕ) : ℕ :=
  ps.foldl (fun m p => markOne d width p start m) mask

private lemma markBucket_preserves (d width : ℕ) (ps : List ℕ) (start mask i : ℕ)
    (h : Bit mask i) : Bit (markBucket d width ps start mask) i := by
  induction ps generalizing mask with
  | nil => exact h
  | cons q qs ih => exact ih _ (markOne_preserves h)

private lemma markBucket_hits (d width : ℕ) (ps : List ℕ) (start mask i j p : ℕ)
    (hmem : p ∈ ps) (hp : 0 < p) (hw : width ≤ p * 2 ^ d) (hi : i < width)
    (hj : start + i = p * p / 2 + p * j) : Bit (markBucket d width ps start mask) i := by
  induction ps generalizing mask with
  | nil => simp at hmem
  | cons q qs ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact markBucket_preserves d width qs start _ i (markOne_hits hp hw hi hj)
    · exact ih _ htail

private lemma markBucket_only_comp (d width : ℕ) (ps : List ℕ) (start mask i : ℕ)
    (hps : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1)
    (h : Bit (markBucket d width ps start mask) i) :
    Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
  induction ps generalizing mask with
  | nil => exact Or.inl h
  | cons q qs ih =>
    rcases ih _ (fun p hp => hps p (List.mem_cons_of_mem _ hp)) h with h1 | h2
    · exact markOne_only_comp (hps q List.mem_cons_self).1 (hps q List.mem_cons_self).2 h1
    · exact Or.inr h2

def sieveBuckets (width : ℕ) (bks : List (ℕ × List ℕ)) (start : ℕ) : ℕ :=
  bks.foldl (fun mask bk => markBucket bk.1 width bk.2 start mask) (if start = 0 then 1 else 0)

private lemma sieveBuckets_foldl_preserves (width start i : ℕ) (bks : List (ℕ × List ℕ)) (mask : ℕ)
    (h : Bit mask i) :
    Bit (bks.foldl (fun m bk => markBucket bk.1 width bk.2 start m) mask) i := by
  induction bks generalizing mask with
  | nil => exact h
  | cons bk rest ih => exact ih _ (markBucket_preserves bk.1 width bk.2 start mask i h)

private lemma sieveBuckets_unit (width : ℕ) (bks : List (ℕ × List ℕ)) :
    Bit (sieveBuckets width bks 0) 0 := by
  apply sieveBuckets_foldl_preserves
  simp [Bit]

private lemma sieveBuckets_hits (width start i j p : ℕ) (bks : List (ℕ × List ℕ))
    (hmem : ∃ bk ∈ bks, p ∈ bk.2 ∧ width ≤ p * 2 ^ bk.1)
    (hp : 0 < p) (hi : i < width) (hj : start + i = p * p / 2 + p * j) :
    Bit (sieveBuckets width bks start) i := by
  unfold sieveBuckets
  generalize (if start = 0 then 1 else 0) = mask
  induction bks generalizing mask with
  | nil => rcases hmem with ⟨_, h, _⟩; simp at h
  | cons bk rest ih =>
    rcases hmem with ⟨bk', hbk', hp', hw'⟩
    rcases List.mem_cons.mp hbk' with rfl | hrest
    · exact sieveBuckets_foldl_preserves width start i rest _ (markBucket_hits bk'.1 width bk'.2 start mask i j p hp' hp hw' hi hj)
    · exact ih ⟨bk', hrest, hp', hw'⟩ _

private lemma unmarked_primeSeg {bks : List (ℕ × List ℕ)} {bound width start i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p % 2 = 1 → ∃ bk ∈ bks, p ∈ bk.2 ∧ width ≤ p * 2 ^ bk.1)
    (hi : i < width) (hxbound : 2 * (start + i) + 1 < (bound + 1) ^ 2)
    (hx : (sieveBuckets width bks start).testBit i = false) :
    (2 * (start + i) + 1).Prime := by
  let x := 2 * (start + i) + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hst : start = 0 := by dsimp [x] at eq; omega
    have hi0 : i = 0 := by dsimp [x] at eq; omega
    subst hst hi0
    have hu : (sieveBuckets width bks 0).testBit 0 = true := sieveBuckets_unit width bks
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have hprime : p.Prime := Nat.minFac_prime hn
  have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have hsmall : p ≤ bound := by
    by_contra! h
    have hs : (bound + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound + 1) ^ 2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p * q at eq
  have hodd : x % 2 = 1 := by dsimp [x]; omega
  have hop : p % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ p := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨q, eq⟩
    omega
  have hoq : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have : 2 ∣ x := dvd_trans h2 ⟨p, by rw [eq, Nat.mul_comm]⟩
    omega
  have hp : 0 < p := hprime.pos
  have hord : p ≤ q := by
    rw [eq, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp
  let j := (q - p) / 2
  have hqp : q = p + 2 * j := by dsimp [j]; omega
  have hmul : p * q = p * p + 2 * (p * j) := by rw [hqp]; ring
  have hsqodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hop]
  have hline : start + i = p * p / 2 + p * j := by dsimp [x] at eq; omega
  have hh : (sieveBuckets width bks start).testBit i = true :=
    sieveBuckets_hits width start i j p bks (complete p hsmall hprime hop) hp hi hline
  rw [hx] at hh
  contradiction

private lemma marked_not_primeSeg {bks : List (ℕ × List ℕ)} {width start i : ℕ}
    (hbks : ∀ bk ∈ bks, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1)
    (hx : (sieveBuckets width bks start).testBit i = true) :
    ¬ (2 * (start + i) + 1).Prime := by
  unfold sieveBuckets at hx
  have hstep : ∀ (bs : List (ℕ × List ℕ)) (mask : ℕ),
      (∀ bk ∈ bs, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1) →
      Bit (bs.foldl (fun m bk => markBucket bk.1 width bk.2 start m) mask) i →
      Bit mask i ∨ ¬ (2 * (start + i) + 1).Prime := by
    intro bs
    induction bs with
    | nil => intro mask _ hm; exact Or.inl hm
    | cons bk rest ih =>
      intro mask hok hm
      rcases ih _ (fun b hb => hok b (List.mem_cons_of_mem _ hb)) hm with h1 | h2
      · exact markBucket_only_comp bk.1 width bk.2 start mask i (hok bk List.mem_cons_self) h1
      · exact Or.inr h2
  rcases hstep bks _ hbks hx with h0 | hcomp
  · split_ifs at h0 with hst
    · subst hst
      simp only [Bit, Nat.testBit_one_eq_true_iff_self_eq_zero] at h0
      subst h0
      norm_num
    · simp [Bit] at h0
  · exact hcomp

/- == SWAR Parallel Popcount == -/

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private lemma pop_divide (left right word : ℕ) :
    population (left + right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private lemma pop_card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1 : ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

private lemma pop_le_width (width word : ℕ) : population width word ≤ width := by
  rw [pop_card_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

def lane (w x j : ℕ) : ℕ := (x >>> (j * w)) % (1 <<< w)

def makeMask (w : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w) - 1
  | k + 1 =>
    let m := makeMask w k
    m ||| (m <<< (w <<< (k + 1)))

private lemma or_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  have heq : (a ||| b) % 2 ^ n = a ||| b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_lor]
    by_cases hi : i < n
    · simp [hi]
    · have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb' : b.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, ha', hb']
  rw [← heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma makeMask_lt (w k : ℕ) : makeMask w k < 2 ^ (w * 2 ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (0 + 1) = 2 := by decide
    rw [hpow]
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hle : 2 ^ w ≤ 2 ^ (w * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ k ih =>
    rw [makeMask, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hexp : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    have hlo : makeMask w k < 2 ^ (S + S) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : makeMask w k * 2 ^ S < 2 ^ (S + S) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos S)
    rw [hexp]
    exact or_lt_two_pow hlo hhi

private lemma makeMask_testBit (w : ℕ) (hw : 0 < w) :
    ∀ (k i : ℕ), i < w * 2 ^ (k + 1) →
      (makeMask w k).testBit i = decide ((i / w) % 2 = 0) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp only [makeMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    have hlt : i < 2 * w := by simpa [Nat.pow_one, Nat.mul_comm] using hi
    by_cases h : i < w
    · have hd : i / w = 0 := Nat.div_eq_of_lt h
      simp [h, hd]
    · have hd : i / w = 1 := by
        have h1 : 1 ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        have h2 : i / w < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [h, hd]
  | succ k ih =>
    intro i hi
    rw [makeMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    set S := w * 2 ^ (k + 1)
    have hS : w * 2 ^ (k + 1 + 1) = S + S := by simp only [S, Nat.pow_succ]; ring
    by_cases hlt : i < S
    · have hge : ¬ (S ≤ i) := by omega
      simp [hge, ih i hlt]
    · have hge : S ≤ i := by omega
      have hm_false : (makeMask w k).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (makeMask_lt w k) (Nat.pow_le_pow_right (by decide) hge))
      have hi' : i - S < S := by omega
      rw [hm_false, Bool.false_or, decide_eq_true hge, Bool.true_and, ih (i - S) hi']
      have hdiv : i / w = (i - S) / w + 2 ^ (k + 1) := by
        have hrew : i = (i - S) + w * 2 ^ (k + 1) := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mul_div_left _ _ hw]
      rw [hdiv, Nat.add_mod]
      have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      rw [heven, Nat.add_zero, Nat.mod_mod]

private lemma base_add_digit {B : ℕ} (hB : 0 < B) :
    ∀ (j a b : ℕ), (∀ r ≤ j, (a / B ^ r) % B + (b / B ^ r) % B < B) →
      ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B ∧
      (a + b) / B ^ (j + 1) = a / B ^ (j + 1) + b / B ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro a b hcond
    have h0 := hcond 0 le_rfl
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one] at h0 ⊢
    have ha := Nat.div_add_mod a B
    have hb := Nat.div_add_mod b B
    have hq : (a + b) / B = a / B + b / B := by
      have heq : a + b = (a % B + b % B) + B * (a / B + b / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
    have hr : (a + b) % B = a % B + b % B := by
      have hab := Nat.div_add_mod (a + b) B
      rw [hq] at hab
      linarith
    exact ⟨hr, hq⟩
  | succ j ih =>
    intro a b hcond
    have hprev := ih a b (fun r hr => hcond r (by omega))
    have hstep := hcond (j + 1) le_rfl
    set a' := a / B ^ (j + 1)
    set b' := b / B ^ (j + 1)
    have hsum : (a + b) / B ^ (j + 1) = a' + b' := hprev.2
    have hq : (a' + b') / B = a' / B + b' / B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have heq : a' + b' = (a' % B + b' % B) + B * (a' / B + b' / B) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hstep, zero_add]
    have hmod : (a' + b') % B = a' % B + b' % B := by
      have ha' := Nat.div_add_mod a' B
      have hb' := Nat.div_add_mod b' B
      have hab' := Nat.div_add_mod (a' + b') B
      rw [hq] at hab'
      linarith
    refine ⟨by rw [hsum]; exact hmod, ?_⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [hsum]
    exact hq

def swarStep (w k : ℕ) (x : ℕ) : ℕ :=
  let m := makeMask w k
  (x &&& m) + ((x >>> w) &&& m)

private lemma lane_eq_div_mod (w x j : ℕ) : lane w x j = (x / 2 ^ (j * w)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

private lemma lane_and_makeMask_even {w k x j : ℕ} (hw : 0 < w) (hj : j < 2 ^ k) :
    lane (2 * w) (x &&& makeMask w k) j = lane w x (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_and]
  by_cases hb1 : b < w
  · have hb2 : b < 2 * w := by omega
    have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
      have h2 : j * 2 + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      nlinarith
    have hdiv : (j * (2 * w) + b) / w = 2 * j := by
      have hrew : j * (2 * w) + b = b + w * (2 * j) := by ring
      rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hb1, zero_add]
    rw [makeMask_testBit w hw k _ hidx, hdiv]
    have heq : j * (2 * w) + b = 2 * j * w + b := by ring
    simp [hb1, hb2, heq]
  · by_cases hb2 : b < 2 * w
    · have hidx : j * (2 * w) + b < w * 2 ^ (k + 1) := by
        have h2 : j * 2 + 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        nlinarith
      have hdiv : (j * (2 * w) + b) / w = 2 * j + 1 := by
        have hrew : j * (2 * w) + b = (b - w) + w * (2 * j + 1) := by
          have : w ≤ b := by omega
          have : b = (b - w) + w := by omega
          linarith
        rw [hrew, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega : b - w < w), zero_add]
      rw [makeMask_testBit w hw k _ hidx, hdiv]
      simp [hb1, hb2]
    · simp [hb1, hb2]

private lemma two_mul_lt_two_pow_two_mul {w : ℕ} (hw : 1 ≤ w) : 2 * w < 2 ^ (2 * w) := by
  induction w with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · have hih := ih (by omega)
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.pow_add]
      omega

private lemma swarStep_lane {w k x j : ℕ} (hw : 1 ≤ w) (hj : j < 2 ^ k)
    (hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w) :
    lane (2 * w) (swarStep w k x) j = lane w x (2 * j) + lane w x (2 * j + 1) := by
  unfold swarStep
  set m := makeMask w k
  set a := x &&& m
  set b := (x >>> w) &&& m
  have hw0 : 0 < w := by omega
  have hB : 0 < 2 ^ (2 * w) := Nat.two_pow_pos (2 * w)
  have hpow : ∀ r : ℕ, (2 ^ (2 * w)) ^ r = 2 ^ (r * (2 * w)) := by
    intro r; rw [← Nat.pow_mul, Nat.mul_comm]
  have hcond : ∀ r ≤ j, (a / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) + (b / (2 ^ (2 * w)) ^ r) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
    intro r hr
    rw [hpow r, ← lane_eq_div_mod, ← lane_eq_div_mod]
    have hrlt : r < 2 ^ k := lt_of_le_of_lt hr hj
    have ha : lane (2 * w) a r = lane w x (2 * r) := lane_and_makeMask_even hw0 hrlt
    have hb : lane (2 * w) b r = lane w x (2 * r + 1) := by
      rw [lane_and_makeMask_even hw0 hrlt]
      simp only [lane, ← Nat.shiftRight_add]
      congr 2; ring
    rw [ha, hb]
    have h1 : lane w x (2 * r) ≤ w := hinv (2 * r) (by rw [Nat.pow_succ]; omega)
    have h2 : lane w x (2 * r + 1) ≤ w := hinv (2 * r + 1) (by rw [Nat.pow_succ]; omega)
    have hlt := two_mul_lt_two_pow_two_mul hw
    omega
  have hres := (base_add_digit hB j a b hcond).1
  rw [lane_eq_div_mod, ← hpow j, hres, hpow j, ← lane_eq_div_mod, ← lane_eq_div_mod]
  rw [lane_and_makeMask_even hw0 hj, lane_and_makeMask_even hw0 hj]
  congr 1
  simp only [lane, ← Nat.shiftRight_add]
  congr 2; ring

def swarIter : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | s + 1, w, k, x => swarIter s (2 * w) (k - 1) (swarStep w k x)

private lemma swarIter_exact (orig : ℕ) :
    ∀ (s w k x : ℕ), 1 ≤ w → s ≤ k + 1 →
      (∀ r < 2 ^ (k + 1), lane w x r = population w (orig >>> (r * w))) →
      ∀ j < 2 ^ (k + 1 - s),
        lane (w * 2 ^ s) (swarIter s w k x) j = population (w * 2 ^ s) (orig >>> (j * (w * 2 ^ s))) := by
  intro s
  induction s with
  | zero =>
    intro w k x _ _ hbase j hj
    simpa [swarIter] using hbase j hj
  | succ s ih =>
    intro w k x hw hsk hbase j hj
    unfold swarIter
    have hinv : ∀ r < 2 ^ (k + 1), lane w x r ≤ w := fun r hr => by
      rw [hbase r hr]; exact pop_le_width w _
    have hstep : ∀ r < 2 ^ k,
        lane (2 * w) (swarStep w k x) r = population (2 * w) (orig >>> (r * (2 * w))) := by
      intro r hr
      rw [swarStep_lane hw hr hinv, hbase (2 * r) (by rw [Nat.pow_succ]; omega),
        hbase (2 * r + 1) (by rw [Nat.pow_succ]; omega)]
      rw [show 2 * w = w + w by ring, pop_divide w w, ← Nat.shiftRight_add]
      congr 2
      · ring
      · congr 1; ring
    by_cases hk0 : k = 0
    · subst hk0
      have hs0 : s = 0 := by omega
      subst hs0
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [swarIter, Nat.mul_comm] using hstep 0 (by decide)
    · have hkm : k - 1 + 1 = k := by omega
      have hih := ih (2 * w) (k - 1) (swarStep w k x) (by omega) (by omega) (by
        intro r hr; rw [hkm] at hr; exact hstep r hr) j (by
          have : k - 1 + 1 - s = k + 1 - (s + 1) := by omega
          rw [this]; exact hj)
      have hmul : 2 * w * 2 ^ s = w * 2 ^ (s + 1) := by rw [Nat.pow_succ]; ring
      simpa only [hmul] using hih

private lemma lane1_eq_pop1 (x r : ℕ) : lane 1 x r = population 1 (x >>> (r * 1)) := by
  unfold lane population
  simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_one, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.pow_one, Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  have hmod : (x >>> r) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ((x >>> r) % 2) <;> decide

private lemma swarIter_lane_gen (s k : ℕ) (hs : s ≤ k + 1) (x : ℕ) {j : ℕ} (hj : j < 2 ^ (k + 1 - s)) :
    lane (2 ^ s) (swarIter s 1 k x) j = population (2 ^ s) (x >>> (j * 2 ^ s)) := by
  have h := swarIter_exact x s 1 k x (by decide) hs (fun r _ => lane1_eq_pop1 x r) j hj
  simpa using h

private lemma card_false_W (W word : ℕ) :
    ((Finset.range W).filter (fun i => word.testBit i = false)).card =
      W - population W word := by
  have h1 : population W word = ((Finset.range W).filter (fun i => word.testBit i = true)).card :=
    pop_card_eq W word
  have hdisj : Disjoint ((Finset.range W).filter (fun i => word.testBit i = false))
      ((Finset.range W).filter (fun i => word.testBit i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    rw [hi1.2] at hi2
    exact Bool.false_ne_true hi2.2
  have hunion : ((Finset.range W).filter (fun i => word.testBit i = false)) ∪
      ((Finset.range W).filter (fun i => word.testBit i = true)) = Finset.range W := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    cases word.testBit i <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range, ← h1] at hsum
  omega

private lemma and_mask_eq_lane {s : ℕ} (hs : 3 ≤ s) (popped : ℕ)
    (hle : lane (2 ^ s) popped 0 ≤ 2 ^ s) :
    popped &&& (2 * 2 ^ s - 1) = lane (2 ^ s) popped 0 := by
  have hs1 : s + 1 ≤ 2 ^ s := by
    clear popped hle
    induction s with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  have hmod : popped &&& (2 * 2 ^ s - 1) = popped % 2 ^ (s + 1) := by
    rw [show 2 * 2 ^ s = 2 ^ (s + 1) by rw [Nat.pow_succ]; ring, Nat.and_two_pow_sub_one_eq_mod]
  have hlane : lane (2 ^ s) popped 0 = popped % 2 ^ (2 ^ s) := by
    simp [lane, Nat.shiftLeft_eq]
  rw [hmod, hlane]
  have hlt : popped % 2 ^ (2 ^ s) < 2 ^ (s + 1) := by
    rw [← hlane, Nat.pow_succ]
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    omega
  have hdvd : 2 ^ (s + 1) ∣ 2 ^ (2 ^ s) := Nat.pow_dvd_pow 2 hs1
  rw [← Nat.mod_mod_of_dvd popped hdvd, Nat.mod_eq_of_lt hlt]

/- == High-Precision Certified Log Bounds (scale 10^10) == -/

def atanh2Lo (q : ℕ) : ℕ :=
  let q2 := (q * q) / 1000000000
  let q3 := (q2 * q) / 1000000000
  let q5 := (q3 * q2) / 1000000000
  let q7 := (q5 * q2) / 1000000000
  let q9 := (q7 * q2) / 1000000000
  20 * q + (20 * q3) / 3 + (20 * q5) / 5 + (20 * q7) / 7 + (20 * q9) / 9

def atanh2Hi (q : ℕ) : ℕ :=
  let q2 := (q * q) / 1000000000 + 1
  let q3 := (q2 * q) / 1000000000 + 1
  let q5 := (q3 * q2) / 1000000000 + 1
  let q7 := (q5 * q2) / 1000000000 + 1
  let q9 := (q7 * q2) / 1000000000 + 1
  let q11 := (q9 * q2) / 1000000000 + 1
  20 * q + (20 * q3) / 3 + 1 + (20 * q5) / 5 + (20 * q7) / 7 + 1 + (20 * q9) / 9 + 1 + 2 * q11

def logLower10 (n : ℕ) : ℕ :=
  let e := n.log2
  let p2 := 1 <<< e
  if 2 * n ≤ 3 * p2 then
    let q := (1000000000 * (n - p2)) / (n + p2)
    e * 6931471803 + atanh2Lo q
  else
    let p2n := 2 * p2
    let q := (1000000000 * (p2n - n)) / (p2n + n) + 1
    (e + 1) * 6931471803 - atanh2Hi q

def logUpper10 (n : ℕ) : ℕ :=
  let e := n.log2
  let p2 := 1 <<< e
  if 2 * n ≤ 3 * p2 then
    let q := (1000000000 * (n - p2)) / (n + p2) + 1
    e * 6931471808 + atanh2Hi q
  else
    let p2n := 2 * p2
    let q := (1000000000 * (p2n - n)) / (p2n + n)
    (e + 1) * 6931471808 - atanh2Lo q

private lemma le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add hb (a := a)
    linarith
  have hr : (a : ℝ) < ((a / b + 1 : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hlt
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact ((div_lt_iff₀ hbp).mpr hr).le

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hr : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  have hbp : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact (le_div_iff₀ hbp).mpr hr

private lemma log_ratio_ge9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7 + (2 / 9 : ℝ) * t ^ 9 ≤
      Real.log ((1 + t) / (1 - t)) := by
  let P : ℝ → ℝ := fun u =>
    2 * u + (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 + (2 / 9 : ℝ) * u ^ 9
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - P u
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    dsimp [g, P]
    fun_prop (disch := assumption)
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt g ((1 + u)⁻¹ + (1 - u)⁻¹ - (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hdP : HasDerivAt P (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8) u := by
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * u ^ 2)) u := by
        simpa using (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
      have h5 : HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * x ^ 5) ((2 / 5 : ℝ) * (5 * u ^ 4)) u := by
        simpa using (hasDerivAt_pow 5 u).const_mul (2 / 5 : ℝ)
      have h7 : HasDerivAt (fun x : ℝ => (2 / 7 : ℝ) * x ^ 7) ((2 / 7 : ℝ) * (7 * u ^ 6)) u := by
        simpa using (hasDerivAt_pow 7 u).const_mul (2 / 7 : ℝ)
      have h9 : HasDerivAt (fun x : ℝ => (2 / 9 : ℝ) * x ^ 9) ((2 / 9 : ℝ) * (9 * u ^ 8)) u := by
        simpa using (hasDerivAt_pow 9 u).const_mul (2 / 9 : ℝ)
      exact ((((h1.fun_add h3).fun_add h5).fun_add h7).fun_add h9).congr_deriv (by ring)
    exact ((hd1.fun_sub hd2).fun_sub hdP).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 t)) := by
    intro u hu; rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv g u := by
    intro u hu; rw [interior_Icc] at hu; rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have heq : (1 + u)⁻¹ + (1 - u)⁻¹ - (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8) =
        2 * u ^ 10 / ((1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]; positivity
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by dsimp [g, P]; norm_num
  rw [hg0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g, P] at hle
  linarith

private lemma log_ratio_le11 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7 +
        (2 / 9 : ℝ) * t ^ 9 + (1 / 5 : ℝ) * t ^ 11 := by
  let Q : ℝ → ℝ := fun u =>
    2 * u + (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 +
      (2 / 9 : ℝ) * u ^ 9 + (1 / 5 : ℝ) * u ^ 11
  let h : ℝ → ℝ := fun u => Q u - (Real.log (1 + u) - Real.log (1 - u))
  have hcont : ContinuousOn h (Set.Icc 0 t) := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    dsimp [h, Q]
    fun_prop (disch := assumption)
  have hderiv_at : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt h ((2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8 + (11 / 5 : ℝ) * u ^ 10) -
        ((1 + u)⁻¹ + (1 - u)⁻¹)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u ((hasDerivAt_id' u).const_add 1)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu2).comp u
        (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring))
    have hdQ : HasDerivAt Q (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8 + (11 / 5 : ℝ) * u ^ 10) u := by
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 u := by simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) ((2 / 3 : ℝ) * (3 * u ^ 2)) u := by
        simpa using (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
      have h5 : HasDerivAt (fun x : ℝ => (2 / 5 : ℝ) * x ^ 5) ((2 / 5 : ℝ) * (5 * u ^ 4)) u := by
        simpa using (hasDerivAt_pow 5 u).const_mul (2 / 5 : ℝ)
      have h7 : HasDerivAt (fun x : ℝ => (2 / 7 : ℝ) * x ^ 7) ((2 / 7 : ℝ) * (7 * u ^ 6)) u := by
        simpa using (hasDerivAt_pow 7 u).const_mul (2 / 7 : ℝ)
      have h9 : HasDerivAt (fun x : ℝ => (2 / 9 : ℝ) * x ^ 9) ((2 / 9 : ℝ) * (9 * u ^ 8)) u := by
        simpa using (hasDerivAt_pow 9 u).const_mul (2 / 9 : ℝ)
      have h11 : HasDerivAt (fun x : ℝ => (1 / 5 : ℝ) * x ^ 11) ((1 / 5 : ℝ) * (11 * u ^ 10)) u := by
        simpa using (hasDerivAt_pow 11 u).const_mul (1 / 5 : ℝ)
      exact (((((h1.fun_add h3).fun_add h5).fun_add h7).fun_add h9).fun_add h11).congr_deriv (by ring)
    exact (hdQ.fun_sub (hd1.fun_sub hd2)).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 t)) := by
    intro u hu; rw [interior_Icc] at hu
    exact (hderiv_at u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Icc 0 t), 0 ≤ deriv h u := by
    intro u hu; rw [interior_Icc] at hu; rw [(hderiv_at u hu).deriv]
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hp2 : 0 < 1 - u := by linarith [hu.2]
    have heq : (2 + 2 * u ^ 2 + 2 * u ^ 4 + 2 * u ^ 6 + 2 * u ^ 8 + (11 / 5 : ℝ) * u ^ 10) -
        ((1 + u)⁻¹ + (1 - u)⁻¹) =
        u ^ 10 * (1 - 11 * u ^ 2) / (5 * (1 + u) * (1 - u)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]
    have hu_sq : u ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith [hu.1, hu.2]
    have hnum : 0 ≤ u ^ 10 * (1 - 11 * u ^ 2) := mul_nonneg (by positivity) (by linarith)
    exact div_nonneg hnum (by positivity)
  have hmono : MonotoneOn h (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv_nn
  have hle : h 0 ≤ h t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hh0 : h 0 = 0 := by dsimp [h, Q]; norm_num
  rw [hh0] at hle
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp [h, Q] at hle
  linarith

private lemma atanh2Lo_le {q : ℕ} {t : ℝ} (hq : (q : ℝ) / 1000000000 ≤ t) (ht1 : t < 1) :
    (atanh2Lo q : ℝ) / 10000000000 ≤ Real.log ((1 + t) / (1 - t)) := by
  unfold atanh2Lo
  dsimp only
  set u : ℝ := (q : ℝ) / 1000000000
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have ht_nn : 0 ≤ t := le_trans hu_nn hq
  set q2 := (q * q) / 1000000000
  set q3 := (q2 * q) / 1000000000
  set q5 := (q3 * q2) / 1000000000
  set q7 := (q5 * q2) / 1000000000
  set q9 := (q7 * q2) / 1000000000
  have hq2 : (q2 : ℝ) / 1000000000 ≤ u ^ 2 := by
    have h := nat_div_le_real (q * q) 1000000000 (by decide)
    push_cast at h; dsimp [u]; linarith [show ((q : ℝ) * q / 1000000000) / 1000000000 = ((q : ℝ) / 1000000000) ^ 2 by ring]
  have hq3 : (q3 : ℝ) / 1000000000 ≤ u ^ 3 := by
    have h := nat_div_le_real (q2 * q) 1000000000 (by decide)
    push_cast at h
    have hm : ((q2 : ℝ) / 1000000000) * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hq2 hu_nn
    dsimp [u] at hm ⊢; nlinarith
  have hq5 : (q5 : ℝ) / 1000000000 ≤ u ^ 5 := by
    have h := nat_div_le_real (q3 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : ((q3 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) ≤ u ^ 3 * u ^ 2 :=
      mul_le_mul hq3 hq2 (by positivity) (by positivity)
    nlinarith
  have hq7 : (q7 : ℝ) / 1000000000 ≤ u ^ 7 := by
    have h := nat_div_le_real (q5 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : ((q5 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) ≤ u ^ 5 * u ^ 2 :=
      mul_le_mul hq5 hq2 (by positivity) (by positivity)
    nlinarith
  have hq9 : (q9 : ℝ) / 1000000000 ≤ u ^ 9 := by
    have h := nat_div_le_real (q7 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : ((q7 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) ≤ u ^ 7 * u ^ 2 :=
      mul_le_mul hq7 hq2 (by positivity) (by positivity)
    nlinarith
  have hd3 := nat_div_le_real (20 * q3) 3 (by decide)
  have hd5 := nat_div_le_real (20 * q5) 5 (by decide)
  have hd7 := nat_div_le_real (20 * q7) 7 (by decide)
  have hd9 := nat_div_le_real (20 * q9) 9 (by decide)
  push_cast at hd3 hd5 hd7 hd9 ⊢
  have hu3 : u ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hu_nn hq 3
  have hu5 : u ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ hu_nn hq 5
  have hu7 : u ^ 7 ≤ t ^ 7 := pow_le_pow_left₀ hu_nn hq 7
  have hu9 : u ^ 9 ≤ t ^ 9 := pow_le_pow_left₀ hu_nn hq 9
  have hlog := log_ratio_ge9 ht_nn ht1
  dsimp [u] at hq
  linarith

private lemma le_atanh2Hi {q : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (hq : t ≤ (q : ℝ) / 1000000000)
    (hu_le : (q : ℝ) / 1000000000 ≤ 1 / 4) :
    Real.log ((1 + t) / (1 - t)) ≤ (atanh2Hi q : ℝ) / 10000000000 := by
  unfold atanh2Hi
  dsimp only
  set u : ℝ := (q : ℝ) / 1000000000
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  set q2 := (q * q) / 1000000000 + 1
  set q3 := (q2 * q) / 1000000000 + 1
  set q5 := (q3 * q2) / 1000000000 + 1
  set q7 := (q5 * q2) / 1000000000 + 1
  set q9 := (q7 * q2) / 1000000000 + 1
  set q11 := (q9 * q2) / 1000000000 + 1
  have hq2 : u ^ 2 ≤ (q2 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q * q) 1000000000 (by decide)
    push_cast at h; dsimp [q2, u]; push_cast
    linarith [show ((q : ℝ) * q / 1000000000) / 1000000000 = ((q : ℝ) / 1000000000) ^ 2 by ring]
  have hq3 : u ^ 3 ≤ (q3 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q2 * q) 1000000000 (by decide)
    push_cast at h
    have hm : u ^ 2 * u ≤ ((q2 : ℝ) / 1000000000) * u := mul_le_mul_of_nonneg_right hq2 hu_nn
    dsimp [q3, u] at hm ⊢; push_cast; nlinarith
  have hq5 : u ^ 5 ≤ (q5 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q3 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : u ^ 3 * u ^ 2 ≤ ((q3 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) :=
      mul_le_mul hq3 hq2 (by positivity) (by positivity)
    dsimp [q5]; push_cast; nlinarith
  have hq7 : u ^ 7 ≤ (q7 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q5 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : u ^ 5 * u ^ 2 ≤ ((q5 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) :=
      mul_le_mul hq5 hq2 (by positivity) (by positivity)
    dsimp [q7]; push_cast; nlinarith
  have hq9 : u ^ 9 ≤ (q9 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q7 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : u ^ 7 * u ^ 2 ≤ ((q7 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) :=
      mul_le_mul hq7 hq2 (by positivity) (by positivity)
    dsimp [q9]; push_cast; nlinarith
  have hq11 : u ^ 11 ≤ (q11 : ℝ) / 1000000000 := by
    have h := le_nat_div_add_one (q9 * q2) 1000000000 (by decide)
    push_cast at h
    have hm : u ^ 9 * u ^ 2 ≤ ((q9 : ℝ) / 1000000000) * ((q2 : ℝ) / 1000000000) :=
      mul_le_mul hq9 hq2 (by positivity) (by positivity)
    dsimp [q11]; push_cast; nlinarith
  have hd3 := le_nat_div_add_one (20 * q3) 3 (by decide)
  have hd5 : (20 * q5) / 5 = 4 * q5 := by omega
  have hd7 := le_nat_div_add_one (20 * q7) 7 (by decide)
  have hd9 := le_nat_div_add_one (20 * q9) 9 (by decide)
  rw [hd5]
  push_cast at hd3 hd7 hd9 ⊢
  have ht3 : t ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ ht0 hq 3
  have ht5 : t ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ ht0 hq 5
  have ht7 : t ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ ht0 hq 7
  have ht9 : t ^ 9 ≤ u ^ 9 := pow_le_pow_left₀ ht0 hq 9
  have ht11 : t ^ 11 ≤ u ^ 11 := pow_le_pow_left₀ ht0 hq 11
  have hlog := log_ratio_le11 ht0 (le_trans hq hu_le)
  dsimp [u] at hq
  linarith

private lemma atanh2Hi_le_bound {q : ℕ} (hq : q ≤ 150000000) : atanh2Hi q ≤ 6931471803 := by
  unfold atanh2Hi
  dsimp only
  set q2 := (q * q) / 1000000000 + 1
  set q3 := (q2 * q) / 1000000000 + 1
  set q5 := (q3 * q2) / 1000000000 + 1
  set q7 := (q5 * q2) / 1000000000 + 1
  set q9 := (q7 * q2) / 1000000000 + 1
  set q11 := (q9 * q2) / 1000000000 + 1
  have hq2 : q2 ≤ 22500001 := by
    have : q * q ≤ 22500000 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  have hq3 : q3 ≤ 3375002 := by
    have : q2 * q ≤ 3375001 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  have hq5 : q5 ≤ 75939 := by
    have : q3 * q2 ≤ 75938 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  have hq7 : q7 ≤ 1710 := by
    have : q5 * q2 ≤ 1709 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  have hq9 : q9 ≤ 40 := by
    have : q7 * q2 ≤ 39 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  have hq11 : q11 ≤ 2 := by
    have : q9 * q2 ≤ 1 * 1000000000 := by nlinarith
    have := Nat.div_le_of_le_mul this
    omega
  omega

private lemma logLower10_le {n : ℕ} (hn : 1 ≤ n) :
    (logLower10 n : ℝ) / 10000000000 ≤ Real.log (n : ℝ) := by
  unfold logLower10
  dsimp only
  set e := n.log2
  set p2 := 1 <<< e
  have hp2_eq : p2 = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]
  have he_le : p2 ≤ n := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * p2 := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.pow_succ] at this
    linarith
  have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  split_ifs with hcase
  · set q := (1000000000 * (n - p2)) / (n + p2)
    have hq_nat : q * (n + p2) ≤ 1000000000 * (n - p2) := Nat.div_mul_le_self _ _
    have hq_r : (q : ℝ) * ((n : ℝ) + (p2 : ℝ)) ≤ 1000000000 * ((n : ℝ) - (p2 : ℝ)) := by
      have h1 : ((q * (n + p2) : ℕ) : ℝ) ≤ ((1000000000 * (n - p2) : ℕ) : ℝ) := by exact_mod_cast hq_nat
      push_cast [Nat.cast_sub he_le] at h1; exact h1
    set t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
    have hnp_r : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
    have hq_le_t : (q : ℝ) / 1000000000 ≤ t := by
      dsimp [t]; rw [div_le_div_iff₀ (by norm_num) hnp_r]; linarith
    have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hnp_r]; linarith
    have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
      dsimp [t]
      have hd : 1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (p2 : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hu : 1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hp2_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = Real.log (n : ℝ) - (e : ℝ) * Real.log 2 := by
      rw [hratio, Real.log_div hn_r.ne' hp2_r.ne', hp2_eq]; simp [Real.log_pow]
    have hat := atanh2Lo_le hq_le_t ht_lt1
    rw [hlog_sub] at hat
    have he_mul : (e : ℝ) * (6931471803 / 10000000000 : ℝ) ≤ (e : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
    push_cast; linarith
  · set p2n := 2 * p2
    set q := (1000000000 * (p2n - n)) / (p2n + n) + 1
    have hnp_pos : 0 < p2n + n := by omega
    have hq_bound : q ≤ 150000000 := by
      have hlt : 1000000000 * (p2n - n) < 149999999 * (p2n + n) := by omega
      have hdiv : (1000000000 * (p2n - n)) / (p2n + n) < 149999999 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    have hsub_le : atanh2Hi q ≤ (e + 1) * 6931471803 := by
      have h1 := atanh2Hi_le_bound hq_bound
      have h2 : 6931471803 ≤ (e + 1) * 6931471803 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hq_gt_nat : 1000000000 * (p2n - n) < q * (p2n + n) := by
      have := Nat.lt_div_mul_add hnp_pos (a := 1000000000 * (p2n - n))
      dsimp [q]; linarith
    have hq_gt_r : 1000000000 * ((p2n : ℝ) - (n : ℝ)) < (q : ℝ) * ((p2n : ℝ) + (n : ℝ)) := by
      have h1 : ((1000000000 * (p2n - n) : ℕ) : ℝ) < ((q * (p2n + n) : ℕ) : ℝ) := by exact_mod_cast hq_gt_nat
      push_cast [Nat.cast_sub (le_of_lt hn_lt)] at h1; exact h1
    set t : ℝ := ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ))
    have hp2n_r : (0 : ℝ) < (p2n : ℝ) := by dsimp [p2n]; push_cast; linarith
    have hnp_r : (0 : ℝ) < (p2n : ℝ) + (n : ℝ) := by linarith
    have ht_nn : 0 ≤ t := by
      dsimp [t]; apply div_nonneg _ hnp_r.le
      have : (n : ℝ) ≤ (p2n : ℝ) := by exact_mod_cast le_of_lt hn_lt
      linarith
    have ht_le_u : t ≤ (q : ℝ) / 1000000000 := by
      dsimp [t]; rw [div_le_div_iff₀ hnp_r (by norm_num)]; linarith
    have hu_le : (q : ℝ) / 1000000000 ≤ 1 / 4 := by
      have : (q : ℝ) ≤ 150000000 := by exact_mod_cast hq_bound
      linarith
    have hratio : (1 + t) / (1 - t) = (p2n : ℝ) / (n : ℝ) := by
      dsimp [t]
      have hd : 1 - ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hu : 1 + ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (p2n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hn_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = ((e + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (n : ℝ) := by
      rw [hratio, Real.log_div hp2n_r.ne' hn_r.ne']
      have hp2n_eq : (p2n : ℝ) = (2 : ℝ) ^ (e + 1) := by dsimp [p2n]; rw [hp2_eq, pow_succ]; push_cast; ring
      rw [hp2n_eq, Real.log_pow]
    have hat := le_atanh2Hi ht_nn ht_le_u hu_le
    rw [hlog_sub] at hat
    have he_mul : ((e + 1 : ℕ) : ℝ) * (6931471803 / 10000000000 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    rw [Nat.cast_sub hsub_le]
    push_cast at hat he_mul ⊢
    linarith

private lemma le_logUpper10 {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (logUpper10 n : ℝ) / 10000000000 := by
  unfold logUpper10
  dsimp only
  set e := n.log2
  set p2 := 1 <<< e
  have hp2_eq : p2 = 2 ^ e := by simp [p2, Nat.shiftLeft_eq]
  have he_le : p2 ≤ n := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * p2 := by
    rw [hp2_eq, show e = Nat.log 2 n from Nat.log2_eq_log_two]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [Nat.pow_succ] at this
    linarith
  have hp2_pos : 0 < p2 := by rw [hp2_eq]; positivity
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  split_ifs with hcase
  · set q := (1000000000 * (n - p2)) / (n + p2) + 1
    have hnp_pos : 0 < n + p2 := by omega
    have hq_bound : q ≤ 200000001 := by
      have hlt : 1000000000 * (n - p2) < 200000001 * (n + p2) := by omega
      have hdiv : (1000000000 * (n - p2)) / (n + p2) < 200000001 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    have hq_gt_nat : 1000000000 * (n - p2) < q * (n + p2) := by
      have := Nat.lt_div_mul_add hnp_pos (a := 1000000000 * (n - p2))
      dsimp [q]; linarith
    have hq_gt_r : 1000000000 * ((n : ℝ) - (p2 : ℝ)) < (q : ℝ) * ((n : ℝ) + (p2 : ℝ)) := by
      have h1 : ((1000000000 * (n - p2) : ℕ) : ℝ) < ((q * (n + p2) : ℕ) : ℝ) := by exact_mod_cast hq_gt_nat
      push_cast [Nat.cast_sub he_le] at h1; exact h1
    set t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
    have hnp_r : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
    have ht_nn : 0 ≤ t := by
      dsimp [t]; apply div_nonneg _ hnp_r.le
      have : (p2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast he_le
      linarith
    have ht_le_u : t ≤ (q : ℝ) / 1000000000 := by
      dsimp [t]; rw [div_le_div_iff₀ hnp_r (by norm_num)]; linarith
    have hu_le : (q : ℝ) / 1000000000 ≤ 1 / 4 := by
      have : (q : ℝ) ≤ 200000001 := by exact_mod_cast hq_bound
      linarith
    have hratio : (1 + t) / (1 - t) = (n : ℝ) / (p2 : ℝ) := by
      dsimp [t]
      have hd : 1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (p2 : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hu : 1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + (p2 : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hp2_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = Real.log (n : ℝ) - (e : ℝ) * Real.log 2 := by
      rw [hratio, Real.log_div hn_r.ne' hp2_r.ne', hp2_eq]; simp [Real.log_pow]
    have hat := le_atanh2Hi ht_nn ht_le_u hu_le
    rw [hlog_sub] at hat
    have he_mul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (6931471808 / 10000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
    push_cast; linarith
  · set p2n := 2 * p2
    set q := (1000000000 * (p2n - n)) / (p2n + n)
    have hq_nat : q * (p2n + n) ≤ 1000000000 * (p2n - n) := Nat.div_mul_le_self _ _
    have hq_r : (q : ℝ) * ((p2n : ℝ) + (n : ℝ)) ≤ 1000000000 * ((p2n : ℝ) - (n : ℝ)) := by
      have h1 : ((q * (p2n + n) : ℕ) : ℝ) ≤ ((1000000000 * (p2n - n) : ℕ) : ℝ) := by exact_mod_cast hq_nat
      push_cast [Nat.cast_sub (le_of_lt hn_lt)] at h1; exact h1
    set t : ℝ := ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ))
    have hp2n_r : (0 : ℝ) < (p2n : ℝ) := by dsimp [p2n]; push_cast; linarith
    have hnp_r : (0 : ℝ) < (p2n : ℝ) + (n : ℝ) := by linarith
    have hq_le_t : (q : ℝ) / 1000000000 ≤ t := by
      dsimp [t]; rw [div_le_div_iff₀ (by norm_num) hnp_r]; linarith
    have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hnp_r]; linarith
    have hratio : (1 + t) / (1 - t) = (p2n : ℝ) / (n : ℝ) := by
      dsimp [t]
      have hd : 1 - ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      have hu : 1 + ((p2n : ℝ) - (n : ℝ)) / ((p2n : ℝ) + (n : ℝ)) = 2 * (p2n : ℝ) / ((p2n : ℝ) + (n : ℝ)) := by
        field_simp [hnp_r.ne']; ring
      rw [hu, hd]; field_simp [hnp_r.ne', hn_r.ne']
    have hlog_sub : Real.log ((1 + t) / (1 - t)) = ((e + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (n : ℝ) := by
      rw [hratio, Real.log_div hp2n_r.ne' hn_r.ne']
      have hp2n_eq : (p2n : ℝ) = (2 : ℝ) ^ (e + 1) := by dsimp [p2n]; rw [hp2_eq, pow_succ]; push_cast; ring
      rw [hp2n_eq, Real.log_pow]
    have hat := atanh2Lo_le hq_le_t ht_lt1
    rw [hlog_sub] at hat
    have he_mul : ((e + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((e + 1 : ℕ) : ℝ) * (6931471808 / 10000000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have hsub_cast : (((e + 1) * 6931471808 : ℕ) : ℝ) - (atanh2Lo q : ℝ) ≤
        ((((e + 1) * 6931471808 - atanh2Lo q : ℕ) : ℝ)) := by
      by_cases hle : atanh2Lo q ≤ (e + 1) * 6931471808
      · rw [Nat.cast_sub hle]
      · have : (e + 1) * 6931471808 - atanh2Lo q = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        rw [this, Nat.cast_zero]
        have : (((e + 1) * 6931471808 : ℕ) : ℝ) ≤ (atanh2Lo q : ℝ) := by exact_mod_cast le_of_not_ge hle
        linarith
    push_cast at hat he_mul hsub_cast ⊢
    linarith

/- == Two-Sided Theta Step == -/

private lemma theta_step_both {W st word : ℕ} (hW : 1 ≤ W)
    (hprime : ∀ i < W, word.testBit i = false → (2 * (st + i) + 1).Prime)
    (hcomp : ∀ i < W, word.testBit i = true → ¬ (2 * (st + i) + 1).Prime) :
    ((((if st = 0 then 6931471803 else 0) + (W - population W word) * logLower10 (max (2 * st + 1) 3) : ℕ) : ℝ) / 10000000000 ≤
      Chebyshev.theta ((2 * (st + W) : ℕ) : ℝ) - Chebyshev.theta ((2 * st : ℕ) : ℝ)) ∧
    (Chebyshev.theta ((2 * (st + W) : ℕ) : ℝ) - Chebyshev.theta ((2 * st : ℕ) : ℝ) ≤
      (((if st = 0 then 6931471808 else 0) + (W - population W word) * logUpper10 (2 * (st + W)) : ℕ) : ℝ) / 10000000000) := by
  set L := 2 * st
  set R := 2 * (st + W)
  set lo := max (2 * st + 1) 3
  have hthetaL : Chebyshev.theta (L : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 L).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hthetaR : Chebyshev.theta (R : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
  have hdisj : Disjoint ((Finset.Ioc 0 L).filter Nat.Prime) ((Finset.Ioc L R).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : ((Finset.Ioc 0 L).filter Nat.Prime) ∪ ((Finset.Ioc L R).filter Nat.Prime) =
      (Finset.Ioc 0 R).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]; dsimp [L, R]; omega
    · simp [hp]
  have hdiff : Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) =
      ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [hthetaR, hthetaL, ← hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  let F := (Finset.range W).filter (fun i => word.testBit i = false)
  let S := F.image (fun i => 2 * (st + i) + 1)
  have hinj : Function.Injective (fun i : ℕ => 2 * (st + i) + 1) := by
    intro a b hab; dsimp only at hab; omega
  have hcard : S.card = W - population W word := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_false_W W word
  have hlo_ge1 : 1 ≤ lo := by dsimp [lo]; omega
  have hR_ge1 : 1 ≤ R := by dsimp [R]; omega
  have hlog_lo : (logLower10 lo : ℝ) / 10000000000 ≤ Real.log (lo : ℝ) := logLower10_le hlo_ge1
  have hlog_hi : Real.log (R : ℝ) ≤ (logUpper10 R : ℝ) / 10000000000 := le_logUpper10 hR_ge1
  have hS_lo : (S.card : ℝ) * ((logLower10 lo : ℝ) / 10000000000) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc (S.card : ℝ) * ((logLower10 lo : ℝ) / 10000000000)
        = ∑ _p ∈ S, ((logLower10 lo : ℝ) / 10000000000) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_image] at hp
          rcases hp with ⟨i, hi, rfl⟩
          simp only [F, Finset.mem_filter, Finset.mem_range] at hi
          have hpr : (2 * (st + i) + 1).Prime := hprime i hi.1 hi.2
          have hge3 : 3 ≤ 2 * (st + i) + 1 := by have := hpr.two_le; omega
          have hge_lo : lo ≤ 2 * (st + i) + 1 := by dsimp [lo]; omega
          exact hlog_lo.trans (Real.log_le_log (by exact_mod_cast (show 0 < lo by omega)) (by exact_mod_cast hge_lo))
  have hS_hi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * ((logUpper10 R : ℝ) / 10000000000) := by
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, ((logUpper10 R : ℝ) / 10000000000) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_image] at hp
          rcases hp with ⟨i, hi, rfl⟩
          simp only [F, Finset.mem_filter, Finset.mem_range] at hi
          have hle_R : 2 * (st + i) + 1 ≤ R := by dsimp [R]; omega
          exact (Real.log_le_log (by positivity) (by exact_mod_cast hle_R)).trans hlog_hi
      _ = (S.card : ℝ) * ((logUpper10 R : ℝ) / 10000000000) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmem_S_iff : ∀ p, p ∈ S ↔ L < p ∧ p ≤ R ∧ p.Prime ∧ p % 2 = 1 := by
    intro p
    constructor
    · intro hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨i, hi, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨by dsimp [L]; omega, by dsimp [R]; omega, hprime i hi.1 hi.2, by omega⟩
    · rintro ⟨hpL, hpR, hpr, hodd⟩
      rw [Finset.mem_image]
      refine ⟨(p - 1) / 2 - st, ?_, by dsimp [L] at hpL; omega⟩
      simp only [F, Finset.mem_filter, Finset.mem_range]
      have hi : (p - 1) / 2 - st < W := by dsimp [L, R] at *; omega
      refine ⟨hi, ?_⟩
      cases hb : word.testBit ((p - 1) / 2 - st) with
      | false => rfl
      | true =>
        exfalso
        have hnp := hcomp _ hi hb
        have heq : 2 * (st + ((p - 1) / 2 - st)) + 1 = p := by dsimp [L] at hpL; omega
        rw [heq] at hnp
        exact hnp hpr
  by_cases hst0 : st = 0
  · subst hst0
    have h2_notin : 2 ∉ S := by
      intro h2; have := (hmem_S_iff 2).mp h2; omega
    have hset : (Finset.Ioc L R).filter Nat.Prime = insert 2 S := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, hmem_S_iff]
      constructor
      · rintro ⟨⟨hpL, hpR⟩, hpr⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · right
          have hodd : p % 2 = 1 := by
            rcases hpr.eq_two_or_odd with rfl | ho
            · contradiction
            · exact ho
          exact ⟨hpL, hpR, hpr, hodd⟩
      · rintro (rfl | ⟨hpL, hpR, hpr, _⟩)
        · exact ⟨⟨by dsimp [L]; omega, by dsimp [R]; omega⟩, Nat.prime_two⟩
        · exact ⟨⟨hpL, hpR⟩, hpr⟩
    rw [hset, Finset.sum_insert h2_notin, if_pos rfl, if_pos rfl]
    rw [hcard] at hS_lo hS_hi
    have h2lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h2hi : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) := by have := Real.log_two_lt_d9; linarith
    have hlog2_eq : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
    rw [hlog2_eq]
    push_cast
    constructor <;> linarith
  · have hset : (Finset.Ioc L R).filter Nat.Prime = S := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, hmem_S_iff]
      constructor
      · rintro ⟨⟨hpL, hpR⟩, hpr⟩
        have hodd : p % 2 = 1 := by
          rcases hpr.eq_two_or_odd with rfl | ho
          · dsimp [L] at hpL; omega
          · exact ho
        exact ⟨hpL, hpR, hpr, hodd⟩
      · rintro ⟨hpL, hpR, hpr, _⟩
        exact ⟨⟨hpL, hpR⟩, hpr⟩
    rw [hset, if_neg hst0, if_neg hst0, zero_add, zero_add]
    rw [hcard] at hS_lo hS_hi
    push_cast
    constructor <;> linarith


def pow10_40 : ℕ := 10000000000000000000000000000000000000000

def blockOkU (L R U accLo accHiR : ℕ) : Bool :=
  if 90000000 < R ∧ L < 250000000 then
    let U3 := U * U * U
    decide (R * 10000000000 * U3 ≤ accLo * U3 + L * pow10_40 ∧
            accHiR * U3 ≤ L * 10000000000 * U3 + L * pow10_40)
  else true

def processPopped (W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, st, popped, accLo, accHi =>
    let L := 2 * st
    let R := 2 * (st + W)
    let cnt := W - (popped &&& (2 * W - 1))
    let lo := max (2 * st + 1) 3
    let U := logUpper10 R
    let accLo' := accLo + (if st = 0 then 6931471803 else 0) + cnt * logLower10 lo
    let accHi' := accHi + (if st = 0 then 6931471808 else 0) + cnt * U
    if blockOkU L R U accLo accHi' then some (accLo', accHi') else none
  | d + 1, st, popped, accLo, accHi =>
    let half := W <<< d
    match processPopped W d st (popped % (1 <<< half)) accLo accHi with
    | none => none
    | some (lo1, hi1) => processPopped W d (st + half) (popped >>> half) lo1 hi1

private def Covered (st len : ℕ) : Prop :=
  ∀ n : ℕ, n < 1250000 →
    2 * st ≤ 90000000 + 128 * n →
    90000000 + 128 * n + 128 ≤ 2 * (st + len) →
    let a : ℝ := 90000000 + 128 * (n : ℝ)
    let b := a + 128
    b - a / Real.log b ^ 3 ≤ Chebyshev.theta a ∧
    Chebyshev.theta b ≤ a + a / Real.log b ^ 3

private lemma blockOkU_covered {W st accLo accHiR : ℕ}
    (hinvLo : (accLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ))
    (hinvHi : Chebyshev.theta ((2 * (st + W) : ℕ) : ℝ) ≤ (accHiR : ℝ) / 10000000000)
    (hok : blockOkU (2 * st) (2 * (st + W)) (logUpper10 (2 * (st + W))) accLo accHiR = true) :
    Covered st W := by
  intro n hn hLa hbR
  set L := 2 * st
  set R := 2 * (st + W)
  set aN := 90000000 + 128 * n
  set bN := aN + 128
  have hRgt : 90000000 < R := by dsimp [R, bN, aN] at *; omega
  have hLlt : L < 250000000 := by dsimp [L, aN] at *; omega
  unfold blockOkU at hok
  rw [if_pos ⟨hRgt, hLlt⟩] at hok
  obtain ⟨hnatLo, hnatHi⟩ := of_decide_eq_true hok
  set U := logUpper10 R
  have hR_ge1 : 1 ≤ R := by omega
  have hlogR_le : Real.log (R : ℝ) ≤ (U : ℝ) / 10000000000 := le_logUpper10 hR_ge1
  have hbN_gt1 : (1 : ℝ) < (bN : ℝ) := by
    have : 1 < bN := by dsimp [bN, aN]; omega
    exact_mod_cast this
  have hlogb_pos : 0 < Real.log (bN : ℝ) := Real.log_pos hbN_gt1
  have hlogb_le_R : Real.log (bN : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hbR)
  have hlogb_le_U : Real.log (bN : ℝ) ≤ (U : ℝ) / 10000000000 := le_trans hlogb_le_R hlogR_le
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hU3_pos : (0 : ℝ) < ((U : ℝ)) ^ 3 := pow_pos hU_pos 3
  have hpow3 : (Real.log (bN : ℝ)) ^ 3 ≤ ((U : ℝ) / 10000000000) ^ 3 :=
    pow_le_pow_left₀ hlogb_pos.le hlogb_le_U 3
  have hL_le_a : (L : ℝ) ≤ (aN : ℝ) := by exact_mod_cast hLa
  have hb_le_R : (bN : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbR
  have hfrac : (L : ℝ) / ((U : ℝ) / 10000000000) ^ 3 ≤ (aN : ℝ) / (Real.log (bN : ℝ)) ^ 3 :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg L) (pow_pos hlogb_pos 3) hpow3).trans
      (div_le_div_of_nonneg_right hL_le_a (pow_nonneg hlogb_pos.le 3))
  have hfrac_eq : (L : ℝ) / ((U : ℝ) / 10000000000) ^ 3 = (L : ℝ) * (10 : ℝ) ^ 30 / (U : ℝ) ^ 3 := by
    field_simp [hU_pos.ne']; ring
  have hrealLo : (R : ℝ) * 10000000000 * (U : ℝ) ^ 3 ≤ (accLo : ℝ) * (U : ℝ) ^ 3 + (L : ℝ) * (10 : ℝ) ^ 40 := by
    have h : ((R * 10000000000 * (U * U * U) : ℕ) : ℝ) ≤
        ((accLo * (U * U * U) + L * pow10_40 : ℕ) : ℝ) := by exact_mod_cast hnatLo
    push_cast [pow10_40] at h
    nlinarith [show (U : ℝ) * (U : ℝ) * (U : ℝ) = (U : ℝ) ^ 3 by ring]
  have hrealHi : (accHiR : ℝ) * (U : ℝ) ^ 3 ≤ (L : ℝ) * 10000000000 * (U : ℝ) ^ 3 + (L : ℝ) * (10 : ℝ) ^ 40 := by
    have h : ((accHiR * (U * U * U) : ℕ) : ℝ) ≤
        ((L * 10000000000 * (U * U * U) + L * pow10_40 : ℕ) : ℝ) := by exact_mod_cast hnatHi
    push_cast [pow10_40] at h
    nlinarith [show (U : ℝ) * (U : ℝ) * (U : ℝ) = (U : ℝ) ^ 3 by ring]
  have hdivLo : (R : ℝ) - (L : ℝ) * (10 : ℝ) ^ 30 / (U : ℝ) ^ 3 ≤ (accLo : ℝ) / 10000000000 := by
    have h1 : ((R : ℝ) * 10000000000 - (accLo : ℝ)) * (U : ℝ) ^ 3 ≤ (L : ℝ) * (10 : ℝ) ^ 40 := by linarith
    have h2 : (R : ℝ) * 10000000000 - (accLo : ℝ) ≤ (L : ℝ) * (10 : ℝ) ^ 40 / (U : ℝ) ^ 3 :=
      (le_div_iff₀ hU3_pos).mpr h1
    have h3 : ((L : ℝ) * (10 : ℝ) ^ 40 / (U : ℝ) ^ 3) / 10000000000 = (L : ℝ) * (10 : ℝ) ^ 30 / (U : ℝ) ^ 3 := by ring
    linarith
  have hdivHi : (accHiR : ℝ) / 10000000000 ≤ (L : ℝ) + (L : ℝ) * (10 : ℝ) ^ 30 / (U : ℝ) ^ 3 := by
    have h1 : ((accHiR : ℝ) - (L : ℝ) * 10000000000) * (U : ℝ) ^ 3 ≤ (L : ℝ) * (10 : ℝ) ^ 40 := by linarith
    have h2 : (accHiR : ℝ) - (L : ℝ) * 10000000000 ≤ (L : ℝ) * (10 : ℝ) ^ 40 / (U : ℝ) ^ 3 :=
      (le_div_iff₀ hU3_pos).mpr h1
    have h3 : ((L : ℝ) * (10 : ℝ) ^ 40 / (U : ℝ) ^ 3) / 10000000000 = (L : ℝ) * (10 : ℝ) ^ 30 / (U : ℝ) ^ 3 := by ring
    linarith
  have hthLo : Chebyshev.theta (L : ℝ) ≤ Chebyshev.theta (aN : ℝ) := Chebyshev.theta_mono hL_le_a
  have hthHi : Chebyshev.theta (bN : ℝ) ≤ Chebyshev.theta (R : ℝ) := Chebyshev.theta_mono hb_le_R
  have ha_eq : (aN : ℝ) = (90000000 : ℝ) + 128 * (n : ℝ) := by dsimp [aN]; push_cast; ring
  have hb_eq : (bN : ℝ) = (aN : ℝ) + 128 := by dsimp [bN]; push_cast; ring
  dsimp only
  rw [← ha_eq, ← hb_eq]
  constructor <;> linarith

private lemma covered_merge {a b c : ℕ} (ha : 64 ∣ a) (hb : 64 ∣ b)
    (h1 : Covered a b) (h2 : Covered (a + b) c) :
    Covered a (b + c) := by
  intro n hn hlo hhi
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  by_cases hlt : 90000000 + 128 * n < 2 * (64 * ka + 64 * kb)
  · have hle : 90000000 + 128 * n + 128 ≤ 2 * (64 * ka + 64 * kb) := by omega
    exact h1 n hn hlo hle
  · have hge : 2 * (64 * ka + 64 * kb) ≤ 90000000 + 128 * n := by omega
    exact h2 n hn hge (by simpa [Nat.add_assoc] using hhi)

private lemma processPopped_sound {s : ℕ} (hs : 6 ≤ s) :
    ∀ (d st orig popped accLo accHi outLo outHi : ℕ),
      64 ∣ st →
      (∀ i < 2 ^ s * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime) →
      (∀ i < 2 ^ s * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime) →
      (∀ j < 2 ^ d, lane (2 ^ s) popped j = population (2 ^ s) (orig >>> (j * 2 ^ s))) →
      (accLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ) →
      Chebyshev.theta ((2 * st : ℕ) : ℝ) ≤ (accHi : ℝ) / 10000000000 →
      processPopped (2 ^ s) d st popped accLo accHi = some (outLo, outHi) →
      (outLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (st + 2 ^ s * 2 ^ d) : ℕ) : ℝ) ∧
      Chebyshev.theta ((2 * (st + 2 ^ s * 2 ^ d) : ℕ) : ℝ) ≤ (outHi : ℝ) / 10000000000 ∧
      Covered st (2 ^ s * 2 ^ d) := by
  have h64W : 64 ∣ 2 ^ s := by
    have : 2 ^ 6 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs
    simpa using this
  intro d
  induction d with
  | zero =>
    intro st orig popped accLo accHi outLo outHi _ hprime hcomp hlanes hinvLo hinvHi hrun
    unfold processPopped at hrun
    dsimp only at hrun
    by_cases hok : blockOkU (2 * st) (2 * (st + 2 ^ s)) (logUpper10 (2 * (st + 2 ^ s))) accLo
        (accHi + (if st = 0 then 6931471808 else 0) +
          (2 ^ s - (popped &&& (2 * 2 ^ s - 1))) * logUpper10 (2 * (st + 2 ^ s))) = true
    · rw [if_pos hok] at hrun
      injection hrun with hpair
      injection hpair with hlo hhi
      subst hlo hhi
      have hl0 : lane (2 ^ s) popped 0 = population (2 ^ s) orig := by
        simpa using hlanes 0 (by decide)
      have hle : lane (2 ^ s) popped 0 ≤ 2 ^ s := by rw [hl0]; exact pop_le_width (2 ^ s) orig
      have hand : popped &&& (2 * 2 ^ s - 1) = population (2 ^ s) orig := by
        rw [and_mask_eq_lane (by omega) popped hle, hl0]
      rw [hand] at hok ⊢
      have hWpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      obtain ⟨hstepLo, hstepHi⟩ := theta_step_both hWpos (by simpa using hprime) (by simpa using hcomp)
      have hnextLo : ((accLo + (if st = 0 then 6931471803 else 0) +
          (2 ^ s - population (2 ^ s) orig) * logLower10 (max (2 * st + 1) 3) : ℕ) : ℝ) / 10000000000 ≤
          Chebyshev.theta ((2 * (st + 2 ^ s) : ℕ) : ℝ) := by
        push_cast at hinvLo hstepLo ⊢; linarith
      have hnextHi : Chebyshev.theta ((2 * (st + 2 ^ s) : ℕ) : ℝ) ≤
          ((accHi + (if st = 0 then 6931471808 else 0) +
          (2 ^ s - population (2 ^ s) orig) * logUpper10 (2 * (st + 2 ^ s)) : ℕ) : ℝ) / 10000000000 := by
        push_cast at hinvHi hstepHi ⊢; linarith
      have hcov := blockOkU_covered hinvLo hnextHi hok
      rw [Nat.pow_zero, Nat.mul_one]
      exact ⟨hnextLo, hnextHi, hcov⟩
    · rw [if_neg hok] at hrun; contradiction
  | succ d ih =>
    intro st orig popped accLo accHi outLo outHi hst64 hprime hcomp hlanes hinvLo hinvHi hrun
    unfold processPopped at hrun
    dsimp only at hrun
    set W := 2 ^ s
    set half := W <<< d
    have hhalf_eq : half = W * 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    have hhalf64 : 64 ∣ half := by rw [hhalf_eq]; exact dvd_mul_of_dvd_left h64W _
    cases h1 : processPopped W d st (popped % (1 <<< half)) accLo accHi with
    | none => rw [h1] at hrun; contradiction
    | some p1 =>
      rcases p1 with ⟨lo1, hi1⟩
      rw [h1] at hrun
      have hlen : W * 2 ^ (d + 1) = half + half := by rw [hhalf_eq, Nat.pow_succ]; ring
      have hp1 : ∀ i < W * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime :=
        fun i hi hb => hprime i (by rw [hlen, hhalf_eq]; omega) hb
      have hc1 : ∀ i < W * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime :=
        fun i hi hb => hcomp i (by rw [hlen, hhalf_eq]; omega) hb
      have hp2 : ∀ i < W * 2 ^ d, (orig >>> half).testBit i = false → (2 * (st + half + i) + 1).Prime := by
        intro i hi hb; rw [Nat.testBit_shiftRight] at hb
        simpa [Nat.add_assoc] using hprime (half + i) (by rw [hlen, hhalf_eq]; omega) hb
      have hc2 : ∀ i < W * 2 ^ d, (orig >>> half).testBit i = true → ¬ (2 * (st + half + i) + 1).Prime := by
        intro i hi hb; rw [Nat.testBit_shiftRight] at hb
        simpa [Nat.add_assoc] using hcomp (half + i) (by rw [hlen, hhalf_eq]; omega) hb
      have hl1 : ∀ j < 2 ^ d, lane W (popped % (1 <<< half)) j = population W (orig >>> (j * W)) := by
        intro j hj
        have hlt2 : j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        rw [← hlanes j hlt2]
        apply Nat.eq_of_testBit_eq; intro b
        simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hb : b < W
        · have hidx : j * W + b < half := by rw [hhalf_eq]; nlinarith
          simp [hb, hidx]
        · simp [hb]
      have hl2 : ∀ j < 2 ^ d, lane W (popped >>> half) j = population W ((orig >>> half) >>> (j * W)) := by
        intro j hj
        have hlt2 : 2 ^ d + j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hmul : half + j * W = (2 ^ d + j) * W := by rw [hhalf_eq]; ring
        have hL : lane W (popped >>> half) j = lane W popped (2 ^ d + j) := by
          simp only [lane, ← Nat.shiftRight_add, hmul]
        rw [hL, hlanes (2 ^ d + j) hlt2, ← Nat.shiftRight_add, hmul]
      obtain ⟨h1Lo, h1Hi, hcov1⟩ := ih st orig (popped % (1 <<< half)) accLo accHi lo1 hi1 hst64 hp1 hc1 hl1 hinvLo hinvHi h1
      have h1Lo' : (lo1 : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (st + half) : ℕ) : ℝ) := by
        simpa [hhalf_eq] using h1Lo
      have h1Hi' : Chebyshev.theta ((2 * (st + half) : ℕ) : ℝ) ≤ (hi1 : ℝ) / 10000000000 := by
        simpa [hhalf_eq] using h1Hi
      obtain ⟨h2Lo, h2Hi, hcov2⟩ := ih (st + half) (orig >>> half) (popped >>> half) lo1 hi1 outLo outHi
        (dvd_add hst64 hhalf64) hp2 hc2 hl2 h1Lo' h1Hi' hrun
      rw [hlen]
      exact ⟨by simpa [hhalf_eq, Nat.add_assoc] using h2Lo,
             by simpa [hhalf_eq, Nat.add_assoc] using h2Hi,
             covered_merge hst64 hhalf64 (by simpa [hhalf_eq] using hcov1) (by simpa [hhalf_eq] using hcov2)⟩

private lemma covered_step (s0 k : ℕ) (h1 : Covered (s0 * 1048576) (k * 1048576))
    (h2 : Covered ((s0 + k) * 1048576) 1048576) : Covered (s0 * 1048576) ((k + 1) * 1048576) := by
  have h2' : Covered (s0 * 1048576 + k * 1048576) 1048576 := by simpa only [Nat.add_mul] using h2
  have ha : 64 ∣ s0 * 1048576 := dvd_mul_of_dvd_right (by decide) s0
  have hb : 64 ∣ k * 1048576 := dvd_mul_of_dvd_right (by decide) k
  have h := covered_merge ha hb h1 h2'
  simpa only [Nat.add_mul, Nat.one_mul] using h


def ps_d19_0 : List ℕ := [
  3
]

def ps_d18_0 : List ℕ := [
  5, 7
]

def ps_d17_0 : List ℕ := [
  11, 13
]

def ps_d16_0 : List ℕ := [
  17, 19, 23, 29, 31
]

def ps_d15_0 : List ℕ := [
  37, 41, 43, 47, 53, 59, 61
]

def ps_d14_0 : List ℕ := [
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
]

def ps_d13_0 : List ℕ := [
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
  239, 241, 251
]

def ps_d12_0 : List ℕ := [
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509
]

def ps_d11_0 : List ℕ := [
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
  787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
  929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021
]

def ps_d10_0 : List ℕ := [
  1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
  1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459,
  1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
  1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039
]

def ps_d9_0 : List ℕ := [
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351,
  2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683,
  2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
  2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
  3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
  3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
  3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093
]

def ps_d8_0 : List ℕ := [
  4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259,
  4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447,
  4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967,
  4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
  5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
  5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653,
  5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821,
  5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
  6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329,
  6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529,
  6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
  6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027,
  7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129
]

def ps_d8_1 : List ℕ := [
  7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331,
  7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
  7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681,
  7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873,
  7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069,
  8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191
]

def ps_d7_0 : List ℕ := [
  8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369,
  8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573,
  8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731,
  8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893,
  8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091,
  9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277,
  9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433,
  9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623,
  9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791,
  9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967,
  9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163,
  10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333,
  10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531,
  10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729,
  10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937,
  10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119,
  11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317,
  11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423
]

def ps_d7_1 : List ℕ := [
  11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621,
  11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827,
  11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987,
  12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197,
  12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379,
  12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541,
  12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713,
  12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917,
  12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099,
  13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291,
  13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477,
  13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691,
  13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873,
  13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057,
  14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303,
  14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489,
  14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669,
  14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753
]

def ps_d7_2 : List ℕ := [
  14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929,
  14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137,
  15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307,
  15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473,
  15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667,
  15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859
]

def primeBuckets : List (ℕ × List ℕ) := [
  (19, ps_d19_0),
  (18, ps_d18_0),
  (17, ps_d17_0),
  (16, ps_d16_0),
  (15, ps_d15_0),
  (14, ps_d14_0),
  (13, ps_d13_0),
  (12, ps_d12_0),
  (11, ps_d11_0),
  (10, ps_d10_0),
  (9, ps_d9_0),
  (8, ps_d8_0),
  (8, ps_d8_1),
  (7, ps_d7_0),
  (7, ps_d7_1),
  (7, ps_d7_2)
]

def allOddPrimes : List ℕ := primeBuckets.flatMap Prod.snd

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]


def isCand (p : ℕ) : Bool :=
  smallDivs.all (fun d => decide (p < d * d ∨ p % d ≠ 0))

def checkOddRange : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, cur, ps =>
    if isCand cur then
      match ps with
      | [] => false
      | q :: qs => if q == cur then checkOddRange n (cur + 2) qs else false
    else
      checkOddRange n (cur + 2) ps

private lemma checkOddRange_sound :
    ∀ (n cur : ℕ) (ps : List ℕ), checkOddRange n cur ps = true →
      ∀ k < n, isCand (cur + 2 * k) = true → cur + 2 * k ∈ ps := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro cur ps hok k hk hc
    unfold checkOddRange at hok
    by_cases hcur : isCand cur = true
    · rw [if_pos hcur] at hok
      cases ps with
      | nil => simp at hok
      | cons q qs =>
        dsimp only at hok
        by_cases hq : q = cur
        · subst q
          simp only [beq_self_eq_true, ↓reduceIte] at hok
          cases k with
          | zero => simp
          | succ k' =>
            have hk' : k' < n := by omega
            have hrew : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by ring
            rw [hrew] at hc ⊢
            exact List.mem_cons_of_mem _ (ih (cur + 2) qs hok k' hk' hc)
        · have hbeq : (q == cur) = false := beq_false_of_ne hq
          rw [hbeq] at hok; simp at hok
    · rw [if_neg hcur] at hok
      cases k with
      | zero => simp at hc; contradiction
      | succ k' =>
        have hk' : k' < n := by omega
        have hrew : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by ring
        rw [hrew] at hc ⊢
        exact ih (cur + 2) ps hok k' hk' hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma oddPrimes_scan : checkOddRange 7931 3 allOddPrimes = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma buckets_width_ok :
    primeBuckets.all (fun bk => bk.2.all (fun p => decide (1048576 ≤ p * 2 ^ bk.1))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma buckets_odd_ge3 :
    primeBuckets.all (fun bk => bk.2.all (fun p => decide (3 ≤ p ∧ p % 2 = 1))) = true := by
  decide +kernel

private lemma smallDivs_ge_two : smallDivs.all (fun d => decide (2 ≤ d)) = true := by decide +kernel

private lemma buckets_complete :
    ∀ p ≤ 15863, p.Prime → p % 2 = 1 → ∃ bk ∈ primeBuckets, p ∈ bk.2 ∧ 1048576 ≤ p * 2 ^ bk.1 := by
  intro p hp hpr hodd
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have hcand : isCand p = true := by
    unfold isCand
    rw [List.all_eq_true]
    intro d hd
    have hd2 : 2 ≤ d := of_decide_eq_true (List.all_eq_true.mp smallDivs_ge_two d hd)
    rw [decide_eq_true_eq]
    by_cases hlt : p < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd_lt : d < p := by nlinarith
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  set k := (p - 3) / 2
  have hk_lt : k < 7931 := by dsimp [k]; omega
  have hpk : 3 + 2 * k = p := by dsimp [k]; omega
  have hmem : p ∈ allOddPrimes := by
    rw [← hpk]
    exact checkOddRange_sound 7931 3 allOddPrimes oddPrimes_scan k hk_lt (by rwa [hpk])
  unfold allOddPrimes at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨bk, hbk, hp_bk⟩
  have hbk_ok := List.all_eq_true.mp buckets_width_ok bk hbk
  have hwidth := of_decide_eq_true (List.all_eq_true.mp hbk_ok p hp_bk)
  exact ⟨bk, hbk, hp_bk, hwidth⟩

private lemma buckets_only_odd_ge3 :
    ∀ bk ∈ primeBuckets, ∀ p ∈ bk.2, 3 ≤ p ∧ p % 2 = 1 := by
  intro bk hbk p hp
  have hbk_ok := List.all_eq_true.mp buckets_odd_ge3 bk hbk
  exact of_decide_eq_true (List.all_eq_true.mp hbk_ok p hp)


def runSeg (s d seg accLo accHi : ℕ) : Option (ℕ × ℕ) :=
  let st := seg * 1048576
  let mask := sieveBuckets 1048576 primeBuckets st
  let popped := swarIter s 1 19 mask
  processPopped (2 ^ s) d st popped accLo accHi

private lemma runSeg_sound {s d seg accLo accHi outLo outHi : ℕ}
    (hs6 : 6 ≤ s) (hsd : s + d = 20) (hseg : seg < 120)
    (hinvLo : (accLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (seg * 1048576) : ℕ) : ℝ))
    (hinvHi : Chebyshev.theta ((2 * (seg * 1048576) : ℕ) : ℝ) ≤ (accHi : ℝ) / 10000000000)
    (hrun : runSeg s d seg accLo accHi = some (outLo, outHi)) :
    (outLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * ((seg + 1) * 1048576) : ℕ) : ℝ) ∧
    Chebyshev.theta ((2 * ((seg + 1) * 1048576) : ℕ) : ℝ) ≤ (outHi : ℝ) / 10000000000 ∧
    Covered (seg * 1048576) 1048576 := by
  set st := seg * 1048576
  set mask := sieveBuckets 1048576 primeBuckets st
  have hpow : 2 ^ s * 2 ^ d = 1048576 := by
    rw [← Nat.pow_add, hsd]
  have hst64 : 64 ∣ st := dvd_mul_of_dvd_right (by decide) seg
  have hprime : ∀ i < 2 ^ s * 2 ^ d, mask.testBit i = false → (2 * (st + i) + 1).Prime := by
    intro i hi hbit
    rw [hpow] at hi
    exact unmarked_primeSeg buckets_complete hi
      (by dsimp [st]; omega : 2 * (st + i) + 1 < (15863 + 1) ^ 2) hbit
  have hcomp : ∀ i < 2 ^ s * 2 ^ d, mask.testBit i = true → ¬ (2 * (st + i) + 1).Prime := by
    intro i _ hbit
    exact marked_not_primeSeg buckets_only_odd_ge3 hbit
  have hlanes : ∀ j < 2 ^ d, lane (2 ^ s) (swarIter s 1 19 mask) j = population (2 ^ s) (mask >>> (j * 2 ^ s)) := by
    intro j hj
    exact swarIter_lane_gen s 19 (by omega) mask (by rwa [show 19 + 1 - s = d by omega])
  obtain ⟨hLo, hHi, hcov⟩ := processPopped_sound hs6 d st mask (swarIter s 1 19 mask) accLo accHi outLo outHi
    hst64 hprime hcomp hlanes hinvLo hinvHi hrun
  rw [hpow] at hLo hHi hcov
  have heq : st + 1048576 = (seg + 1) * 1048576 := by dsimp [st]; omega
  rw [heq] at hLo hHi
  exact ⟨hLo, hHi, hcov⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_85 : PLift (runSeg 11 9 85 1782518664431869459 1782523408892586471 = some (1803490998060755352, 1803495767743742596)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_86 : PLift (runSeg 11 9 86 1803490998060755352 1803495767743742596 = some (1824390773843169889, 1824395568355805337)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_87 : PLift (runSeg 11 9 87 1824390773843169889 1824395568355805337 = some (1845372452610344595, 1845377271750404010)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_88 : PLift (runSeg 11 9 88 1845372452610344595 1845377271750404010 = some (1866368361172710706, 1866373204664549658)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_89 : PLift (runSeg 11 9 89 1866368361172710706 1866373204664549658 = some (1887321986150950429, 1887326853660298936)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_90 : PLift (runSeg 11 9 90 1887321986150950429 1887326853660298936 = some (1908296981784773143, 1908301873057098952)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_91 : PLift (runSeg 11 9 91 1908296981784773143 1908301873057098952 = some (1929230110180904280, 1929235024896215008)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_92 : PLift (runSeg 11 9 92 1929230110180904280 1929235024896215008 = some (1950250542279327668, 1950255480268513681)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_93 : PLift (runSeg 11 9 93 1950250542279327668 1950255480268513681 = some (1971172834319591548, 1971177795214166239)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_94 : PLift (runSeg 11 9 94 1971172834319591548 1971177795214166239 = some (1992102771881084820, 1992107755435331150)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_95 : PLift (runSeg 11 9 95 1992102771881084820 1992107755435331150 = some (2013096037460782400, 2013101043494179180)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_96 : PLift (runSeg 11 9 96 2013096037460782400 2013101043494179180 = some (2034072063210977520, 2034077091456872782)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_97 : PLift (runSeg 11 9 97 2034072063210977520 2034077091456872782 = some (2055044470406776791, 2055049520621907495)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_98 : PLift (runSeg 11 9 98 2055044470406776791 2055049520621907495 = some (2076025956360349119, 2076031028319613874)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_99 : PLift (runSeg 11 9 99 2076025956360349119 2076031028319613874 = some (2097005872929802117, 2097010966401881544)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_100 : PLift (runSeg 11 9 100 2097005872929802117 2097010966401881544 = some (2117963004028618338, 2117968118765460218)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_101 : PLift (runSeg 11 9 101 2117963004028618338 2117968118765460218 = some (2138897588248359924, 2138902724007323969)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_102 : PLift (runSeg 11 9 102 2138897588248359924 2138902724007323969 = some (2159898898795847800, 2159904055427736944)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_103 : PLift (runSeg 11 9 103 2159898898795847800 2159904055427736944 = some (2180852100549328156, 2180857277794690158)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_104 : PLift (runSeg 11 9 104 2180852100549328156 2180857277794690158 = some (2201806771387475528, 2201811969040624714)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_105 : PLift (runSeg 11 9 105 2201806771387475528 2201811969040624714 = some (2222787790795595018, 2222793008678354413)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_106 : PLift (runSeg 11 9 106 2222787790795595018 2222793008678354413 = some (2243800445751042802, 2243805683694196365)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_107 : PLift (runSeg 11 9 107 2243800445751042802 2243805683694196365 = some (2264742537966677365, 2264747795707343003)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_108 : PLift (runSeg 11 9 108 2264742537966677365 2264747795707343003 = some (2285689124549015378, 2285694401899691379)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_109 : PLift (runSeg 11 9 109 2285689124549015378 2285694401899691379 = some (2306688248755421466, 2306693545576648453)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_110 : PLift (runSeg 11 9 110 2306688248755421466 2306693545576648453 = some (2327655487447336694, 2327660803524800689)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_111 : PLift (runSeg 11 9 111 2327655487447336694 2327660803524800689 = some (2348600363662884465, 2348605698794556709)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_112 : PLift (runSeg 11 9 112 2348600363662884465 2348605698794556709 = some (2369600244729122872, 2369605598786793936)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_113 : PLift (runSeg 11 9 113 2369600244729122872 2369605598786793936 = some (2390598956794746452, 2390604329602296912)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_114 : PLift (runSeg 11 9 114 2390598956794746452 2390604329602296912 = some (2411603365506976959, 2411608756897329086)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_115 : PLift (runSeg 11 9 115 2411603365506976959 2411608756897329086 = some (2432533455911227615, 2432538865650057266)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_116 : PLift (runSeg 11 9 116 2432533455911227615 2432538865650057266 = some (2453540499164009380, 2453545927152542611)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_117 : PLift (runSeg 11 9 117 2453540499164009380 2453545927152542611 = some (2474485724453110328, 2474491170475109597)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_118 : PLift (runSeg 11 9 118 2474485724453110328 2474491170475109597 = some (2495472225080197387, 2495477689011044431)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_119 : PLift (runSeg 11 9 119 2495472225080197387 2495477689011044431 = some (2516460889388255254, 2516466371072301957)) := ⟨by decide +kernel⟩

theorem main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro hinit
  have hinv_85 : ((1782518664431869459 : ℕ) : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (85 * 1048576) : ℕ) : ℝ) ∧
      Chebyshev.theta ((2 * (85 * 1048576) : ℕ) : ℝ) ≤ ((1782523408892586471 : ℕ) : ℝ) / 10000000000 := by
    rw [show 2 * (85 * 1048576) = 178257920 by decide]
    push_cast
    exact hinit
  obtain ⟨hinvLo_86, hinvHi_86, hc_85⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 85 < 120) hinv_85.1 hinv_85.2 seg_85.down
  have hinv_86 := And.intro hinvLo_86 hinvHi_86
  obtain ⟨hinvLo_87, hinvHi_87, hc_86⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 86 < 120) hinv_86.1 hinv_86.2 seg_86.down
  have hinv_87 := And.intro hinvLo_87 hinvHi_87
  obtain ⟨hinvLo_88, hinvHi_88, hc_87⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 87 < 120) hinv_87.1 hinv_87.2 seg_87.down
  have hinv_88 := And.intro hinvLo_88 hinvHi_88
  obtain ⟨hinvLo_89, hinvHi_89, hc_88⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 88 < 120) hinv_88.1 hinv_88.2 seg_88.down
  have hinv_89 := And.intro hinvLo_89 hinvHi_89
  obtain ⟨hinvLo_90, hinvHi_90, hc_89⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 89 < 120) hinv_89.1 hinv_89.2 seg_89.down
  have hinv_90 := And.intro hinvLo_90 hinvHi_90
  obtain ⟨hinvLo_91, hinvHi_91, hc_90⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 90 < 120) hinv_90.1 hinv_90.2 seg_90.down
  have hinv_91 := And.intro hinvLo_91 hinvHi_91
  obtain ⟨hinvLo_92, hinvHi_92, hc_91⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 91 < 120) hinv_91.1 hinv_91.2 seg_91.down
  have hinv_92 := And.intro hinvLo_92 hinvHi_92
  obtain ⟨hinvLo_93, hinvHi_93, hc_92⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 92 < 120) hinv_92.1 hinv_92.2 seg_92.down
  have hinv_93 := And.intro hinvLo_93 hinvHi_93
  obtain ⟨hinvLo_94, hinvHi_94, hc_93⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 93 < 120) hinv_93.1 hinv_93.2 seg_93.down
  have hinv_94 := And.intro hinvLo_94 hinvHi_94
  obtain ⟨hinvLo_95, hinvHi_95, hc_94⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 94 < 120) hinv_94.1 hinv_94.2 seg_94.down
  have hinv_95 := And.intro hinvLo_95 hinvHi_95
  obtain ⟨hinvLo_96, hinvHi_96, hc_95⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 95 < 120) hinv_95.1 hinv_95.2 seg_95.down
  have hinv_96 := And.intro hinvLo_96 hinvHi_96
  obtain ⟨hinvLo_97, hinvHi_97, hc_96⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 96 < 120) hinv_96.1 hinv_96.2 seg_96.down
  have hinv_97 := And.intro hinvLo_97 hinvHi_97
  obtain ⟨hinvLo_98, hinvHi_98, hc_97⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 97 < 120) hinv_97.1 hinv_97.2 seg_97.down
  have hinv_98 := And.intro hinvLo_98 hinvHi_98
  obtain ⟨hinvLo_99, hinvHi_99, hc_98⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 98 < 120) hinv_98.1 hinv_98.2 seg_98.down
  have hinv_99 := And.intro hinvLo_99 hinvHi_99
  obtain ⟨hinvLo_100, hinvHi_100, hc_99⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 99 < 120) hinv_99.1 hinv_99.2 seg_99.down
  have hinv_100 := And.intro hinvLo_100 hinvHi_100
  obtain ⟨hinvLo_101, hinvHi_101, hc_100⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 100 < 120) hinv_100.1 hinv_100.2 seg_100.down
  have hinv_101 := And.intro hinvLo_101 hinvHi_101
  obtain ⟨hinvLo_102, hinvHi_102, hc_101⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 101 < 120) hinv_101.1 hinv_101.2 seg_101.down
  have hinv_102 := And.intro hinvLo_102 hinvHi_102
  obtain ⟨hinvLo_103, hinvHi_103, hc_102⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 102 < 120) hinv_102.1 hinv_102.2 seg_102.down
  have hinv_103 := And.intro hinvLo_103 hinvHi_103
  obtain ⟨hinvLo_104, hinvHi_104, hc_103⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 103 < 120) hinv_103.1 hinv_103.2 seg_103.down
  have hinv_104 := And.intro hinvLo_104 hinvHi_104
  obtain ⟨hinvLo_105, hinvHi_105, hc_104⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 104 < 120) hinv_104.1 hinv_104.2 seg_104.down
  have hinv_105 := And.intro hinvLo_105 hinvHi_105
  obtain ⟨hinvLo_106, hinvHi_106, hc_105⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 105 < 120) hinv_105.1 hinv_105.2 seg_105.down
  have hinv_106 := And.intro hinvLo_106 hinvHi_106
  obtain ⟨hinvLo_107, hinvHi_107, hc_106⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 106 < 120) hinv_106.1 hinv_106.2 seg_106.down
  have hinv_107 := And.intro hinvLo_107 hinvHi_107
  obtain ⟨hinvLo_108, hinvHi_108, hc_107⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 107 < 120) hinv_107.1 hinv_107.2 seg_107.down
  have hinv_108 := And.intro hinvLo_108 hinvHi_108
  obtain ⟨hinvLo_109, hinvHi_109, hc_108⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 108 < 120) hinv_108.1 hinv_108.2 seg_108.down
  have hinv_109 := And.intro hinvLo_109 hinvHi_109
  obtain ⟨hinvLo_110, hinvHi_110, hc_109⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 109 < 120) hinv_109.1 hinv_109.2 seg_109.down
  have hinv_110 := And.intro hinvLo_110 hinvHi_110
  obtain ⟨hinvLo_111, hinvHi_111, hc_110⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 110 < 120) hinv_110.1 hinv_110.2 seg_110.down
  have hinv_111 := And.intro hinvLo_111 hinvHi_111
  obtain ⟨hinvLo_112, hinvHi_112, hc_111⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 111 < 120) hinv_111.1 hinv_111.2 seg_111.down
  have hinv_112 := And.intro hinvLo_112 hinvHi_112
  obtain ⟨hinvLo_113, hinvHi_113, hc_112⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 112 < 120) hinv_112.1 hinv_112.2 seg_112.down
  have hinv_113 := And.intro hinvLo_113 hinvHi_113
  obtain ⟨hinvLo_114, hinvHi_114, hc_113⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 113 < 120) hinv_113.1 hinv_113.2 seg_113.down
  have hinv_114 := And.intro hinvLo_114 hinvHi_114
  obtain ⟨hinvLo_115, hinvHi_115, hc_114⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 114 < 120) hinv_114.1 hinv_114.2 seg_114.down
  have hinv_115 := And.intro hinvLo_115 hinvHi_115
  obtain ⟨hinvLo_116, hinvHi_116, hc_115⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 115 < 120) hinv_115.1 hinv_115.2 seg_115.down
  have hinv_116 := And.intro hinvLo_116 hinvHi_116
  obtain ⟨hinvLo_117, hinvHi_117, hc_116⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 116 < 120) hinv_116.1 hinv_116.2 seg_116.down
  have hinv_117 := And.intro hinvLo_117 hinvHi_117
  obtain ⟨hinvLo_118, hinvHi_118, hc_117⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 117 < 120) hinv_117.1 hinv_117.2 seg_117.down
  have hinv_118 := And.intro hinvLo_118 hinvHi_118
  obtain ⟨hinvLo_119, hinvHi_119, hc_118⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 118 < 120) hinv_118.1 hinv_118.2 seg_118.down
  have hinv_119 := And.intro hinvLo_119 hinvHi_119
  obtain ⟨hinvLo_120, hinvHi_120, hc_119⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 119 < 120) hinv_119.1 hinv_119.2 seg_119.down
  have hinv_120 := And.intro hinvLo_120 hinvHi_120
  have hcov_1 : Covered (85 * 1048576) (1 * 1048576) := by simpa using hc_85
  have hcov_2 : Covered (85 * 1048576) (2 * 1048576) := covered_step 85 1 hcov_1 hc_86
  have hcov_3 : Covered (85 * 1048576) (3 * 1048576) := covered_step 85 2 hcov_2 hc_87
  have hcov_4 : Covered (85 * 1048576) (4 * 1048576) := covered_step 85 3 hcov_3 hc_88
  have hcov_5 : Covered (85 * 1048576) (5 * 1048576) := covered_step 85 4 hcov_4 hc_89
  have hcov_6 : Covered (85 * 1048576) (6 * 1048576) := covered_step 85 5 hcov_5 hc_90
  have hcov_7 : Covered (85 * 1048576) (7 * 1048576) := covered_step 85 6 hcov_6 hc_91
  have hcov_8 : Covered (85 * 1048576) (8 * 1048576) := covered_step 85 7 hcov_7 hc_92
  have hcov_9 : Covered (85 * 1048576) (9 * 1048576) := covered_step 85 8 hcov_8 hc_93
  have hcov_10 : Covered (85 * 1048576) (10 * 1048576) := covered_step 85 9 hcov_9 hc_94
  have hcov_11 : Covered (85 * 1048576) (11 * 1048576) := covered_step 85 10 hcov_10 hc_95
  have hcov_12 : Covered (85 * 1048576) (12 * 1048576) := covered_step 85 11 hcov_11 hc_96
  have hcov_13 : Covered (85 * 1048576) (13 * 1048576) := covered_step 85 12 hcov_12 hc_97
  have hcov_14 : Covered (85 * 1048576) (14 * 1048576) := covered_step 85 13 hcov_13 hc_98
  have hcov_15 : Covered (85 * 1048576) (15 * 1048576) := covered_step 85 14 hcov_14 hc_99
  have hcov_16 : Covered (85 * 1048576) (16 * 1048576) := covered_step 85 15 hcov_15 hc_100
  have hcov_17 : Covered (85 * 1048576) (17 * 1048576) := covered_step 85 16 hcov_16 hc_101
  have hcov_18 : Covered (85 * 1048576) (18 * 1048576) := covered_step 85 17 hcov_17 hc_102
  have hcov_19 : Covered (85 * 1048576) (19 * 1048576) := covered_step 85 18 hcov_18 hc_103
  have hcov_20 : Covered (85 * 1048576) (20 * 1048576) := covered_step 85 19 hcov_19 hc_104
  have hcov_21 : Covered (85 * 1048576) (21 * 1048576) := covered_step 85 20 hcov_20 hc_105
  have hcov_22 : Covered (85 * 1048576) (22 * 1048576) := covered_step 85 21 hcov_21 hc_106
  have hcov_23 : Covered (85 * 1048576) (23 * 1048576) := covered_step 85 22 hcov_22 hc_107
  have hcov_24 : Covered (85 * 1048576) (24 * 1048576) := covered_step 85 23 hcov_23 hc_108
  have hcov_25 : Covered (85 * 1048576) (25 * 1048576) := covered_step 85 24 hcov_24 hc_109
  have hcov_26 : Covered (85 * 1048576) (26 * 1048576) := covered_step 85 25 hcov_25 hc_110
  have hcov_27 : Covered (85 * 1048576) (27 * 1048576) := covered_step 85 26 hcov_26 hc_111
  have hcov_28 : Covered (85 * 1048576) (28 * 1048576) := covered_step 85 27 hcov_27 hc_112
  have hcov_29 : Covered (85 * 1048576) (29 * 1048576) := covered_step 85 28 hcov_28 hc_113
  have hcov_30 : Covered (85 * 1048576) (30 * 1048576) := covered_step 85 29 hcov_29 hc_114
  have hcov_31 : Covered (85 * 1048576) (31 * 1048576) := covered_step 85 30 hcov_30 hc_115
  have hcov_32 : Covered (85 * 1048576) (32 * 1048576) := covered_step 85 31 hcov_31 hc_116
  have hcov_33 : Covered (85 * 1048576) (33 * 1048576) := covered_step 85 32 hcov_32 hc_117
  have hcov_34 : Covered (85 * 1048576) (34 * 1048576) := covered_step 85 33 hcov_33 hc_118
  have hcov_35 : Covered (85 * 1048576) (35 * 1048576) := covered_step 85 34 hcov_34 hc_119
  intro n hnlo hnhi
  exact hcov_35 n hnhi (by omega) (by omega)

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H4.main_proof
