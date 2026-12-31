import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Proof of Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H2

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


def processAdapt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, st, pop9, pop6, accLo, accHi =>
    let L := 2 * st
    let R := 2 * (st + 512)
    let cnt := 512 - (pop9 &&& 1023)
    let U := logUpper10 R
    let lo := max (2 * st + 1) 3
    let accLo' := accLo + (if st = 0 then 6931471803 else 0) + cnt * logLower10 lo
    let accHi' := accHi + (if st = 0 then 6931471808 else 0) + cnt * U
    if blockOkU L R U accLo accHi' then some (accLo', accHi')
    else processPopped 64 3 st pop6 accLo accHi
  | d + 1, st, pop9, pop6, accLo, accHi =>
    let half := 512 <<< d
    match processAdapt d st (pop9 % (1 <<< half)) (pop6 % (1 <<< half)) accLo accHi with
    | none => none
    | some (lo1, hi1) => processAdapt d (st + half) (pop9 >>> half) (pop6 >>> half) lo1 hi1

private lemma processAdapt_sound :
    ∀ (d st orig pop9 pop6 accLo accHi outLo outHi : ℕ),
      64 ∣ st →
      (∀ i < 512 * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime) →
      (∀ i < 512 * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime) →
      (∀ j < 2 ^ d, lane 512 pop9 j = population 512 (orig >>> (j * 512))) →
      (∀ j < 2 ^ (d + 3), lane 64 pop6 j = population 64 (orig >>> (j * 64))) →
      (accLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * st : ℕ) : ℝ) →
      Chebyshev.theta ((2 * st : ℕ) : ℝ) ≤ (accHi : ℝ) / 10000000000 →
      processAdapt d st pop9 pop6 accLo accHi = some (outLo, outHi) →
      (outLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (st + 512 * 2 ^ d) : ℕ) : ℝ) ∧
      Chebyshev.theta ((2 * (st + 512 * 2 ^ d) : ℕ) : ℝ) ≤ (outHi : ℝ) / 10000000000 ∧
      Covered st (512 * 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro st orig pop9 pop6 accLo accHi outLo outHi hst64 hprime hcomp hl9 hl6 hinvLo hinvHi hrun
    unfold processAdapt at hrun
    dsimp only at hrun
    by_cases hok : blockOkU (2 * st) (2 * (st + 512)) (logUpper10 (2 * (st + 512))) accLo
        (accHi + (if st = 0 then 6931471808 else 0) +
          (512 - (pop9 &&& 1023)) * logUpper10 (2 * (st + 512))) = true
    · rw [if_pos hok] at hrun
      injection hrun with hpair
      injection hpair with hlo hhi
      subst hlo hhi
      have h90 : lane 512 pop9 0 = population 512 orig := by simpa using hl9 0 (by decide)
      have hle : lane 512 pop9 0 ≤ 512 := by rw [h90]; exact pop_le_width 512 orig
      have hand : pop9 &&& 1023 = population 512 orig := by
        have h := and_mask_eq_lane (s := 9) (by decide) pop9 (by simpa using hle)
        simpa using h.trans h90
      rw [hand] at hok ⊢
      obtain ⟨hstepLo, hstepHi⟩ := theta_step_both (W := 512) (by decide) (by simpa using hprime) (by simpa using hcomp)
      have hnextLo : ((accLo + (if st = 0 then 6931471803 else 0) +
          (512 - population 512 orig) * logLower10 (max (2 * st + 1) 3) : ℕ) : ℝ) / 10000000000 ≤
          Chebyshev.theta ((2 * (st + 512) : ℕ) : ℝ) := by
        push_cast at hinvLo hstepLo ⊢; linarith
      have hnextHi : Chebyshev.theta ((2 * (st + 512) : ℕ) : ℝ) ≤
          ((accHi + (if st = 0 then 6931471808 else 0) +
          (512 - population 512 orig) * logUpper10 (2 * (st + 512)) : ℕ) : ℝ) / 10000000000 := by
        push_cast at hinvHi hstepHi ⊢; linarith
      have hcov := blockOkU_covered hinvLo hnextHi hok
      rw [Nat.pow_zero, Nat.mul_one]
      exact ⟨hnextLo, hnextHi, hcov⟩
    · rw [if_neg hok] at hrun
      have hsub := processPopped_sound (s := 6) (by decide) 3 st orig pop6 accLo accHi outLo outHi hst64
        (by simpa using hprime) (by simpa using hcomp) (by simpa using hl6) hinvLo hinvHi (by simpa using hrun)
      simpa using hsub
  | succ d ih =>
    intro st orig pop9 pop6 accLo accHi outLo outHi hst64 hprime hcomp hl9 hl6 hinvLo hinvHi hrun
    unfold processAdapt at hrun
    dsimp only at hrun
    set half := 512 <<< d
    have hhalf_eq : half = 512 * 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    have hhalf64 : 64 ∣ half := by rw [hhalf_eq]; exact dvd_mul_of_dvd_left (by decide) _
    have hhalf_64 : half = 64 * 2 ^ (d + 3) := by
      rw [hhalf_eq, Nat.pow_add]; ring
    cases h1 : processAdapt d st (pop9 % (1 <<< half)) (pop6 % (1 <<< half)) accLo accHi with
    | none => rw [h1] at hrun; contradiction
    | some p1 =>
      rcases p1 with ⟨lo1, hi1⟩
      rw [h1] at hrun
      have hlen : 512 * 2 ^ (d + 1) = half + half := by rw [hhalf_eq, Nat.pow_succ]; ring
      have hp1 : ∀ i < 512 * 2 ^ d, orig.testBit i = false → (2 * (st + i) + 1).Prime :=
        fun i hi hb => hprime i (by rw [hlen, hhalf_eq]; omega) hb
      have hc1 : ∀ i < 512 * 2 ^ d, orig.testBit i = true → ¬ (2 * (st + i) + 1).Prime :=
        fun i hi hb => hcomp i (by rw [hlen, hhalf_eq]; omega) hb
      have hp2 : ∀ i < 512 * 2 ^ d, (orig >>> half).testBit i = false → (2 * (st + half + i) + 1).Prime := by
        intro i hi hb; rw [Nat.testBit_shiftRight] at hb
        simpa [Nat.add_assoc] using hprime (half + i) (by rw [hlen, hhalf_eq]; omega) hb
      have hc2 : ∀ i < 512 * 2 ^ d, (orig >>> half).testBit i = true → ¬ (2 * (st + half + i) + 1).Prime := by
        intro i hi hb; rw [Nat.testBit_shiftRight] at hb
        simpa [Nat.add_assoc] using hcomp (half + i) (by rw [hlen, hhalf_eq]; omega) hb
      have hl9_1 : ∀ j < 2 ^ d, lane 512 (pop9 % (1 <<< half)) j = population 512 (orig >>> (j * 512)) := by
        intro j hj
        have hlt2 : j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        rw [← hl9 j hlt2]
        apply Nat.eq_of_testBit_eq; intro b
        simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hb : b < 512
        · have hidx : j * 512 + b < half := by rw [hhalf_eq]; nlinarith
          simp [hb, hidx]
        · simp [hb]
      have hl9_2 : ∀ j < 2 ^ d, lane 512 (pop9 >>> half) j = population 512 ((orig >>> half) >>> (j * 512)) := by
        intro j hj
        have hlt2 : 2 ^ d + j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        have hmul : half + j * 512 = (2 ^ d + j) * 512 := by rw [hhalf_eq]; ring
        have hL : lane 512 (pop9 >>> half) j = lane 512 pop9 (2 ^ d + j) := by
          simp only [lane, ← Nat.shiftRight_add, hmul]
        rw [hL, hl9 (2 ^ d + j) hlt2, ← Nat.shiftRight_add, hmul]
      have hl6_1 : ∀ j < 2 ^ (d + 3), lane 64 (pop6 % (1 <<< half)) j = population 64 (orig >>> (j * 64)) := by
        intro j hj
        have hlt2 : j < 2 ^ (d + 1 + 3) := by rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.pow_succ]; omega
        rw [← hl6 j hlt2]
        apply Nat.eq_of_testBit_eq; intro b
        simp only [lane, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hb : b < 64
        · have hidx : j * 64 + b < half := by rw [hhalf_64]; nlinarith
          simp [hb, hidx]
        · simp [hb]
      have hl6_2 : ∀ j < 2 ^ (d + 3), lane 64 (pop6 >>> half) j = population 64 ((orig >>> half) >>> (j * 64)) := by
        intro j hj
        have hlt2 : 2 ^ (d + 3) + j < 2 ^ (d + 1 + 3) := by
          have hpow2 : 2 ^ (d + 1 + 3) = 2 * 2 ^ (d + 3) := by
            rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.pow_succ]; ring
          omega
        have hmul : half + j * 64 = (2 ^ (d + 3) + j) * 64 := by rw [hhalf_64]; ring
        have hL : lane 64 (pop6 >>> half) j = lane 64 pop6 (2 ^ (d + 3) + j) := by
          simp only [lane, ← Nat.shiftRight_add, hmul]
        rw [hL, hl6 (2 ^ (d + 3) + j) hlt2, ← Nat.shiftRight_add, hmul]
      obtain ⟨h1Lo, h1Hi, hcov1⟩ := ih st orig (pop9 % (1 <<< half)) (pop6 % (1 <<< half)) accLo accHi lo1 hi1
        hst64 hp1 hc1 hl9_1 hl6_1 hinvLo hinvHi h1
      have h1Lo' : (lo1 : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (st + half) : ℕ) : ℝ) := by
        simpa [hhalf_eq] using h1Lo
      have h1Hi' : Chebyshev.theta ((2 * (st + half) : ℕ) : ℝ) ≤ (hi1 : ℝ) / 10000000000 := by
        simpa [hhalf_eq] using h1Hi
      obtain ⟨h2Lo, h2Hi, hcov2⟩ := ih (st + half) (orig >>> half) (pop9 >>> half) (pop6 >>> half) lo1 hi1 outLo outHi
        (dvd_add hst64 hhalf64) hp2 hc2 hl9_2 hl6_2 h1Lo' h1Hi' hrun
      rw [hlen]
      exact ⟨by simpa [hhalf_eq, Nat.add_assoc] using h2Lo,
             by simpa [hhalf_eq, Nat.add_assoc] using h2Hi,
             covered_merge hst64 hhalf64 (by simpa [hhalf_eq] using hcov1) (by simpa [hhalf_eq] using hcov2)⟩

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
  10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247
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
  (7, ps_d7_0)
]

def allOddPrimes : List ℕ := primeBuckets.flatMap Prod.snd

def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]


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
private lemma oddPrimes_scan : checkOddRange 5123 3 allOddPrimes = true := by decide +kernel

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
    ∀ p ≤ 10247, p.Prime → p % 2 = 1 → ∃ bk ∈ primeBuckets, p ∈ bk.2 ∧ 1048576 ≤ p * 2 ^ bk.1 := by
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
  have hk_lt : k < 5123 := by dsimp [k]; omega
  have hpk : 3 + 2 * k = p := by dsimp [k]; omega
  have hmem : p ∈ allOddPrimes := by
    rw [← hpk]
    exact checkOddRange_sound 5123 3 allOddPrimes oddPrimes_scan k hk_lt (by rwa [hpk])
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
    (hs6 : 6 ≤ s) (hsd : s + d = 20) (hseg : seg < 50)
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
      (by dsimp [st]; omega : 2 * (st + i) + 1 < (10247 + 1) ^ 2) hbit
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

def runSegAdapt (seg accLo accHi : ℕ) : Option (ℕ × ℕ) :=
  let st := seg * 1048576
  let mask := sieveBuckets 1048576 primeBuckets st
  let pop9 := swarIter 9 1 19 mask
  let pop6 := swarIter 6 1 19 mask
  processAdapt 11 st pop9 pop6 accLo accHi

private lemma runSegAdapt_sound {seg accLo accHi outLo outHi : ℕ}
    (hseg : seg < 50)
    (hinvLo : (accLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (seg * 1048576) : ℕ) : ℝ))
    (hinvHi : Chebyshev.theta ((2 * (seg * 1048576) : ℕ) : ℝ) ≤ (accHi : ℝ) / 10000000000)
    (hrun : runSegAdapt seg accLo accHi = some (outLo, outHi)) :
    (outLo : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * ((seg + 1) * 1048576) : ℕ) : ℝ) ∧
    Chebyshev.theta ((2 * ((seg + 1) * 1048576) : ℕ) : ℝ) ≤ (outHi : ℝ) / 10000000000 ∧
    Covered (seg * 1048576) 1048576 := by
  set st := seg * 1048576
  set mask := sieveBuckets 1048576 primeBuckets st
  have hst64 : 64 ∣ st := dvd_mul_of_dvd_right (by decide) seg
  have hprime : ∀ i < 512 * 2 ^ 11, mask.testBit i = false → (2 * (st + i) + 1).Prime := by
    intro i hi hbit
    exact unmarked_primeSeg buckets_complete (by omega)
      (by dsimp [st]; omega : 2 * (st + i) + 1 < (10247 + 1) ^ 2) hbit
  have hcomp : ∀ i < 512 * 2 ^ 11, mask.testBit i = true → ¬ (2 * (st + i) + 1).Prime := by
    intro i _ hbit
    exact marked_not_primeSeg buckets_only_odd_ge3 hbit
  have hl9 : ∀ j < 2 ^ 11, lane 512 (swarIter 9 1 19 mask) j = population 512 (mask >>> (j * 512)) := by
    intro j hj; simpa using swarIter_lane_gen 9 19 (by decide) mask (by simpa using hj)
  have hl6 : ∀ j < 2 ^ (11 + 3), lane 64 (swarIter 6 1 19 mask) j = population 64 (mask >>> (j * 64)) := by
    intro j hj; simpa using swarIter_lane_gen 6 19 (by decide) mask (by simpa using hj)
  obtain ⟨hLo, hHi, hcov⟩ := processAdapt_sound 11 st mask (swarIter 9 1 19 mask) (swarIter 6 1 19 mask)
    accLo accHi outLo outHi hst64 hprime hcomp hl9 hl6 hinvLo hinvHi hrun
  have heq : st + 512 * 2 ^ 11 = (seg + 1) * 1048576 := by dsimp [st]; omega
  rw [heq] at hLo hHi
  exact ⟨hLo, hHi, by simpa using hcov⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_25 : PLift (runSeg 10 10 25 524215756647822605 524218706888943275 = some (545158292620101995, 545161287937578393)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_26 : PLift (runSeg 10 10 26 545158292620101995 545161287937578393 = some (566137385024946756, 566140423699404252)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_27 : PLift (runSeg 10 10 27 566137385024946756 566140423699404252 = some (587118943829518405, 587122024203475943)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_28 : PLift (runSeg 10 10 28 587118943829518405 587122024203475943 = some (608093412112407371, 608096532628258503)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_29 : PLift (runSeg 10 10 29 608093412112407371 608096532628258503 = some (629045491483593697, 629048650664891709)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_30 : PLift (runSeg 10 10 30 629045491483593697 629048650664891709 = some (650005925927690042, 650009122453518845)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_31 : PLift (runSeg 10 10 31 650005925927690042 650009122453518845 = some (671003465232800591, 671006697916452489)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_32 : PLift (runSeg 10 10 32 671003465232800591 671006697916452489 = some (691968889280391397, 691972156896202506)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_33 : PLift (runSeg 10 10 33 691968889280391397 691972156896202506 = some (712946783455813229, 712950084924612832)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_34 : PLift (runSeg 10 10 34 712946783455813229 712950084924612832 = some (733937120440060474, 733940454746909977)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_35 : PLift (runSeg 10 10 35 733937120440060474 733940454746909977 = some (754904616940197607, 754907983074920273)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_36 : PLift (runSeg 10 10 36 754904616940197607 754907983074920273 = some (775864115031157140, 775867512063673215)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_37 : PLift (runSeg 10 10 37 775864115031157140 775867512063673215 = some (796810108309866982, 796813535352267552)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_38 : PLift (runSeg 10 10 38 796810108309866982 796813535352267552 = some (817805357789296458, 817808814088969996)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_39 : PLift (runSeg 10 10 39 817805357789296458 817808814088969996 = some (838772924191991838, 838776408931189480)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_40 : PLift (runSeg 10 10 40 838772924191991838 838776408931189480 = some (859724703025579943, 859728215443521402)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_41 : PLift (runSeg 10 10 41 859724703025579943 859728215443521402 = some (880696430898652882, 880699970318420965)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_42 : PLift (runSegAdapt 42 880696430898652882 880699970318420965 = some (901648609739753160, 901652161874830431)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_43 : PLift (runSeg 9 11 43 901648609739753160 901652161874830431 = some (922627772045852894, 922631337036882145)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_44 : PLift (runSegAdapt 44 922627772045852894 922631337036882145 = some (943582126509293756, 943585703252138472)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_45 : PLift (runSeg 9 11 45 943582126509293756 943585703252138472 = some (964573969135630994, 964577558148417864)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_46 : PLift (runSeg 10 10 46 964573969135630994 964577558148417864 = some (985567665045790598, 985571278037030249)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_47 : PLift (runSeg 9 11 47 985567665045790598 985571278037030249 = some (1006499099827638927, 1006502724514118455)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_48 : PLift (runSegAdapt 48 1006499099827638927 1006502724514118455 = some (1027507681207966117, 1027511317364691245)) := ⟨by decide +kernel⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def seg_49 : PLift (runSeg 11 9 49 1027507681207966117 1027511317364691245 = some (1048486895342037883, 1048490576355745809)) := ⟨by decide +kernel⟩

theorem main_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hinit
  have hinv_25 : ((524215756647822605 : ℕ) : ℝ) / 10000000000 ≤ Chebyshev.theta ((2 * (25 * 1048576) : ℕ) : ℝ) ∧
      Chebyshev.theta ((2 * (25 * 1048576) : ℕ) : ℝ) ≤ ((524218706888943275 : ℕ) : ℝ) / 10000000000 := by
    rw [show 2 * (25 * 1048576) = 52428800 by decide]
    push_cast
    exact hinit
  obtain ⟨hinvLo_26, hinvHi_26, hc_25⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 25 < 50) hinv_25.1 hinv_25.2 seg_25.down
  have hinv_26 := And.intro hinvLo_26 hinvHi_26
  obtain ⟨hinvLo_27, hinvHi_27, hc_26⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 26 < 50) hinv_26.1 hinv_26.2 seg_26.down
  have hinv_27 := And.intro hinvLo_27 hinvHi_27
  obtain ⟨hinvLo_28, hinvHi_28, hc_27⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 27 < 50) hinv_27.1 hinv_27.2 seg_27.down
  have hinv_28 := And.intro hinvLo_28 hinvHi_28
  obtain ⟨hinvLo_29, hinvHi_29, hc_28⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 28 < 50) hinv_28.1 hinv_28.2 seg_28.down
  have hinv_29 := And.intro hinvLo_29 hinvHi_29
  obtain ⟨hinvLo_30, hinvHi_30, hc_29⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 29 < 50) hinv_29.1 hinv_29.2 seg_29.down
  have hinv_30 := And.intro hinvLo_30 hinvHi_30
  obtain ⟨hinvLo_31, hinvHi_31, hc_30⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 30 < 50) hinv_30.1 hinv_30.2 seg_30.down
  have hinv_31 := And.intro hinvLo_31 hinvHi_31
  obtain ⟨hinvLo_32, hinvHi_32, hc_31⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 31 < 50) hinv_31.1 hinv_31.2 seg_31.down
  have hinv_32 := And.intro hinvLo_32 hinvHi_32
  obtain ⟨hinvLo_33, hinvHi_33, hc_32⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 32 < 50) hinv_32.1 hinv_32.2 seg_32.down
  have hinv_33 := And.intro hinvLo_33 hinvHi_33
  obtain ⟨hinvLo_34, hinvHi_34, hc_33⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 33 < 50) hinv_33.1 hinv_33.2 seg_33.down
  have hinv_34 := And.intro hinvLo_34 hinvHi_34
  obtain ⟨hinvLo_35, hinvHi_35, hc_34⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 34 < 50) hinv_34.1 hinv_34.2 seg_34.down
  have hinv_35 := And.intro hinvLo_35 hinvHi_35
  obtain ⟨hinvLo_36, hinvHi_36, hc_35⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 35 < 50) hinv_35.1 hinv_35.2 seg_35.down
  have hinv_36 := And.intro hinvLo_36 hinvHi_36
  obtain ⟨hinvLo_37, hinvHi_37, hc_36⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 36 < 50) hinv_36.1 hinv_36.2 seg_36.down
  have hinv_37 := And.intro hinvLo_37 hinvHi_37
  obtain ⟨hinvLo_38, hinvHi_38, hc_37⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 37 < 50) hinv_37.1 hinv_37.2 seg_37.down
  have hinv_38 := And.intro hinvLo_38 hinvHi_38
  obtain ⟨hinvLo_39, hinvHi_39, hc_38⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 38 < 50) hinv_38.1 hinv_38.2 seg_38.down
  have hinv_39 := And.intro hinvLo_39 hinvHi_39
  obtain ⟨hinvLo_40, hinvHi_40, hc_39⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 39 < 50) hinv_39.1 hinv_39.2 seg_39.down
  have hinv_40 := And.intro hinvLo_40 hinvHi_40
  obtain ⟨hinvLo_41, hinvHi_41, hc_40⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 40 < 50) hinv_40.1 hinv_40.2 seg_40.down
  have hinv_41 := And.intro hinvLo_41 hinvHi_41
  obtain ⟨hinvLo_42, hinvHi_42, hc_41⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 41 < 50) hinv_41.1 hinv_41.2 seg_41.down
  have hinv_42 := And.intro hinvLo_42 hinvHi_42
  obtain ⟨hinvLo_43, hinvHi_43, hc_42⟩ := runSegAdapt_sound (by omega : 42 < 50) hinv_42.1 hinv_42.2 seg_42.down
  have hinv_43 := And.intro hinvLo_43 hinvHi_43
  obtain ⟨hinvLo_44, hinvHi_44, hc_43⟩ := runSeg_sound (s := 9) (d := 11) (by decide) (by decide) (by omega : 43 < 50) hinv_43.1 hinv_43.2 seg_43.down
  have hinv_44 := And.intro hinvLo_44 hinvHi_44
  obtain ⟨hinvLo_45, hinvHi_45, hc_44⟩ := runSegAdapt_sound (by omega : 44 < 50) hinv_44.1 hinv_44.2 seg_44.down
  have hinv_45 := And.intro hinvLo_45 hinvHi_45
  obtain ⟨hinvLo_46, hinvHi_46, hc_45⟩ := runSeg_sound (s := 9) (d := 11) (by decide) (by decide) (by omega : 45 < 50) hinv_45.1 hinv_45.2 seg_45.down
  have hinv_46 := And.intro hinvLo_46 hinvHi_46
  obtain ⟨hinvLo_47, hinvHi_47, hc_46⟩ := runSeg_sound (s := 10) (d := 10) (by decide) (by decide) (by omega : 46 < 50) hinv_46.1 hinv_46.2 seg_46.down
  have hinv_47 := And.intro hinvLo_47 hinvHi_47
  obtain ⟨hinvLo_48, hinvHi_48, hc_47⟩ := runSeg_sound (s := 9) (d := 11) (by decide) (by decide) (by omega : 47 < 50) hinv_47.1 hinv_47.2 seg_47.down
  have hinv_48 := And.intro hinvLo_48 hinvHi_48
  obtain ⟨hinvLo_49, hinvHi_49, hc_48⟩ := runSegAdapt_sound (by omega : 48 < 50) hinv_48.1 hinv_48.2 seg_48.down
  have hinv_49 := And.intro hinvLo_49 hinvHi_49
  obtain ⟨hinvLo_50, hinvHi_50, hc_49⟩ := runSeg_sound (s := 11) (d := 9) (by decide) (by decide) (by omega : 49 < 50) hinv_49.1 hinv_49.2 seg_49.down
  have hinv_50 := And.intro hinvLo_50 hinvHi_50
  have hcov_1 : Covered (25 * 1048576) (1 * 1048576) := by simpa using hc_25
  have hcov_2 : Covered (25 * 1048576) (2 * 1048576) := covered_step 25 1 hcov_1 hc_26
  have hcov_3 : Covered (25 * 1048576) (3 * 1048576) := covered_step 25 2 hcov_2 hc_27
  have hcov_4 : Covered (25 * 1048576) (4 * 1048576) := covered_step 25 3 hcov_3 hc_28
  have hcov_5 : Covered (25 * 1048576) (5 * 1048576) := covered_step 25 4 hcov_4 hc_29
  have hcov_6 : Covered (25 * 1048576) (6 * 1048576) := covered_step 25 5 hcov_5 hc_30
  have hcov_7 : Covered (25 * 1048576) (7 * 1048576) := covered_step 25 6 hcov_6 hc_31
  have hcov_8 : Covered (25 * 1048576) (8 * 1048576) := covered_step 25 7 hcov_7 hc_32
  have hcov_9 : Covered (25 * 1048576) (9 * 1048576) := covered_step 25 8 hcov_8 hc_33
  have hcov_10 : Covered (25 * 1048576) (10 * 1048576) := covered_step 25 9 hcov_9 hc_34
  have hcov_11 : Covered (25 * 1048576) (11 * 1048576) := covered_step 25 10 hcov_10 hc_35
  have hcov_12 : Covered (25 * 1048576) (12 * 1048576) := covered_step 25 11 hcov_11 hc_36
  have hcov_13 : Covered (25 * 1048576) (13 * 1048576) := covered_step 25 12 hcov_12 hc_37
  have hcov_14 : Covered (25 * 1048576) (14 * 1048576) := covered_step 25 13 hcov_13 hc_38
  have hcov_15 : Covered (25 * 1048576) (15 * 1048576) := covered_step 25 14 hcov_14 hc_39
  have hcov_16 : Covered (25 * 1048576) (16 * 1048576) := covered_step 25 15 hcov_15 hc_40
  have hcov_17 : Covered (25 * 1048576) (17 * 1048576) := covered_step 25 16 hcov_16 hc_41
  have hcov_18 : Covered (25 * 1048576) (18 * 1048576) := covered_step 25 17 hcov_17 hc_42
  have hcov_19 : Covered (25 * 1048576) (19 * 1048576) := covered_step 25 18 hcov_18 hc_43
  have hcov_20 : Covered (25 * 1048576) (20 * 1048576) := covered_step 25 19 hcov_19 hc_44
  have hcov_21 : Covered (25 * 1048576) (21 * 1048576) := covered_step 25 20 hcov_20 hc_45
  have hcov_22 : Covered (25 * 1048576) (22 * 1048576) := covered_step 25 21 hcov_21 hc_46
  have hcov_23 : Covered (25 * 1048576) (23 * 1048576) := covered_step 25 22 hcov_22 hc_47
  have hcov_24 : Covered (25 * 1048576) (24 * 1048576) := covered_step 25 23 hcov_23 hc_48
  have hcov_25 : Covered (25 * 1048576) (25 * 1048576) := covered_step 25 24 hcov_24 hc_49
  refine ⟨?_, ?_⟩
  · rw [show 2 * (50 * 1048576) = 104857600 by decide] at hinv_50
    push_cast at hinv_50
    exact hinv_50
  · intro n hn
    exact hcov_25 n (by omega) (by omega) (by omega)

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1_H2.main_proof
