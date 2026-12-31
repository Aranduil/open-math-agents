import OMAStatements.S_oeis_a262999
import Mathlib

open Nat renaming count → cnt, Prime → Pr, mod_lt → modL, count_eq_card_filter_range → cntR,
  testBit_land → bitA, testBit_two_pow_sub_one → bitP, pow_le_pow_right → powR,
  shiftRight_eq_div_pow → shr, div_div_eq_div_mul → divM, add_sub_of_le → asL,
  testBit_shiftLeft → bitL, testBit_two_pow_mul_add → bitM
open List renaming getD_cons_succ → getS, mem_range'_1 → memR
open Bool renaming and_eq_true → andT

/-!
# A disproof of Sun's conjecture on OEIS A262999

The conjecture says that `a(n) = 1` only for `n` in an explicit finite list. We show
`a(7872413) = 1`: the only pair is `(15015, 4749)`, with
`π(112732620) + π(22553001) = 6450605 + 1421808 = 7872413`.

Method. Each cut records two indices and their prime counts. A segmented sieve checks
the counts between consecutive cuts. Traversing the triangular numbers in increasing
order and the squares in decreasing order lets us discard a row or a column after
each comparison, by monotonicity. A separate check verifies the displayed pair.

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the notice are written as single quotes, since this repository forbids the
double-quote character.) Changes: larger windows and sieving primes, a 32768-bit population
count with a closed-form mask, a two-sequence chunk checker, and a merge-based pair check.
-/

namespace OMA.A262999Disproof

open OMA.S_oeis_a262999

/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

lemma testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, bitL, Bool.or_eq_true,
      andT, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

lemma testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, bitA]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

lemma lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def fstM (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

lemma dvd_firstMult (lo d : ℕ) : d ∣ fstM lo d := Dvd.intro_left _ rfl

lemma le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ fstM lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := modL (m + d - 1) hd
  rw [fstM, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

lemma fm_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    fstM lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [fstM, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (fstM lo d - lo))

lemma testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, andT, Bool.not_eq_true', bitL,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := fm_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := fm_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - fstM lo d = i - (fstM lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < fstM lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (fstM lo d - lo) + fstM lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

lemma testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, bitP, bitP,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

lemma testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

lemma bitSW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

lemma prime_iff {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
lemma geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def eMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

lemma evenMask_succ (w L : ℕ) :
    eMask w (L + 1) = 2 ^ (2 * w) * eMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := powR (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [eMask, eMask, geo_succ hq]
    ring
  · simp [eMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& eMask w L) + ((x >>> w) &&& eMask w L)

lemma landStep (w L x : ℕ) :
    x &&& eMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& eMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := powR (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (modL _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitA, evenMask_succ, bitM _ h1,
    bitM _ h2]
  split_ifs with hj
  · rw [bitP, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [bitA, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [shr, shr, divM,
      divM, Nat.mul_comm]
  rw [swar, swar, landStep, landStep, hshift, shr x w]
  ring

lemma dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := modL _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := modL _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact powR (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [divM, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

lemma cascade {w v L : ℕ} (x : ℕ) (hw : 0 < w) (hv : v = 2*w) :
    dsum v L (swar w L x) = dsum w (2*L) x := by rw [hv, dsum_swar hw]

def popTree (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ := popTree x % 2 ^ 32768

lemma pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (popTree x) := by rw [pc, dsum, dsum, add_zero]
  rw [h, popTree]
  simp (disch := decide) only [cascade, Nat.reduceMul]

lemma dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = cnt (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

lemma count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    cnt (fun i => i < len ∧ q i) M = cnt q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [cntR, cntR]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segC (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

lemma segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segC B a len = cnt (fun i => B.testBit (a + i) = true) len := by
  rw [segC, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, andT, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

lemma count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : cnt p n = cnt q n := by
  rw [cntR, cntR]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, cnt Pr (f (j + i)) = L.getD i 0

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segC B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

lemma chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → cnt Pr (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, andT, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : cnt Pr (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [getS, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `11833` -/

/-- The prime bitmask of `[0, 11833)`, sieved by `2, ..., 108`. -/
def little : ℕ := sieveW 0 11833 (List.range' 2 107)

lemma bitS {i : ℕ} (hi : i < 11833) : little.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 107, 0 < d := by
    intro d hd
    rw [memR] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 11833 → p ∈ List.range' 2 107 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [memR]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 107, 2 ≤ d := by
    intro d hd
    rw [memR] at hd
    omega
  rw [little, bitSW hi _ hpos,
    prime_iff (by omega : 0 + i < 11833) _ hall h2, zero_add]


/-- The primes below `11833`. -/
def ds : List ℕ := (List.range 11833).filter (fun p => little.testBit p)

lemma ds_eq : ds = (List.range 11833).filter (fun p => little.testBit p) := rfl

lemma mem_ds {p : ℕ} : p ∈ ds ↔ p < 11833 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (bitS hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (bitS hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `11833 ^ 2`. -/
def NMax : ℕ := 11833 * 11833

lemma testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [bitSW hi _ hpos, prime_iff (by omega : lo + i < NMax) _ hall h2]

/-! ## The two point sequences -/

/-- The number of primes below `fA k` is `π(k(k+1)/2)`. -/
def fA (k : ℕ) : ℕ := k * (k + 1) / 2 + 1

/-- The number of primes below `fB m` is `π(m ^ 2)`. -/
def fB (m : ℕ) : ℕ := m ^ 2 + 1

lemma count_fA (k : ℕ) : cnt Pr (fA k) = Nat.primeCounting (k * (k + 1) / 2) := rfl

lemma count_fB (m : ℕ) : cnt Pr (fB m) = Nat.primeCounting (m ^ 2) := rfl

lemma tri_mono {k k' : ℕ} (h : k ≤ k') : k * (k + 1) / 2 ≤ k' * (k' + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

lemma sq_mono {m m' : ℕ} (h : m ≤ m') : m ^ 2 ≤ m' ^ 2 := Nat.pow_le_pow_left h 2

structure Cut where
  i : ℕ
  j : ℕ
  a : ℕ
  b : ℕ

/-- Each cut records an index from each sequence and the two prime counts.
Moving to the next cut increases the triangular index and decreases the square index. -/
def cut : ℕ → Cut
  | 0 => ⟨0,11801,0,7872809⟩
  | 1 => ⟨1475,11733,84885,7787673⟩
  | 2 => ⟨2086,11673,161099,7712516⟩
  | 3 => ⟨2554,11613,234428,7638036⟩
  | 4 => ⟨2950,11555,306255,7566286⟩
  | 5 => ⟨3298,11498,376944,7496105⟩
  | 6 => ⟨3613,11441,446592,7426148⟩
  | 7 => ⟨3902,11385,515518,7357804⟩
  | 8 => ⟨4172,11329,584014,7289525⟩
  | 9 => ⟨4425,11273,651784,7221805⟩
  | 10 => ⟨4664,11217,719024,7154206⟩
  | 11 => ⟨4892,11161,786130,7086929⟩
  | 12 => ⟨5109,11105,852514,7019950⟩
  | 13 => ⟨5318,11050,918810,6954586⟩
  | 14 => ⟨5519,10994,984739,6888148⟩
  | 15 => ⟨5713,10938,1050487,6822244⟩
  | 16 => ⟨5900,10882,1115815,6756702⟩
  | 17 => ⟨6082,10827,1181069,6692494⟩
  | 18 => ⟨6258,10771,1245786,6627350⟩
  | 19 => ⟨6429,10715,1310301,6562499⟩
  | 20 => ⟨6596,10659,1374814,6498158⟩
  | 21 => ⟨6759,10603,1439088,6433964⟩
  | 22 => ⟨6918,10547,1503180,6370125⟩
  | 23 => ⟨7074,10490,1567387,6305516⟩
  | 24 => ⟨7226,10434,1631012,6242096⟩
  | 25 => ⟨7375,10377,1694702,6177863⟩
  | 26 => ⟨7521,10321,1758155,6115084⟩
  | 27 => ⟨7664,10264,1821340,6051618⟩
  | 28 => ⟨7805,10207,1884777,5988436⟩
  | 29 => ⟨7943,10150,1947659,5925503⟩
  | 30 => ⟨8079,10092,2010821,5861671⟩
  | 31 => ⟨8213,10035,2073863,5799460⟩
  | 32 => ⟨8344,9977,2136115,5736439⟩
  | 33 => ⟨8473,9919,2198511,5673939⟩
  | 34 => ⟨8601,9861,2261234,5611456⟩
  | 35 => ⟨8726,9803,2323357,5549515⟩
  | 36 => ⟨8850,9744,2385905,5486773⟩
  | 37 => ⟨8972,9686,2448068,5425224⟩
  | 38 => ⟨9093,9626,2510490,5362161⟩
  | 39 => ⟨9212,9567,2572463,5300462⟩
  | 40 => ⟨9329,9508,2634118,5239039⟩
  | 41 => ⟨9445,9448,2695962,5177055⟩
  | 42 => ⟨9559,9388,2757597,5115222⟩
  | 43 => ⟨9672,9328,2819137,5053831⟩
  | 44 => ⟨9784,9267,2880730,4991760⟩
  | 45 => ⟨9895,9206,2942318,4930101⟩
  | 46 => ⟨10004,9145,3003623,4868801⟩
  | 47 => ⟨10112,9084,3064875,4807832⟩
  | 48 => ⟨10219,9022,3126144,4746274⟩
  | 49 => ⟨10325,8961,3187430,4685873⟩
  | 50 => ⟨10430,8898,3248427,4624069⟩
  | 51 => ⟨10534,8836,3309598,4563676⟩
  | 52 => ⟨10637,8773,3370704,4502628⟩
  | 53 => ⟨10738,8710,3431282,4442051⟩
  | 54 => ⟨10839,8646,3492187,4380678⟩
  | 55 => ⟨10939,8582,3552986,4319951⟩
  | 56 => ⟨11038,8517,3613799,4258615⟩
  | 57 => ⟨11136,8453,3674220,4198512⟩
  | 58 => ⟨11234,8388,3735267,4137938⟩
  | 59 => ⟨11330,8323,3795639,4077651⟩
  | 60 => ⟨11426,8256,3856213,4016265⟩
  | 61 => ⟨11521,8190,3916930,3955972⟩
  | 62 => ⟨11615,8123,3977356,3895173⟩
  | 63 => ⟨11708,8057,4037452,3835847⟩
  | 64 => ⟨11800,7989,4097383,3775256⟩
  | 65 => ⟨11892,7921,4157687,3714932⟩
  | 66 => ⟨11983,7853,4217727,3655191⟩
  | 67 => ⟨12074,7783,4278338,3594192⟩
  | 68 => ⟨12164,7714,4338570,3534483⟩
  | 69 => ⟨12253,7644,4398356,3474454⟩
  | 70 => ⟨12341,7574,4458210,3414980⟩
  | 71 => ⟨12429,7503,4518135,3354928⟩
  | 72 => ⟨12516,7432,4577714,3295416⟩
  | 73 => ⟨12603,7359,4637786,3234908⟩
  | 74 => ⟨12689,7286,4697563,3174876⟩
  | 75 => ⟨12774,7213,4757143,3115368⟩
  | 76 => ⟨12859,7140,4816863,3056310⟩
  | 77 => ⟨12944,7064,4876959,2995515⟩
  | 78 => ⟨13027,6990,4935990,2936629⟩
  | 79 => ⟨13111,6914,4996041,2877021⟩
  | 80 => ⟨13193,6838,5055089,2817979⟩
  | 81 => ⟨13276,6760,5115124,2757911⟩
  | 82 => ⟨13357,6683,5174121,2699015⟩
  | 83 => ⟨13438,6604,5233263,2639420⟩
  | 84 => ⟨13519,6524,5292913,2579746⟩
  | 85 => ⟨13599,6444,5351998,2520672⟩
  | 86 => ⟨13679,6363,5411417,2461557⟩
  | 87 => ⟨13758,6281,5470457,2402300⟩
  | 88 => ⟨13837,6198,5529880,2342858⟩
  | 89 => ⟨13916,6114,5589587,2283514⟩
  | 90 => ⟨13994,6028,5648840,2223679⟩
  | 91 => ⟨14071,5943,5707321,2165126⟩
  | 92 => ⟨14148,5856,5766322,2106120⟩
  | 93 => ⟨14225,5768,5825587,2047239⟩
  | 94 => ⟨14301,5679,5884490,1988307⟩
  | 95 => ⟨14377,5588,5943576,1928979⟩
  | 96 => ⟨14453,5496,6003075,1869881⟩
  | 97 => ⟨14528,5403,6061856,1810801⟩
  | 98 => ⟨14602,5310,6120138,1752828⟩
  | 99 => ⟨14677,5213,6179617,1693349⟩
  | 100 => ⟨14751,5115,6238594,1634088⟩
  | 101 => ⟨14824,5017,6296957,1575914⟩
  | 102 => ⟨14897,4916,6355447,1516976⟩
  | 103 => ⟨14970,4814,6414191,1458573⟩
  | 104 => ⟨15043,4708,6473453,1398983⟩
  | 105 => ⟨15115,4603,6531729,1341053⟩
  | 106 => ⟨15187,4494,6590458,1282278⟩
  | 107 => ⟨15258,4384,6648749,1224083⟩
  | 108 => ⟨15329,4271,6707116,1165747⟩
  | 109 => ⟨15400,4154,6765843,1106599⟩
  | 110 => ⟨15471,4035,6824572,1048034⟩
  | 111 => ⟨15541,3913,6882906,989544⟩
  | 112 => ⟨15611,3788,6941460,931262⟩
  | 113 => ⟨15680,3660,6999417,873321⟩
  | 114 => ⟨15749,3527,7057737,815037⟩
  | 115 => ⟨15818,3389,7116135,756382⟩
  | 116 => ⟨15887,3246,7174892,697851⟩
  | 117 => ⟨15955,3098,7232935,639706⟩
  | 118 => ⟨16023,2943,7291157,581303⟩
  | 119 => ⟨16091,2780,7349797,522695⟩
  | 120 => ⟨16159,2609,7408283,464313⟩
  | 121 => ⟨16226,2428,7466456,406123⟩
  | 122 => ⟨16293,2234,7524666,347926⟩
  | 123 => ⟨16359,2027,7582161,290343⟩
  | 124 => ⟨16426,1795,7640922,231706⟩
  | 125 => ⟨16492,1537,7698796,173723⟩
  | 126 => ⟨16558,1232,7757096,115440⟩
  | 127 => ⟨16623,848,7814558,57963⟩
  | _ => ⟨16689,0,7873136,0⟩

/-- All the counts between two cut indices, computed by one segmented sieve. -/
def follow (f : ℕ → ℕ) (B lo : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, i, c =>
    let d := c + segC B (f i - lo) (f (i+1)-f i)
    d :: follow f B lo n (i+1) d

def run (f : ℕ → ℕ) (i k c : ℕ) :=
  c :: follow f (sieveW (f i) (f k-f i) ds) (f i) (k-i) i c

def fits (f : ℕ → ℕ) (i k c d : ℕ) :=
  let L := run f i k c
  let S := f k-f i
  decide (i < k ∧ f i + S ≤ NMax ∧ L.length = k-i+1 ∧ L.getD (k-i) 0 = d) &&
    chk f (sieveW (f i) S ds) (f i) S i c L.tail

/-- Move along the boundary of the region where the sum is too small.
At equality, check both continuations so that repeated counts are handled. -/
def meet : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, [], _ => true
  | _+1, _, _, _::_, [] => true
  | n+1, i, j, a::as, b::bs =>
    if a+b < 7872413 then meet n (i+1) j as (b::bs)
    else if 7872413 < a+b then meet n i (j-1) (a::as) bs
    else decide (i=15015 ∧ j=4749) && meet n (i+1) j as (b::bs) &&
      meet n i (j-1) (a::as) bs

def goodStep (w : ℕ) :=
  let p := cut w
  let q := cut (w+1)
  let L := run fA p.i q.i p.a
  let R := run fB q.j p.j q.b
  fits fA p.i q.i p.a q.a && fits fB q.j p.j q.b p.b &&
    decide (7872413 < p.a+p.b ∧ p.a+R.getD (p.j-1-q.j) 0 < 7872413) &&
    meet 3000 p.i p.j L R.reverse

abbrev A (i : ℕ) := cnt Pr (fA i)
abbrev B (i : ℕ) := cnt Pr (fB i)
lemma am : Monotone A := fun _ _ h => Nat.monotone_primeCounting (tri_mono h)
lemma bm : Monotone B := fun _ _ h => Nat.monotone_primeCounting (sq_mono h)

lemma segment {f : ℕ → ℕ} {i k c d : ℕ} (h : fits f i k c d = true)
    (hc : cnt Pr (f i) = c) :
    i < k ∧ (run f i k c).length = k-i+1 ∧ cnt Pr (f k) = d ∧
      Good f i (run f i k c) := by
  simp only [fits,andT,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hN,hl,hd⟩,h⟩ := h
  have g := chk_sound f _ _ _ (testBit_sieveW_ds hN) _ i c h hc
  have q : Good f i (run f i k c) := by
    intro j hj
    cases j with
    | zero => simpa [run] using hc
    | succ j =>
      have u := g j (by simpa [run] using hj)
      rw [show i+1+j=i+j.succ by omega] at u
      exact u
  have u := q (k-i) (by omega)
  rw [show i+(k-i)=k by omega,hd] at u
  exact ⟨hi,hl,u,q⟩

def Back (j : ℕ) (l : List ℕ) := ∀ i < l.length, B (j-i) = l.getD i 0
lemma back {j k : ℕ} {l : List ℕ} (h : Good fB k l) (hl : k+l.length=j+1) :
    Back j l.reverse := by
  intro i hi
  rw [List.getD_eq_getElem _ _ hi,List.getElem_reverse]
  rw [List.length_reverse] at hi
  have u := h (l.length-1-i) (by omega)
  rw [List.getD_eq_getElem _ _ (by omega),show k+(l.length-1-i)=j-i by omega] at u
  exact u

/-- Monotonicity justifies discarding a row or a column at each comparison. -/
lemma meet_ok {x y n i j : ℕ} {l r : List ℕ} (eq : A x+B y=7872413)
    (h : meet n i j l r = true) (a : Good fA i l) (b : Back j r)
    (ix : i ≤ x) (xl : x < i+l.length) (yj : y ≤ j) (yr : j < y+r.length) :
    x=15015 ∧ y=4749 := by
  induction n generalizing i j l r with
  | zero => simp [meet] at h
  | succ n ih =>
    obtain _|⟨u,l⟩ := l
    · simp at xl; omega
    obtain _|⟨v,r⟩ := r
    · simp at yr; omega
    rw [List.length_cons] at xl yr
    have ai : A i = u := by simpa [A] using a 0 (by simp)
    have bj : B j = v := by simpa using b 0 (by simp)
    have f (hx : i<x) (t : meet n (i+1) j l (v::r) = true) : x=15015 ∧ y=4749 := by
      refine ih t ?_ b hx (by omega) yj yr
      intro z hz
      have e := a (z+1) (by simpa)
      rwa [getS,show i+(z+1)=i+1+z by omega] at e
    have g (hy : y<j) (t : meet n i (j-1) (u::l) r = true) : x=15015 ∧ y=4749 := by
      refine ih t a ?_ ix xl (by omega) (by omega)
      intro z hz
      have e := b (z+1) (by simpa)
      rwa [getS,show j-(z+1)=j-1-z by omega] at e
    rw [meet] at h
    split_ifs at h with hl hr
    · apply f _ h
      by_contra! k
      have := am k
      have := bm yj
      omega
    · apply g _ h
      by_contra! k
      have := bm k
      have := am ix
      omega
    · simp only [andT,decide_eq_true_eq] at h
      by_cases h₁ : i < x
      · exact f h₁ h.1.2
      by_cases h₂ : y < j
      · exact g h₂ h.2
      obtain ⟨ha,hb⟩ := h.1.1
      omega

lemma align {x y i j : ℕ} {l r : List ℕ}
    (a : Good fA i l) (b : Good fB j r)
    (ix : i ≤ x) (jy : j ≤ y) (xl : x-i < l.length) (yr : y-j < r.length)
    (hit : l.getD (x-i) 0 + r.getD (y-j) 0 = 7872413) : A x + B y = 7872413 := by
  have p := a _ xl
  have q := b _ yr
  rw [asL ix] at p
  rw [asL jy] at q
  exact (congrArg₂ Nat.add p q).trans hit

lemma countOne {m u v : ℕ} (hu : u ∈ Finset.Icc 1 (2 * m + 2))
    (hv : v ∈ Finset.Icc 1 (2 * m + 2)) (found : A u + B v = m)
    (unique : ∀ x y, A x + B y = m → x=u ∧ y=v) : a m = 1 := by
  have one : pairs m = {(u,v)} := by
    ext ⟨x,y⟩
    rw [pairs,Finset.mem_filter,Finset.mem_singleton,Prod.mk.injEq]
    change (_ ∧ A x + B y = m) ↔ x = u ∧ y = v
    rw [Finset.mem_product]
    exact ⟨fun h => unique x y h.2, by rintro ⟨rfl,rfl⟩; exact ⟨⟨hu,hv⟩,found⟩⟩
  rw [a,one,Finset.card_singleton]

set_option maxHeartbeats 5000000 in
/-- The cuts bound every solution between a pair of consecutive windows. -/
lemma assemble (ok : ∀ w < 128, goodStep w = true)
    (hit : (run fA (cut 103).i (cut (103+1)).i (cut 103).a).getD (15015-(cut 103).i) 0 +
      (run fB (cut (103+1)).j (cut 103).j (cut (103+1)).b).getD (4749-(cut (103+1)).j) 0 = 7872413) : a 7872413 = 1 := by
  simp only [goodStep,andT,decide_eq_true_eq] at ok
  have left (w : ℕ) (hw : w ≤ 128) : A (cut w).i = (cut w).a := by
    induction w with
    | zero => decide
    | succ w ih => exact (segment (ok w hw).1.1.1 (ih (by omega))).2.2.1
  have right (w : ℕ) (hw : w ≤ 128) : B (cut w).j = (cut w).b := by
    suffices ∀ d ≤ 128, B (cut (128-d)).j = (cut (128-d)).b by
      simpa [Nat.sub_sub_self hw] using this (128-w) (by omega)
    intro d hd
    induction d with
    | zero => decide
    | succ d ih =>
      have u := ih (by omega)
      rw [show 128-d = 128-(d+1)+1 by omega] at u
      exact (segment (ok (128-(d+1)) (by omega)).1.1.2 u).2.2.1
  have l (w : ℕ) (hw : w < 128) :=
    segment (ok w hw).1.1.1 (left w (by omega))
  have r (w : ℕ) (hw : w < 128) :=
    segment (ok w hw).1.1.2 (right (w+1) hw)
  have inRange (w : ℕ) (hw : w ≤ 128) {x y : ℕ} (hx : x < (cut w).i)
      (hy : y < (cut w).j) : A x + B y < 7872413 := by
    have hw' : w < 128 := by
      by_contra! h
      rw [show w=128 by omega] at hy
      exact Nat.not_lt_zero y hy
    obtain ⟨hj,hl,_,g⟩ := r w hw'
    have d := g ((cut w).j-1-(cut (w+1)).j) (by omega)
    rw [asL (by omega)] at d
    have t := (ok w hw').1.2.2
    rw [←d,←left w hw] at t
    exact lt_of_le_of_lt (Nat.add_le_add (am hx.le) (bm (by omega : y ≤ (cut w).j-1))) t
  have cover (x k : ℕ) (hk : x < (cut k).i) :
      ∃ w < k, (cut w).i ≤ x ∧ x < (cut (w+1)).i := by
    induction k with
    | zero => exact (Nat.not_lt_zero x hk).elim
    | succ k ih =>
      by_cases h : x < (cut k).i
      · obtain ⟨w,e,u⟩ := ih h
        exact ⟨w,by omega,u⟩
      exact ⟨k,by omega,by omega,hk⟩
  have unique (x y : ℕ) (e : A x + B y = 7872413) : x=15015 ∧ y=4749 := by
    have hi : x < (cut 128).i := by
      by_contra! h
      have u := am h
      rw [left 128 le_rfl] at u
      change 7873136 ≤ A x at u
      omega
    obtain ⟨w,hw,hx,hk⟩ := cover x 128 hi
    obtain ⟨hi,hl,_,a⟩ := l w hw
    obtain ⟨hj,hr,_,b⟩ := r w hw
    have hy : y < (cut w).j := by
      by_contra! h
      have u := Nat.add_le_add (am hx) (bm h)
      rw [left w hw.le,right w hw.le] at u
      have := (ok w hw).1.2.1
      omega
    have hz : (cut (w+1)).j ≤ y := by
      by_contra! h
      exact (inRange (w+1) hw hk h).ne e
    exact meet_ok e (ok w hw).2 a (back b (by omega)) hx (by omega) hy.le
      (by rw [List.length_reverse]; omega)
  refine countOne (u:=15015) (v:=4749) ?_ ?_ ?_ unique
  · rw [Finset.mem_Icc];omega
  · rw [Finset.mem_Icc];omega
  · obtain ⟨_,hl,_,a⟩ := l 103 (by decide)
    obtain ⟨_,hr,_,b⟩ := r 103 (by decide)
    refine align a b (by decide) (by decide) ?_ ?_ hit
    · rw [hl];decide
    · rw [hr];decide

set_option maxHeartbeats 650000000 in
lemma checked (w : ℕ) (hw : w < 128) : goodStep w = true := by
  interval_cases w <;> decide +kernel

set_option maxHeartbeats 40000000 in
lemma a_eq_one : a 7872413 = 1 := assemble checked (by decide +kernel)

end OMA.A262999Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262999.main) := by
  intro h
  have h1 := h.2 7872413 OMA.A262999Disproof.a_eq_one
  simp at h1
