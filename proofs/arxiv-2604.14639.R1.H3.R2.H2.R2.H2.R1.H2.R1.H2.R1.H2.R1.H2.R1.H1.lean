import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Adapted from @GearoidDC's merged l ≤ 300 proof, with original credits below.
-- Source: proofs/arxiv-2604.14639.R1.H3.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- No finite table or assumption from the l ≤ 300 part is used.
-- Credit: @theogvicko
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/118725
namespace GPBridge
open OMA.S_arxiv_2604_14639
def H1 : Prop := ∀ l m : ℕ, 0 < l → 2 ≤ m →
  (∑ i ∈ Finset.range ((m + 3) / 3 + 2), (m.choose i) ^ l) *
      (∑ i ∈ Finset.range ((m + 3) / 3 + 1), (((m + 3) / 3).choose i) ^ l) <
    (∑ i ∈ Finset.range ((m + 3) / 3 + 1), (m.choose i) ^ l) *
      (∑ i ∈ Finset.range ((m + 3) / 3 + 2), (((m + 3) / 3 + 1).choose i) ^ l)

def H2 : Prop := ∀ l k : ℕ, 0 < l → 1 ≤ k →
  (∑ i ∈ Finset.range (k + 1), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ l) ≠
    (∑ i ∈ Finset.range (k + 2), ((3 * k).choose i) ^ l) *
      (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ l)

lemma nat_of_x_eq (m l r : ℕ) (h : x m l (1 : ℝ) r = x m l (1 : ℝ) (r + 1)) :
    (∑ i ∈ Finset.range (r + 1), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 2), ((r + 1).choose i) ^ l) =
      (∑ i ∈ Finset.range (r + 2), (m.choose i) ^ l) *
        (∑ i ∈ Finset.range (r + 1), (r.choose i) ^ l) := by
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l r
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
    OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (r + 1)
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  simp only [one_pow, mul_one] at h
  exact_mod_cast h
end GPBridge

-- Credit: @xor2k
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/180483
section
/-!
For `m ≤ 3*r - 1`, the recurrence for successive binomial coefficients
bounds their ratio by `Q_j = (3*r - 1 - j)/(j + 1)`. Let
`B_j = (3*r - 1 - j + s)/(j + 1)` and write `N_j` for the numerator
prefix sum. The induction giving `N_{j+1} < B_j^l * N_j` uses
`1 - (Q_j/B_{j-1})^l ≤ B_j^l - Q_j^l` at each positive index.
The shifts 3, 2, and 1 give bounds for exponents 1, 2, and at least 3,
respectively. At the smallest indices with exponent greater than 1,
the final coefficient alone suffices.
The denominator uses the binomial theorem, Vandermonde's identity, and
the denominator bound in arxiv-2604.14639.R1.H3.R2.
-/

namespace OMA.GlasbyPasemanRightBoundary

open scoped BigOperators

noncomputable section

private def term (m l j : ℕ) : ℝ := (m.choose j : ℝ) ^ l

private def prefixSum (m l j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), term m l i

private lemma term_nonneg (m l i : ℕ) : 0 ≤ term m l i := by
  unfold term
  positivity

private lemma prefix_pos (m l j : ℕ) : 0 < prefixSum m l j := by
  unfold prefixSum
  rw [Finset.sum_range_succ']
  have h : 0 ≤ ∑ i ∈ Finset.range j, term m l (i + 1) :=
    Finset.sum_nonneg fun i _ => term_nonneg m l (i + 1)
  have ht : term m l 0 = 1 := by simp [term]
  rw [ht]
  exact add_pos_of_nonneg_of_pos h zero_lt_one

private lemma term_le_prefix (m l j : ℕ) : term m l j ≤ prefixSum m l j := by
  exact Finset.single_le_sum (fun i _ => term_nonneg m l i) (by simp)

private lemma prefix_succ (m l j : ℕ) :
    prefixSum m l (j + 1) = prefixSum m l j + term m l (j + 1) :=
  Finset.sum_range_succ _ (j + 1)

private lemma pow_gap_lower (l : ℕ) (hl : 0 < l) {v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (l : ℝ) * v ^ (l - 1) * (u - v) ≤ u ^ l - v ^ l := by
  rw [← geom_sum₂_mul u v l]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hvu)
  calc
    (l : ℝ) * v ^ (l - 1) = ∑ _i ∈ Finset.range l, v ^ (l - 1) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hidx : i + (l - 1 - i) = l - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc
        v ^ (l - 1) = v ^ i * v ^ (l - 1 - i) := by rw [← pow_add, hidx]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu i) (pow_nonneg hv _)

private lemma one_sub_pow_le (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ l ≤ (l : ℝ) * (1 - t) := by
  rw [← geom_sum_mul_of_le_one ht1]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht1)
  calc
    (∑ i ∈ Finset.range l, t ^ i) ≤
        ∑ _i ∈ Finset.range l, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_one₀ ht ht1
    _ = _ := by simp

/-- Shifted ratio for row `3*r - 1`. -/
private def ratio (r j : ℕ) (s : ℝ) : ℝ :=
  (3 * (r : ℝ) - 1 - j + s) / ((j : ℝ) + 1)

private lemma ratio_mono {r i j : ℕ} {s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hij : i ≤ j) (hj : j ≤ r) : ratio r j s ≤ ratio r i s := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ r := by exact_mod_cast hj
  unfold ratio
  calc
    _ ≤ (3 * (r : ℝ) - 1 - j + s) / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma ratio_pos {r : ℕ} (hr : 1 ≤ r) : 0 < ratio r r 0 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold ratio
  exact div_pos (by linarith) (by positivity)

private lemma term_succ_le {m l r j : ℕ} (hm : m + 1 ≤ 3 * r) (hj : j ≤ m) :
    term m l (j + 1) ≤ ratio r j 0 ^ l * term m l j := by
  have hm' : (m : ℝ) + 1 ≤ 3 * r := by exact_mod_cast hm
  have hrec : (m.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (m.choose j : ℝ) * ((m : ℝ) - j) := by
    rw [← Nat.cast_sub hj]
    exact_mod_cast Nat.choose_succ_right_eq m j
  unfold term
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  unfold ratio
  rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [hrec, mul_comm (3 * (r : ℝ) - 1 - j)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The extra shift in the ratio compensates for its change from one index to the next. -/
private lemma shifted_growth {m l r : ℕ} {s : ℝ}
    (hl : 0 < l) (hr : 1 ≤ r) (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r) (hs : 1 ≤ s)
    (hb : 1 < ratio r r s) (hshift : (s + 3) / 2 ≤ s * ratio r r 0 ^ (l - 1)) :
    prefixSum m l (r + 1) < ratio r r s ^ l * prefixSum m l r := by
  let q := fun j => ratio r j 0
  let b := fun j => ratio r j s
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hqr : 0 < q r := ratio_pos hr
  have hq (j : ℕ) (hj : j ≤ r) : q r ≤ q j := ratio_mono hr le_rfl hj le_rfl
  have hq0 (j : ℕ) (hj : j ≤ r) : 0 ≤ q j := hqr.le.trans (hq j hj)
  have hb' (j : ℕ) (hj : j ≤ r) : 1 < b j :=
    hb.trans_le (ratio_mono hr (by linarith) hj le_rfl)
  have hgap (j : ℕ) (hj : j ≤ r) :
      (l : ℝ) * ((s + 3) / 2 / ((j : ℝ) + 1)) ≤ b j ^ l - q j ^ l := by
    have heq : b j - q j = s / ((j : ℝ) + 1) := by
      simp only [b, q, ratio, add_zero, ← sub_div]
      ring
    have hle : q j ≤ b j := by
      have := div_nonneg (show 0 ≤ s by linarith) (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
      linarith
    have hpow : (s + 3) / 2 ≤ s * q j ^ (l - 1) :=
      hshift.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hqr.le (hq j hj) _) (by linarith))
    calc
      _ ≤ (l : ℝ) * (s * q j ^ (l - 1) / ((j : ℝ) + 1)) := by
        gcongr
      _ = (l : ℝ) * q j ^ (l - 1) * (b j - q j) := by rw [heq]; ring
      _ ≤ _ := pow_gap_lower l hl (hq0 j hj) hle
  have hstep (i : ℕ) (hi : i + 1 ≤ r) :
      q (i + 1) ^ l * (b i ^ l - 1) ≤ (b (i + 1) ^ l - 1) * b i ^ l := by
    have hbi := hb' i (by omega)
    have hqle : q (i + 1) ≤ b i := by
      refine (ratio_mono hr le_rfl (Nat.le_succ i) hi).trans ?_
      change ratio r i 0 ≤ ratio r i s
      unfold ratio
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hrc : (i : ℝ) + 1 ≤ r := by exact_mod_cast hi
    have hden : 0 < 3 * (r : ℝ) - (i + 1) + s := by linarith
    have hform : ((i : ℝ) + 2) * (1 - q (i + 1) / b i) =
        1 + (s + 1) * ((i : ℝ) + 1) / (3 * (r : ℝ) - (i + 1) + s) := by
      dsimp [q, b, ratio]
      push_cast
      field_simp (disch := linarith)
      ring
    have hfrac : ((i : ℝ) + 1) / (3 * (r : ℝ) - (i + 1) + s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    have hscaled : ((i : ℝ) + 2) * (1 - q (i + 1) / b i) ≤ (s + 3) / 2 := by
      rw [hform, mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ s + 1 by linarith)
      linarith
    have hdelta : 1 - q (i + 1) / b i ≤ (s + 3) / 2 / ((i : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      simpa only [mul_comm] using hscaled
    have hineq : 1 - (q (i + 1) / b i) ^ l ≤ b (i + 1) ^ l - q (i + 1) ^ l := by
      calc
        _ ≤ (l : ℝ) * (1 - q (i + 1) / b i) :=
          one_sub_pow_le l (div_nonneg (hq0 _ hi) (by linarith)) ((div_le_one (by linarith)).2 hqle)
        _ ≤ (l : ℝ) * ((s + 3) / 2 / ((i : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hdelta (by positivity)
        _ ≤ _ := by
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hgap (i + 1) hi
    have hbip : 0 < b i ^ l := pow_pos (by linarith) _
    rw [div_pow] at hineq
    have hclear := mul_le_mul_of_nonneg_right hineq hbip.le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hbip.ne'] at hclear
    linarith only [hclear, show (b (i + 1) ^ l - 1) * b i ^ l -
        q (i + 1) ^ l * (b i ^ l - 1) =
        (b (i + 1) ^ l - q (i + 1) ^ l) * b i ^ l - (b i ^ l - q (i + 1) ^ l) by ring]
  have hind : ∀ j ≤ r, term m l (j + 1) < (b j ^ l - 1) * prefixSum m l j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hgap0 : (l : ℝ) * ((s + 3) / 2) ≤ b 0 ^ l - q 0 ^ l := by
        simpa using hgap 0 (Nat.zero_le r)
      have hbase := term_succ_le (l := l) hm (Nat.zero_le m)
      have hgt : 1 < (l : ℝ) * ((s + 3) / 2) := by
        calc
          (1 : ℝ) < (s + 3) / 2 := by linarith
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hl' (show 0 ≤ (s + 3) / 2 by linarith)
      have ht : term m l 0 = 1 := by simp [term]
      have hp : prefixSum m l 0 = 1 := by simp [prefixSum, ht]
      change term m l (0 + 1) ≤ q 0 ^ l * term m l 0 at hbase
      rw [ht, mul_one] at hbase
      rw [hp, mul_one]
      linarith
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hbi : 1 < b i ^ l := one_lt_pow₀ (hb' i (by omega)) hl.ne'
      have hqpow : 0 < q (i + 1) ^ l := pow_pos (hqr.trans_le (hq (i + 1) hi)) _
      have hrec : b i ^ l * term m l (i + 1) < (b i ^ l - 1) * prefixSum m l (i + 1) := by
        rw [prefix_succ]
        linarith only [hprev, show (b i ^ l - 1) * (prefixSum m l i + term m l (i + 1)) -
            b i ^ l * term m l (i + 1) =
            (b i ^ l - 1) * prefixSum m l i - term m l (i + 1) by ring]
      apply lt_of_mul_lt_mul_left (a := b i ^ l) _ (by linarith)
      calc
        b i ^ l * term m l (i + 1 + 1) ≤ b i ^ l * (q (i + 1) ^ l * term m l (i + 1)) :=
          mul_le_mul_of_nonneg_left (term_succ_le hm (hi.trans hrm)) (by linarith)
        _ = q (i + 1) ^ l * (b i ^ l * term m l (i + 1)) := by ring
        _ < q (i + 1) ^ l * ((b i ^ l - 1) * prefixSum m l (i + 1)) :=
          mul_lt_mul_of_pos_left hrec hqpow
        _ = (q (i + 1) ^ l * (b i ^ l - 1)) * prefixSum m l (i + 1) := by ring
        _ ≤ ((b (i + 1) ^ l - 1) * b i ^ l) * prefixSum m l (i + 1) :=
          mul_le_mul_of_nonneg_right (hstep i hi) (prefix_pos _ _ _).le
        _ = _ := by ring
  have h := hind r le_rfl
  rw [prefix_succ]
  rw [sub_mul, one_mul] at h
  linarith only [h]

private def lowerRatio (r : ℕ) : ℝ := 2 * ((r : ℝ) + 1) / ((r : ℝ) + 2)

private lemma denominator_ge (l r : ℕ) :
    lowerRatio r ^ l * prefixSum r l r ≤ prefixSum (r + 1) l (r + 1) := by
  unfold lowerRatio
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_lower 1 one_pos l r
  simpa only [one_pow, mul_one, one_add_one_eq_two, prefixSum, term, mul_comm] using h

private lemma strict_of_growth {m l r : ℕ} {a : ℝ}
    (hN : prefixSum m l (r + 1) < a * prefixSum m l r)
    (hD : a * prefixSum r l r ≤ prefixSum (r + 1) l (r + 1)) :
    prefixSum m l (r + 1) * prefixSum r l r <
      prefixSum m l r * prefixSum (r + 1) l (r + 1) := by
  calc
    _ < (a * prefixSum m l r) * prefixSum r l r :=
      mul_lt_mul_of_pos_right hN (prefix_pos _ _ _)
    _ = prefixSum m l r * (a * prefixSum r l r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (prefix_pos _ _ _).le

private lemma small_power {q g : ℝ} (hq : 0 ≤ q) (hqg : q ≤ g) (hg : 1 ≤ g)
    {k l : ℕ} (hkl : k ≤ l) (h : 1 + q ^ k < g ^ k) : 1 + q ^ l < g ^ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ q, pow_succ g]
    calc
      1 + q ^ n * q ≤ (1 + q ^ n) * g := by
        rw [add_mul, one_mul]
        exact add_le_add hg (mul_le_mul_of_nonneg_left hqg (pow_nonneg hq _))
      _ < _ := mul_lt_mul_of_pos_right ih (by linarith)

private lemma growth_of_one_add_pow {m l r : ℕ} (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r)
    (h : 1 + ratio r r 0 ^ l < lowerRatio r ^ l) :
    prefixSum m l (r + 1) < lowerRatio r ^ l * prefixSum m l r := by
  rw [prefix_succ]
  calc
    _ ≤ prefixSum m l r + ratio r r 0 ^ l * term m l r :=
      add_le_add (le_refl _) (term_succ_le hm hrm)
    _ ≤ (1 + ratio r r 0 ^ l) * prefixSum m l r := by
      rw [add_mul, one_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (term_le_prefix m l r)
        (pow_nonneg (ratio_pos (by omega : 1 ≤ r)).le _))
    _ < _ := mul_lt_mul_of_pos_right h (prefix_pos _ _ _)

private lemma diagonal_ratio (r : ℕ) (s : ℝ) :
    ratio r r s = (2 * (r : ℝ) - 1 + s) / ((r : ℝ) + 1) := by unfold ratio; ring

private lemma prefix_square (r : ℕ) : prefixSum r 2 r = (r.centralBinom : ℝ) := by
  simp only [prefixSum, term, ← Nat.cast_pow, ← Nat.cast_sum,
    Nat.sum_range_choose_sq, ← Nat.centralBinom_eq_two_mul_choose]

private lemma right_descent {l m r : ℕ}
    (hl : 0 < l) (hr : 1 ≤ r) (hrm : r ≤ m) (hm : m + 1 ≤ 3 * r) :
    prefixSum m l (r + 1) * prefixSum r l r <
      prefixSum m l r * prefixSum (r + 1) l (r + 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  by_cases hl1 : l = 1
  · subst l
    have hb : ratio r r 3 = 2 := by
      rw [diagonal_ratio, div_eq_iff (by positivity)]
      ring
    refine strict_of_growth (a := 2) ?_ ?_
    · simpa only [hb, pow_one] using
        (shifted_growth (l := 1) (s := 3) (by omega) hr hrm hm (by norm_num)
          (by rw [hb]; norm_num) (by norm_num))
    · have hden (j : ℕ) : prefixSum j 1 j = (2 : ℝ) ^ j := by
        simp only [prefixSum, term, pow_one, ← Nat.cast_sum, Nat.sum_range_choose,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hden, hden, pow_succ, mul_comm]
  by_cases hsmall : r ≤ 2 ∨ (3 ≤ l ∧ r ≤ 4)
  · apply strict_of_growth (growth_of_one_add_pow hrm hm ?_) (denominator_ge l r)
    by_cases hr2 : r ≤ 2
    · have h2 : 2 ≤ l := by omega
      interval_cases r <;>
        apply small_power (k := 2) _ _ _ h2 <;> norm_num [ratio, lowerRatio]
    · have hl3 : 3 ≤ l := by omega
      have hr3 : 3 ≤ r := by omega
      have hr4 : r ≤ 4 := by omega
      interval_cases r <;>
        apply small_power (k := 3) _ _ _ hl3 <;> norm_num [ratio, lowerRatio]
  by_cases hl2 : l = 2
  · subst l
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    have hq : (5 : ℝ) / 4 ≤ ratio r r 0 := by
      rw [diagonal_ratio, le_div_iff₀ (by positivity)]
      linarith
    have hb : 1 < ratio r r 2 := by
      rw [diagonal_ratio, lt_div_iff₀ (by positivity)]
      linarith
    have hb2 : ratio r r 2 < 2 := by
      rw [diagonal_ratio, div_lt_iff₀ (by positivity)]
      linarith
    have hN := shifted_growth (l := 2) (s := 2) (by omega) hr hrm hm (by norm_num) hb
      (by norm_num; linarith)
    refine strict_of_growth hN ?_
    have hden : 2 * ratio r r 2 * prefixSum r 2 r = prefixSum (r + 1) 2 (r + 1) := by
      rw [prefix_square, prefix_square, diagonal_ratio]
      have h : ((r : ℝ) + 1) * ((r + 1).centralBinom : ℝ) =
          2 * (2 * (r : ℝ) + 1) * (r.centralBinom : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ r
      field_simp
      linarith
    rw [← hden]
    apply mul_le_mul_of_nonneg_right _ (prefix_pos _ _ _).le
    nlinarith [mul_nonneg (show 0 ≤ ratio r r 2 by linarith) (sub_nonneg.mpr hb2.le)]
  have hl3 : 3 ≤ l := by omega
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
  have hq : (3 : ℝ) / 2 ≤ ratio r r 0 := by
    rw [diagonal_ratio, le_div_iff₀ (by positivity)]
    linarith
  have hb : 1 < ratio r r 1 := by
    rw [diagonal_ratio, lt_div_iff₀ (by positivity)]
    linarith
  have hbg : ratio r r 1 ≤ lowerRatio r := by
    rw [diagonal_ratio, lowerRatio, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hshift : (1 + 3) / 2 ≤ (1 : ℝ) * ratio r r 0 ^ (l - 1) := by
    rw [one_mul]
    calc
      _ ≤ ((3 : ℝ) / 2) ^ 2 := by norm_num
      _ ≤ ratio r r 0 ^ 2 := pow_le_pow_left₀ (by norm_num) hq _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hN := shifted_growth hl hr hrm hm (s := 1) le_rfl hb hshift
  apply strict_of_growth (hN.trans_le _) (denominator_ge l r)
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hbg _) (prefix_pos _ _ _).le

end

end OMA.GlasbyPasemanRightBoundary

theorem GPBridge.edge1 : GPBridge.H1 := by
  intro l m hl hm
  let r := (m + 3) / 3
  change (∑ i ∈ Finset.range (r + 2), m.choose i ^ l) *
      (∑ i ∈ Finset.range (r + 1), r.choose i ^ l) <
    (∑ i ∈ Finset.range (r + 1), m.choose i ^ l) *
      (∑ i ∈ Finset.range (r + 2), (r + 1).choose i ^ l)
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrm : r ≤ m := by dsimp [r]; omega
  have hmr : m + 1 ≤ 3 * r := by dsimp [r]; omega
  have h := OMA.GlasbyPasemanRightBoundary.right_descent hl hr hrm hmr
  unfold OMA.GlasbyPasemanRightBoundary.prefixSum OMA.GlasbyPasemanRightBoundary.term at h
  exact_mod_cast h
end

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/179451
section
-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H2`

We prove for all `l ≥ 1`, `k ≥ 1` that
`(∑ i ≤ k, C(3k, i)^l) * (∑ i ≤ k + 1, C(k + 1, i)^l) ≠ (∑ i ≤ k + 1, C(3k, i)^l) * (∑ i ≤ k, C(k, i)^l)`.

* `l = 1`: `B(k, 1) = 2^k` reduces a tie to `∑ i ≤ k, C(3k, i) = C(3k, k + 1)`, impossible by
  finite checks for `k ≤ 4` and a geometric prefix induction proving `<` for `k ≥ 5`.
* `l ≥ 2`: the LHS is strictly larger. Two-point HM–AM / power-convexity regrouping gives
  `B(k + 1, l) ≥ 2 * (2(k + 1)/(k + 2))^(l - 1) * B(k, l)` (and Vandermonde gives `(4k + 2)/(k + 1)`
  for `l = 2`), while a Bernoulli lower bound on `C(3k, k - j)/C(3k, k)` and a closed-form
  telescoping bound on `∑ (3j^2 - j) q^j` lower-bound `A(k, l) / C(3k, k)^l`.
-/

namespace OMAProof.Arxiv260414639H2

open Finset

private lemma case_l1 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), (3 * k).choose i) * (∑ i ∈ range (k + 2), (k + 1).choose i) ≠
      (∑ i ∈ range (k + 2), (3 * k).choose i) * (∑ i ∈ range (k + 1), k.choose i) := by
  by_cases hsmall : k ≤ 4
  · interval_cases k <;> decide
  have hk5 : 5 ≤ k := by omega
  have hpre : ∀ j ≤ k - 3, (k + 4) * ∑ i ∈ range (j + 1), (3 * k).choose i ≤ (2 * k + 3) * (3 * k).choose j := by
    intro j; induction j with
    | zero => intro _; simp; omega
    | succ j ih =>
      intro hj; have hprev := ih (by omega); rw [Finset.sum_range_succ, mul_add]
      have hch := Nat.choose_succ_right_eq (3 * k) j
      have h1 : (2 * k + 3) * (j + 1) ≤ (k - 1) * (3 * k - j) := by
        have hjz : (j : ℤ) + 1 ≤ (k : ℤ) - 3 := by omega
        have hkz : (5 : ℤ) ≤ (k : ℤ) := by omega
        zify [show 1 ≤ k by omega, show j ≤ 3 * k by omega]
        nlinarith
      have h2 : (2 * k + 3) * (3 * k).choose j * (j + 1) ≤ (k - 1) * (3 * k).choose (j + 1) * (j + 1) :=
        calc _ = (2 * k + 3) * (j + 1) * (3 * k).choose j := by ring
          _ ≤ (k - 1) * (3 * k - j) * (3 * k).choose j := Nat.mul_le_mul_right _ h1
          _ = (k - 1) * ((3 * k).choose j * (3 * k - j)) := by ring
          _ = (k - 1) * ((3 * k).choose (j + 1) * (j + 1)) := by rw [← hch]
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)
      have : (k - 1) + (k + 4) = 2 * k + 3 := by omega
      nlinarith
  rw [Nat.sum_range_choose, Nat.sum_range_choose, Finset.sum_range_succ _ (k + 1), pow_succ]
  intro heq
  have hsum_eq : ∑ i ∈ range (k + 1), (3 * k).choose i = (3 * k).choose (k + 1) := by
    have : 0 < 2 ^ k := by positivity
    nlinarith
  have hp := hpre (k - 3) le_rfl
  have hc0 := Nat.choose_succ_right_eq (3 * k) (k - 3)
  have hc1 := Nat.choose_succ_right_eq (3 * k) (k - 2)
  have hc2 := Nat.choose_succ_right_eq (3 * k) (k - 1)
  have hc3 := Nat.choose_succ_right_eq (3 * k) k
  rw [show k - 3 + 1 = k - 2 by omega, show 3 * k - (k - 3) = 2 * k + 3 by omega] at hc0
  rw [show k - 2 + 1 = k - 1 by omega, show 3 * k - (k - 2) = 2 * k + 2 by omega] at hc1
  rw [show k - 1 + 1 = k by omega, show 3 * k - (k - 1) = 2 * k + 1 by omega] at hc2
  rw [show 3 * k - k = 2 * k by omega] at hc3
  have hsplit : ∑ i ∈ range (k + 1), (3 * k).choose i =
      ∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
        (3 * k).choose (k - 1) + (3 * k).choose k := by
    rw [show k + 1 = (k - 2) + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, show k - 3 + 1 = k - 2 by omega, show k - 2 + 1 = k - 1 by omega,
      show k - 2 + 2 = k by omega]
  have hm0 : (k + 4) * ∑ i ∈ range (k - 3 + 1), (3 * k).choose i ≤ (k - 2) * (3 * k).choose (k - 2) := by
    rw [Nat.mul_comm (2 * k + 3)] at hp; rw [← hc0] at hp; linarith
  have hm1 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
      (k - 1) * (3 * k).choose (k - 1) := by
    have hk_eq1 : (k - 2) + (k + 4) = 2 * k + 2 := by omega
    have : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2)) ≤
        (2 * k + 2) * (3 * k).choose (k - 2) := by nlinarith
    rw [Nat.mul_comm (2 * k + 2)] at this; rw [← hc1] at this; linarith
  have hm2 : (k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i + (3 * k).choose (k - 2) +
      (3 * k).choose (k - 1)) ≤ (2 * k + 3) * (3 * k).choose (k - 1) := by
    have hk_eq2 : (k - 1) + (k + 4) = 2 * k + 3 := by omega
    nlinarith
  have hm3 : (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
      (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) ≤ (2 * k + 3) * k * (3 * k).choose k :=
    calc _ = (2 * k + 1) * ((k + 4) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
              (3 * k).choose (k - 2) + (3 * k).choose (k - 1))) := by ring
      _ ≤ (2 * k + 1) * ((2 * k + 3) * (3 * k).choose (k - 1)) := Nat.mul_le_mul_left _ hm2
      _ = (2 * k + 3) * ((3 * k).choose (k - 1) * (2 * k + 1)) := by ring
      _ = (2 * k + 3) * ((3 * k).choose k * k) := by rw [← hc2]
      _ = _ := by ring
  have hlt := Nat.mul_lt_mul_of_pos_right (show (2 * k + 3) * k * (k + 1) +
    (k + 4) * (2 * k + 1) * (k + 1) < (k + 4) * (2 * k + 1) * (2 * k) by nlinarith)
    (Nat.choose_pos (show k ≤ 3 * k by omega))
  have hm4 : (k + 4) * (2 * k + 1) * (2 * k) * (3 * k).choose k =
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) := by
    calc _ = (k + 4) * (2 * k + 1) * ((3 * k).choose k * (2 * k)) := by ring
      _ = (k + 4) * (2 * k + 1) * ((3 * k).choose (k + 1) * (k + 1)) := by rw [← hc3]
      _ = _ := by ring
  rw [hsplit] at hsum_eq
  have hm3' := Nat.mul_le_mul_right (k + 1) hm3
  have hsum' : (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose (k + 1) =
      (k + 4) * (2 * k + 1) * (∑ i ∈ range (k - 3 + 1), (3 * k).choose i +
        (3 * k).choose (k - 2) + (3 * k).choose (k - 1)) * (k + 1) +
      (k + 4) * (2 * k + 1) * (k + 1) * (3 * k).choose k := by
    rw [← hsum_eq]; ring
  linarith

private lemma ne_of_ratio_gt {l k : ℕ} {L : ℝ}
    (hB : L * ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l ≤ ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l)
    (hA : ((3 * k).choose k : ℝ) ^ l * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l <
      (L - 1) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  intro heq
  have hreal : (∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l) =
      (∑ i ∈ range (k + 2), ((3 * k).choose i : ℝ) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l) := by exact_mod_cast heq
  have hBpos : 0 < ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l :=
    Finset.sum_pos (fun i hi => pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) l)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hAnn : 0 ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := Finset.sum_nonneg fun _ _ => by positivity
  have hch : ((3 * k).choose (k + 1) : ℝ) = ((3 * k).choose k : ℝ) * (2 * (k : ℝ) / ((k : ℝ) + 1)) := by
    have h := Nat.choose_succ_right_eq (3 * k) k; rw [show 3 * k - k = 2 * k by omega] at h
    have hR : ((3 * k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((3 * k).choose k : ℝ) * (2 * (k : ℝ)) := by exact_mod_cast h
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith
  have h1 := mul_le_mul_of_nonneg_left hB hAnn
  rw [Finset.sum_range_succ (fun i => ((3 * k).choose i : ℝ) ^ l) (k + 1), add_mul, hch, mul_pow] at hreal
  linarith [mul_lt_mul_of_pos_right hA hBpos]

private lemma jensen_choose_pow_sum (l k : ℕ) (hl : 1 ≤ l) :
    2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) * ∑ i ∈ range (k + 1), ((k.choose i : ℝ) ^ l) ≤
      ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2pt : ∀ {u v : ℝ}, 0 < u → 0 < v → 2 * (2 / (u + v)) ^ (l - 1) ≤ (1 / u) ^ (l - 1) + (1 / v) ^ (l - 1) := by
    intro u v hu hv
    have hpow : ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → 0 ≤ y → ((x + y) / 2) ^ m ≤ (x ^ m + y ^ m) / 2 := by
      intro m x y hx hy; induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ, pow_succ, pow_succ]
        have hcheb : 0 ≤ (x ^ m - y ^ m) * (x - y) := by
          rcases le_total x y with h | h
          · have := pow_le_pow_left₀ hx h m; nlinarith
          · have := pow_le_pow_left₀ hy h m; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ (x + y) / 2 by linarith)]
    have hhm : 2 / (u + v) ≤ (1 / u + 1 / v) / 2 := by
      have : (1 / u + 1 / v) / 2 - 2 / (u + v) = (u - v) ^ 2 / (2 * u * v * (u + v)) := by
        field_simp [hu.ne', hv.ne', (by linarith : u + v ≠ 0)]; ring
      linarith [show 0 ≤ (u - v) ^ 2 / (2 * u * v * (u + v)) by positivity]
    linarith [pow_le_pow_left₀ (by positivity) hhm (l - 1),
      hpow (l - 1) (by positivity : (0 : ℝ) ≤ 1 / u) (by positivity : (0 : ℝ) ≤ 1 / v)]
  have hsplit : ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) =
      ∑ i ∈ range (k + 1), ((((k + 1 - i : ℕ) : ℝ) / ((k : ℝ) + 1)) * (((k + 1).choose i : ℝ) ^ l) +
        (((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) * (((k + 1).choose (i + 1) : ℝ) ^ l)) := by
    have h1 : ∑ j ∈ range (k + 2), (((k + 1).choose j : ℝ) ^ l) =
        ∑ j ∈ range (k + 2), (((k + 1 - j : ℕ) : ℝ) / ((k : ℝ) + 1) * (((k + 1).choose j : ℝ) ^ l)) +
        ∑ j ∈ range (k + 2), ((j : ℝ) / ((k : ℝ) + 1) * (((k + 1).choose j : ℝ) ^ l)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; field_simp [hk1.ne']; ring
    rw [h1, Finset.sum_range_succ _ (k + 1), Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero,
      Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_div, zero_mul, add_zero, ← Finset.sum_add_distrib]
  rw [hsplit, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
  have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let u : ℝ := ((k + 1 - i : ℕ) : ℝ) / ((k : ℝ) + 1); let v : ℝ := ((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)
  have hu : 0 < u := div_pos (by exact_mod_cast (by omega : 0 < k + 1 - i)) hk1
  have hv : 0 < v := div_pos (by exact_mod_cast Nat.succ_pos i) hk1
  have huv : 2 / (u + v) = 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have huv_add : u + v = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      dsimp only [u, v]; rw [Nat.cast_sub (by omega : i ≤ k + 1)]; push_cast
      field_simp [hk1.ne']; ring
    rw [huv_add, div_div_eq_mul_div]
  have hc1 : ((k + 1).choose i : ℝ) = (k.choose i : ℝ) * (1 / u) := by
    have hnat : (k.choose i : ℝ) * ((k : ℝ) + 1) = ((k + 1).choose i : ℝ) * ((k + 1 - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq k i
    have hp : (0 : ℝ) < ((k + 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1 - i)
    dsimp only [u]; field_simp [hk1.ne', hp.ne']; linarith
  have hc2 : ((k + 1).choose (i + 1) : ℝ) = (k.choose i : ℝ) * (1 / v) := by
    have hnat : ((k : ℝ) + 1) * (k.choose i : ℝ) = ((k + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq k i
    have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
    dsimp only [v]; field_simp [hk1.ne', hp.ne']; linarith
  have hl1 : l = (l - 1) + 1 := by omega
  have ht1 : u * ((k + 1).choose i : ℝ) ^ l = (k.choose i : ℝ) ^ l * (1 / u) ^ (l - 1) := by
    rw [hc1, mul_pow, show (1 / u) ^ l = (1 / u) ^ (l - 1) * (1 / u) by conv_lhs => rw [hl1, pow_succ]]
    field_simp [hu.ne']
  have ht2 : v * ((k + 1).choose (i + 1) : ℝ) ^ l = (k.choose i : ℝ) ^ l * (1 / v) ^ (l - 1) := by
    rw [hc2, mul_pow, show (1 / v) ^ l = (1 / v) ^ (l - 1) * (1 / v) by conv_lhs => rw [hl1, pow_succ]]
    field_simp [hv.ne']
  change 2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) * (k.choose i : ℝ) ^ l ≤
    u * ((k + 1).choose i : ℝ) ^ l + v * ((k + 1).choose (i + 1) : ℝ) ^ l
  rw [ht1, ht2, ← mul_add, ← huv, mul_comm _ ((k.choose i : ℝ) ^ l)]
  exact mul_le_mul_of_nonneg_left (h2pt hu hv) (by positivity)

private lemma bernoulli_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) (l : ℕ) : 1 - (l : ℝ) * u ≤ (1 - u) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]; push_cast
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    nlinarith [mul_le_mul_of_nonneg_right ih h1u, mul_nonneg (Nat.cast_nonneg l) (sq_nonneg u)]

private lemma three_sq_sub_nn (m : ℕ) : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2 - (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith

private lemma sum_choose_3k_pow_ge (l k : ℕ) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    let q : ℝ := (2 : ℝ)⁻¹ ^ l
    ((3 * k).choose k : ℝ) ^ l *
        ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3)) ≤
      ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
  intro q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ∀ j ≤ k, ((3 * k).choose k : ℝ) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) ≤
      (2 : ℝ) ^ j * ((3 * k).choose (k - j) : ℝ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hjle : j ≤ k := by omega
      have hch_nat : (3 * k).choose (k - j) * (k - j) = (3 * k).choose (k - (j + 1)) * (2 * k + 1 + j) := by
        have h := Nat.choose_succ_right_eq (3 * k) (k - (j + 1))
        rwa [show k - (j + 1) + 1 = k - j by omega, show 3 * k - (k - (j + 1)) = 2 * k + 1 + j by omega] at h
      have hch : ((3 * k).choose (k - j) : ℝ) * ((k : ℝ) - (j : ℝ)) =
          ((3 * k).choose (k - (j + 1)) : ℝ) * (2 * (k : ℝ) + 1 + (j : ℝ)) := by
        have hcast : ((3 * k).choose (k - j) : ℝ) * ((k - j : ℕ) : ℝ) =
            ((3 * k).choose (k - (j + 1)) : ℝ) * ((2 * k + 1 + j : ℕ) : ℝ) := by exact_mod_cast hch_nat
        rw [Nat.cast_sub hjle] at hcast; push_cast at hcast; exact hcast
      have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 + (j : ℝ) := by positivity
      have hr_nn : 0 ≤ 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) :=
        div_nonneg (by have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjle; linarith) hden_pos.le
      have hr_ge : 1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ)) ≤ 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) := by
        rw [show 2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ)) =
          1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ) + 1 + (j : ℝ)) by field_simp [hden_pos.ne']; ring]
        linarith [div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * (j : ℝ) + 1) (by positivity) (by linarith : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1 + (j : ℝ))]
      have hstep_eq : (2 : ℝ) ^ (j + 1) * ((3 * k).choose (k - (j + 1)) : ℝ) =
          (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) * ((2 : ℝ) ^ j * ((3 * k).choose (k - j) : ℝ)) := by
        rw [pow_succ]; field_simp [hden_pos.ne']; linarith
      by_cases hneg : 1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) ≤ 0
      · have hdiff : (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) -
            (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) = (6 * (j : ℝ) + 2) / (4 * (k : ℝ)) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have hneg' : 1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) ≤ 0 := by
          linarith [show 0 ≤ (6 * (j : ℝ) + 2) / (4 * (k : ℝ)) by positivity]
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg').trans (by positivity)
      · have h1 := mul_le_mul_of_nonneg_right hr_ge (by linarith : 0 ≤ 1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))
        have h2 : (1 - (3 * (j : ℝ) + 1) / (2 * (k : ℝ))) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) -
            (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ))) =
            ((3 * (j : ℝ) + 1) / (2 * (k : ℝ))) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have hprod : 1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)) ≤
            (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) *
              (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ))) := by
          linarith [mul_nonneg (show 0 ≤ (3 * (j : ℝ) + 1) / (2 * (k : ℝ)) by positivity)
            (div_nonneg (three_sq_sub_nn j) (show (0 : ℝ) ≤ 4 * (k : ℝ) by positivity))]
        rw [hstep_eq]
        calc ((3 * k).choose k : ℝ) * (1 - (3 * ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ)) / (4 * (k : ℝ)))
            ≤ (2 * ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) + 1 + (j : ℝ))) *
                (((3 * k).choose k : ℝ) * (1 - (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))) := by
              nlinarith [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg ((3 * k).choose k))]
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih hjle) hr_nn
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : q ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    norm_num at this; linarith
  rw [← Finset.sum_range_reflect (fun i => ((3 * k).choose i : ℝ) ^ l) (k + 1)]
  have hterm : ∀ j ∈ range (k + 1),
      ((3 * k).choose k : ℝ) ^ l * (q ^ j - (l : ℝ) / (4 * (k : ℝ)) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j)) ≤
        ((3 * k).choose (k - j) : ℝ) ^ l := fun j hj => by
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hu0 : 0 ≤ (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) := div_nonneg (three_sq_sub_nn j) (by positivity)
    rw [show q ^ j - (l : ℝ) / (4 * (k : ℝ)) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j) =
      q ^ j * (1 - (l : ℝ) * ((3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)))) by ring]
    by_cases hu1 : (3 * (j : ℝ) ^ 2 - (j : ℝ)) / (4 * (k : ℝ)) ≤ 1
    · have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) (hsub j hjle) l
      rw [mul_pow, mul_pow] at hpow
      have hqpow : q ^ j * ((2 : ℝ) ^ j) ^ l = 1 := by
        dsimp only [q]; rw [← pow_mul, ← pow_mul, mul_comm l j, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bernoulli_sub hu0 hu1 l) (pow_nonneg hq0 j))
        (pow_nonneg (Nat.cast_nonneg ((3 * k).choose k)) l)
      have h2 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hq0 j)
      have hre : q ^ j * (((2 : ℝ) ^ j) ^ l * ((3 * k).choose (k - j) : ℝ) ^ l) = ((3 * k).choose (k - j) : ℝ) ^ l := by
        rw [← mul_assoc, hqpow, one_mul]
      linarith
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0 j) (by nlinarith))).trans (by positivity)
  have hsum := Finset.sum_le_sum hterm
  simp only [Nat.add_sub_cancel]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, geom_sum_eq hq1.ne,
    show (q ^ (k + 1) - 1) / (q - 1) = (1 - q ^ (k + 1)) / (1 - q) by
      field_simp [(by linarith : q - 1 ≠ 0), (by linarith : 1 - q ≠ 0)]; ring] at hsum
  have hpoly : ∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j ≤ 2 * q * (1 + 2 * q) / (1 - q) ^ 3 := by
    have hid : (1 - q) ^ 3 * ∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j =
        2 * q * (1 + 2 * q) -
          ((3 * (k : ℝ) ^ 2 - (k : ℝ)) * (1 - q) ^ 2 + 6 * (k : ℝ) * (1 - q) + 2 + 4 * q) * q ^ (k + 1) := by
      clear hsum hterm hsub hk_pos hk; induction k with
      | zero => simp; ring
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    have hR : 0 ≤ ((3 * (k : ℝ) ^ 2 - (k : ℝ)) * (1 - q) ^ 2 + 6 * (k : ℝ) * (1 - q) + 2 + 4 * q) * q ^ (k + 1) :=
      mul_nonneg (by nlinarith [sq_nonneg (1 - q), three_sq_sub_nn k]) (pow_nonneg hq0 _)
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 - q) 3)]; linarith
  have hmp : (l : ℝ) / (4 * (k : ℝ)) * (∑ j ∈ range (k + 1), (3 * (j : ℝ) ^ 2 - (j : ℝ)) * q ^ j) ≤
      (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) := by
    linarith [mul_le_mul_of_nonneg_left hpoly (show 0 ≤ (l : ℝ) / (4 * (k : ℝ)) by positivity),
      show (l : ℝ) / (4 * (k : ℝ)) * (2 * q * (1 + 2 * q) / (1 - q) ^ 3) =
        (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) by
          field_simp [hk_pos.ne', (by linarith : 1 - q ≠ 0)]; ring]
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsum

private lemma case_l2 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ 2) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ 2) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ 2) * (∑ i ∈ range (k + 1), (k.choose i) ^ 2) := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) * ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ 2 ≤
      ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ 2 := by
    have ha := Nat.add_one_mul_choose_eq (2 * k + 1) k
    have hb := Nat.choose_mul_succ_eq (2 * k) k; rw [show 2 * k + 1 - k = k + 1 by omega] at hb
    have hc : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) = (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) :=
      calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1)
          = ((2 * k + 1 + 1).choose (k + 1) * (k + 1)) * (k + 1) := by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        _ = ((2 * k + 1 + 1) * (2 * k + 1).choose k) * (k + 1) := by rw [← ha]
        _ = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by ring
        _ = (2 * k + 2) * ((2 * k).choose k * (2 * k + 1)) := by rw [← hb]
        _ = _ := by ring
    have hvrR : 2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) =
        ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast (Nat.mul_right_cancel (Nat.succ_pos k) hc).symm
    have hv1 : ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ 2 = ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.sum_range_choose_sq k
    have hv2 : ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ 2 = ((2 * (k + 1)).choose (k + 1) : ℝ) := by exact_mod_cast Nat.sum_range_choose_sq (k + 1)
    rw [hv1, hv2]; exact le_of_eq (by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith)
  refine ne_of_ratio_gt hB ?_
  have h4pow_gen : ∀ n : ℕ, 1 ≤ n → 4 * n ≤ 4 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with | base => norm_num | succ m hm ih => rw [pow_succ]; nlinarith
  have h4pow : 4 * k ≤ 4 ^ k := h4pow_gen k hk
  have hq_le : ((2 : ℝ)⁻¹ ^ 2) ^ (k + 1) ≤ 1 / (16 * (k : ℝ)) := by
    rw [show (2 : ℝ)⁻¹ ^ 2 = (4 : ℝ)⁻¹ by norm_num, pow_succ, inv_pow,
      show (1 : ℝ) / (16 * (k : ℝ)) = (4 * (k : ℝ))⁻¹ * (4 : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by exact_mod_cast h4pow)) (by norm_num)
  have hA : ((3 * k).choose k : ℝ) ^ 2 * (4 / 3 - 35 / (36 * (k : ℝ))) ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (sum_choose_3k_pow_ge 2 k (by omega) hk)
    have hq_le' : ((1 : ℝ) / 4) ^ (k + 1) ≤ 1 / (16 * (k : ℝ)) := by
      simpa only [show ((2 : ℝ)⁻¹ ^ 2) = (1 : ℝ) / 4 by norm_num] using hq_le
    norm_num
    have hdiv : (1 - ((1 : ℝ) / 4) ^ (k + 1)) / (3 / 4) - 3 / 4 / (2 * (k : ℝ) * (27 / 64)) =
        4 / 3 - 4 / 3 * ((1 : ℝ) / 4) ^ (k + 1) - 8 / (9 * (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    have hcomb : 4 / 3 * (1 / (16 * (k : ℝ))) + 8 / (9 * (k : ℝ)) = 35 / (36 * (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    linarith [hq_le', hdiv, hcomb]
  have hLsub : (4 * (k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hstrict : (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 < (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (4 / 3 - 35 / (36 * (k : ℝ))) := by
    rw [← sub_pos, show (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (4 / 3 - 35 / (36 * (k : ℝ))) -
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 =
      (87 * (k : ℝ) ^ 2 - 92 * (k : ℝ) - 35) / (36 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    exact div_pos (by nlinarith) (by positivity)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) 2
  rw [hLsub]
  linarith [mul_lt_mul_of_pos_left hstrict hCpos, mul_le_mul_of_nonneg_left hA (show 0 ≤ (3 * (k : ℝ) + 1) / ((k : ℝ) + 1) by positivity)]

private lemma case_l3_ge_large (l k : ℕ) (hl : 3 ≤ l) (hk : 1 ≤ k)
    (h1term : ¬ ((l = 3 ∧ k ≤ 5) ∨ (4 ≤ l ∧ k < l))) :
    let q : ℝ := (2 : ℝ)⁻¹ ^ l
    ((3 * k).choose k : ℝ) ^ l * ((k : ℝ) / ((k : ℝ) + 1)) ^ l <
      ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
  intro q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ l := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) l
  have hq0 : 0 ≤ q := by positivity
  have hq_pos : 0 < q := by positivity
  have hq2l : q * (2 : ℝ) ^ l = 1 := by dsimp only [q]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hu_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (l - 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hkl' : l ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hq_le8 : q ≤ 1 / 8 := by
    have : q ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    norm_num at this; exact this
  have hA_sim : ((3 * k).choose k : ℝ) ^ l * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) ≤
      ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
    have hcoef1 : (1 + 2 * q) / (2 * (1 - q) ^ 3) ≤ 1 := by
      rw [div_le_one (by nlinarith [pow_pos (by linarith : 0 < 1 - q) 3])]
      have : (7 / 8 : ℝ) ^ 3 ≤ (1 - q) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at this; nlinarith
    have herr : (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) ≤ (l : ℝ) * q / (k : ℝ) := by
      rw [show (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3) =
          ((l : ℝ) * q / (k : ℝ)) * ((1 + 2 * q) / (2 * (1 - q) ^ 3)) by
            field_simp [hk_pos.ne', (by linarith : 1 - q ≠ 0)]]
      exact mul_le_of_le_one_right (by positivity) hcoef1
    have hge := sum_choose_3k_pow_ge l k (by omega) hk
    change ((3 * k).choose k : ℝ) ^ l *
        ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q * (1 + 2 * q) / (2 * (k : ℝ) * (1 - q) ^ 3)) ≤ _ at hge
    exact (mul_le_mul_of_nonneg_left (by linarith) hCpos.le).trans hge
  let u : ℝ := ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1)
  have hfrac : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hu_lb : 1 - ((l - 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ u := by
    dsimp only [u]; rw [hfrac]
    simpa [div_eq_mul_inv] using bernoulli_sub (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
      ((div_le_one (by positivity)).mpr (by linarith)) (l - 1)
  have h1_sub_ul : 1 - u * ((k : ℝ) / ((k : ℝ) + 1)) ≤ (l : ℝ) / ((k : ℝ) + 1) := by
    rw [show u * ((k : ℝ) / ((k : ℝ) + 1)) = (1 - 1 / ((k : ℝ) + 1)) ^ l by
      dsimp only [u]; rw [hfrac]; conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]]
    linarith [bernoulli_sub (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))
      ((div_le_one (by positivity)).mpr (by linarith)) l,
      show (l : ℝ) * (1 / ((k : ℝ) + 1)) = (l : ℝ) / ((k : ℝ) + 1) by ring]
  have hqk : q ^ k ≤ 1 / (8 * ((k : ℝ) + 1)) := by
    have h8pow_gen : ∀ n : ℕ, 2 ≤ n → 8 * (n + 1) ≤ 8 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with | base => norm_num | succ m hm ih => rw [pow_succ]; nlinarith
    have h8pow : 8 * (k + 1) ≤ 8 ^ k := h8pow_gen k hk2
    refine (pow_le_pow_left₀ hq0 hq_le8 k).trans ?_
    rw [one_div, inv_pow, one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast h8pow)
  have hkey : q * ((l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ))) < u := by
    have hu_pos : 0 < u := by positivity
    by_cases hl3 : l = 3
    · subst hl3
      have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ k)
      have hqval : q = 1 / 8 := by dsimp only [q]; norm_num
      have hu57 : (5 / 7 : ℝ) ≤ u := by
        have hu' : 1 - 2 / ((k : ℝ) + 1) ≤ u := by simpa using hu_lb
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) (by linarith : (7 : ℝ) ≤ (k : ℝ) + 1)]
      have hkdiv : ((k : ℝ) + 1) / (k : ℝ) ≤ 7 / 6 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      have h3k : ((3 : ℕ) : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ≤ 7 / 2 := by
        rw [mul_div_assoc]; push_cast; linarith
      rw [hqval]; push_cast; nlinarith
    · have hl4 : 4 ≤ l := by omega
      have hkdiv : ((k : ℝ) + 1) / (k : ℝ) ≤ 5 / 4 := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      have hu2 : 2 / ((l : ℝ) + 1) ≤ u := by
        have h1 : ((l - 1 : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ ((l : ℝ) - 1) / ((l : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
          exact div_le_div_of_nonneg_left (by have : (4 : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl4; linarith)
            (by positivity) (by have : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkl'; linarith)
        linarith [show 1 - ((l : ℝ) - 1) / ((l : ℝ) + 1) = 2 / ((l : ℝ) + 1) by field_simp [(by positivity : (l : ℝ) + 1 ≠ 0)]; ring]
      have h2pow_gen : ∀ m : ℕ, 4 ≤ m → 4 * (m : ℝ) ^ 2 + 14 * (m : ℝ) + 1 < 8 * (2 : ℝ) ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ (2 : ℝ) m]; push_cast
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
      have h2pow : 4 * (l : ℝ) ^ 2 + 14 * (l : ℝ) + 1 < 8 * (2 : ℝ) ^ l := h2pow_gen l hl4
      have hmul_u : (l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ)) < u * (2 : ℝ) ^ l := by
        have h1 : (l : ℝ) ≤ u * ((l : ℝ) * ((l : ℝ) + 1) / 2) := by
          have := mul_le_mul_of_nonneg_right hu2 (show 0 ≤ (l : ℝ) * ((l : ℝ) + 1) / 2 by positivity)
          linarith [show 2 / ((l : ℝ) + 1) * ((l : ℝ) * ((l : ℝ) + 1) / 2) = (l : ℝ) by field_simp [(by positivity : (l : ℝ) + 1 ≠ 0)]]
        have h3 : (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ) ≤ (l : ℝ) * (5 / 4) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hkdiv hl_pos.le
        nlinarith [mul_lt_mul_of_pos_left h2pow hu_pos]
      have := mul_lt_mul_of_pos_left hmul_u hq_pos
      rwa [← mul_assoc, mul_comm q u, mul_assoc, hq2l, mul_one] at this
  have hstrict : u * ((k : ℝ) / ((k : ℝ) + 1)) < (u - q) * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) := by
    have h1q : 0 < 1 - q := by linarith
    rw [← mul_lt_mul_iff_left₀ h1q, mul_comm _ (1 - q), mul_comm _ (1 - q)]
    have hid : (1 - q) * ((u - q) * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ))) -
          (1 - q) * (u * ((k : ℝ) / ((k : ℝ) + 1))) =
        (u / ((k : ℝ) + 1) - q * (1 - u * ((k : ℝ) / ((k : ℝ) + 1))) - u * q * q ^ k - u * q * (l : ℝ) / (k : ℝ)) +
        (q ^ (k + 2) + q ^ 2 * (1 - q) * (l : ℝ) / (k : ℝ) + u * q ^ 2 * (l : ℝ) / (k : ℝ)) := by
      field_simp [h1q.ne', hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
      rw [pow_succ q (k + 1), pow_succ q k]; ring
    have hextra : 0 ≤ q ^ (k + 2) + q ^ 2 * (1 - q) * (l : ℝ) / (k : ℝ) + u * q ^ 2 * (l : ℝ) / (k : ℝ) := by positivity
    have hkey_div := div_lt_div_of_pos_right hkey (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    rw [show q * ((l : ℝ) + u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ))) / ((k : ℝ) + 1) =
      q * ((l : ℝ) / ((k : ℝ) + 1)) + u * q * (1 / (8 * ((k : ℝ) + 1))) + u * q * (l : ℝ) / (k : ℝ) by
      field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring] at hkey_div
    have h1_mul := mul_le_mul_of_nonneg_left h1_sub_ul hq0
    have hqk_mul := mul_le_mul_of_nonneg_left hqk (show 0 ≤ u * q by positivity)
    linarith only [hid, hextra, hkey_div, h1_mul, hqk_mul]
  have huq_nn : 0 ≤ u - q := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hterm_nn : 0 ≤ u * (1 / 8 + (l : ℝ) * ((k : ℝ) + 1) / (k : ℝ)) := by positivity
    nlinarith only [hkey, hq0, hl1, hterm_nn]
  have hlb_nn : 0 ≤ (1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ) := by
    by_contra hneg
    have hneg' : (1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ) ≤ 0 := by linarith only [hneg]
    have hnp := mul_nonpos_of_nonneg_of_nonpos huq_nn hneg'
    have hpos_lhs : 0 ≤ u * ((k : ℝ) / ((k : ℝ) + 1)) := by positivity
    linarith only [hstrict, hnp, hpos_lhs]
  have h1 := mul_le_mul_of_nonneg_right (show u - q ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q by linarith only [hu_le]) hlb_nn
  have h2 := mul_le_mul_of_nonneg_left hA_sim (show 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q by linarith only [hu_le, huq_nn])
  rw [show ((k : ℝ) / ((k : ℝ) + 1)) ^ l = u * ((k : ℝ) / ((k : ℝ) + 1)) by
    dsimp only [u]; conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]]
  calc ((3 * k).choose k : ℝ) ^ l * (u * ((k : ℝ) / ((k : ℝ) + 1)))
      < ((3 * k).choose k : ℝ) ^ l *
          ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ)) := by
        rw [mul_assoc]; exact mul_lt_mul_of_pos_left (hstrict.trans_le h1) hCpos
    _ = ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          (((3 * k).choose k : ℝ) ^ l * ((1 - q ^ (k + 1)) / (1 - q) - (l : ℝ) * q / (k : ℝ))) := by ring
    _ ≤ ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) *
          ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := h2

private lemma case_l3_ge (l k : ℕ) (hl : 3 ≤ l) (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k).choose i) ^ l) * (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  refine ne_of_ratio_gt (jensen_choose_pow_sum l k (by omega)) ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ((3 * k).choose k : ℝ) ^ l := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) l
  let q : ℝ := (2 : ℝ)⁻¹ ^ l
  have hq0 : 0 ≤ q := by positivity
  have hq_pos : 0 < q := by positivity
  have hq2l : q * (2 : ℝ) ^ l = 1 := by dsimp only [q]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  rw [← mul_lt_mul_iff_left₀ hq_pos]
  have hL2 : q * ((2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - 1) *
        ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l) =
      ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q) * ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l := by
    have : q * (2 * (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - 1) =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      rw [show 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) = 2 * (((k : ℝ) + 1) / ((k : ℝ) + 2)) by ring,
        mul_pow, ← mul_assoc, ← pow_succ', show l - 1 + 1 = l by omega, mul_sub, mul_one, ← mul_assoc, hq2l, one_mul]
    rw [← mul_assoc, this]
  have hR2 : q * (((3 * k).choose k : ℝ) ^ l * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l) =
      ((3 * k).choose k : ℝ) ^ l * ((k : ℝ) / ((k : ℝ) + 1)) ^ l := by
    have : q * (2 * (k : ℝ) / ((k : ℝ) + 1)) ^ l = ((k : ℝ) / ((k : ℝ) + 1)) ^ l := by
      rw [show 2 * (k : ℝ) / ((k : ℝ) + 1) = 2 * ((k : ℝ) / ((k : ℝ) + 1)) by ring, mul_pow, ← mul_assoc, hq2l, one_mul]
    rw [← this]; ring
  rw [mul_comm _ q, mul_comm _ q, hL2, hR2]
  have hu_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (l - 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases h1term : (l = 3 ∧ k ≤ 5) ∨ (4 ≤ l ∧ k < l)
  · have hA1 : ((3 * k).choose k : ℝ) ^ l ≤ ∑ i ∈ range (k + 1), ((3 * k).choose i : ℝ) ^ l :=
      Finset.single_le_sum (f := fun i => ((3 * k).choose i : ℝ) ^ l) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (lt_add_one k))
    have hlt_one : ((k : ℝ) / ((k : ℝ) + 1)) ^ l < (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      rcases h1term with ⟨rfl, hk5⟩ | ⟨hl4, hkl⟩
      · dsimp only [q]; interval_cases k <;> norm_num
      · by_cases hk1 : k = 1
        · subst hk1
          have h1 : (2 : ℝ)⁻¹ ^ (l - 1) < (2 / 3 : ℝ) ^ (l - 1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
          have h2 : (2 : ℝ)⁻¹ ^ (l - 1) = 2 * q := by
            dsimp only [q]
            conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
            ring
          rw [show (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) ^ l = q by dsimp only [q]; norm_num,
            show (((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = 2 / 3 by norm_num]; linarith
        · have hdiff : ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) - ((k : ℝ) / ((k : ℝ) + 1)) ^ l =
              ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) / ((k : ℝ) + 1) := by
            conv_lhs => rhs; rw [show l = (l - 1) + 1 by omega, pow_succ]
            field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          have h23 : (2 / 3 : ℝ) ^ (l - 1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ (l - 1) := by
            refine pow_le_pow_left₀ (by norm_num) ?_ (l - 1)
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            linarith
          have hdiv := div_le_div₀ (by positivity) h23 (by positivity : (0 : ℝ) < (k : ℝ) + 1)
            (by exact_mod_cast (by omega : k + 1 ≤ l) : (k : ℝ) + 1 ≤ (l : ℝ))
          have hgt_gen : ∀ m : ℕ, 4 ≤ m → (m : ℝ) < 2 * (4 / 3 : ℝ) ^ (m - 1) := fun m hm => by
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
              have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              push_cast; nlinarith
          have hgt : (l : ℝ) < 2 * (4 / 3 : ℝ) ^ (l - 1) := hgt_gen l hl4
          have hql : q < (2 / 3 : ℝ) ^ (l - 1) / (l : ℝ) := by
            rw [lt_div_iff₀ hl_pos]
            have hpow_eq : (2 / 3 : ℝ) ^ (l - 1) = q * (2 * (4 / 3 : ℝ) ^ (l - 1)) := by
              dsimp only [q]
              conv_rhs => arg 1; rw [show l = (l - 1) + 1 by omega, pow_succ]
              rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, mul_pow]
              have : (2 : ℝ)⁻¹ ^ (l - 1) * 2 ^ (l - 1) = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
              calc (2 / 3 : ℝ) ^ (l - 1)
                  = 1 * (2 / 3 : ℝ) ^ (l - 1) := (one_mul _).symm
                _ = ((2 : ℝ)⁻¹ ^ (l - 1) * 2 ^ (l - 1)) * (2 / 3 : ℝ) ^ (l - 1) := by rw [this]
                _ = (2 : ℝ)⁻¹ ^ (l - 1) * (2 : ℝ)⁻¹ * (2 * (2 ^ (l - 1) * (2 / 3 : ℝ) ^ (l - 1))) := by ring
            rw [hpow_eq]; exact mul_lt_mul_of_pos_left hgt hq_pos
          linarith
    have hrhs_nn : 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (l - 1) - q := by
      linarith [pow_nonneg (show 0 ≤ (k : ℝ) / ((k : ℝ) + 1) by positivity) l]
    exact (mul_lt_mul_of_pos_left hlt_one hCpos).trans_le
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hA1 hrhs_nn)
  · exact case_l3_ge_large l k hl hk h1term

end OMAProof.Arxiv260414639H2

theorem GPBridge.edge2 : GPBridge.H2 := by
  intro l k hl hk
  rcases (show l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with rfl | rfl | hl3
  · simpa using OMAProof.Arxiv260414639H2.case_l1 k hk
  · exact OMAProof.Arxiv260414639H2.case_l2 k hk
  · exact OMAProof.Arxiv260414639H2.case_l3_ge l k hl3 hk
end

namespace GP1
open Finset OMA.S_arxiv_2604_14639

lemma right (l m : ℕ) (hl : 0 < l) (hm : 2 ≤ m) :
    x m l 1 ((m+3)/3+1) < x m l 1 ((m+3)/3) := by
  unfold x
  apply (div_lt_div_iff₀
    (OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l ((m+3)/3+1))
    (OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l ((m+3)/3))).mpr
  simp only [one_pow, mul_one]
  exact_mod_cast GPBridge.edge1 l m hl hm


end GP1
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro l m r s hu hl hw hm hr hr' hs hs' hrs hx heq
  by_cases h : s = (m+3)/3+1
  · refine ⟨(m+3)/3, by omega, by omega, ?_⟩
    rw [heq,h]
    exact GP1.right l m hl (by omega)
  have hsr : s = r+1 := by omega
  rw [hsr] at heq
  have hk : 1 ≤ r := by omega
  exfalso
  rcases (show m = 3*r ∨ m = 3*r+1 ∨ m = 3*r+2 by omega) with e | e | e
  · subst m
    exact GPBridge.edge2 l r hl hk (GPBridge.nat_of_x_eq _ _ _ heq)
  · subst m
    omega
  · have hlt := OMA.R_arxiv_2604_14639_R1_H3_R2.ascent l 1 m r hl one_pos (by omega)
    simp only [Nat.cast_one] at hlt
    exact hlt.ne heq

